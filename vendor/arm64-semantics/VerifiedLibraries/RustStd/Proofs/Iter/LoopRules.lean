/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.IterPure
public import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
public import VerifiedLibraries.RustStd.Proofs.Iter.Cursor

/-!
# Universal Iterator Loop-Induction Rules (`VerifiedLibraries.RustStd.Proofs.Iter.LoopRules`)

Tier-4 machine-code loop-induction rules parameterized by `ControlFlow B C` and `listTryFold` /
`listTryRFold`, together with zero-boilerplate consumer, adapter-fusion, and container-coupled
corollaries:

1. **Universal `try_fold` & `try_rfold` induction**: `reaches_iter_try_fold`,
   `reaches_iter_try_fold_at`, `reaches_iter_try_fold_abi`, and `reaches_iter_try_rfold`.
2. **Consumer & adapter-fusion corollaries**: `reaches_iter_fold`, `reaches_iter_for_each`,
   `reaches_iter_find`, `reaches_iter_any`, `reaches_iter_all`, `reaches_iter_position_from`,
   `reaches_iter_position`, `reaches_iter_try_fold_map`, `reaches_iter_try_fold_filter`, and
   `reaches_iter_try_fold_filterMap`.
3. **Container-coupled loop corollaries**: `reaches_iter_map_mut_zipper`,
   `reaches_iter_map_mut`, `reaches_iter_collect_vec`, `reaches_iter_try_collect_vec`,
   `reaches_iter_try_collect_vec_nil`, `reaches_iter_drop_elems`, and
   `reaches_iter_drop_elems_of_contract`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep VerifiedLibraries.RustStd.Pure

/-! ## Private Helper Lemmas -/

private theorem bv64_add_stride_step (base : BitVec 64) (elemSize n : Nat) :
    base + BitVec.ofNat 64 (elemSize * n) + BitVec.ofNat 64 elemSize =
      base + BitVec.ofNat 64 (elemSize * (n + 1)) := by
  have h : BitVec.ofNat 64 (elemSize * n) + BitVec.ofNat 64 elemSize =
      BitVec.ofNat 64 (elemSize * (n + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mul_succ, Nat.add_mod_mod, Nat.mod_add_mod]
  rw [BitVec.add_assoc, h]

private theorem foldl_snoc_map {T U : Type} (f : T → U) (done0 : List U) (rem : List T) :
    rem.foldl (fun acc x => acc ++ [f x]) done0 = done0 ++ rem.map f := by
  induction rem generalizing done0 with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, ih, List.append_assoc, List.singleton_append]

private theorem foldl_succ_count {T : Type} (k : Nat) (rem : List T) :
    rem.foldl (fun n _ => n + 1) k = k + rem.length := by
  induction rem generalizing k with
  | nil => simp
  | cons _ rest ih => simp only [List.foldl_cons, List.length_cons, ih]; omega

private theorem list_reverse_rec_on {T : Type} {motive : List T → Prop}
    (l : List T) (hnil : motive []) (hsnoc : ∀ init x, motive init → motive (init ++ [x])) :
    motive l := by
  have h : ∀ rev : List T, motive rev.reverse := by
    intro rev
    induction rev with
    | nil => exact hnil
    | cons x rest ih => rw [List.reverse_cons]; exact hsnoc rest.reverse x ih
  simpa only [List.reverse_reverse] using h l.reverse

private theorem entails_pure_intro_left {φ : Prop} {P : SepProp} (hφ : φ) : P ⊢ (⌜φ⌝ ∗ P) :=
  pure_sepConj_intro_left hφ (Entails.refl P)

private theorem reaches_elim_pure_mid {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B) post) :
    Reaches onExit pc (A ∗ ⌜φ⌝ ∗ B) post :=
  Reaches.mono_pre (P' := ⌜φ⌝ ∗ (A ∗ B)) (by sep_perm) (Reaches.pure_left h)

private theorem reaches_bind_loop_step {onExit : ProcessOutcome → Prop} {loopPc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {R : MachineRegs → SepProp}
    {post : BitVec 64 → SepProp}
    (h1 : Reaches onExit loopPc (ctx ∗ P) (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ R rb'))
    (h2 : ∀ rb', Reaches onExit loopPc (ctx ∗ regsOwn rb' ∗ R rb') post) :
    Reaches onExit loopPc (ctx ∗ P) post := by
  apply Reaches.dupl_pers
  refine Reaches.mono_pre (by sep_perm) (Reaches.bind (h1.frame_left ctx) ?_)
  intro pc1
  refine reaches_elim_pure_mid fun hpc => ?_
  subst hpc
  rw [sepExists_sepConj_right]
  exact Reaches.exists_left fun rb' => Reaches.mono_pre (by sep_perm) (h2 rb')

private theorem reaches_post_frame_exists {onExit : ProcessOutcome → Prop}
    {pc target : BitVec 64} {P R : SepProp} {Φ Ψ : MachineRegs → SepProp}
    (hbody : Reaches onExit pc P (fun pc' => ⌜pc' = target⌝ ∗ ∃ₛ rb', Φ rb'))
    (hpack : ∀ rb', Φ rb' ∗ R ⊢ Ψ rb') :
    Reaches onExit pc (P ∗ R) (fun pc' => ⌜pc' = target⌝ ∗ ∃ₛ rb', Ψ rb') := by
  refine Reaches.mono_post (fun pc' => ?_) (hbody.frame R)
  refine Entails.trans (Q := ⌜pc' = target⌝ ∗ ((∃ₛ rb', Φ rb') ∗ R)) (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  rw [sepExists_sepConj_left]
  exact sepExists_elim fun rb' => Entails.trans (hpack rb') (sepExists_intro Ψ rb')

private theorem sepExists_entails_lift_abi {rb0 rb : MachineRegs}
    {P : MachineRegs → SepProp} (h0 : AbiLoopPreserved rb0 rb) :
    (∃ₛ rb', ⌜AbiLoopPreserved rb rb'⌝ ∗ P rb') ⊢
      (∃ₛ rb', ⌜AbiLoopPreserved rb0 rb'⌝ ∗ P rb') := by
  refine sepExists_elim fun rb' => pure_sepConj_elim_left fun hstep => ?_
  exact Entails.trans (entails_pure_intro_left (h0.trans hstep))
    (sepExists_intro (fun r => ⌜AbiLoopPreserved rb0 r⌝ ∗ P r) rb')


/-! ## 1. Universal `try_fold` & `try_rfold` Machine-Code Loop Induction -/

/-- Universal machine-code loop-induction rule for Rust `Iterator::try_fold`: given an exit rule
    on `rem = []` (`hDone`) and a single-step body rule on `x :: rest` (`hStep`) that either
    short-circuits on `.break_ b` or loops back to `loopPc` on `.continue_ c'`, proves `Reaches`
    to `donePost (listTryFold f c rem)`. -/
theorem reaches_iter_try_fold {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (donePost (listTryFold f c rem)) := by
  intro rem
  induction rem with
  | nil => intro c rb; simpa only [listTryFold_nil] using hDone c rb
  | cons x rest ih =>
    intro c rb
    simp only [listTryFold_cons]
    have h1 := hStep c x rest rb
    cases hf : f c x with
    | break_ b => simpa only [hf] using h1
    | continue_ c' => simp only [hf] at h1; exact reaches_bind_loop_step h1 (ih c')

/-- Fixed-exit-PC specialization of `reaches_iter_try_fold` for loops exiting to a single `exitPc`
    with postcondition registers `rb'`. -/
theorem reaches_iter_try_fold_at {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc exitPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → MachineRegs → SepProp)
    (f : C → T → ControlFlow B C)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb)
        (fun pc' => ⌜pc' = exitPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ donePost (.continue_ c) rb'))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          match f c x with
          | .break_ b => ⌜pc' = exitPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ donePost (.break_ b) rb'
          | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (fun pc' => ⌜pc' = exitPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ donePost (listTryFold f c rem) rb') :=
  reaches_iter_try_fold onExit loopPc ctx inv
    (fun cf pc' => ⌜pc' = exitPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ donePost cf rb') f hDone hStep

/-- `AbiLoopPreserved`-threading variant of `reaches_iter_try_fold`: `hDone` and `hStep` only prove
    single-step `AbiLoopPreserved rb rb'`, and the rule automatically composes callee-saved + `x30`
    preservation across all iterations via `AbiLoopPreserved.trans`. -/
theorem reaches_iter_try_fold_abi {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp)
    (donePost : ControlFlow B C → BitVec 64 → MachineRegs → SepProp)
    (f : C → T → ControlFlow B C)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb)
        (fun pc' => ∃ₛ rb', ⌜AbiLoopPreserved rb rb'⌝ ∗ donePost (.continue_ c) pc' rb'))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          match f c x with
          | .break_ b => ∃ₛ rb', ⌜AbiLoopPreserved rb rb'⌝ ∗ donePost (.break_ b) pc' rb'
          | .continue_ c' =>
              ⌜pc' = loopPc⌝ ∗
                ∃ₛ rb', ⌜AbiLoopPreserved rb rb'⌝ ∗ regsOwn rb' ∗ inv c' rest rb')) :
    ∀ (rem : List T) (c : C) (rb0 : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb0 ∗ inv c rem rb0)
        (fun pc' =>
          ∃ₛ rb', ⌜AbiLoopPreserved rb0 rb'⌝ ∗ donePost (listTryFold f c rem) pc' rb') := by
  intro rem c rb0
  have hMain :=
    reaches_iter_try_fold onExit loopPc ctx
      (fun c rem rb => ⌜AbiLoopPreserved rb0 rb⌝ ∗ inv c rem rb)
      (fun cf pc' => ∃ₛ rb', ⌜AbiLoopPreserved rb0 rb'⌝ ∗ donePost cf pc' rb') f
      (fun c rb => by
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb) ∗ ⌜AbiLoopPreserved rb0 rb⌝ ∗ inv c [] rb)
          (by sep_perm) (reaches_elim_pure_mid fun hpres => ?_)
        exact Reaches.mono_post (fun _ => sepExists_entails_lift_abi hpres)
          (Reaches.mono_pre (by sep_perm) (hDone c rb)))
      (fun c x rest rb => by
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb) ∗ ⌜AbiLoopPreserved rb0 rb⌝ ∗ inv c (x :: rest) rb)
          (by sep_perm) (reaches_elim_pure_mid fun hpres => ?_)
        have h1 : Reaches onExit loopPc ((ctx ∗ regsOwn rb) ∗ inv c (x :: rest) rb) _ :=
          Reaches.mono_pre (by sep_perm) (hStep c x rest rb)
        cases hf : f c x with
        | break_ b =>
          simp only [hf] at h1
          exact Reaches.mono_post (fun _ => sepExists_entails_lift_abi hpres) h1
        | continue_ c' =>
          simp only [hf] at h1
          refine Reaches.mono_post (fun _ => sepConj_mono_right _ ?_) h1
          refine sepExists_elim fun rb' => pure_sepConj_elim_left fun hstep => ?_
          exact Entails.trans (entails_pure_intro_left (hpres.trans hstep))
            (Entails.trans (by sep_perm)
              (sepExists_intro
                (fun r => regsOwn r ∗ (⌜AbiLoopPreserved rb0 r⌝ ∗ inv c' rest r)) rb')))
      rem c rb0
  exact Reaches.mono_pre
    (Entails.trans (entails_pure_intro_left (AbiLoopPreserved.refl rb0)) (by sep_perm)) hMain

/-- Reverse (`DoubleEndedIterator::try_rfold` / `.rev()`) machine-code loop-induction rule,
    inducting from the back (`init ++ [x]`) and concluding `donePost (listTryRFold f c rem)`. -/
theorem reaches_iter_try_rfold {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c init x rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (init ++ [x]) rb)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' init rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (donePost (listTryRFold f c rem)) := by
  intro rem
  refine list_reverse_rec_on
    (motive := fun r => ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c r rb) (donePost (listTryRFold f c r)))
    rem ?_ ?_
  · intro c rb; simpa only [listTryRFold_nil] using hDone c rb
  · intro init x ih c rb
    rw [listTryRFold_snoc]
    have h1 := hStep c init x rb
    cases hf : f c x with
    | break_ b => simpa only [hf] using h1
    | continue_ c' => simp only [hf] at h1; exact reaches_bind_loop_step h1 (ih c')


/-! ## 2. Zero-Boilerplate Consumer & Adapter-Fusion Corollaries -/

/-- Non-short-circuiting `Iterator::fold` loop rule (`rem.foldl g c`). -/
theorem reaches_iter_fold {T C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : C → BitVec 64 → SepProp)
    (g : C → T → C)
    (hDone : ∀ c rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost c))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (g c x) rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb) (donePost (rem.foldl g c)) := by
  intro rem c rb
  have h := reaches_iter_try_fold (B := Empty) onExit loopPc ctx inv
    (fun cf pc' => match cf with | .break_ b => Empty.elim b | .continue_ c => donePost c pc')
    (fun c x => .continue_ (g c x)) hDone hStep rem c rb
  rwa [listTryFold_eq_foldl] at h

/-- `Iterator::for_each` loop rule (`Unit` accumulator). -/
theorem reaches_iter_for_each {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List T → MachineRegs → SepProp) (donePost : BitVec 64 → SepProp)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) donePost)
    (hStep : ∀ x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (x :: rest) rb)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv rem rb) donePost :=
  fun rem rb =>
    reaches_iter_fold onExit loopPc ctx (fun (_ : Unit) => inv) (fun (_ : Unit) => donePost)
      (fun _ _ => ()) (fun _ => hDone) (fun _ => hStep) rem () rb

/-- Short-circuiting `Iterator::find` loop rule (`rem.find? p`). -/
theorem reaches_iter_find {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List T → MachineRegs → SepProp) (donePost : Option T → BitVec 64 → SepProp)
    (p : T → Bool)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) (donePost none))
    (hStep : ∀ x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (x :: rest) rb)
        (fun pc' =>
          if p x then donePost (some x) pc'
          else ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv rem rb) (donePost (rem.find? p)) := by
  intro rem rb
  have h := reaches_iter_try_fold onExit loopPc ctx
    (fun (_ : Unit) => inv) (fun cf => donePost cf.breakValue?)
    (fun _ x => if p x then .break_ x else .continue_ ()) (fun _ => hDone)
    (fun _ x rest rb => by have hs := hStep x rest rb; cases hpx : p x <;> simpa [hpx] using hs)
    rem () rb
  rwa [listTryFold_find?] at h

/-- Short-circuiting `Iterator::any` loop rule (`rem.any p`). -/
theorem reaches_iter_any {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List T → MachineRegs → SepProp) (donePost : Bool → BitVec 64 → SepProp)
    (p : T → Bool)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) (donePost false))
    (hStep : ∀ x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (x :: rest) rb)
        (fun pc' =>
          if p x then donePost true pc'
          else ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv rem rb) (donePost (rem.any p)) := by
  intro rem rb
  have h := reaches_iter_try_fold onExit loopPc ctx
    (fun (_ : Unit) => inv) (fun cf => donePost cf.isBreak)
    (fun _ x => if p x then .break_ () else .continue_ ()) (fun _ => hDone)
    (fun _ x rest rb => by have hs := hStep x rest rb; cases hpx : p x <;> simpa [hpx] using hs)
    rem () rb
  rwa [listTryFold_any] at h

/-- Short-circuiting `Iterator::all` loop rule (`rem.all p`). -/
theorem reaches_iter_all {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List T → MachineRegs → SepProp) (donePost : Bool → BitVec 64 → SepProp)
    (p : T → Bool)
    (hDone : ∀ rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rb) (donePost true))
    (hStep : ∀ x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv (x :: rest) rb)
        (fun pc' =>
          if p x then ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv rest rb'
          else donePost false pc')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv rem rb) (donePost (rem.all p)) := by
  intro rem rb
  have h := reaches_iter_try_fold onExit loopPc ctx
    (fun (_ : Unit) => inv) (fun cf => donePost cf.isContinue)
    (fun _ x => if p x then .continue_ () else .break_ ()) (fun _ => hDone)
    (fun _ x rest rb => by have hs := hStep x rest rb; cases hpx : p x <;> simpa [hpx] using hs)
    rem () rb
  rwa [listTryFold_all] at h

/-- Generalized short-circuiting `Iterator::position` loop rule starting at offset `k`,
    concluding `donePost ((rem.findIdx? p).map (k + ·))`. -/
theorem reaches_iter_position_from {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : Nat → List T → MachineRegs → SepProp) (donePost : Option Nat → BitVec 64 → SepProp)
    (p : T → Bool)
    (hDone : ∀ idx rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv idx [] rb) (donePost none))
    (hStep : ∀ idx x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv idx (x :: rest) rb)
        (fun pc' =>
          if p x then donePost (some idx) pc'
          else ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (idx + 1) rest rb')) :
    ∀ (rem : List T) (k : Nat) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv k rem rb)
        (donePost ((rem.findIdx? p).map (k + ·))) := by
  intro rem k rb
  have h := reaches_iter_try_fold onExit loopPc ctx inv (fun cf => donePost cf.breakValue?)
    (fun i x => if p x then .break_ i else .continue_ (i + 1)) hDone
    (fun i x rest rb => by have hs := hStep i x rest rb; cases hpx : p x <;> simpa [hpx] using hs)
    rem k rb
  rwa [listTryFold_position_from] at h

/-- Short-circuiting `Iterator::position` loop rule starting at index `0` (`rem.findIdx? p`). -/
theorem reaches_iter_position {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : Nat → List T → MachineRegs → SepProp) (donePost : Option Nat → BitVec 64 → SepProp)
    (p : T → Bool)
    (hDone : ∀ idx rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv idx [] rb) (donePost none))
    (hStep : ∀ idx x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv idx (x :: rest) rb)
        (fun pc' =>
          if p x then donePost (some idx) pc'
          else ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (idx + 1) rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv 0 rem rb) (donePost (rem.findIdx? p)) := by
  intro rem rb
  simpa using reaches_iter_position_from onExit loopPc ctx inv donePost p hDone hStep rem 0 rb

/-- Adapter-fusion loop rule for `Iterator::map`: directly concludes
    `donePost (listTryFold f c (rem.map g))` when the loop body fuses `g` inline. -/
theorem reaches_iter_try_fold_map {T U B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → U → ControlFlow B C) (g : T → U)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          match f c (g x) with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (donePost (listTryFold f c (rem.map g))) := by
  intro rem c rb
  rw [listTryFold_map]
  exact reaches_iter_try_fold onExit loopPc ctx inv donePost (fun c x => f c (g x))
    hDone hStep rem c rb

/-- Adapter-fusion loop rule for `Iterator::filter`: directly concludes
    `donePost (listTryFold f c (rem.filter p))` when the loop skips elements with `p x = false`. -/
theorem reaches_iter_try_fold_filter {T B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → T → ControlFlow B C) (p : T → Bool)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          if p x then
            match f c x with
            | .break_ b => donePost (.break_ b) pc'
            | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb'
          else ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (donePost (listTryFold f c (rem.filter p))) := by
  intro rem c rb
  rw [listTryFold_filter]
  exact reaches_iter_try_fold onExit loopPc ctx inv donePost
    (fun c x => if p x then f c x else .continue_ c) hDone
    (fun c x rest rb => by have hs := hStep c x rest rb; cases hpx : p x <;> simpa [hpx] using hs)
    rem c rb

/-- Adapter-fusion loop rule for `Iterator::filter_map`: directly concludes
    `donePost (listTryFold f c (rem.filterMap g))`. -/
theorem reaches_iter_try_fold_filterMap {T U B C : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : C → List T → MachineRegs → SepProp) (donePost : ControlFlow B C → BitVec 64 → SepProp)
    (f : C → U → ControlFlow B C) (g : T → Option U)
    (hDone : ∀ c rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c [] rb) (donePost (.continue_ c)))
    (hStep : ∀ c x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c (x :: rest) rb)
        (fun pc' =>
          match g x with
          | none => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c rest rb'
          | some y =>
            match f c y with
            | .break_ b => donePost (.break_ b) pc'
            | .continue_ c' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv c' rest rb')) :
    ∀ (rem : List T) (c : C) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv c rem rb)
        (donePost (listTryFold f c (rem.filterMap g))) := by
  intro rem c rb
  rw [listTryFold_filterMap]
  exact reaches_iter_try_fold onExit loopPc ctx inv donePost
    (fun c x => match g x with | some y => f c y | none => .continue_ c) hDone
    (fun c x rest rb => by have hs := hStep c x rest rb; cases hgx : g x <;> simpa [hgx] using hs)
    rem c rb


/-! ## 3. Container-Coupled Loop Corollaries -/

/-- General zipper form of in-place mutable slice iteration (`for x in s.iter_mut() { *x = f(*x); }`)
    over `SliceIterMutAt`: automatically splits out `elemRep cur x`, frames the surrounding prefix
    and suffix, repacks `elemRep cur (f x)` with zero wand overhead, and finishes with
    `RustElemsAt elemSize elemRep base (done0 ++ rem.map f)`. -/
theorem reaches_iter_map_mut_zipper {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64) (f : T → T)
    (extra : BitVec 64 → List T → List T → MachineRegs → SepProp)
    (donePost : List T → BitVec 64 → SepProp)
    (hDone : ∀ done rb,
      base.toNat + elemSize * done.length < 2 ^ 63 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ extra (base + BitVec.ofNat 64 (elemSize * done.length)) done [] rb)
        (donePost done))
    (hStep : ∀ done x rest rb,
      base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63 →
      let cur := base + BitVec.ofNat 64 (elemSize * done.length)
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur done (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ elemRep cur (f x) ∗
            extra (cur + BitVec.ofNat 64 elemSize) (done ++ [f x]) rest rb')) :
    ∀ (rem done0 : List T) (cur : BitVec 64) (rb : MachineRegs),
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ SliceIterMutAt elemSize elemRep base cur done0 rem ∗
          extra cur done0 rem rb)
        (fun pc' =>
          RustElemsAt elemSize elemRep base (done0 ++ rem.map f) ∗
          donePost (done0 ++ rem.map f) pc') := by
  intro rem done0 cur rb
  have hcurPull :
      (ctx ∗ regsOwn rb ∗ SliceIterMutAt elemSize elemRep base cur done0 rem ∗
        extra cur done0 rem rb) ⊢
      ⌜cur = base + BitVec.ofNat 64 (elemSize * done0.length)⌝ := by
    unfold SliceIterMutAt
    refine Entails.trans
      (Q := ⌜cur = base + BitVec.ofNat 64 (elemSize * done0.length) ∧
          base.toNat + elemSize * (done0.length + rem.length) < 2 ^ 63⌝ ∗
        (ctx ∗ regsOwn rb ∗ RustElemsAt elemSize elemRep base done0 ∗
          RustElemsAt elemSize elemRep cur rem ∗ extra cur done0 rem rb))
      (by sep_perm) (pure_sepConj_elim_left fun h => pure_intro h.1)
  refine Reaches.assert_pure hcurPull fun hcur => ?_
  subst hcur
  have hLoop :=
    reaches_iter_fold onExit loopPc ctx
      (fun done rem rb =>
        SliceIterMutAt elemSize elemRep base (base + BitVec.ofNat 64 (elemSize * done.length))
          done rem ∗ extra (base + BitVec.ofNat 64 (elemSize * done.length)) done rem rb)
      (fun done pc' => RustElemsAt elemSize elemRep base done ∗ donePost done pc')
      (fun done x => done ++ [f x])
      (fun done rb => by
        let cur := base + BitVec.ofNat 64 (elemSize * done.length)
        have hbndPull :
            (ctx ∗ regsOwn rb ∗ SliceIterMutAt elemSize elemRep base cur done [] ∗
              extra cur done [] rb) ⊢
            ⌜base.toNat + elemSize * done.length < 2 ^ 63⌝ := by
          unfold SliceIterMutAt
          refine Entails.trans
            (Q := ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
                base.toNat + elemSize * (done.length + ([] : List T).length) < 2 ^ 63⌝ ∗
              (ctx ∗ regsOwn rb ∗ RustElemsAt elemSize elemRep base done ∗
                RustElemsAt elemSize elemRep cur ([] : List T) ∗ extra cur done [] rb))
            (by sep_perm) (pure_sepConj_elim_left fun h => pure_intro (by simpa using h.2))
        refine Reaches.assert_pure hbndPull fun hbnd => ?_
        exact Reaches.mono_pre
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ SliceIterMutAt.finish))) (by sep_perm))
          ((hDone done rb hbnd).frame_left (RustElemsAt elemSize elemRep base done)))
      (fun done x rest rb => by
        let cur := base + BitVec.ofNat 64 (elemSize * done.length)
        have hsplit : SliceIterMutAt elemSize elemRep base cur done (x :: rest) ⊢
            ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
              base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63⌝ ∗
            elemRep cur x ∗ RustElemsAt elemSize elemRep base done ∗
            RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest :=
          SliceIterMutAt.split_head
        refine Reaches.mono_pre
          (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsplit)))
            (by sep_perm : _ ⊢
              ⌜cur = base + BitVec.ofNat 64 (elemSize * done.length) ∧
                base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63⌝ ∗
              ((ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur done (x :: rest) rb) ∗
                (RustElemsAt elemSize elemRep base done ∗
                  RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest)))) ?_
        refine Reaches.pure_left fun ⟨hcur', hbnd⟩ => ?_
        refine reaches_post_frame_exists (hStep done x rest rb hbnd) fun rb' => ?_
        have hadv := SliceIterMutAt.advance_head (elemRep := elemRep) (f x) hcur' hbnd
        have hcurNext :
            cur + BitVec.ofNat 64 elemSize =
              base + BitVec.ofNat 64 (elemSize * (done ++ [f x]).length) := by
          simp only [List.length_append, List.length_singleton, cur]
          exact bv64_add_stride_step base elemSize done.length
        rw [← hcurNext]
        exact Entails.trans
          (Q := regsOwn rb' ∗
            ((elemRep cur (f x) ∗ RustElemsAt elemSize elemRep base done ∗
                RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest) ∗
              extra (cur + BitVec.ofNat 64 elemSize) (done ++ [f x]) rest rb'))
          (by sep_perm) (sepConj_mono_right _ (sepConj_mono_left _ hadv)))
      rem done0 rb
  rwa [foldl_snoc_map] at hLoop

/-- Whole-slice mutable map loop (`for x in s.iter_mut() { *x = f(*x); }`): starts directly from
    `RustElemsAt elemSize elemRep base xs` (at `done = []`) and finishes with
    `RustElemsAt elemSize elemRep base (xs.map f)`. -/
theorem reaches_iter_map_mut {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp) (base : BitVec 64) (f : T → T)
    (extra : BitVec 64 → List T → List T → MachineRegs → SepProp)
    (donePost : List T → BitVec 64 → SepProp)
    (hDone : ∀ done rb,
      base.toNat + elemSize * done.length < 2 ^ 63 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ extra (base + BitVec.ofNat 64 (elemSize * done.length)) done [] rb)
        (donePost done))
    (hStep : ∀ done x rest rb,
      base.toNat + elemSize * (done.length + (rest.length + 1)) < 2 ^ 63 →
      let cur := base + BitVec.ofNat 64 (elemSize * done.length)
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur done (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ elemRep cur (f x) ∗
            extra (cur + BitVec.ofNat 64 elemSize) (done ++ [f x]) rest rb')) :
    ∀ (xs : List T) (rb : MachineRegs),
      base.toNat + elemSize * xs.length < 2 ^ 63 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ RustElemsAt elemSize elemRep base xs ∗ extra base [] xs rb)
        (fun pc' => RustElemsAt elemSize elemRep base (xs.map f) ∗ donePost (xs.map f) pc') := by
  intro xs rb hbnd
  have h := reaches_iter_map_mut_zipper onExit loopPc ctx elemSize elemRep base f extra donePost
    hDone hStep xs [] base rb
  simp only [List.nil_append] at h
  exact Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (SliceIterMutAt.of_elems hbnd)))) h

/-- Collecting loop (`FromIterator::from_iter` / `Vec::extend`) consuming `rem : List T` and
    appending `g x : U` into an accumulator `acc : List U` (e.g. owned via `RustHOVecAt` or
    `RustHOVecBufOwn`), concluding `donePost (acc0 ++ rem.map g)`. -/
theorem reaches_iter_collect_vec {T U : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List U → List T → MachineRegs → SepProp) (donePost : List U → BitVec 64 → SepProp)
    (g : T → U)
    (hDone : ∀ acc rb, Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc [] rb) (donePost acc))
    (hStep : ∀ acc x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc (x :: rest) rb)
        (fun pc' => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (acc ++ [g x]) rest rb')) :
    ∀ (rem : List T) (acc0 : List U) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc0 rem rb)
        (donePost (acc0 ++ rem.map g)) := by
  intro rem acc0 rb
  have h := reaches_iter_try_fold_map (B := Empty) onExit loopPc ctx inv
    (fun cf pc' => match cf with | .break_ b => Empty.elim b | .continue_ acc => donePost acc pc')
    (fun acc y => .continue_ (acc ++ [y])) g hDone hStep rem acc0 rb
  rwa [listTryFold_collect] at h

/-- Short-circuiting fallible collection loop (`collect::<Result<Vec<U>, E>>` / `try_extend`)
    starting from prefix `acc0 : List U`, concluding `donePost` on `Except.ok (acc0 ++ ys)` or
    `Except.error e` (via `listTryFold_tryCollect_except_acc`). -/
theorem reaches_iter_try_collect_vec {T U E : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List U → List T → MachineRegs → SepProp)
    (donePost : Except E (List U) → BitVec 64 → SepProp)
    (g : T → Except E U)
    (hDone : ∀ acc rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc [] rb) (donePost (.ok acc)))
    (hStep : ∀ acc x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc (x :: rest) rb)
        (fun pc' =>
          match g x with
          | .error e => donePost (.error e) pc'
          | .ok y => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (acc ++ [y]) rest rb')) :
    ∀ (rem : List T) (acc0 : List U) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc0 rem rb)
        (donePost ((rem.mapM g).map (acc0 ++ ·))) := by
  intro rem acc0 rb
  have h := reaches_iter_try_fold onExit loopPc ctx inv (fun cf => donePost cf.toExcept)
    (fun acc x => match g x with | .error e => .break_ e | .ok y => .continue_ (acc ++ [y]))
    hDone
    (fun acc x rest rb => by have hs := hStep acc x rest rb; cases hgx : g x <;> simpa [hgx] using hs)
    rem acc0 rb
  exact (listTryFold_tryCollect_except_acc g acc0 rem) ▸ h

/-- Empty-prefix specialization of `reaches_iter_try_collect_vec` (`acc0 = []`), concluding
    `donePost (rem.mapM g)` directly via `listTryFold_tryCollect_except`. -/
theorem reaches_iter_try_collect_vec_nil {T U E : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (inv : List U → List T → MachineRegs → SepProp)
    (donePost : Except E (List U) → BitVec 64 → SepProp)
    (g : T → Except E U)
    (hDone : ∀ acc rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc [] rb) (donePost (.ok acc)))
    (hStep : ∀ acc x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv acc (x :: rest) rb)
        (fun pc' =>
          match g x with
          | .error e => donePost (.error e) pc'
          | .ok y => ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ inv (acc ++ [y]) rest rb')) :
    ∀ (rem : List T) (rb : MachineRegs),
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ inv [] rem rb) (donePost (rem.mapM g)) := by
  intro rem rb
  have h := reaches_iter_try_collect_vec onExit loopPc ctx inv donePost g hDone hStep rem [] rb
  have hmap : (rem.mapM g).map ([] ++ ·) = rem.mapM g := by cases rem.mapM g <;> rfl
  rwa [hmap] at h

/-- Element-by-element drop loop over `RustElemsAt elemSize elemRep base rem` (for
    `drop_glue<Vec<T>>`, `IntoIter<T>`, `Drain<T>`, etc.), reclaiming all `rem` elements into one
    contiguous `ptsToUninit base (elemSize * rem.length)`. -/
theorem reaches_iter_drop_elems {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64) (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (extra : BitVec 64 → List T → MachineRegs → SepProp) (donePost : BitVec 64 → BitVec 64 → SepProp)
    (hDone : ∀ endCur rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra endCur [] rb) (donePost endCur))
    (hStep : ∀ cur x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ ptsToUninit cur elemSize ∗
            extra (cur + BitVec.ofNat 64 elemSize) rest rb')) :
    ∀ (base : BitVec 64) (rem : List T) (rb : MachineRegs),
      elemSize * rem.length ≤ 2 ^ 64 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ RustElemsAt elemSize elemRep base rem ∗ extra base rem rb)
        (fun pc' =>
          ptsToUninit base (elemSize * rem.length) ∗
          donePost (base + BitVec.ofNat 64 (elemSize * rem.length)) pc') := by
  intro base rem rb h264
  have hLoop :=
    reaches_iter_fold onExit loopPc ctx
      (fun k rem' rb =>
        ⌜elemSize * (k + rem'.length) ≤ 2 ^ 64⌝ ∗ ptsToUninit base (elemSize * k) ∗
        RustElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * k)) rem' ∗
        extra (base + BitVec.ofNat 64 (elemSize * k)) rem' rb)
      (fun k pc' =>
        ptsToUninit base (elemSize * k) ∗ donePost (base + BitVec.ofNat 64 (elemSize * k)) pc')
      (fun k _ => k + 1)
      (fun k rb => by
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb) ∗ ⌜elemSize * (k + ([] : List T).length) ≤ 2 ^ 64⌝ ∗
            (ptsToUninit base (elemSize * k) ∗
              RustElemsAt elemSize elemRep (base + BitVec.ofNat 64 (elemSize * k)) ([] : List T) ∗
              extra (base + BitVec.ofNat 64 (elemSize * k)) [] rb))
          (by sep_perm) (reaches_elim_pure_mid fun _ => ?_)
        rw [RustElemsAt_nil]
        exact Reaches.mono_pre (by sep_perm)
          ((hDone (base + BitVec.ofNat 64 (elemSize * k)) rb).frame_left
            (ptsToUninit base (elemSize * k))))
      (fun k x rest rb => by
        let cur := base + BitVec.ofNat 64 (elemSize * k)
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb) ∗ ⌜elemSize * (k + (x :: rest).length) ≤ 2 ^ 64⌝ ∗
            (ptsToUninit base (elemSize * k) ∗ RustElemsAt elemSize elemRep cur (x :: rest) ∗
              extra cur (x :: rest) rb))
          (by sep_perm) (reaches_elim_pure_mid fun hbound => ?_)
        rw [RustElemsAt_cons]
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb ∗ elemRep cur x ∗ extra cur (x :: rest) rb) ∗
            (ptsToUninit base (elemSize * k) ∗
              RustElemsAt elemSize elemRep (cur + BitVec.ofNat 64 elemSize) rest))
          (by sep_perm) (reaches_post_frame_exists (hStep cur x rest rb) fun rb' => ?_)
        have hadd : elemSize * k + elemSize ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbound
          have hle : elemSize * (k + 1) ≤ elemSize * (k + (rest.length + 1)) :=
            Nat.mul_le_mul_left elemSize (by omega)
          rw [Nat.mul_succ] at hle; omega
        have hnextBound : elemSize * ((k + 1) + rest.length) ≤ 2 ^ 64 := by
          simp only [List.length_cons] at hbound
          have heq : k + 1 + rest.length = k + (rest.length + 1) := by omega
          rwa [heq]
        have hcurNext : cur + BitVec.ofNat 64 elemSize = base + BitVec.ofNat 64 (elemSize * (k + 1)) :=
          bv64_add_stride_step base elemSize k
        have huninit : (ptsToUninit base (elemSize * k) ∗ ptsToUninit cur elemSize) =
            ptsToUninit base (elemSize * (k + 1)) := by
          rw [← ptsToUninit_add hadd, Nat.mul_succ]
        rw [← hcurNext, ← huninit]
        exact Entails.trans (entails_pure_intro_left hnextBound) (by sep_perm))
      rem 0 rb
  rw [foldl_succ_count, Nat.zero_add] at hLoop
  have hzero : elemSize * 0 = 0 := Nat.mul_zero elemSize
  have hcur0 : base + BitVec.ofNat 64 (elemSize * 0) = base := by
    rw [hzero]; exact BitVec.add_zero base
  rw [hcur0, hzero, ptsToUninit_zero] at hLoop
  exact Reaches.mono_pre (Entails.trans (entails_pure_intro_left h264) (by sep_perm)) hLoop

/-- Convenience corollary of `reaches_iter_drop_elems` when each iteration invokes a
    `DropAtomContract` (`drop_in_place<T>`) via `AbiCallOk`: splits each step into pre-call setup
    landing at `dropPc` (`hBeforeCall`), automatic invocation of `hDrop.call_ok`, and post-call
    loop-latch continuation from `rb1.x30` (`hAfterCall`), framing `pool` and reclaiming the entire
    array into `ptsToUninit base (elemSize * rem.length)`. -/
theorem reaches_iter_drop_elems_of_contract {T : Type}
    (onExit : ProcessOutcome → Prop) (loopPc dropPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (elemSize : Nat) (elemRep : BitVec 64 → T → SepProp)
    (pool : SepProp) (stackNeed cap : Nat) (hcap : stackNeed ≤ cap)
    (hDrop : DropAtomContract elemSize elemRep onExit ctx dropPc pool stackNeed)
    (extra mid : BitVec 64 → List T → MachineRegs → SepProp)
    (donePost : BitVec 64 → BitVec 64 → SepProp)
    (hDone : ∀ endCur rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra endCur [] rb) (donePost endCur))
    (hBeforeCall : ∀ cur x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra cur (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = dropPc⌝ ∗ ∃ₛ rb1,
            ⌜rb1.x0 = cur ∧ rb1.sp.toNat % 16 = 0⌝ ∗
            regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1))
    (hAfterCall : ∀ cur x rest rb1 rb2,
      rb1.x0 = cur → rb1.sp.toNat % 16 = 0 → CalleeSavedPreserved rb1 rb2 →
      Reaches onExit rb1.x30 (ctx ∗ regsOwn rb2 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb3,
            regsOwn rb3 ∗ extra (cur + BitVec.ofNat 64 elemSize) rest rb3)) :
    ∀ (base : BitVec 64) (rem : List T) (rb : MachineRegs),
      elemSize * rem.length ≤ 2 ^ 64 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ RustElemsAt elemSize elemRep base rem ∗ pool ∗ extra base rem rb)
        (fun pc' =>
          ptsToUninit base (elemSize * rem.length) ∗ pool ∗
          donePost (base + BitVec.ofNat 64 (elemSize * rem.length)) pc') := by
  intro base rem rb h264
  have h := reaches_iter_drop_elems onExit loopPc ctx elemSize elemRep
    (fun cur rem rb => pool ∗ extra cur rem rb)
    (fun endCur pc' => pool ∗ donePost endCur pc')
    (fun endCur rb => Reaches.mono_pre (by sep_perm) ((hDone endCur rb).frame_left pool))
    (fun cur x rest rb => by
      apply Reaches.dupl_pers
      have h1 := (hBeforeCall cur x rest rb).frame_left (ctx ∗ elemRep cur x ∗ pool)
      refine Reaches.mono_pre (by sep_perm) (Reaches.bind h1 ?_)
      intro pc1
      refine reaches_elim_pure_mid fun hpc1 => ?_
      subst hpc1
      rw [sepExists_sepConj_right]
      refine Reaches.exists_left fun rb1 => reaches_elim_pure_mid fun ⟨hx0, hsp⟩ => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ (elemRep cur x ∗ pool ∗ regsOwn rb1 ∗ StackBelow rb1.sp cap ∗
          mid cur (x :: rest) rb1)) (by sep_perm) ?_
      apply Reaches.dupl_pers
      have h2 := (hDrop.call_ok cur x rb1 cap hsp hcap).frame_left (ctx ∗ mid cur (x :: rest) rb1)
      simp only [] at h2
      refine Reaches.mono_pre
        (Entails.trans (entails_pure_intro_left hx0) (by sep_perm)) (Reaches.bind h2 ?_)
      intro pc2
      refine reaches_elim_pure_mid fun hpc2 => ?_
      subst hpc2
      rw [sepExists_sepConj_right]
      refine Reaches.exists_left fun rb2 => reaches_elim_pure_mid fun hcs => ?_
      refine Reaches.mono_pre
        (P' := (ctx ∗ regsOwn rb2 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1) ∗
          (ptsToUninit cur elemSize ∗ pool))
        (by sep_perm)
        (reaches_post_frame_exists (hAfterCall cur x rest rb1 rb2 hx0 hsp hcs) fun _ => by
          sep_perm))
    base rem rb h264
  exact Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun _ => by sep_perm) h)


end VerifiedLibraries.RustStd

end
