/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib
import VerifiedLibraries.RustStd.Proofs.Pure.IterPure
import VerifiedLibraries.RustStd.Proofs.Focus
import VerifiedLibraries.RustStd.Proofs.Containers.ElemRep
import VerifiedLibraries.RustStd.Proofs.Collections.SwissTableAt
import VerifiedLibraries.RustStd.Proofs.Iter.Cursor
import VerifiedLibraries.RustStd.Proofs.Iter.LoopRules
import VerifiedLibraries.RustStd.Proofs.Iter.Outlined
import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
import VerifiedLibraries.RustStd.Proofs.Alloc.VecDropTemplates

/-!
# End-to-End Smoke & Regression Tests for RustStd Generics, Focus, Iterators & Templates

Exercises cross-module API compositions across all nine new `VerifiedLibraries/RustStd` modules:
1. Nested `ContainerFocus.compose` (`SwissTableAt` storing `RustHOVecAtPtr` values)
2. Pure `IterPure` adapter fusion (`filter |> map |> find?` → single `listTryFold`)
3. Zero-wand `SliceIterMutAt` zipper + `reaches_iter_map_mut` over `RustElemsAt`
4. Nested `Vec<Vec<u8>>` drop composition (`vec_drop_u8_to_dropContract` + `reaches_iter_drop_elems_of_contract`)
5. Outlined `Iterator::next` loop bridge (`OutlinedIterContract` + `iterRetOptionU64` → `reaches_outlined_iter_try_fold`)
6. Parametric `RawVec::grow_one` and `drop_in_place<Vec<T>>` byte regressions and HO instantiations
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.Testing.GenericsIterSmoke

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
  VerifiedLibraries.RustStd VerifiedLibraries.RustStd.Pure VerifiedLibraries.RustStd.Collections

/-! ## 1. Nested `ContainerFocus.compose` (`map.get_mut(k).get_mut(i)`) -/

private theorem rustHOVecAtPtr_lookup_acc {T : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemRep : BitVec 64 → T → SepProp}
    {vecPtr : BitVec 64} {cap : Nat} {bufPtr : BitVec 64} {xs : List T} {maxReq : Nat}
    (i : Nat) (hi : i < xs.length) :
    RustHOVecAtPtr block elemSize elemRep vecPtr cap bufPtr xs maxReq ⊢
      ContainerFocus elemRep
        (fun ys => RustHOVecAtPtr block elemSize elemRep vecPtr cap bufPtr ys maxReq)
        (xs.set i)
        (bufPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  let header : SepProp :=
    ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length)
  let elemPtr : BitVec 64 := bufPtr + BitVec.ofNat 64 (elemSize * i)
  let bufWand : SepProp :=
    ∀ₛ y, elemRep elemPtr y -∗
      RustHOVecBufOwn block elemSize elemRep cap bufPtr (xs.set i y) maxReq
  refine ContainerFocus.intro (R := header ∗ bufWand) ?_ ?_
  · refine Entails.trans ?_ (Entails.of_eq (by sep_perm :
        (header ∗ (elemRep elemPtr (xs[i]'hi) ∗ bufWand)) =
        (elemRep elemPtr (xs[i]'hi) ∗ (header ∗ bufWand))))
    refine Entails.trans ?_ (sepConj_mono_right header (RustHOVecBufOwn.lookup_acc i hi))
    unfold RustHOVecAtPtr
    dsimp only [header]
    exact Entails.of_eq (by sep_perm)
  · intro y'
    refine Entails.trans
      (Entails.of_eq (by sep_perm :
        ((header ∗ bufWand) ∗ elemRep elemPtr y') =
        (header ∗ (elemRep elemPtr y' ∗ bufWand)))) ?_
    refine Entails.trans
      (sepConj_mono_right header
        (ContainerFocus.close elemRep
          (fun ys => RustHOVecBufOwn block elemSize elemRep cap bufPtr ys maxReq)
          (xs.set i) elemPtr y')) ?_
    unfold RustHOVecAtPtr
    rw [List.length_set]
    dsimp only [header]
    exact Entails.of_eq (by sep_perm)

private theorem smoke_swissTable_vec_nested_focus {K T : Type}
    (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign keyOff valOff elemSize : Nat)
    (hash : K → BitVec 64)
    (keyRep : BitVec 64 → K → SepProp)
    (elemRep : BitVec 64 → T → SepProp)
    (ctrlPtr bufPtr : BitVec 64) (cap maxReq : Nat)
    (st : SwissTable.SwissTableState K (List T))
    {idx i : Nat} {k : K} {xs : List T}
    (hget : st.entries[idx]? = some (.full k xs))
    (hi : i < xs.length) :
    let valRep : BitVec 64 → List T → SepProp :=
      fun vecPtr ys => RustHOVecAtPtr block elemSize elemRep vecPtr cap bufPtr ys maxReq
    let tableRep : SwissTable.SwissTableState K (List T) → SepProp :=
      SwissTableAt block bucketSize bucketAlign hash
        (kvEntryRep keyOff valOff keyRep valRep) ctrlPtr
    tableRep st ⊢
      ContainerFocus elemRep tableRep
        (fun y' => st.setValAt idx k (xs.set i y'))
        (bufPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) := by
  intro valRep tableRep
  exact Entails.trans
    (swissTableAt_val_lookup_acc block bucketSize bucketAlign keyOff valOff hash
      keyRep valRep (fun _ => emp) ctrlPtr st hget)
    (ContainerFocus.compose (rustHOVecAtPtr_lookup_acc i hi))

private theorem smoke_swissTable_vec_nested_focus_update {K T : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (block : BitVec 64 → Nat → SepProp)
    (bucketSize bucketAlign keyOff valOff elemSize : Nat)
    (hash : K → BitVec 64)
    (keyRep : BitVec 64 → K → SepProp)
    (elemRep : BitVec 64 → T → SepProp)
    (ctrlPtr bufPtr : BitVec 64) (cap maxReq : Nat)
    (st : SwissTable.SwissTableState K (List T))
    {idx i : Nat} {k : K} {xs : List T} (y' : T)
    (hget : st.entries[idx]? = some (.full k xs))
    (hi : i < xs.length)
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc
      (elemRep (bufPtr + BitVec.ofNat 64 (elemSize * i)) (xs[i]'hi) ∗ F)
      (fun pc' => elemRep (bufPtr + BitVec.ofNat 64 (elemSize * i)) y' ∗ Q pc')) :
    let valRep : BitVec 64 → List T → SepProp :=
      fun vecPtr ys => RustHOVecAtPtr block elemSize elemRep vecPtr cap bufPtr ys maxReq
    let tableRep : SwissTable.SwissTableState K (List T) → SepProp :=
      SwissTableAt block bucketSize bucketAlign hash
        (kvEntryRep keyOff valOff keyRep valRep) ctrlPtr
    Reaches onExit pc
      (tableRep st ∗ F)
      (fun pc' => tableRep (st.setValAt idx k (xs.set i y')) ∗ Q pc') := by
  intro valRep tableRep
  refine Reaches.mono_pre ?_
    (ContainerFocus.reaches_update
      (containerRep := tableRep)
      (update := fun v' => st.setValAt idx k (xs.set i v')) hbody)
  exact sepConj_mono_left F
    (smoke_swissTable_vec_nested_focus block bucketSize bucketAlign keyOff valOff elemSize
      hash keyRep elemRep ctrlPtr bufPtr cap maxReq st hget hi)

/-! ## 2. Pure `IterPure` Adapter Fusion Composition -/

private theorem smoke_iter_filter_map_find_fusion {T U : Type}
    (p : T → Bool) (g : T → U) (q : U → Bool) (xs : List T) :
    ((xs.filter p).map g).find? q =
      (listTryFold
        (fun _ x => if p x then (if q (g x) then .break_ (g x) else .continue_ ()) else .continue_ ())
        () xs).breakValue? := by
  rw [← listTryFold_find? q ((xs.filter p).map g)]
  rw [listTryFold_map]
  rw [listTryFold_filter]

private theorem smoke_iter_filter_map_find_eval :
    ((([1, 2, 3, 4, 5, 6] : List Nat).filter (fun x => x % 2 == 0)).map (fun x => x * 10)).find?
      (fun y => y > 30) = some 40 := by
  decide

/-! ## 3. Zero-Wand `SliceIterMutAt` + `reaches_iter_map_mut` -/

private theorem smoke_slice_iter_mut_step
    (base cur : BitVec 64) (done : List (BitVec 64)) (x : BitVec 64) (rest : List (BitVec 64))
    (f : BitVec 64 → BitVec 64)
    (hupd : ptsToU64 cur .full x ⊢ ptsToU64 cur .full (f x)) :
    SliceIterMutAt 8 (fun p v => ptsToU64 p .full v) base cur done (x :: rest) ⊢
      SliceIterMutAt 8 (fun p v => ptsToU64 p .full v) base (cur + 8#64) (done ++ [f x]) rest := by
  refine Entails.trans SliceIterMutAt.split_head ?_
  rw [← sepConj_pure_swap]
  refine pure_sepConj_elim_right ?_
  intro ⟨hcur, hbnd⟩
  refine Entails.trans ?_ (SliceIterMutAt.advance_head (f x) hcur hbnd)
  exact sepConj_mono_left _ hupd

private theorem smoke_reaches_iter_map_mut_u64
    (onExit : ProcessOutcome → Prop) (loopPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (base : BitVec 64) (f : BitVec 64 → BitVec 64)
    (extra : BitVec 64 → List (BitVec 64) → List (BitVec 64) → MachineRegs → SepProp)
    (donePost : List (BitVec 64) → BitVec 64 → SepProp)
    (hDone : ∀ done rb,
      base.toNat + 8 * done.length < 2 ^ 63 →
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ extra (base + BitVec.ofNat 64 (8 * done.length)) done [] rb)
        (donePost done))
    (hStep : ∀ done x rest rb,
      base.toNat + 8 * (done.length + (rest.length + 1)) < 2 ^ 63 →
      let cur := base + BitVec.ofNat 64 (8 * done.length)
      Reaches onExit loopPc
        (ctx ∗ regsOwn rb ∗ ptsToU64 cur .full x ∗ extra cur done (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb',
            regsOwn rb' ∗ ptsToU64 cur .full (f x) ∗
            extra (cur + 8#64) (done ++ [f x]) rest rb'))
    (xs : List (BitVec 64)) (rb : MachineRegs)
    (hbnd : base.toNat + 8 * xs.length < 2 ^ 63) :
    Reaches onExit loopPc
      (ctx ∗ regsOwn rb ∗ RustElemsAt 8 (fun p v => ptsToU64 p .full v) base xs ∗ extra base [] xs rb)
      (fun pc' =>
        RustElemsAt 8 (fun p v => ptsToU64 p .full v) base (xs.map f) ∗
        donePost (xs.map f) pc') :=
  reaches_iter_map_mut onExit loopPc ctx 8 (fun p v => ptsToU64 p .full v) base f
    extra donePost hDone hStep xs rb hbnd

/-! ## 4. Nested `Vec<Vec<u8>>` Drop Composition -/

private theorem smoke_nested_vec_u8_drop {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecDeallocOps B onExit pl)
    (dropAtom : CodeAtom) (hok : VecDropU8AtomOk ops.deallocTarget dropAtom)
    (hven : ∀ off, pl.veneerAt dropAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded dropAtom pl)
    (loopPc : BitVec 64) (cap : Nat) (hcap : ops.deallocStackNeed ≤ cap)
    (extra mid : BitVec 64 → List (List (BitVec 8)) → MachineRegs → SepProp)
    (donePost : BitVec 64 → BitVec 64 → SepProp)
    (hDone : ∀ endCur rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra endCur [] rb) (donePost endCur))
    (hBeforeCall : ∀ cur x rest rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ extra cur (x :: rest) rb)
        (fun pc' =>
          ⌜pc' = pl.atomAddr dropAtom.id⌝ ∗ ∃ₛ rb1,
            ⌜rb1.x0 = cur ∧ rb1.sp.toNat % 16 = 0⌝ ∗
            regsOwn rb1 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1))
    (hAfterCall : ∀ cur x rest rb1 rb2,
      rb1.x0 = cur → rb1.sp.toNat % 16 = 0 → CalleeSavedPreserved rb1 rb2 →
      Reaches onExit rb1.x30 (ctx ∗ regsOwn rb2 ∗ StackBelow rb1.sp cap ∗ mid cur (x :: rest) rb1)
        (fun pc' =>
          ⌜pc' = loopPc⌝ ∗ ∃ₛ rb3,
            regsOwn rb3 ∗ extra (cur + 24#64) rest rb3))
    (base : BitVec 64) (vecs : List (List (BitVec 8))) (rb : MachineRegs)
    (hlen : 24 * vecs.length ≤ 2 ^ 64) :
    let vecU8Rep : BitVec 64 → List (BitVec 8) → SepProp :=
      fun vecPtr xs => RustHOVecAt ops.Block 1 (fun p b => ptsTo p .full [b]) vecPtr xs
    Reaches onExit loopPc
      (ctx ∗ regsOwn rb ∗ RustElemsAt 24 vecU8Rep base vecs ∗
        (∃ₛ b : B, ops.Heap b) ∗ extra base vecs rb)
      (fun pc' =>
        ptsToUninit base (24 * vecs.length) ∗ (∃ₛ b : B, ops.Heap b) ∗
        donePost (base + BitVec.ofNat 64 (24 * vecs.length)) pc') := by
  intro vecU8Rep
  have hDrop :
      DropAtomContract 24 vecU8Rep onExit ctx (pl.atomAddr dropAtom.id)
        (∃ₛ b : B, ops.Heap b) ops.deallocStackNeed :=
    vec_drop_u8_to_dropContract ops dropAtom hok hven
      (fun p b => ptsTo p .full [b])
      (fun p b => ptsTo_uninit_of_full p [b])
      Mallocng.Pure.MAX_MALLOC_REQ hops_ctx hcode
  exact reaches_iter_drop_elems_of_contract onExit loopPc (pl.atomAddr dropAtom.id) ctx
    24 vecU8Rep (∃ₛ b : B, ops.Heap b) ops.deallocStackNeed cap hcap hDrop
    extra mid donePost hDone hBeforeCall hAfterCall base vecs rb hlen

/-! ## 5. Outlined `Iterator::next` → `reaches_outlined_iter_try_fold` -/

private theorem smoke_outlined_iter_try_fold_u64
    (onExit : ProcessOutcome → Prop) (loopPc nextPc afterNextPc : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (iterRep : BitVec 64 → List (BitVec 64) → SepProp)
    (stackNeed : Nat) (selfPtr : BitVec 64)
    (hNext : OutlinedIterContract iterRep iterRetOptionU64 onExit ctx nextPc stackNeed)
    (accInv callFrame : BitVec 64 → MachineRegs → SepProp)
    (donePost : ControlFlow (BitVec 64) (BitVec 64) → BitVec 64 → SepProp)
    (f : BitVec 64 → BitVec 64 → ControlFlow (BitVec 64) (BitVec 64) :=
      fun acc x => if x == 0#64 then .break_ acc else .continue_ (acc + x))
    (hPreCall : ∀ c rem rb,
      Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
        (fun pc' => ⌜pc' = nextPc⌝ ∗ ∃ₛ rbCall cap,
          ⌜rbCall.x0 = selfPtr ∧ rbCall.spAligned = true ∧
            stackNeed ≤ cap ∧ rbCall.x30 = afterNextPc⌝ ∗
          regsOwn rbCall ∗ StackBelow rbCall.sp cap ∗ iterRep selfPtr rem ∗ callFrame c rbCall))
    (hAfterNone : ∀ c rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr [] ∗ iterRetOptionU64 rbRet none ∗ callFrame c rbCall)
        (donePost (.continue_ c)))
    (hAfterSome : ∀ c x rest rbCall rbRet cap,
      rbCall.x0 = selfPtr → rbCall.spAligned = true → stackNeed ≤ cap →
      rbCall.x30 = afterNextPc → CalleeSavedPreserved rbCall rbRet →
      Reaches onExit afterNextPc
        (ctx ∗ regsOwn rbRet ∗ StackBelow rbCall.sp cap ∗
          iterRep selfPtr rest ∗ iterRetOptionU64 rbRet (some x) ∗ callFrame c rbCall)
        (fun pc' =>
          match f c x with
          | .break_ b => donePost (.break_ b) pc'
          | .continue_ c' =>
              ⌜pc' = loopPc⌝ ∗ ∃ₛ rb', regsOwn rb' ∗ iterRep selfPtr rest ∗ accInv c' rb'))
    (rem : List (BitVec 64)) (c : BitVec 64) (rb : MachineRegs) :
    Reaches onExit loopPc (ctx ∗ regsOwn rb ∗ iterRep selfPtr rem ∗ accInv c rb)
      (donePost (listTryFold f c rem)) :=
  reaches_outlined_iter_try_fold onExit loopPc nextPc afterNextPc ctx
    iterRep iterRetOptionU64 stackNeed selfPtr hNext accInv callFrame donePost
    f hPreCall hAfterNone
    (fun c x rest rbCall rbRet cap h1 h2 h3 h4 h5 => by
      have h := hAfterSome c x rest rbCall rbRet cap h1 h2 h3 h4 h5
      cases hfx : f c x <;> simpa [hfx] using h)
    rem c rb

/-! ## 6. Parametric Template Byte Regressions & Higher-Order Instantiations -/

private theorem smoke_crate_grow_one_slice_u8_bytes :
    let bs := crateGrowOneTemplateBytes ⟨16, 8, 4⟩
    bs.length = 104 ∧
    word32OfBytesLE bs 0x14 = 0x52800088#32 ∧
    word32OfBytesLE bs 0x18 = 0x52800102#32 ∧
    word32OfBytesLE bs 0x1c = 0x52800203#32 ∧
    word32OfBytesLE bs 0x28 = 0xf100113f#32 := by
  decide

private theorem smoke_std_grow_one_vec_u8_bytes :
    let bs := stdGrowOneTemplateBytes ⟨24, 8, 4⟩
    bs.length = 104 ∧
    word32OfBytesLE bs 0x14 = 0x52800088#32 ∧
    word32OfBytesLE bs 0x20 = 0x52800104#32 ∧
    word32OfBytesLE bs 0x24 = 0x52800305#32 ∧
    word32OfBytesLE bs 0x2c = 0xf100113f#32 := by
  decide

private theorem smoke_std_grow_one_ptr_and_entry_bytes :
    let bsPtr := stdGrowOneTemplateBytes ⟨8, 8, 4⟩
    let bsEntry := stdGrowOneTemplateBytes ⟨4, 2, 4⟩
    bsPtr.length = 104 ∧
    word32OfBytesLE bsPtr 0x14 = 0x52800088#32 ∧
    word32OfBytesLE bsPtr 0x20 = 0x52800104#32 ∧
    word32OfBytesLE bsPtr 0x24 = 0x52800105#32 ∧
    word32OfBytesLE bsPtr 0x2c = 0xf100113f#32 ∧
    bsEntry.length = 104 ∧
    word32OfBytesLE bsEntry 0x20 = 0x52800044#32 ∧
    word32OfBytesLE bsEntry 0x24 = 0x52800085#32 := by
  decide

private theorem smoke_vec_drop_u8_bytes :
    vecDropU8TemplateBytes.length = 24 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x00 = 0xf9400001#32 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x04 = 0xb4000081#32 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x08 = 0xf9400400#32 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x0c = 0x52800022#32 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x10 = 0x14000000#32 ∧
    word32OfBytesLE vecDropU8TemplateBytes 0x14 = 0xd65f03c0#32 := by
  decide

private theorem smoke_vec_drop_pow2_u64_bytes :
    let bs := vecDropPow2TemplateBytes ⟨3, 8⟩
    bs.length = 28 ∧
    word32OfBytesLE bs 0x0c = 0xd37df021#32 ∧
    word32OfBytesLE bs 0x10 = 0x52800102#32 := by
  decide

private theorem smoke_crate_grow_one_ho_fresh_inst {B T : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (fgAtom goAtom : CodeAtom)
    (hok : CrateGrowOneTemplateAtomsOk ⟨16, 8, 4⟩ fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (elemRep : BitVec 64 → T → SepProp)
    (selfPtr oldPtr : BitVec 64) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOFreshPoolSpec ops ⟨16, 8, 4⟩ elemRep selfPtr oldPtr b) :=
  crate_grow_one_template_ho_fresh_atom_ok ops ⟨16, 8, 4⟩
    (by simp [RawVecGrowOneParams.Valid, Pure.IsPow2Align16]) (by decide)
    fgAtom goAtom hok hven_fg hven_go elemRep selfPtr oldPtr b
    Mallocng.Pure.MAX_MALLOC_REQ hops_ctx hcode_fg hcode_go

private theorem smoke_std_grow_one_ho_flat_inst {B : Type}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (fgAtom goAtom : CodeAtom)
    (hok : StdGrowOneTemplateAtomsOk ⟨8, 8, 4⟩ fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List (BitVec 64)) (b : B)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecGrowOneHOPoolSpec ops ⟨8, 8, 4⟩ (fun addr x => ptsTo addr .full (Arm64.leBytes64 x))
        selfPtr oldPtr oldCap xs b) :=
  std_grow_one_template_ho_flat_atom_ok ops ⟨8, 8, 4⟩
    (by simp [RawVecGrowOneParams.Valid, Pure.IsPow2Align16]) (by decide)
    fgAtom goAtom hok hven_fg hven_go Arm64.leBytes64 (fun x => by simp [Arm64.leBytes64])
    selfPtr oldPtr oldCap xs b Mallocng.Pure.MAX_MALLOC_REQ hops_ctx hcode_fg hcode_go

end VerifiedLibraries.RustStd.Testing.GenericsIterSmoke
