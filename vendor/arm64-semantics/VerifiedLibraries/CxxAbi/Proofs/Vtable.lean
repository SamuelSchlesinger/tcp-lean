/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Sep.Array
public import ProofLib.ABI.RodataReloc

import ProofLib.BV.MemEval
import ProofLib.Sep.Tactics

/-!
# Itanium C++ ABI Vtable, Polymorphic Object, & Virtual-Dispatch Abstractions (`VerifiedLibraries.CxxAbi.Proofs.Vtable`)

Reusable, layout-parametric separation-logic predicates and lemmas for single- and
multiple-inheritance Itanium C++ ABI objects compiled under `-fno-rtti`:

1. `CxxVtableAt`: read-only/fractional array of 8-byte virtual-method function pointers starting
   at a vtable address point `vtablePtr` (slot `i` at `vtablePtr + 8 * i`), with `SepPersistent`
   and `SepNoStop` instances, persistent slot lookup (`cxxVtableAt_slot_lookup`), fractional
   borrow (`cxxVtableAt_slot_focus`), and `.data.rel.ro` / `.rodata` relocation bridges
   (`cxxVtableAt_of_rodataAtomLoaded`, `cxxVtableAt_of_rodataAtomLoaded_syms`,
   `cxxVtableAt_of_rodataAtomLoaded_subslice`).
2. `CxxVtableHeaderAt` & `CxxFullVtableAt`: the 16-byte Itanium vtable header (`[vtablePtr - 16]`
   offset-to-top, `[vtablePtr - 8]` RTTI pointer = `0` under `-fno-rtti`) paired with `CxxVtableAt`.
3. `CxxObjWithVptrAt`: polymorphic object holding its 8-byte `vptr` at offset `0` and a
   parametric payload representation `bodyRep objPtr val` covering fields at offsets `≥ 8`.
4. `CxxBaseFocus`: self-contained ramified-frame base-class subobject focus supporting primary
   and secondary inheritance upcasts, nested composition (`CxxBaseFocus.compose`), and `Reaches`
   mutation lifting (`CxxBaseFocus.reaches_update`).
5. `CxxVirtualMethodSpec`, `cxx_vcall_slot_ok`, and `cxx_vtailcall_slot_ok`: generic indirect
   virtual-call (`ldr x_v, [rObj]; ldr x_fn, [x_v, #(8 * i)]; blr/br x_fn`) lifting rules.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Itanium C++ ABI Vtable Predicates -/

/-- Read-only/fractional array of 8-byte virtual-method function pointers starting at an Itanium
    C++ ABI vtable address point `vtablePtr` (immediately after the `-16` offset-to-top and `-8`
    RTTI header words), placing virtual slot `i` at `vtablePtr + 8 * i`. -/
@[expose] def CxxVtableAt (vtablePtr : BitVec 64) (dq : Dfrac)
    (slots : List (BitVec 64)) : SepProp :=
  PtsToU64Array vtablePtr dq slots

/-- Itanium C++ ABI 16-byte vtable prefix immediately before address point `vtablePtr`:
    `offsetToTop` at `[vtablePtr - 16]` and `rttiPtr` (`0#64` under `-fno-rtti`) at `[vtablePtr - 8]`. -/
@[expose] def CxxVtableHeaderAt (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop : BitVec 64 := 0#64) (rttiPtr : BitVec 64 := 0#64) : SepProp :=
  ptsToU64 (vtablePtr - 16#64) dq offsetToTop ∗ ptsToU64 (vtablePtr - 8#64) dq rttiPtr

/-- Full Itanium C++ ABI vtable at address point `vtablePtr`: 16-byte header (`offsetToTop`,
    `rttiPtr`) plus virtual-method function-pointer array `slots`. -/
@[expose] def CxxFullVtableAt (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop rttiPtr : BitVec 64) (slots : List (BitVec 64)) : SepProp :=
  CxxVtableHeaderAt vtablePtr dq offsetToTop rttiPtr ∗ CxxVtableAt vtablePtr dq slots

/-- Persistent instance for a read-only (`.discarded`) `CxxVtableAt`. -/
instance cxxVtableAt_persist (vtablePtr : BitVec 64) (slots : List (BitVec 64)) :
    SepPersistent (CxxVtableAt vtablePtr .discarded slots) :=
  instSepPersistentPtsToArray vtablePtr 8 Arm64.leBytes64 slots

/-- `SepNoStop` instance for `CxxVtableAt`. -/
instance cxxVtableAt_noStop (vtablePtr : BitVec 64) (dq : Dfrac) (slots : List (BitVec 64)) :
    SepNoStop (CxxVtableAt vtablePtr dq slots) :=
  instSepNoStopPtsToArray vtablePtr dq 8 Arm64.leBytes64 slots

/-- Persistent instance for a read-only (`.discarded`) `CxxVtableHeaderAt`. -/
instance cxxVtableHeaderAt_persist (vtablePtr offsetToTop rttiPtr : BitVec 64) :
    SepPersistent (CxxVtableHeaderAt vtablePtr .discarded offsetToTop rttiPtr) := by
  unfold CxxVtableHeaderAt
  infer_instance

/-- `SepNoStop` instance for `CxxVtableHeaderAt`. -/
instance cxxVtableHeaderAt_noStop (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop rttiPtr : BitVec 64) :
    SepNoStop (CxxVtableHeaderAt vtablePtr dq offsetToTop rttiPtr) := by
  unfold CxxVtableHeaderAt
  infer_instance

/-- Persistent instance for a read-only (`.discarded`) `CxxFullVtableAt`. -/
instance cxxFullVtableAt_persist (vtablePtr offsetToTop rttiPtr : BitVec 64)
    (slots : List (BitVec 64)) :
    SepPersistent (CxxFullVtableAt vtablePtr .discarded offsetToTop rttiPtr slots) := by
  unfold CxxFullVtableAt
  infer_instance

/-- `SepNoStop` instance for `CxxFullVtableAt`. -/
instance cxxFullVtableAt_noStop (vtablePtr : BitVec 64) (dq : Dfrac)
    (offsetToTop rttiPtr : BitVec 64) (slots : List (BitVec 64)) :
    SepNoStop (CxxFullVtableAt vtablePtr dq offsetToTop rttiPtr slots) := by
  unfold CxxFullVtableAt
  infer_instance

@[simp]
theorem cxxVtableAt_nil (vtablePtr : BitVec 64) (dq : Dfrac) :
    CxxVtableAt vtablePtr dq [] = emp :=
  PtsToArray_nil vtablePtr dq 8 Arm64.leBytes64

theorem cxxVtableAt_cons (vtablePtr : BitVec 64) (dq : Dfrac)
    (slot : BitVec 64) (slots : List (BitVec 64)) :
    CxxVtableAt vtablePtr dq (slot :: slots) =
      (ptsToU64 vtablePtr dq slot ∗ CxxVtableAt (vtablePtr + 8#64) dq slots) :=
  PtsToArray_cons vtablePtr dq 8 Arm64.leBytes64 slot slots

/-- Fractional read-only borrow of vtable slot `i < slots.length`, returning the slot pointer
    together with a closing wand back to `CxxVtableAt`. -/
theorem cxxVtableAt_slot_focus {vtablePtr : BitVec 64} {dq : Dfrac} {slots : List (BitVec 64)}
    {i : Nat} (hi : i < slots.length) :
    CxxVtableAt vtablePtr dq slots ⊢
      ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) dq (slots[i]'hi) ∗
      (ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) dq (slots[i]'hi) -∗
        CxxVtableAt vtablePtr dq slots) :=
  PtsToArray_focus_ro hi rfl

/-- Extract only the `.discarded` slot pointer `ptsToU64 (vtablePtr + 8 * i) .discarded slots[i]`
    from `CxxVtableAt`. -/
theorem cxxVtableAt_slot_extract {vtablePtr : BitVec 64} {slots : List (BitVec 64)}
    {i : Nat} (hi : i < slots.length) :
    CxxVtableAt vtablePtr .discarded slots ⊢
      ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) .discarded (slots[i]'hi) :=
  Entails.trans (cxxVtableAt_slot_focus hi) (sepConj_elim_left _ _)

/-- Extract a read-only `.discarded` slot pointer from `CxxVtableAt` while preserving the full
    vtable predicate. -/
theorem cxxVtableAt_slot_lookup {vtablePtr : BitVec 64} {slots : List (BitVec 64)}
    {i : Nat} (hi : i < slots.length) :
    CxxVtableAt vtablePtr .discarded slots ⊢
      CxxVtableAt vtablePtr .discarded slots ∗
      ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * i)) .discarded (slots[i]'hi) := by
  refine Entails.trans (extract_pers (cxxVtableAt_slot_extract hi)) ?_
  exact Entails.of_eq (sepConj_comm _ _)

/-! ## 2. Bridges from `RODataAtomLoaded` (`.data.rel.ro` / `.rodata`) to `CxxVtableAt` -/

/-- Reflective check that `relocs` contains contiguous 8-byte `.abs64` relocations starting at
    `baseOff` matching each `(target, addend)` pair in order. -/
@[expose] def checkVtableRelocSlots (relocs : List RelocSite) (baseOff : Nat) :
    List (TargetRef × Int) → Bool
  | [] => true
  | (tgt, addend) :: rest =>
    (relocSiteAt relocs baseOff ==
      some { offset := baseOff, kind := .abs64, target := tgt, addend := addend }) &&
    checkVtableRelocSlots relocs (baseOff + 8) rest

/-- Bridge a `.data.rel.ro` / `.rodata` vtable `ObjDataAtom` with contiguous `.abs64` relocations
    at byte offset `baseOff` (typically `16` for a primary Itanium vtable) directly to
    `CxxVtableAt`, discharging both relocation checks by `decide`. -/
theorem cxxVtableAt_of_rodataAtomLoaded (atom : ObjDataAtom) (pl : LinkPlacement)
    (baseOff : Nat) (targets : List (TargetRef × Int))
    (hok : checkRODataRelocs atom = true := by decide)
    (hslots : checkVtableRelocSlots atom.relocs baseOff targets = true := by decide) :
    RODataAtomLoaded atom pl ⊢
      CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 baseOff) .discarded
        (targets.map (fun p => pl.resolveTarget p.1 p.2)) := by
  induction targets generalizing baseOff with
  | nil =>
    rw [List.map_nil, cxxVtableAt_nil]
    exact affine_elim _
  | cons hd rest ih =>
    rcases hd with ⟨tgt, addend⟩
    simp only [checkVtableRelocSlots, Bool.and_eq_true, beq_iff_eq] at hslots
    rcases hslots with ⟨hrel, hrest⟩
    simp only [List.map_cons]
    rw [cxxVtableAt_cons]
    have haddr :
        pl.atomAddr atom.id + BitVec.ofNat 64 baseOff + 8#64 =
          pl.atomAddr atom.id + BitVec.ofNat 64 (baseOff + 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [haddr]
    refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
    exact sepConj_mono (roDataAtomLoaded_extract_abs64 atom pl baseOff tgt addend hok hrel)
      (ih (baseOff + 8) hrest)

/-- Zero-addend symbol-list specialization of `cxxVtableAt_of_rodataAtomLoaded`: bridges a
    `.data.rel.ro` vtable atom directly to `CxxVtableAt ... (syms.map pl.symAddr)`. -/
theorem cxxVtableAt_of_rodataAtomLoaded_syms (atom : ObjDataAtom) (pl : LinkPlacement)
    (baseOff : Nat) (syms : List String)
    (hok : checkRODataRelocs atom = true := by decide)
    (hslots : checkVtableRelocSlots atom.relocs baseOff
      (syms.map (fun s => (TargetRef.sym s false, (0 : Int)))) = true := by decide) :
    RODataAtomLoaded atom pl ⊢
      CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 baseOff) .discarded
        (syms.map pl.symAddr) := by
  have h := cxxVtableAt_of_rodataAtomLoaded atom pl baseOff
    (syms.map (fun s => (TargetRef.sym s false, (0 : Int)))) hok hslots
  have hmap :
      (syms.map (fun s => (TargetRef.sym s false, (0 : Int)))).map
        (fun p => pl.resolveTarget p.1 p.2) = syms.map pl.symAddr := by
    rw [List.map_map]
    refine List.map_congr_left ?_
    intro s _
    simp only [Function.comp_apply, LinkPlacement.resolveTarget_zero, LinkPlacement.targetBase_sym]
  rwa [hmap] at h

/-- Subslice-based bridge from `RODataAtomLoaded` to `CxxVtableAt` for vtables that mix `.abs64`
    relocations with literal constant words (e.g. null slots). -/
theorem cxxVtableAt_of_rodataAtomLoaded_subslice (atom : ObjDataAtom) (pl : LinkPlacement)
    (baseOff : Nat) (slots : List (BitVec 64))
    (hok : checkRODataRelocs atom = true := by decide)
    (hbnd : baseOff + 8 * slots.length ≤ atom.size := by decide)
    (hbytes : AtomSep.Pure.readSlice (realizeRODataBytes atom pl) baseOff (8 * slots.length) =
      slots.flatMap Arm64.leBytes64) :
    RODataAtomLoaded atom pl ⊢
      CxxVtableAt (pl.atomAddr atom.id + BitVec.ofNat 64 baseOff) .discarded slots := by
  refine Entails.trans (roDataAtomLoaded_extract_subslice atom pl baseOff (8 * slots.length) hok hbnd) ?_
  rw [hbytes]
  exact ptsTo_flatMap_entails_PtsToArray (fun _ _ => rfl)

/-! ## 3. Polymorphic Object & Base-Class Subobject Focus -/

/-- Polymorphic Itanium C++ object at `objPtr`: 8-byte `vptr` at offset `0` pointing to the
    vtable address point, paired with a parametric payload representation `bodyRep objPtr val`
    (covering member fields at offsets `≥ 8` for both base and derived classes). -/
@[expose] def CxxObjWithVptrAt {α : Type} (vptr : BitVec 64) (dqObj : Dfrac)
    (bodyRep : BitVec 64 → α → SepProp) (objPtr : BitVec 64) (val : α) : SepProp :=
  ptsToU64 objPtr dqObj vptr ∗ bodyRep objPtr val

/-- Persistent instance for a read-only `CxxObjWithVptrAt`. -/
instance cxxObjWithVptrAt_persist {α : Type} (vptr : BitVec 64)
    (bodyRep : BitVec 64 → α → SepProp) (objPtr : BitVec 64) (val : α)
    [SepPersistent (bodyRep objPtr val)] :
    SepPersistent (CxxObjWithVptrAt vptr .discarded bodyRep objPtr val) := by
  unfold CxxObjWithVptrAt
  infer_instance

/-- `SepNoStop` instance for `CxxObjWithVptrAt`. -/
instance cxxObjWithVptrAt_noStop {α : Type} (vptr : BitVec 64) (dqObj : Dfrac)
    (bodyRep : BitVec 64 → α → SepProp) (objPtr : BitVec 64) (val : α)
    [SepNoStop (bodyRep objPtr val)] :
    SepNoStop (CxxObjWithVptrAt vptr dqObj bodyRep objPtr val) := by
  unfold CxxObjWithVptrAt
  infer_instance

/-- Unfolding equation for `CxxObjWithVptrAt`. -/
theorem cxxObjWithVptrAt_eq {α : Type} (vptr : BitVec 64) (dqObj : Dfrac)
    (bodyRep : BitVec 64 → α → SepProp) (objPtr : BitVec 64) (val : α) :
    CxxObjWithVptrAt vptr dqObj bodyRep objPtr val =
      (ptsToU64 objPtr dqObj vptr ∗ bodyRep objPtr val) := rfl

/-- Ramified-frame focus of a base-class subobject `b : B` at `basePtr` inside a derived object
    represented by `derivedRep : D → SepProp`, re-pluggable via `update : B → D`. Works for both
    primary single inheritance (`basePtr = derivedPtr`) and non-primary multiple-inheritance
    subobjects (`basePtr = derivedPtr + baseOff`). -/
@[expose] def CxxBaseFocus {D B : Type}
    (baseRep : BitVec 64 → B → SepProp) (derivedRep : D → SepProp)
    (update : B → D) (basePtr : BitVec 64) (b : B) : SepProp :=
  baseRep basePtr b ∗ (∀ₛ b', baseRep basePtr b' -∗ derivedRep (update b'))

namespace CxxBaseFocus

/-- Introduce a `CxxBaseFocus` from a split `P ⊢ baseRep basePtr b ∗ R` and a restoration proof
    for any updated base state `b'`. -/
theorem intro {D B : Type} {P R : SepProp}
    {baseRep : BitVec 64 → B → SepProp} {derivedRep : D → SepProp}
    {update : B → D} {basePtr : BitVec 64} {b : B}
    (hsplit : P ⊢ baseRep basePtr b ∗ R)
    (hclose : ∀ b', (R ∗ baseRep basePtr b') ⊢ derivedRep (update b')) :
    P ⊢ CxxBaseFocus baseRep derivedRep update basePtr b := by
  refine Entails.trans hsplit ?_
  refine sepConj_mono_right _ ?_
  exact sepForall_intro (fun b' => sepImp_intro (hclose b'))

/-- Re-plug an updated base subobject `b'` into the closing wand of a `CxxBaseFocus`. -/
theorem close {D B : Type}
    (baseRep : BitVec 64 → B → SepProp) (derivedRep : D → SepProp)
    (update : B → D) (basePtr : BitVec 64) (b' : B) :
    (baseRep basePtr b' ∗ (∀ₛ y, baseRep basePtr y -∗ derivedRep (update y))) ⊢
      derivedRep (update b') := by
  refine Entails.trans
    (sepConj_mono_right _ (sepForall_elim (fun y => baseRep basePtr y -∗ derivedRep (update y)) b'))
    ?_
  exact sepImp_mp_symm _ _

/-- Close a `CxxBaseFocus` without mutating the base subobject. -/
theorem close_self {D B : Type}
    (baseRep : BitVec 64 → B → SepProp) (derivedRep : D → SepProp)
    (update : B → D) (basePtr : BitVec 64) (b : B) :
    CxxBaseFocus baseRep derivedRep update basePtr b ⊢ derivedRep (update b) :=
  close baseRep derivedRep update basePtr b

/-- Close a `CxxBaseFocus` after read-only access when `update b = d`. -/
theorem close_read {D B : Type}
    {baseRep : BitVec 64 → B → SepProp} {derivedRep : D → SepProp}
    {update : B → D} {basePtr : BitVec 64} {b : B} {d : D}
    (hread : update b = d) :
    CxxBaseFocus baseRep derivedRep update basePtr b ⊢ derivedRep d := by
  rw [← hread]
  exact close_self baseRep derivedRep update basePtr b

/-- Compose two nested base-class focuses (`GrandDerived → Derived → Base`). -/
theorem compose {G D B : Type}
    {grandRep : G → SepProp} {derivedRep : BitVec 64 → D → SepProp}
    {baseRep : BitVec 64 → B → SepProp}
    {updateG : D → G} {updateD : B → D}
    {derivedPtr basePtr : BitVec 64} {d : D} {b : B}
    (hinner : derivedRep derivedPtr d ⊢
      CxxBaseFocus baseRep (derivedRep derivedPtr) updateD basePtr b) :
    CxxBaseFocus derivedRep grandRep updateG derivedPtr d ⊢
      CxxBaseFocus baseRep grandRep (fun b' => updateG (updateD b')) basePtr b := by
  refine intro
    (R := (∀ₛ b', baseRep basePtr b' -∗ derivedRep derivedPtr (updateD b')) ∗
          (∀ₛ d', derivedRep derivedPtr d' -∗ grandRep (updateG d')))
    ?_ ?_
  · refine Entails.trans (sepConj_mono_left _ hinner) ?_
    unfold CxxBaseFocus
    exact Entails.of_eq (sepConj_assoc _ _ _)
  · intro b'
    have hperm :
        ((∀ₛ y, baseRep basePtr y -∗ derivedRep derivedPtr (updateD y)) ∗
         (∀ₛ d', derivedRep derivedPtr d' -∗ grandRep (updateG d'))) ∗ baseRep basePtr b' ⊢
        (baseRep basePtr b' ∗ (∀ₛ y, baseRep basePtr y -∗ derivedRep derivedPtr (updateD y))) ∗
          (∀ₛ d', derivedRep derivedPtr d' -∗ grandRep (updateG d')) := by
      sep_perm
    exact Entails.trans hperm
      (Entails.trans
        (sepConj_mono_left _ (close baseRep (derivedRep derivedPtr) updateD basePtr b'))
        (close derivedRep grandRep updateG derivedPtr (updateD b')))

/-- Lift a `Reaches` proof mutating a focused base subobject from `b` to `b'` directly back into
    `derivedRep (update b')`. -/
theorem reaches_update {D B : Type}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {baseRep : BitVec 64 → B → SepProp} {derivedRep : D → SepProp}
    {update : B → D} {basePtr : BitVec 64} {b b' : B}
    {F : SepProp} {Q : BitVec 64 → SepProp}
    (hbody : Reaches onExit pc
      (baseRep basePtr b ∗ F)
      (fun pc' => baseRep basePtr b' ∗ Q pc')) :
    Reaches onExit pc
      (CxxBaseFocus baseRep derivedRep update basePtr b ∗ F)
      (fun pc' => derivedRep (update b') ∗ Q pc') := by
  let W : SepProp := ∀ₛ y, baseRep basePtr y -∗ derivedRep (update y)
  have h1 : Reaches onExit pc
      ((baseRep basePtr b ∗ F) ∗ W)
      (fun pc' => (baseRep basePtr b' ∗ Q pc') ∗ W) :=
    Reaches.frame W hbody
  refine Reaches.conseq ?_ ?_ h1
  · unfold CxxBaseFocus
    sep_perm
  · intro pc'
    have hperm : (baseRep basePtr b' ∗ Q pc') ∗ W ⊢ (baseRep basePtr b' ∗ W) ∗ Q pc' := by
      sep_perm
    exact Entails.trans hperm
      (sepConj_mono_left _ (close baseRep derivedRep update basePtr b'))

end CxxBaseFocus

/-- Focus the primary base subobject of a single-inheritance polymorphic C++ object whose derived
    payload splits as `baseBody objPtr b ∗ extraRep objPtr e` and reconstructs via `repack`. -/
theorem cxxObjWithVptrAt_focus_primary_base {D B E : Type}
    (vptr : BitVec 64) (dqObj : Dfrac)
    (baseBody : BitVec 64 → B → SepProp)
    (derivedBody : BitVec 64 → D → SepProp)
    (extraRep : BitVec 64 → E → SepProp)
    (objPtr : BitVec 64) (d : D) (b : B) (e : E) (repack : B → E → D)
    (hsplit : derivedBody objPtr d ⊢ baseBody objPtr b ∗ extraRep objPtr e)
    (hjoin : ∀ b', (baseBody objPtr b' ∗ extraRep objPtr e) ⊢ derivedBody objPtr (repack b' e)) :
    CxxObjWithVptrAt vptr dqObj derivedBody objPtr d ⊢
      CxxBaseFocus
        (CxxObjWithVptrAt vptr dqObj baseBody)
        (CxxObjWithVptrAt vptr dqObj derivedBody objPtr)
        (fun b' => repack b' e)
        objPtr b := by
  refine CxxBaseFocus.intro (R := extraRep objPtr e) ?_ ?_
  · refine Entails.trans (sepConj_mono_right _ hsplit) ?_
    unfold CxxObjWithVptrAt
    sep_perm
  · intro b'
    have hperm :
        extraRep objPtr e ∗ CxxObjWithVptrAt vptr dqObj baseBody objPtr b' ⊢
        ptsToU64 objPtr dqObj vptr ∗ (baseBody objPtr b' ∗ extraRep objPtr e) := by
      unfold CxxObjWithVptrAt
      sep_perm
    exact Entails.trans hperm (sepConj_mono_right _ (hjoin b'))

/-! ## 4. Indirect Virtual-Call Dispatch (`ldr vptr; ldr fn; blr/br fn`) -/

/-- Contract for a virtual method occupying slot `slotIdx` of vtable `slots`, certifying that the
    resolved function pointer `slots[slotIdx]` satisfies `AbiCallOk` for `spec`. -/
structure CxxVirtualMethodSpec (onExit : ProcessOutcome → Prop) (ctx : SepProp)
    (slots : List (BitVec 64)) where
  slotIdx : Nat
  hslot   : slotIdx < slots.length
  spec    : AbiSpec
  hok     : AbiCallOk onExit (slots[slotIdx]'hslot) ctx spec

/-- Step a single 64-bit unsigned-offset `LDR rt, [rn, #offImm]` (`rn ≠ .sp`) from an arbitrary
    spatial `ptsToU64 addr dq val` without consuming or modifying it. -/
private theorem step_ldr64_offset_ptsToU64 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rt rn : Reg} {offImm addr val : BitVec 64} {dq : Dfrac}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .X64 false rt (.Offset rn offImm)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + offImm = addr)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn (rb.writeReg64 rt val) ∗ ptsToU64 addr dq val ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToU64 addr dq val ∗ R) post := by
  have hsp : checkMemSPAligned (.ldr .W64 .X64 false rt (.Offset rn offImm)) rb = true := by
    cases rn with
    | sp => exact absurd rfl hrn
    | gpr _ => rfl
    | xzr => rfl
  have had :
      evalMemReadAddr? pc (.ldr .W64 .X64 false rt (.Offset rn offImm)) rb =
        some (addr, 8) := by
    simp only [evalMemReadAddr?, evalAddrModePure, hea]
  have hfin :
      evalMemReadFinish? pc (.ldr .W64 .X64 false rt (.Offset rn offImm)) rb (leBytes64 val) =
        some (pc + 4#64, rb.writeReg64 rt val) := by
    change some (pc + 4#64, rb.writeReg64 rt (Arm64.word64OfBytesLE (leBytes64 val) 0)) =
      some (pc + 4#64, rb.writeReg64 rt val)
    rw [word64OfBytesLE_leBytes64]
  exact Reaches.step_evalMemRead_in_ctx hcode halign hdec hsp had (by simp [Arm64.leBytes64])
    hfin hcont

/-- Step a 64-bit unsigned-offset `LDR rt, [rn, #offImm]` (`rn ≠ .sp`) from a persistent
    `ctx ⊢ ptsToU64 addr .discarded val` without modifying the spatial frame `R`. -/
private theorem step_ldr64_offset_pers_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {word : BitVec 32} {rt rn : Reg} {offImm addr val : BitVec 64}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 word))
    (hpts : ctx ⊢ ptsToU64 addr .discarded val)
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.ldr .W64 .X64 false rt (.Offset rn offImm)))
    (hrn : rn ≠ .sp)
    (hea : rb.readReg64 rn + offImm = addr)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn (rb.writeReg64 rt val) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := by
  have hstep := step_ldr64_offset_ptsToU64 (dq := .discarded) (R := R)
    hcode halign hdec hrn hea (by
      refine Reaches.mono_pre ?_ hcont
      have hperm :
          ctx ∗ regsOwn (rb.writeReg64 rt val) ∗ ptsToU64 addr .discarded val ∗ R ⊢
          (ctx ∗ regsOwn (rb.writeReg64 rt val) ∗ R) ∗ ptsToU64 addr .discarded val := by
        sep_perm
      exact Entails.trans hperm (sepConj_elim_left _ _))
  refine Reaches.mono_pre ?_ hstep
  have h1 : ctx ∗ regsOwn rb ∗ R ⊢ (ptsToU64 addr .discarded val ∗ ctx) ∗ regsOwn rb ∗ R :=
    sepConj_mono_left _ (extract_pers hpts)
  have h2 :
      (ptsToU64 addr .discarded val ∗ ctx) ∗ regsOwn rb ∗ R ⊢
      ctx ∗ regsOwn rb ∗ ptsToU64 addr .discarded val ∗ R := by
    sep_perm
  exact Entails.trans h1 h2

private theorem readGpr_writeGpr_self (rb : MachineRegs) {idx : BitVec 5}
    (hne : idx ≠ 31#5) (v : BitVec 64) :
    (rb.writeGpr idx v).readGpr idx = v := by
  have hlt : idx.toNat < 31 := by
    have h32 : idx.toNat < 32 := idx.isLt
    have hne' : idx.toNat ≠ 31 := fun h => hne (BitVec.eq_of_toNat_eq h)
    omega
  unfold MachineRegs.writeGpr MachineRegs.readGpr
  generalize idx.toNat = n at hlt ⊢
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 => rfl
  | _ + 31 => omega

private theorem readReg64_writeReg64_self (rb : MachineRegs) {r : Reg}
    (hr_sp : r ≠ .sp) (hr_xzr : r ≠ .xzr) (hr_31 : r ≠ .gpr 31#5) (v : BitVec 64) :
    (rb.writeReg64 r v).readReg64 r = v := by
  cases r with
  | sp => exact absurd rfl hr_sp
  | xzr => exact absurd rfl hr_xzr
  | gpr idx =>
    exact readGpr_writeGpr_self rb (fun h => hr_31 (congrArg Reg.gpr h)) v

private theorem sp_writeGpr (rb : MachineRegs) (idx : BitVec 5) (v : BitVec 64) :
    (rb.writeGpr idx v).sp = rb.sp := by
  have hlt : idx.toNat < 32 := idx.isLt
  unfold MachineRegs.writeGpr
  generalize idx.toNat = n at hlt ⊢
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
  | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19
  | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 => rfl
  | _ + 32 => omega

private theorem sp_writeReg64_ne_sp (rb : MachineRegs) {r : Reg}
    (hr_sp : r ≠ .sp) (v : BitVec 64) :
    (rb.writeReg64 r v).sp = rb.sp := by
  cases r with
  | sp => exact absurd rfl hr_sp
  | xzr => rfl
  | gpr idx => exact sp_writeGpr rb idx v

/-- Lift a `CxxVirtualMethodSpec` across the canonical 3-instruction AArch64 virtual-call sequence:
    - `pc + 0`: `LDR rVtable, [rObj, #0]` (reads `vtablePtr` from the object's `vptr`),
    - `pc + 4`: `LDR rFn, [rVtable, #(8 * m.slotIdx)]` (reads `slots[m.slotIdx]` from `CxxVtableAt`),
    - `pc + 8`: `BLR rFn` (calls the resolved virtual method and returns to `pc + 12`).

    Supports `rVtable = rFn` (e.g. `ldr x8, [x0]; ldr x8, [x8, #16]; blr x8`) and lets `m.spec.pre`
    consume the object's `vptr` (via `hpre`) so virtual methods taking `this` compose directly. -/
theorem cxx_vcall_slot_ok {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx PreRest R : SepProp} [SepPersistent ctx]
    {vtablePtr objPtr : BitVec 64} {dqObj : Dfrac} {slots : List (BitVec 64)}
    {w0 w1 w2 : BitVec 32} {rObj rVtable rFn : Reg}
    {rb : MachineRegs} {cap : Nat}
    {m : CxxVirtualMethodSpec onExit ctx slots}
    {post : BitVec 64 → SepProp}
    (hcode0 : ctx ⊢ codeAt pc (leBytes32 w0))
    (hcode1 : ctx ⊢ codeAt (pc + 4#64) (leBytes32 w1))
    (hcode2 : ctx ⊢ codeAt (pc + 8#64) (leBytes32 w2))
    (hvtable : ctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (halign : pc.toNat % 4 = 0)
    (hdec0 : Arm64.decode w0 = some (.ldr .W64 .X64 false rVtable (.Offset rObj 0#64)))
    (hdec1 : Arm64.decode w1 =
      some (.ldr .W64 .X64 false rFn (.Offset rVtable (BitVec.ofNat 64 (8 * m.slotIdx)))))
    (hdec2 : Arm64.decode w2 = some (.blr rFn))
    (hrObj_sp : rObj ≠ .sp := by decide)
    (hrV_sp : rVtable ≠ .sp := by decide)
    (hrV_xzr : rVtable ≠ .xzr := by decide)
    (hrV_31 : rVtable ≠ .gpr 31#5 := by decide)
    (hrFn_sp : rFn ≠ .sp := by decide)
    (hrFn_xzr : rFn ≠ .xzr := by decide)
    (hrFn_31 : rFn ≠ .gpr 31#5 := by decide)
    (hobj : rb.readReg64 rObj = objPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : m.spec.stackNeed ≤ cap)
    (hpre : (ptsToU64 objPtr dqObj vtablePtr ∗ PreRest) ⊢
      m.spec.pre { (rb.writeReg64 rVtable vtablePtr).writeReg64 rFn (slots[m.slotIdx]'m.hslot) with
        x30 := pc + 12#64 })
    (hcont : ∀ rb',
      CalleeSavedPreserved
        ((rb.writeReg64 rVtable vtablePtr).writeReg64 rFn (slots[m.slotIdx]'m.hslot)) rb' →
      Reaches onExit (pc + 12#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          m.spec.post
            { (rb.writeReg64 rVtable vtablePtr).writeReg64 rFn (slots[m.slotIdx]'m.hslot) with
              x30 := pc + 12#64 } rb' ∗ R)
        post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest ∗ R)
      post := by
  let rb1 := rb.writeReg64 rVtable vtablePtr
  let fnPtr := slots[m.slotIdx]'m.hslot
  let rb2 := rb1.writeReg64 rFn fnPtr
  have halign4 : (pc + 4#64).toNat % 4 = 0 := align4_add4 halign
  have halign8 : (pc + 8#64).toNat % 4 = 0 := align4_add8 halign
  have hpc4_4 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hpc8_4 : pc + 8#64 + 4#64 = pc + 12#64 := by rw [BitVec.add_assoc]; rfl
  have hsp1 : rb1.sp = rb.sp := sp_writeReg64_ne_sp rb hrV_sp vtablePtr
  have hsp2 : rb2.sp = rb.sp := by rw [sp_writeReg64_ne_sp rb1 hrFn_sp fnPtr, hsp1]
  have hsp2_al : rb2.sp.toNat % 16 = 0 := by rw [hsp2]; exact hsp
  have hea0 : rb.readReg64 rObj + 0#64 = objPtr := by rw [hobj, BitVec.add_zero]
  have hea1 : rb1.readReg64 rVtable + BitVec.ofNat 64 (8 * m.slotIdx) =
      vtablePtr + BitVec.ofNat 64 (8 * m.slotIdx) := by
    rw [readReg64_writeReg64_self rb hrV_sp hrV_xzr hrV_31 vtablePtr]
  have htarget : rb2.readReg64 rFn = fnPtr :=
    readReg64_writeReg64_self rb1 hrFn_sp hrFn_xzr hrFn_31 fnPtr
  have hslot_pts : ctx ⊢ ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * m.slotIdx)) .discarded fnPtr :=
    Entails.trans hvtable (cxxVtableAt_slot_extract m.hslot)
  -- Step 1: `ldr rVtable, [rObj, #0]`
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsToU64 objPtr dqObj vtablePtr ∗
      (StackBelow rb.sp cap ∗ PreRest ∗ R)) (by sep_perm) ?_
  refine step_ldr64_offset_ptsToU64 hcode0 halign hdec0 hrObj_sp hea0 ?_
  -- Step 2: `ldr rFn, [rVtable, #(8 * m.slotIdx)]`
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗
      (StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest ∗ R)) (by sep_perm) ?_
  refine step_ldr64_offset_pers_ctx hcode1 hslot_pts halign4 hdec1 hrV_sp hea1 ?_
  rw [hpc4_4]
  -- Step 3: `blr rFn`
  have hsb2 : StackBelow rb2.sp cap = StackBelow rb.sp cap := by rw [hsp2]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp cap ∗
      m.spec.pre { rb2 with x30 := pc + 8#64 + 4#64 } ∗ R) ?_ ?_
  · rw [hsb2, hpc8_4]
    have hperm :
        ctx ∗ regsOwn rb2 ∗ StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest ∗ R ⊢
        ctx ∗ regsOwn rb2 ∗ StackBelow rb.sp cap ∗
          (ptsToU64 objPtr dqObj vtablePtr ∗ PreRest) ∗ R := by
      sep_perm
    exact Entails.trans hperm
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpre))))
  · refine AbiCallOk.step_blr hcode2 halign8 hdec2 htarget hsp2_al hcap m.hok ?_
    intro rb' hcs
    rw [hpc8_4, hsb2]
    exact hcont rb' hcs

/-- Tail-call variant of `cxx_vcall_slot_ok` for `ldr rVtable, [rObj]; ldr rFn, [rVtable, #(8*i)]; br rFn`. -/
theorem cxx_vtailcall_slot_ok {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx PreRest : SepProp} [SepPersistent ctx]
    {vtablePtr objPtr : BitVec 64} {dqObj : Dfrac} {slots : List (BitVec 64)}
    {w0 w1 w2 : BitVec 32} {rObj rVtable rFn : Reg}
    {rb : MachineRegs} {cap : Nat}
    {m : CxxVirtualMethodSpec onExit ctx slots}
    (hcode0 : ctx ⊢ codeAt pc (leBytes32 w0))
    (hcode1 : ctx ⊢ codeAt (pc + 4#64) (leBytes32 w1))
    (hcode2 : ctx ⊢ codeAt (pc + 8#64) (leBytes32 w2))
    (hvtable : ctx ⊢ CxxVtableAt vtablePtr .discarded slots)
    (halign : pc.toNat % 4 = 0)
    (hdec0 : Arm64.decode w0 = some (.ldr .W64 .X64 false rVtable (.Offset rObj 0#64)))
    (hdec1 : Arm64.decode w1 =
      some (.ldr .W64 .X64 false rFn (.Offset rVtable (BitVec.ofNat 64 (8 * m.slotIdx)))))
    (hdec2 : Arm64.decode w2 = some (.br rFn))
    (hrObj_sp : rObj ≠ .sp := by decide)
    (hrV_sp : rVtable ≠ .sp := by decide)
    (hrV_xzr : rVtable ≠ .xzr := by decide)
    (hrV_31 : rVtable ≠ .gpr 31#5 := by decide)
    (hrFn_sp : rFn ≠ .sp := by decide)
    (hrFn_xzr : rFn ≠ .xzr := by decide)
    (hrFn_31 : rFn ≠ .gpr 31#5 := by decide)
    (hobj : rb.readReg64 rObj = objPtr)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : m.spec.stackNeed ≤ cap)
    (hpre : (ptsToU64 objPtr dqObj vtablePtr ∗ PreRest) ⊢
      m.spec.pre ((rb.writeReg64 rVtable vtablePtr).writeReg64 rFn (slots[m.slotIdx]'m.hslot))) :
    let rb2 := (rb.writeReg64 rVtable vtablePtr).writeReg64 rFn (slots[m.slotIdx]'m.hslot)
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest)
      (fun pc' => ⌜pc' = rb2.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb2 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ m.spec.post rb2 rb') := by
  let rb1 := rb.writeReg64 rVtable vtablePtr
  let fnPtr := slots[m.slotIdx]'m.hslot
  let rb2 := rb1.writeReg64 rFn fnPtr
  have halign4 : (pc + 4#64).toNat % 4 = 0 := align4_add4 halign
  have halign8 : (pc + 8#64).toNat % 4 = 0 := align4_add8 halign
  have hpc4_4 : pc + 4#64 + 4#64 = pc + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp1 : rb1.sp = rb.sp := sp_writeReg64_ne_sp rb hrV_sp vtablePtr
  have hsp2 : rb2.sp = rb.sp := by rw [sp_writeReg64_ne_sp rb1 hrFn_sp fnPtr, hsp1]
  have hsp2_al : rb2.sp.toNat % 16 = 0 := by rw [hsp2]; exact hsp
  have hea0 : rb.readReg64 rObj + 0#64 = objPtr := by rw [hobj, BitVec.add_zero]
  have hea1 : rb1.readReg64 rVtable + BitVec.ofNat 64 (8 * m.slotIdx) =
      vtablePtr + BitVec.ofNat 64 (8 * m.slotIdx) := by
    rw [readReg64_writeReg64_self rb hrV_sp hrV_xzr hrV_31 vtablePtr]
  have htarget : rb2.readReg64 rFn = fnPtr :=
    readReg64_writeReg64_self rb1 hrFn_sp hrFn_xzr hrFn_31 fnPtr
  have hslot_pts : ctx ⊢ ptsToU64 (vtablePtr + BitVec.ofNat 64 (8 * m.slotIdx)) .discarded fnPtr :=
    Entails.trans hvtable (cxxVtableAt_slot_extract m.hslot)
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsToU64 objPtr dqObj vtablePtr ∗
      (StackBelow rb.sp cap ∗ PreRest)) (by sep_perm) ?_
  refine step_ldr64_offset_ptsToU64 hcode0 halign hdec0 hrObj_sp hea0 ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗
      (StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest)) (by sep_perm) ?_
  refine step_ldr64_offset_pers_ctx hcode1 hslot_pts halign4 hdec1 hrV_sp hea1 ?_
  rw [hpc4_4]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb2 ∗ StackBelow rb2.sp cap ∗ m.spec.pre rb2) ?_ ?_
  · rw [hsp2]
    have hperm :
        ctx ∗ regsOwn rb2 ∗ StackBelow rb.sp cap ∗ ptsToU64 objPtr dqObj vtablePtr ∗ PreRest ⊢
        ctx ∗ regsOwn rb2 ∗ StackBelow rb.sp cap ∗
          (ptsToU64 objPtr dqObj vtablePtr ∗ PreRest) := by
      sep_perm
    exact Entails.trans hperm
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpre)))
  · simpa only [hsp2] using
      AbiCallOk.tail_call_br hcode2 halign8 hdec2 htarget hsp2_al hcap m.hok

end VerifiedLibraries.CxxAbi

end
