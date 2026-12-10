/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Iface

/-!
# Predicate-Parameterized `mallocng` Heap Ownership (`VerifiedLibraries.Mallocng.Proofs.HeapP`)

Parameterizes `MallocngHeapCore` and `MallocngHeap` over an additional pure state/budget predicate
`P : HeapStatePred` (`st → physAvail → physExtra → slotsAvail → slotsExtra → Prop`), enabling
phase-indexed and pool-accounting refinements (such as `TablePool`) to reuse the existing
`malloc`, `free`, and `realloc` proofs without modifying `Inv.lean` or duplicating symbolic
execution. Also provides the shared `MallocngLoadedAtoms` and `MallocngGlobalsInit` linking
bundles.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-- Pure invariant predicate over `(st, physAvail, physExtra, slotsAvail, slotsExtra)` carried
    alongside `Pure.MallocngStateInv st` inside `MallocngHeapCoreP` and `MallocngHeapP`. -/
abbrev HeapStatePred : Type :=
  Pure.MallocngState → Nat → Nat → Nat → Nat → Prop

/-- Downward `(physAvail, slotsAvail)` shift-monotonicity for `P : HeapStatePred`: transferring
    `phys1 - phys2` bytes from `physAvail` into `physExtra` and `slots1 - slots2` slots from
    `slotsAvail` into `slotsExtra` preserves `P`. -/
@[irreducible] def HeapStatePred.ShiftMono (P : HeapStatePred) : Prop :=
  ∀ {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat},
    phys2 ≤ phys1 → slots2 ≤ slots1 →
    P st phys1 physExtra slots1 slotsExtra →
    P st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra)

theorem HeapStatePred.ShiftMono.mk {P : HeapStatePred}
    (h : ∀ {st : Pure.MallocngState} {phys1 phys2 physExtra slots1 slots2 slotsExtra : Nat},
      phys2 ≤ phys1 → slots2 ≤ slots1 →
      P st phys1 physExtra slots1 slotsExtra →
      P st phys2 (phys1 - phys2 + physExtra) slots2 (slots1 - slots2 + slotsExtra)) :
    HeapStatePred.ShiftMono P := by
  unfold HeapStatePred.ShiftMono
  exact h

theorem HeapStatePred.shiftMono_true : HeapStatePred.ShiftMono (fun _ _ _ _ _ => True) :=
  HeapStatePred.ShiftMono.mk fun _ _ _ => trivial

/-- `ErrnoOwn`-free `mallocng` heap ownership parameterized by `P : HeapStatePred`. -/
def MallocngHeapCoreP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList groupSep st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlots (slotsAvail + slotsExtra)

/-- Full `mallocng` heap ownership (`ErrnoOwn ∗ MallocngHeapCoreP`) parameterized by
    `P : HeapStatePred`. -/
def MallocngHeapP (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT ∧
      P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList groupSep st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlots (slotsAvail + slotsExtra)

/-- Exact decomposition `MallocngHeapP = ErrnoOwn ∗ MallocngHeapCoreP`. -/
theorem MallocngHeapP_eq_errno_sep (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    MallocngHeapP P γ pl physAvail slotsAvail =
      (ErrnoOwn ∗ MallocngHeapCoreP P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapP MallocngHeapCoreP
  simp only [sepExists_sepConj_right]
  congr 1; funext st
  congr 1; funext physExtra
  congr 1; funext slotsExtra
  congr 1; funext retiredIds
  ac_rfl

/-- `MallocngHeapCoreP` at `P = True` is identical to `MallocngHeapCore`. -/
theorem MallocngHeapCoreP_true_eq (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    MallocngHeapCoreP (fun _ _ _ _ _ => True) γ pl physAvail slotsAvail =
      MallocngHeapCore γ pl physAvail slotsAvail := by
  unfold MallocngHeapCoreP MallocngHeapCore
  simp only [and_true]

theorem MallocngHeapCoreP_true_fn_eq (γ : GName) (pl : LinkPlacement) :
    MallocngHeapCoreP (fun _ _ _ _ _ => True) γ pl = MallocngHeapCore γ pl := by
  funext pa sa
  exact MallocngHeapCoreP_true_eq γ pl pa sa

/-- `MallocngHeapP` at `P = True` is identical to `MallocngHeap`. -/
theorem MallocngHeapP_true_eq (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    MallocngHeapP (fun _ _ _ _ _ => True) γ pl physAvail slotsAvail =
      MallocngHeap γ pl physAvail slotsAvail := by
  unfold MallocngHeapP MallocngHeap
  simp only [and_true]

theorem MallocngHeapP_true_fn_eq (γ : GName) (pl : LinkPlacement) :
    MallocngHeapP (fun _ _ _ _ _ => True) γ pl = MallocngHeap γ pl := by
  funext pa sa
  exact MallocngHeapP_true_eq γ pl pa sa

/-- Covariant predicate weakening on `MallocngHeapCoreP`. -/
theorem MallocngHeapCoreP_imp {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngHeapCoreP P γ pl physAvail slotsAvail ⊢
      MallocngHeapCoreP Q γ pl physAvail slotsAvail := by
  unfold MallocngHeapCoreP
  refine sepExists_mono fun st => sepExists_mono fun physExtra =>
    sepExists_mono fun slotsExtra => sepExists_mono fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  exact pure_sepConj_intro_left ⟨hinv, hcap, himp st physExtra slotsExtra hinv hP⟩ Entails.rfl

/-- Covariant predicate weakening on `MallocngHeapP`. -/
theorem MallocngHeapP_imp {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngHeapP P γ pl physAvail slotsAvail ⊢
      MallocngHeapP Q γ pl physAvail slotsAvail := by
  rw [MallocngHeapP_eq_errno_sep, MallocngHeapP_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCoreP_imp himp)

theorem MallocngHeapCoreP_to_core {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail : Nat} :
    MallocngHeapCoreP P γ pl physAvail slotsAvail ⊢
      MallocngHeapCore γ pl physAvail slotsAvail := by
  rw [← MallocngHeapCoreP_true_eq]
  exact MallocngHeapCoreP_imp fun _ _ _ _ _ => trivial

theorem MallocngHeapP_to_heap {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    {physAvail slotsAvail : Nat} :
    MallocngHeapP P γ pl physAvail slotsAvail ⊢
      MallocngHeap γ pl physAvail slotsAvail := by
  rw [← MallocngHeapP_true_eq]
  exact MallocngHeapP_imp fun _ _ _ _ _ => trivial

/-- Downward budget monotonicity of `MallocngHeapCoreP` under `P.ShiftMono`. -/
theorem MallocngHeapCoreP_mono {P : HeapStatePred} (hmono : P.ShiftMono)
    {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapCoreP P γ pl phys1 slots1 ⊢ MallocngHeapCoreP P γ pl phys2 slots2 := by
  unfold MallocngHeapCoreP
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (phys1 - phys2 + physExtra))
  refine Entails.trans ?_ (sepExists_intro _ (slots1 - slots2 + slotsExtra))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hp_eq : phys2 + (phys1 - phys2 + physExtra) = phys1 + physExtra := by omega
  have hs_eq : slots2 + (slots1 - slots2 + slotsExtra) = slots1 + slotsExtra := by omega
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      phys2 + (phys1 - phys2 + physExtra) ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  unfold HeapStatePred.ShiftMono at hmono
  refine pure_sepConj_intro_left ⟨hinv, hcap', hmono hp hs hP⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

/-- Downward budget monotonicity of `MallocngHeapP` under `P.ShiftMono`. -/
theorem MallocngHeapP_mono {P : HeapStatePred} (hmono : P.ShiftMono)
    {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapP P γ pl phys1 slots1 ⊢ MallocngHeapP P γ pl phys2 slots2 := by
  rw [MallocngHeapP_eq_errno_sep, MallocngHeapP_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCoreP_mono hmono hp hs)

/-- Initial `MallocngHeapCoreP` formation (`|==>` allocating fresh ghost map `γ`, without `ErrnoOwn`)
    from zero-initialized `.bss` globals, `brkOwn brk0 brk0`, `physMem physInit`, and
    `vaSlots slotsInit`. -/
theorem MallocngHeapCoreP_init {P : HeapStatePred}
    (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP0 : P (Pure.MallocngState.empty brk0) physInit 0 slotsInit 0) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlots slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapCoreP P γ pl physInit slotsInit := by
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlots slotsInit
  change R ⊢ |==> ∃ₛ γ : GName, MallocngHeapCoreP P γ pl physInit slotsInit
  have halloc : R ⊢ |==> ((∃ₛ γ, ghostNatMapAuth γ (fun _ => none)) ∗ R) :=
    Entails.trans (by rw [emp_sepConj]; exact Entails.refl R)
      (Entails.trans (sepConj_mono_left R ghostNatMap_alloc_empty) (bupd_frame_r _ R))
  refine Entails.trans halloc (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  unfold MallocngHeapCoreP
  refine Entails.trans ?_ (sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List Nat))
  have hinv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hbrk
  have hcap : 4096 * (Pure.MallocngState.empty brk0).metaAreas.length +
      ((Pure.MallocngState.empty brk0).groups.map Pure.GroupDesc.physBytes).sum +
      physInit + 0 ≤ Pure.MAX_HEAP_PHYS_INIT := by
    simpa [Pure.MallocngState.empty] using hphys
  refine pure_sepConj_intro_left ⟨hinv, hcap, hP0⟩ ?_
  have htbl : (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
    funext aid; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]
  have hs0 : sepList (fun aid => ghostNatMapFrag γ aid .full []) ([] : List Nat) = emp := rfl
  have hpnone : protNoneRange (Pure.MallocngState.empty brk0).availMetaAreaBrk
      (4096 * (Pure.MallocngState.empty brk0).availMetaAreas) = emp :=
    protNoneRange_zero 0#64
  have hs1 : sepList (metaAreaSep (Pure.MallocngState.empty brk0).secret)
      (Pure.MallocngState.empty brk0).metaAreas = emp := rfl
  have hs2 : sepList (freeMetaNodeSep (Pure.MallocngState.empty brk0).freeMetaRing)
      (Pure.MallocngState.empty brk0).freeMetaRing.zipIdx = emp := rfl
  have hs3 : sepList groupSep (Pure.MallocngState.empty brk0).groups = emp := rfl
  have hbrks : (Pure.MallocngState.empty brk0).brkStart = brk0 := rfl
  have hbrkc : (Pure.MallocngState.empty brk0).brkCur = brk0 := rfl
  rw [htbl, hs0, hpnone, hs1, hs2, hs3, hbrks, hbrkc]
  simp only [Nat.add_zero, emp_sepConj]
  dsimp only [R]
  rw [mallocCtxSep_empty (pl.atomAddr malloc_contextAtom.id) brk0]
  sep_perm

/-! ## Shared `Mallocng` Linking Bundles -/

/-- Persistent loaded code and `.rodata` table atoms for `VerifiedLibraries.Mallocng`
    (9 `CodeAtom`s + 5 `RODataAtom`s). -/
def MallocngLoadedAtoms (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded mallocAtom pl ∗
  CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl ∗
  CodeAtomLoaded alloc_slotAtom pl ∗
  CodeAtomLoaded malloc_alloc_metaAtom pl ∗
  CodeAtomLoaded reallocAtom pl ∗
  CodeAtomLoaded libc_reallocAtom pl ∗
  CodeAtomLoaded freeAtom pl ∗
  CodeAtomLoaded libc_freeAtom pl ∗
  CodeAtomLoaded nontrivial_freeAtom pl ∗
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_4681Atom pl ∗
  RODataAtomLoaded debruijn32_5048Atom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl

instance instSepPersistentMallocngLoadedAtoms (pl : LinkPlacement) :
    SepPersistent (MallocngLoadedAtoms pl) := by
  unfold MallocngLoadedAtoms
  infer_instance

/-- Initial zero-filled `.bss` globals owned by `VerifiedLibraries.Mallocng` at `execve` entry. -/
def MallocngGlobalsInit (pl : LinkPlacement) : SepProp :=
  BssDataAtomInit malloc_contextAtom pl ∗
  BssDataAtomInit malloc_lockAtom pl ∗
  BssDataAtomInit malloc_replacedAtom pl

/-! ## `VaGranularity`-Parameterized `MallocngHeapCorePAt` & `MallocngHeapPAt` -/

/-- `ErrnoOwn`-free `mallocng` heap ownership parameterized by `vg : VaGranularity` and
    `P : HeapStatePred`. -/
def MallocngHeapCorePAt (vg : VaGranularity) (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg ∧
      P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlotsAt vg (slotsAvail + slotsExtra)

@[simp] theorem MallocngHeapCorePAt_gib64 : MallocngHeapCorePAt .gib64 = MallocngHeapCoreP := by
  funext P γ pl pa sa; unfold MallocngHeapCorePAt MallocngHeapCoreP
  simp [groupSepAt_gib64, vaSlotsAt_gib64]

/-- Full `mallocng` heap ownership (`ErrnoOwn ∗ MallocngHeapCorePAt vg`) parameterized by
    `vg : VaGranularity` and `P : HeapStatePred`. -/
def MallocngHeapPAt (vg : VaGranularity) (P : HeapStatePred) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg ∧
      P st physAvail physExtra slotsAvail slotsExtra⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlotsAt vg (slotsAvail + slotsExtra)

@[simp] theorem MallocngHeapPAt_gib64 : MallocngHeapPAt .gib64 = MallocngHeapP := by
  funext P γ pl pa sa; unfold MallocngHeapPAt MallocngHeapP
  simp [groupSepAt_gib64, vaSlotsAt_gib64]

theorem MallocngHeapPAt_eq_errno_sep (vg : VaGranularity) (P : HeapStatePred) (γ : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    MallocngHeapPAt vg P γ pl physAvail slotsAvail =
      (ErrnoOwn ∗ MallocngHeapCorePAt vg P γ pl physAvail slotsAvail) := by
  unfold MallocngHeapPAt MallocngHeapCorePAt
  simp only [sepExists_sepConj_right]
  congr 1; funext st
  congr 1; funext physExtra
  congr 1; funext slotsExtra
  congr 1; funext retiredIds
  ac_rfl

theorem MallocngHeapCorePAt_true_eq (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    MallocngHeapCorePAt vg (fun _ _ _ _ _ => True) γ pl physAvail slotsAvail =
      MallocngHeapCoreAt vg γ pl physAvail slotsAvail := by
  unfold MallocngHeapCorePAt MallocngHeapCoreAt
  simp only [and_true]

theorem MallocngHeapCorePAt_true_fn_eq (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) :
    MallocngHeapCorePAt vg (fun _ _ _ _ _ => True) γ pl = MallocngHeapCoreAt vg γ pl := by
  funext pa sa
  exact MallocngHeapCorePAt_true_eq vg γ pl pa sa

theorem MallocngHeapPAt_true_eq (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    MallocngHeapPAt vg (fun _ _ _ _ _ => True) γ pl physAvail slotsAvail =
      MallocngHeapAt vg γ pl physAvail slotsAvail := by
  unfold MallocngHeapPAt MallocngHeapAt
  simp only [and_true]

theorem MallocngHeapPAt_true_fn_eq (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) :
    MallocngHeapPAt vg (fun _ _ _ _ _ => True) γ pl = MallocngHeapAt vg γ pl := by
  funext pa sa
  exact MallocngHeapPAt_true_eq vg γ pl pa sa

theorem MallocngHeapCorePAt_imp {vg : VaGranularity} {P Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngHeapCorePAt vg P γ pl physAvail slotsAvail ⊢
      MallocngHeapCorePAt vg Q γ pl physAvail slotsAvail := by
  unfold MallocngHeapCorePAt
  refine sepExists_mono fun st => sepExists_mono fun physExtra =>
    sepExists_mono fun slotsExtra => sepExists_mono fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  exact pure_sepConj_intro_left ⟨hinv, hcap, himp st physExtra slotsExtra hinv hP⟩ Entails.rfl

theorem MallocngHeapPAt_imp {vg : VaGranularity} {P Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat}
    (himp : ∀ st pe se,
      Pure.MallocngStateInv st →
      P st physAvail pe slotsAvail se →
      Q st physAvail pe slotsAvail se) :
    MallocngHeapPAt vg P γ pl physAvail slotsAvail ⊢
      MallocngHeapPAt vg Q γ pl physAvail slotsAvail := by
  rw [MallocngHeapPAt_eq_errno_sep, MallocngHeapPAt_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCorePAt_imp himp)

theorem MallocngHeapCorePAt_to_core {vg : VaGranularity} {P : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} :
    MallocngHeapCorePAt vg P γ pl physAvail slotsAvail ⊢
      MallocngHeapCoreAt vg γ pl physAvail slotsAvail := by
  rw [← MallocngHeapCorePAt_true_eq]
  exact MallocngHeapCorePAt_imp fun _ _ _ _ _ => trivial

theorem MallocngHeapPAt_to_heap {vg : VaGranularity} {P : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {physAvail slotsAvail : Nat} :
    MallocngHeapPAt vg P γ pl physAvail slotsAvail ⊢
      MallocngHeapAt vg γ pl physAvail slotsAvail := by
  rw [← MallocngHeapPAt_true_eq]
  exact MallocngHeapPAt_imp fun _ _ _ _ _ => trivial

theorem MallocngHeapCorePAt_mono {vg : VaGranularity} {P : HeapStatePred} (hmono : P.ShiftMono)
    {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapCorePAt vg P γ pl phys1 slots1 ⊢
      MallocngHeapCorePAt vg P γ pl phys2 slots2 := by
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (phys1 - phys2 + physExtra))
  refine Entails.trans ?_ (sepExists_intro _ (slots1 - slots2 + slotsExtra))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hp_eq : phys2 + (phys1 - phys2 + physExtra) = phys1 + physExtra := by omega
  have hs_eq : slots2 + (slots1 - slots2 + slotsExtra) = slots1 + slotsExtra := by omega
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      phys2 + (phys1 - phys2 + physExtra) ≤ maxHeapPhysInit vg := by omega
  unfold HeapStatePred.ShiftMono at hmono
  refine pure_sepConj_intro_left ⟨hinv, hcap', hmono hp hs hP⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

theorem MallocngHeapPAt_mono {vg : VaGranularity} {P : HeapStatePred} (hmono : P.ShiftMono)
    {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapPAt vg P γ pl phys1 slots1 ⊢
      MallocngHeapPAt vg P γ pl phys2 slots2 := by
  rw [MallocngHeapPAt_eq_errno_sep, MallocngHeapPAt_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCorePAt_mono hmono hp hs)

theorem MallocngHeapCorePAt_init (vg : VaGranularity) {P : HeapStatePred}
    (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ maxHeapPhysInit vg)
    (hP0 : P (Pure.MallocngState.empty brk0) physInit 0 slotsInit 0) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt vg slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapCorePAt vg P γ pl physInit slotsInit := by
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt vg slotsInit
  change R ⊢ |==> ∃ₛ γ : GName, MallocngHeapCorePAt vg P γ pl physInit slotsInit
  have halloc : R ⊢ |==> ((∃ₛ γ, ghostNatMapAuth γ (fun _ => none)) ∗ R) :=
    Entails.trans (by rw [emp_sepConj]; exact Entails.refl R)
      (Entails.trans (sepConj_mono_left R ghostNatMap_alloc_empty) (bupd_frame_r _ R))
  refine Entails.trans halloc (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  unfold MallocngHeapCorePAt
  refine Entails.trans ?_ (sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List Nat))
  have hinv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hbrk
  have hcap : 4096 * (Pure.MallocngState.empty brk0).metaAreas.length +
      ((Pure.MallocngState.empty brk0).groups.map Pure.GroupDesc.physBytes).sum +
      physInit + 0 ≤ maxHeapPhysInit vg := by
    simpa [Pure.MallocngState.empty] using hphys
  refine pure_sepConj_intro_left ⟨hinv, hcap, hP0⟩ ?_
  have htbl : (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
    funext aid; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]
  have hs0 : sepList (fun aid => ghostNatMapFrag γ aid .full []) ([] : List Nat) = emp := rfl
  have hpnone : protNoneRange (Pure.MallocngState.empty brk0).availMetaAreaBrk
      (4096 * (Pure.MallocngState.empty brk0).availMetaAreas) = emp :=
    protNoneRange_zero 0#64
  have hs1 : sepList (metaAreaSep (Pure.MallocngState.empty brk0).secret)
      (Pure.MallocngState.empty brk0).metaAreas = emp := rfl
  have hs2 : sepList (freeMetaNodeSep (Pure.MallocngState.empty brk0).freeMetaRing)
      (Pure.MallocngState.empty brk0).freeMetaRing.zipIdx = emp := rfl
  have hs3 : sepList (groupSepAt vg) (Pure.MallocngState.empty brk0).groups = emp := rfl
  have hbrks : (Pure.MallocngState.empty brk0).brkStart = brk0 := rfl
  have hbrkc : (Pure.MallocngState.empty brk0).brkCur = brk0 := rfl
  rw [htbl, hs0, hpnone, hs1, hs2, hs3, hbrks, hbrkc]
  simp only [Nat.add_zero, emp_sepConj]
  dsimp only [R]
  rw [mallocCtxSep_empty (pl.atomAddr malloc_contextAtom.id) brk0]
  sep_perm

end VerifiedLibraries.Mallocng

end
