/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit

/-!
# Cross-ELF Placement Pullback & Atom-Ownership Transport (`ProofLib.Object.PlacementTransport`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, separation-logic transport).
- **Purpose & Key Exports**:
  1. Pure lookup helpers (`lookupOrId`, `lookupOr`, `lookupAtomShift`) and relocation/target
     remappers (`remapTarget`, `remapTargetOff`, `remapReloc`, `remapReloc0`).
  2. Unified placement pullbacks (`pullPlacement`, `pullPlacement0`, `pullPlacementOff`) with
     complete `@[simp]` projections for `atomAddr`, `symAddr`, `undefWeak`, `gotSlot`, `veneerAt`,
     `targetBase`, `resolveTarget`, and `isUndefWeakTarget`.
  3. Computable (`by decide`) relocation-compatibility and pair-relaxation checkers
     (`nonGotRelocs`, `retaggableRelocs`, `relocPairTargetsAgree`, `relocMatchesTarget`,
     `relocsMatchTarget`) plus relational `RelocCompat`.
  4. General separation-logic transport and retagging theorems for `CodeAtomLoaded`,
     `CodeAtomRangeLoaded` (including signed `delta : Int` shifted sub-ranges),
     `RODataAtomLoaded` (including subslice extraction and `ptsTo` projection),
     `RWDataAtomInit`, `BssDataAtomInit`, `GotSlotFrozen`, and `VeneerLoaded`.
-/

set_option autoImplicit false

public section

namespace AtomSep.ObjLink

open Arm64 Arm64.Obj Arm64.Process AtomSep

/-! ## 1. Pure Lookup Helpers -/

/-- Look up `x` in an association list `pairs`, returning `x` unchanged when absent. -/
@[expose] def lookupOrId {α : Type} [BEq α] : List (α × α) → α → α
  | [], x => x
  | (a, b) :: rest, x => if x == a then b else lookupOrId rest x

/-- Look up `x` in an association list `pairs`, returning `default` when absent. -/
@[expose] def lookupOr {α β : Type} [BEq α] : List (α × β) → β → α → β
  | [], default, _ => default
  | (a, b) :: rest, default, x => if x == a then b else lookupOr rest default x

/-- Look up a per-atom 64-bit address shift, defaulting to `0#64`. -/
@[expose] def lookupAtomShift (pairs : List (AtomId × BitVec 64)) (id : AtomId) : BitVec 64 :=
  lookupOr pairs 0#64 id

@[simp] theorem lookupOrId_nil {α : Type} [BEq α] (x : α) :
    lookupOrId ([] : List (α × α)) x = x := rfl

@[simp] theorem lookupOr_nil {α β : Type} [BEq α] (d : β) (x : α) :
    lookupOr ([] : List (α × β)) d x = d := rfl

@[simp] theorem lookupAtomShift_nil (id : AtomId) :
    lookupAtomShift [] id = 0#64 := rfl

/-! ## 2. Target & Relocation Remapping -/

/-- Whether `t` is a symbol reference (`.sym _ _`). -/
@[expose] def TargetRef.isSym : TargetRef → Bool
  | .sym _ _ => true
  | .atom _ _ => false

/-- Signed address shift contributed by a `TargetRef`'s target atom (`0` for `.sym`). -/
@[expose] def targetAddrShift (addrShift : AtomId → BitVec 64) : TargetRef → Int
  | .atom id _ => (addrShift id).toInt
  | .sym _ _ => 0

/-- Remap a `TargetRef` under `(idMap, symMap)`. -/
@[expose] def remapTarget (idMap : AtomId → AtomId) (symMap : String → String := id) :
    TargetRef → TargetRef
  | .atom id secOff => .atom (idMap id) secOff
  | .sym name weak => .sym (symMap name) weak

/-- Remap a `TargetRef` under an offset-shifting atom map `idMap : AtomId → AtomId × Nat`
    and symbol map `symMap`. -/
@[expose] def remapTargetOff (idMap : AtomId → AtomId × Nat) (symMap : String → String := id) :
    TargetRef → TargetRef
  | .atom id secOff => .atom (idMap id).1 ((idMap id).2 + secOff)
  | .sym name weak => .sym (symMap name) weak

/-- Map a canonical `RelocSite` to a real-binary `RelocSite` under `(idMap, symMap, addrShift)`
    with signed instruction-offset shift `delta`. For `.atom id secOff`, adds `(addrShift id).toInt`
    to `r.addend` so `(pullPlacement pl idMap symMap addrShift).resolveTarget r.target r.addend`
    equals `pl.resolveTarget r'.target r'.addend`. -/
@[expose] def remapReloc (idMap : AtomId → AtomId) (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) (delta : Int := 0)
    (r : RelocSite) : RelocSite :=
  { offset := ((r.offset : Int) + delta).toNat
    kind := r.kind
    target := remapTarget idMap symMap r.target
    addend := r.addend + targetAddrShift addrShift r.target }

/-- Zero-shift `RelocSite` remapper reducing definitionally (`rfl`) on closed relocations. -/
@[expose] def remapReloc0 (idMap : AtomId → AtomId) (symMap : String → String := id)
    (r : RelocSite) : RelocSite :=
  { r with target := remapTarget idMap symMap r.target }

@[simp] theorem targetAddrShift_zero (t : TargetRef) :
    targetAddrShift (fun _ => 0#64) t = 0 := by cases t <;> rfl

@[simp] theorem remapTarget_atom (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) (o : Nat) :
    remapTarget idMap symMap (.atom id o) = .atom (idMap id) o := rfl

@[simp] theorem remapTarget_sym (idMap : AtomId → AtomId) (symMap : String → String) (n : String) (w : Bool) :
    remapTarget idMap symMap (.sym n w) = .sym (symMap n) w := rfl

@[simp] theorem remapTargetOff_atom (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) (o : Nat) :
    remapTargetOff idMap symMap (.atom id o) = .atom (idMap id).1 ((idMap id).2 + o) := rfl

@[simp] theorem remapTargetOff_sym (idMap : AtomId → AtomId × Nat) (symMap : String → String) (n : String) (w : Bool) :
    remapTargetOff idMap symMap (.sym n w) = .sym (symMap n) w := rfl

@[simp] theorem remapReloc_offset (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).offset = ((r.offset : Int) + delta).toNat := rfl

@[simp] theorem remapReloc_kind (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).kind = r.kind := rfl

@[simp] theorem remapReloc_target (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).target = remapTarget idMap symMap r.target := rfl

@[simp] theorem remapReloc_addend (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (r : RelocSite) :
    (remapReloc idMap symMap addrShift delta r).addend =
      r.addend + targetAddrShift addrShift r.target := rfl

@[simp] theorem remapReloc0_offset (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).offset = r.offset := rfl

@[simp] theorem remapReloc0_kind (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).kind = r.kind := rfl

@[simp] theorem remapReloc0_target (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).target = remapTarget idMap symMap r.target := rfl

@[simp] theorem remapReloc0_addend (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    (remapReloc0 idMap symMap r).addend = r.addend := rfl

theorem remapReloc_zero_eq (idMap : AtomId → AtomId) (symMap : String → String) (r : RelocSite) :
    remapReloc idMap symMap (fun _ => 0#64) 0 r = remapReloc0 idMap symMap r := by
  cases r with | mk _ _ target _ => cases target <;> simp [remapReloc, remapReloc0, targetAddrShift]

/-! ## 3. Unified Placement Pullbacks & `@[simp]` Projections -/

/-- Pull a concrete `LinkPlacement` back along `(idMap, symMap)` with optional per-atom signed
    base shifts `addrShift : AtomId → BitVec 64`. -/
@[expose] def pullPlacement (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String := id)
    (addrShift : AtomId → BitVec 64 := fun _ => 0#64) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id) + addrShift id
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTarget idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id) ((off : Int) + (addrShift id).toInt).toNat

/-- Definitional zero-shift specialization of `pullPlacement` (no trailing `+ 0#64`). -/
@[expose] def pullPlacement0 (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String := id) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id)
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTarget idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id) off

/-- Pull a concrete `LinkPlacement` back along an offset-shifting atom map
    `idMap : AtomId → AtomId × Nat` and symbol map `symMap`. -/
@[expose] def pullPlacementOff (pl : LinkPlacement)
    (idMap : AtomId → AtomId × Nat) (symMap : String → String := id) : LinkPlacement where
  atomAddr id := pl.atomAddr (idMap id).1 + BitVec.ofNat 64 (idMap id).2
  symAddr s := pl.symAddr (symMap s)
  undefWeak s := pl.undefWeak (symMap s)
  gotSlot t := pl.gotSlot (remapTargetOff idMap symMap t)
  veneerAt id off := pl.veneerAt (idMap id).1 ((idMap id).2 + off)

theorem pullPlacement_zero_eq (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) :
    pullPlacement pl idMap symMap (fun _ => 0#64) = pullPlacement0 pl idMap symMap := by
  unfold pullPlacement pullPlacement0
  congr 1
  funext id; exact BitVec.add_zero _

@[simp] theorem pullPlacement_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) :
    (pullPlacement pl idMap symMap addrShift).atomAddr id = pl.atomAddr (idMap id) + addrShift id := rfl

@[simp] theorem pullPlacement_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (s : String) :
    (pullPlacement pl idMap symMap addrShift).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacement_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (s : String) :
    (pullPlacement pl idMap symMap addrShift).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacement_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (t : TargetRef) :
    (pullPlacement pl idMap symMap addrShift).gotSlot t = pl.gotSlot (remapTarget idMap symMap t) := rfl

@[simp] theorem pullPlacement_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) (off : Nat) :
    (pullPlacement pl idMap symMap addrShift).veneerAt id off =
      pl.veneerAt (idMap id) ((off : Int) + (addrShift id).toInt).toNat := rfl

@[simp] theorem pullPlacement_targetBase_atom (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (id : AtomId) (o : Nat) :
    (pullPlacement pl idMap symMap addrShift).targetBase (.atom id o) =
      (pl.atomAddr (idMap id) + addrShift id) + BitVec.ofNat 64 o := rfl

@[simp] theorem pullPlacement_targetBase_sym (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (n : String) (w : Bool) :
    (pullPlacement pl idMap symMap addrShift).targetBase (.sym n w) = pl.symAddr (symMap n) := rfl

@[simp] theorem pullPlacement_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId)
    (symMap : String → String) (addrShift : AtomId → BitVec 64) (t : TargetRef) :
    (pullPlacement pl idMap symMap addrShift).isUndefWeakTarget t =
      pl.isUndefWeakTarget (remapTarget idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

@[simp] theorem pullPlacement_resolveTarget_remapReloc (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    (delta : Int) (r : RelocSite) :
    (pullPlacement pl idMap symMap addrShift).resolveTarget r.target r.addend =
      pl.resolveTarget (remapReloc idMap symMap addrShift delta r).target
        (remapReloc idMap symMap addrShift delta r).addend := by
  cases ht : r.target with
  | sym _ _ => simp [pullPlacement, remapReloc, targetAddrShift, LinkPlacement.resolveTarget, LinkPlacement.targetBase, ht]
  | atom id _ =>
    simp only [pullPlacement, remapReloc, targetAddrShift, remapTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase, ht]
    have hadd : BitVec.ofInt 64 (r.addend + (addrShift id).toInt) = BitVec.ofInt 64 r.addend + addrShift id := by
      rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
    rw [hadd]; bv_omega

@[simp] theorem pullPlacement0_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) :
    (pullPlacement0 pl idMap symMap).atomAddr id = pl.atomAddr (idMap id) := rfl

@[simp] theorem pullPlacement0_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (s : String) :
    (pullPlacement0 pl idMap symMap).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacement0_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (s : String) :
    (pullPlacement0 pl idMap symMap).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacement0_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).gotSlot t = pl.gotSlot (remapTarget idMap symMap t) := rfl

@[simp] theorem pullPlacement0_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (id : AtomId) (off : Nat) :
    (pullPlacement0 pl idMap symMap).veneerAt id off = pl.veneerAt (idMap id) off := rfl

@[simp] theorem pullPlacement0_targetBase (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).targetBase t = pl.targetBase (remapTarget idMap symMap t) := by
  cases t <;> rfl

@[simp] theorem pullPlacement0_resolveTarget (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) (a : Int) :
    (pullPlacement0 pl idMap symMap).resolveTarget t a = pl.resolveTarget (remapTarget idMap symMap t) a := by
  simp [LinkPlacement.resolveTarget]

@[simp] theorem pullPlacement0_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId) (symMap : String → String) (t : TargetRef) :
    (pullPlacement0 pl idMap symMap).isUndefWeakTarget t = pl.isUndefWeakTarget (remapTarget idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

@[simp] theorem pullPlacementOff_atomAddr (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) :
    (pullPlacementOff pl idMap symMap).atomAddr id = pl.atomAddr (idMap id).1 + BitVec.ofNat 64 (idMap id).2 := rfl

@[simp] theorem pullPlacementOff_symAddr (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (s : String) :
    (pullPlacementOff pl idMap symMap).symAddr s = pl.symAddr (symMap s) := rfl

@[simp] theorem pullPlacementOff_undefWeak (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (s : String) :
    (pullPlacementOff pl idMap symMap).undefWeak s = pl.undefWeak (symMap s) := rfl

@[simp] theorem pullPlacementOff_gotSlot (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).gotSlot t = pl.gotSlot (remapTargetOff idMap symMap t) := rfl

@[simp] theorem pullPlacementOff_veneerAt (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (id : AtomId) (off : Nat) :
    (pullPlacementOff pl idMap symMap).veneerAt id off = pl.veneerAt (idMap id).1 ((idMap id).2 + off) := rfl

@[simp] theorem pullPlacementOff_targetBase (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).targetBase t = pl.targetBase (remapTargetOff idMap symMap t) := by
  cases t with
  | atom _ _ => simp only [LinkPlacement.targetBase, pullPlacementOff_atomAddr, remapTargetOff_atom]; bv_omega
  | sym _ _ => rfl

@[simp] theorem pullPlacementOff_resolveTarget (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) (a : Int) :
    (pullPlacementOff pl idMap symMap).resolveTarget t a = pl.resolveTarget (remapTargetOff idMap symMap t) a := by
  simp [LinkPlacement.resolveTarget]

@[simp] theorem pullPlacementOff_isUndefWeakTarget (pl : LinkPlacement) (idMap : AtomId → AtomId × Nat) (symMap : String → String) (t : TargetRef) :
    (pullPlacementOff pl idMap symMap).isUndefWeakTarget t = pl.isUndefWeakTarget (remapTargetOff idMap symMap t) := by
  cases t with | atom _ _ => rfl | sym _ w => cases w <;> rfl

/-! ## 4. Computable Pair-Relaxation Checkers & Relational `RelocCompat` -/

/-- Whether `kind` can initiate a linker-relaxable two-instruction pair. -/
@[expose] def isRelaxPairHead : RelocKind → Bool
  | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
  | _ => false

/-- Check that `r` shares its target and addend with an optional adjacent `+4` site. -/
@[expose] def optRelocSameTargetAddend (r : RelocSite) : Option RelocSite → Bool
  | some r2 => r.target == r2.target && r.addend == r2.addend
  | none => true

/-- Check that every relocation in `rels` is non-GOT / non-TLS-IE and every `.adrpHi21` shares
    its target and addend with any adjacent `+4` relocation. -/
@[expose] def nonGotRelocs (rels : List RelocSite) : Bool :=
  rels.all (fun r => !r.kind.isGotOrTlsIe) &&
  rels.all (fun r => if r.kind == .adrpHi21 then optRelocSameTargetAddend r (relocSiteAt rels (r.offset + 4)) else true)

/-- Check that every relocation in `rels` is either non-GOT / non-TLS-IE or a `.sym`-targeted
    GOT / TLS-IE relocation, and every relaxable pair head agrees on target and addend with any
    adjacent `+4` relocation. -/
@[expose] def retaggableRelocs (rels : List RelocSite) : Bool :=
  rels.all (fun r => !r.kind.isGotOrTlsIe || r.target.isSym) &&
  rels.all (fun r => if isRelaxPairHead r.kind then optRelocSameTargetAddend r (relocSiteAt rels (r.offset + 4)) else true)

/-- Helper comparing adjacent `+4` relocation pairs between two lists. -/
@[expose] def optPairTargetsAgree (r₁ r₂ : RelocSite) : Option RelocSite → Option RelocSite → Bool
  | some n₁, some n₂ => ((r₁.target == n₁.target) == (r₂.target == n₂.target)) && ((r₁.addend == n₁.addend) == (r₂.addend == n₂.addend))
  | none, none => true
  | _, _ => false

/-- Computable check that relaxable two-instruction pairs (`relaxableAdrpAddAt`,
    `relaxableGotPairAt`, `relaxableTlsIePairAt`) and GOT/TLS-IE zero-addend guards behave
    identically on aligned relocation lists `rels₁` and `rels₂`. -/
@[expose] def relocPairTargetsAgree (rels₁ rels₂ : List RelocSite) : Bool :=
  (rels₁.zip rels₂).all fun (r₁, r₂) =>
    (!r₁.kind.isGotOrTlsIe || ((r₁.addend == 0) == (r₂.addend == 0))) &&
    if isRelaxPairHead r₁.kind then
      optPairTargetsAgree r₁ r₂ (relocSiteAt rels₁ (r₁.offset + 4)) (relocSiteAt rels₂ (r₂.offset + 4))
    else true

/-- Check whether two `.call26`/`.jump26` relocations on `.atom` targets fold non-negative
    addends into `secOff` with the same effective byte offset. -/
@[expose] def relocCallAddendFolds : RelocKind → TargetRef → Int → TargetRef → Int → Bool
  | .call26, .atom id₁ off₁, Int.ofNat k₁, .atom id₂ off₂, Int.ofNat k₂ => id₁ == id₂ && off₁ + k₁ == off₂ + k₂
  | .jump26, .atom id₁ off₁, Int.ofNat k₁, .atom id₂ off₂, Int.ofNat k₂ => id₁ == id₂ && off₁ + k₁ == off₂ + k₂
  | _, _, _, _, _ => false

/-- Computable check that `r₁` and `r₂` match under `(idMap, symMap)` (with offset-shifting
    `idMap : AtomId → AtomId × Nat`), allowing non-negative `.call26`/`.jump26` addends on
    `.atom` targets to fold into `secOff`. -/
@[expose] def relocMatchesTarget (idMap : AtomId → AtomId × Nat)
    (symMap : String → String := id) (r₁ r₂ : RelocSite) : Bool :=
  r₁.offset == r₂.offset && r₁.kind == r₂.kind &&
  ((r₁.target == remapTargetOff idMap symMap r₂.target && r₁.addend == r₂.addend) ||
    relocCallAddendFolds r₁.kind r₁.target r₁.addend (remapTargetOff idMap symMap r₂.target) r₂.addend)

/-- Pointwise computable check that `rels₁` and `rels₂` match under `relocMatchesTarget`. -/
@[expose] def relocsMatchTarget (idMap : AtomId → AtomId × Nat)
    (symMap : String → String := id) : List RelocSite → List RelocSite → Bool
  | [], [] => true
  | r₁ :: rs₁, r₂ :: rs₂ => relocMatchesTarget idMap symMap r₁ r₂ && relocsMatchTarget idMap symMap rs₁ rs₂
  | _, _ => false

/-- General relational compatibility of two relocation sites `(r₁, r₂)` under placements
    `(pl₁, pl₂)` and owning atom IDs `(atomId₁, atomId₂)`: identical offset, kind, resolved
    target `S + A`, direct-branch weak-undef/veneer metadata, and GOT/TLS-IE slot address. -/
@[expose] def RelocCompat (pl₁ pl₂ : LinkPlacement) (atomId₁ atomId₂ : AtomId)
    (r₁ r₂ : RelocSite) : Prop :=
  r₁.offset = r₂.offset ∧ r₁.kind = r₂.kind ∧
  pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend ∧
  (r₁.kind = .call26 ∨ r₁.kind = .jump26 →
    pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target ∧
    pl₁.veneerAt atomId₁ r₁.offset = pl₂.veneerAt atomId₂ r₂.offset) ∧
  (r₁.kind.isGotOrTlsIe = true → pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target)

theorem retaggableRelocs_of_nonGot {rels : List RelocSite} (h : nonGotRelocs rels = true) :
    retaggableRelocs rels = true := by
  unfold nonGotRelocs at h; unfold retaggableRelocs
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨fun r hr => by simp [h.1 r hr], fun r hr => ?_⟩
  have hng := h.1 r hr
  cases hk : r.kind <;> simp [hk, RelocKind.isGotOrTlsIe] at hng
  all_goals
    have h2 := h.2 r hr
    simp only [hk, isRelaxPairHead, beq_iff_eq, reduceCtorEq, ↓reduceIte] at h2 ⊢
    try exact h2

/-- Pointwise binary relation lifted to two lists of equal length. -/
inductive ListForall₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListForall₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} :
      R a b → ListForall₂ R as bs → ListForall₂ R (a :: as) (b :: bs)

theorem ListForall₂.imp {α β : Type} {R S : α → β → Prop} {xs : List α} {ys : List β}
    (h : ListForall₂ R xs ys) (f : ∀ a b, R a b → S a b) : ListForall₂ S xs ys := by
  induction h with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (f _ _ hr) ih

theorem ListForall₂.of_refl {α : Type} {R : α → α → Prop} :
    ∀ {xs : List α}, (∀ x ∈ xs, R x x) → ListForall₂ R xs xs
  | [], _ => .nil
  | x :: _, h => .cons (h x List.mem_cons_self)
      (ListForall₂.of_refl fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem relocPairTargetsAgree_refl (rels : List RelocSite) :
    relocPairTargetsAgree rels rels = true := by
  have hdiag : ∀ (xs : List RelocSite) (q : RelocSite × RelocSite), q ∈ xs.zip xs → q.1 = q.2 := by
    intro xs; induction xs with
    | nil => intro _ hq; cases hq
    | cons _ _ ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · rfl
      · exact ih q hq'
  unfold relocPairTargetsAgree; rw [List.all_eq_true]
  intro ⟨r₁, r₂⟩ hp
  have heq : r₁ = r₂ := hdiag rels (r₁, r₂) hp; subst heq
  simp only [beq_self_eq_true, Bool.or_true, Bool.true_and]
  split
  · cases relocSiteAt rels (r₁.offset + 4) <;> simp [optPairTargetsAgree]
  · rfl

/-! ## 5. Internal Shifted Word-Loop & Data-Loop Transport Engine -/

private def RelocCompatShift (pl₁ pl₂ : LinkPlacement) (atomId₁ atomId₂ : AtomId)
    (delta : Int) (r₁ r₂ : RelocSite) : Prop :=
  0 ≤ (r₂.offset : Int) + delta ∧ r₁.offset = ((r₂.offset : Int) + delta).toNat ∧
  r₁.kind = r₂.kind ∧
  pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend ∧
  (r₁.kind = .call26 ∨ r₁.kind = .jump26 →
    pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target ∧
    pl₁.veneerAt atomId₁ r₁.offset = pl₂.veneerAt atomId₂ r₂.offset) ∧
  (r₁.kind.isGotOrTlsIe = true → pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target)

private theorem relocCompatShift_zero_of_compat {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {r₁ r₂ : RelocSite} (h : RelocCompat pl₁ pl₂ id₁ id₂ r₁ r₂) :
    RelocCompatShift pl₁ pl₂ id₁ id₂ 0 r₁ r₂ := by
  rcases h with ⟨hoff, hkind, hres, hcall, hgot⟩
  exact ⟨by omega, by simpa using hoff, hkind, hres, hcall, hgot⟩

private theorem relocSiteAt_of_compatShift {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId}
    {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShift pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) :
    (relocSiteAt rels₁ ((off : Int) + delta).toNat = none ∧ relocSiteAt rels₂ off = none) ∨
    (∃ r₁ r₂, relocSiteAt rels₁ ((off : Int) + delta).toNat = some r₁ ∧
      relocSiteAt rels₂ off = some r₂ ∧ RelocCompatShift pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      (r₁, r₂) ∈ rels₁.zip rels₂) := by
  induction hfor with
  | nil => left; exact ⟨rfl, rfl⟩
  | @cons r₁ r₂ rs₁ rs₂ hrc _ ih =>
    have hr_ge := hrc.1; have hr_off := hrc.2.1
    simp only [relocSiteAt, List.find?_cons]
    by_cases heq : r₂.offset = off
    · have h1 : (r₁.offset == ((off : Int) + delta).toNat) = true := by rw [hr_off, heq]; simp
      have h2 : (r₂.offset == off) = true := by simp [heq]
      rw [h1, h2]; right; exact ⟨r₁, r₂, rfl, rfl, hrc, List.mem_cons_self⟩
    · have h1 : (r₁.offset == ((off : Int) + delta).toNat) = false := beq_false_of_ne (by omega)
      have h2 : (r₂.offset == off) = false := beq_false_of_ne heq
      rw [h1, h2]
      rcases ih with hnone | ⟨s₁, s₂, hs₁, hs₂, hsrc, hmem⟩
      · left; exact hnone
      · right; exact ⟨s₁, s₂, hs₁, hs₂, hsrc, List.mem_cons_of_mem _ hmem⟩

private theorem singleRelocRealizesWord_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {r₁ r₂ : RelocSite} {pc : BitVec 64}
    {off₁ off₂ : Nat} {w0 wElf : BitVec 32}
    (hrc : RelocCompatShift pl₁ pl₂ id₁ id₂ delta r₁ r₂)
    (ho₁ : r₁.offset = off₁) (ho₂ : r₂.offset = off₂) :
    singleRelocRealizesWord id₁ pl₁ pc off₁ w0 wElf r₁ =
      singleRelocRealizesWord id₂ pl₂ pc off₂ w0 wElf r₂ := by
  rcases hrc with ⟨_, _, hkind, hres, hcall, hgot⟩
  unfold singleRelocRealizesWord; rw [hkind, hres]
  cases hk : r₂.kind with
  | call26 => obtain ⟨hwk, hven⟩ := hcall (Or.inl (hkind.trans hk)); rw [ho₁, ho₂] at hven; simp only [hwk, hven]
  | jump26 => obtain ⟨hwk, hven⟩ := hcall (Or.inr (hkind.trans hk)); rw [ho₁, ho₂] at hven; simp only [hwk, hven]
  | adrGotPage | ld64GotLo12Nc | tlsieAdrGottprelPage21 | tlsieLd64GottprelLo12Nc =>
    simp only [hgot (by rw [hkind, hk]; rfl)]
  | _ => rfl

private theorem relaxableAdrpAddWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShift pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableAdrpAddWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableAdrpAddWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableAdrpAddWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableAdrpAddWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShift pl₁ pl₂ id₁ id₂ delta r₁ r₂) := by
  unfold relaxableAdrpAddWords
  rcases relocSiteAt_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [h1, h2]
  · simp only [h1, h2]; have hk := hrc.2.2.1; rw [hk]
    by_cases hki : (r₂.kind != .adrpHi21) = true
    · left; simp [hki]
    · simp only [Bool.not_eq_true] at hki; rw [hki]; simp only [Bool.false_eq_true, ↓reduceIte]
      have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
      rw [h4]
      rcases relocSiteAt_of_compatShift hfor (off := off + 4) (by omega) with ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, _⟩
      · left; simp only [n1, n2, and_self]
      · simp only [n1, n2]
        have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
        have hr2k : r₂.kind = .adrpHi21 := by simpa [bne] using hki
        simp only [Bool.and_eq_true, hk, hr2k, isRelaxPairHead, ↓reduceIte,
          (relocSiteAt_some h1).2, (relocSiteAt_some h2).2, h4, n1, n2,
          optPairTargetsAgree, beq_iff_eq] at hpa
        rw [hsrc.2.2.1, hpa.2.1, hpa.2.2]
        split
        · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc⟩
        · left; exact ⟨rfl, rfl⟩

private theorem relaxableGotPairWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShift pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableGotPairWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableGotPairWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableGotPairWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableGotPairWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShift pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      r₁.kind = .adrGotPage ∧ r₁.addend = 0 ∧ r₂.addend = 0) := by
  unfold relaxableGotPairWords
  rcases relocSiteAt_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [h1, h2]
  · simp only [h1, h2]; have hk := hrc.2.2.1; rw [hk]
    by_cases hkind : r₂.kind = .adrGotPage
    · have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
      simp only [Bool.and_eq_true, hk, hkind, RelocKind.isGotOrTlsIe, Bool.not_true,
        Bool.false_or, isRelaxPairHead, ↓reduceIte, beq_iff_eq] at hpa
      have hadd1 : (r₁.addend != 0) = (r₂.addend != 0) := by simp only [bne, hpa.1]
      rw [hadd1]
      by_cases hki : (r₂.kind != .adrGotPage || r₂.addend != 0) = true
      · left; simp [hki]
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hki
        have hr2a0 : r₂.addend = 0 := hki.2
        have hr1a0 : r₁.addend = 0 := by simpa [hr2a0] using hpa.1
        simp only [hkind, hr2a0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
        rw [h4]
        rcases relocSiteAt_of_compatShift hfor (off := off + 4) (by omega) with ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, hsmem⟩
        · left; simp only [n1, n2, and_self]
        · simp only [n1, n2]
          have hsk := hsrc.2.2.1
          have hpa2 := hpa.2
          simp only [(relocSiteAt_some h1).2, (relocSiteAt_some h2).2, h4, n1, n2,
            optPairTargetsAgree, Bool.and_eq_true, beq_iff_eq] at hpa2
          by_cases hsk2 : s₂.kind = .ld64GotLo12Nc
          · have hspa := List.all_eq_true.mp hpairs (s₁, s₂) hsmem
            simp only [Bool.and_eq_true, hsk, hsk2, RelocKind.isGotOrTlsIe, Bool.not_true,
              Bool.false_or, beq_iff_eq] at hspa
            rw [hsk, hpa2.1, hspa.1]
            split
            · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc, hk.trans hkind, hr1a0, hr2a0⟩
            · left; exact ⟨rfl, rfl⟩
          · rw [hsk, beq_false_of_ne hsk2]; left; simp
    · left; simp [bne_iff_ne.mpr hkind]

private theorem relaxableTlsIePairWords_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompatShift pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    {off : Nat} (hoff : 0 ≤ (off : Int) + delta) (w0 w1 : BitVec 32) :
    (relaxableTlsIePairWords rels₁ ((off : Int) + delta).toNat w0 w1 = none ∧
      relaxableTlsIePairWords rels₂ off w0 w1 = none) ∨
    (∃ rd r₁ r₂, relaxableTlsIePairWords rels₁ ((off : Int) + delta).toNat w0 w1 = some (rd, r₁) ∧
      relaxableTlsIePairWords rels₂ off w0 w1 = some (rd, r₂) ∧
      RelocCompatShift pl₁ pl₂ id₁ id₂ delta r₁ r₂ ∧
      r₁.kind = .tlsieAdrGottprelPage21 ∧ r₁.addend = 0 ∧ r₂.addend = 0) := by
  unfold relaxableTlsIePairWords
  rcases relocSiteAt_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, hmem⟩
  · left; simp [h1, h2]
  · simp only [h1, h2]; have hk := hrc.2.2.1; rw [hk]
    by_cases hkind : r₂.kind = .tlsieAdrGottprelPage21
    · have hpa := List.all_eq_true.mp hpairs (r₁, r₂) hmem
      simp only [Bool.and_eq_true, hk, hkind, RelocKind.isGotOrTlsIe, Bool.not_true,
        Bool.false_or, isRelaxPairHead, ↓reduceIte, beq_iff_eq] at hpa
      have hadd1 : (r₁.addend != 0) = (r₂.addend != 0) := by simp only [bne, hpa.1]
      rw [hadd1]
      by_cases hki : (r₂.kind != .tlsieAdrGottprelPage21 || r₂.addend != 0) = true
      · left; simp [hki]
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hki
        have hr2a0 : r₂.addend = 0 := hki.2
        have hr1a0 : r₁.addend = 0 := by simpa [hr2a0] using hpa.1
        simp only [hkind, hr2a0, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
        rw [h4]
        rcases relocSiteAt_of_compatShift hfor (off := off + 4) (by omega) with ⟨n1, n2⟩ | ⟨s₁, s₂, n1, n2, hsrc, hsmem⟩
        · left; simp only [n1, n2, and_self]
        · simp only [n1, n2]
          have hsk := hsrc.2.2.1
          have hpa2 := hpa.2
          simp only [(relocSiteAt_some h1).2, (relocSiteAt_some h2).2, h4, n1, n2,
            optPairTargetsAgree, Bool.and_eq_true, beq_iff_eq] at hpa2
          by_cases hsk2 : s₂.kind = .tlsieLd64GottprelLo12Nc
          · have hspa := List.all_eq_true.mp hpairs (s₁, s₂) hsmem
            simp only [Bool.and_eq_true, hsk, hsk2, RelocKind.isGotOrTlsIe, Bool.not_true,
              Bool.false_or, beq_iff_eq] at hspa
            rw [hsk, hpa2.1, hspa.1]
            split
            · right; exact ⟨_, r₁, r₂, rfl, rfl, hrc, hk.trans hkind, hr1a0, hr2a0⟩
            · left; exact ⟨rfl, rfl⟩
          · rw [hsk, beq_false_of_ne hsk2]; left; simp
    · left; simp [bne_iff_ne.mpr hkind]

private theorem codeRangeRealizesWords_eq_of_compatShift {pl₁ pl₂ : LinkPlacement}
    {id₁ id₂ : AtomId} {delta : Int} {rels₁ rels₂ : List RelocSite} {base₁ base₂ : BitVec 64}
    (hfor : ListForall₂ (RelocCompatShift pl₁ pl₂ id₁ id₂ delta) rels₁ rels₂)
    (hpairs : relocPairTargetsAgree rels₁ rels₂ = true)
    (hpc : ∀ o : Nat, 0 ≤ (o : Int) + delta →
      base₁ + BitVec.ofNat 64 ((o : Int) + delta).toNat = base₂ + BitVec.ofNat 64 o) :
    ∀ (k off : Nat) (atomRest sliceRest : List (BitVec 8)),
      0 ≤ (off : Int) + delta →
      codeRangeRealizesWords id₁ rels₁ pl₁ base₁ k ((off : Int) + delta).toNat atomRest sliceRest =
      codeRangeRealizesWords id₂ rels₂ pl₂ base₂ k off atomRest sliceRest := by
  intro k
  refine Nat.strongRecOn (motive := fun n =>
    ∀ (off : Nat) (atomRest sliceRest : List (BitVec 8)), 0 ≤ (off : Int) + delta →
      codeRangeRealizesWords id₁ rels₁ pl₁ base₁ n ((off : Int) + delta).toNat atomRest sliceRest =
      codeRangeRealizesWords id₂ rels₂ pl₂ base₂ n off atomRest sliceRest) k ?_
  intro n ih off atomRest sliceRest hoff
  match n with
  | 0 => rfl
  | 1 =>
    simp only [codeRangeRealizesWords, hpc off hoff]
    rcases relocSiteAt_of_compatShift hfor hoff with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, _⟩
    · simp [h1, h2]
    · simp only [h1, h2]
      exact singleRelocRealizesWord_of_compatShift hrc (relocSiteAt_some h1).2 (relocSiteAt_some h2).2
  | k' + 2 =>
    simp only [codeRangeRealizesWords, hpc off hoff]
    have h8 : ((off : Int) + delta).toNat + 8 = (((off + 8 : Nat) : Int) + delta).toNat := by omega
    rcases relaxableAdrpAddWords_of_compatShift hfor hpairs hoff
        (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
      ⟨h1, h2⟩ | ⟨_, _, _, h1, h2, hrc⟩
    · simp only [h1, h2]
      rcases relaxableGotPairWords_of_compatShift hfor hpairs hoff
          (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
        ⟨g1, g2⟩ | ⟨_, r₁, r₂, g1, g2, hrc, hk1, ha1, ha2⟩
      · simp only [g1, g2]
        rcases relaxableTlsIePairWords_of_compatShift hfor hpairs hoff
            (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) with
          ⟨t1, t2⟩ | ⟨_, r₁, r₂, t1, t2, hrc, hk1, ha1, ha2⟩
        · simp only [t1, t2]
          have h4 : ((off : Int) + delta).toNat + 4 = (((off + 4 : Nat) : Int) + delta).toNat := by omega
          rw [h4]
          have hih := ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4) (by omega)
          rcases relocSiteAt_of_compatShift hfor hoff with ⟨s1, s2⟩ | ⟨r₁, r₂, s1, s2, hrc, _⟩
          · simp only [s1, s2, hih]
          · simp only [s1, s2]
            rw [singleRelocRealizesWord_of_compatShift hrc (relocSiteAt_some s1).2 (relocSiteAt_some s2).2, hih]
        · have htb : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target := by
            have hres := hrc.2.2.2.1; rw [ha1, ha2, LinkPlacement.resolveTarget_zero, LinkPlacement.resolveTarget_zero] at hres; exact hres
          have hgt := hrc.2.2.2.2.2 (by rw [hk1]; rfl)
          simp only [t1, t2, htb, hgt, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]
      · have htb : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target := by
          have hres := hrc.2.2.2.1; rw [ha1, ha2, LinkPlacement.resolveTarget_zero, LinkPlacement.resolveTarget_zero] at hres; exact hres
        have hgt := hrc.2.2.2.2.2 (by rw [hk1]; rfl)
        simp only [g1, g2, htb, hgt, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]
    · simp only [h1, h2, hrc.2.2.2.1, h8, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by omega)]

private theorem codeRangeRealizesWords_eq_codeAtomRealizesWords (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (k off : Nat) (atomRest sliceRest : List (BitVec 8)),
      atomRest = atom.bytes.drop off → off + 4 * k ≤ atom.bytes.length →
      codeRangeRealizesWords atom.id atom.relocs pl base k off atomRest sliceRest =
        codeAtomRealizesWords atom pl base k off atomRest sliceRest := by
  intro k
  refine Nat.strongRecOn (motive := fun n =>
    ∀ (off : Nat) (atomRest sliceRest : List (BitVec 8)),
      atomRest = atom.bytes.drop off → off + 4 * n ≤ atom.bytes.length →
      codeRangeRealizesWords atom.id atom.relocs pl base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest) k ?_
  intro n ih off atomRest sliceRest hrest hlen
  match n with
  | 0 => rfl
  | 1 => rfl
  | k' + 2 =>
    simp only [codeRangeRealizesWords, codeAtomRealizesWords]
    have hw0 : word32OfBytesLE atomRest 0 = word32OfBytesLE atom.bytes off := by rw [hrest]; simp [word32OfBytesLE]
    have hw1 : word32OfBytesLE atomRest 4 = word32OfBytesLE atom.bytes (off + 4) := by
      rw [hrest]; simp [word32OfBytesLE, List.getD_eq_getElem?_getD, Nat.add_assoc]
    have hadrp : relaxableAdrpAddWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableAdrpAddAt atom off := by rw [hw0, hw1]; rfl
    have hgot : relaxableGotPairWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableGotPairAt atom off := by rw [hw0, hw1]; rfl
    have htls : relaxableTlsIePairWords atom.relocs off (word32OfBytesLE atomRest 0) (word32OfBytesLE atomRest 4) =
        relaxableTlsIePairAt atom off := by rw [hw0, hw1]; rfl
    have h8 := ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8) (by rw [hrest, List.drop_drop, Nat.add_comm]) (by omega)
    have h4 := ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4) (by rw [hrest, List.drop_drop, Nat.add_comm]) (by omega)
    rw [hadrp]; cases relaxableAdrpAddAt atom off with
    | some _ => dsimp only; rw [h8]
    | none =>
      rw [hgot]; cases relaxableGotPairAt atom off with
      | some _ => dsimp only; rw [h8]
      | none =>
        rw [htls]; cases relaxableTlsIePairAt atom off with
        | some _ => dsimp only; rw [h8]
        | none => dsimp only; rw [h4]

private theorem relocs_all_offset_of_compat {pl₁ pl₂ : LinkPlacement} {id₁ id₂ : AtomId}
    {rels₁ rels₂ : List RelocSite}
    (hfor : ListForall₂ (RelocCompat pl₁ pl₂ id₁ id₂) rels₁ rels₂) (n : Nat) :
    rels₁.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) =
    rels₂.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ n)) := by
  induction hfor with
  | nil => rfl
  | cons hrc _ ih => simp only [List.all_cons, hrc.1, ih]

private theorem dataAtomRealizesBytes_eq_of_compat {d₁ d₂ : ObjDataAtom}
    {pl₁ pl₂ : LinkPlacement} {base : BitVec 64}
    (hsize : d₁.size = d₂.size)
    (hfor : ListForall₂ (RelocCompat pl₁ pl₂ d₁.id d₂.id) d₁.relocs d₂.relocs) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes d₁ pl₁ base fuel off atomRest sliceRest =
      dataAtomRealizesBytes d₂ pl₂ base fuel off atomRest sliceRest := by
  have hshift := hfor.imp (fun _ _ h => relocCompatShift_zero_of_compat h)
  intro fuel; induction fuel with
  | zero => intro _ _ _; unfold dataAtomRealizesBytes; rw [hsize]
  | succ fuel ih =>
    intro off atomRest sliceRest
    unfold dataAtomRealizesBytes; rw [hsize]
    split
    · rfl
    · have hsite := relocSiteAt_of_compatShift hshift (off := off) (by omega)
      simp only [Int.add_zero, Int.toNat_natCast] at hsite
      rcases hsite with ⟨h1, h2⟩ | ⟨r₁, r₂, h1, h2, hrc, _⟩
      · simp only [h1, h2, ih]
      · simp only [h1, h2, hrc.2.2.1, hrc.2.2.2.1]; cases r₂.kind <;> simp only [ih]

private theorem dataAtomRealizesBytes_noRelocs_self (atom : ObjDataAtom) (pl : LinkPlacement)
    (base : BitVec 64) (hnorel : atom.relocs = []) :
    ∀ (fuel off : Nat) (bs : List (BitVec 8)),
      off + fuel ≥ atom.size → dataAtomRealizesBytes atom pl base fuel off bs bs = true
  | 0, _, _, hge => by unfold dataAtomRealizesBytes; simp; omega
  | fuel + 1, off, bs, hge => by
    unfold dataAtomRealizesBytes
    split
    · rfl
    · simp only [hnorel, relocSiteAt, List.find?_nil, beq_self_eq_true, Bool.true_and]
      exact dataAtomRealizesBytes_noRelocs_self atom pl base hnorel fuel (off + 1) bs.tail (by omega)

private theorem forall₂_remapReloc (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {realId canonId : AtomId} {delta : Int}
    (hid : realId = idMap canonId) (hshift : (addrShift canonId).toInt = delta)
    {rels : List RelocSite} (hge : ∀ r ∈ rels, 0 ≤ (r.offset : Int) + delta) :
    ListForall₂ (RelocCompatShift pl (pullPlacement pl idMap symMap addrShift) realId canonId delta)
      (rels.map (remapReloc idMap symMap addrShift delta)) rels := by
  induction rels with
  | nil => exact ListForall₂.nil
  | cons r rs ih =>
    refine ListForall₂.cons ⟨hge r List.mem_cons_self, rfl, rfl,
      (pullPlacement_resolveTarget_remapReloc pl idMap symMap addrShift delta r).symm,
      fun _ => ⟨(pullPlacement_isUndefWeakTarget pl idMap symMap addrShift r.target).symm,
        by simp [pullPlacement, hid, hshift]⟩, fun _ => rfl⟩
      (ih fun r' hr' => hge r' (List.mem_cons_of_mem _ hr'))

private theorem forall₂_relocCompat_remap0 (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {realId canonId : AtomId} {realRels canonRels : List RelocSite}
    (hid : realId = idMap canonId) (hshift0 : addrShift canonId = 0#64)
    (hrels : realRels = canonRels.map (remapReloc idMap symMap addrShift 0)) :
    ListForall₂ (RelocCompat pl (pullPlacement pl idMap symMap addrShift) realId canonId)
      realRels canonRels := by
  have hshift_int : (addrShift canonId).toInt = 0 := by rw [hshift0]; rfl
  rw [hrels]
  exact (forall₂_remapReloc pl idMap symMap addrShift hid hshift_int (fun _ _ => by omega)).imp
    fun _ _ ⟨_, hoff, hk, hres, hcall, hgot⟩ => ⟨by simpa using hoff, hk, hres, hcall, hgot⟩

private theorem forall₂_relocCompat_unchanged (pl : LinkPlacement)
    (idMap : AtomId → AtomId) (symMap : String → String) (addrShift : AtomId → BitVec 64)
    {atomId : AtomId} {rels : List RelocSite}
    (hid : idMap atomId = atomId) (hshift0 : addrShift atomId = 0#64)
    (hrels : ∀ r ∈ rels,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    ListForall₂ (RelocCompat pl (pullPlacement pl idMap symMap addrShift) atomId atomId) rels rels := by
  refine ListForall₂.of_refl fun r hr => ?_
  have hfix := hrels r hr
  have ht_eq : remapTarget idMap symMap r.target = r.target := by
    cases ht : r.target with
    | atom id secOff => simp [remapTarget, (hfix.1 id secOff ht).1]
    | sym name weak => simp [remapTarget, hfix.2 name weak ht]
  have hres : pl.resolveTarget r.target r.addend =
      (pullPlacement pl idMap symMap addrShift).resolveTarget r.target r.addend := by
    cases ht : r.target with
    | atom id secOff =>
      obtain ⟨hi, hs⟩ := hfix.1 id secOff ht
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, pullPlacement, hi, hs]
    | sym name weak =>
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, pullPlacement, hfix.2 name weak ht]
  exact ⟨rfl, rfl, hres, fun _ => ⟨by simp [pullPlacement_isUndefWeakTarget, ht_eq],
    by simp [pullPlacement, hid, hshift0]⟩, fun _ => by simp [pullPlacement_gotSlot, ht_eq]⟩

private theorem relocSiteAt_remap (idMap : AtomId → AtomId) (symMap : String → String)
    (addrShift : AtomId → BitVec 64) (delta : Int) (rels : List RelocSite) (off : Nat)
    (hrels_ge : ∀ r ∈ rels, 0 ≤ (r.offset : Int) + delta) (hoff_ge : 0 ≤ (off : Int) + delta) :
    relocSiteAt (rels.map (remapReloc idMap symMap addrShift delta)) ((off : Int) + delta).toNat =
      (relocSiteAt rels off).map (remapReloc idMap symMap addrShift delta) := by
  induction rels with
  | nil => rfl
  | cons r rs ih =>
    unfold relocSiteAt at ih ⊢
    simp only [List.map_cons, List.find?_cons, remapReloc_offset]
    have hr_ge := hrels_ge r List.mem_cons_self
    have hbeq : (((r.offset : Int) + delta).toNat == ((off : Int) + delta).toNat) = (r.offset == off) := by
      by_cases h : r.offset = off
      · subst h; simp
      · rw [beq_false_of_ne (by omega), beq_false_of_ne h]
    rw [hbeq]; cases (r.offset == off)
    · exact ih (fun r' hr' => hrels_ge r' (List.mem_cons_of_mem _ hr'))
    · rfl

theorem relocPairTargetsAgree_of_retaggable (idMap : AtomId → AtomId)
    (symMap : String → String := id) (addrShift : AtomId → BitVec 64 := fun _ => 0#64)
    (delta : Int := 0) {rels : List RelocSite}
    (hret : retaggableRelocs rels = true) (hge : ∀ r ∈ rels, 0 ≤ (r.offset : Int) + delta) :
    relocPairTargetsAgree (rels.map (remapReloc idMap symMap addrShift delta)) rels = true := by
  have hzip : ∀ (xs : List RelocSite) (p : RelocSite × RelocSite),
      p ∈ (xs.map (remapReloc idMap symMap addrShift delta)).zip xs →
      p.2 ∈ xs ∧ p.1 = remapReloc idMap symMap addrShift delta p.2 := by
    intro xs; induction xs with
    | nil => intro _ hp; cases hp
    | cons _ _ ih =>
      intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨List.mem_cons_self, rfl⟩
      · obtain ⟨hm, heq⟩ := ih p hp'; exact ⟨List.mem_cons_of_mem _ hm, heq⟩
  unfold retaggableRelocs at hret; simp only [Bool.and_eq_true, List.all_eq_true] at hret
  unfold relocPairTargetsAgree; rw [List.all_eq_true]
  intro ⟨r₁, r₂⟩ hp
  obtain ⟨hr2_mem, hr1_eq⟩ := hzip rels (r₁, r₂) hp; dsimp only at hr2_mem hr1_eq; subst hr1_eq
  simp only [remapReloc_kind, remapReloc_offset, remapReloc_addend, Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have hsym := hret.1 r₂ hr2_mem
    cases hgot : r₂.kind.isGotOrTlsIe
    · simp
    · simp only [hgot, Bool.not_true, Bool.false_or] at hsym ⊢
      cases ht : r₂.target with
      | atom _ _ => simp [ht, TargetRef.isSym] at hsym
      | sym _ _ => simp [targetAddrShift]
  · by_cases hhead : isRelaxPairHead r₂.kind = true
    · simp only [hhead, ↓reduceIte]
      have hr2_ge := hge r₂ hr2_mem
      have h4 : ((r₂.offset : Int) + delta).toNat + 4 = (((r₂.offset + 4 : Nat) : Int) + delta).toNat := by omega
      rw [h4, relocSiteAt_remap idMap symMap addrShift delta rels (r₂.offset + 4) hge (by omega)]
      have hpair := hret.2 r₂ hr2_mem; simp only [hhead, ↓reduceIte] at hpair
      cases hf2 : relocSiteAt rels (r₂.offset + 4) with
      | none => rfl
      | some n₂ =>
        simp only [hf2, optRelocSameTargetAddend, Bool.and_eq_true, beq_iff_eq] at hpair
        simp only [Option.map_some, optPairTargetsAgree, remapReloc_target, remapReloc_addend,
          hpair.1, hpair.2, beq_self_eq_true, Bool.and_self]
    · simp [hhead]

private theorem dataAtomRealizesSlice_imp_of_compat {real canon : ObjDataAtom}
    {pl₁ pl₂ : LinkPlacement} {slice : List (BitVec 8)}
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0)
    (hsize : real.size = canon.size) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs)
    (hreal : dataAtomRealizesSlice real pl₁ slice = true) :
    dataAtomRealizesSlice canon pl₂ slice = true := by
  unfold dataAtomRealizesSlice at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨hslen, hal_r⟩, hbnd_r⟩, hbytes_r⟩ := hreal
  have hal_c : (pl₂.atomAddr canon.id).toNat % Nat.max canon.align 1 = 0 := by
    rw [← haddr]
    exact Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
  refine ⟨⟨⟨by rw [← hsize]; exact hslen, hal_c⟩, by rw [← haddr, ← hsize]; exact hbnd_r⟩, ?_⟩
  rw [← haddr, ← hsize, ← hbytes, ← dataAtomRealizesBytes_eq_of_compat hsize hrels]; exact hbytes_r

/-! ## 6. Core `CodeAtomLoaded` & `CodeAtomRangeLoaded` Transport Theorems -/

/-- General equality of `CodeAtomLoaded` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem CodeAtomLoaded.eq_of_transport {real canon : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true) :
    CodeAtomLoaded real pl₁ = CodeAtomLoaded canon pl₂ := by
  unfold CodeAtomLoaded; rw [haddr]; congr 1; funext slice; congr 2
  unfold codeAtomRealizesSlice; dsimp only
  rw [haddr, halign, relocs_all_offset_of_compat hrels]
  by_cases hm : (canon.bytes.length % 4 == 0) = true
  · have hle_c : 0 + 4 * (canon.bytes.length / 4) ≤ canon.bytes.length := by simp only [beq_iff_eq] at hm; omega
    have hw_r := codeRangeRealizesWords_eq_codeAtomRealizesWords real pl₁ (pl₂.atomAddr canon.id)
      (real.bytes.length / 4) 0 real.bytes slice (by simp) (by rw [hbytes]; exact hle_c)
    have hw_c := codeRangeRealizesWords_eq_codeAtomRealizesWords canon pl₂ (pl₂.atomAddr canon.id)
      (canon.bytes.length / 4) 0 canon.bytes slice (by simp) hle_c
    have hw_eq := codeRangeRealizesWords_eq_of_compatShift
      (hrels.imp fun _ _ h => relocCompatShift_zero_of_compat h) hpairs
      (base₁ := pl₂.atomAddr canon.id) (base₂ := pl₂.atomAddr canon.id)
      (fun _ _ => by simp) (canon.bytes.length / 4) 0 canon.bytes slice (by omega)
    simp only [Int.natCast_zero, Int.add_zero, Int.toNat_zero] at hw_eq
    rw [← hw_r, ← hw_c, hbytes, hw_eq]
  · simp [hbytes, hm]

/-- General entailment transport of `CodeAtomLoaded` across arbitrary compatible placements
    `(pl₁, pl₂)`, allowing `real` to have stricter alignment (`canon.align.max 4 ∣ real.align.max 4`). -/
theorem CodeAtomLoaded.transport {real canon : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true) :
    CodeAtomLoaded real pl₁ ⊢ CodeAtomLoaded canon pl₂ := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (by rw [haddr]; exact Entails.rfl)
  unfold codeAtomRealizesSlice at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨hm, hslen⟩, hal_r⟩, hbnd_r⟩, hrel_r⟩, hwords_r⟩ := hreal
  have hle_c : 0 + 4 * (canon.bytes.length / 4) ≤ canon.bytes.length := by rw [← hbytes]; omega
  have hw_r := codeRangeRealizesWords_eq_codeAtomRealizesWords real pl₁ (pl₁.atomAddr real.id)
    (real.bytes.length / 4) 0 real.bytes slice (by simp) (by omega)
  have hw_c := codeRangeRealizesWords_eq_codeAtomRealizesWords canon pl₂ (pl₂.atomAddr canon.id)
    (canon.bytes.length / 4) 0 canon.bytes slice (by simp) hle_c
  have hw_eq := codeRangeRealizesWords_eq_of_compatShift
    (hrels.imp fun _ _ h => relocCompatShift_zero_of_compat h) hpairs
    (base₁ := pl₁.atomAddr real.id) (base₂ := pl₂.atomAddr canon.id)
    (fun _ _ => by simp [haddr]) (canon.bytes.length / 4) 0 canon.bytes slice (by omega)
  simp only [Int.natCast_zero, Int.add_zero, Int.toNat_zero] at hw_eq
  have hal_c : (pl₂.atomAddr canon.id).toNat % Nat.max canon.align 4 = 0 := by
    rw [← haddr]
    exact Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
  refine ⟨⟨⟨⟨⟨by rw [← hbytes]; exact hm, by rw [← hbytes]; exact hslen⟩, hal_c⟩,
    by rw [← haddr, ← hbytes]; exact hbnd_r⟩,
    by rw [← relocs_all_offset_of_compat hrels, ← hbytes]; exact hrel_r⟩,
    by rw [← hw_c, ← hw_eq, ← hbytes, hw_r, hwords_r]⟩

/-- `CodeAtomLoaded` depends only on `id`, `align`, `bytes`, and `relocs` (`debugName` is ignored). -/
theorem CodeAtomLoaded.eq_of_fields {a b : CodeAtom} (pl : LinkPlacement)
    (hid : a.id = b.id := by rfl) (halign : a.align = b.align := by decide)
    (hbytes : a.bytes = b.bytes := by decide) (hrels : a.relocs = b.relocs := by decide) :
    CodeAtomLoaded a pl = CodeAtomLoaded b pl :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by rw [hid])
    (by rw [hrels]; exact ListForall₂.of_refl fun _ _ => ⟨rfl, rfl, rfl, fun _ => ⟨rfl, by rw [hid]⟩, fun _ => rfl⟩)
    (by rw [hrels]; exact relocPairTargetsAgree_refl b.relocs)

/-- Retag `CodeAtomLoaded real pl` to `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`
    as an equality when `real` and `canon` have identical alignment. -/
theorem CodeAtomLoaded.retag_eq {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : real.align = canon.align := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_remap0 pl idMap symMap addrShift hid hshift0 hrels) hpairs

/-- Retag `CodeAtomLoaded real pl` into `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomLoaded.retag {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.transport halign hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_remap0 pl idMap symMap addrShift hid hshift0 hrels) hpairs

/-- Zero-shift equality retag onto `pullPlacement0 pl idMap symMap`. -/
theorem CodeAtomLoaded.retag0_eq {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide) (halign : real.align = canon.align := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.retag_eq hid rfl halign hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm) hpairs

/-- Zero-shift entailment retag onto `pullPlacement0 pl idMap symMap`. -/
theorem CodeAtomLoaded.retag0 {real canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.retag hid rfl halign hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm) hpairs

/-- Transport `CodeAtomLoaded atom pl` unchanged across `pullPlacement pl idMap symMap addrShift`
    when `atom.id` and all relocation targets are fixed with zero shift. -/
theorem CodeAtomLoaded.pull_unchanged {atom : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : idMap atom.id = atom.id) (hshift0 : addrShift atom.id = 0#64)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (pullPlacement pl idMap symMap addrShift) :=
  CodeAtomLoaded.eq_of_transport rfl rfl (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_unchanged pl idMap symMap addrShift hid hshift0 hrels)
    (relocPairTargetsAgree_refl atom.relocs)

/-- Zero-shift specialization of `CodeAtomLoaded.pull_unchanged` onto `pullPlacement0`. -/
theorem CodeAtomLoaded.pull0_unchanged {atom : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : idMap atom.id = atom.id)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact CodeAtomLoaded.pull_unchanged hid rfl fun r hr =>
    ⟨fun id secOff ht => ⟨(hrels r hr).1 id secOff ht, rfl⟩, (hrels r hr).2⟩

/-- Convert `[0, endOff)` range ownership (`endOff = atom.bytes.length`) into full `CodeAtomLoaded`. -/
theorem CodeAtomRangeLoaded.zero_to_full {atom : CodeAtom} {pl : LinkPlacement} {endOff : Nat}
    (hend : endOff = atom.bytes.length := by decide)
    (hlen4 : atom.bytes.length % 4 = 0 := by decide)
    (hrels_in : atom.relocs.all
      (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ atom.bytes.length)) = true := by decide) :
    CodeAtomRangeLoaded atom pl 0 endOff ⊢ CodeAtomLoaded atom pl := by
  subst hend
  unfold CodeAtomRangeLoaded CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (by simpa using Entails.rfl)
  unfold codeAtomRangeRealizesSlice at hreal; unfold codeAtomRealizesSlice
  simp only [Nat.zero_mod, beq_self_eq_true, Nat.zero_le, decide_true, Nat.sub_zero,
    Bool.true_and, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hslen⟩, hal⟩, hbnd⟩, _⟩, hwords⟩ := hreal
  have hrb : atom.rangeBytes 0 atom.bytes.length = atom.bytes := by unfold CodeAtom.rangeBytes; simp [Nat.sub_zero]
  rw [hrb, codeRangeRealizesWords_eq_codeAtomRealizesWords atom pl (pl.atomAddr atom.id)
      (atom.bytes.length / 4) 0 atom.bytes slice (by simp) (by omega)] at hwords
  exact ⟨⟨⟨⟨⟨hlen4, hslen⟩, hal⟩, hbnd⟩, hrels_in⟩, hwords⟩

/-- Transport a shifted sub-range `CodeAtomRangeLoaded realSub pl realStart realEnd` into
    `CodeAtomRangeLoaded canonSub (pullPlacement pl idMap symMap addrShift) startOff endOff`
    for any signed shift `delta : Int` (positive, zero, or negative). -/
theorem CodeAtomRangeLoaded.retag_shift {realSub canonSub : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realStart realEnd startOff endOff : Nat} {delta : Int}
    (hstart : (realStart : Int) = (startOff : Int) + delta)
    (hend : (realEnd : Int) = (endOff : Int) + delta)
    (hid : realSub.id = idMap canonSub.id := by decide)
    (hshift : (addrShift canonSub.id).toInt = delta := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canonSub.align 4 = 0 := by decide)
    (hdelta_align : delta % (Nat.max canonSub.align 4 : Int) = 0 := by decide)
    (hdelta4 : delta % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes realStart realEnd = canonSub.rangeBytes startOff endOff := by decide)
    (hrels : realSub.relocs = canonSub.relocs.map (remapReloc idMap symMap addrShift delta) := by decide)
    (hrels_ge : canonSub.relocs.all (fun r => decide (0 ≤ (r.offset : Int) + delta)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canonSub.relocs = true := by decide)
    (hbase_ge : 0 ≤ ((pl.atomAddr realSub.id).toNat : Int) + delta := by omega) :
    CodeAtomRangeLoaded realSub pl realStart realEnd ⊢
      CodeAtomRangeLoaded canonSub (pullPlacement pl idMap symMap addrShift) startOff endOff := by
  unfold CodeAtomRangeLoaded
  have hstart_ge : 0 ≤ (startOff : Int) + delta := by omega
  have hrealStart_eq : realStart = ((startOff : Int) + delta).toNat := by omega
  have hrels_ge' : ∀ r ∈ canonSub.relocs, 0 ≤ (r.offset : Int) + delta :=
    fun r hr => by simpa using List.all_eq_true.mp hrels_ge r hr
  have hpc : ∀ o : Nat, 0 ≤ (o : Int) + delta →
      pl.atomAddr realSub.id + BitVec.ofNat 64 ((o : Int) + delta).toNat =
        (pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id + BitVec.ofNat 64 o := by
    intro o ho; simp only [pullPlacement, hid]
    have hbv : BitVec.ofNat 64 ((o : Int) + delta).toNat = addrShift canonSub.id + BitVec.ofNat 64 o := by
      have h1 : BitVec.ofNat 64 ((o : Int) + delta).toNat = BitVec.ofInt 64 ((o : Int) + delta) := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg ho]
      rw [h1, BitVec.ofInt_add, ← hshift, BitVec.ofInt_toInt]
      change BitVec.ofNat 64 o + addrShift canonSub.id = addrShift canonSub.id + BitVec.ofNat 64 o; bv_omega
    rw [hbv, BitVec.add_assoc]
  have hstart_addr : (pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id + BitVec.ofNat 64 startOff =
      pl.atomAddr realSub.id + BitVec.ofNat 64 realStart := by rw [hrealStart_eq]; exact (hpc startOff hstart_ge).symm
  refine sepExists_elim fun subSlice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ subSlice)
  refine pure_sepConj_intro_left ?_ (by rw [hstart_addr]; exact Entails.rfl)
  unfold codeAtomRangeRealizesSlice at hreal ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs4, he4⟩, hle_r⟩, hrlen_r⟩, hslen⟩, hal_r⟩, hbnd_r⟩, hrels_r⟩, hwords_r⟩ := hreal
  have hdiff : realEnd - realStart = endOff - startOff := by omega
  have hbase_toNat : ((pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id).toNat =
      (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat := by
    simp only [pullPlacement, ← hid]
    have hsum : pl.atomAddr realSub.id + addrShift canonSub.id =
        BitVec.ofNat 64 (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat := by
      have h1 : BitVec.ofNat 64 (((pl.atomAddr realSub.id).toNat : Int) + delta).toNat =
          BitVec.ofInt 64 (((pl.atomAddr realSub.id).toNat : Int) + delta) := by
        rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hbase_ge]
      rw [h1, BitVec.ofInt_add, ← hshift, BitVec.ofInt_toInt]
      change pl.atomAddr realSub.id + addrShift canonSub.id =
        BitVec.ofNat 64 (pl.atomAddr realSub.id).toNat + addrShift canonSub.id
      simp [BitVec.ofNat_toNat]
    rw [hsum, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hfor := forall₂_remapReloc pl idMap symMap addrShift hid hshift hrels_ge'; rw [← hrels] at hfor
  have hwords_c := codeRangeRealizesWords_eq_of_compatShift hfor hpairs hpc
    ((endOff - startOff) / 4) startOff (canonSub.rangeBytes startOff endOff) subSlice hstart_ge
  rw [hbytes, hdiff, hrealStart_eq] at hwords_r
  have hal_c : ((pullPlacement pl idMap symMap addrShift).atomAddr canonSub.id).toNat %
      Nat.max canonSub.align 4 = 0 := by
    rw [hbase_toNat]
    have hb_mod : (pl.atomAddr realSub.id).toNat % Nat.max canonSub.align 4 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign_dvd) (Nat.dvd_iff_mod_eq_zero.mpr hal_r))
    have hmod_int : (((pl.atomAddr realSub.id).toNat : Int) + delta) % (Nat.max canonSub.align 4 : Int) = 0 := by
      rw [Int.add_emod, ← Int.natCast_emod, hb_mod, hdelta_align]; simp
    have hto : ((((pl.atomAddr realSub.id).toNat : Int) + delta).toNat : Int) =
        ((pl.atomAddr realSub.id).toNat : Int) + delta := Int.toNat_of_nonneg hbase_ge
    have hcast : (((((pl.atomAddr realSub.id).toNat : Int) + delta).toNat % Nat.max canonSub.align 4 : Nat) : Int) = 0 := by
      rw [Int.natCast_emod, hto]; exact hmod_int
    exact Int.ofNat.inj hcast
  have hrels_c : (canonSub.relocs.all fun r =>
      decide (r.offset < startOff ∨ endOff ≤ r.offset ∨ (r.offset % 4 == 0 ∧ r.offset + 4 ≤ endOff))) = true := by
    rw [List.all_eq_true]; intro r hr
    have hr_ge := hrels_ge' r hr
    rw [hrels, List.all_eq_true] at hrels_r
    have hr' := hrels_r (remapReloc idMap symMap addrShift delta r) (List.mem_map_of_mem hr)
    rw [decide_eq_true_eq] at hr' ⊢
    simp only [remapReloc_offset, beq_iff_eq] at hr' ⊢
    have htoNat : (((r.offset : Int) + delta).toNat : Int) = (r.offset : Int) + delta :=
      Int.toNat_of_nonneg hr_ge
    rcases hr' with hlt | hge | ⟨hmod, hle⟩
    · left; omega
    · right; left; omega
    · right; right; refine ⟨?_, by omega⟩
      have hm4 : ((r.offset : Int) + delta) % 4 = 0 := by
        rw [← htoNat]
        have hcast : ((((r.offset : Int) + delta).toNat : Int) % (4 : Nat)) =
            ((((r.offset : Int) + delta).toNat % 4 : Nat) : Int) := (Int.natCast_emod _ 4).symm
        change (((r.offset : Int) + delta).toNat : Int) % (4 : Nat) = 0
        rw [hcast, hmod]; rfl
      omega
  exact ⟨⟨⟨⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by rw [← hbytes, hrlen_r, hdiff]⟩, by omega⟩,
    hal_c⟩, by rw [hbase_toNat]; omega⟩, hrels_c⟩, by rw [← hwords_c, hwords_r]⟩

/-- Transport a shifted sub-range `CodeAtomRangeLoaded realSub pl realStart realEnd` directly
    into full `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomRangeLoaded.retag_shift_to_full {realSub canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realStart realEnd : Nat} {delta : Int}
    (hstart : (realStart : Int) = delta) (hend : (realEnd : Int) = (canon.bytes.length : Int) + delta)
    (hid : realSub.id = idMap canon.id := by decide) (hshift : (addrShift canon.id).toInt = delta := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hdelta_align : delta % (Nat.max canon.align 4 : Int) = 0 := by decide)
    (hdelta4 : delta % 4 = 0 := by decide) (hlen4 : canon.bytes.length % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes realStart realEnd = canon.bytes := by decide)
    (hrels : realSub.relocs = canon.relocs.map (remapReloc idMap symMap addrShift delta) := by decide)
    (hrels_in : canon.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ canon.bytes.length)) = true := by decide)
    (hrels_ge : canon.relocs.all (fun r => decide (0 ≤ (r.offset : Int) + delta)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canon.relocs = true := by decide)
    (hbase_ge : 0 ≤ ((pl.atomAddr realSub.id).toNat : Int) + delta := by omega) :
    CodeAtomRangeLoaded realSub pl realStart realEnd ⊢
      CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) := by
  have hrb_c : canon.rangeBytes 0 canon.bytes.length = canon.bytes := by unfold CodeAtom.rangeBytes; simp [Nat.sub_zero]
  exact Entails.trans
    (CodeAtomRangeLoaded.retag_shift (startOff := 0) (endOff := canon.bytes.length)
      (by simpa using hstart) hend hid hshift halign_dvd hdelta_align hdelta4
      (by rw [hrb_c]; exact hbytes) hrels hrels_ge hpairs hbase_ge)
    (CodeAtomRangeLoaded.zero_to_full rfl hlen4 hrels_in)

/-- Transport a zero-based prefix `CodeAtomRangeLoaded realSub pl 0 realEnd`
    (`realEnd = canon.bytes.length`) directly into full
    `CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem CodeAtomRangeLoaded.retag_prefix {realSub canon : CodeAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {realEnd : Nat}
    (hend : realEnd = canon.bytes.length := by decide)
    (hid : realSub.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign_dvd : Nat.max realSub.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hlen4 : canon.bytes.length % 4 = 0 := by decide)
    (hbytes : realSub.rangeBytes 0 canon.bytes.length = canon.bytes := by decide)
    (hrels : realSub.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide)
    (hrels_in : canon.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ canon.bytes.length)) = true := by decide)
    (hpairs : relocPairTargetsAgree realSub.relocs canon.relocs = true := by decide) :
    CodeAtomRangeLoaded realSub pl 0 realEnd ⊢
      CodeAtomLoaded canon (pullPlacement pl idMap symMap addrShift) := by
  subst hend
  exact CodeAtomRangeLoaded.retag_shift_to_full (delta := 0) rfl (by simp) hid (by rw [hshift0]; rfl)
    halign_dvd (by simp) rfl hlen4 hbytes hrels hrels_in
    (by rw [List.all_eq_true]; intro _ _; simp) hpairs (by omega)

/-! ## 7. `RODataAtomLoaded`, `RWDataAtomInit`, `BssDataAtomInit`, `GotSlotFrozen`, `VeneerLoaded` -/

/-- General equality of `RODataAtomLoaded` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem RODataAtomLoaded.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hsize : real.size = canon.size)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RODataAtomLoaded real pl₁ = RODataAtomLoaded canon pl₂ := by
  unfold RODataAtomLoaded; rw [haddr]; congr 1; funext slice; congr 2
  unfold dataAtomRealizesSlice; dsimp only
  rw [haddr, halign, hsize, hbytes, dataAtomRealizesBytes_eq_of_compat hsize hrels]

/-- General entailment transport of `RODataAtomLoaded`, allowing alignment weakening. -/
theorem RODataAtomLoaded.transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0)
    (hsize : real.size = canon.size) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RODataAtomLoaded real pl₁ ⊢ RODataAtomLoaded canon pl₂ := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  exact pure_sepConj_intro_left
    (dataAtomRealizesSlice_imp_of_compat halign hsize hbytes haddr hrels hreal)
    (by rw [haddr]; exact Entails.rfl)

/-- Retag `RODataAtomLoaded real pl` into `RODataAtomLoaded canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem RODataAtomLoaded.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacement pl idMap symMap addrShift) :=
  RODataAtomLoaded.transport halign hsize hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_remap0 pl idMap symMap addrShift hid hshift0 hrels)

/-- Zero-shift specialization of `RODataAtomLoaded.retag` onto `pullPlacement0`. -/
theorem RODataAtomLoaded.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact RODataAtomLoaded.retag hid rfl halign hsize hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm)

/-- Transport `RODataAtomLoaded atom pl` unchanged across `pullPlacement pl idMap symMap addrShift`. -/
theorem RODataAtomLoaded.pull_unchanged {atom : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : idMap atom.id = atom.id) (hshift0 : addrShift atom.id = 0#64)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id ∧ addrShift id = 0#64) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (pullPlacement pl idMap symMap addrShift) :=
  RODataAtomLoaded.eq_of_transport rfl rfl rfl (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_unchanged pl idMap symMap addrShift hid hshift0 hrels)

/-- Zero-shift specialization of `RODataAtomLoaded.pull_unchanged` onto `pullPlacement0`. -/
theorem RODataAtomLoaded.pull0_unchanged {atom : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : idMap atom.id = atom.id)
    (hrels : ∀ r ∈ atom.relocs,
      (∀ id secOff, r.target = .atom id secOff → idMap id = id) ∧
      (∀ name weak, r.target = .sym name weak → symMap name = name)) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact RODataAtomLoaded.pull_unchanged hid rfl fun r hr =>
    ⟨fun id secOff ht => ⟨(hrels r hr).1 id secOff ht, rfl⟩, (hrels r hr).2⟩

/-- Project a contiguous byte subslice `[off, off + len)` out of a relocation-free
    `RODataAtomLoaded atom pl` as persistent `ptsTo`. -/
theorem RODataAtomLoaded.to_ptsTo_slice {atom : ObjDataAtom} {pl : LinkPlacement} {off len : Nat}
    (hnorel : atom.relocs = [] := by decide) (hlen : atom.bytes.length = atom.size := by decide)
    (hsub : off + len ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded ((atom.bytes.drop off).take len) := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSlice_bounds hreal
  rw [dataAtomRealizesSlice_noRelocs_eq hreal hnorel hlen]
  exact ptsTo_discarded_subslice (by omega) (by omega)

/-- Extract a relocation-free canonical `RODataAtomLoaded canon pl₂` from byte offset `off`
    inside a larger relocation-free `RODataAtomLoaded real pl₁`. -/
theorem RODataAtomLoaded.extract_subslice_retag {real canon : ObjDataAtom}
    {pl₁ pl₂ : LinkPlacement} {off : Nat}
    (haddr : pl₂.atomAddr canon.id = pl₁.atomAddr real.id + BitVec.ofNat 64 off)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hoff_align : off % Nat.max canon.align 1 = 0 := by decide)
    (hr_norel : real.relocs = [] := by decide) (hc_norel : canon.relocs = [] := by decide)
    (hr_len : real.bytes.length = real.size := by decide) (hc_len : canon.bytes.length = canon.size := by decide)
    (hsub : off + canon.size ≤ real.size := by decide)
    (hbytes : (real.bytes.drop off).take canon.size = canon.bytes := by decide) :
    RODataAtomLoaded real pl₁ ⊢ RODataAtomLoaded canon pl₂ := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have hb := dataAtomRealizesSlice_bounds hreal
  rw [dataAtomRealizesSlice_noRelocs_eq hreal hr_norel hr_len]
  have hpts := ptsTo_discarded_subslice (base := pl₁.atomAddr real.id) (bs := real.bytes)
    (off := off) (len := canon.size) (by omega) (by omega)
  rw [hbytes, ← haddr] at hpts
  have htoNat : (pl₂.atomAddr canon.id).toNat = (pl₁.atomAddr real.id).toNat + off := by
    rw [haddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hal_c : (pl₂.atomAddr canon.id).toNat % Nat.max canon.align 1 = 0 := by
    rw [htoNat, Nat.add_mod,
      Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr halign) (Nat.dvd_iff_mod_eq_zero.mpr hb.2.1)),
      hoff_align]; simp
  have hcanon_real : dataAtomRealizesSlice canon pl₂ canon.bytes = true := by
    unfold dataAtomRealizesSlice
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨⟨hc_len, hal_c⟩, by rw [htoNat]; omega⟩,
      dataAtomRealizesBytes_noRelocs_self canon pl₂ (pl₂.atomAddr canon.id) hc_norel canon.size 0 canon.bytes (by omega)⟩
  refine Entails.trans hpts ?_
  refine Entails.trans ?_ (sepExists_intro _ canon.bytes)
  exact pure_sepConj_intro_left hcanon_real Entails.rfl

/-- General equality of `RWDataAtomInit` across arbitrary compatible placements `(pl₁, pl₂)`. -/
theorem RWDataAtomInit.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : real.align = canon.align) (hsize : real.size = canon.size)
    (hbytes : real.bytes = canon.bytes) (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RWDataAtomInit real pl₁ = RWDataAtomInit canon pl₂ := by
  unfold RWDataAtomInit; rw [haddr]; congr 1; funext slice; congr 2
  unfold dataAtomRealizesSlice; dsimp only
  rw [haddr, halign, hsize, hbytes, dataAtomRealizesBytes_eq_of_compat hsize hrels]

/-- General entailment transport of `RWDataAtomInit`, allowing alignment weakening. -/
theorem RWDataAtomInit.transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0)
    (hsize : real.size = canon.size) (hbytes : real.bytes = canon.bytes)
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id)
    (hrels : ListForall₂ (RelocCompat pl₁ pl₂ real.id canon.id) real.relocs canon.relocs) :
    RWDataAtomInit real pl₁ ⊢ RWDataAtomInit canon pl₂ := by
  unfold RWDataAtomInit
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  exact pure_sepConj_intro_left
    (dataAtomRealizesSlice_imp_of_compat halign hsize hbytes haddr hrels hreal)
    (by rw [haddr]; exact Entails.rfl)

/-- Retag `RWDataAtomInit real pl` into `RWDataAtomInit canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem RWDataAtomInit.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc idMap symMap addrShift 0) := by decide) :
    RWDataAtomInit real pl ⊢ RWDataAtomInit canon (pullPlacement pl idMap symMap addrShift) :=
  RWDataAtomInit.transport halign hsize hbytes (by simp [pullPlacement, hid, hshift0])
    (forall₂_relocCompat_remap0 pl idMap symMap addrShift hid hshift0 hrels)

/-- Zero-shift specialization of `RWDataAtomInit.retag` onto `pullPlacement0`. -/
theorem RWDataAtomInit.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hrels : real.relocs = canon.relocs.map (remapReloc0 idMap symMap) := by decide) :
    RWDataAtomInit real pl ⊢ RWDataAtomInit canon (pullPlacement0 pl idMap symMap) := by
  rw [← pullPlacement_zero_eq]
  exact RWDataAtomInit.retag hid rfl halign hsize hbytes
    (by rw [hrels]; exact List.map_congr_left fun r _ => (remapReloc_zero_eq idMap symMap r).symm)

/-- General equality of `BssDataAtomInit` when atom addresses and sizes match. -/
theorem BssDataAtomInit.eq_of_transport {real canon : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (haddr : pl₁.atomAddr real.id = pl₂.atomAddr canon.id) (hsize : real.size = canon.size) :
    BssDataAtomInit real pl₁ = BssDataAtomInit canon pl₂ := by
  unfold BssDataAtomInit; rw [haddr, hsize]

/-- Retag `BssDataAtomInit real pl` into `BssDataAtomInit canon (pullPlacement pl idMap symMap addrShift)`. -/
theorem BssDataAtomInit.retag {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String} {addrShift : AtomId → BitVec 64}
    (hid : real.id = idMap canon.id := by decide) (hshift0 : addrShift canon.id = 0#64 := by decide)
    (hsize : real.size = canon.size := by decide) :
    BssDataAtomInit real pl ⊢ BssDataAtomInit canon (pullPlacement pl idMap symMap addrShift) :=
  Entails.of_eq (BssDataAtomInit.eq_of_transport (by simp [pullPlacement, hid, hshift0]) hsize)

/-- Zero-shift specialization of `BssDataAtomInit.retag` onto `pullPlacement0`. -/
theorem BssDataAtomInit.retag0 {real canon : ObjDataAtom} {pl : LinkPlacement}
    {idMap : AtomId → AtomId} {symMap : String → String}
    (hid : real.id = idMap canon.id := by decide) (hsize : real.size = canon.size := by decide) :
    BssDataAtomInit real pl ⊢ BssDataAtomInit canon (pullPlacement0 pl idMap symMap) :=
  Entails.of_eq (BssDataAtomInit.eq_of_transport (by simp [pullPlacement0, hid]) hsize)

/-- General transport of `GotSlotFrozen` across placements with matching slot and target base. -/
theorem GotSlotFrozen.transport {pl₁ pl₂ : LinkPlacement} {tgt₁ tgt₂ : TargetRef}
    (hgot : pl₁.gotSlot tgt₁ = pl₂.gotSlot tgt₂) (htgt : pl₁.targetBase tgt₁ = pl₂.targetBase tgt₂) :
    GotSlotFrozen pl₁ tgt₁ ⊢ GotSlotFrozen pl₂ tgt₂ := by
  unfold GotSlotFrozen; rw [hgot, htgt]; exact Entails.rfl

/-- Pull `GotSlotFrozen` back across `pullPlacement` whenever `tgtCanon` has zero address shift. -/
theorem GotSlotFrozen.pull {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {addrShift : AtomId → BitVec 64}
    {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon := by decide)
    (hshift0 : targetAddrShift addrShift tgtCanon = 0 := by decide) :
    GotSlotFrozen pl tgtReal ⊢
      GotSlotFrozen (pullPlacement pl idMap symMap addrShift) tgtCanon := by
  subst htgt
  refine GotSlotFrozen.transport rfl ?_
  cases tgtCanon with
  | sym _ _ => rfl
  | atom id secOff =>
    have hs : addrShift id = 0#64 := by
      have hi : (addrShift id).toInt = (0#64 : BitVec 64).toInt := hshift0
      exact BitVec.eq_of_toInt_eq hi
    simp [LinkPlacement.targetBase, pullPlacement, hs]

/-- Pull `GotSlotFrozen` back across zero-shift `pullPlacement0`. -/
theorem GotSlotFrozen.pull0 {pl : LinkPlacement} {idMap : AtomId → AtomId}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTarget idMap symMap tgtCanon := by decide) :
    GotSlotFrozen pl tgtReal ⊢ GotSlotFrozen (pullPlacement0 pl idMap symMap) tgtCanon := by
  subst htgt
  exact GotSlotFrozen.transport rfl (pullPlacement0_targetBase pl idMap symMap tgtCanon).symm

/-- Pull `GotSlotFrozen` back across offset-shifting `pullPlacementOff`. -/
theorem GotSlotFrozen.pullOff {pl : LinkPlacement} {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {tgtReal tgtCanon : TargetRef}
    (htgt : tgtReal = remapTargetOff idMap symMap tgtCanon := by decide) :
    GotSlotFrozen pl tgtReal ⊢ GotSlotFrozen (pullPlacementOff pl idMap symMap) tgtCanon := by
  subst htgt
  exact GotSlotFrozen.transport rfl (pullPlacementOff_targetBase pl idMap symMap tgtCanon).symm

/-- Transport `VeneerLoaded` across equal veneer and target virtual addresses. -/
theorem VeneerLoaded.transport {v₁ v₂ t₁ t₂ : BitVec 64} (hv : v₁ = v₂) (ht : t₁ = t₂) :
    VeneerLoaded v₁ t₁ ⊢ VeneerLoaded v₂ t₂ := by
  rw [hv, ht]; exact Entails.rfl

/-! ## 8. Offset-Shifting Pullback Transport (`pullPlacementOff` + `.call26`/`.jump26` Folding) -/

private theorem relocCompat_of_matchesTarget {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {pl : LinkPlacement} {realId canonId : AtomId}
    (hid : idMap canonId = (realId, 0)) {r₁ r₂ : RelocSite}
    (hm : relocMatchesTarget idMap symMap r₁ r₂ = true) :
    RelocCompat pl (pullPlacementOff pl idMap symMap) realId canonId r₁ r₂ := by
  simp only [relocMatchesTarget, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨hoff, hkind⟩, ⟨ht, ha⟩ | hfold⟩
  · exact ⟨hoff, hkind, by rw [pullPlacementOff_resolveTarget, ht, ha],
      fun _ => ⟨by rw [pullPlacementOff_isUndefWeakTarget, ht], by simp [pullPlacementOff, hid, hoff]⟩,
      fun _ => by simp [pullPlacementOff, ht]⟩
  · have hfold_cases : (r₁.kind = .call26 ∨ r₁.kind = .jump26) ∧
        ∃ id₁ off₁ k₁ off₂ k₂, r₁.target = .atom id₁ off₁ ∧ r₁.addend = Int.ofNat k₁ ∧
          remapTargetOff idMap symMap r₂.target = .atom id₁ off₂ ∧ r₂.addend = Int.ofNat k₂ ∧
          off₁ + k₁ = off₂ + k₂ := by
      cases hk : r₁.kind <;> rw [hk] at hfold
      case call26 | jump26 =>
        cases ht1 : r₁.target <;> rw [ht1] at hfold <;> try contradiction
        cases ha1 : r₁.addend <;> rw [ha1] at hfold <;> try contradiction
        cases ht2 : remapTargetOff idMap symMap r₂.target <;> rw [ht2] at hfold <;> try contradiction
        cases ha2 : r₂.addend <;> rw [ha2] at hfold <;> try contradiction
        simp only [relocCallAddendFolds, Bool.and_eq_true, beq_iff_eq] at hfold
        rcases hfold with ⟨rfl, hsum⟩
        exact ⟨by simp, _, _, _, _, _, rfl, rfl, rfl, rfl, hsum⟩
      all_goals simp [relocCallAddendFolds] at hfold
    rcases hfold_cases with ⟨hk_cj, id₁, off₁, k₁, off₂, k₂, ht1, ha1, ht2, ha2, hsum⟩
    refine ⟨hoff, hkind, ?_, fun _ => ⟨by rw [pullPlacementOff_isUndefWeakTarget, ht1, ht2]; rfl,
      by simp [pullPlacementOff, hid, hoff]⟩, fun hgot => by rcases hk_cj with h | h <;> simp [h, RelocKind.isGotOrTlsIe] at hgot⟩
    rw [pullPlacementOff_resolveTarget, ht1, ha1, ht2, ha2]
    simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    have hof : ∀ n : Nat, BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := fun _ => rfl
    rw [hof, hof]; bv_omega

private theorem forall₂_of_relocsMatchTarget {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {pl : LinkPlacement} {realId canonId : AtomId}
    (hid : idMap canonId = (realId, 0)) :
    ∀ {rs₁ rs₂ : List RelocSite}, relocsMatchTarget idMap symMap rs₁ rs₂ = true →
      ListForall₂ (RelocCompat pl (pullPlacementOff pl idMap symMap) realId canonId) rs₁ rs₂
  | [], [], _ => ListForall₂.nil
  | r₁ :: rs₁, r₂ :: rs₂, hm => by
    simp only [relocsMatchTarget, Bool.and_eq_true] at hm
    exact ListForall₂.cons (relocCompat_of_matchesTarget hid hm.1) (forall₂_of_relocsMatchTarget hid hm.2)
  | [], _ :: _, hm => by simp [relocsMatchTarget] at hm
  | _ :: _, [], hm => by simp [relocsMatchTarget] at hm

/-- Equality transport of `CodeAtomLoaded` across `pullPlacementOff` with `.call26`/`.jump26` folding. -/
theorem CodeAtomLoaded.pullOff_eq {idMap : AtomId → AtomId × Nat} {symMap : String → String}
    {real canon : CodeAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide) (halign : real.align = canon.align := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hm : relocsMatchTarget idMap symMap real.relocs canon.relocs = true := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl = CodeAtomLoaded canon (pullPlacementOff pl idMap symMap) :=
  CodeAtomLoaded.eq_of_transport halign hbytes (by simp [pullPlacementOff, hid])
    (forall₂_of_relocsMatchTarget hid hm) hpairs

/-- Entailment transport of `CodeAtomLoaded` across `pullPlacementOff` with `.call26`/`.jump26` folding. -/
theorem CodeAtomLoaded.pullOff {idMap : AtomId → AtomId × Nat} {symMap : String → String}
    {real canon : CodeAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide)
    (halign : Nat.max real.align 4 % Nat.max canon.align 4 = 0 := by decide)
    (hbytes : real.bytes = canon.bytes := by decide)
    (hm : relocsMatchTarget idMap symMap real.relocs canon.relocs = true := by decide)
    (hpairs : relocPairTargetsAgree real.relocs canon.relocs = true := by decide) :
    CodeAtomLoaded real pl ⊢ CodeAtomLoaded canon (pullPlacementOff pl idMap symMap) :=
  CodeAtomLoaded.transport halign hbytes (by simp [pullPlacementOff, hid])
    (forall₂_of_relocsMatchTarget hid hm) hpairs

/-- Transport of relocation-free `RODataAtomLoaded` across `pullPlacementOff`. -/
theorem RODataAtomLoaded.pullOff_noRelocs {idMap : AtomId → AtomId × Nat}
    {symMap : String → String} {real canon : ObjDataAtom} {pl : LinkPlacement}
    (hid : idMap canon.id = (real.id, 0) := by decide)
    (halign : Nat.max real.align 1 % Nat.max canon.align 1 = 0 := by decide)
    (hsize : real.size = canon.size := by decide) (hbytes : real.bytes = canon.bytes := by decide)
    (hr₁ : real.relocs = [] := by decide) (hr₂ : canon.relocs = [] := by decide) :
    RODataAtomLoaded real pl ⊢ RODataAtomLoaded canon (pullPlacementOff pl idMap symMap) :=
  RODataAtomLoaded.transport halign hsize hbytes (by simp [pullPlacementOff, hid])
    (by rw [hr₁, hr₂]; exact ListForall₂.nil)

end AtomSep.ObjLink

end
