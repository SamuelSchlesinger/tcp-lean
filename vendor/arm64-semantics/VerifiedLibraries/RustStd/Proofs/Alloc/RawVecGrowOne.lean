/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure
public import VerifiedLibraries.RustStd.Proofs.Alloc.FinishGrow
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool

/-!
# Canonical `RawVec` Growth Templates & `.call26` Atom Lifting (`VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne`)

Verifies reusable, pool-polymorphic `rustc 1.98.1` `alloc::raw_vec` machine-code templates once
and lifts them to any downstream crate's carved `CodeAtom`s via `LinkPlacement` `atomAddr`
remapping (`codeAtomLoaded_call26_map_eq`):
1. **Generic `.call26` Atom Lifting**: `relocSiteAt_map_eq`, `codeAtomRealizesWords_call26_map`,
   and `codeAtomLoaded_call26_map_eq`;
2. **`liballoc` `RawVec<u8>::grow_one` (`96` B) & `RawVecInner::finish_grow` (`168` B)**:
   canonical byte templates (`allocFinishGrowU8CanonAtom`, `rawVecU8GrowOneCanonAtom`),
   pool-polymorphic `rawVecGrowOnePoolSpec` / `rawVecU8GrowOnePoolSpec`, and lifted theorems
   `raw_vec_u8_grow_one_atom_ok` / `raw_vec_u8_grow_one_sym_ok`;
3. **Crate-Monomorphized `RawVec` Templates**:
   - `184` B `RawVecInner::finish_grow` (`x8 = sret`, arbitrary `(elemAlign, elemSize)`):
     `crate_finish_grow_atom_ok`,
   - `128` B `RawVecInner::do_reserve_and_handle` (`u8`): `crate_do_reserve_u8_atom_ok`,
   - `104` B `RawVec<T>::grow_one` (`elemAlign = 8, elemSize = 32, minCap = 4`):
     `crate_grow_one_32_align8_atom_ok` and typed lifting `crate_grow_one_32_align8_typed_atom_ok`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Generic `.call26` `LinkPlacement` Atom Lifting -/

theorem relocSiteAt_map_eq (rs : List RelocSite) (f : RelocSite → RelocSite) (off : Nat)
    (hoff : ∀ r ∈ rs, (f r).offset = r.offset) :
    relocSiteAt (rs.map f) off = (relocSiteAt rs off).map f := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold relocSiteAt at *
    dsimp only [List.map, List.find?]
    rw [hoff r (List.mem_cons_self ..)]
    cases (r.offset == off)
    · exact ih (fun x hx => hoff x (List.mem_cons_of_mem _ hx))
    · rfl

private theorem relaxableAdrpAddAt_eq_none_of_call26 (atom : CodeAtom) (off : Nat)
    (hcall : ∀ r ∈ atom.relocs, r.kind = .call26) :
    relaxableAdrpAddAt atom off = none := by
  unfold relaxableAdrpAddAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    have hk := hcall r1 (List.mem_of_find?_eq_some hr)
    dsimp only []; rw [hk]; rfl

private theorem relaxableGotPairAt_eq_none_of_call26 (atom : CodeAtom) (off : Nat)
    (hcall : ∀ r ∈ atom.relocs, r.kind = .call26) :
    relaxableGotPairAt atom off = none := by
  unfold relaxableGotPairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    have hk := hcall r1 (List.mem_of_find?_eq_some hr)
    dsimp only []; rw [hk]; rfl

private theorem relaxableTlsIePairAt_eq_none_of_call26 (atom : CodeAtom) (off : Nat)
    (hcall : ∀ r ∈ atom.relocs, r.kind = .call26) :
    relaxableTlsIePairAt atom off = none := by
  unfold relaxableTlsIePairAt
  cases hr : relocSiteAt atom.relocs off with
  | none => rfl
  | some r1 =>
    have hk := hcall r1 (List.mem_of_find?_eq_some hr)
    dsimp only []; rw [hk]; rfl

private theorem singleRelocRealizesWord_call26_congr (id1 id2 : AtomId) (pl pl' : LinkPlacement)
    (pc : BitVec 64) (off : Nat) (w0 wElf : BitVec 32) (r1 r2 : RelocSite)
    (hk1 : r1.kind = .call26) (hk2 : r2.kind = .call26)
    (hv1 : pl.veneerAt id1 off = none) (hv2 : pl'.veneerAt id2 off = none)
    (ht : pl.resolveTarget r1.target r1.addend = pl'.resolveTarget r2.target r2.addend)
    (hw : pl.isUndefWeakTarget r1.target = pl'.isUndefWeakTarget r2.target) :
    singleRelocRealizesWord id1 pl pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl' pc off w0 wElf r2 := by
  unfold singleRelocRealizesWord
  rw [hk1, hk2, hv1, hv2, ht, hw]

theorem codeAtomRealizesWords_call26_map (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite) (base : BitVec 64)
    (hrel_map : b.relocs = a.relocs.map f)
    (hcall : ∀ r ∈ a.relocs, r.kind = .call26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧
      (f r).kind = .call26 ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a pl base n off atomRest sliceRest =
        codeAtomRealizesWords b pl' base n off atomRest sliceRest := by
  have hcall_b : ∀ r' ∈ b.relocs, r'.kind = .call26 := by
    rw [hrel_map]; intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    exact (hf r hr).2.1
  have hoff_f : ∀ r ∈ a.relocs, (f r).offset = r.offset := fun r hr => (hf r hr).1
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
    cases n with
    | zero =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
      cases hr : relocSiteAt a.relocs off with
      | none => rfl
      | some r =>
        have hmem := List.mem_of_find?_eq_some hr
        obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
        exact singleRelocRealizesWord_call26_congr a.id b.id pl pl' _ off _ _ r (f r)
          (hcall r hmem) hk2 (hv1 off) (hv2 off) ht hw
    | succ k' =>
      intro off atomRest sliceRest
      unfold codeAtomRealizesWords
      rw [relaxableAdrpAddAt_eq_none_of_call26 a off hcall,
          relaxableAdrpAddAt_eq_none_of_call26 b off hcall_b,
          relaxableGotPairAt_eq_none_of_call26 a off hcall,
          relaxableGotPairAt_eq_none_of_call26 b off hcall_b,
          relaxableTlsIePairAt_eq_none_of_call26 a off hcall,
          relaxableTlsIePairAt_eq_none_of_call26 b off hcall_b]
      dsimp only []
      rw [ih (off + 4) (atomRest.drop 4) (sliceRest.drop 4)]
      congr 1
      rw [hrel_map, relocSiteAt_map_eq a.relocs f off hoff_f]
      cases hr : relocSiteAt a.relocs off with
      | none => rfl
      | some r =>
        have hmem := List.mem_of_find?_eq_some hr
        obtain ⟨_, hk2, ht, hw⟩ := hf r hmem
        exact singleRelocRealizesWord_call26_congr a.id b.id pl pl' _ off _ _ r (f r)
          (hcall r hmem) hk2 (hv1 off) (hv2 off) ht hw

private theorem list_all_map_congr {α β : Type} (xs : List α) (f : α → β)
    (p : α → Bool) (q : β → Bool) (h : ∀ x ∈ xs, p x = q (f x)) :
    xs.all p = (xs.map f).all q := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.all_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Generic `.call26` `CodeAtomLoaded` congruence under `LinkPlacement` remapping: any two
    `CodeAtom`s with identical `align`, `bytes`, base address, and `.call26` relocation targets
    (with no veneers) yield equal `CodeAtomLoaded` propositions. -/
theorem codeAtomLoaded_call26_map_eq (a b : CodeAtom) (pl pl' : LinkPlacement)
    (f : RelocSite → RelocSite)
    (halign : a.align = b.align)
    (hbytes : a.bytes = b.bytes)
    (hbase : pl.atomAddr a.id = pl'.atomAddr b.id)
    (hrel_map : b.relocs = a.relocs.map f)
    (hcall : ∀ r ∈ a.relocs, r.kind = .call26)
    (hf : ∀ r ∈ a.relocs,
      (f r).offset = r.offset ∧
      (f r).kind = .call26 ∧
      pl.resolveTarget r.target r.addend = pl'.resolveTarget (f r).target (f r).addend ∧
      pl.isUndefWeakTarget r.target = pl'.isUndefWeakTarget (f r).target)
    (hv1 : ∀ off, pl.veneerAt a.id off = none)
    (hv2 : ∀ off, pl'.veneerAt b.id off = none) :
    CodeAtomLoaded a pl = CodeAtomLoaded b pl' := by
  unfold CodeAtomLoaded
  congr 1; funext slice
  rw [hbase]
  congr 2
  unfold codeAtomRealizesSlice
  have hall_eq :
      a.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a.bytes.length)) =
      b.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ b.bytes.length)) := by
    rw [hrel_map, hbytes]
    exact list_all_map_congr a.relocs f _ _ fun r hr => by rw [(hf r hr).1]
  have hw := codeAtomRealizesWords_call26_map a b pl pl' f (pl'.atomAddr b.id)
    hrel_map hcall hf hv1 hv2 (b.bytes.length / 4) 0 b.bytes slice
  dsimp only []
  rw [hall_eq, halign, hbytes, hbase, hw]

private def remapAtomReloc (srcId dstId : AtomId) (r : RelocSite) : RelocSite :=
  { r with
    target :=
      match r.target with
      | .atom id off => if id == srcId then .atom dstId off else .atom id off
      | .sym nm wk => .sym nm wk }

private theorem reaches_contradict_false_go {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_pure_4th_go {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest))
    (Reaches.pure_left hk)

private theorem reaches_pure_4th_nested {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D E : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) post :=
  Reaches.mono_pre (by sep_perm : (A ∗ B ∗ C ∗ (⌜P⌝ ∗ D) ∗ E) ⊢ ⌜P⌝ ∗ (A ∗ B ∗ C ∗ D ∗ E))
    (Reaches.pure_left hk)

/-! ## 2. Canonical `liballoc` `RawVec<u8>::grow_one` (`96` B) & `finish_grow` (`168` B) -/

/-- Mangled symbol for `liballoc`'s precompiled `RawVec<u8>::grow_one`. -/
abbrev rawVecU8GrowOneSym : String :=
  "_RNvMs4_NtCshlmZ2E5RoO1_5alloc7raw_vecINtB5_6RawVechE8grow_oneB7_"

/-- Mangled symbol for `alloc::raw_vec::handle_error`. -/
abbrev rawVecHandleErrorSym : String :=
  "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error"

/-- Canonical 168-byte `liballoc` `RawVecInner::finish_grow` (`u8`) instruction bytes. -/
@[expose] def allocFinishGrowU8CanonBytes : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8,
   0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8,
   0x23#8, 0x01#8, 0xf8#8, 0xb7#8, 0xf3#8, 0x03#8, 0x03#8, 0xaa#8,
   0xc1#8, 0x01#8, 0x00#8, 0xb4#8, 0xe0#8, 0x03#8, 0x02#8, 0xaa#8,
   0x22#8, 0x00#8, 0x80#8, 0x52#8, 0xe3#8, 0x03#8, 0x13#8, 0xaa#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x00#8, 0x03#8, 0x00#8, 0xb5#8,
   0x0e#8, 0x00#8, 0x00#8, 0x14#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8,
   0x09#8, 0x01#8, 0x80#8, 0x52#8, 0x9f#8, 0x6a#8, 0x29#8, 0xf8#8,
   0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
   0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
   0xd3#8, 0x01#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
   0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x40#8, 0x01#8, 0x00#8, 0xb5#8,
   0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x88#8, 0x06#8, 0x00#8, 0xf9#8,
   0x09#8, 0x02#8, 0x80#8, 0x52#8, 0x93#8, 0x6a#8, 0x29#8, 0xf8#8,
   0x88#8, 0x02#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
   0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
   0x20#8, 0x00#8, 0x80#8, 0x52#8, 0x80#8, 0x06#8, 0x00#8, 0xf9#8,
   0x09#8, 0x02#8, 0x80#8, 0x52#8, 0x93#8, 0x6a#8, 0x29#8, 0xf8#8,
   0x9f#8, 0x02#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
   0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

/-- Canonical 96-byte `liballoc` `RawVec<u8>::grow_one` instruction bytes. -/
@[expose] def rawVecU8GrowOneCanonBytes : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
   0x01#8, 0x08#8, 0x40#8, 0xa9#8, 0x08#8, 0x01#8, 0x80#8, 0x52#8,
   0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8,
   0x29#8, 0xf8#8, 0x7f#8, 0xd3#8, 0x3f#8, 0x21#8, 0x00#8, 0xf1#8,
   0x34#8, 0x81#8, 0x88#8, 0x9a#8, 0xe3#8, 0x03#8, 0x14#8, 0xaa#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x07#8, 0x40#8, 0xf9#8,
   0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8,
   0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8,
   0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
   0xe0#8, 0x07#8, 0x41#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def allocFinishGrowU8CanonRelocs : List RelocSite :=
  [ { offset := 0x28, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
    { offset := 0x54, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x60, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 } ]

@[expose] def rawVecU8GrowOneRelocsOf (fgId : AtomId) : List RelocSite :=
  [ { offset := 0x30, kind := .call26, target := .atom fgId 0, addend := 0 },
    { offset := 0x5c, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 } ]

@[expose] def allocFinishGrowU8CanonAtomId : AtomId := ⟨"__ruststd_rawvec_canon", 0⟩
@[expose] def rawVecU8GrowOneCanonAtomId : AtomId := ⟨"__ruststd_rawvec_canon", 1⟩

@[expose] def allocFinishGrowU8CanonAtom : CodeAtom where
  id := allocFinishGrowU8CanonAtomId
  debugName := ".text.unlikely.alloc_finish_grow_u8"
  align := 4
  bytes := allocFinishGrowU8CanonBytes
  relocs := allocFinishGrowU8CanonRelocs

@[expose] def rawVecU8GrowOneCanonAtom : CodeAtom where
  id := rawVecU8GrowOneCanonAtomId
  debugName := ".text.unlikely.raw_vec_u8_grow_one"
  align := 4
  bytes := rawVecU8GrowOneCanonBytes
  relocs := rawVecU8GrowOneRelocsOf allocFinishGrowU8CanonAtomId

/-- Shape-matching predicate pairing a binary's carved `liballoc` `finish_grow` (`168` B) and
    `RawVec<u8>::grow_one` (`96` B) atoms with the canonical templates. -/
structure RawVecU8GrowOneAtomsOk (fgAtom goAtom : CodeAtom) : Prop where
  fg_align : fgAtom.align = 4 := by rfl
  fg_bytes : fgAtom.bytes = allocFinishGrowU8CanonBytes := by decide
  fg_relocs : fgAtom.relocs = allocFinishGrowU8CanonRelocs := by rfl
  go_align : goAtom.align = 4 := by rfl
  go_bytes : goAtom.bytes = rawVecU8GrowOneCanonBytes := by decide
  go_relocs : goAtom.relocs = rawVecU8GrowOneRelocsOf fgAtom.id := by rfl

/-- Unified pool-polymorphic `RawVec<T>::grow_one(&mut self)` contract over `RustRawVecAt`
    parameterized by `(elemAlign, elemSize, minCap)` and `ops : RawVecPoolOps B onExit pl`. -/
@[expose] def rawVecGrowOnePoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (elemAlign elemSize minCap oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (frameStack : Nat := 112) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := frameStack + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧
      newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    RustRawVecAt ops.Block elemSize selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun _ _ =>
    let newCap := Pure.rawVecGrowOneCap minCap oldCap
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt ops.Block elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames rawVecGrowOnePoolSpec

/-- `u8` (`elemAlign = 1, elemSize = 1, minCap = 8, frameStack = 96`) specialization of
    `rawVecGrowOnePoolSpec` for `liballoc`'s `RawVec<u8>::grow_one`. -/
abbrev rawVecU8GrowOnePoolSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  rawVecGrowOnePoolSpec ops selfPtr oldPtr 1 1 8 oldCap bs b 96 maxReq

private def allocFinishGrowU8FreshPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (outPtr oldPtr : BitVec 64) (newCap allocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = 0#64 ∧ rb.x2 = oldPtr ∧ rb.x3 = BitVec.ofNat 64 newCap ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ newCap ∧ newCap ≤ 2 ^ 62 ∧ canAlloc newCap 1⌝ ∗
    ptsToUninit outPtr 24 ∗
    heapIn
  post := fun _ _rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsToUninit newPtr newCap ∗
      block newPtr newCap ∗
      heapOut newCap

private #derive_abi_frames allocFinishGrowU8FreshPoolSpec

private def allocFinishGrowU8ReallocPoolSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canRealloc : Nat → Nat → Prop)
    (outPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (bs : List (BitVec 8))
    (reallocStackNeed : Nat) : AbiSpec where
  stackNeed := 32 + reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = BitVec.ofNat 64 oldCap ∧ rb.x2 = oldPtr ∧
      rb.x3 = BitVec.ofNat 64 newCap ∧
      outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧ oldCap ≤ newCap ∧
      newCap ≤ 2 ^ 62 ∧ canRealloc newCap 1⌝ ∗
    ptsToUninit outPtr 24 ∗
    ptsTo oldPtr .full bs ∗
    ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    block oldPtr oldCap ∗
    heapIn
  post := fun _ _rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 outPtr .full 0#64 ∗
      ptsToU64 (outPtr + 8#64) .full newPtr ∗
      ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
      ptsTo newPtr .full bs ∗
      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      block newPtr newCap ∗
      heapOut newCap

private #derive_abi_frames allocFinishGrowU8ReallocPoolSpec

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocPoolSpec_frameX16 rustAllocPoolSpec_frameX30
  rustReallocPoolSpec_frameX16 rustReallocPoolSpec_frameX30
  allocFinishGrowU8FreshPoolSpec_frameX16 allocFinishGrowU8FreshPoolSpec_frameX30
  allocFinishGrowU8ReallocPoolSpec_frameX16 allocFinishGrowU8ReallocPoolSpec_frameX30

private theorem alloc_finish_grow_u8_fresh_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (newCap allocStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt allocFinishGrowU8CanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hcode : ctx ⊢ CodeAtomLoaded allocFinishGrowU8CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr allocFinishGrowU8CanonAtom.id) ctx
      (allocFinishGrowU8FreshPoolSpec heapIn heapOut block canAlloc outPtr oldPtr newCap
        allocStackNeed) := by
  have hven1 := hven 0x54
  have hven2 := hven 0x60
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFinishGrowU8FreshPoolSpec]
  refine reaches_pure_4th_go fun ⟨hx0, hx1, hx2, hx3, hout_nz, hout_al, hout_bnd,
    hnew1, hnew62, hcan⟩ => ?_
  subst hx0
  have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  sym_stack_alloc 32; sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [hx3, Pure.getLsbD_63_false_of_lt (by omega)] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · sym_branch hbr_new0
      · exfalso; rw [hx3] at hbr_new0; simp only [beq_iff_eq] at hbr_new0
        have hz : (BitVec.ofNat 64 newCap).toNat = 0 := by rw [hbr_new0]; rfl
        rw [hnew_toNat] at hz; omega
      · sym_call hshim; sym_steps; rw [hx3]
        have hpre_alloc :
            1 ≤ (BitVec.ofNat 64 newCap).toNat ∧ (BitVec.ofNat 64 newCap).toNat ≤ 2 ^ 62 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
            canAlloc (BitVec.ofNat 64 newCap).toNat
              (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
          rw [hnew_toNat, halign1]; exact ⟨hnew1, hnew62, by decide, hnew1, hcan⟩
        sym_call halloc
        sym_branch hbr_nz
        · sym_steps; sym_stack_free; rw [hnew_toNat]; sym_ret; sym_pack_post [rb_ret.x0]
        · simp only [bne_eq_false_iff_eq] at hbr_nz
          simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false_go (by sep_cancel)
    · exfalso; rw [hx1] at hbr_old0; simp at hbr_old0

private theorem alloc_finish_grow_u8_realloc_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Prop) (outPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (reallocStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt allocFinishGrowU8CanonAtom.id off = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec heapIn heapOut block oldPtr bs oldCap canRealloc reallocStackNeed))
    (hcode : ctx ⊢ CodeAtomLoaded allocFinishGrowU8CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr allocFinishGrowU8CanonAtom.id) ctx
      (allocFinishGrowU8ReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr
        oldCap newCap bs reallocStackNeed) := by
  have hven1 := hven 0x28
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [allocFinishGrowU8ReallocPoolSpec]
  refine reaches_pure_4th_go fun ⟨hx0, hx1, hx2, hx3, hout_nz, hout_al, hout_bnd,
    hold1, hold_nz, hbs_le, hold_le, hnew62, hcan⟩ => ?_
  subst hx0
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  sym_stack_alloc 32; sym_steps
  sym_branch hbr_bit63
  · exfalso; rw [hx3, Pure.getLsbD_63_false_of_lt (by omega)] at hbr_bit63
    exact Bool.false_ne_true hbr_bit63
  · sym_steps
    sym_branch hbr_old0
    · exfalso; rw [hx1] at hbr_old0; simp only [beq_iff_eq] at hbr_old0
      have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hbr_old0]; rfl
      rw [hold_toNat] at hz; omega
    · sym_steps; rw [hx1, hx2, hx3]
      have hpre_realloc :
          True ∧ (BitVec.ofNat 64 oldCap).toNat = oldCap ∧ oldPtr ≠ 0#64 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
          (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 newCap).toNat ∧
          bs.length ≤ oldCap ∧ 1 ≤ oldCap ∧ oldCap ≤ (BitVec.ofNat 64 newCap).toNat ∧
          (BitVec.ofNat 64 newCap).toNat ≤ 2 ^ 62 ∧
          canRealloc (BitVec.ofNat 64 newCap).toNat
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
        rw [hold_toNat, hnew_toNat, halign1]
        exact ⟨trivial, rfl, hold_nz, by decide, by omega, hbs_le, hold1, hold_le, hnew62, hcan⟩
      sym_call hrealloc
      sym_branch hbr_nz
      · sym_steps; sym_stack_free; rw [hnew_toNat]; sym_ret; sym_pack_post [rb_ret.x0]
      · simp only [bne_eq_false_iff_eq] at hbr_nz
        simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
        exact reaches_contradict_false_go (by sep_cancel)

private theorem raw_vec_u8_grow_one_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (canRealloc : B → Nat → Nat → Nat → Prop) (afterRealloc : B → Nat → Nat → B)
    (sAlloc sRealloc : Nat)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven_go : ∀ off, pl.veneerAt rawVecU8GrowOneCanonAtom.id off = none)
    (hven_fg : ∀ off, pl.veneerAt allocFinishGrowU8CanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (heap b) (fun req => heap (afterAlloc b req)) block (canAlloc b) sAlloc))
    (hrealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec (heap b) (fun newReq => heap (afterRealloc b oldCap newReq)) block
        oldPtr bs oldCap (canRealloc b oldCap) sRealloc))
    (hcode : ctx ⊢ CodeAtomLoaded rawVecU8GrowOneCanonAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded allocFinishGrowU8CanonAtom pl) :
    let newCap := Pure.rawVecGrowOneCap 8 oldCap
    let b' := if 0 < oldCap then afterRealloc b oldCap newCap else afterAlloc b newCap
    let can := if 0 < oldCap then canRealloc b oldCap newCap 1 else canAlloc b newCap 1
    AbiCallOk onExit (pl.atomAddr rawVecU8GrowOneCanonAtom.id) ctx
      { stackNeed := 96 + Nat.max sAlloc sRealloc
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ can⌝ ∗
          RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗ heap b
        post := fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗ heap b' } := by
  have hven_call := hven_go 0x30
  let newCap := Pure.rawVecGrowOneCap 8 oldCap
  have hnew_ge8 : 8 ≤ newCap := Pure.rawVecGrowOneCap_ge_min 8 oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double 8 oldCap
  have hnew_pos : 0 < newCap := by omega
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_go fun ⟨hx0, hmax, hnew62, hcan⟩ => ?_
  subst hx0
  unfold RustRawVecAt
  refine reaches_pure_4th_nested fun ⟨hself_nz, hself_al, hself_bnd⟩ => ?_
  by_cases hold_pos : 0 < oldCap
  · simp only [hold_pos, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.pos_eq hold_pos]
    simp only [Nat.one_mul]
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜bs.length ≤ oldCap ∧ oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + oldCap ≤ 2 ^ 64)⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
    have hfg := alloc_finish_grow_u8_realloc_canon_ok (heap b)
      (fun r => heap (afterRealloc b oldCap r)) block (canRealloc b oldCap)
      (rb.sp - 64#64 + 8#64) oldPtr oldCap newCap bs sRealloc hven_fg hrealloc hcode_fg
    sym_stack_alloc 64; sym_steps
    obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
    have hgrow := grow_one_cap_reg_u8 (oldCap := oldCap) (by omega)
    dsimp only [] at hgrow; rw [hgrow]
    have hpre_fg :
        True ∧ True ∧ True ∧ True ∧
        rb.sp - 64#64 + 8#64 ≠ 0#64 ∧ (rb.sp - 64#64 + 8#64).toNat % 8 = 0 ∧
        (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧ oldCap ≤ newCap ∧
        newCap ≤ 2 ^ 62 ∧ canRealloc b oldCap newCap 1 :=
      ⟨trivial, trivial, trivial, trivial, hsret_nz, hsret_al, hsret_bnd,
        hold_pos, hold_nz, hbs_le, by omega, hnew62, hcan⟩
    sym_call hfg; sym_open_inv as ⟨newPtr⟩
    sym_steps; sym_stack_free; sym_ret
    have hnew_pos' : 0 < Pure.rawVecGrowOneCap 8 oldCap := hnew_pos
    simp only [RustVecBufOwn.pos_eq hnew_pos', Nat.one_mul]
    have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 ‹_›
    sym_pack_post [newPtr]
  · obtain rfl : oldCap = 0 := by omega
    simp only [Nat.lt_irrefl, ↓reduceIte] at hcan ⊢
    rw [RustVecBufOwn.zero_eq]
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs = []⌝ ∗ _) ?_
    refine Reaches.pure_left fun hbs => ?_
    subst hbs
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜([] : List (BitVec 8)).length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ _) ?_
    refine Reaches.pure_left fun _ => ?_
    have hfg := alloc_finish_grow_u8_fresh_canon_ok (heap b)
      (fun r => heap (afterAlloc b r)) block (canAlloc b)
      (rb.sp - 64#64 + 8#64) oldPtr 8 sAlloc hven_fg hshim halloc hcode_fg
    sym_stack_alloc 64; sym_steps
    obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
    have hgrow :
        (if decide
            (8#64 <
              if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
              else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = true then
          if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then 0#64
          else (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1
        else BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)) = 8#64 := rfl
    rw [hgrow]
    have hpre_fg :
        True ∧ True ∧ True ∧ True ∧
        rb.sp - 64#64 + 8#64 ≠ 0#64 ∧ (rb.sp - 64#64 + 8#64).toNat % 8 = 0 ∧
        (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        1 ≤ 8 ∧ 8 ≤ 2 ^ 62 ∧ canAlloc b 8 1 :=
      ⟨trivial, trivial, trivial, trivial, hsret_nz, hsret_al, hsret_bnd,
        by decide, by decide, hcan⟩
    sym_call hfg; sym_open_inv as ⟨newPtr⟩
    sym_steps; sym_stack_free; sym_ret
    have hcap8 : Pure.rawVecGrowOneCap 8 0 = 8 := rfl
    simp only [hcap8, RustVecBufOwn.pos_eq (show 0 < 8 by decide),
      Nat.one_mul, List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
    have hnew_lt63 : newPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 ‹_›
    sym_pack_post [newPtr]

private def rawVecU8GrowOneCanonPlacement (pl : LinkPlacement) (fgAtom goAtom : CodeAtom) :
    LinkPlacement where
  atomAddr id :=
    if id == allocFinishGrowU8CanonAtomId then pl.atomAddr fgAtom.id
    else if id == rawVecU8GrowOneCanonAtomId then pl.atomAddr goAtom.id
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

/-- Crate-generic pool-polymorphic theorem for `liballoc`'s `RawVec<u8>::grow_one` (`96` B) over
    any `ops : RawVecPoolOps B onExit pl` and any carved `(fgAtom, goAtom)` matching
    `RawVecU8GrowOneAtomsOk`. -/
theorem raw_vec_u8_grow_one_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom goAtom : CodeAtom)
    (hok : RawVecU8GrowOneAtomsOk fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (rawVecU8GrowOnePoolSpec ops selfPtr oldPtr oldCap bs b maxReq) := by
  let pl' := rawVecU8GrowOneCanonPlacement pl fgAtom goAtom
  have hfg_eq : CodeAtomLoaded fgAtom pl = CodeAtomLoaded allocFinishGrowU8CanonAtom pl' := by
    refine codeAtomLoaded_call26_map_eq fgAtom allocFinishGrowU8CanonAtom pl pl' id
      hok.fg_align hok.fg_bytes rfl (by rw [hok.fg_relocs]; rfl)
      (by rw [hok.fg_relocs]; intro r hr; simp [allocFinishGrowU8CanonRelocs] at hr
          rcases hr with rfl | rfl | rfl <;> rfl)
      (by rw [hok.fg_relocs]; intro r hr; simp [allocFinishGrowU8CanonRelocs] at hr
          rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_fg (fun _ => rfl)
  have hgo_eq : CodeAtomLoaded goAtom pl = CodeAtomLoaded rawVecU8GrowOneCanonAtom pl' := by
    refine codeAtomLoaded_call26_map_eq goAtom rawVecU8GrowOneCanonAtom pl pl'
      (remapAtomReloc fgAtom.id allocFinishGrowU8CanonAtomId)
      hok.go_align hok.go_bytes rfl
      (by change rawVecU8GrowOneRelocsOf allocFinishGrowU8CanonAtomId = _
          rw [hok.go_relocs]; simp [rawVecU8GrowOneRelocsOf, remapAtomReloc])
      (by rw [hok.go_relocs]; intro r hr; simp [rawVecU8GrowOneRelocsOf] at hr
          rcases hr with rfl | rfl <;> rfl)
      (by rw [hok.go_relocs]; intro r hr; simp [rawVecU8GrowOneRelocsOf] at hr
          rcases hr with rfl | rfl
          · refine ⟨rfl, rfl, ?_, ?_⟩
            · simp [remapAtomReloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                pl', rawVecU8GrowOneCanonPlacement]
            · simp [remapAtomReloc, LinkPlacement.isUndefWeakTarget]
          · exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_go (fun _ => rfl)
  have hcode_fg' : ctx ⊢ CodeAtomLoaded allocFinishGrowU8CanonAtom pl' := by
    rw [← hfg_eq]; exact hcode_fg
  have hcode_go' : ctx ⊢ CodeAtomLoaded rawVecU8GrowOneCanonAtom pl' := by
    rw [← hgo_eq]; exact hcode_go
  have hcore := raw_vec_u8_grow_one_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAlloc ops.afterAlloc ops.CanRealloc ops.afterRealloc
    ops.allocStackNeed ops.reallocStackNeed selfPtr oldPtr oldCap bs b maxReq
    (fun _ => rfl) (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldCap b))
    hcode_go' hcode_fg'
  have haddr : pl'.atomAddr rawVecU8GrowOneCanonAtom.id = pl.atomAddr goAtom.id := rfl
  rw [haddr] at hcore
  simpa [rawVecU8GrowOnePoolSpec, rawVecGrowOnePoolSpec, RawVecPoolOps.CanGrow,
    RawVecPoolOps.afterGrow, Nat.one_mul] using hcore

/-- Symbol-addressed wrapper for `raw_vec_u8_grow_one_atom_ok`. -/
theorem raw_vec_u8_grow_one_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom goAtom : CodeAtom)
    (hok : RawVecU8GrowOneAtomsOk fgAtom goAtom)
    (hsym : pl.symAddr rawVecU8GrowOneSym = pl.atomAddr goAtom.id)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.symAddr rawVecU8GrowOneSym) ctx
      (rawVecU8GrowOnePoolSpec ops selfPtr oldPtr oldCap bs b maxReq) := by
  rw [hsym]
  exact raw_vec_u8_grow_one_atom_ok ops fgAtom goAtom hok hven_fg hven_go
    selfPtr oldPtr oldCap bs b maxReq hops_ctx hcode_fg hcode_go

/-! ## 3. Canonical Crate-Monomorphized `RawVec` Templates (`184` B / `128` B / `104` B) -/

/-- Canonical 184-byte crate-local `RawVecInner::finish_grow` instruction bytes (`rustc 1.98.1`,
    `(x0 = selfPtr, x1 = newCap, x2 = align, x3 = elemSize, x8 = sret)`). -/
@[expose] def crateFinishGrowCanonBytes : List (BitVec 8) :=
  [0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8,
   0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
   0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0x68#8, 0x7c#8, 0xc1#8, 0x9b#8,
   0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x0a#8, 0x01#8, 0x80#8, 0x52#8,
   0xff#8, 0x03#8, 0x08#8, 0xeb#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8,
   0xc1#8, 0x03#8, 0x00#8, 0x54#8, 0x74#8, 0x7c#8, 0x01#8, 0x9b#8,
   0x0b#8, 0x00#8, 0xf0#8, 0xd2#8, 0xf5#8, 0x03#8, 0x02#8, 0xaa#8,
   0x6b#8, 0x01#8, 0x02#8, 0xcb#8, 0x9f#8, 0x02#8, 0x0b#8, 0xeb#8,
   0x08#8, 0x03#8, 0x00#8, 0x54#8, 0x08#8, 0x00#8, 0x40#8, 0xf9#8,
   0x08#8, 0x01#8, 0x00#8, 0xb4#8, 0x01#8, 0x7d#8, 0x03#8, 0x9b#8,
   0x00#8, 0x04#8, 0x40#8, 0xf9#8, 0xe2#8, 0x03#8, 0x15#8, 0xaa#8,
   0xe3#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
   0x80#8, 0x01#8, 0x00#8, 0xb5#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8,
   0x34#8, 0x01#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
   0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x00#8, 0x00#8, 0xb5#8,
   0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x75#8, 0x06#8, 0x00#8, 0xf9#8,
   0x04#8, 0x00#8, 0x00#8, 0x14#8, 0xe0#8, 0x03#8, 0x15#8, 0xaa#8,
   0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x60#8, 0x06#8, 0x00#8, 0xf9#8,
   0x0a#8, 0x02#8, 0x80#8, 0x52#8, 0xe9#8, 0x03#8, 0x14#8, 0xaa#8,
   0x69#8, 0x6a#8, 0x2a#8, 0xf8#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8,
   0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x40#8, 0xf9#8,
   0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

/-- Canonical 128-byte crate-local `RawVecInner::do_reserve_and_handle` (`u8`) instruction bytes. -/
@[expose] def crateDoReserveU8CanonBytes : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
   0x48#8, 0x00#8, 0x01#8, 0xab#8, 0xe2#8, 0x02#8, 0x00#8, 0x54#8,
   0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x22#8, 0x00#8, 0x80#8, 0x52#8,
   0x23#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
   0x29#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x1f#8, 0x01#8, 0x09#8, 0xeb#8,
   0x08#8, 0x81#8, 0x89#8, 0x9a#8, 0x09#8, 0x01#8, 0x80#8, 0x52#8,
   0x1f#8, 0x21#8, 0x00#8, 0xf1#8, 0x14#8, 0x81#8, 0x89#8, 0x9a#8,
   0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x07#8, 0x40#8, 0xf9#8,
   0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0x20#8, 0x01#8, 0x00#8, 0x54#8,
   0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8,
   0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
   0xe0#8, 0x03#8, 0x1f#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
   0xe0#8, 0x07#8, 0x41#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

/-- Canonical 104-byte crate-local `RawVec<T>::grow_one` instruction bytes for any 32-byte,
    8-byte-aligned element type `T` (`minCap = 4`). -/
@[expose] def crateGrowOne32Align8CanonBytes : List (BitVec 8) :=
  [0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
   0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8,
   0x02#8, 0x01#8, 0x80#8, 0x52#8, 0x03#8, 0x04#8, 0x80#8, 0x52#8,
   0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x29#8, 0xf9#8, 0x7f#8, 0xd3#8,
   0x3f#8, 0x11#8, 0x00#8, 0xf1#8, 0x34#8, 0x81#8, 0x88#8, 0x9a#8,
   0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
   0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x07#8, 0x40#8, 0xf9#8,
   0x1f#8, 0x05#8, 0x00#8, 0xf1#8, 0xe0#8, 0x00#8, 0x00#8, 0x54#8,
   0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8,
   0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xfd#8, 0x7b#8, 0x42#8, 0xa9#8,
   0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
   0xe0#8, 0x07#8, 0x41#8, 0xa9#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8]

@[expose] def crateFinishGrowCanonRelocs : List RelocSite :=
  [ { offset := 0x5c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
    { offset := 0x6c, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false,
      addend := 0 },
    { offset := 0x78, kind := .call26,
      target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 } ]

@[expose] def crateDoReserveU8RelocsOf (fgId : AtomId) : List RelocSite :=
  [ { offset := 0x48, kind := .call26, target := .atom fgId 0, addend := 0 },
    { offset := 0x74, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 },
    { offset := 0x7c, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 } ]

@[expose] def crateGrowOne32Align8RelocsOf (fgId : AtomId) : List RelocSite :=
  [ { offset := 0x38, kind := .call26, target := .atom fgId 0, addend := 0 },
    { offset := 0x64, kind := .call26, target := .sym rawVecHandleErrorSym false, addend := 0 } ]

@[expose] def crateFinishGrowCanonAtomId : AtomId := ⟨"__ruststd_rawvec_canon", 2⟩
@[expose] def crateDoReserveU8CanonAtomId : AtomId := ⟨"__ruststd_rawvec_canon", 3⟩
@[expose] def crateGrowOne32Align8CanonAtomId : AtomId := ⟨"__ruststd_rawvec_canon", 4⟩

@[expose] def crateFinishGrowCanonAtom : CodeAtom where
  id := crateFinishGrowCanonAtomId
  debugName := ".text.unlikely.crate_finish_grow"
  align := 4
  bytes := crateFinishGrowCanonBytes
  relocs := crateFinishGrowCanonRelocs

@[expose] def crateDoReserveU8CanonAtom : CodeAtom where
  id := crateDoReserveU8CanonAtomId
  debugName := ".text.unlikely.crate_do_reserve_u8"
  align := 4
  bytes := crateDoReserveU8CanonBytes
  relocs := crateDoReserveU8RelocsOf crateFinishGrowCanonAtomId

@[expose] def crateGrowOne32Align8CanonAtom : CodeAtom where
  id := crateGrowOne32Align8CanonAtomId
  debugName := ".text.unlikely.crate_grow_one_32_align8"
  align := 4
  bytes := crateGrowOne32Align8CanonBytes
  relocs := crateGrowOne32Align8RelocsOf crateFinishGrowCanonAtomId

/-- Shape-matching predicate for a crate's carved 184-byte `RawVecInner::finish_grow` atom. -/
structure CrateFinishGrowAtomOk (fgAtom : CodeAtom) : Prop where
  fg_align : fgAtom.align = 4 := by rfl
  fg_bytes : fgAtom.bytes = crateFinishGrowCanonBytes := by decide
  fg_relocs : fgAtom.relocs = crateFinishGrowCanonRelocs := by rfl

/-- Shape-matching predicate pairing a crate's 184-byte `finish_grow` and 128-byte `u8`
    `do_reserve_and_handle` atoms. -/
structure CrateDoReserveU8AtomsOk (fgAtom drAtom : CodeAtom) : Prop extends
    CrateFinishGrowAtomOk fgAtom where
  dr_align : drAtom.align = 4 := by rfl
  dr_bytes : drAtom.bytes = crateDoReserveU8CanonBytes := by decide
  dr_relocs : drAtom.relocs = crateDoReserveU8RelocsOf fgAtom.id := by rfl

/-- Shape-matching predicate pairing a crate's 184-byte `finish_grow` and 104-byte 32-byte
    align-8 `RawVec<T>::grow_one` atoms. -/
structure CrateGrowOne32Align8AtomsOk (fgAtom goAtom : CodeAtom) : Prop extends
    CrateFinishGrowAtomOk fgAtom where
  go_align : goAtom.align = 4 := by rfl
  go_bytes : goAtom.bytes = crateGrowOne32Align8CanonBytes := by decide
  go_relocs : goAtom.relocs = crateGrowOne32Align8RelocsOf fgAtom.id := by rfl

/-- Unified pool-polymorphic `AbiSpec` for crate-local 184-byte `RawVecInner::finish_grow`
    (`(x0 = selfPtr, x1 = newCap, x2 = elemAlign, x3 = elemSize, x8 = sret)`). -/
@[expose] def crateFinishGrowPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      rb.x2.toNat = elemAlign ∧ rb.x3.toNat = elemSize ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ newCap ∧ oldCap ≤ newCap ∧ newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧
      ops.CanGrow b elemAlign elemSize oldCap newCap⌝ ∗
    ptsToUninit rb.x8 24 ∗
    RustRawVecAt ops.Block elemSize selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun rb _ =>
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ptsToU64 rb.x8 .full 0#64 ∗
      ptsToU64 (rb.x8 + 8#64) .full newPtr ∗
      ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      RustVecBufOwn ops.Block elemSize newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b elemSize oldCap newCap)

#derive_abi_frames crateFinishGrowPoolSpec

/-- Unified pool-polymorphic `AbiSpec` for crate-local 128-byte `u8`
    `RawVecInner::do_reserve_and_handle` (`x0 = selfPtr`, `x1 = len`, `x2 = additional`). -/
@[expose] def crateDoReserveU8PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ⌜rb.x0 = selfPtr ∧
      newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b 1 1 oldCap newCap⌝ ∗
    RustRawVecAt ops.Block 1 selfPtr oldCap oldPtr bs maxReq ∗
    ops.Heap b
  post := fun rb _ =>
    let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
    ∃ₛ newPtr : BitVec 64,
      RustRawVecAt ops.Block 1 selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b 1 oldCap newCap)

#derive_abi_frames crateDoReserveU8PoolSpec

/-- `32`-byte, `8`-byte-aligned (`minCap = 4, frameStack = 112`) specialization of
    `rawVecGrowOnePoolSpec` for crate-local 104-byte `RawVec<T>::grow_one`. -/
abbrev crateGrowOne32Align8PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (selfPtr oldPtr : BitVec 64)
    (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  rawVecGrowOnePoolSpec ops selfPtr oldPtr 8 32 4 oldCap bs b 112 maxReq

private def crateFinishGrowCanonSpec {B : Type} (heap : B → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (canRealloc : B → Nat → Nat → Nat → Prop) (afterRealloc : B → Nat → Nat → B)
    (sAlloc sRealloc : Nat) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat) : AbiSpec where
  stackNeed := 48 + Nat.max sAlloc sRealloc
  pre := fun rb =>
    let newReq := elemSize * newCap
    let can := if 0 < oldCap then canRealloc b (elemSize * oldCap) newReq elemAlign
      else canAlloc b newReq elemAlign
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      rb.x2.toNat = elemAlign ∧ rb.x3.toNat = elemSize ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ elemSize ∧ elemAlign ≤ 16 ∧ elemAlign ≤ elemSize ∧
      1 ≤ newCap ∧ oldCap ≤ newCap ∧ newReq ≤ maxReq ∧ newReq ≤ 2 ^ 62 ∧ can⌝ ∗
    ptsToUninit rb.x8 24 ∗
    RustRawVecAt block elemSize selfPtr oldCap oldPtr bs maxReq ∗
    heap b
  post := fun rb _ =>
    let newReq := elemSize * newCap
    let b' := if 0 < oldCap then afterRealloc b (elemSize * oldCap) newReq
      else afterAlloc b newReq
    ∃ₛ newPtr : BitVec 64,
      ptsToU64 rb.x8 .full 0#64 ∗
      ptsToU64 (rb.x8 + 8#64) .full newPtr ∗
      ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 newReq) ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
      RustVecBufOwn block elemSize newCap newPtr bs maxReq ∗
      heap b'

private #derive_abi_frames crateFinishGrowCanonSpec

attribute [local simp]
  crateFinishGrowCanonSpec_frameX16 crateFinishGrowCanonSpec_frameX30

private theorem crate_finish_grow_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (canRealloc : B → Nat → Nat → Nat → Prop) (afterRealloc : B → Nat → Nat → B)
    (sAlloc sRealloc : Nat) (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt crateFinishGrowCanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (heap b) (fun req => heap (afterAlloc b req)) block (canAlloc b) sAlloc))
    (hrealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec (heap b) (fun newReq => heap (afterRealloc b (elemSize * oldCap) newReq))
        block oldPtr bs (elemSize * oldCap) (canRealloc b (elemSize * oldCap)) sRealloc))
    (hcode : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr crateFinishGrowCanonAtom.id) ctx
      (crateFinishGrowCanonSpec heap block canAlloc afterAlloc canRealloc afterRealloc
        sAlloc sRealloc selfPtr oldPtr elemAlign elemSize oldCap newCap bs b maxReq) := by
  have hven1 := hven 0x5c
  have hven2 := hven 0x6c
  have hven3 := hven 0x78
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [crateFinishGrowCanonSpec]
  refine reaches_pure_4th_go fun ⟨hx0, hx1, hx2, hx3, hx8_nz, hx8_al, hx8_bnd, hsz1, hal16,
    hal_le, hnew1, hold_le, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  unfold RustRawVecAt
  refine Reaches.mono_pre
    (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + Nat.max sAlloc sRealloc) ∗
        ptsToUninit rb.x8 24 ∗
        (⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          RustVecBufOwn block elemSize oldCap oldPtr bs maxReq) ∗ heap b ⊢
      ⌜rb.x0 ≠ 0#64 ∧ rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + Nat.max sAlloc sRealloc) ∗
          ptsToUninit rb.x8 24 ∗
          ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          RustVecBufOwn block elemSize oldCap oldPtr bs maxReq ∗ heap b)) ?_
  refine Reaches.pure_left fun ⟨hv_nz, hv_al, hv_bnd⟩ => ?_
  let oldReq := elemSize * oldCap
  let newReq := elemSize * newCap
  have hnew_lt64 : newCap < 2 ^ 64 := by
    have := Nat.le_mul_of_pos_left newCap hsz1; omega
  have hold_lt64 : oldCap < 2 ^ 64 := by omega
  have hnew_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnew_lt64]
  have hold_toNat : (BitVec.ofNat 64 oldCap).toNat = oldCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hold_lt64]
  have hx1_toNat : rb.x1.toNat = newCap := by rw [hx1, hnew_toNat]
  have hprod_lt64 : rb.x3.toNat * rb.x1.toNat < 2 ^ 64 := by rw [hx3, hx1_toNat]; omega
  have humulh := Pure.umulh_eq_zero_of_lt64 hprod_lt64
  have hmul_new : rb.x3 * rb.x1 = BitVec.ofNat 64 newReq := by
    rw [Pure.mul_eq_ofNat_of_lt64 hprod_lt64, hx3, hx1_toNat]
  have hnewReq_toNat : (BitVec.ofNat 64 newReq).toNat = newReq := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnewReq_ge1 : 1 ≤ newReq := Nat.mul_pos hsz1 hnew1
  have hal_le_newReq : rb.x2.toNat ≤ newReq := by
    rw [hx2]; have := Nat.le_mul_of_pos_right elemSize hnew1; omega
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact Pure.not_isize_max_sub_align_lt (by rw [hmul_new, hnewReq_toNat]; exact hreq62)
        (by omega) hbr_isize
    · by_cases hold_pos : 0 < oldCap
      · simp only [hold_pos, ↓reduceIte] at hcan ⊢
        rw [RustVecBufOwn.pos_eq hold_pos]
        refine Reaches.mono_pre
          (by sep_perm : _ ⊢
            ⌜bs.length ≤ oldReq ∧ oldReq ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
              (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + oldReq ≤ USER_VA_LIMIT ∧
                oldPtr.toNat + oldReq ≤ 2 ^ 64)⌝ ∗ _) ?_
        refine Reaches.pure_left fun ⟨hbs_le, _, hold_nz, _, _⟩ => ?_
        have holdReq_le : oldReq ≤ newReq := Nat.mul_le_mul_left elemSize hold_le
        have hold_prod_lt64 : (BitVec.ofNat 64 oldCap).toNat * rb.x3.toNat < 2 ^ 64 := by
          rw [hold_toNat, hx3, Nat.mul_comm]; omega
        have hmul_old : (BitVec.ofNat 64 oldCap) * rb.x3 = BitVec.ofNat 64 oldReq := by
          rw [Pure.mul_eq_ofNat_of_lt64 hold_prod_lt64, hold_toNat, hx3, Nat.mul_comm]
        have holdReq_toNat : (BitVec.ofNat 64 oldReq).toNat = oldReq := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        sym_steps
        sym_branch hbr_old0
        · exfalso; simp only [beq_iff_eq] at hbr_old0
          have hz : (BitVec.ofNat 64 oldCap).toNat = 0 := by rw [hbr_old0]; rfl
          rw [hold_toNat] at hz; omega
        · sym_steps; rw [hmul_old, hmul_new]
          have hpre_realloc :
              True ∧ (BitVec.ofNat 64 oldReq).toNat = oldReq ∧ oldPtr ≠ 0#64 ∧
              rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ (BitVec.ofNat 64 newReq).toNat ∧
              bs.length ≤ oldReq ∧ 1 ≤ oldReq ∧ oldReq ≤ (BitVec.ofNat 64 newReq).toNat ∧
              (BitVec.ofNat 64 newReq).toNat ≤ 2 ^ 62 ∧
              canRealloc b oldReq (BitVec.ofNat 64 newReq).toNat rb.x2.toNat := by
            rw [holdReq_toNat, hnewReq_toNat, hx2]
            exact ⟨trivial, rfl, hold_nz, hal16, by rw [← hx2]; exact hal_le_newReq,
              hbs_le, Nat.mul_pos hsz1 hold_pos, holdReq_le, hreq62, hcan⟩
          sym_call hrealloc
          sym_branch hbr_nz
          · rw [hnewReq_toNat]
            refine Reaches.mono_pre
              (by sep_perm : _ ⊢
                ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                  rb_ret.x0.toNat + newReq ≤ USER_VA_LIMIT ∧
                  rb_ret.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗ _) ?_
            refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
            sym_steps; sym_stack_free; sym_ret
            simp only [RustVecBufOwn.pos_eq hnew1]
            have hnew_lt63 : rb_ret.x0.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnp_va
            have hbs_new : bs.length ≤ newReq := Nat.le_trans hbs_le holdReq_le
            sym_pack_post [rb_ret.x0]
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false_go (by sep_cancel)
      · obtain rfl : oldCap = 0 := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte] at hcan ⊢
        rw [RustVecBufOwn.zero_eq]
        refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜bs = []⌝ ∗ _) ?_
        refine Reaches.pure_left fun hbs => ?_
        subst hbs
        refine Reaches.mono_pre
          (by sep_perm : _ ⊢
            ⌜([] : List (BitVec 8)).length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
              oldPtr.toNat < 2 ^ 63 ∧
              (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
                oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ _) ?_
        refine Reaches.pure_left fun _ => ?_
        sym_steps
        sym_branch hbr_new0
        · exfalso; rw [hmul_new] at hbr_new0; simp only [beq_iff_eq] at hbr_new0
          have hz : (BitVec.ofNat 64 newReq).toNat = 0 := by rw [hbr_new0]; rfl
          rw [hnewReq_toNat] at hz; omega
        · sym_call hshim; sym_steps; rw [hmul_new]
          have hpre_alloc :
              1 ≤ (BitVec.ofNat 64 newReq).toNat ∧ (BitVec.ofNat 64 newReq).toNat ≤ 2 ^ 62 ∧
              rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ (BitVec.ofNat 64 newReq).toNat ∧
              canAlloc b (BitVec.ofNat 64 newReq).toNat rb.x2.toNat := by
            rw [hnewReq_toNat, hx2]
            exact ⟨hnewReq_ge1, hreq62, hal16, by rw [← hx2]; exact hal_le_newReq, hcan⟩
          sym_call halloc
          sym_branch hbr_nz
          · rw [hnewReq_toNat]
            refine Reaches.mono_pre
              (by sep_perm : _ ⊢
                ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                  rb_ret.x0.toNat + newReq ≤ USER_VA_LIMIT ∧
                  rb_ret.x0.toNat + newReq ≤ 2 ^ 64⌝ ∗ _) ?_
            refine Reaches.pure_left fun ⟨hnp_nz, hnp_al, hnp_va, hnp_bnd⟩ => ?_
            sym_steps; sym_stack_free; sym_ret
            simp only [RustVecBufOwn.pos_eq hnew1, List.length_nil, Nat.sub_zero, ptsTo_nil,
              emp_sepConj, BitVec.add_zero]
            have hnew_lt63 : rb_ret.x0.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hnp_va
            sym_pack_post [rb_ret.x0]
          · simp only [bne_eq_false_iff_eq] at hbr_nz
            simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false_go (by sep_cancel)

private theorem fold_raw_vec_entails (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat)
    (hself : selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64) :
    (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (selfPtr + 8#64) .full ptr ∗
      RustVecBufOwn block elemSize cap ptr bs maxReq) ⊢
    RustRawVecAt block elemSize selfPtr cap ptr bs maxReq := by
  unfold RustRawVecAt
  exact pure_sepConj_intro_left hself Entails.rfl

private theorem crate_do_reserve_u8_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (canRealloc : B → Nat → Nat → Nat → Prop) (afterRealloc : B → Nat → Nat → B)
    (sAlloc sRealloc : Nat) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven_dr : ∀ off, pl.veneerAt crateDoReserveU8CanonAtom.id off = none)
    (hven_fg : ∀ off, pl.veneerAt crateFinishGrowCanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (heap b) (fun req => heap (afterAlloc b req)) block (canAlloc b) sAlloc))
    (hrealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec (heap b) (fun newReq => heap (afterRealloc b oldCap newReq)) block
        oldPtr bs oldCap (canRealloc b oldCap) sRealloc))
    (hcode : ctx ⊢ CodeAtomLoaded crateDoReserveU8CanonAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr crateDoReserveU8CanonAtom.id) ctx
      { stackNeed := 112 + Nat.max sAlloc sRealloc
        pre := fun rb =>
          let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
          let can := if 0 < oldCap then canRealloc b oldCap newCap 1 else canAlloc b newCap 1
          ⌜rb.x0 = selfPtr ∧ newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ can⌝ ∗
          RustRawVecAt block 1 selfPtr oldCap oldPtr bs maxReq ∗ heap b
        post := fun rb _ =>
          let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
          let b' := if 0 < oldCap then afterRealloc b oldCap newCap else afterAlloc b newCap
          ∃ₛ newPtr : BitVec 64,
            RustRawVecAt block 1 selfPtr newCap newPtr bs maxReq ∗ heap b' } := by
  have hven_call := hven_dr 0x48
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_go fun ⟨hx0, hmax, hnew62, hcan⟩ => ?_
  subst hx0
  let newCap := Pure.rawVecGrowCap oldCap (rb.x1.toNat + rb.x2.toNat)
  have hsum_lt64 : rb.x1.toNat + rb.x2.toNat < 2 ^ 64 := by
    have := Pure.rawVecGrowCap_ge_req oldCap (rb.x1.toNat + rb.x2.toNat); omega
  have hdbl_lt64 : 2 * oldCap < 2 ^ 64 := by
    have := Pure.rawVecGrowCap_ge_double oldCap (rb.x1.toNat + rb.x2.toNat); omega
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  have hfg := crate_finish_grow_canon_ok heap block canAlloc afterAlloc canRealloc afterRealloc
    sAlloc sRealloc rb.x0 oldPtr 1 1 oldCap newCap bs b maxReq
    hven_fg hshim halloc (by simpa only [Nat.one_mul] using hrealloc) hcode_fg
  unfold RustRawVecAt
  refine reaches_pure_4th_nested fun ⟨hv_nz, hv_al, hv_bnd⟩ => ?_
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_ovf
  · exfalso; simp at hbr_ovf; omega
  · sym_steps
    have hgrow := grow_cap_reg_u8 (oldCap := oldCap) (x1 := rb.x1) (x2 := rb.x2) hsum_lt64 hdbl_lt64
    dsimp only [] at hgrow; rw [hgrow]
    obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
    have hpre_fg :
        True ∧ True ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 ∧
        (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 ∧
        rb.sp - 64#64 + 8#64 ≠ 0#64 ∧ (rb.sp - 64#64 + 8#64).toNat % 8 = 0 ∧
        (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
        1 ≤ 1 ∧ 1 ≤ 16 ∧ 1 ≤ 1 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
        1 * newCap ≤ maxReq ∧ 1 * newCap ≤ 2 ^ 62 ∧
        (if 0 < oldCap then canRealloc b (1 * oldCap) (1 * newCap) 1
         else canAlloc b (1 * newCap) 1) := by
      simp only [Nat.one_mul]
      exact ⟨trivial, trivial, halign1, halign1, hsret_nz, hsret_al, hsret_bnd,
        by decide, by decide, by decide, Pure.rawVecGrowCap_pos _ _,
        Nat.le_of_lt (Pure.rawVecGrowCap_gt_old _ _), hmax, hnew62, hcan⟩
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
        (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
          ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
          RustVecBufOwn block 1 oldCap oldPtr bs maxReq) ∗ _)
        (sepConj_mono_left _ (fold_raw_vec_entails block 1 rb.x0 oldCap oldPtr bs maxReq
          ⟨hv_nz, hv_al, hv_bnd⟩))) ?_
    sym_call hfg; sym_open_inv as ⟨newPtr⟩
    sym_steps; sym_stack_free; sym_ret
    simp only [Nat.one_mul]
    sym_pack_post [newPtr]

private theorem crate_grow_one_32_align8_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heap : B → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B)
    (canRealloc : B → Nat → Nat → Nat → Prop) (afterRealloc : B → Nat → Nat → B)
    (sAlloc sRealloc : Nat) (selfPtr oldPtr : BitVec 64) (oldCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat)
    (hven_go : ∀ off, pl.veneerAt crateGrowOne32Align8CanonAtom.id off = none)
    (hven_fg : ∀ off, pl.veneerAt crateFinishGrowCanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
      (rustAllocPoolSpec (heap b) (fun req => heap (afterAlloc b req)) block (canAlloc b) sAlloc))
    (hrealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx
      (rustReallocPoolSpec (heap b) (fun newReq => heap (afterRealloc b (32 * oldCap) newReq))
        block oldPtr bs (32 * oldCap) (canRealloc b (32 * oldCap)) sRealloc))
    (hcode : ctx ⊢ CodeAtomLoaded crateGrowOne32Align8CanonAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl) :
    let newCap := Pure.rawVecGrowOneCap 4 oldCap
    let b' := if 0 < oldCap then afterRealloc b (32 * oldCap) (32 * newCap)
      else afterAlloc b (32 * newCap)
    let can := if 0 < oldCap then canRealloc b (32 * oldCap) (32 * newCap) 8
      else canAlloc b (32 * newCap) 8
    AbiCallOk onExit (pl.atomAddr crateGrowOne32Align8CanonAtom.id) ctx
      { stackNeed := 112 + Nat.max sAlloc sRealloc
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ 32 * newCap ≤ maxReq ∧ 32 * newCap ≤ 2 ^ 62 ∧ can⌝ ∗
          RustRawVecAt block 32 selfPtr oldCap oldPtr bs maxReq ∗ heap b
        post := fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            RustRawVecAt block 32 selfPtr newCap newPtr bs maxReq ∗ heap b' } := by
  have hven_call := hven_go 0x38
  let newCap := Pure.rawVecGrowOneCap 4 oldCap
  have hnew_ge4 : 4 ≤ newCap := Pure.rawVecGrowOneCap_ge_min 4 oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double 4 oldCap
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_go fun ⟨hx0, hmax, hreq62, hcan⟩ => ?_
  subst hx0
  have halign8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 := rfl
  have hsize32 : (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 := rfl
  have hfg := crate_finish_grow_canon_ok heap block canAlloc afterAlloc canRealloc afterRealloc
    sAlloc sRealloc rb.x0 oldPtr 8 32 oldCap newCap bs b maxReq
    hven_fg hshim halloc hrealloc hcode_fg
  unfold RustRawVecAt
  refine reaches_pure_4th_nested fun ⟨hv_nz, hv_al, hv_bnd⟩ => ?_
  sym_stack_alloc 64; sym_steps
  have hgrow := grow_one_cap_reg_min4 (oldCap := oldCap) (by omega)
  dsimp only [] at hgrow; rw [hgrow]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  have hpre_fg :
      True ∧ True ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat = 8 ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)).toNat = 32 ∧
      rb.sp - 64#64 + 8#64 ≠ 0#64 ∧ (rb.sp - 64#64 + 8#64).toNat % 8 = 0 ∧
      (rb.sp - 64#64 + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      1 ≤ 32 ∧ 8 ≤ 16 ∧ 8 ≤ 32 ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
      32 * newCap ≤ maxReq ∧ 32 * newCap ≤ 2 ^ 62 ∧
      (if 0 < oldCap then canRealloc b (32 * oldCap) (32 * newCap) 8
       else canAlloc b (32 * newCap) 8) :=
    ⟨trivial, trivial, halign8, hsize32, hsret_nz, hsret_al, hsret_bnd,
      by decide, by decide, by decide, by omega, by omega, hmax, hreq62, hcan⟩
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢
      (ptsToU64 rb.x0 .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (rb.x0 + 8#64) .full oldPtr ∗
        RustVecBufOwn block 32 oldCap oldPtr bs maxReq) ∗ _)
      (sepConj_mono_left _ (fold_raw_vec_entails block 32 rb.x0 oldCap oldPtr bs maxReq
        ⟨hv_nz, hv_al, hv_bnd⟩))) ?_
  sym_call hfg; sym_open_inv as ⟨newPtr⟩
  sym_steps; sym_stack_free; sym_ret
  sym_pack_post [newPtr]

private def crateRawVecCanonPlacement (pl : LinkPlacement) (fgId drId goId : AtomId) :
    LinkPlacement where
  atomAddr id :=
    if id == crateFinishGrowCanonAtomId then pl.atomAddr fgId
    else if id == crateDoReserveU8CanonAtomId then pl.atomAddr drId
    else if id == crateGrowOne32Align8CanonAtomId then pl.atomAddr goId
    else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem codeAtomLoaded_crate_fg_eq {pl : LinkPlacement} {fgAtom : CodeAtom}
    (drId goId : AtomId) (hok : CrateFinishGrowAtomOk fgAtom)
    (hven : ∀ off, pl.veneerAt fgAtom.id off = none) :
    CodeAtomLoaded fgAtom pl =
      CodeAtomLoaded crateFinishGrowCanonAtom (crateRawVecCanonPlacement pl fgAtom.id drId goId) := by
  refine codeAtomLoaded_call26_map_eq fgAtom crateFinishGrowCanonAtom
    pl (crateRawVecCanonPlacement pl fgAtom.id drId goId) id
    hok.fg_align hok.fg_bytes rfl (by rw [hok.fg_relocs]; rfl)
    (by rw [hok.fg_relocs]; intro r hr; simp [crateFinishGrowCanonRelocs] at hr
        rcases hr with rfl | rfl | rfl <;> rfl)
    (by rw [hok.fg_relocs]; intro r hr; simp [crateFinishGrowCanonRelocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩)
    hven (fun _ => rfl)

/-- Crate-generic pool-polymorphic theorem for any crate's 184-byte `RawVecInner::finish_grow`
    atom over any `ops : RawVecPoolOps B onExit pl` and any element layout `(elemAlign, elemSize)`. -/
theorem crate_finish_grow_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom : CodeAtom) (hok : CrateFinishGrowAtomOk fgAtom)
    (hven : ∀ off, pl.veneerAt fgAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (elemAlign elemSize oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded fgAtom pl) :
    AbiCallOk onExit (pl.atomAddr fgAtom.id) ctx
      (crateFinishGrowPoolSpec ops selfPtr oldPtr elemAlign elemSize oldCap newCap bs b maxReq) := by
  let pl' := crateRawVecCanonPlacement pl fgAtom.id fgAtom.id fgAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl' := by
    rw [← codeAtomLoaded_crate_fg_eq fgAtom.id fgAtom.id hok hven]; exact hcode
  exact crate_finish_grow_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAlloc ops.afterAlloc ops.CanRealloc ops.afterRealloc
    ops.allocStackNeed ops.reallocStackNeed selfPtr oldPtr elemAlign elemSize oldCap newCap bs b maxReq
    (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs (elemSize * oldCap) b))
    hcode'

/-- Crate-generic pool-polymorphic theorem for any crate's 128-byte `u8`
    `RawVecInner::do_reserve_and_handle` atom over any `ops : RawVecPoolOps B onExit pl`. -/
theorem crate_do_reserve_u8_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom drAtom : CodeAtom)
    (hok : CrateDoReserveU8AtomsOk fgAtom drAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_dr : ∀ off, pl.veneerAt drAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_dr : ctx ⊢ CodeAtomLoaded drAtom pl) :
    AbiCallOk onExit (pl.atomAddr drAtom.id) ctx
      (crateDoReserveU8PoolSpec ops selfPtr oldPtr oldCap bs b maxReq) := by
  let pl' := crateRawVecCanonPlacement pl fgAtom.id drAtom.id drAtom.id
  have hdr_eq : CodeAtomLoaded drAtom pl = CodeAtomLoaded crateDoReserveU8CanonAtom pl' := by
    refine codeAtomLoaded_call26_map_eq drAtom crateDoReserveU8CanonAtom pl pl'
      (remapAtomReloc fgAtom.id crateFinishGrowCanonAtomId)
      hok.dr_align hok.dr_bytes rfl
      (by change crateDoReserveU8RelocsOf crateFinishGrowCanonAtomId = _
          rw [hok.dr_relocs]; simp [crateDoReserveU8RelocsOf, remapAtomReloc])
      (by rw [hok.dr_relocs]; intro r hr; simp [crateDoReserveU8RelocsOf] at hr
          rcases hr with rfl | rfl | rfl <;> rfl)
      (by rw [hok.dr_relocs]; intro r hr; simp [crateDoReserveU8RelocsOf] at hr
          rcases hr with rfl | rfl | rfl
          · refine ⟨rfl, rfl, ?_, ?_⟩
            · simp [remapAtomReloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                pl', crateRawVecCanonPlacement]
            · simp [remapAtomReloc, LinkPlacement.isUndefWeakTarget]
          · exact ⟨rfl, rfl, rfl, rfl⟩
          · exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_dr (fun _ => rfl)
  have hcode_fg' : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl' := by
    rw [← codeAtomLoaded_crate_fg_eq drAtom.id drAtom.id hok.toCrateFinishGrowAtomOk hven_fg]
    exact hcode_fg
  have hcode_dr' : ctx ⊢ CodeAtomLoaded crateDoReserveU8CanonAtom pl' := by
    rw [← hdr_eq]; exact hcode_dr
  have hcore := crate_do_reserve_u8_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAlloc ops.afterAlloc ops.CanRealloc ops.afterRealloc
    ops.allocStackNeed ops.reallocStackNeed selfPtr oldPtr oldCap bs b maxReq
    (fun _ => rfl) (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldCap b))
    hcode_dr' hcode_fg'
  have haddr : pl'.atomAddr crateDoReserveU8CanonAtom.id = pl.atomAddr drAtom.id := rfl
  rw [haddr] at hcore
  simpa [crateDoReserveU8PoolSpec, RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow,
    Nat.one_mul] using hcore

/-- Crate-generic pool-polymorphic theorem for any crate's 104-byte `RawVec<T>::grow_one` atom
    for 32-byte, 8-byte-aligned element types `T` over any `ops : RawVecPoolOps B onExit pl`. -/
theorem crate_grow_one_32_align8_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom goAtom : CodeAtom)
    (hok : CrateGrowOne32Align8AtomsOk fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      (crateGrowOne32Align8PoolSpec ops selfPtr oldPtr oldCap bs b maxReq) := by
  let pl' := crateRawVecCanonPlacement pl fgAtom.id goAtom.id goAtom.id
  have hgo_eq : CodeAtomLoaded goAtom pl = CodeAtomLoaded crateGrowOne32Align8CanonAtom pl' := by
    refine codeAtomLoaded_call26_map_eq goAtom crateGrowOne32Align8CanonAtom pl pl'
      (remapAtomReloc fgAtom.id crateFinishGrowCanonAtomId)
      hok.go_align hok.go_bytes rfl
      (by change crateGrowOne32Align8RelocsOf crateFinishGrowCanonAtomId = _
          rw [hok.go_relocs]; simp [crateGrowOne32Align8RelocsOf, remapAtomReloc])
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl <;> rfl)
      (by rw [hok.go_relocs]; intro r hr; simp [crateGrowOne32Align8RelocsOf] at hr
          rcases hr with rfl | rfl
          · refine ⟨rfl, rfl, ?_, ?_⟩
            · simp [remapAtomReloc, LinkPlacement.resolveTarget, LinkPlacement.targetBase,
                pl', crateRawVecCanonPlacement]
            · simp [remapAtomReloc, LinkPlacement.isUndefWeakTarget]
          · exact ⟨rfl, rfl, rfl, rfl⟩)
      hven_go (fun _ => rfl)
  have hcode_fg' : ctx ⊢ CodeAtomLoaded crateFinishGrowCanonAtom pl' := by
    rw [← codeAtomLoaded_crate_fg_eq goAtom.id goAtom.id hok.toCrateFinishGrowAtomOk hven_fg]
    exact hcode_fg
  have hcode_go' : ctx ⊢ CodeAtomLoaded crateGrowOne32Align8CanonAtom pl' := by
    rw [← hgo_eq]; exact hcode_go
  have hcore := crate_grow_one_32_align8_canon_ok (pl := pl') ops.Heap ops.Block
    ops.CanAlloc ops.afterAlloc ops.CanRealloc ops.afterRealloc
    ops.allocStackNeed ops.reallocStackNeed selfPtr oldPtr oldCap bs b maxReq
    (fun _ => rfl) (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
    (AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs (32 * oldCap) b))
    hcode_go' hcode_fg'
  have haddr : pl'.atomAddr crateGrowOne32Align8CanonAtom.id = pl.atomAddr goAtom.id := rfl
  rw [haddr] at hcore
  simpa [crateGrowOne32Align8PoolSpec, rawVecGrowOnePoolSpec, RawVecPoolOps.CanGrow,
    RawVecPoolOps.afterGrow] using hcore

/-- Typed `RustTypedRawVecAt` lifting of `crate_grow_one_32_align8_atom_ok` for any 32-byte,
    8-byte-aligned element type `α` whose per-element ownership materializes to 32 flat bytes
    (via `hmat`) and restores via `|==>` (via `hrest`). -/
theorem crate_grow_one_32_align8_typed_atom_ok {α W B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom goAtom : CodeAtom)
    (hok : CrateGrowOne32Align8AtomsOk fgAtom goAtom)
    (hven_fg : ∀ off, pl.veneerAt fgAtom.id off = none)
    (hven_go : ∀ off, pl.veneerAt goAtom.id off = none)
    (elemOwn : BitVec 64 → α → SepProp)
    (elemBytes : α → W → List (BitVec 8))
    (elemRest : α → W → SepProp)
    (wf : W → Prop)
    (hsize : ∀ x w, wf w → (elemBytes x w).length = 32)
    (hmat : ∀ (pc p : BitVec 64) (x : α) (R : SepProp) (post : BitVec 64 → SepProp),
      (∀ w, wf w → Reaches onExit pc (ptsTo p .full (elemBytes x w) ∗ elemRest x w ∗ R) post) →
      Reaches onExit pc (elemOwn p x ∗ R) post)
    (hrest : ∀ (p : BitVec 64) (x : α) (w : W),
      wf w → p ≠ 0#64 → p.toNat % 8 = 0 → p.toNat + 32 ≤ 2 ^ 64 →
      (ptsTo p .full (elemBytes x w) ∗ elemRest x w) ⊢ |==> elemOwn p x)
    (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (xs : List α) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl)
    (hcode_go : ctx ⊢ CodeAtomLoaded goAtom pl) :
    let newCap := Pure.rawVecGrowOneCap 4 oldCap
    AbiCallOk onExit (pl.atomAddr goAtom.id) ctx
      { stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
        pre := fun rb =>
          ⌜rb.x0 = selfPtr ∧ 32 * newCap ≤ maxReq ∧ 32 * newCap ≤ 2 ^ 62 ∧
            ops.CanGrow b 8 32 oldCap newCap⌝ ∗
          RustTypedRawVecAt ops.Block 32 elemOwn selfPtr oldCap oldPtr xs maxReq ∗
          ops.Heap b
        post := fun _ _ =>
          ∃ₛ newPtr : BitVec 64,
            RustTypedRawVecAt ops.Block 32 elemOwn selfPtr newCap newPtr xs maxReq ∗
            ops.Heap (ops.afterGrow b 32 oldCap newCap) } := by
  let newCap := Pure.rawVecGrowOneCap 4 oldCap
  have hnew_pos : 0 < newCap := Pure.rawVecGrowOneCap_pos (by decide) oldCap
  have hnew_dbl : 2 * oldCap ≤ newCap := Pure.rawVecGrowOneCap_ge_double 4 oldCap
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only []
  refine reaches_pure_4th_go fun ⟨hx0, hmax, hreq62, hcan⟩ => ?_
  unfold RustTypedRawVecAt
  refine reaches_pure_4th_nested fun ⟨hself_nz, hself_al, hself_bnd⟩ => ?_
  by_cases hold_pos : 0 < oldCap
  · rw [RustTypedVecBufOwn.pos_eq hold_pos]
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜xs.length ≤ oldCap ∧ 32 * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 32 * oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + 32 * oldCap ≤ 2 ^ 64)⌝ ∗
        (RustElemArrayOwn 32 elemOwn oldPtr xs ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
            ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
            ptsToUninit (oldPtr + BitVec.ofNat 64 (32 * xs.length)) (32 * (oldCap - xs.length)) ∗
            ops.Block oldPtr (32 * oldCap) ∗ ops.Heap b))) ?_
    refine Reaches.pure_left fun ⟨hxs_le, hold_max, hold_nz, hold_lt63, hold_ok⟩ => ?_
    have hxs_bnd : 32 * xs.length ≤ 2 ^ 64 := by
      have := Nat.mul_le_mul_left 32 hxs_le; omega
    refine RustElemArrayOwn.reaches_materialize 32 elemOwn elemBytes elemRest wf hsize
      (hmat (pl.atomAddr goAtom.id)) oldPtr xs hxs_bnd fun ws hws hall_ws hflat_len => ?_
    let flatBs := flatElemBytes elemBytes xs ws
    have hcall := crate_grow_one_32_align8_atom_ok ops fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr oldCap flatBs b maxReq hops_ctx hcode_fg hcode_go
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp (Nat.le_refl _)
    have hcall_fr := Reaches.frame (ElemRestListOwn elemRest xs ws) hcall
    refine Reaches.bupd_post (Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall_fr))
    · dsimp only [crateGrowOne32Align8PoolSpec, rawVecGrowOnePoolSpec]
      unfold RustRawVecAt
      rw [RustVecBufOwn.pos_eq hold_pos]
      have hp1 : rb.x0 = selfPtr ∧ 32 * newCap ≤ maxReq ∧ 32 * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b 8 32 oldCap newCap := ⟨hx0, hmax, hreq62, hcan⟩
      have hp2 : selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 :=
        ⟨hself_nz, hself_al, hself_bnd⟩
      have hp3 : flatBs.length ≤ 32 * oldCap ∧ 32 * oldCap ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < oldCap → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 32 * oldCap ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + 32 * oldCap ≤ 2 ^ 64) :=
        ⟨by dsimp [flatBs]; rw [hflat_len]; exact Nat.mul_le_mul_left 32 hxs_le,
          hold_max, hold_nz, hold_lt63, hold_ok⟩
      have hsub_eq : 32 * (oldCap - xs.length) = 32 * oldCap - flatBs.length := by
        dsimp [flatBs]; rw [hflat_len]; omega
      rw [hsub_eq, show 32 * xs.length = flatBs.length from hflat_len.symm]
      sep_frame
    · intro pc'
      dsimp only [crateGrowOne32Align8PoolSpec, rawVecGrowOnePoolSpec]
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜pc' = rb.x30⌝ ∗
          ((∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ∃ₛ newPtr, RustRawVecAt ops.Block 32 selfPtr newCap newPtr flatBs maxReq ∗
              ops.Heap (ops.afterGrow b 32 oldCap newCap)) ∗
           ElemRestListOwn elemRest xs ws)) ?_
      refine pure_sepConj_elim_left fun hpc => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => ?_
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜CalleeSavedPreserved rb rb'⌝ ∗
          ((∃ₛ newPtr, RustRawVecAt ops.Block 32 selfPtr newCap newPtr flatBs maxReq ∗
            ops.Heap (ops.afterGrow b 32 oldCap newCap)) ∗
           (ElemRestListOwn elemRest xs ws ∗ regsOwn rb' ∗
            StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed)))) ?_
      refine pure_sepConj_elim_left fun hcs => ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun newPtr => ?_
      unfold RustRawVecAt
      rw [RustVecBufOwn.pos_eq hnew_pos]
      refine Entails.trans
        (by sep_perm : _ ⊢
          ⌜flatBs.length ≤ 32 * newCap ∧ 32 * newCap ≤ maxReq ∧ newPtr ≠ 0#64 ∧
            newPtr.toNat < 2 ^ 63 ∧
            (0 < newCap → newPtr.toNat % 16 = 0 ∧ newPtr.toNat + 32 * newCap ≤ USER_VA_LIMIT ∧
              newPtr.toNat + 32 * newCap ≤ 2 ^ 64)⌝ ∗
          ((ptsTo newPtr .full flatBs ∗ ElemRestListOwn elemRest xs ws) ∗
            (regsOwn rb' ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
              ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (selfPtr + 8#64) .full newPtr ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 flatBs.length) (32 * newCap - flatBs.length) ∗
              ops.Block newPtr (32 * newCap) ∗
              ops.Heap (ops.afterGrow b 32 oldCap newCap)))) ?_
      refine pure_sepConj_elim_left fun ⟨_, _, hnew_nz, hnew_lt63, hnew_ok⟩ => ?_
      obtain ⟨hnew_al16, hnew_va, hnew_bnd64⟩ := hnew_ok hnew_pos
      have hxs_le_new : xs.length ≤ newCap := by omega
      have hupd := RustElemArrayOwn.restore_bupd 32 8 elemOwn elemBytes elemRest wf hsize
        (by decide) hrest newPtr xs ws hws hall_ws hnew_nz (by omega)
        (by have := Nat.mul_le_mul_left 32 hxs_le_new; omega)
      refine Entails.trans (sepConj_mono_left _ hupd) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
      refine pure_sepConj_intro_left hpc ?_
      refine Entails.trans ?_ (sepExists_intro _ rb')
      refine pure_sepConj_intro_left hcs ?_
      refine Entails.trans
        (by sep_perm :
          RustElemArrayOwn 32 elemOwn newPtr xs ∗
            (regsOwn rb' ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
              ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (selfPtr + 8#64) .full newPtr ∗
              ptsToUninit (newPtr + BitVec.ofNat 64 flatBs.length) (32 * newCap - flatBs.length) ∗
              ops.Block newPtr (32 * newCap) ∗
              ops.Heap (ops.afterGrow b 32 oldCap newCap)) ⊢
          regsOwn rb' ∗ StackBelow rb.sp (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) ∗
            ((ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
              ptsToU64 (selfPtr + 8#64) .full newPtr ∗
              (RustElemArrayOwn 32 elemOwn newPtr xs ∗
                ptsToUninit (newPtr + BitVec.ofNat 64 flatBs.length) (32 * newCap - flatBs.length) ∗
                ops.Block newPtr (32 * newCap))) ∗
              ops.Heap (ops.afterGrow b 32 oldCap newCap))) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      rw [RustTypedVecBufOwn.pos_eq hnew_pos, show flatBs.length = 32 * xs.length from hflat_len,
          show 32 * newCap - 32 * xs.length = 32 * (newCap - xs.length) by omega]
      refine sepConj_mono_left _ (pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩
        (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hxs_le_new, hmax, hnew_nz, hnew_lt63, hnew_ok⟩ Entails.rfl))))
  · obtain rfl : oldCap = 0 := by omega
    unfold RustTypedVecBufOwn
    simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero]
    refine Reaches.mono_pre (by sep_perm : _ ⊢ ⌜xs = []⌝ ∗ _) ?_
    refine Reaches.pure_left fun hxs => ?_
    subst hxs
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜([] : List α).length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
          (False → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨_, _, hold_nz, hold_lt63, _⟩ => ?_
    have hcall := crate_grow_one_32_align8_atom_ok ops fgAtom goAtom hok hven_fg hven_go
      selfPtr oldPtr 0 [] b maxReq hops_ctx hcode_fg hcode_go
      rb (112 + Nat.max ops.allocStackNeed ops.reallocStackNeed) hsp (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
    · dsimp only [crateGrowOne32Align8PoolSpec, rawVecGrowOnePoolSpec]
      unfold RustRawVecAt
      rw [RustVecBufOwn.zero_eq]
      have hp1 : rb.x0 = selfPtr ∧ 32 * newCap ≤ maxReq ∧ 32 * newCap ≤ 2 ^ 62 ∧
          ops.CanGrow b 8 32 0 newCap := ⟨hx0, hmax, hreq62, hcan⟩
      have hp2 : selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 :=
        ⟨hself_nz, hself_al, hself_bnd⟩
      have hp3 : ([] : List (BitVec 8)).length ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧
          oldPtr.toNat < 2 ^ 63 ∧
          (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
            oldPtr.toNat + 0 ≤ 2 ^ 64) :=
        ⟨Nat.le_refl 0, Nat.zero_le maxReq, hold_nz, hold_lt63, fun h => absurd h (Nat.lt_irrefl 0)⟩
      have hp4 : ([] : List (BitVec 8)) = [] := rfl
      sep_frame
    · intro pc'
      dsimp only [crateGrowOne32Align8PoolSpec, rawVecGrowOnePoolSpec]
      refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine sepExists_elim fun newPtr => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      unfold RustRawVecAt
      have hnew_pos' : 0 < Pure.rawVecGrowOneCap 4 0 := hnew_pos
      rw [RustVecBufOwn.pos_eq hnew_pos']
      simp only [hnew_pos', ↓reduceIte, RustElemArrayOwn, List.length_nil, Nat.mul_zero,
        Nat.sub_zero, Nat.zero_le, true_and, ptsTo_nil, emp_sepConj, BitVec.add_zero]
      exact Entails.rfl

end VerifiedLibraries.RustStd

end
