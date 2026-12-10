/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import ProofLib.VDec.V2
import CaseStudies.Hashbrown.Generated.NewDecomp

/-!
# Machine Verification of `hashbrown_new` (`CaseStudies.Hashbrown.Proofs.New`)

Verifies `hashbrown_new()` (`x8 = mapPtr`): loads the 32-byte static empty-map template from
`hbNewTemplateDataAtom` (`{ ctrl = hbEmptyCtrlDataAtom, bucket_mask = 0, growth_left = 0, items = 0 }`)
via `adrp+add x9` (or linker-relaxed `nop+adr`), `ldp q0, q1, [x9]`, `stp q0, q1, [x8]`, `ret`,
establishing `U64MapOwn block mapPtr [] []` via VDec V2 (`ProofLib.VDec.V2` + `ProofLib.ABI.V2`
+ `ProofLib.IPM`).
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open CaseStudies.Hashbrown.Pure CaseStudies.Hashbrown.Generated.NewDecomp

/-! ## 1. ROData Template & Pure Invariants -/

private abbrev hbNewTemplateLo (pl : LinkPlacement) : List (BitVec 8) :=
  leBytes64 (pl.atomAddr hbEmptyCtrlDataAtom.id) ++ leBytes64 0#64

private abbrev hbNewTemplateHi : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 0#64

private theorem hbNewTemplate_realize_eq (pl : LinkPlacement) :
    realizeRODataBytes hbNewTemplateDataAtom pl =
      hbNewTemplateLo pl ++ hbNewTemplateHi := by
  have hraw :
      realizeRODataBytes hbNewTemplateDataAtom pl =
        leBytes64 (pl.resolveTarget (.atom hbEmptyCtrlDataAtom.id 0) 0) ++
          (leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64)) := rfl
  rw [hraw]
  have hz : BitVec.ofInt 64 0 = 0#64 := rfl
  simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hz, BitVec.add_zero,
    hbNewTemplateLo, hbNewTemplateHi, List.append_assoc]

private theorem hbNewTemplate_ptsTo_pair (pl : LinkPlacement) :
    RODataAtomLoaded hbNewTemplateDataAtom pl ⊢
      ptsTo (pl.atomAddr hbNewTemplateDataAtom.id) .discarded (hbNewTemplateLo pl) ∗
      ptsTo (pl.atomAddr hbNewTemplateDataAtom.id + 16#64) .discarded hbNewTemplateHi := by
  refine Entails.trans (roDataAtomLoaded_realizes_bytes hbNewTemplateDataAtom pl) ?_
  rw [hbNewTemplate_realize_eq pl, ptsTo_append (by simp [hbNewTemplateLo, hbNewTemplateHi])]
  have h16 : (hbNewTemplateLo pl).length = 16 := by simp [hbNewTemplateLo]
  rw [h16]
  exact Entails.rfl

private theorem hbEmptyCtrlDataAtom_ptsTo (pl : LinkPlacement) :
    RODataAtomLoaded hbEmptyCtrlDataAtom pl ⊢
      ptsTo (pl.atomAddr hbEmptyCtrlDataAtom.id) .discarded (List.replicate 8 TAG_EMPTY) := by
  have heq : hbEmptyCtrlDataAtom.bytes = List.replicate 8 TAG_EMPTY := rfl
  rw [← heq]
  exact roDataAtomLoaded_noRelocs (atom := hbEmptyCtrlDataAtom) (pl := pl)

private theorem swissTableInv_nil : SwissTableInv [] 0 0 :=
  Or.inl ⟨rfl, rfl, rfl⟩

private theorem refinesAssocMap_nil : RefinesAssocMap [] [] := by
  refine ⟨List.Pairwise.nil, rfl, fun k v => ⟨fun h => by simp [assocLookup] at h, ?_⟩⟩
  rintro ⟨idx, h⟩
  simp at h

private theorem ptsTo_pair64_split (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsTo addr .full (leBytes64 a) ∗ ptsTo (addr + 8#64) .full (leBytes64 b)) := by
  simpa using
    ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

/-! ## 2. V2 Call Spec & Machine Proofs (`hb_new_atom_ok` & `hb_new_ok`) -/

private abbrev hbNewCallSpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64) : CallSpec :=
  .sret0
    (pre := fun sret =>
      ⌜sret = mapPtr ∧ mapPtr ≠ 0#64 ∧
        mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
      ptsToUninit mapPtr 32)
    (post := fun _ => U64MapOwn block mapPtr [] [])

/-- Atom-level contract for `hbNewAtom` (`hashbrown_new`). -/
theorem hb_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbNewAtom.id) ctx (hbNewSpec block mapPtr) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noCallRelocs hbNewAtom hbNewMachCFG hbNewHints hbNewIR
    (hbNewCallSpec block mapPtr) hcode hbNew_decompiled ?_
    (hchkSpec := by dsimp only [hbNewCallSpec, CallSpec.sret0]; decide)
  dsimp only [hbNewCallSpec]
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hx8, hmap_ne, hmap_al, hmap_bnd⟩
  subst a0
  iDestruct (Entails.trans htmpl (hbNewTemplate_ptsTo_pair pl)) as [#htmplLo #htmplHi]
  iDestruct (Entails.trans hempty (hbEmptyCtrlDataAtom_ptsTo pl)) as #hemptyCtrl
  wp_steps
  simp only [hbNewMachCFG, List.getElem?_cons_zero, BitVec.add_zero]
  rw [show lanon_b95e6117cdb27b44b433125271dada84_1AtomId = hbNewTemplateDataAtom.id from rfl]
  iDestruct (ptsToUninit_add (addr := mapPtr) (m := 16) (n := 16) (by decide)) as [hu0 hu1]
  wp_steps
  wp_ret
  have hrtLo : leBytes128 (word128OfBytesLE (hbNewTemplateLo pl) 0) = hbNewTemplateLo pl := by
    have hlenLo : (hbNewTemplateLo pl).length = 16 := by simp [hbNewTemplateLo]
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
      List.take_of_length_le (by omega)]
  have hrtHi : leBytes128 (word128OfBytesLE hbNewTemplateHi 0) = hbNewTemplateHi := by decide
  rw [hrtLo, hrtHi]
  iDestruct (ptsTo_pair64_split mapPtr (pl.atomAddr hbEmptyCtrlDataAtom.id) 0#64) as [hctrl hmask]
  iDestruct (ptsTo_pair64_split (mapPtr + 16#64) 0#64 0#64) as [hgl hitems]
  have ha24 : (mapPtr + 16#64) + 8#64 = mapPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha24]
  unfold U64MapOwn rawMapHdrOwn ptsToU64 TableBackingOwn
  iExists
    { ctrl := pl.atomAddr hbEmptyCtrlDataAtom.id
      bucketMask := 0#64
      growthLeft := 0#64
      items := 0#64 }
  simp only [List.isEmpty_nil, ↓reduceIte, true_and]
  iSplit
  · exact ⟨hmap_ne, hmap_al, hmap_bnd, swissTableInv_nil, refinesAssocMap_nil⟩
  · iSplitL [hctrl hmask hgl hitems]
    · iFrame!
    · iSplit
      · exact ⟨hpl.empty_ctrl_nonnull, hpl.empty_ctrl_align, hpl.empty_ctrl_bound⟩
      · iFrame!

/-- Symbol-level contract for `hashbrown_new` matching `HashbrownMapOps.new_ok`. -/
@[fn_spec "hashbrown_new"]
theorem hb_new_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbNewAtom pl)
    (htmpl : ctx ⊢ RODataAtomLoaded hbNewTemplateDataAtom pl)
    (hempty : ctx ⊢ RODataAtomLoaded hbEmptyCtrlDataAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_new") ctx (hbNewSpec block mapPtr) := by
  rw [hpl.sym_hb_new]
  exact hb_new_atom_ok block mapPtr hpl hcode htmpl hempty

end CaseStudies.Hashbrown

end
