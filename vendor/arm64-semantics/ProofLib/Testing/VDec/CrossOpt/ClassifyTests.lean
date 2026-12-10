/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
public import ProofLib.Testing.VDec.CrossOpt.ClassifyO1
public import ProofLib.Testing.VDec.CrossOpt.ClassifyO3
import ProofLib.Sep.Tactics

/-!
# Cross-Optimization Pure Equivalence: Acyclic Tail-Duplication (`clang -O1` vs `clang -O3`)

Proves exact behavioral equivalence between `clang -O1` (26 insns, diamond merge) and `clang -O3`
(31 insns, tail-duplicated with backward branch) on `widget_classify` purely in Lean via
`VDec.Extract` (`--emit-pure`), transferring one shared `AtomSep.AbiSpec` (`widgetClassifySpec`) to
both compiled binaries without any CFG-simulation adapter.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private theorem condHolds_eq_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .EQ (subPState a b) = (a == b) := by
  simp [Arm64.ConditionHolds, subPState_z]

private theorem condHolds_ne_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .NE (subPState a b) = !(a == b) := by
  simp [Arm64.ConditionHolds, subPState_z]

private theorem condHolds_cc_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .CC (subPState a b) = decide (a < b) := by
  simp only [Arm64.ConditionHolds, subPState_c]
  by_cases h : a < b
  · have hnot : ¬ (b ≤ a) := BitVec.not_le.mpr h
    simp [h, hnot]
  · have hle : b ≤ a := BitVec.not_lt.mp h
    simp [h, hle]

private theorem condHolds_hi_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .HI (subPState a b) = decide (b < a) := by
  simp only [Arm64.ConditionHolds, subPState_c, subPState_z]
  by_cases h : b < a
  · have hle : b ≤ a := BitVec.le_of_lt h
    have hne : a ≠ b := fun heq => by subst heq; exact BitVec.lt_irrefl a h
    simp [h, hle, beq_false_of_ne hne]
  · have hle : a ≤ b := BitVec.not_lt.mp h
    by_cases heq : a = b
    · subst heq; simp
    · have hnot : ¬ (b ≤ a) := fun hba => heq (BitVec.le_antisymm hle hba)
      simp [h, hnot]

private theorem condHolds_ls_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .LS (subPState a b) = decide (a ≤ b) := by
  have hls : Arm64.ConditionHolds .LS (subPState a b) =
      !(Arm64.ConditionHolds .HI (subPState a b)) := by
    simp [Arm64.ConditionHolds]
  rw [hls, condHolds_hi_subPState]
  by_cases h : a ≤ b
  · have hnot : ¬ (b < a) := BitVec.not_lt.mpr h
    simp [h, hnot]
  · have hlt : b < a := BitVec.not_le.mp h
    simp [h, hlt]

/-! ### Pure Cross-Opt Equivalence & Shared `AbiSpec` Transfer (`widget_classify`) -/

private theorem widgetClassify_tail_eq_ne (r : BitVec 64) :
    widget_classify_o1PureBlk7 r =
      (if Arm64.ConditionHolds .NE (subPState (r &&& 0x3#64) 0x2#64) then
        widget_classify_o3PureBlk3 (r &&& 0x3#64) r
      else
        widget_classify_o3PureBlk11 r) := by
  dsimp only [widget_classify_o1PureBlk7, widget_classify_o1PureBlk8, widget_classify_o1PureBlk9,
    widget_classify_o1PureBlk10, widget_classify_o1PureBlk11,
    widget_classify_o3PureBlk3, widget_classify_o3PureBlk4, widget_classify_o3PureBlk5,
    widget_classify_o3PureBlk11]
  simp only [condHolds_eq_subPState, condHolds_ne_subPState]
  cases (r &&& 0x3#64) == 0x2#64 <;> rfl

/-- Pure Lean cross-optimization equivalence between Clang `-O1` (diamond merge) and Clang `-O3`
    (tail-duplicated backward-branch CFG) for `widget_classify` (zero CFG simulation). -/
theorem widgetClassify_o1_eq_o3 (x0 x1 x2 : BitVec 64) :
    widget_classify_o1Pure x0 x1 x2 = widget_classify_o3Pure x0 x1 x2 := by
  have h58 : ∀ a b c, widget_classify_o1PureBlk5 a b c = widget_classify_o3PureBlk8 a b c :=
    fun a b c => widgetClassify_tail_eq_ne ((a ^^^ b) + (c >>> 2))
  have h610 : ∀ a b, widget_classify_o1PureBlk6 a b = widget_classify_o3PureBlk10 a b :=
    fun a b => widgetClassify_tail_eq_ne ((b + (a + (a <<< 2))) + 0x11#64)
  have h47 : ∀ a b c, widget_classify_o1PureBlk4 a b c = widget_classify_o3PureBlk7 a b c := by
    intro a b c
    dsimp only [widget_classify_o1PureBlk4, widget_classify_o3PureBlk7]
    split
    · exact h610 b c
    · exact h58 b c a
  have h36 : ∀ a b c, widget_classify_o1PureBlk3 a b c = widget_classify_o3PureBlk6 a b c := by
    intro a b c
    dsimp only [widget_classify_o1PureBlk3, widget_classify_o3PureBlk6]
    split
    · exact h610 b a
    · exact h47 c b a
  dsimp only [widget_classify_o1Pure, widget_classify_o3Pure,
    widget_classify_o1PureBlk0, widget_classify_o3PureBlk0]
  split
  · exact h36 x0 x1 x2
  · dsimp only [widget_classify_o1PureBlk1, widget_classify_o3PureBlk1]
    split
    · exact h36 x0 x1 x2
    · rfl

/-- Closed-form pure functional specification of `widget_classify`. -/
@[expose] def widgetClassifyModel (x y z : BitVec 64) : BitVec 64 :=
  let r : BitVec 64 :=
    if x < 100#64 && y < 200#64 then
      (x * 3#64 + y) ^^^ z
    else if x < 500#64 || z == 0#64 then
      (x + y * 5#64) + 17#64
    else
      (x ^^^ y) + (z >>> 2)
  if (r &&& 3#64) == 1#64 then
    r + 11#64
  else if (r &&& 3#64) == 2#64 then
    r + 29#64
  else
    r

private theorem widgetClassify_o1_eq_model (x y z : BitVec 64) :
    widget_classify_o1Pure x y z = widgetClassifyModel x y z := by
  have htail : ∀ r : BitVec 64,
      widget_classify_o1PureBlk7 r =
        (if (r &&& 3#64) == 1#64 then r + 11#64
         else if (r &&& 3#64) == 2#64 then r + 29#64
         else r) := by
    intro r
    dsimp only [widget_classify_o1PureBlk7, widget_classify_o1PureBlk8, widget_classify_o1PureBlk9,
      widget_classify_o1PureBlk10, widget_classify_o1PureBlk11]
    rw [condHolds_eq_subPState, condHolds_ne_subPState]
    by_cases h1 : r &&& 3#64 = 1#64
    · have h12 : (1#64 == 2#64) = false := rfl
      simp [h1, h12]
    · by_cases h2 : r &&& 3#64 = 2#64
      · simp [h2]
      · simp [beq_false_of_ne h1, beq_false_of_ne h2]
  have hmul3 : x + (x <<< 1) = x * 3#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft]
    omega
  have hmul5 : y + (y <<< 2) = y * 5#64 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft]
    omega
  have hx99 : decide (0x63#64 < x) = !(decide (x < 100#64)) := by
    by_cases h : x < 100#64
    · have hnot : ¬ (0x63#64 < x) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hnot]
    · have hgt : 0x63#64 < x := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hgt]
  have hy199 : decide (0xc7#64 < y) = !(decide (y < 200#64)) := by
    by_cases h : y < 200#64
    · have hnot : ¬ (0xc7#64 < y) := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hnot]
    · have hgt : 0xc7#64 < y := by
        simp only [BitVec.lt_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hgt]
  have hblk3 :
      widget_classify_o1PureBlk3 x y z =
        (let r := if x < 500#64 || z == 0#64 then (x + y * 5#64) + 17#64 else (x ^^^ y) + (z >>> 2)
         if (r &&& 3#64) == 1#64 then r + 11#64
         else if (r &&& 3#64) == 2#64 then r + 29#64
         else r) := by
    dsimp only [widget_classify_o1PureBlk3, widget_classify_o1PureBlk4,
      widget_classify_o1PureBlk5, widget_classify_o1PureBlk6]
    rw [condHolds_cc_subPState]
    by_cases hx500 : x < 500#64
    · simp only [hx500, decide_true, ↓reduceIte, Bool.true_or]
      rw [htail, hmul5]
    · simp only [hx500, decide_false, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      cases hz : z == 0#64
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [htail, BitVec.xor_comm]
      · simp only [↓reduceIte]
        rw [htail, hmul5]
  dsimp only [widget_classify_o1Pure, widget_classify_o1PureBlk0, widget_classify_o1PureBlk1,
    widget_classify_o1PureBlk2, widgetClassifyModel]
  rw [condHolds_hi_subPState, condHolds_hi_subPState, hx99, hy199]
  by_cases hx100 : x < 100#64
  · simp only [hx100, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    by_cases hy200 : y < 200#64
    · simp only [hy200, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [htail, hmul3]
    · simp only [hy200, decide_false, Bool.not_false, ↓reduceIte]
      exact hblk3
  · simp only [hx100, decide_false, Bool.not_false, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
    exact hblk3

/-- Shared `AbiSpec` satisfied by BOTH the Clang `-O1` and Clang `-O3` binaries of `widget_classify`. -/
@[expose] def widgetClassifySpec : AbiSpec :=
  pureRegAbiSpec 0 (fun _ => True) (fun rb => widgetClassifyModel rb.x0 rb.x1 rb.x2)

/-- Clang `-O1` `widget_classify` satisfies `widgetClassifySpec`. -/
theorem widget_classify_o1_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_classify_o1Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_classify_o1Atom.id) ctx widgetClassifySpec :=
  liftFnAtom_extractPure_reg_sound
    widget_classify_o1Atom widget_classify_o1MachCFG widget_classify_o1Hints
    widget_classify_o1IR { fn := widget_classify_o1IR, maxFuel := 12 } 3
    (fun _ => True) (fun rb => widgetClassifyModel rb.x0 rb.x1 rb.x2)
    hctx widget_classify_o1_decompiled widget_classify_o1_all64 rfl rfl rfl
    widget_classify_o1_extractPure {}
    (fun rb _ => by
      have heq := widget_classify_o1Pure_eq
        (symAddrOfSigs pl widget_classify_o1MachCFG.symSigs) [] rb.x0 rb.x1 rb.x2
      rw [widgetClassify_o1_eq_model] at heq
      exact heq)

/-- Clang `-O3` `widget_classify` satisfies the EXACT SAME `widgetClassifySpec`, transferred via
    `widgetClassify_o1_eq_o3`. -/
theorem widget_classify_o3_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded widget_classify_o3Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_classify_o3Atom.id) ctx widgetClassifySpec :=
  liftFnAtom_extractPure_reg_sound
    widget_classify_o3Atom widget_classify_o3MachCFG widget_classify_o3Hints
    widget_classify_o3IR { fn := widget_classify_o3IR, maxFuel := 12 } 3
    (fun _ => True) (fun rb => widgetClassifyModel rb.x0 rb.x1 rb.x2)
    hctx widget_classify_o3_decompiled widget_classify_o3_all64 rfl rfl rfl
    widget_classify_o3_extractPure {}
    (fun rb _ => by
      have heq := widget_classify_o3Pure_eq
        (symAddrOfSigs pl widget_classify_o3MachCFG.symSigs) [] rb.x0 rb.x1 rb.x2
      rw [← widgetClassify_o1_eq_o3, widgetClassify_o1_eq_model] at heq
      exact heq)


/-! ## Strict Axiom Pinning -/

/-- info: 'VDec.Testing.CrossOpt.widget_classify_o1_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_classify_o1_abi_ok

/-- info: 'VDec.Testing.CrossOpt.widget_classify_o3_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_classify_o3_abi_ok

end VDec.Testing.CrossOpt
