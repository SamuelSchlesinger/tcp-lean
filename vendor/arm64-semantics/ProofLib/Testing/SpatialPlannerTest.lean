/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.World
public import ProofLib.Core.ObjUnit
public import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus
import ProofLib.SymExec.Stepper

/-!
# Spatial-Carving & Multi-Chunk Coalescing Planner Tests (`ProofLib:Testing`)

Exercises the automatic `bv-smt --plan-spatial` fallbacks wired into `sep_frame`, `ptsTo_focus`,
and `sym_step` (`ProofLib.Sep.SpatialPlanner`), including reassociated offsets, shifted indices,
local pointer aliases, 3-chunk coalescing, `ptsToUninit` coalescing + mid-carving, negative
out-of-bounds rejection, and strict `[propext, Classical.choice, Quot.sound]` axiom hygiene.
-/

set_option autoImplicit false

public section SpatialPlannerTests

namespace AtomSep.SpatialPlannerTest

open AtomSep AtomSep.ObjLink Arm64.Obj

/-! ## 1. `sep_frame` Spatial Planner Tests -/

/-- Reassociated/subtracted stack offset: `sp - 48#64` carved inside `sp - 64#64`. -/
theorem sep_frame_reassociated_sub_offset (sp : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 64) :
    ptsTo (sp - 64#64) .full bs ⊢
      ptsTo (sp - 48#64) .full (AtomSep.Pure.readSlice bs 16 8) := by
  sep_frame

/-- Shifted index: `base + (i <<< 3)` carved inside `base` with symbolic bound `i.toNat * 8 + 8 ≤ bs.length`. -/
theorem sep_frame_shifted_index (base i : BitVec 64) (bs : List (BitVec 8))
    (hbnd : i.toNat * 8 + 8 ≤ bs.length) :
    ptsTo base .full bs ⊢
      ptsTo (base + (i <<< 3)) .full (AtomSep.Pure.readSlice bs (i.toNat * 8) 8) := by
  sep_frame

/-- Local pointer alias: `h : p = base + 32#64`, framing `ptsTo p .full ...` from `ptsTo base .full ...`. -/
theorem sep_frame_local_alias (base p : BitVec 64) (bs : List (BitVec 8))
    (hp : p = base + 32#64) (hlen : bs.length = 64) :
    ptsTo base .full bs ⊢
      ptsTo p .full (AtomSep.Pure.readSlice bs 32 16) := by
  sep_frame

/-- 3-chunk coalescing into an exact 24-byte target. -/
theorem sep_frame_coalesce_3_exact (base : BitVec 64)
    (b0 b1 b2 : List (BitVec 8))
    (h0 : b0.length = 8) (h1 : b1.length = 8) (_h2 : b2.length = 8) :
    (ptsTo base .full b0 ∗ ptsTo (base + 8#64) .full b1 ∗ ptsTo (base + 16#64) .full b2) ⊢
      ptsTo base .full (b0 ++ b1 ++ b2) := by
  sep_frame

/-- 3-chunk coalescing followed by a carved 12-byte mid-slice spanning all 3 chunks (`[6, 18)`). -/
theorem sep_frame_coalesce_3_carve_12 (base : BitVec 64)
    (b0 b1 b2 : List (BitVec 8))
    (h0 : b0.length = 8) (h1 : b1.length = 8) (h2 : b2.length = 8) :
    (ptsTo base .full b0 ∗ ptsTo (base + 8#64) .full b1 ∗ ptsTo (base + 16#64) .full b2) ⊢
      ptsTo (base + 6#64) .full (AtomSep.Pure.readSlice (b0 ++ b1 ++ b2) 6 12) := by
  sep_frame

/-- `ptsToUninit` 3-chunk coalescing + mid-carving spanning all 3 chunks (`[6, 18)`). -/
theorem sep_frame_uninit_coalesce_3_mid (base : BitVec 64) :
    (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) ⊢
      ptsToUninit (base + 6#64) 12 := by
  sep_frame

/-- Polarity-sound context encoding: equal-length `b0 ≠ b1`, negated conjunction
    `¬ (True ∧ p = 0#64)`, negated partial conjunction `¬ (P ∧ base = 0#64)` with
    `base = 0#64`, and top-level conjunction with opaque `Q` all keep `smt_context`
    satisfiable while framing valid chunks cleanly. -/
theorem sep_frame_polarity_sound_context (base p : BitVec 64)
    (b0 b1 b2 : List (BitVec 8)) (P Q : Prop)
    (h0 : b0.length = 8) (h1 : b1.length = 8) (h2 : Q ∧ b2.length = 8)
    (hp : p = base + 6#64)
    (_h_ne : b0 ≠ b1)
    (_h_neg : ¬ (True ∧ p = 0#64))
    (_hbase : base = 0#64)
    (_h_neg_opaque : ¬ (P ∧ base = 0#64)) :
    (ptsTo base .full b0 ∗ ptsTo (base + 8#64) .full b1 ∗ ptsTo (base + 16#64) .full b2) ⊢
      ptsTo p .full (AtomSep.Pure.readSlice (b0 ++ b1 ++ b2) 6 12) := by
  sep_frame

/-! ## 2. `ptsTo_focus` Spatial Planner Tests -/

/-- `ptsTo_focus` across a local pointer alias `h : p = base + 16#64`. -/
theorem ptsTo_focus_local_alias (base p : BitVec 64) (bs : List (BitVec 8))
    (hp : p = base + 16#64) (hlen : bs.length = 64) :
    ptsTo base .full bs ⊢ ptsTo p .full (AtomSep.Pure.readSlice bs 16 8) := by
  ptsTo_focus p 8
  sep_frame

/-- `ptsTo_focus` across a reassociated subtracted stack address (`sp - 56#64` inside `sp - 64#64`). -/
theorem ptsTo_focus_reassociated_sub (sp : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 64) :
    ptsTo (sp - 64#64) .full bs ⊢
      ptsTo (sp - 56#64) .full (AtomSep.Pure.readSlice bs 8 8) := by
  ptsTo_focus (sp - 56#64) 8
  sep_frame

/-! ## 3. `sym_step` Spatial Planner Tests (Shifted Index & 3-Chunk Coalescing) -/

def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

def loadRetId : AtomId := { unit := "spatial_test.o", idx := 1 }
@[expose] def loadRetAtom : CodeAtom :=
  { id := loadRetId
    align := 4
    bytes := wordsToBytes [
      0xf9400002#32, -- 0x00: ldr x2, [x0]
      0xd65f03c0#32  -- 0x04: ret
    ] }

def storeRetId : AtomId := { unit := "spatial_test.o", idx := 2 }
@[expose] def storeRetAtom : CodeAtom :=
  { id := storeRetId
    align := 4
    bytes := wordsToBytes [
      0xf9000002#32, -- 0x00: str x2, [x0]
      0xd65f03c0#32  -- 0x04: ret
    ] }

/-- `sym_step` load across a shifted-index pointer alias `rb0.x0 = base + (i <<< 3)`. -/
theorem sym_step_load_shifted_alias
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (base i : BitVec 64) (bs : List (BitVec 8))
    (hptr : rb0.x0 = base + (i <<< 3))
    (hbnd : i.toNat * 8 + 8 ≤ bs.length) :
    let ctx := CodeAtomLoaded loadRetAtom pl
    Reaches onExit (pl.atomAddr loadRetAtom.id)
      (ctx ∗ regsOwn rb0 ∗ ptsTo base .full bs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ ptsTo base .full bs) := by
  intro ctx
  sym_step
  sym_ret

/-- `sym_step` load across 3 adjacent 4-byte chunks (`rb0.x0 = base + 2#64`, reading `[2, 10)`). -/
theorem sym_step_load_3_chunks
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (base : BitVec 64)
    (b0 b1 b2 : List (BitVec 8))
    (h0 : b0.length = 4) (h1 : b1.length = 4) (h2 : b2.length = 4)
    (hptr : rb0.x0 = base + 2#64) :
    let ctx := CodeAtomLoaded loadRetAtom pl
    Reaches onExit (pl.atomAddr loadRetAtom.id)
      (ctx ∗ regsOwn rb0 ∗
        ptsTo base .full b0 ∗ ptsTo (base + 4#64) .full b1 ∗ ptsTo (base + 8#64) .full b2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ ptsTo base .full ((b0 ++ b1) ++ b2)) := by
  intro ctx
  sym_step
  sym_ret

set_option atomsep.stepper.symWriteSlice true in
/-- `sym_step` store across a shifted-index pointer alias `rb0.x0 = base + (i <<< 3)`
    (requires `atomsep.stepper.symWriteSlice = true` since the write offset is symbolic). -/
theorem sym_step_store_shifted_alias
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (base i : BitVec 64) (bs : List (BitVec 8))
    (hptr : rb0.x0 = base + (i <<< 3))
    (hbnd : i.toNat * 8 + 8 ≤ bs.length) :
    let ctx := CodeAtomLoaded storeRetAtom pl
    Reaches onExit (pl.atomAddr storeRetAtom.id)
      (ctx ∗ regsOwn rb0 ∗ ptsTo base .full bs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ ptsTo base .full
          (AtomSep.Pure.writeSlice bs (rb0.x0 - base).toNat (Arm64.leBytes64 rb0.x2))) := by
  intro ctx
  sym_step
  sym_ret

/-! ## 4. Negative Out-of-Bounds Rejection Test -/

-- Out-of-bounds target must be rejected cleanly by `ptsTo_focus` without producing an unsound proof.
/--
error: ptsTo_focus: could not find `ptsTo base _ _` matching address `p`
-/
#guard_msgs in
theorem ptsTo_focus_oob_rejected (base p : BitVec 64) (bs : List (BitVec 8))
    (hp : p = base + 60#64) (hlen : bs.length = 64) :
    ptsTo base .full bs ⊢ ptsTo p .full (AtomSep.Pure.readSlice bs 60 8) := by
  ptsTo_focus p 8
  sep_frame

-- Out-of-bounds target must still be rejected cleanly when equal-length `b0 ≠ b1`
-- and `¬ (P ∧ base = 0#64)` with `base = 0#64` are in the local context.
/--
error: ptsTo_focus: could not find `ptsTo base _ _` matching address `p`
-/
#guard_msgs in
theorem ptsTo_focus_oob_rejected_with_ne_and_neg_and
    (base p : BitVec 64) (bs b0 b1 : List (BitVec 8)) (P : Prop)
    (hp : p = base + 60#64) (hlen : bs.length = 64)
    (_h0 : b0.length = 8) (_h1 : b1.length = 8)
    (_h_ne : b0 ≠ b1)
    (_hbase : base = 0#64)
    (_h_neg_opaque : ¬ (P ∧ base = 0#64)) :
    ptsTo base .full bs ⊢ ptsTo p .full (AtomSep.Pure.readSlice bs 60 8) := by
  ptsTo_focus p 8
  sep_frame

/-! ## 4b. Bounded Heartbeats on Unprovable Multi-Chunk `List.replicate` Coalescing Plans -/

set_option maxHeartbeats 80000 in
/-- When the spatial planner returns a multi-chunk coalescing plan over `List.replicate` +
    `leBytes64` chunks whose byte equality cannot be discharged automatically, `sep_frame`
    must fail cleanly within its heartbeat cap without WHNF-unfolding large `List.replicate`
    terms. -/
theorem sep_frame_replicate_coalesce_fallback_bounded
    (base : BitVec 64)
    (_halign : base.toNat % 8 = 0)
    (_hbound : base.toNat + 336 ≤ 2 ^ 64) :
    (ptsTo base .full (List.replicate 192 0#8) ∗
     ptsTo (base + 192#64) .full (Arm64.leBytes64 (base + 216#64)) ∗
     ptsTo (base + 200#64) .full (List.replicate 16 0#8) ∗
     ptsTo (base + 216#64) .full (Arm64.leBytes64 0#64) ∗
     ptsTo (base + 224#64) .full (List.replicate 112 0#8)) ⊢
    (ptsTo base .full (List.replicate 192 0#8) ∗
     ptsTo (base + 200#64) .full (List.replicate 136 0#8)) := by
  sep_frame
  have h0 : Arm64.leBytes64 0#64 = List.replicate 8 0#8 := rfl
  have hrep : ∀ m n : Nat,
      List.replicate (m + n) (0#8) = List.replicate m 0#8 ++ List.replicate n 0#8 := fun m n => by
    induction m with
    | zero => simp only [Nat.zero_add, List.replicate_zero, List.nil_append]
    | succ k ih => simp only [Nat.succ_add, List.replicate_succ, List.cons_append, ih]
  have h1 : List.replicate 136 (0#8) =
      List.replicate 16 0#8 ++ (List.replicate 8 0#8 ++ List.replicate 112 0#8) := by
    rw [← hrep 8 112, ← hrep 16 120]
  have hrest : (ptsTo (base + 200#64) .full (List.replicate 16 0#8) ∗
      ptsTo (base + 216#64) .full (Arm64.leBytes64 0#64) ∗
      ptsTo (base + 224#64) .full (List.replicate 112 0#8)) =
      ptsTo (base + 200#64) .full (List.replicate 136 0#8) := by
    rw [h0, h1,
      ptsTo_append (by simp only [List.length_append, List.length_replicate]; decide),
      ptsTo_append (by simp only [List.length_replicate]; decide)]
    simp only [List.length_replicate, BitVec.add_assoc]
    rfl
  rw [← hrest]
  sep_cancel

/-! ## 5. Strict Zero-TCB Axiom Checks -/

/--
info: 'AtomSep.SpatialPlannerTest.sep_frame_reassociated_sub_offset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sep_frame_reassociated_sub_offset

/-- info: 'AtomSep.SpatialPlannerTest.sep_frame_shifted_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep_frame_shifted_index

/-- info: 'AtomSep.SpatialPlannerTest.sep_frame_local_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep_frame_local_alias

/-- info: 'AtomSep.SpatialPlannerTest.sep_frame_coalesce_3_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep_frame_coalesce_3_exact

/-- info: 'AtomSep.SpatialPlannerTest.sep_frame_coalesce_3_carve_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep_frame_coalesce_3_carve_12

/-- info: 'AtomSep.SpatialPlannerTest.sep_frame_uninit_coalesce_3_mid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sep_frame_uninit_coalesce_3_mid

/-- info: 'AtomSep.SpatialPlannerTest.ptsTo_focus_local_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ptsTo_focus_local_alias

/-- info: 'AtomSep.SpatialPlannerTest.sym_step_load_shifted_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sym_step_load_shifted_alias

/-- info: 'AtomSep.SpatialPlannerTest.sym_step_load_3_chunks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sym_step_load_3_chunks

/-- info: 'AtomSep.SpatialPlannerTest.sym_step_store_shifted_alias' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sym_step_store_shifted_alias

/--
info: 'AtomSep.SpatialPlannerTest.sep_frame_replicate_coalesce_fallback_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms sep_frame_replicate_coalesce_fallback_bounded

end AtomSep.SpatialPlannerTest

end SpatialPlannerTests
