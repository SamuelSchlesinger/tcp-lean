/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for Sub-Atom Range Stepping, `slice_atom_bytes%`, AdvSIMD Stepping, `sym_stack_free` Degradation, & `stopAllowed` Loops

Covers positive theorems and negative (`#guard_msgs`) regression checks for:
1. Excused-stop & non-terminating loop rules (`SepNoStop`, `Reaches.stop_diverge_loop_here`),
   including rejection of `SepNoStop (stopAllowed onStop)`.
2. AdvSIMD `EvalPure` + `SimdEval` + `sym_steps` stepping across `XTN`, `SHRN`, `USRA`, `SSHR`,
   `SQDMULH`, and `BIT`.
3. `sym_stack_free` auto-degradation across partial stack writes, `ptsToUninit addr 0`,
   `AtomSep.Pure.writeSlice`, local `bupd` hypotheses (`P ⊢ |==> ptsToUninit addr len`), and
   `@[expose]` saved-register frame bundles, plus rejection of incomplete frames.
4. `slice_atom_bytes%` compile-time byte slicing over `abbrev` `CodeAtom`, `ObjDataAtom`, and
   `List (BitVec 8)` definitions, plus fail-closed out-of-bounds rejection.
5. Range-local `[startOff, endOff)` sub-atom ownership and stepping (`CodeAtomRangeLoaded`)
   without full `CodeAtomLoaded`, plus fail-closed out-of-range rejection.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.SubAtomSimdStackStop

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.Rust

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. `SepNoStop` & `Reaches.stop_diverge_loop_*` -/

-- `SepNoStop` synthesizes across composite separation-logic assertions including
-- `CodeAtomRangeLoaded`, `PtsToArray`, and `RustSliceOwn`.
theorem checkSepNoStopComposite
    (atom : CodeAtom) (pl : LinkPlacement) (rb : MachineRegs)
    (sp arrPtr slicePtr sliceLen : BitVec 64) (xs : List (BitVec 64)) (bs : List (BitVec 8)) :
    SepNoStop
      (regsOwn rb ∗
       StackBelow sp 64 ∗
       CodeAtomRangeLoaded atom pl 0 8 ∗
       PtsToArray arrPtr .full 8 leBytes64 xs ∗
       RustSliceOwn .discarded slicePtr sliceLen bs) :=
  inferInstance

-- Negative test: `stopAllowed onStop` must NEVER synthesize `SepNoStop`.
/-- error: failed to synthesize instance of type class
  SepNoStop (stopAllowed onStop)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command. -/
#guard_msgs in
theorem rejectSepNoStopOnStopAllowed (onStop : State → Prop) :
    SepNoStop (stopAllowed onStop) :=
  inferInstance

@[expose] def widgetSpinAtom : CodeAtom :=
  { id := { unit := "widget_spin.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd503201f#32, -- 0x00: nop
      0x17ffffff#32  -- 0x04: b #-4 (jumps back to 0x00)
    ]
    relocs := [] }

/-- Positive test: a 2-instruction spin loop (`0x00: nop; 0x04: b -4`) discharges any `Reaches`
    goal when `stopAllowed` excuses states whose reachable trace stays `.Running`. -/
theorem test_stop_diverge_loop_here
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (post : BitVec 64 → SepProp) :
    let pc0 := pl.atomAddr widgetSpinAtom.id
    let onStop : State → Prop := fun u =>
      ∀ sf, Steps Program.pureMem u sf → sf.status = .Running
    Reaches onExit pc0
      (stopAllowed onStop ∗ (CodeAtomLoaded widgetSpinAtom pl ∗ regsOwn rb0))
      post := by
  intro pc0 onStop
  let Inv : Nat → SepProp := fun _ => CodeAtomLoaded widgetSpinAtom pl ∗ regsOwn rb0
  refine Reaches.stop_diverge_loop_here
    (pc_hdr := pc0) (pc_mid := fun _ => pc0 + 4#64)
    (Inv := Inv) (Mid := Inv) post ?_ ?_ ?_ ?_ ?_
  · exact Reaches.refl _ _ _
  · intro _
    dsimp only [Inv, pc0]
    sym_step
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
    rw [hrb]
    sep_frame
  · intro _
    dsimp only [Inv, pc0]
    sym_branch
    have h0 : pl.atomAddr widgetSpinAtom.id + 0#64 = pl.atomAddr widgetSpinAtom.id :=
      BitVec.add_zero _
    rw [h0]
    apply Reaches.mono_pre _ (Reaches.refl_post _ _ _)
    have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
    rw [hrb]
    sep_frame
  · intro _
    dsimp only [pc0]
    intro hEq
    have h4 : (4#64 : BitVec 64) = 0#64 := by bv_omega
    revert h4; decide
  · intro _ _ _ hdiv
    exact hdiv

/-! ## 2. AdvSIMD `EvalPure` + `SimdEval` + `Stepper` Whitelist -/

@[expose] def widgetSimdAtom : CodeAtom :=
  { id := { unit := "widget_simd.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x0e212820#32, -- 0x00: xtn     v0.8b, v1.8h
      0x0f0c8422#32, -- 0x04: shrn    v2.8b, v1.8h, #4
      0x6f381483#32, -- 0x08: usra    v3.4s, v4.4s, #8
      0x4f3d0485#32, -- 0x0c: sshr    v5.4s, v4.4s, #3
      0x4e67b426#32, -- 0x10: sqdmulh v6.8h, v1.8h, v7.8h
      0x6ea61c40#32, -- 0x14: bit     v0.16b, v2.16b, v6.16b
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [] }

theorem test_simd_whitelist_sym_steps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetSimdAtom.id)
      (CodeAtomLoaded widgetSimdAtom pl)
      { stackNeed := 0
        pre := fun _ => emp
        post := fun rb0 rb' =>
          let v0a := Pure.simdXtn8 rb0.simd.v1
          let v2a := Pure.simdShrn8 rb0.simd.v1 4
          let v3a := Pure.simdUsra32 rb0.simd.v3 rb0.simd.v4 8
          let v5a := Pure.simdSshr32 rb0.simd.v4 3
          let v6a := Pure.simdSqdmulh16 rb0.simd.v1 rb0.simd.v7
          ⌜rb'.simd.v2 = v2a ∧
           rb'.simd.v3 = v3a ∧
           rb'.simd.v5 = v5a ∧
           rb'.simd.v6 = v6a ∧
           rb'.simd.v0 = ((v2a &&& v6a) ||| (v0a &&& ~~~v6a))⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _
  dsimp only
  sym_open_inv
  sym_steps 6
  sym_ret
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk,
    decide_true, Bool.true_and]
  cases (Pure.simdXtn8 rb0.simd.v1).getLsbD k <;>
    cases (Pure.simdShrn8 rb0.simd.v1 4).getLsbD k <;>
    cases (Pure.simdSqdmulh16 rb0.simd.v1 rb0.simd.v7).getLsbD k <;> rfl

/-! ## 3. `sym_stack_free` Partial-Write, `writeSlice`, `bupd`, & `@[expose]` Degradation -/

@[expose] def widgetStack48Atom : CodeAtom :=
  { id := { unit := "widget_stack48.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd100c3ff#32, -- 0x00: sub sp, sp, #48
      0xf90003e0#32, -- 0x04: str x0, [sp]
      0x9100c3ff#32, -- 0x08: add sp, sp, #48
      0xd65f03c0#32  -- 0x0c: ret
    ]
    relocs := [] }

/-- Positive test (a): partial stack write (`ptsToU64` + `ptsToUninit` + zero-byte `ptsToUninit`)
    auto-degrades cleanly in `sym_stack_free`. -/
theorem test_sym_stack_free_partial_and_zero_uninit
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr widgetStack48Atom.id)
      (CodeAtomLoaded widgetStack48Atom pl)
      { stackNeed := 48
        pre := fun _ => emp
        post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 48
  rw [← emp_sepConj (CodeAtomLoaded widgetStack48Atom pl),
      ← ptsToUninit_zero (rb0.sp - 48#64 + 48#64)]
  sym_steps 3
  sym_stack_free
  sym_ret

@[expose] def widgetStack32NoopAtom : CodeAtom :=
  { id := { unit := "widget_stack32.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd10083ff#32, -- 0x00: sub sp, sp, #32
      0x910083ff#32, -- 0x04: add sp, sp, #32
      0xd65f03c0#32  -- 0x08: ret
    ]
    relocs := [] }

/-- Positive test (b): `AtomSep.Pure.writeSlice` byte-length inference + local `bupd` degradation
    (`hScratch : Scratch ⊢ |==> ptsToUninit ((rb0.sp - 32#64) + 16#64) 16`) inside `sym_stack_free`. -/
theorem test_sym_stack_free_writeSlice_and_bupd
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : 32 ≤ rb0.sp.toNat)
    (bs : List (BitVec 8)) (hbs : bs.length = 16) (v : BitVec 64)
    (Scratch : SepProp)
    (hScratch : Scratch ⊢ |==> ptsToUninit ((rb0.sp - 32#64) + 16#64) 16) :
    Reaches onExit (pl.atomAddr widgetStack32NoopAtom.id + 4#64)
      (CodeAtomLoaded widgetStack32NoopAtom pl ∗
       regsOwn { rb0 with sp := rb0.sp - 32#64 } ∗
       ptsTo (rb0.sp - 32#64) .full (AtomSep.Pure.writeSlice bs 4 (leBytes64 v)) ∗
       Scratch ∗
       StackBelow (rb0.sp - 32#64) 0)
      (fun pc => ⌜pc = rb0.x30⌝ ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32) := by
  sym_step
  sym_stack_free
  sym_step
  apply Reaches.conseq Entails.rfl (fun pc => ?_) (Reaches.refl _ _ _)
  by_cases hpc : pc = rb0.x30
  · subst hpc
    have hrb : ({ rb0 with sp := rb0.sp } : MachineRegs) = rb0 := rfl
    rw [hrb]
    sep_frame
  · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

@[expose] def WidgetSavedPair (fp : BitVec 64) (a b : BitVec 64) : SepProp :=
  ptsToU64 fp .full a ∗ ptsToU64 (fp + 8#64) .full b

/-- Positive test (c): `@[expose]` saved-register frame bundle unfolds automatically in
    `sym_stack_free`. -/
theorem test_sym_stack_free_exposed_bundle
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : 16 ≤ rb0.sp.toNat) (a b : BitVec 64) :
    Reaches onExit (pl.atomAddr widgetStack32NoopAtom.id + 8#64)
      (CodeAtomLoaded widgetStack32NoopAtom pl ∗
       regsOwn rb0 ∗
       WidgetSavedPair (rb0.sp - 16#64) a b ∗
       StackBelow (rb0.sp - 16#64) 0)
      (fun pc => ⌜pc = rb0.x30⌝ ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16) := by
  sym_stack_free
  sym_step
  apply Reaches.conseq Entails.rfl (fun pc => ?_) (Reaches.refl _ _ _)
  by_cases hpc : pc = rb0.x30
  · subst hpc; sep_frame
  · exact pure_sepConj_elim_left (fun h => False.elim (hpc h))

-- Negative test: `sym_stack_free` rejects an incomplete stack frame (16 of 32 bytes present).
/-- error: sym_stack_free: collected 16 of 32 bytes for stack frame at `rb0.sp - 32#64` -/
#guard_msgs in
theorem reject_sym_stack_free_incomplete
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (hsp : 32 ≤ rb0.sp.toNat) (a b : BitVec 64) :
    Reaches onExit (pl.atomAddr widgetStack32NoopAtom.id + 8#64)
      (CodeAtomLoaded widgetStack32NoopAtom pl ∗
       regsOwn rb0 ∗
       WidgetSavedPair (rb0.sp - 32#64) a b ∗
       StackBelow (rb0.sp - 32#64) 0)
      (fun pc => ⌜pc = rb0.x30⌝ ∗ regsOwn rb0 ∗ StackBelow rb0.sp 32) := by
  sym_stack_free

/-! ## 4. `slice_atom_bytes%` Compile-Time Byte Slicing -/

abbrev widgetRawBytes : List (BitVec 8) :=
  [0x10#8, 0x12#8, BitVec.ofNat 8 0x34, BitVec.ofFin ⟨0x56, by omega⟩, 0x78#8]

abbrev widgetAbbrevCodeAtom : CodeAtom :=
  { id := { unit := "widget_slice.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [0x11223344#32, 0x55667788#32, 0x99aabbcc#32]
    relocs := [] }

abbrev widgetAbbrevDataAtom : ObjDataAtom :=
  { id := { unit := "widget_slice.o", idx := 1 }
    kind := .rodata
    align := 1
    size := 5
    bytes := [0xaa#8, 0xbb#8, 0xcc#8, 0xdd#8, 0xee#8]
    relocs := [] }

theorem test_slice_atom_bytes_list :
    (slice_atom_bytes% widgetRawBytes 1 3) = [0x12#8, 0x34#8, 0x56#8] := rfl

theorem test_slice_atom_bytes_code_atom :
    (slice_atom_bytes% widgetAbbrevCodeAtom 4 4) = [0x88#8, 0x77#8, 0x66#8, 0x55#8] := rfl

theorem test_slice_atom_bytes_data_atom :
    (slice_atom_bytes% widgetAbbrevDataAtom 2 2) = [0xcc#8, 0xdd#8] := rfl

/-- error: slice_atom_bytes%: requested byte range [3, 6) exceeds source byte length 5 -/
#guard_msgs in
def rejectSliceAtomBytesOutOfBounds : List (BitVec 8) :=
  slice_atom_bytes% widgetAbbrevDataAtom 3 3

/-! ## 5. `CodeAtomRangeLoaded` Range-Local `[startOff, endOff)` Sub-Atom Stepping -/

@[expose] def widgetMegaAtom : CodeAtom :=
  { id := { unit := "widget_mega.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x00000000#32, -- 0x00: udf #0 (unverified prefix outside [0x08, 0x28))
      0x00000000#32, -- 0x04: udf #0 (unverified prefix outside [0x08, 0x28))
      0xd10043ff#32, -- 0x08: sub sp, sp, #16
      0xf90003fe#32, -- 0x0c: str x30, [sp]
      0x94000000#32, -- 0x10: bl  widget_helper
      0xb4000040#32, -- 0x14: cbz x0, +8 (-> 0x1c)
      0xd2800540#32, -- 0x18: mov x0, #42
      0xf94003fe#32, -- 0x1c: ldr x30, [sp]
      0x910043ff#32, -- 0x20: add sp, sp, #16
      0xd65f03c0#32, -- 0x24: ret
      0x00000000#32  -- 0x28: udf #0 (unverified suffix outside [0x08, 0x28))
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "widget_helper" false, addend := 0 }
    ] }

@[expose] def widgetHelperSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb0 rb' => ⌜rb'.x0 = rb0.x0⌝

/-- Positive test: `CodeAtomRangeLoaded widgetMegaAtom pl 0x08 0x28` (WITHOUT `CodeAtomLoaded`!)
    supports `sym_steps`, `sym_call`, `sym_branch`, `sym_stack_free`, and `sym_ret` inside `[0x08, 0x28)`. -/
theorem test_code_atom_range_loaded_stepping
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hcallee : AbiCallOk onExit (pl.callTarget widgetMegaAtom.id 0x10 (.sym "widget_helper" false))
      calleeCtx widgetHelperSpec) :
    AbiCallOk onExit (pl.atomAddr widgetMegaAtom.id + 0x08#64)
      (CodeAtomRangeLoaded widgetMegaAtom pl 0x08 0x28 ∗ calleeCtx)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb0 rb' =>
          ⌜rb'.x0 = (if rb0.x0 = 0#64 then 0#64 else 42#64)⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_open_inv
  sym_stack_alloc 16
  sym_steps 2
  sym_call hcallee
  sym_branch hbr
  · -- Taken (`rb_ret.x0 = 0`) -> 0x1c
    sym_steps 2
    sym_stack_free
    sym_ret
    all_goals
      simp only [beq_iff_eq] at hbr
      first | exact hbr | exact hpure.symm.trans hbr | simp [← hpure, hbr]
  · -- Not taken (`rb_ret.x0 ≠ 0`) -> 0x18
    sym_steps 3
    sym_stack_free
    sym_ret
    simp only [beq_eq_false_iff_ne] at hbr
    rw [← hpure]
    exact hbr

-- Negative test: `sym_step` outside `[0x08, 0x28)` (at offset `0x00`) fails closed when only
-- `CodeAtomRangeLoaded widgetMegaAtom pl 0x08 0x28` is owned.
/-- error: sym_step: offset 0 (need [0, 4)) is outside loaded range [8, 40) for atom `widgetMegaAtom.id` -/
#guard_msgs in
theorem reject_code_atom_range_loaded_out_of_bounds
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (post : BitVec 64 → SepProp) :
    Reaches onExit (pl.atomAddr widgetMegaAtom.id)
      (CodeAtomRangeLoaded widgetMegaAtom pl 0x08 0x28 ∗ regsOwn rb0)
      post := by
  sym_step

end AtomSep.Testing.SubAtomSimdStackStop
