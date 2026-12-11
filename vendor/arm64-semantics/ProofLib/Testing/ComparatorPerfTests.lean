/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.SymExec.BlockChunk
public meta import Lean

/-!
# Kernel-Export Sealing, `CodeWordTree`, & Compact Proof-Term Regression Tests

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Verifies positive and negative (`#guard_msgs`) behavior for:
  1. Kernel `opaqueInfo` (`#OPAQ`) sealing of `SepProp` connectives under private-scope export,
  2. Balanced `CodeWordTree` validation, relocation exclusion, and `O(log K)` `sym_steps` /
     `sym_chunk_steps` dispatch over multi-word `CodeAtom`s (`≥ 8` words),
  3. Flat `MachineRegs.congr_*` / `SimdRegs.congr_*` congruences, zero-`List` `sep_perm` balancing,
     and private `#THM` chunk lifting in `sym_chunk_steps`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.ComparatorPerf

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Kernel `opaqueInfo` Sealing Checks (Positive & Negative `#guard_msgs`) -/

private opaque sampleKernelSeal : { f : Nat → Nat // f = fun n => n + 1 } :=
  ⟨fun n => n + 1, rfl⟩

#guard_msgs in
run_meta do
  let privEnv := (← Lean.getEnv).setExporting false
  match privEnv.find? ``sampleKernelSeal with
  | some (.opaqueInfo _) => Pure.pure ()
  | _ => Lean.throwError "expected kernel opaqueInfo for private opaque seal"
  for nm in #[``AtomSep.emp, ``AtomSep.pure, ``AtomSep.sepConj, ``AtomSep.sepImp,
              ``AtomSep.ptsTo, ``AtomSep.codeAt, ``AtomSep.ExecAt, ``AtomSep.Reaches] do
    let some info := privEnv.find? nm
      | Lean.throwError "missing `{nm}`"
    if info.hasValue then
      Lean.throwError "expected `{nm}` body to be hidden from downstream modules"

/--
error: Type mismatch
  rfl
has type
  ?m.3 = ?m.3
but is expected to have type
  P ∗ Q = Q ∗ P

Note: The following definitions were not unfolded because their definition is not exposed:
  sepConj ↦ 6
-/
#guard_msgs in
example (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := rfl

/-! ## 2. `CodeWordTree` Validation, Relocation Exclusion, & Symbolic Execution -/

/-- Encodes `ADD X0, X0, #1` (`0x91000400#32`) in little-endian bytes. -/
@[expose] def addX0OneBytes : List (BitVec 8) := [0x00#8, 0x04#8, 0x00#8, 0x91#8]

/-- Encodes `NOP` (`0xd503201f#32`) in little-endian bytes. -/
@[expose] def nopBytes : List (BitVec 8) := [0x1f#8, 0x20#8, 0x03#8, 0xd5#8]

/-- Synthetic 10-word (`40`-byte) `CodeAtom` with 8 non-relocated `ADD X0, X0, #1` words
    (`[0..16)` and `[20..36)`), a `.call26` relocation at offset `16`, and trailing `NOP` at `36`. -/
@[expose] def widgetCodeAtom : CodeAtom :=
  { id := { unit := "widget.o", idx := 0 }
    debugName := "widget"
    align := 4
    bytes :=
      addX0OneBytes ++ addX0OneBytes ++ addX0OneBytes ++ addX0OneBytes ++
      nopBytes ++
      addX0OneBytes ++ addX0OneBytes ++ addX0OneBytes ++ addX0OneBytes ++
      nopBytes
    relocs := [{ offset := 16, kind := .call26, target := .sym "alpha_helper" false, addend := 0 }] }

/-- Valid balanced 10-word `CodeWordTree` for `widgetCodeAtom` (with `.leaf none` at index `4`). -/
@[expose] def widgetValidTree : CodeWordTree :=
  .branch 5
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32))
        (.branch 1 (.leaf (some 0x91000400#32)) (.leaf none))))
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32))
        (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0xd503201f#32)))))

theorem widgetValidTree_ok : widgetValidTree.Valid widgetCodeAtom 10 = true := rfl

theorem widgetValidTree_reloc_none : widgetValidTree.lookup 4 = none := rfl

theorem widgetValidTree_word_lookup (pl : LinkPlacement) :
    CodeAtomLoaded widgetCodeAtom pl ⊢ CodeWordAt widgetCodeAtom.id pl 28 0x91000400#32 :=
  CodeWordTree.codeWordAt_of_lookup widgetValidTree_ok

/-- Invalid tree claiming a non-relocated word at relocated index `4` (`offset = 16`) must be
    rejected by `CodeWordTree.Valid`. -/
@[expose] def widgetBogusRelocTree : CodeWordTree :=
  .branch 5
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32))
        (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0xd503201f#32)))))
    (.branch 2
      (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0x91000400#32)))
      (.branch 1 (.leaf (some 0x91000400#32))
        (.branch 1 (.leaf (some 0x91000400#32)) (.leaf (some 0xd503201f#32)))))

/--
error: Type mismatch
  Eq.refl true
has type
  true = true
but is expected to have type
  widgetBogusRelocTree.Valid widgetCodeAtom 10 = true
-/
#guard_msgs in
example : widgetBogusRelocTree.Valid widgetCodeAtom 10 = true := @Eq.refl Bool true

theorem widgetBogusRelocTree_rejected :
    widgetBogusRelocTree.Valid widgetCodeAtom 10 = false := rfl

/-- Execute 4 straight-line instructions (`[20..36)`) in the `≥ 8`-word `widgetCodeAtom` via
    `sym_chunk_steps` (exercising both automatic `CodeWordTree` synthesis and private `#THM` chunk
    extraction). -/
theorem widget_chunk_steps_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr widgetCodeAtom.id + 20#64)
      (CodeAtomLoaded widgetCodeAtom pl ∗ regsOwn rb ∗ R)
      (fun pc' => ⌜pc' = pl.atomAddr widgetCodeAtom.id + 36#64⌝ ∗
        (CodeAtomLoaded widgetCodeAtom pl ∗
          regsOwn { rb with x0 := rb.x0 + 4#64 } ∗ R)) := by
  sym_chunk_steps (chunk := 4) to 0x24
  exact Reaches.refl _ _ _

/-! ## 3. Flat Register Congruence & Zero-`List` `sep_perm` Checks -/

theorem machineRegs_flat_congr_check (rb : MachineRegs) (a b : BitVec 64)
    (ha : rb.x0 = a) (hb : rb.x1 = b) :
    { rb with x0 := rb.x0, x1 := rb.x1 } = { rb with x0 := a, x1 := b } :=
  MachineRegs.mk_congr
    rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
    rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15
    rb.x16 rb.x17 rb.x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
    rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr rb.simd
    a b rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7
    rb.x8 rb.x9 rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15
    rb.x16 rb.x17 rb.x18 rb.x19 rb.x20 rb.x21 rb.x22 rb.x23
    rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 rb.x30 rb.sp rb.pstate rb.fpsr rb.simd
    ha hb rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem direct_sep_tree_perm8 (P1 P2 P3 P4 P5 P6 P7 P8 : SepProp) :
    (P1 ∗ P2 ∗ P3 ∗ emp ∗ P4 ∗ P5 ∗ P6 ∗ P7 ∗ P8) ⊢
      ((P8 ∗ P3) ∗ (P1 ∗ (P6 ∗ P4)) ∗ (P2 ∗ P7 ∗ P5)) := by
  sep_perm

/--
info: 'AtomSep.Testing.ComparatorPerf.widget_chunk_steps_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms widget_chunk_steps_ok

end AtomSep.Testing.ComparatorPerf

end
