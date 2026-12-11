/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Testing.StructPackCrossModFixtures
meta import Lean

/-!
# Core Ergonomics & Static-Carve Masking Regression Tests

- **Layer / Role**: Untrusted regression test suite (`ProofLib.Testing`).
- **Purpose & Coverage**:
  1. Cross-module `@[abi_struct_pack]` and `#abi_struct_pack` `@[simp]` lemmas, `@[irreducible]`
     status, and negative `#guard_msgs` validation diagnostics.
  2. Bounded residual auto-closing via `sep_frame!`, `sym_ret!`, and
     `atomsep.sep.autoCloseResiduals`, backwards-compatible default `sep_frame` behavior, and
     heartbeat-capped non-explosion on mismatched open recursive byte lists.
  3. Basic-update elimination and framing via `sym_bupd`, `Reaches.bupd_in_pre`, and
     `ExecAt.bupd_in_pre`, including positive and negative `#guard_msgs` tests.
  4. Placement rebinding (`rebindPlSym`, `rebindPlAtom1`, `codeAtomLoaded_rebindSym`) and
     dead-symbol masking (`maskDeadSyms` congruences across code, rodata, rwdata, bss, and GOT).
  5. Relocation-free sub-atom slicing via `CodeAtomLoaded.sliceRange_noReloc` and
     `CodeAtomLoaded.sliceSubAtom_noReloc`.
  6. Loop link-register invariants (`AbiLoopPreserved`) and `atomsep.symexec.lintX30` warning and
     zero-false-positive checks.
  7. End-to-end `elab_static_carve ... masking [...]` positive synthesis (`*Pl`, `*Pl_masked_zero`,
     `*_carve_static`, `extract_loaded_ctx`, `extract_writable_init`) and negative `#guard_msgs`
     checks for live code relocations, live GOT slots, and non-reducible symbol constants.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.CoreAndCarve

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process
open AtomSep.Pure
open AtomSep.Testing.StructPackFixtures

/-! ## Section 1: Cross-Module `@[abi_struct_pack]` & `#abi_struct_pack` -/

section StructPackTests

-- 1a. Curried all-width packer (`packWidgetCurried`, 16 bytes)
theorem test_packWidgetCurried_length (w64 : BitVec 64) (w32 : BitVec 32)
    (w16 : BitVec 16) (b : BitVec 8) :
    (packWidgetCurried w64 w32 w16 b).length = 16 := by simp

theorem test_packWidgetCurried_readSlices (w64 : BitVec 64) (w32 : BitVec 32)
    (w16 : BitVec 16) (b : BitVec 8) :
    readSlice (packWidgetCurried w64 w32 w16 b) 0 8 = Arm64.leBytes64 w64 ∧
    readSlice (packWidgetCurried w64 w32 w16 b) 8 4 = Arm64.leBytes32 w32 ∧
    readSlice (packWidgetCurried w64 w32 w16 b) 12 2 = Arm64.leBytes16 w16 ∧
    readSlice (packWidgetCurried w64 w32 w16 b) 14 1 = [b] ∧
    readSlice (packWidgetCurried w64 w32 w16 b) 15 1 = List.replicate 1 0#8 := by
  simp

theorem test_packWidgetCurried_writeSlices (w64 w64' : BitVec 64) (w32 w32' : BitVec 32)
    (w16 w16' : BitVec 16) (b b' : BitVec 8) :
    writeSlice (packWidgetCurried w64 w32 w16 b) 0 (Arm64.leBytes64 w64') =
      packWidgetCurried w64' w32 w16 b ∧
    writeSlice (packWidgetCurried w64 w32 w16 b) 8 (Arm64.leBytes32 w32') =
      packWidgetCurried w64 w32' w16 b ∧
    writeSlice (packWidgetCurried w64 w32 w16 b) 12 (Arm64.leBytes16 w16') =
      packWidgetCurried w64 w32 w16' b ∧
    writeSlice (packWidgetCurried w64 w32 w16 b) 14 [b'] =
      packWidgetCurried w64 w32 w16 b' := by
  simp

-- 1b. Structure packer (`packWidgetHdr`, 16 bytes)
theorem test_packWidgetHdr_length (h : WidgetHdr) :
    (packWidgetHdr h).length = 16 := by simp

theorem test_packWidgetHdr_readSlices (h : WidgetHdr) :
    readSlice (packWidgetHdr h) 0 4 = Arm64.leBytes32 h.tag ∧
    readSlice (packWidgetHdr h) 4 2 = Arm64.leBytes16 h.flags ∧
    readSlice (packWidgetHdr h) 6 1 = [h.kind] ∧
    readSlice (packWidgetHdr h) 7 1 = List.replicate 1 0#8 ∧
    readSlice (packWidgetHdr h) 8 8 = Arm64.leBytes64 h.addr := by
  simp

theorem test_packWidgetHdr_writeSlices (h : WidgetHdr) (tag' : BitVec 32)
    (flags' : BitVec 16) (kind' : BitVec 8) (addr' : BitVec 64) :
    writeSlice (packWidgetHdr h) 0 (Arm64.leBytes32 tag') =
      packWidgetHdr { h with tag := tag' } ∧
    writeSlice (packWidgetHdr h) 4 (Arm64.leBytes16 flags') =
      packWidgetHdr { h with flags := flags' } ∧
    writeSlice (packWidgetHdr h) 6 [kind'] =
      packWidgetHdr { h with kind := kind' } ∧
    writeSlice (packWidgetHdr h) 8 (Arm64.leBytes64 addr') =
      packWidgetHdr { h with addr := addr' } := by
  simp

-- 1c. Inherited `extends` structure packer (`packWidgetExtHdr`, 32 bytes)
theorem test_packWidgetExtHdr_length (e : WidgetExtHdr) :
    (packWidgetExtHdr e).length = 32 := by simp

theorem test_packWidgetExtHdr_readSlices (e : WidgetExtHdr) :
    readSlice (packWidgetExtHdr e) 0 4 = Arm64.leBytes32 e.tag ∧
    readSlice (packWidgetExtHdr e) 4 2 = Arm64.leBytes16 e.flags ∧
    readSlice (packWidgetExtHdr e) 6 1 = [e.kind] ∧
    readSlice (packWidgetExtHdr e) 7 1 = List.replicate 1 0#8 ∧
    readSlice (packWidgetExtHdr e) 8 8 = Arm64.leBytes64 e.addr ∧
    readSlice (packWidgetExtHdr e) 16 8 = Arm64.leBytes64 e.seq ∧
    readSlice (packWidgetExtHdr e) 24 4 = Arm64.leBytes32 e.aux ∧
    readSlice (packWidgetExtHdr e) 28 4 = List.replicate 4 0#8 := by
  simp

theorem test_packWidgetExtHdr_writeSlices (e : WidgetExtHdr) (tag' aux' : BitVec 32)
    (flags' : BitVec 16) (kind' : BitVec 8) (addr' seq' : BitVec 64) :
    writeSlice (packWidgetExtHdr e) 0 (Arm64.leBytes32 tag') =
      packWidgetExtHdr { e with tag := tag' } ∧
    writeSlice (packWidgetExtHdr e) 4 (Arm64.leBytes16 flags') =
      packWidgetExtHdr { e with flags := flags' } ∧
    writeSlice (packWidgetExtHdr e) 6 [kind'] =
      packWidgetExtHdr { e with kind := kind' } ∧
    writeSlice (packWidgetExtHdr e) 8 (Arm64.leBytes64 addr') =
      packWidgetExtHdr { e with addr := addr' } ∧
    writeSlice (packWidgetExtHdr e) 16 (Arm64.leBytes64 seq') =
      packWidgetExtHdr { e with seq := seq' } ∧
    writeSlice (packWidgetExtHdr e) 24 (Arm64.leBytes32 aux') =
      packWidgetExtHdr { e with aux := aux' } := by
  simp

-- 1d. Nested packer calling `packWidgetHdr` (`packWidgetNested`, 40 bytes)
theorem test_packWidgetNested_length (h : WidgetHdr) (payload : BitVec 64)
    (digest : BitVec 128) :
    (packWidgetNested h payload digest).length = 40 := by simp

theorem test_packWidgetNested_readSlices (h : WidgetHdr) (payload : BitVec 64)
    (digest : BitVec 128) :
    readSlice (packWidgetNested h payload digest) 0 16 = packWidgetHdr h ∧
    readSlice (packWidgetNested h payload digest) 16 8 = Arm64.leBytes64 payload ∧
    readSlice (packWidgetNested h payload digest) 24 16 = Arm64.leBytes128 digest := by
  simp

theorem test_packWidgetNested_writeSlices (h h' : WidgetHdr) (payload payload' : BitVec 64)
    (digest digest' : BitVec 128) :
    writeSlice (packWidgetNested h payload digest) 0 (packWidgetHdr h') =
      packWidgetNested h' payload digest ∧
    writeSlice (packWidgetNested h payload digest) 16 (Arm64.leBytes64 payload') =
      packWidgetNested h payload' digest ∧
    writeSlice (packWidgetNested h payload digest) 24 (Arm64.leBytes128 digest') =
      packWidgetNested h payload digest' := by
  simp

-- 1e. Post-hoc `#abi_struct_pack` fixture (`packWidgetPostHoc`, 24 bytes)
theorem test_packWidgetPostHoc_length (id : BitVec 32) (val : BitVec 64) (mode : BitVec 8) :
    (packWidgetPostHoc id val mode).length = 24 := by simp

theorem test_packWidgetPostHoc_readSlices (id : BitVec 32) (val : BitVec 64) (mode : BitVec 8) :
    readSlice (packWidgetPostHoc id val mode) 0 4 = Arm64.leBytes32 id ∧
    readSlice (packWidgetPostHoc id val mode) 4 4 = List.replicate 4 0#8 ∧
    readSlice (packWidgetPostHoc id val mode) 8 8 = Arm64.leBytes64 val ∧
    readSlice (packWidgetPostHoc id val mode) 16 1 = [mode] ∧
    readSlice (packWidgetPostHoc id val mode) 17 7 = List.replicate 7 0#8 := by
  simp

theorem test_packWidgetPostHoc_writeSlices (id id' : BitVec 32) (val val' : BitVec 64)
    (mode mode' : BitVec 8) :
    writeSlice (packWidgetPostHoc id val mode) 0 (Arm64.leBytes32 id') =
      packWidgetPostHoc id' val mode ∧
    writeSlice (packWidgetPostHoc id val mode) 8 (Arm64.leBytes64 val') =
      packWidgetPostHoc id val' mode ∧
    writeSlice (packWidgetPostHoc id val mode) 16 [mode'] =
      packWidgetPostHoc id val mode' := by
  simp

-- 1f. Cross-module irreducibility verification for all five fixtures
#guard_msgs in
run_meta do
  for nm in #[``packWidgetCurried, ``packWidgetHdr, ``packWidgetExtHdr,
              ``packWidgetNested, ``packWidgetPostHoc] do
    let status ← Lean.getReducibilityStatus nm
    unless status == .irreducible do
      Lean.throwError "expected `{nm}` to be `@[irreducible]` across modules, got {repr status}"

-- 1g. Negative `#guard_msgs` validation tests
/--
error: `@[abi_struct_pack]` on `_private.ProofLib.Testing.CoreAndCarveTests.0.AtomSep.Testing.CoreAndCarve.badPackReturnType`: return type must be `List (BitVec 8)`, got:
  Nat
-/
#guard_msgs in
@[abi_struct_pack]
private def badPackReturnType (x : BitVec 64) : Nat := x.toNat

/--
error: `@[abi_struct_pack]` on `_private.ProofLib.Testing.CoreAndCarveTests.0.AtomSep.Testing.CoreAndCarve.badPackUnknownChunk`: chunk has unknown static byte length:
  xs
Hint: use fixed-width encoders (`Arm64.leBytes16`/`32`/`64`/`128`, `Arm64.Obj.bytesOfWordLE`, `Arm64.Obj.bytesLE n`, `[b]`, `List.replicate k v`), a nested `@[abi_struct_pack]` packer, a `@[simp]` lemma proving `(<chunk>).length = <lit>`, or an explicit length hypothesis.
-/
#guard_msgs in
@[abi_struct_pack]
private def badPackUnknownChunk (xs : List (BitVec 8)) : List (BitVec 8) :=
  Arm64.leBytes64 0#64 ++ xs

private theorem badPackTheoremTarget : True := trivial

/--
error: `@[abi_struct_pack]`: `_private.ProofLib.Testing.CoreAndCarveTests.0.AtomSep.Testing.CoreAndCarve.badPackTheoremTarget` is not a `def` returning `List (BitVec 8)` (definitions without an accessible body require `@[expose]` if imported from another module)
-/
#guard_msgs in
private #abi_struct_pack badPackTheoremTarget

/-- error: `@[abi_struct_pack]` must have global visibility (omit `local` / `scoped`) -/
#guard_msgs in
@[local abi_struct_pack]
private def badPackLocalAttr (x : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes64 x

private def dupPackWidget (x : BitVec 64) : List (BitVec 8) :=
  Arm64.leBytes64 x

private #abi_struct_pack dupPackWidget

/--
error: `@[abi_struct_pack]` / `#abi_struct_pack`: `AtomSep.Testing.CoreAndCarve.dupPackWidget_length` is already declared (was `@[abi_struct_pack]` already applied to `_private.ProofLib.Testing.CoreAndCarveTests.0.AtomSep.Testing.CoreAndCarve.dupPackWidget`?)
-/
#guard_msgs in
private #abi_struct_pack dupPackWidget

end StructPackTests

/-! ## Section 2: `sep_frame!`, `sym_ret!`, & `atomsep.sep.autoCloseResiduals` -/

section SepFrameBangTests

def widgetSlotPred (_addr : BitVec 64) (_bs : List (BitVec 8)) (_n : Nat) : SepProp :=
  emp

-- 2a. Shifted `BitVec` address arithmetic
theorem test_sep_frame_bang_shifted_bv (base idx v : BitVec 64) (P : SepProp) :
    (P ∗ ptsToU64 (base + (idx <<< 2) + 4#64) .full v) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗ P) := by
  sep_frame!

-- 2b. Stage-2 `BitVec` equality hypothesis in context
theorem test_sep_frame_bang_bv_hyp (base addr idx v : BitVec 64) (P : SepProp)
    (haddr : addr = base + (idx <<< 2)) :
    (P ∗ ptsToU64 (addr + 4#64) .full v) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗ P) := by
  sep_frame!

-- 2c. `readSlice` / `writeSlice` byte-slice equalities (`ptsTo` ↔ `ptsToU64` and `ptsTo` ↔ `ptsTo`)
theorem test_sep_frame_bang_readSlice_writeSlice_u64 (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (v : BitVec 64) (P : SepProp) (h : off + 8 ≤ bs.length) :
    (P ∗ ptsTo base .full (readSlice (writeSlice bs off (Arm64.leBytes64 v)) off 8)) ⊢
      (ptsToU64 base .full v ∗ P) := by
  sep_frame!

theorem test_sep_frame_bang_writeSlice_append (base w0 w1 w1' : BitVec 64) (P : SepProp) :
    (P ∗ ptsTo base .full
      (writeSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 (Arm64.leBytes64 w1'))) ⊢
      (ptsTo base .full (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1') ∗ P) := by
  sep_frame!

-- 2d. Pass C.5 same-head user predicate congruence across `BitVec` + `readSlice` + `Nat`
theorem test_sep_frame_bang_user_pred_congr (base idx w0 w1 : BitVec 64) (n : Nat) (P : SepProp) :
    (P ∗ widgetSlotPred (base + (idx <<< 3))
      (readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 8) (n + 2)) ⊢
      (widgetSlotPred (base + BitVec.ofNat 64 (idx.toNat * 8))
        (Arm64.leBytes64 w1) (2 + n) ∗ P) := by
  sep_frame!

-- 2e. Option-enabled `set_option atomsep.sep.autoCloseResiduals true in sep_frame`
set_option atomsep.sep.autoCloseResiduals true in
theorem test_sep_frame_option_autoClose (base idx w0 w1 : BitVec 64) (n : Nat) (P : SepProp) :
    (P ∗ ptsToU64 (base + (idx <<< 2) + 4#64) .full w0 ∗
      widgetSlotPred (base + (idx <<< 3))
        (readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 8) (n + 1)) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full w0 ∗
        widgetSlotPred (base + BitVec.ofNat 64 (idx.toNat * 8))
          (Arm64.leBytes64 w1) (1 + n) ∗ P) := by
  sep_frame

-- 2f. `sym_ret!` closing shifted-`BitVec` and `readSlice` postcondition atoms directly
@[expose] def retOnlyAtom : CodeAtom where
  id := { unit := "ret_only_widget.o", idx := 0 }
  debugName := "widget_ret_only"
  align := 4
  bytes := Arm64.leBytes32 0xd65f03c0#32
  relocs := []

theorem test_sym_ret_bang_closes_residuals (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (base idx dst v w : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (hoff : off + 8 ≤ bs.length) :
    AbiCallOk onExit (pl.atomAddr retOnlyAtom.id)
      (CodeAtomLoaded retOnlyAtom pl)
      { stackNeed := 0
        pre := fun _ =>
          ptsToU64 (base + (idx <<< 2) + 4#64) .full v ∗
          ptsTo dst .full (readSlice (writeSlice bs off (Arm64.leBytes64 w)) off 8)
        post := fun _ _ =>
          ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗
          ptsToU64 dst .full w } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only
  sym_ret!

-- 2g. Backwards-compatibility check: default `sep_frame` leaves shifted-`BitVec` and
--     same-head user-predicate residuals open for explicit manual discharge
theorem test_sep_frame_default_leaves_shifted_bv_open (base idx v : BitVec 64) (P : SepProp) :
    (P ∗ ptsToU64 (base + (idx <<< 2) + 4#64) .full v) ⊢
      (ptsToU64 (base + BitVec.ofNat 64 (idx.toNat * 4 + 4)) .full v ∗ P) := by
  sep_frame
  have haddr : base + (idx <<< 2) + 4#64 = base + BitVec.ofNat 64 (idx.toNat * 4 + 4) := by
    bv_omega
  rw [haddr]
  exact Entails.rfl

theorem test_sep_frame_default_leaves_user_pred_open (base idx w0 w1 : BitVec 64)
    (n : Nat) (P : SepProp) :
    (P ∗ widgetSlotPred (base + (idx <<< 3))
      (readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 8) (n + 2)) ⊢
      (widgetSlotPred (base + BitVec.ofNat 64 (idx.toNat * 8))
        (Arm64.leBytes64 w1) (2 + n) ∗ P) := by
  sep_frame
  have haddr : base + (idx <<< 3) = base + BitVec.ofNat 64 (idx.toNat * 8) := by bv_omega
  have hbytes : readSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 8 =
      Arm64.leBytes64 w1 := by
    rw [readSlice_append_right (by simp), leBytes64_length, Nat.sub_self,
      readSlice_zero_exact (leBytes64_length w1)]
  have hnat : n + 2 = 2 + n := by omega
  rw [haddr, hbytes, hnat]
  exact Entails.rfl

-- 2h. Heartbeat-guarded negative check: mismatched open recursive `List` fails cleanly
private def repeatAlphaBytes : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => 0x41#8 :: repeatAlphaBytes n

set_option maxHeartbeats 60000 in
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
private example (base : BitVec 64) (n : Nat) (bs1 bs2 : List (BitVec 8)) (P : SepProp) :
    (P ∗ ptsTo base .full (readSlice (bs1 ++ repeatAlphaBytes n) 0 8)) ⊢
      (ptsTo base .full (readSlice (bs2 ++ repeatAlphaBytes n) 0 8) ∗ P) := by
  sep_frame!

end SepFrameBangTests

/-! ## Section 3: `sym_bupd`, `Reaches.bupd_in_pre`, & `ExecAt.bupd_in_pre` -/

section SymBupdTests

-- 3a. Direct `Reaches.bupd_in_pre` and `ExecAt.bupd_in_pre` combinator checks
theorem test_reaches_bupd_in_pre_direct (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (Pre A B : SepProp) (post : BitVec 64 → SepProp)
    (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (Pre ∗ B) post) :
    Reaches onExit pc (Pre ∗ A) post :=
  Reaches.bupd_in_pre Entails.rfl hupd hcont

theorem test_execAt_bupd_in_pre_direct (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (Pre A B : SepProp) (hupd : A ⊢ |==> B) (hcont : (Pre ∗ B) ⊢ ExecAt onExit pc) :
    (Pre ∗ A) ⊢ ExecAt onExit pc :=
  ExecAt.bupd_in_pre Entails.rfl hupd hcont

-- 3b. Bare `sym_bupd` on `Reaches`, `P ⊢ ExecAt`, `P ⊢ |==> Q`, nested `|==>`, `as [...]`, `as ⟨...⟩`
theorem test_sym_bupd_bare_reaches_as_angle (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A R : SepProp) (B : BitVec 64 → SepProp)
    (hcont : ∀ x : BitVec 64, x ≠ 0#64 → x < 16#64 →
      Reaches onExit pc (B x ∗ A ∗ R) (fun _ => emp)) :
    Reaches onExit pc
      ((|==> A) ∗ R ∗ (|==> (∃ₛ x : BitVec 64, ⌜x ≠ 0#64 ∧ x < 16#64⌝ ∗ B x)))
      (fun _ => emp) := by
  sym_bupd as ⟨x, hne, hlt⟩
  exact Reaches.mono_pre (by sep_perm) (hcont x hne hlt)

theorem test_sym_bupd_bare_reaches_as_brackets (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (R : SepProp) (B : BitVec 64 → SepProp)
    (hcont : ∀ x : BitVec 64, x ≠ 0#64 → Reaches onExit pc (B x ∗ R) (fun _ => emp)) :
    Reaches onExit pc ((|==> (∃ₛ x : BitVec 64, ⌜x ≠ 0#64⌝ ∗ B x)) ∗ R) (fun _ => emp) := by
  sym_bupd as [x, hne]
  exact hcont x hne

theorem test_sym_bupd_bare_execAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (A R : SepProp) (hexec : (A ∗ R) ⊢ ExecAt onExit pc) :
    ((|==> A) ∗ R) ⊢ ExecAt onExit pc := by
  sym_bupd
  exact hexec

theorem test_sym_bupd_bare_entails_nested (A B R : SepProp) :
    ((|==> A) ∗ R ∗ (|==> (|==> B))) ⊢ |==> (B ∗ A ∗ R) := by
  sym_bupd
  sep_frame

-- 3c. `sym_bupd h` and `sym_bupd [h1, h2]` (`ptsTo_persist`, `ptsTo_uninit_of_full`,
--     `ghostExclNat_alloc`, `ghostExclNat_update`, and sub-slice `ptsTo` carving)
theorem test_sym_bupd_persist_and_uninit_list (onExit : ProcessOutcome → Prop)
    (pc a b : BitVec 64) (bs1 bs2 : List (BitVec 8)) (R : SepProp)
    (hcont : Reaches onExit pc
      (ptsTo a .discarded bs1 ∗ ptsToUninit b bs2.length ∗ R) (fun _ => emp)) :
    Reaches onExit pc (ptsTo a .full bs1 ∗ R ∗ ptsTo b .full bs2) (fun _ => emp) := by
  sym_bupd [ptsTo_persist a .full bs1, ptsTo_uninit_of_full b bs2]
  exact Reaches.mono_pre (by sep_perm) hcont

theorem test_sym_bupd_ghost_alloc_and_update (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (R : SepProp)
    (hcont : ∀ (γ1 γ2 : GName),
      Reaches onExit pc (ghostExclNat γ1 10 ∗ ghostExclNat γ2 2 ∗ R) (fun _ => emp)) :
    Reaches onExit pc R (fun _ => emp) := by
  sym_bupd [ghostExclNat_alloc 1, ghostExclNat_alloc 2] as ⟨γ1, γ2⟩
  sym_bupd (ghostExclNat_update γ1 _ 10)
  exact Reaches.mono_pre (by sep_perm) (hcont γ1 γ2)

theorem test_sym_bupd_subslice_ptsTo_carving (base : BitVec 64) (bs : List (BitVec 8))
    (R : SepProp) (hlen : 16 ≤ bs.length) :
    (ptsTo base .full bs ∗ R) ⊢
      |==> (ptsToUninit (base + 8#64) (bs.drop 8).length ∗ ptsTo base .full (bs.take 8) ∗ R) := by
  sym_bupd (ptsTo_uninit_of_full (base + 8#64) (bs.drop 8))
  sep_frame

-- 3d. Negative `#guard_msgs` tests for `sym_bupd`
/-- error: sym_bupd: no `|==> _` atom found in precondition; pass an update lemma via `sym_bupd h` -/
#guard_msgs (substring := true) in
private example (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (A : SepProp) :
    Reaches onExit pc A (fun _ => emp) := by
  sym_bupd

/-- error: sym_bupd: expected `Reaches`, `P ⊢ ExecAt ...`, or `P ⊢ |==> Q` goal -/
#guard_msgs (substring := true) in
private example (A B : SepProp) : (|==> A) ⊢ B := by
  sym_bupd

/-- error: sym_bupd: could not match update precondition -/
#guard_msgs (substring := true) in
private example (onExit : ProcessOutcome → Prop) (pc a : BitVec 64) (R : SepProp)
    (hupd : ptsToU64 a .full 0#64 ⊢ |==> ptsToU64 a .full 1#64) :
    Reaches onExit pc R (fun _ => emp) := by
  sym_bupd hupd

end SymBupdTests

/-! ## Section 4: `rebindPlSym`, `rebindPlAtom1`, `codeAtomLoaded_rebindSym`, & `maskDeadSyms` -/

section RebindAndMaskTests

@[expose] def callerWidgetAtom : CodeAtom where
  id := { unit := "caller_widget.o", idx := 1 }
  debugName := "widget_caller"
  align := 4
  bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32
  relocs := [{ offset := 0, kind := .call26, target := .sym "widget_helper" false, addend := 0 }]

@[expose] def canonWidgetAtom : CodeAtom where
  id := { unit := "canon_widget.o", idx := 0 }
  debugName := "widget_canon"
  align := 4
  bytes := Arm64.leBytes32 0x94000000#32 ++ Arm64.leBytes32 0xd65f03c0#32
  relocs := [{ offset := 0, kind := .call26, target := .sym "widget_helper" false, addend := 0 }]

theorem test_codeAtomLoaded_rebindSym (pl : LinkPlacement) :
    CodeAtomLoaded callerWidgetAtom pl ⊢
      CodeAtomLoaded canonWidgetAtom (rebindPlSym pl callerWidgetAtom.id canonWidgetAtom.id) :=
  codeAtomLoaded_rebindSym

theorem test_rebindPlSym_and_rebindPlAtom1_simp (pl : LinkPlacement)
    (cId kId calId kcalId otherId : AtomId) (s : String) (t : TargetRef) (off : Nat)
    (hne1 : otherId ≠ kId) (hne2 : kcalId ≠ kId) (hne3 : otherId ≠ kcalId) :
    (rebindPlSym pl cId kId).atomAddr kId = pl.atomAddr cId ∧
    (rebindPlSym pl cId kId).atomAddr otherId = pl.atomAddr otherId ∧
    (rebindPlSym pl cId kId).symAddr s = pl.symAddr s ∧
    (rebindPlSym pl cId kId).veneerAt kId off = pl.veneerAt cId off ∧
    (rebindPlAtom1 pl cId kId calId kcalId).atomAddr kId = pl.atomAddr cId ∧
    (rebindPlAtom1 pl cId kId calId kcalId).atomAddr kcalId = pl.atomAddr calId ∧
    (rebindPlAtom1 pl cId kId calId kcalId).atomAddr otherId = pl.atomAddr otherId ∧
    (rebindPlAtom1 pl cId kId calId kcalId).symAddr s = pl.symAddr s ∧
    (rebindPlAtom1 pl cId kId calId kcalId).gotSlot t = pl.gotSlot t ∧
    (rebindPlAtom1 pl cId kId calId kcalId).veneerAt kId off = pl.veneerAt cId off := by
  simp [hne1, hne2, hne3]

@[expose] def maskTestRoAtom : ObjDataAtom where
  id := { unit := "mask_widget.o", idx := 1 }
  debugName := "widget_ro"
  kind := .rodata
  align := 8
  size := 8
  bytes := Arm64.leBytes64 0x1122334455667788#64
  relocs := []

@[expose] def maskTestRwAtom : ObjDataAtom where
  id := { unit := "mask_widget.o", idx := 2 }
  debugName := "widget_rw"
  kind := .writableData
  align := 8
  size := 8
  bytes := Arm64.leBytes64 42#64
  relocs := []

@[expose] def maskTestBssAtom : ObjDataAtom where
  id := { unit := "mask_widget.o", idx := 3 }
  debugName := "widget_bss"
  kind := .bss
  align := 8
  size := 8
  bytes := []
  relocs := []

theorem test_maskDeadSyms_congruences (pl : LinkPlacement) :
    CodeAtomLoaded callerWidgetAtom pl =
      CodeAtomLoaded callerWidgetAtom (maskDeadSyms pl ["dead_alpha", "dead_beta"]) ∧
    RODataAtomLoaded maskTestRoAtom pl =
      RODataAtomLoaded maskTestRoAtom (maskDeadSyms pl ["dead_alpha", "dead_beta"]) ∧
    RWDataAtomInit maskTestRwAtom pl =
      RWDataAtomInit maskTestRwAtom (maskDeadSyms pl ["dead_alpha", "dead_beta"]) ∧
    BssDataAtomInit maskTestBssAtom pl =
      BssDataAtomInit maskTestBssAtom (maskDeadSyms pl ["dead_alpha", "dead_beta"]) ∧
    GotSlotFrozen pl (.sym "widget_helper" false) =
      GotSlotFrozen (maskDeadSyms pl ["dead_alpha", "dead_beta"]) (.sym "widget_helper" false) :=
  ⟨codeAtomLoaded_maskDeadSyms,
   roDataAtomLoaded_maskDeadSyms,
   rwDataAtomInit_maskDeadSyms,
   bssDataAtomInit_maskDeadSyms,
   gotSlotFrozen_maskDeadSyms⟩

end RebindAndMaskTests

/-! ## Section 5: `CodeAtomLoaded.sliceRange_noReloc` & `CodeAtomLoaded.sliceSubAtom_noReloc` -/

section SubAtomSliceTests

@[expose] def sliceParentAtom : CodeAtom where
  id := { unit := "slice_parent.o", idx := 0 }
  debugName := "widget_parent"
  align := 4
  bytes :=
    Arm64.leBytes32 0x94000000#32 ++ -- 0x00: bl widget_helper (relocated)
    Arm64.leBytes32 0x91000400#32 ++ -- 0x04: add x0, x0, #1
    Arm64.leBytes32 0x91000800#32 ++ -- 0x08: add x0, x0, #2
    Arm64.leBytes32 0xd65f03c0#32    -- 0x0c: ret
  relocs := [{ offset := 0, kind := .call26, target := .sym "widget_helper" false, addend := 0 }]

@[expose] def sliceRangeSubAtom : CodeAtom where
  id := sliceParentAtom.id
  debugName := "widget_mid_range"
  align := 4
  bytes := Arm64.leBytes32 0x91000400#32 ++ Arm64.leBytes32 0x91000800#32
  relocs := []

@[expose] def sliceCrossIdSubAtom : CodeAtom where
  id := { unit := "slice_sub.o", idx := 7 }
  debugName := "widget_mid_standalone"
  align := 4
  bytes := Arm64.leBytes32 0x91000400#32 ++ Arm64.leBytes32 0x91000800#32
  relocs := []

-- 5a. Turnkey 0-explicit-proof-argument `CodeAtomLoaded.sliceRange_noReloc`
theorem test_sliceRange_noReloc (pl : LinkPlacement) :
    CodeAtomLoaded sliceParentAtom pl ⊢
      CodeAtomRangeLoaded sliceRangeSubAtom pl 4 12 :=
  CodeAtomLoaded.sliceRange_noReloc

-- 5b. Cross-`AtomId` `CodeAtomLoaded.sliceSubAtom_noReloc`
theorem test_sliceSubAtom_noReloc (pl pl' : LinkPlacement)
    (haddr : pl'.atomAddr sliceCrossIdSubAtom.id =
      pl.atomAddr sliceParentAtom.id + BitVec.ofNat 64 4) :
    CodeAtomLoaded sliceParentAtom pl ⊢
      CodeAtomLoaded sliceCrossIdSubAtom pl' :=
  CodeAtomLoaded.sliceSubAtom_noReloc haddr

end SubAtomSliceTests

/-! ## Section 6: `AbiLoopPreserved` & `atomsep.symexec.lintX30` -/

section AbiLoopPreservedAndLintX30Tests

-- 6a. `AbiLoopPreserved` combinator checks
theorem test_abiLoopPreserved_refl (rb : MachineRegs) :
    AbiLoopPreserved rb rb :=
  AbiLoopPreserved.refl rb

theorem test_abiLoopPreserved_trans {r1 r2 r3 : MachineRegs}
    (h1 : AbiLoopPreserved r1 r2) (h2 : AbiLoopPreserved r2 r3) :
    AbiLoopPreserved r1 r3 :=
  h1.trans h2

theorem test_abiLoopPreserved_of_cs_x30 {pre post : MachineRegs}
    (hcs : CalleeSavedPreserved pre post) (hx30 : post.x30 = pre.x30) :
    AbiLoopPreserved pre post :=
  AbiLoopPreserved.of_cs_x30 hcs hx30

theorem test_abiLoopPreserved_with_x16_left (pre post : MachineRegs) (v : BitVec 64) :
    AbiLoopPreserved { pre with x16 := v } post ↔ AbiLoopPreserved pre post :=
  abiLoopPreserved_with_x16_left pre post v

-- 6b. Positive `#guard_msgs` warning tests for `sym_generalize_regs` & `sym_latch_regs`
set_option warningAsError false in
/--
warning: sym_generalize_regs: dropping `x30` (rb0.x30) which is referenced in the `Reaches` postcondition and not spilled in `pre`; include `x30` in `keeping [...]` or carry `AbiLoopPreserved` (silence with `set_option atomsep.symexec.lintX30 false`).
-/
#guard_msgs in
theorem test_lintX30_generalize_warns
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

set_option warningAsError false in
/--
warning: sym_latch_regs: generalizing `x30` (rb0.x30) which is referenced in the `Reaches` postcondition and not spilled in `pre`; omit `x30` from `[...]` or spill it first (silence with `set_option atomsep.symexec.lintX30 false`).
-/
#guard_msgs in
theorem test_lintX30_latch_warns
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ (v8 v30 : BitVec 64),
      Reaches onExit pc (regsOwn { rb0 with x8 := v8, x30 := v30 } ∗ StackBelow rb0.sp 16)
        (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_latch_regs [x8, x30] as [v8, v30]
  exact hloop v8 v30

-- 6c. Zero-warning checks
#guard_msgs in
set_option atomsep.symexec.lintX30 false in
theorem test_lintX30_silenced_by_option
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ StackBelow rb0.sp 16) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

#guard_msgs in
theorem test_lintX30_zero_warn_kept
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp → rbLoop.x30 = rb0.x30 →
      Reaches onExit pc (regsOwn rbLoop) (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0) (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp, x30] as [hsp, hx30]
  exact hloop rbLoop hsp hx30

#guard_msgs in
theorem test_lintX30_zero_warn_spilled
    (onExit : ProcessOutcome → Prop) (pc slot : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ rbLoop : MachineRegs, rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ ptsToU64 slot .full rb0.x30)
        (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc (regsOwn rb0 ∗ ptsToU64 slot .full rb0.x30)
      (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop rbLoop hsp

#guard_msgs in
theorem test_lintX30_zero_warn_framed_keep
    (onExit : ProcessOutcome → Prop) (pc slotA slotB vA : BitVec 64) (rb0 : MachineRegs)
    (hloop : ∀ (saved : SepProp) (rbLoop : MachineRegs), rbLoop.sp = rb0.sp →
      Reaches onExit pc (regsOwn rbLoop ∗ ptsToU64 slotA .full vA ∗ saved)
        (fun pc' => ⌜pc' = rb0.x30⌝)) :
    Reaches onExit pc
      (regsOwn rb0 ∗ ptsToU64 slotA .full vA ∗ ptsToU64 slotB .full rb0.x30)
      (fun pc' => ⌜pc' = rb0.x30⌝) := by
  sym_frame_keep [slotA] as saved
  sym_generalize_regs rbLoop keeping [sp] as [hsp]
  exact hloop saved rbLoop hsp

end AbiLoopPreservedAndLintX30Tests

/-! ## Section 7: `elab_static_carve ... masking [...]` -/

section StaticCarveMaskingTests

set_option maxRecDepth 20000

@[expose] def mkU16LE (n : Nat) : List (BitVec 8) := bytesLE 2 (BitVec.ofNat 64 n)
@[expose] def mkU32LE (n : Nat) : List (BitVec 8) := bytesLE 4 (BitVec.ofNat 64 n)
@[expose] def mkU64LE (n : Nat) : List (BitVec 8) := bytesLE 8 (BitVec.ofNat 64 n)

/-- Minimal 64-byte AArch64 `ET_EXEC` ELF64 header (`e_entry = 0x2000b0`, `e_phoff = 64`,
    `e_phnum = 2`). -/
@[expose] def maskEhdr : List (BitVec 8) :=
  [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8,
   0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] ++
  mkU16LE 2 ++ mkU16LE 183 ++ mkU32LE 1 ++
  mkU64LE 0x2000b0 ++ mkU64LE 64 ++ mkU64LE 0 ++
  mkU32LE 0 ++ mkU16LE 64 ++ mkU16LE 56 ++ mkU16LE 2 ++ mkU16LE 0 ++ mkU16LE 0 ++ mkU16LE 0

/-- `PT_LOAD` `PF_R | PF_X` (`5`) mapping `[0, 200)` at `0x200000`. -/
@[expose] def maskPhdr0 : List (BitVec 8) :=
  mkU32LE 1 ++ mkU32LE 5 ++ mkU64LE 0 ++ mkU64LE 0x200000 ++ mkU64LE 0x200000 ++
  mkU64LE 200 ++ mkU64LE 200 ++ mkU64LE 0x1000

/-- `PT_LOAD` `PF_R | PF_W` (`6`) mapping `[200, 224)` at `0x2010c8` with 8-byte `.bss` tail. -/
@[expose] def maskPhdr1 : List (BitVec 8) :=
  mkU32LE 1 ++ mkU32LE 6 ++ mkU64LE 200 ++ mkU64LE 0x2010c8 ++ mkU64LE 0x2010c8 ++
  mkU64LE 24 ++ mkU64LE 32 ++ mkU64LE 0x1000

/-- Synthetic 224-byte static ELF64 image with a relocated entry atom, helper atom, rodata,
    GOT slot, relro, rwdata, and bss. -/
@[expose] def maskElfBytes : List (BitVec 8) :=
  maskEhdr ++ maskPhdr0 ++ maskPhdr1 ++
  -- 0x2000b0 (off 176, 8 B): `bl +8` (to `0x2000b8`); `ret`
  (mkU32LE 0x94000002 ++ mkU32LE 0xd65f03c0) ++
  -- 0x2000b8 (off 184, 8 B): `movz x0, #7; ret`
  (mkU32LE 0xd28000e0 ++ mkU32LE 0xd65f03c0) ++
  -- 0x2000c0 (off 192, 8 B): `.rodata`
  mkU64LE 0x1122334455667788 ++
  -- 0x2010c8 (off 200, 8 B): GOT slot targeting `live_ro` (`0x2000c0`)
  mkU64LE 0x2000c0 ++
  -- 0x2010d0 (off 208, 8 B): `.data.rel.ro`
  mkU64LE 0xdeadbeefcafebabe ++
  -- 0x2010d8 (off 216, 8 B): writable `.data`
  mkU64LE 42

@[expose] def maskHdrBytes : List (BitVec 8) := maskElfBytes.take 176
@[expose] def maskPhdrBytes : List (BitVec 8) := (maskHdrBytes.drop 64).take 112

@[expose] def maskEntryId : AtomId := { unit := "mask_elf.o", idx := 0 }
@[expose] def maskHelperId : AtomId := { unit := "mask_elf.o", idx := 1 }
@[expose] def maskRoId : AtomId := { unit := "mask_elf.o", idx := 2 }
@[expose] def maskRelroId : AtomId := { unit := "mask_elf.o", idx := 3 }
@[expose] def maskRwId : AtomId := { unit := "mask_elf.o", idx := 4 }
@[expose] def maskBssId : AtomId := { unit := "mask_elf.o", idx := 5 }

@[expose] def maskEntryAtom : CodeAtom where
  id := maskEntryId
  debugName := "mask_entry"
  align := 4
  bytes := mkU32LE 0x94000000 ++ mkU32LE 0xd65f03c0
  relocs := [{ offset := 0, kind := .call26, target := .sym "live_helper" false, addend := 0 }]

@[expose] def maskHelperAtom : CodeAtom where
  id := maskHelperId
  debugName := "mask_helper"
  align := 4
  bytes := mkU32LE 0xd28000e0 ++ mkU32LE 0xd65f03c0
  relocs := []

@[expose] def maskRoAtom : ObjDataAtom where
  id := maskRoId
  debugName := "mask_ro"
  kind := .rodata
  size := 8
  align := 8
  bytes := mkU64LE 0x1122334455667788
  relocs := []

@[expose] def maskRelroAtom : ObjDataAtom where
  id := maskRelroId
  debugName := "mask_relro"
  kind := .dataRelRo
  size := 8
  align := 8
  bytes := mkU64LE 0xdeadbeefcafebabe
  relocs := []

@[expose] def maskRwAtom : ObjDataAtom where
  id := maskRwId
  debugName := "mask_rw"
  kind := .writableData
  size := 8
  align := 8
  bytes := mkU64LE 42
  relocs := []

@[expose] def maskBssAtom : ObjDataAtom where
  id := maskBssId
  debugName := "mask_bss"
  kind := .bss
  size := 8
  align := 8
  bytes := []
  relocs := []

@[expose] def maskEntrySlice : List (BitVec 8) := (maskElfBytes.drop 176).take 8
@[expose] def maskHelperSlice : List (BitVec 8) := (maskElfBytes.drop 184).take 8
@[expose] def maskRoSlice : List (BitVec 8) := (maskElfBytes.drop 192).take 8
@[expose] def maskGot0Slice : List (BitVec 8) := (maskElfBytes.drop 200).take 8
@[expose] def maskRelroSlice : List (BitVec 8) := (maskElfBytes.drop 208).take 8
@[expose] def maskRwSlice : List (BitVec 8) := (maskElfBytes.drop 216).take 8

@[expose] def deadConstSym : String := "dead_const_sym"

@[expose] def origMaskPl : LinkPlacement where
  atomAddr id :=
    if id == maskEntryId then 0x2000b0#64
    else if id == maskHelperId then 0x2000b8#64
    else if id == maskRoId then 0x2000c0#64
    else if id == maskRelroId then 0x2010d0#64
    else if id == maskRwId then 0x2010d8#64
    else if id == maskBssId then 0x2010e0#64
    else 0#64
  symAddr name :=
    if name == "live_helper" then 0x2000b8#64
    else if name == "live_ro" then 0x2000c0#64
    else if name == "dead_lit_sym" then 0x200900#64
    else if name == "dead_const_sym" then 0x200908#64
    else 0#64
  gotSlot t :=
    if t == .sym "live_ro" false then 0x2010c8#64 else 0#64

theorem mask_phdr_maps_ro :
    phdrMapsFileSlice maskHdrBytes 2 64 0x200040#64 112 4 2 = true := by decide

theorem mask_entry_slice_ok :
    checkPhdrSliceCodeAtom maskHdrBytes 176 maskEntryAtom origMaskPl maskEntrySlice = true := by
  decide

theorem mask_helper_slice_ok :
    checkPhdrSliceCodeAtom maskHdrBytes 184 maskHelperAtom origMaskPl maskHelperSlice = true := by
  decide

theorem mask_ro_slice_ok :
    checkPhdrSliceRODataAtom maskHdrBytes 192 maskRoAtom origMaskPl maskRoSlice = true := by
  decide

theorem mask_got0_phdr_ok :
    phdrMapsFileSlice maskHdrBytes 2 200 (origMaskPl.gotSlot (.sym "live_ro" false)) 8 6 1 = true := by
  decide

theorem mask_got0_bytes_ok :
    maskGot0Slice = bytesLE 8 (origMaskPl.targetBase (.sym "live_ro" false)) := by
  decide

theorem mask_relro_phdr_ok :
    phdrMapsFileSlice maskHdrBytes 2 208 (origMaskPl.atomAddr maskRelroAtom.id)
      maskRelroAtom.size 6 1 = true := by
  decide

theorem mask_relro_realizes_ok :
    dataAtomRealizesSlice maskRelroAtom origMaskPl maskRelroSlice = true := by
  decide

theorem mask_rw_phdr_ok :
    phdrMapsFileSlice maskHdrBytes 2 216 (origMaskPl.atomAddr maskRwAtom.id)
      maskRwAtom.size 6 1 = true := by
  decide

theorem mask_rw_realizes_ok :
    dataAtomRealizesSlice maskRwAtom origMaskPl maskRwSlice = true := by
  decide

theorem mask_bss_ok :
    checkPhdrBssDataAtom maskHdrBytes maskBssAtom origMaskPl = true := by
  decide

@[expose] def maskStaticConfig : StaticElfConfig where
  placementConst := ``origMaskPl
  hdrBytesConst := ``maskHdrBytes
  phdrBytesConst? := some ``maskPhdrBytes
  phdrVaddr := 0x200040#64
  entryVaddr := 0x2000b0#64
  ePhnum := 2
  elfFileSize := 224
  elfRelPath := none
  entries := #[
    { vaddr := 0x200040#64, size := 112,
      kind := .rawRoSlice 64 ``maskPhdrBytes ``mask_phdr_maps_ro },
    { vaddr := 0x2000b0#64, size := 8,
      kind := .codeSlice 176 ``maskEntryAtom ``maskEntrySlice ``mask_entry_slice_ok },
    { vaddr := 0x2000b8#64, size := 8,
      kind := .codeSlice 184 ``maskHelperAtom ``maskHelperSlice ``mask_helper_slice_ok },
    { vaddr := 0x2000c0#64, size := 8,
      kind := .roDataSlice 192 ``maskRoAtom ``maskRoSlice ``mask_ro_slice_ok },
    { vaddr := 0x2010c8#64, size := 8,
      kind := .gotSlot 200 true (.sym "live_ro" false)
        ``maskGot0Slice ``mask_got0_phdr_ok ``mask_got0_bytes_ok },
    { vaddr := 0x2010d0#64, size := 8,
      kind := .relroDataAtom 208 ``maskRelroAtom ``maskRelroSlice
        ``mask_relro_phdr_ok ``mask_relro_realizes_ok },
    { vaddr := 0x2010d8#64, size := 8,
      kind := .rwDataAtom 216 ``maskRwAtom ``maskRwSlice
        ``mask_rw_phdr_ok ``mask_rw_realizes_ok },
    { vaddr := 0x2010e0#64, size := 8,
      kind := .bssDataAtom ``maskBssAtom ``mask_bss_ok }
  ]

-- 7a. Positive `elab_static_carve ... masking [...]` synthesis
elab_static_carve maskedTest from maskElfBytes using maskStaticConfig
  masking ["dead_lit_sym", deadConstSym]

theorem test_maskedTestPl_zero_lit :
    maskedTestPl.symAddr "dead_lit_sym" = 0#64 :=
  maskedTestPl_masked_zero "dead_lit_sym"

theorem test_maskedTestPl_zero_const :
    maskedTestPl.symAddr deadConstSym = 0#64 :=
  maskedTestPl_masked_zero deadConstSym

theorem test_maskedTestPl_preserves_live :
    maskedTestPl.symAddr "live_helper" = 0x2000b8#64 ∧
    maskedTestPl.symAddr "live_ro" = 0x2000c0#64 := by
  decide

theorem test_maskedTest_carve_static_ref {img : ElfImage}
    {inputs : ProcessInputs} {s0 : Arm64.State}
    (hparse : ElfImage.parse maskElfBytes = .ok img)
    (hload : ElfImage.loadState img inputs = .ok s0) :
    memPool s0.mem (fun a => decide (a.toNat < Arm64.Process.STACK_BASE_MIN)) ⊢
      |==> (maskedTestLoadedCtx ∗ maskedTestWritableInit) :=
  maskedTest_carve_static hparse hload

theorem test_maskedTest_extract_loaded_ctx :
    maskedTestLoadedCtx ⊢
      CodeAtomLoaded maskEntryAtom maskedTestPl ∗
      CodeAtomLoaded maskHelperAtom maskedTestPl ∗
      RODataAtomLoaded maskRoAtom maskedTestPl ∗
      RODataAtomLoaded maskRelroAtom maskedTestPl ∗
      GotSlotFrozen maskedTestPl (.sym "live_ro" false) := by
  extract_loaded_ctx

theorem test_maskedTest_extract_writable_init :
    maskedTestWritableInit ⊢
      RWDataAtomInit maskRwAtom maskedTestPl ∗
      BssDataAtomInit maskBssAtom maskedTestPl := by
  extract_writable_init

-- 7b. Negative `#guard_msgs` tests for `elab_static_carve ... masking [...]`

/-- error: elab_static_carve: cannot mask symbol "live_helper" — carved code atom -/
#guard_msgs (substring := true) in
elab_static_carve badMaskCodeReloc from maskElfBytes using maskStaticConfig
  masking ["live_helper"]

/-- error: elab_static_carve: cannot mask symbol "live_ro" — carved GOT slot at 0x2010c8 references "live_ro" -/
#guard_msgs (substring := true) in
elab_static_carve badMaskGotSlot from maskElfBytes using maskStaticConfig
  masking ["live_ro"]

private opaque nonReducibleDeadSym : String := "dead_opaque_sym"

/--
error: elab_static_carve: masked symbol `nonReducibleDeadSym` did not reduce to a concrete String literal; mark the constant `@[expose]` (if defined in another module) or pass a string literal directly
-/
#guard_msgs in
elab_static_carve badMaskOpaqueSym from maskElfBytes using maskStaticConfig
  masking [nonReducibleDeadSym]

end StaticCarveMaskingTests

end AtomSep.Testing.CoreAndCarve

end
