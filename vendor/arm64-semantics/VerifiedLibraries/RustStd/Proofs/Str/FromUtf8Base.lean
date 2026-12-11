/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure

/-!
# `core::str::converts::from_utf8` Contract, Exits, & 3/4-Byte Continuations (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base`)

Defines:
- `Utf8RetAt` (24-byte `Result<&str, Utf8Error>` `sret` postcondition carrying `Pure.isUtf8 = true`
  on `Ok` and the `Pure.Utf8ErrProp` `valid_up_to` witness on `Err`),
- `fromUtf8Spec` (AAPCS64 contract for `core::str::converts::from_utf8` and `<str>::from_utf8`),
- `isValidUtf8Bytes_iff_isUtf8` bridging `AtomSep.ABI.Rust.IsValidUtf8Bytes` to `Pure.isUtf8`,
- `.rodata` `UTF8_CHAR_WIDTH` table certification (`utf8WidthTab_length`, `utf8WidthTab_spec`),
- loop state/register bundles (`FromUtf8Bounds`, `FromUtf8Regs`), exit blocks (`+0x1ec .. +0x250`),
  and the 3- and 4-byte continuation checks (`+0x184`, `+0x1d4`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.ABI.Rust

/-! ## 1. Return Slot Invariant, `IsValidUtf8Bytes` Bridge, & Contract -/

/-- Exact equivalence between `AtomSep.ABI.Rust.IsValidUtf8Bytes` and `Pure.isUtf8`. -/
theorem isValidUtf8Bytes_iff_isUtf8 (bs : List (BitVec 8)) :
    IsValidUtf8Bytes bs ↔ Pure.isUtf8 bs = true :=
  Pure.utf8ByteArray_isValidUTF8_iff_isUtf8 bs

/-- Postcondition on the 24-byte `Result<&str, Utf8Error>` `sret` slot (`[sret] = 0` on `Ok`,
    `[sret] = 1` with `valid_up_to` witness `idx` at `[sret + 8]` on `Err`). -/
@[expose] def Utf8RetAt (sret inPtr : BitVec 64) (inBytes : List (BitVec 8)) : SepProp :=
  (⌜Pure.isUtf8 inBytes = true⌝ ∗
   ptsToU64 sret .full 0#64 ∗
   ptsTo (sret + 8#64) .full (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length))) ∨ₛ
  (∃ₛ idx : Nat,
   ⌜Pure.Utf8ErrProp inBytes idx⌝ ∗
   ptsToU64 sret .full 1#64 ∗
   ptsToU64 (sret + 8#64) .full (BitVec.ofNat 64 idx) ∗
   ptsToUninit (sret + 16#64) 8)

theorem utf8RetAt_to_uninit (sret inPtr : BitVec 64) (inBytes : List (BitVec 8)) :
    Utf8RetAt sret inPtr inBytes ⊢ |==> ptsToUninit sret 24 := by
  unfold Utf8RetAt
  apply sepOr_elim
  · apply pure_sepConj_elim_left; intro _hok
    have hpair : ptsTo (sret + 8#64) .full
        (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length)) =
        (ptsToU64 (sret + 8#64) .full inPtr ∗
         ptsToU64 ((sret + 8#64) + 8#64) .full (BitVec.ofNat 64 inBytes.length)) := by
      dsimp only [ptsToU64]
      have hlen : (leBytes64 inPtr).length = 8 := by simp [leBytes64]
      have h16 : (leBytes64 inPtr).length +
          (leBytes64 (BitVec.ofNat 64 inBytes.length)).length ≤ 2 ^ 64 := by
        simp [leBytes64]
      rw [ptsTo_append h16, hlen]
    rw [hpair]
    stack_frame join sret
    exact bupd_intro _
  · apply sepExists_elim; intro idx
    apply pure_sepConj_elim_left; intro _herr
    stack_frame join sret
    exact bupd_intro _

/-- AAPCS64 contract for `core::str::converts::from_utf8(v: &[u8]) -> Result<&str, Utf8Error>`
    (and its tail-call wrapper `<str>::from_utf8`). -/
@[expose] def fromUtf8Spec (inPtr : BitVec 64) (dqIn : Dfrac) (inBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜inBytes.length < 2 ^ 63 ∧
     rb.x0 = inPtr ∧
     rb.x1 = BitVec.ofNat 64 inBytes.length ∧
     inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧
     rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr dqIn inBytes ∗
    ptsToUninit rb.x8 24
  post := fun rb _ =>
    ptsTo inPtr dqIn inBytes ∗
    Utf8RetAt rb.x8 inPtr inBytes

#derive_abi_frames fromUtf8Spec

/-! ## 2. `.rodata` `UTF8_CHAR_WIDTH` Table Certification & Shared Helpers -/

theorem utf8ReadSlice_one_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    readSlice bs i 1 = [bs[i]'hi] := by
  unfold readSlice
  cases h : bs.drop i with
  | nil => have := congrArg List.length h; simp at this; omega
  | cons x _ =>
    have hx : bs[i]? = some x := by
      simpa [h] using (List.getElem?_drop (xs := bs) (i := i) (j := 0)).symm
    rw [List.getElem?_eq_getElem hi] at hx
    cases hx; rfl

set_option maxRecDepth 100000 in
theorem utf8WidthTab_length :
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length = 256 := by decide

set_option maxRecDepth 100000 in
theorem utf8WidthTab_spec (b : BitVec 8) :
    (lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes[b.toNat]'(by
      rw [utf8WidthTab_length]; exact b.isLt)).toNat = Pure.expectedUtf8Width b.toNat := by
  have hall : Pure.allIndexed (fun i v => v.toNat == Pure.expectedUtf8Width i)
      lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes 0 = true := by decide
  have hlt : b.toNat < lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length := by
    rw [utf8WidthTab_length]; exact b.isLt
  have hb := Pure.allIndexed_getElem lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes 0 b.toNat hlt hall
  simpa [beq_iff_eq] using hb

theorem utf8WidthTab_ro_to_ptsTo {pl : LinkPlacement} :
    RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl ⊢
      ⌜(pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat + 256 ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) .discarded
          lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes := by
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := (dataAtomRealizesSlice_bounds hreal).2.2
  rw [dataAtomRealizesSlice_noRelocs_eq hreal rfl utf8WidthTab_length]
  exact pure_sepConj_intro_left hb Entails.rfl

theorem utf8Bv64_le_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a ≤ b <;> simp [BitVec.le_def, ha', hb', h]

theorem utf8Bv64_ne_iff_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a != BitVec.ofNat 64 b) = decide (a ≠ b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := by
      intro heq
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [hne, h]

theorem utf8_x10_init_eq {len : Nat} (hlen : len < 2 ^ 63) :
    (if decide (BitVec.ofNat 64 len < 15#64) = true then 0#64
     else BitVec.ofNat 64 len - 15#64) =
      BitVec.ofNat 64 (if len < 15 then 0 else len - 15) := by
  have hlt : decide (BitVec.ofNat 64 len < 15#64) = decide (len < 15) := by
    have ha : (BitVec.ofNat 64 len).toNat = len := Nat.mod_eq_of_lt (by omega)
    by_cases h : len < 15 <;> simp [BitVec.lt_def, ha, h]
  rw [hlt]
  by_cases h : len < 15
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : len < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : len - 15 < 2 ^ 64)]
    omega

/-! ## 3. Shared Loop State, Register Bundle, & Exit Blocks -/

structure FromUtf8Bounds (rb0 : MachineRegs) (pl : LinkPlacement)
    (inPtr : BitVec 64) (inBytes : List (BitVec 8)) : Prop where
  len_lt : inBytes.length < 2 ^ 63
  in_bnd : inPtr.toNat + inBytes.length ≤ 2 ^ 64
  sret_bnd : rb0.x8.toNat + 24 ≤ 2 ^ 64
  tab_bnd : (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat + 256 ≤ 2 ^ 48

structure FromUtf8Regs (rb0 : MachineRegs) (pl : LinkPlacement)
    (inPtr : BitVec 64) (len : Nat) (rb : MachineRegs) : Prop where
  cs : CalleeSavedPreserved rb0 rb
  hx30 : rb.x30 = rb0.x30
  hx8 : rb.x8 = rb0.x8
  hx0 : rb.x0 = inPtr
  hx1 : rb.x1 = BitVec.ofNat 64 len
  hx10 : rb.x10 = BitVec.ofNat 64 (if len < 15 then 0 else len - 15)
  hx12 : rb.x12 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id

theorem fromUtf8Regs_step {rb0 : MachineRegs} {pl : LinkPlacement}
    {inPtr : BitVec 64} {len : Nat} {rb rb1 : MachineRegs}
    (h : FromUtf8Regs rb0 pl inPtr len rb)
    (hcs : CalleeSavedPreserved rb rb1 := by constructor <;> rfl)
    (hx30 : rb1.x30 = rb0.x30 ∨ rb1.x30 = rb.x30 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx8 : rb1.x8 = rb0.x8 ∨ rb1.x8 = rb.x8 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx0 : rb1.x0 = inPtr ∨ rb1.x0 = rb.x0 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx1 : rb1.x1 = BitVec.ofNat 64 len ∨ rb1.x1 = rb.x1 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx10 : rb1.x10 = BitVec.ofNat 64 (if len < 15 then 0 else len - 15) ∨ rb1.x10 = rb.x10 :=
      by first | exact Or.inl rfl | exact Or.inr rfl)
    (hx12 : rb1.x12 = pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id ∨
        rb1.x12 = rb.x12 :=
      by first | exact Or.inl rfl | exact Or.inr rfl) :
    FromUtf8Regs rb0 pl inPtr len rb1 :=
  ⟨CalleeSavedPreserved.trans h.cs hcs,
   hx30.elim id (·.trans h.hx30),
   hx8.elim id (·.trans h.hx8),
   hx0.elim id (·.trans h.hx0),
   hx1.elim id (·.trans h.hx1),
   hx10.elim id (·.trans h.hx10),
   hx12.elim id (·.trans h.hx12)⟩

abbrev fromUtf8Post (rb0 : MachineRegs) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
      (ptsTo inPtr dqIn inBytes ∗ Utf8RetAt rb0.x8 inPtr inBytes)

abbrev fromUtf8State (pl : LinkPlacement) (rb0 rb : MachineRegs)
    (inPtr : BitVec 64) (dqIn : Dfrac) (inBytes : List (BitVec 8)) : SepProp :=
  CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
  ptsTo (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) .discarded
    lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes ∗
  regsOwn rb ∗ StackBelow rb0.sp 0 ∗
  ptsTo inPtr dqIn inBytes ∗ ptsToUninit rb0.x8 24

private abbrev fromUtf8OkPostRaw (rb0 : MachineRegs) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
      (ptsTo inPtr dqIn inBytes ∗
       ⌜Pure.isUtf8 inBytes = true⌝ ∗
       ptsToU64 rb0.x8 .full 0#64 ∗
       ptsTo (rb0.x8 + 8#64) .full (leBytes64 inPtr ++ leBytes64 (BitVec.ofNat 64 inBytes.length)))

private abbrev fromUtf8ErrPostRaw (rb0 : MachineRegs) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) (idx : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
      (ptsTo inPtr dqIn inBytes ∗
       ⌜Pure.Utf8ErrProp inBytes idx⌝ ∗
       ptsToU64 rb0.x8 .full 1#64 ∗
       ptsToU64 (rb0.x8 + 8#64) .full (BitVec.ofNat 64 idx) ∗
       ptsToUninit (rb0.x8 + 16#64) 8)

private theorem fromUtf8OkPostRaw_to_post (rb0 : MachineRegs) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) (pc' : BitVec 64) :
    fromUtf8OkPostRaw rb0 inPtr dqIn inBytes pc' ⊢ fromUtf8Post rb0 inPtr dqIn inBytes pc' := by
  dsimp only [fromUtf8OkPostRaw, fromUtf8Post, Utf8RetAt]
  apply pure_sepConj_elim_left; intro hpc; apply pure_sepConj_intro_left hpc
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  apply pure_sepConj_elim_left; intro hcs; apply pure_sepConj_intro_left hcs
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact sepOr_intro_left _ _

private theorem fromUtf8ErrPostRaw_to_post (rb0 : MachineRegs) (inPtr : BitVec 64) (dqIn : Dfrac)
    (inBytes : List (BitVec 8)) (idx : Nat) (pc' : BitVec 64) :
    fromUtf8ErrPostRaw rb0 inPtr dqIn inBytes idx pc' ⊢ fromUtf8Post rb0 inPtr dqIn inBytes pc' := by
  dsimp only [fromUtf8ErrPostRaw, fromUtf8Post, Utf8RetAt]
  apply pure_sepConj_elim_left; intro hpc; apply pure_sepConj_intro_left hpc
  apply sepExists_elim; intro rb'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  apply pure_sepConj_elim_left; intro hcs; apply pure_sepConj_intro_left hcs
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  exact sepExists_intro
    (fun y => ⌜Pure.Utf8ErrProp inBytes y⌝ ∗
      ptsToU64 rb0.x8 .full 1#64 ∗
      ptsToU64 (rb0.x8 + 8#64) .full (BitVec.ofNat 64 y) ∗
      ptsToUninit (rb0.x8 + 16#64) 8) idx

theorem fromUtf8_ok_20c_raw
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)}
    (hcs : CalleeSavedPreserved rb0 rb) (hx30 : rb.x30 = rb0.x30)
    (hx8 : rb.x8 = rb0.x8) (hx0 : rb.x0 = inPtr)
    (hx1 : rb.x1 = BitVec.ofNat 64 inBytes.length)
    (hutf8 : Pure.isUtf8 inBytes = true) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x20c#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  refine Reaches.mono_post (fromUtf8OkPostRaw_to_post rb0 inPtr dqIn inBytes) ?_
  dsimp only [fromUtf8State, fromUtf8OkPostRaw]
  stack_frame split rb0.x8 [8, 16]
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx8]
  sym_block
  sym_ret

theorem fromUtf8_ok_20c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)}
    (_hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hutf8 : Pure.isUtf8 inBytes = true) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x20c#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) :=
  fromUtf8_ok_20c_raw hr.cs hr.hx30 hr.hx8 hr.hx0 hr.hx1 hutf8

theorem fromUtf8_err_1f4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (_hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x1f4#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  rcases hr with ⟨hcs, hx30, hx8, _, _, _, _⟩
  refine Reaches.mono_post (fromUtf8ErrPostRaw_to_post rb0 inPtr dqIn inBytes idx) ?_
  dsimp only [fromUtf8State, fromUtf8ErrPostRaw]
  stack_frame split rb0.x8 [8, 8, 1, 1, 6]
  norm_regs
  conv => arg 3; rw [hx8, hx9]
  sym_block
  stack_frame join (rb0.x8 + 16#64)
  sym_ret

theorem fromUtf8_err_1ec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x1ec#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hx9]
  sym_steps to 0x1f4
  sym_bind_regs rb1
  exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
    (fromUtf8_err_1f4 hb (fromUtf8Regs_step hr) rfl herr)

theorem fromUtf8_err_218
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (_hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x218#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  rcases hr with ⟨hcs, hx30, hx8, _, _, _, _⟩
  refine Reaches.mono_post (fromUtf8ErrPostRaw_to_post rb0 inPtr dqIn inBytes idx) ?_
  dsimp only [fromUtf8State, fromUtf8ErrPostRaw]
  stack_frame split rb0.x8 [8, 8, 1, 1, 6]
  norm_regs
  conv => arg 3; rw [hx8, hx9]
  sym_block
  stack_frame join (rb0.x8 + 16#64)
  sym_ret

theorem fromUtf8_err_234
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (_hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x234#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  rcases hr with ⟨hcs, hx30, hx8, _, _, _, _⟩
  refine Reaches.mono_post (fromUtf8ErrPostRaw_to_post rb0 inPtr dqIn inBytes idx) ?_
  dsimp only [fromUtf8State, fromUtf8ErrPostRaw]
  stack_frame split rb0.x8 [8, 8, 1, 1, 6]
  norm_regs
  conv => arg 3; rw [hx8, hx9]
  sym_block
  stack_frame join (rb0.x8 + 16#64)
  sym_ret

theorem fromUtf8_err_230
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x230#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hx9]
  sym_steps to 0x234
  sym_bind_regs rb1
  exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
    (fromUtf8_err_234 hb (fromUtf8Regs_step hr) rfl herr)

theorem fromUtf8_err_250
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (_hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (herr : Pure.Utf8ErrProp inBytes idx) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x250#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  rcases hr with ⟨hcs, hx30, hx8, _, _, _, _⟩
  refine Reaches.mono_post (fromUtf8ErrPostRaw_to_post rb0 inPtr dqIn inBytes idx) ?_
  dsimp only [fromUtf8State, fromUtf8ErrPostRaw]
  stack_frame split rb0.x8 [8, 8, 1, 1, 6]
  norm_regs
  conv => arg 3; rw [hx8, hx9]
  sym_block
  stack_frame join (rb0.x8 + 16#64)
  sym_ret

/-! ## 4. 3-Byte & 4-Byte Multi-Byte Continuations (`+0x184`, `+0x1d4`) -/

local macro "utf8_byte8_decide " b:term : tactic =>
  `(tactic| (generalize ($b : BitVec 8) = b_tmp; revert b_tmp; exact Pure.ofAllByte8Forall (by decide)))

theorem fromUtf8_4byte_184
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (hidx1 : idx + 1 < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hpre4 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
      match inBytes.drop (idx + 2) ++ tail with
      | [] => false
      | _ :: [] => false
      | b2 :: b3 :: r4 => Pure.isCont b2 && Pure.isCont b3 && Pure.isUtf8 r4)
    (htake4 : ∀ b2 b3 : BitVec 8, Pure.isCont b2 = true → Pure.isCont b3 = true →
      Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2, b3]) = true)
    (hnext : ∀ (rbN : MachineRegs) (idxN : Nat),
      idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x02c#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x184#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
  have _hin_bnd := hb.in_bnd
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hr.hx0, hr.hx1, hx9]
  sym_steps to 0x18c
  conv => arg 3; simp only [← BitVec.ofNat_add]
  sym_branch hhs2
  · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs2
    have hge2 : inBytes.length ≤ idx + 2 := of_decide_eq_true hhs2
    have hnil : inBytes.drop (idx + 2) = [] := List.drop_eq_nil_of_le (by omega)
    have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
      have h0 := hpre4 []; simp [hnil] at h0; exact h0
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
        (Pure.utf8ErrProp_of_eof (by omega) (by omega) htk hdr))
  · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs2
    have hidx2 : idx + 2 < inBytes.length := by have := of_decide_eq_false hhs2; omega
    ptsTo_focus inPtr (idx + 2) 1
    conv => arg 3; rw [utf8ReadSlice_one_getElem hidx2]
    generalize hb2_eq : (inBytes[idx + 2]'hidx2) = b2v
    sym_step
    rw [← hb2_eq]
    conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx2]
    ptsTo_unfocus inPtr
    sym_steps to 0x198
    sym_branch hgt2
    · rw [hb2_eq] at hgt2
      have hc2f : Pure.isCont b2v = false := by revert hgt2; utf8_byte8_decide b2v
      have hd2 : inBytes.drop (idx + 2) = b2v :: inBytes.drop (idx + 3) := by
        rw [← hb2_eq]; exact List.drop_eq_getElem_cons hidx2
      have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
        intro tail; rw [hpre4 tail, hd2, List.cons_append]
        cases inBytes.drop (idx + 3) ++ tail <;> simp [hc2f]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_err_1ec hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec (by omega) htk hirr))
    · rw [hb2_eq] at hgt2
      have hc2t : Pure.isCont b2v = true := by revert hgt2; utf8_byte8_decide b2v
      sym_steps to 0x1a4
      conv => arg 3; simp only [← BitVec.ofNat_add]
      sym_branch hhs3
      · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs3
        have hge3 : inBytes.length ≤ idx + 3 := of_decide_eq_true hhs3
        have hnil3 : inBytes.drop (idx + 3) = [] := List.drop_eq_nil_of_le (by omega)
        have hd2 : inBytes.drop (idx + 2) = [b2v] := by
          rw [← hb2_eq, List.drop_eq_getElem_cons hidx2, hnil3]
        have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
          have h0 := hpre4 []; simp [hd2] at h0; exact h0
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
            (Pure.utf8ErrProp_of_eof (by omega) (by omega) htk hdr))
      · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs3
        have hidx3 : idx + 3 < inBytes.length := by have := of_decide_eq_false hhs3; omega
        ptsTo_focus inPtr (idx + 3) 1
        conv => arg 3; rw [utf8ReadSlice_one_getElem hidx3]
        generalize hb3_eq : (inBytes[idx + 3]'hidx3) = b3v
        sym_step
        rw [← hb3_eq]
        conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx3]
        ptsTo_unfocus inPtr
        sym_steps to 0x1b0
        have hd23 : inBytes.drop (idx + 2) = b2v :: b3v :: inBytes.drop ((idx + 3) + 1) := by
          rw [← hb2_eq, ← hb3_eq, List.drop_eq_getElem_cons hidx2,
              List.drop_eq_getElem_cons hidx3]
        sym_branch hlt3
        · rw [hb3_eq] at hlt3
          have hc3t : Pure.isCont b3v = true := by revert hlt3; utf8_byte8_decide b3v
          have htk4 : Pure.isUtf8 (inBytes.take ((idx + 3) + 1)) = true := by
            rw [show (idx + 3) + 1 = idx + 4 by omega]
            apply Pure.isUtf8_take_step htk
            rw [show (4 : Nat) = 2 + 2 from rfl, List.take_add, List.drop_drop, hd23]
            exact htake4 b2v b3v hc2t hc3t
          sym_steps to 0x02c
          conv => arg 3; simp only [← BitVec.ofNat_add]
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
            (hnext rb1 ((idx + 3) + 1) (by omega) (by omega) htk4 (fromUtf8Regs_step hr) rfl)
        · rw [hb3_eq] at hlt3
          have hc3f : Pure.isCont b3v = false := by revert hlt3; utf8_byte8_decide b3v
          have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
            intro tail; rw [hpre4 tail, hd23]; simp [hc2t, hc3f]
          sym_steps to 0x250
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
            (fromUtf8_err_250 hb (fromUtf8Regs_step hr) rfl
              (Pure.utf8ErrProp_of_irrec (by omega) htk hirr))

theorem fromUtf8_3byte_1d4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (hidx1 : idx + 1 < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hpre3 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
      match inBytes.drop (idx + 2) ++ tail with
      | [] => false
      | b2 :: r3 => Pure.isCont b2 && Pure.isUtf8 r3)
    (htake3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
      Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2]) = true)
    (hnext : ∀ (rbN : MachineRegs) (idxN : Nat),
      idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x02c#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x1d4#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
  have _hin_bnd := hb.in_bnd
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hr.hx0, hr.hx1, hx9]
  sym_steps to 0x1dc
  conv => arg 3; simp only [← BitVec.ofNat_add]
  sym_branch hhs2
  · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs2
    have hge2 : inBytes.length ≤ idx + 2 := of_decide_eq_true hhs2
    have hnil : inBytes.drop (idx + 2) = [] := List.drop_eq_nil_of_le (by omega)
    have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
      have h0 := hpre3 []; simp [hnil] at h0; exact h0
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
        (Pure.utf8ErrProp_of_eof (by omega) (by omega) htk hdr))
  · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs2
    have hidx2 : idx + 2 < inBytes.length := by have := of_decide_eq_false hhs2; omega
    ptsTo_focus inPtr (idx + 2) 1
    conv => arg 3; rw [utf8ReadSlice_one_getElem hidx2]
    generalize hb2_eq : (inBytes[idx + 2]'hidx2) = b2v
    sym_step
    rw [← hb2_eq]
    conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx2]
    ptsTo_unfocus inPtr
    sym_steps to 0x1e8
    have hd2 : inBytes.drop (idx + 2) = b2v :: inBytes.drop ((idx + 2) + 1) := by
      rw [← hb2_eq, List.drop_eq_getElem_cons hidx2]
    sym_branch hle2
    · rw [hb2_eq] at hle2
      have hc2t : Pure.isCont b2v = true := by revert hle2; utf8_byte8_decide b2v
      have htk3 : Pure.isUtf8 (inBytes.take ((idx + 2) + 1)) = true := by
        rw [show (idx + 2) + 1 = idx + 3 by omega]
        apply Pure.isUtf8_take_step htk
        rw [show (3 : Nat) = 2 + 1 from rfl, List.take_add, List.drop_drop, hd2]
        exact htake3 b2v hc2t
      sym_steps to 0x02c
      conv => arg 3; simp only [← BitVec.ofNat_add]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (hnext rb1 ((idx + 2) + 1) (by omega) (by omega) htk3 (fromUtf8Regs_step hr) rfl)
    · rw [hb2_eq] at hle2
      have hc2f : Pure.isCont b2v = false := by revert hle2; utf8_byte8_decide b2v
      have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
        intro tail; rw [hpre3 tail, hd2]; simp [hc2f]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_err_1ec hb (fromUtf8Regs_step hr) rfl
          (Pure.utf8ErrProp_of_irrec (by omega) htk hirr))

end VerifiedLibraries.RustStd

end
