/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Base
public import CaseStudies.Hashbrown.Proofs.Pure.CliModel
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutFmtWrite

/-!
# CLI Line Parsing & `Stdout` Formatting Helpers (`CaseStudies.Hashbrown.Proofs.CliHelpers`)

Layout-generic (`D16.A` — zero `*Placement.lean` imports) verification of the helper functions in
`hashbrown_cli`:
1. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`): byte-slice equality returning `1#64` iff `bsA == bsB`.
2. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`): niche-optimized `Option<&[u8]>` return matching
   `Pure.stripBytePrefix pfx bs`.
3. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`): indirect `Option<(&[u8], &[u8])>` return
   at `[x8]` matching `Pure.splitFirstByte 0x20#8 bs`.
4. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`): checked base-10 `u64` parser matching
   `Arm64.parseDecimalU64 bs`.
5. `parse_command` (`parseCommandAtom`, `@[fn_spec]`): 9-arm CLI command parser matching
   `Pure.parseCliCommand line` 1:1.
6. `core::fmt::write` literal fast path (`core_fmt_write_literal_stdout_ok`) and unified `StdoutCliOwn`
   state (`StdoutCliInvs`, `StdoutCliEnv`, `StdoutCliOwn`) across both cold-start (`sc = true`) and
   steady-state (`sc = false`) `Stdout`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-! ## 1. `.rodata` Atom Abbreviations, Static Placement, & Persistent Context -/

abbrev falseLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_1Atom
abbrev trueLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_2Atom
abbrev insertPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_3Atom
abbrev removePfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_4Atom
abbrev getPfxAtom : ObjDataAtom := hashbrown_cli_bin_cst4Atom
abbrev containsPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_6Atom
abbrev withCapPfxAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_7Atom
abbrev lenCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_8Atom
abbrev isEmptyCmdAtom : ObjDataAtom := hashbrown_cli_bin_cst8Atom
abbrev clearCmdAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_10Atom
abbrev invalidCmdMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_11Atom
abbrev noneLitAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_12Atom
abbrev lineTooLongMsgAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_13Atom
abbrev u64FmtTemplateAtom : ObjDataAtom := hashbrown_cli_bin_str1_1Atom

/-- Static symbol-to-atom and direct-call non-veneer conditions for `CliHelpers`. -/
structure CliHelpersPlacement (pl : LinkPlacement) : Prop where
  sym_bytes_eq : pl.symAddr bytesEqSym = pl.atomAddr bytesEqAtom.id := by decide
  sym_strip_prefix : pl.symAddr stripPrefixSym = pl.atomAddr stripPrefixAtom.id := by decide
  sym_split_once_space : pl.symAddr splitOnceSpaceSym = pl.atomAddr splitOnceSpaceAtom.id := by decide
  sym_parse_decimal_u64 : pl.symAddr parseDecimalU64Sym = pl.atomAddr parseDecimalU64Atom.id := by decide
  sym_parse_command : pl.symAddr parseCommandSym = pl.atomAddr parseCommandAtom.id := by decide
  sym_print_u64 : pl.symAddr printU64Sym = pl.atomAddr printU64Atom.id := by decide
  sym_print_bool : pl.symAddr printBoolSym = pl.atomAddr printBoolAtom.id := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  ven_strip_beq : pl.veneerAt stripPrefixAtom.id 0x24 = none := by decide
  ven_pc_sp_ins : pl.veneerAt parseCommandAtom.id 0x2c = none := by decide
  ven_pc_split : pl.veneerAt parseCommandAtom.id 0x38 = none := by decide
  ven_pc_dec_ik : pl.veneerAt parseCommandAtom.id 0x4c = none := by decide
  ven_pc_dec_iv : pl.veneerAt parseCommandAtom.id 0x60 = none := by decide
  ven_pc_sp_rem : pl.veneerAt parseCommandAtom.id 0x88 = none := by decide
  ven_pc_dec_rem : pl.veneerAt parseCommandAtom.id 0x90 = none := by decide
  ven_pc_sp_get : pl.veneerAt parseCommandAtom.id 0xb4 = none := by decide
  ven_pc_dec_get : pl.veneerAt parseCommandAtom.id 0xbc = none := by decide
  ven_pc_sp_con : pl.veneerAt parseCommandAtom.id 0xe0 = none := by decide
  ven_pc_dec_con : pl.veneerAt parseCommandAtom.id 0xe8 = none := by decide
  ven_pc_sp_wc : pl.veneerAt parseCommandAtom.id 0x110 = none := by decide
  ven_pc_dec_wc : pl.veneerAt parseCommandAtom.id 0x118 = none := by decide
  ven_pc_beq_len : pl.veneerAt parseCommandAtom.id 0x144 = none := by decide
  ven_pc_beq_emp : pl.veneerAt parseCommandAtom.id 0x168 = none := by decide
  ven_pc_beq_clr : pl.veneerAt parseCommandAtom.id 0x18c = none := by decide
  ven_print_u64 : pl.veneerAt printU64Atom.id 0x2c = none := by decide
  ven_print_bool_t : pl.veneerAt printBoolAtom.id 0x10 = none := by decide
  ven_print_bool_f : pl.veneerAt printBoolAtom.id 0x20 = none := by decide

/-- Persistent code and `.rodata` context for `CliHelpers`. -/
def CliHelpersCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded bytesEqAtom pl ∗
  CodeAtomLoaded stripPrefixAtom pl ∗
  CodeAtomLoaded splitOnceSpaceAtom pl ∗
  CodeAtomLoaded parseDecimalU64Atom pl ∗
  CodeAtomLoaded parseCommandAtom pl ∗
  CodeAtomLoaded printBoolAtom pl ∗
  CodeAtomLoaded printU64Atom pl ∗
  RODataAtomLoaded falseLitAtom pl ∗
  RODataAtomLoaded trueLitAtom pl ∗
  RODataAtomLoaded insertPfxAtom pl ∗
  RODataAtomLoaded removePfxAtom pl ∗
  RODataAtomLoaded getPfxAtom pl ∗
  RODataAtomLoaded containsPfxAtom pl ∗
  RODataAtomLoaded withCapPfxAtom pl ∗
  RODataAtomLoaded lenCmdAtom pl ∗
  RODataAtomLoaded isEmptyCmdAtom pl ∗
  RODataAtomLoaded clearCmdAtom pl ∗
  RODataAtomLoaded invalidCmdMsgAtom pl ∗
  RODataAtomLoaded noneLitAtom pl ∗
  RODataAtomLoaded lineTooLongMsgAtom pl ∗
  RODataAtomLoaded u64FmtTemplateAtom pl

instance instSepPersistentCliHelpersCodeCtx (pl : LinkPlacement) :
    SepPersistent (CliHelpersCodeCtx pl) := by
  unfold CliHelpersCodeCtx; infer_instance

/-- Extract `.discarded` read-only bytes and 64-bit upper address bound from a relocation-free
    `ObjDataAtom`. -/
theorem roDataAtom_ptsTo_and_bound (atom : ObjDataAtom) (pl : LinkPlacement)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  have hdup : RODataAtomLoaded atom pl ⊢ RODataAtomLoaded atom pl ∗ RODataAtomLoaded atom pl := by
    rw [← pers_dup (RODataAtomLoaded atom pl)]; exact Entails.rfl
  refine Entails.trans hdup (sepConj_mono ?_ (roDataAtomLoaded_noRelocs hnorel hlen))
  refine Entails.trans (roDataAtomLoaded_bounds atom pl) ?_
  apply pure_elim; rintro ⟨_hal, hbnd⟩
  apply pure_intro
  rw [hlen]
  have h48 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
  omega

/-- Introduce a relocation-free `.rodata` atom's bytes and 64-bit bound into a `Reaches` goal. -/
theorem reaches_with_roDataAtom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hk : (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (ptsTo (pl.atomAddr atom.id) .discarded atom.bytes ∗ (ctx ∗ P)) post) :
    Reaches onExit pc (ctx ∗ P) post := by
  have h1 : ctx ∗ P ⊢
      (⌜(pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ∗ (ctx ∗ P) := by
    conv => lhs; rw [pers_dup ctx]
    refine Entails.trans (Entails.of_eq (by ac_rfl : (ctx ∗ ctx) ∗ P = ctx ∗ (ctx ∗ P))) ?_
    exact sepConj_mono_left _ (Entails.trans hro (roDataAtom_ptsTo_and_bound atom pl hnorel hlen))
  refine Reaches.mono_pre h1 ?_
  rw [sepConj_assoc]
  exact Reaches.pure_left hk

/-! ## 2. `bytes_eq` (`bytesEqAtom`, `@[fn_spec]`) -/

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  by_cases hab : a = b
  · exact hab
  · rw [bne_iff_ne.mpr hab] at h; cases h

private theorem u8_eq_of_zext_beq (a b : BitVec 8)
    (h : (BitVec.zeroExtend 32 a == BitVec.zeroExtend 32 b) = true) :
    a = b := by
  have heq := congrArg BitVec.toNat (eq_of_beq h)
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := a.isLt; omega),
    BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by have := b.isLt; omega)] at heq
  exact BitVec.eq_of_toNat_eq heq

private theorem ptr_add1_len_le {ptr : BitVec 64} {b : BitVec 8} {rest : List (BitVec 8)}
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    (ptr + 1#64).toNat + rest.length ≤ 2 ^ 64 := by
  have hbnd1 : ptr.toNat + (rest.length + 1) ≤ 2 ^ 64 := hbnd
  rcases Nat.eq_zero_or_pos rest.length with hz | hpos
  · rw [hz]; have := (ptr + 1#64).isLt; omega
  · have hp : (ptr + 1#64).toNat = ptr.toNat + 1 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by change ptr.toNat + 1 < 2 ^ 64; omega)
    omega

private theorem list_beq_false_of_length_ne {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hne : xs.length ≠ ys.length) :
    (xs == ys) = false := by
  cases h : xs == ys
  · rfl
  · exfalso; exact hne (congrArg List.length (beq_iff_eq.mp h))

/-- AAPCS64 contract for `hashbrown_cli::bytes_eq(ptrA, bsA.length, ptrB, bsB.length) -> bool`. -/
def bytesEqSpec (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧
      rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = ptrB ∧
      rb.x3 = BitVec.ofNat 64 bsB.length ∧
      ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧
      bsA.length < 2 ^ 64 ∧
      ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧
      bsB.length < 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB
  post := fun _ rb' =>
    ⌜rb'.x0 = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
    ptsTo ptrA dqA bsA ∗
    ptsTo ptrB dqB bsB

#derive_abi_frames bytesEqSpec

private theorem ptsTo_cons_eq (ptr : BitVec 64) (dq : Dfrac) (b : BitVec 8) (rest : List (BitVec 8))
    (hbnd : ptr.toNat + (b :: rest).length ≤ 2 ^ 64) :
    ptsTo ptr dq (b :: rest) = (ptsToU8 ptr dq b ∗ ptsTo (ptr + 1#64) dq rest) := by
  have h1 : ([b] : List (BitVec 8)).length + rest.length ≤ 2 ^ 64 := by
    dsimp at hbnd ⊢; omega
  change ptsTo ptr dq ([b] ++ rest) = (ptsTo ptr dq [b] ∗ ptsTo (ptr + 1#64) dq rest)
  rw [ptsTo_append h1]
  rfl

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rc : MachineRegs} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rc ∗ R)
    (hk : ∀ rc0 : MachineRegs, rc0 = rc → Reaches onExit pc (regsOwn rc0 ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (hk rc rfl)

private theorem bytes_eq_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (rb0 : MachineRegs) (dqA dqB : Dfrac)
    (bsA bsB : List (BitVec 8)) (ptrA ptrB : BitVec 64) (rb : MachineRegs) (frame : SepProp)
    (hlen : bsA.length = bsB.length)
    (hbndA : ptrA.toNat + bsA.length ≤ 2 ^ 64)
    (hltA : bsA.length < 2 ^ 64)
    (hbndB : ptrB.toNat + bsB.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = ptrA)
    (hx1 : rb.x1 = BitVec.ofNat 64 bsA.length)
    (hx2 : rb.x2 = ptrB)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr bytesEqAtom.id + 0x08#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp 0 ∗
        (ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB ∗ frame))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (⌜rb'.x0 = (if bsA == bsB then 1#64 else 0#64)⌝ ∗
          ptsTo ptrA dqA bsA ∗ ptsTo ptrB dqB bsB ∗ frame)) := by
  induction bsA generalizing bsB ptrA ptrB rb frame with
  | nil =>
    have hbsB : bsB = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hbsB
    have hrb : rb = { rb with x0 := ptrA, x1 := 0#64, x2 := ptrB, x30 := rb0.x30 } := by
      cases rb; dsimp only at hx0 hx1 hx2 hx30; subst hx0 hx1 hx2 hx30; rfl
    rw [hrb]
    sym_steps 5
    dsimp only [BEq.beq, List.beq]
    rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    sym_ret
  | cons a restA ih =>
    cases bsB with
    | nil => simp at hlen
    | cons b restB =>
      have hlen' : restA.length = restB.length := Nat.succ.inj hlen
      have hltA' : restA.length + 1 < 2 ^ 64 := by dsimp at hltA; exact hltA
      have hne0 : BitVec.ofNat 64 (restA.length + 1) ≠ 0#64 := by
        intro heq
        have h := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA'] at h
        change restA.length + 1 = 0 at h
        omega
      have hbeq0 : (BitVec.ofNat 64 (restA.length + 1) == 0#64) = false :=
        beq_false_of_ne hne0
      have hsub1 : BitVec.ofNat 64 (restA.length + 1) - 1#64 = BitVec.ofNat 64 restA.length := by
        rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
      have hsplitA := ptsTo_cons_eq ptrA dqA a restA hbndA
      have hsplitB := ptsTo_cons_eq ptrB dqB b restB hbndB
      have hrb : rb =
          { rb with
            x0 := ptrA,
            x1 := BitVec.ofNat 64 (restA.length + 1),
            x2 := ptrB,
            x30 := rb0.x30 } := by
        cases rb; dsimp only at hx0 hx1 hx2 hx30; subst hx0 hx1 hx2 hx30; rfl
      rw [hrb]
      (conv => arg 3; rw [hsplitA, hsplitB])
      have hx8_zero :
          BitVec.zeroExtend 64 (BitVec.truncate 32
            (if (BitVec.ofNat 64 (restA.length + 1) != 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := by
        rw [bne_iff_ne.mpr hne0]; rfl
      sym_steps 2
      conv in (regsOwn _) => rw [hx8_zero]
      sym_branch _hcbz
      sym_steps 4
      sym_branch hcmp_ab
      · -- `a == b`: loop back to `+0x08`
        have hab : a = b := u8_eq_of_zext_beq a b hcmp_ab
        subst hab
        have hptrA' := ptr_add1_len_le hbndA
        have hptrB' := ptr_add1_len_le hbndB
        have hbeq_cons : ((a :: restA) == (a :: restB)) = (restA == restB) := by
          change (a == a && (restA == restB)) = (restA == restB)
          simp
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
        have hih := ih restB (ptrA + 1#64) (ptrB + 1#64) rc
          (ptsToU8 ptrA dqA a ∗ ptsToU8 ptrB dqB a ∗ frame)
          hlen' hptrA' (by omega) hptrB'
          (by subst hrc; rfl) (by subst hrc; exact hsub1) (by subst hrc; rfl) (by subst hrc; rfl)
          (by
            subst hrc
            rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
              hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
            exact ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
              hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩)
        refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hih)
        intro pc'
        apply sepConj_mono_right; apply sepExists_mono; intro rb'
        apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
        rw [hbeq_cons, hsplitA, hsplitB]
        sep_cancel
      · -- `a != b`: falls through to `+0x28: mov w0, w8; ret` with `w8 = 0`
        have hab_ne : a ≠ b := by
          intro hab; subst hab; simp at hcmp_ab
        have hbeq_false : ((a :: restA) == (b :: restB)) = false := by
          change (a == b && (restA == restB)) = false
          rw [beq_false_of_ne hab_ne]; rfl
        sym_steps 2
        (conv => arg 4; intro pc'; rw [hbeq_false, hsplitA, hsplitB])
        rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret

/-- `bytesEqAtom` satisfies `bytesEqSpec`. -/
theorem bytes_eq_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr bytesEqAtom.id) ctx
      (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [bytesEqSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = ptrA ∧ rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = ptrB ∧ rb.x3 = BitVec.ofNat 64 bsB.length ∧
      ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧ bsA.length < 2 ^ 64 ∧
      ptrB.toNat + bsB.length ≤ 2 ^ 64 ∧ bsB.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hbndA, hltA, hbndB, hltB⟩
  have hrb : rb =
      { rb with
        x0 := ptrA,
        x1 := BitVec.ofNat 64 bsA.length,
        x2 := ptrB,
        x3 := BitVec.ofNat 64 bsB.length } := by
    cases rb; dsimp only at hx0 hx1 hx2 hx3; subst hx0 hx1 hx2 hx3; rfl
  conv in (regsOwn rb) => rw [hrb]
  sym_steps 1
  sym_branch hne_len
  · -- `bsA.length ≠ bsB.length` -> `+0x30`
    have hlen_ne : bsA.length ≠ bsB.length := by
      intro heq; rw [heq] at hne_len; simp at hne_len
    sym_steps 3
    rw [list_beq_false_of_length_ne hlen_ne]
    sym_ret
  · -- `bsA.length = bsB.length` -> loop at `+0x08`
    have hlen_eq : bsA.length = bsB.length := by
      have hb := eq_of_bne_false hne_len
      have ht := congrArg BitVec.toNat hb
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltA,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltB] at ht
      exact ht
    have hih := bytes_eq_loop (onExit := onExit) hcode rb dqA dqB bsA bsB ptrA ptrB
      { rb with
        x0 := ptrA,
        x1 := BitVec.ofNat 64 bsA.length,
        x2 := ptrB,
        x3 := BitVec.ofNat 64 bsB.length,
        pstate := subPState (BitVec.ofNat 64 bsA.length) (BitVec.ofNat 64 bsB.length) } emp
      hlen_eq hbndA hltA hbndB rfl rfl rfl rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hih)
    intro pc'
    apply sepConj_mono_right; apply sepExists_mono; intro rb'
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    sep_cancel

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eq"]
theorem bytes_eq_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (ptrB : BitVec 64) (dqB : Dfrac) (bsB : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr bytesEqSym) ctx
      (bytesEqSpec ptrA dqA bsA ptrB dqB bsB) := by
  rw [hpl.sym_bytes_eq]
  exact bytes_eq_atom_ok ptrA dqA bsA ptrB dqB bsB hcode

/-! ## 3. `strip_prefix` (`stripPrefixAtom`, `@[fn_spec]`) -/

theorem stripBytePrefix_of_lt {pfx bs : List (BitVec 8)} (hlt : bs.length < pfx.length) :
    Pure.stripBytePrefix pfx bs = none := by
  induction pfx generalizing bs with
  | nil => simp at hlt
  | cons p ps ih =>
    cases bs with
    | nil => rfl
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix]
      split
      · exact ih (by dsimp at hlt; omega)
      · rfl

theorem stripBytePrefix_eq_if_take {pfx bs : List (BitVec 8)} (hle : pfx.length ≤ bs.length) :
    Pure.stripBytePrefix pfx bs =
      if bs.take pfx.length == pfx then some (bs.drop pfx.length) else none := by
  induction pfx generalizing bs with
  | nil => simp [Pure.stripBytePrefix]
  | cons p ps ih =>
    cases bs with
    | nil => simp at hle
    | cons b bs' =>
      dsimp only [Pure.stripBytePrefix, List.length_cons, List.take_succ_cons, List.drop_succ_cons]
      have hle' : ps.length ≤ bs'.length := by dsimp at hle; omega
      by_cases hpb : p = b
      · subst hpb
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [ih hle']
        have hbeq : ((p :: bs'.take ps.length) == (p :: ps)) = (bs'.take ps.length == ps) := by
          change (p == p && (bs'.take ps.length == ps)) = _
          simp
        simp only [hbeq]
        rfl
      · have hbp : (b == p) = false := beq_false_of_ne (Ne.symm hpb)
        have hpb' : (p == b) = false := beq_false_of_ne hpb
        have hbeq : ((b :: bs'.take ps.length) == (p :: ps)) = false := by
          change (b == p && (bs'.take ps.length == ps)) = false
          rw [hbp]; rfl
        simp only [hpb', hbeq, Bool.false_eq_true, ↓reduceIte]

/-- AAPCS64 contract for `hashbrown_cli::strip_prefix(bsPtr, bs.length, pfxPtr, pfx.length) -> Option<&[u8]>`. -/
def stripPrefixSpec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pfxPtr ∧
      rb.x3 = BitVec.ofNat 64 pfx.length ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧
      pfx.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx
  post := fun _ rb' =>
    ⌜match Pure.stripBytePrefix pfx bs with
      | some rest =>
        rb'.x0 = bsPtr + BitVec.ofNat 64 pfx.length ∧
        rb'.x0 ≠ 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 rest.length ∧
        rest = bs.drop pfx.length
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsTo pfxPtr dqPfx pfx

#derive_abi_frames stripPrefixSpec

attribute [local simp] bytesEqSpec_frameX16 bytesEqSpec_frameX30
  stripPrefixSpec_frameX16 stripPrefixSpec_frameX30

/-- `stripPrefixAtom` satisfies `stripPrefixSpec`. -/
theorem strip_prefix_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.atomAddr stripPrefixAtom.id) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  have hven := hpl.ven_strip_beq
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stripPrefixSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pfxPtr ∧ rb.x3 = BitVec.ofNat 64 pfx.length ∧
      bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
      pfxPtr.toNat + pfx.length ≤ 2 ^ 64 ∧ pfx.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hbs_ne0, hbs_lt64, hpfx_bnd, hpfx_lt64⟩
  have hrb : rb =
      { rb with
        x0 := bsPtr,
        x1 := BitVec.ofNat 64 bs.length,
        x2 := pfxPtr,
        x3 := BitVec.ofNat 64 pfx.length } := by
    cases rb; dsimp only at hx0 hx1 hx2 hx3; subst hx0 hx1 hx2 hx3; rfl
  conv in (regsOwn rb) => rw [hrb]
  sym_stack_alloc 48
  sym_steps 5
  sym_branch hblo
  · -- `bs.length < pfx.length` (`b.lo` taken to `+0x34`)
    have hlt_len : bs.length < pfx.length := by
      have h := BitVec.ult_iff_toNat_lt.mp hblo
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64] at h
      exact h
    sym_steps 5
    sym_stack_free
    rw [stripBytePrefix_of_lt hlt_len]
    sym_ret
  · -- `pfx.length ≤ bs.length`
    have hle_len : pfx.length ≤ bs.length := by
      have h := mt BitVec.lt_def.mpr (of_decide_eq_false hblo)
      simp only [BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpfx_lt64] at h
      omega
    have htake_len : (bs.take pfx.length).length = pfx.length :=
      List.length_take_of_le hle_len
    have hdrop_len : (bs.drop pfx.length).length = bs.length - pfx.length :=
      List.length_drop
    have hsplit : ptsTo bsPtr dqBs bs =
        (ptsTo bsPtr dqBs (bs.take pfx.length) ∗
          ptsTo (bsPtr + BitVec.ofNat 64 pfx.length) dqBs (bs.drop pfx.length)) := by
      conv => lhs; rw [← List.take_append_drop pfx.length bs]
      rw [ptsTo_append (by rw [htake_len, hdrop_len]; omega), htake_len]
    have hbeq_call := bytes_eq_atom_ok (onExit := onExit)
      bsPtr dqBs (bs.take pfx.length) pfxPtr dqPfx pfx hcode_beq
    have hsub_len :
        BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pfx.length =
          BitVec.ofNat 64 (bs.drop pfx.length).length := by
      apply BitVec.eq_of_toNat_eq
      have hb_le : BitVec.ofNat 64 pfx.length ≤ BitVec.ofNat 64 bs.length := by
        rw [BitVec.le_def]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hpfx_lt64, Nat.mod_eq_of_lt (by omega)]
        exact hle_len
      rw [BitVec.toNat_sub_of_le hb_le, hdrop_len]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpfx_lt64, Nat.mod_eq_of_lt (by omega)]
    (conv => arg 3; rw [hsplit])
    sym_steps 3
    norm_regs
    have hx1_take : BitVec.ofNat 64 pfx.length = BitVec.ofNat 64 (bs.take pfx.length).length := by
      rw [htake_len]
    (conv => arg 3; arg 2; arg 1; arg 1; arg 2; rw [hx1_take])
    sym_call hbeq_call
    rcases hcs with ⟨hx19_c, hx20_c, hx21_c, hx22_c, hx23_c, hx24_c, hx25_c, hx26_c,
      hx27_c, hx28_c, hx29_c, hsp_c,
      hd8_c, hd9_c, hd10_c, hd11_c, hd12_c, hd13_c, hd14_c, hd15_c⟩
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = (if bs.take pfx.length == pfx then 1#64 else 0#64))
      (by sep_frame)
    intro hx0_ret
    have hrb_ret : rb_ret =
        { rb_ret with
          x0 := if bs.take pfx.length == pfx then 1#64 else 0#64,
          x19 := BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pfx.length,
          x20 := BitVec.ofNat 64 pfx.length,
          x21 := bsPtr,
          sp := rb.sp - 48#64 } := by
      cases rb_ret; dsimp only at hx0_ret hx19_c hx20_c hx21_c hsp_c
      subst hx0_ret hx19_c hx20_c hx21_c hsp_c; rfl
    rw [hrb_ret, stripBytePrefix_eq_if_take hle_len]
    cases hmatch : bs.take pfx.length == pfx
    · -- Prefix mismatch (`x0 = 0#64`, `tbz` taken to `+0x34`)
      dsimp only [Bool.false_eq_true, ↓reduceIte]
      sym_branch _htbz
      sym_steps 5
      sym_stack_free
      (conv => arg 4; intro pc'; rw [hsplit])
      sym_ret
    · -- Prefix match (`x0 = 1#64`, `tbz` not taken)
      dsimp only [↓reduceIte]
      have hadd_ne0 : bsPtr + BitVec.ofNat 64 pfx.length ≠ 0#64 := by
        intro hz
        have h0 : bsPtr.toNat ≠ 0 := fun h => hbs_ne0 (BitVec.eq_of_toNat_eq h)
        have ht := congrArg BitVec.toNat hz
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt64,
          Nat.mod_eq_of_lt (by omega)] at ht
        change bsPtr.toNat + pfx.length = 0 at ht
        omega
      sym_branch _htbz
      sym_steps 6
      simp only [hsub_len]
      sym_stack_free
      (conv =>
        arg 4; intro pc'
        simp only [show bsPtr + BitVec.ofNat 64 pfx.length ≠ 0#64 from hadd_ne0, ne_eq, not_false_eq_true]
        rw [hsplit])
      sym_ret

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefix"]
theorem strip_prefix_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pfxPtr : BitVec 64) (dqPfx : Dfrac) (pfx : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl) :
    AbiCallOk onExit (pl.symAddr stripPrefixSym) ctx
      (stripPrefixSpec bsPtr dqBs bs pfxPtr dqPfx pfx) := by
  rw [hpl.sym_strip_prefix]
  exact strip_prefix_atom_ok bsPtr dqBs bs pfxPtr dqPfx pfx hpl hcode hcode_beq

/-! ## 4. `split_once_space` (`splitOnceSpaceAtom`, `@[fn_spec]`) -/

/-- 32-byte indirect return slot layout for `Option<(&[u8], &[u8])>` written by `split_once_space`. -/
def SplitOnceSlotOwn (outPtr bsPtr : BitVec 64)
    (res : Option (List (BitVec 8) × List (BitVec 8))) : SepProp :=
  match res with
  | none =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToUninit (outPtr + 8#64) 24
  | some (lhs, rhs) =>
    ptsToU64 outPtr .full bsPtr ∗
    ptsTo (outPtr + 8#64) .full
      (leBytes64 (BitVec.ofNat 64 lhs.length) ++
        leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1))) ∗
    ptsToU64 (outPtr + 24#64) .full (BitVec.ofNat 64 rhs.length)

/-- AAPCS64 contract for `hashbrown_cli::split_once_space(bsPtr, bs.length)` writing to `[x8]`. -/
def splitOnceSpaceSpec (outPtr bsPtr : BitVec 64) (dqBs : Dfrac)
    (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x8 = outPtr ∧
      bsPtr ≠ 0#64 ∧
      bsPtr.toNat + bs.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs ∗
    ptsToUninit outPtr 32
  post := fun _ _ =>
    ptsTo bsPtr dqBs bs ∗
    SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 bs)

#derive_abi_frames splitOnceSpaceSpec

theorem splitFirstByte_of_prefix_not_mem (sep : BitVec 8) :
    ∀ (pre suf : List (BitVec 8)),
      sep ∉ pre →
      Pure.splitFirstByte sep (pre ++ suf) =
        (Pure.splitFirstByte sep suf).map (fun p => (pre ++ p.1, p.2))
  | [], suf, _hnot => by
    dsimp only [List.nil_append]
    cases Pure.splitFirstByte sep suf <;> rfl
  | p :: ps, suf, hnot => by
    have hp : p ≠ sep := fun h => hnot (h ▸ List.Mem.head ps)
    have hps : sep ∉ ps := fun h => hnot (List.Mem.tail p h)
    dsimp only [List.cons_append, Pure.splitFirstByte]
    simp only [beq_false_of_ne hp, Bool.false_eq_true, ↓reduceIte]
    rw [splitFirstByte_of_prefix_not_mem sep ps suf hps]
    cases Pure.splitFirstByte sep suf <;> rfl

private theorem mvn_add_rest_len {p r : Nat} (hlt : p + 1 + r < 2 ^ 64) :
    ~~~(BitVec.ofNat 64 p) + BitVec.ofNat 64 (p + 1 + r) = BitVec.ofNat 64 r := by
  apply BitVec.eq_of_toNat_eq
  have hp : (BitVec.ofNat 64 p).toNat = p := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hpr : (BitVec.ofNat 64 (p + 1 + r)).toNat = p + 1 + r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have hr : (BitVec.ofNat 64 r).toNat = r := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_not, hp, hpr, hr]
  have hsum : 2 ^ 64 - 1 - p + (p + 1 + r) = 2 ^ 64 + r := by omega
  rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private theorem outPtr_32_slots_rearrange (outPtr p0 p1 p2 p3 : BitVec 64)
    (hout : outPtr.toNat + 32 ≤ 2 ^ 64) :
    (ptsTo outPtr .full (leBytes64 p0 ++ leBytes64 p1) ∗
      ptsTo (outPtr + 16#64) .full (leBytes64 p2 ++ leBytes64 p3)) =
    (ptsToU64 outPtr .full p0 ∗
      ptsTo (outPtr + 8#64) .full (leBytes64 p1 ++ leBytes64 p2) ∗
      ptsToU64 (outPtr + 24#64) .full p3) := by
  unfold ptsToU64
  have h1 : ptsTo outPtr .full (leBytes64 p0 ++ leBytes64 p1) =
      (ptsTo outPtr .full (leBytes64 p0) ∗ ptsTo (outPtr + 8#64) .full (leBytes64 p1)) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl
  have h2 : ptsTo (outPtr + 16#64) .full (leBytes64 p2 ++ leBytes64 p3) =
      (ptsTo (outPtr + 16#64) .full (leBytes64 p2) ∗
        ptsTo (outPtr + 24#64) .full (leBytes64 p3)) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    have h24 : (outPtr + 16#64) + 8#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    change (ptsTo (outPtr + 16#64) .full (leBytes64 p2) ∗
      ptsTo ((outPtr + 16#64) + 8#64) .full (leBytes64 p3)) = _
    rw [h24]
  have h3 : ptsTo (outPtr + 8#64) .full (leBytes64 p1 ++ leBytes64 p2) =
      (ptsTo (outPtr + 8#64) .full (leBytes64 p1) ∗
        ptsTo (outPtr + 16#64) .full (leBytes64 p2)) := by
    rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
    have h16 : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    change (ptsTo (outPtr + 8#64) .full (leBytes64 p1) ∗
      ptsTo ((outPtr + 8#64) + 8#64) .full (leBytes64 p2)) = _
    rw [h16]
  have _ := hout
  rw [h1, h2, h3]; ac_rfl

private theorem splitOnceSlotOwn_some_eq (outPtr bsPtr : BitVec 64)
    (lhs rhs : List (BitVec 8)) (hout : outPtr.toNat + 32 ≤ 2 ^ 64) :
    SplitOnceSlotOwn outPtr bsPtr (some (lhs, rhs)) =
      (ptsTo outPtr .full (leBytes64 bsPtr ++ leBytes64 (BitVec.ofNat 64 lhs.length)) ∗
        ptsTo (outPtr + 16#64) .full
          (leBytes64 (bsPtr + BitVec.ofNat 64 (lhs.length + 1)) ++
            leBytes64 (BitVec.ofNat 64 rhs.length))) := by
  dsimp only [SplitOnceSlotOwn]
  exact (outPtr_32_slots_rearrange outPtr bsPtr (BitVec.ofNat 64 lhs.length)
    (bsPtr + BitVec.ofNat 64 (lhs.length + 1)) (BitVec.ofNat 64 rhs.length) hout).symm

private theorem u8_eq_space_of_beq (b : BitVec 8)
    (h : (BitVec.zeroExtend 32 b == BitVec.truncate 32 32#64) = true) :
    b = 0x20#8 := by
  revert h b; decide

private theorem split_once_space_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl)
    (rb0 : MachineRegs) (outPtr bsPtr : BitVec 64) (dqBs : Dfrac)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (suf pre : List (BitVec 8)) (rb : MachineRegs)
    (hsuf : suf ≠ [])
    (hnot : 0x20#8 ∉ pre)
    (hbnd : bsPtr.toNat + (pre ++ suf).length < 2 ^ 64)
    (hx0 : rb.x0 = bsPtr)
    (hx1 : rb.x1 = BitVec.ofNat 64 (pre ++ suf).length)
    (hx8 : rb.x8 = outPtr)
    (hx9 : rb.x9 = BitVec.ofNat 64 pre.length)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr splitOnceSpaceAtom.id + 0x08#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp 0 ∗
        (ptsTo bsPtr dqBs (pre ++ suf) ∗ ptsToUninit outPtr 32))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (ptsTo bsPtr dqBs (pre ++ suf) ∗
          SplitOnceSlotOwn outPtr bsPtr (Pure.splitFirstByte 0x20#8 (pre ++ suf)))) := by
  induction suf generalizing pre rb with
  | nil => exact absurd rfl hsuf
  | cons b rest ih =>
    have hlen_tot : (pre ++ b :: rest).length = pre.length + 1 + rest.length := by
      simp [List.length_append]; omega
    have hsplit_bs : ptsTo bsPtr dqBs (pre ++ b :: rest) =
        (ptsTo bsPtr dqBs pre ∗
          ptsToU8 (bsPtr + BitVec.ofNat 64 pre.length) dqBs b ∗
          ptsTo (bsPtr + BitVec.ofNat 64 (pre.length + 1)) dqBs rest) := by
      have h1 : pre ++ b :: rest = pre ++ ([b] ++ rest) := rfl
      rw [h1, ptsTo_append (by simp; omega),
        ptsTo_append (by change 1 + rest.length ≤ 2 ^ 64; omega)]
      have hadd1 : (bsPtr + BitVec.ofNat 64 pre.length) + 1#64 =
          bsPtr + BitVec.ofNat 64 (pre.length + 1) := by
        rw [BitVec.add_assoc]; congr 1
        exact (BitVec.ofNat_add pre.length 1).symm
      change (ptsTo bsPtr dqBs pre ∗
        (ptsToU8 (bsPtr + BitVec.ofNat 64 pre.length) dqBs b ∗
          ptsTo ((bsPtr + BitVec.ofNat 64 pre.length) + 1#64) dqBs rest)) = _
      rw [hadd1]
    have hrb : rb =
        { rb with
          x0 := bsPtr,
          x1 := BitVec.ofNat 64 (pre ++ b :: rest).length,
          x8 := outPtr,
          x9 := BitVec.ofNat 64 pre.length,
          x30 := rb0.x30 } := by
      cases rb; dsimp only at hx0 hx1 hx8 hx9 hx30; subst hx0 hx1 hx8 hx9 hx30; rfl
    rw [hrb]
    (conv => arg 3; rw [hsplit_bs])
    sym_steps 2
    sym_branch hbeq_sp
    · -- `b == 0x20#8`: jumps to `+0x28`
      have hb_eq : b = 0x20#8 := u8_eq_space_of_beq b hbeq_sp
      subst hb_eq
      have hsfb : Pure.splitFirstByte 0x20#8 (pre ++ 0x20#8 :: rest) = some (pre, rest) := by
        rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre (0x20#8 :: rest) hnot]
        simp [Pure.splitFirstByte]
      have hout16_al : (outPtr + 16#64).toNat % 8 = 0 := by
        have h16 : (outPtr + 16#64).toNat = outPtr.toNat + 16 := by
          rw [BitVec.toNat_add]
          exact Nat.mod_eq_of_lt (by change outPtr.toNat + 16 < 2 ^ 64; omega)
        rw [h16]; omega
      have huninit32 : ptsToUninit outPtr 32 =
          (ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 16) :=
        ptsToUninit_add (addr := outPtr) (m := 16) (n := 16) (by decide)
      have hp2 : ~~~(BitVec.ofNat 64 pre.length) +
          BitVec.ofNat 64 (pre.length + (rest.length + 1)) = BitVec.ofNat 64 rest.length := by
        have heq : pre.length + (rest.length + 1) = pre.length + 1 + rest.length := by omega
        rw [heq]
        exact mvn_add_rest_len (by rw [hlen_tot] at hbnd; omega)
      sym_steps 1
      sym_branch hbhs
      · sym_branch hbne
        · (conv => arg 3; rw [huninit32])
          sym_steps 7
          (conv =>
            arg 4; intro pc'
            rw [hsfb, hsplit_bs, splitOnceSlotOwn_some_eq outPtr bsPtr pre rest hout_bnd])
          simp only [List.length_append, List.length_cons, hp2]
          rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
            hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
          sym_ret
        · exfalso
          have ht := congrArg BitVec.toNat (eq_of_bne_false hbne)
          simp only [BitVec.toNat_ofNat] at ht
          rw [Nat.mod_eq_of_lt (by rw [hlen_tot] at hbnd; omega),
            Nat.mod_eq_of_lt (by rw [hlen_tot] at hbnd; omega)] at ht
          omega
      · exfalso
        have hnot_le := of_decide_eq_false hbhs
        apply hnot_le
        rw [BitVec.le_def]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by rw [hlen_tot] at hbnd; omega),
          Nat.mod_eq_of_lt (by rw [hlen_tot] at hbnd; omega)]
        omega
    · -- `b != 0x20#8`: `add x9, x9, #1; cmp x1, x9; b.ne +0x08`
      have hb_ne : b ≠ 0x20#8 := by
        intro heq; subst heq; simp at hbeq_sp
      have hnot' : 0x20#8 ∉ pre ++ [b] := by
        intro hm
        rcases List.mem_append.mp hm with hm1 | hm2
        · exact hnot hm1
        · simp only [List.mem_singleton] at hm2; exact hb_ne hm2.symm
      have hx9_add : BitVec.ofNat 64 pre.length + 1#64 =
          BitVec.ofNat 64 (pre ++ [b]).length := by
        rw [List.length_append, List.length_singleton]
        exact (BitVec.ofNat_add pre.length 1).symm
      sym_steps 2
      sym_branch hbne_end
      · -- `rest ≠ []`: jump back to `+0x08`
        cases rest with
        | nil =>
          exfalso
          have hne := bne_iff_ne.mp hbne_end
          apply hne
          rw [hx9_add]
          congr 1; simp [List.length_append]
        | cons b' rest' =>
          have hassoc : (pre ++ [b]) ++ (b' :: rest') = pre ++ (b :: b' :: rest') := by simp
          have hih := ih (pre ++ [b])
            { rb with
              x0 := bsPtr,
              x1 := BitVec.ofNat 64 (pre ++ b :: b' :: rest').length,
              x8 := outPtr,
              x9 := BitVec.ofNat 64 pre.length + 1#64,
              x10 := BitVec.zeroExtend 64 b,
              x30 := rb0.x30,
              pstate := subPState
                (BitVec.ofNat 64 (pre.length + ((b' :: rest').length + 1)))
                (BitVec.ofNat 64 pre.length + 1#64) }
            (List.cons_ne_nil _ _) hnot' (by rw [hassoc]; exact hbnd)
            rfl (by dsimp only; congr 1; simp [List.length_append]) rfl hx9_add rfl (by
              rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
                hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
              exact ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
                hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩)
          rw [hassoc] at hih
          refine Reaches.mono_pre ?_ hih
          rw [hsplit_bs]; sep_cancel
      · -- `rest = []`: falls through to `+0x20: str xzr, [x8]; ret`
        have hbnd1 : bsPtr.toNat + (pre.length + 1 + rest.length) < 2 ^ 64 := by
          rw [← hlen_tot]; exact hbnd
        have hrest_nil : rest = [] := by
          have heq := eq_of_bne_false hbne_end
          rw [hx9_add] at heq
          have ht := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, List.length_append, List.length_singleton] at ht
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
          have h0 : rest.length = 0 := by omega
          exact List.eq_nil_of_length_eq_zero h0
        subst hrest_nil
        have hsfb_none : Pure.splitFirstByte 0x20#8 (pre ++ [b]) = none := by
          rw [splitFirstByte_of_prefix_not_mem 0x20#8 pre [b] hnot]
          simp [Pure.splitFirstByte, beq_false_of_ne hb_ne]
        have huninit8 : ptsToUninit outPtr 32 =
            (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 24) :=
          ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)
        (conv => arg 3; rw [huninit8])
        sym_steps 2
        (conv => arg 4; intro pc'; rw [hsfb_none, hsplit_bs]; dsimp only [SplitOnceSlotOwn])
        simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
        rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret

/-- `splitOnceSpaceAtom` satisfies `splitOnceSpaceSpec`. -/
theorem split_once_space_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.atomAddr splitOnceSpaceAtom.id) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [splitOnceSpaceSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x8 = outPtr ∧
      bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 32 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx8, _hbs_ne0, hbs_lt64, hout_al, hout_bnd⟩
  have hrb : rb = { rb with x0 := bsPtr, x1 := BitVec.ofNat 64 bs.length, x8 := outPtr } := by
    cases rb; dsimp only at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl
  conv in (regsOwn rb) => rw [hrb]
  cases bs with
  | nil =>
    have huninit8 : ptsToUninit outPtr 32 =
        (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 24) :=
      ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)
    (conv => arg 3; rw [huninit8])
    sym_steps 3
    dsimp only [Pure.splitFirstByte, SplitOnceSlotOwn]
    sym_ret
  | cons b rest =>
    have hlt' : rest.length + 1 < 2 ^ 64 := by dsimp at hbs_lt64; omega
    have hne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      apply beq_false_of_ne; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at ht
      change rest.length + 1 = 0 at ht
      omega
    sym_branch _hcbz
    sym_steps 1
    refine Reaches.mono_pre ?_
      (split_once_space_loop (onExit := onExit) hcode rb outPtr bsPtr dqBs
        hout_al hout_bnd (b :: rest) []
        { rb with
          x0 := bsPtr,
          x1 := BitVec.ofNat 64 (b :: rest).length,
          x8 := outPtr,
          x9 := 0#64 }
        (List.cons_ne_nil _ _) (by simp) (by dsimp at hbs_lt64 ⊢; exact hbs_lt64)
        rfl rfl rfl rfl rfl
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    dsimp only [List.nil_append]; sep_cancel

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_space"]
theorem split_once_space_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl) :
    AbiCallOk onExit (pl.symAddr splitOnceSpaceSym) ctx
      (splitOnceSpaceSpec outPtr bsPtr dqBs bs) := by
  rw [hpl.sym_split_once_space]
  exact split_once_space_atom_ok outPtr bsPtr dqBs bs hcode

/-! ## 5. `parse_decimal_u64` (`parseDecimalU64Atom`, `@[fn_spec]`) -/

private def decimalStep (acc : Nat) (b : BitVec 8) : Option Nat :=
  if 0x30#8 ≤ b && b ≤ 0x39#8 then
    some (acc * 10 + (b.toNat - 0x30))
  else none

private def parseDecimalLoop (acc : BitVec 64) : List (BitVec 8) → Option (BitVec 64)
  | [] => some acc
  | b :: rest =>
    if 0x30#8 ≤ b && b ≤ 0x39#8 then
      let next := acc.toNat * 10 + (b.toNat - 0x30)
      if next < 2 ^ 64 then
        parseDecimalLoop (BitVec.ofNat 64 next) rest
      else none
    else none

private theorem foldlM_decimalStep_ge (acc : Nat) (rest : List (BitVec 8)) :
    ∀ {n : Nat}, List.foldlM decimalStep acc rest = some n → acc ≤ n := by
  induction rest generalizing acc with
  | nil =>
    intro n h
    injection h with h'
    omega
  | cons b rest' ih =>
    intro n h
    change (decimalStep acc b >>= fun y => List.foldlM decimalStep y rest') = some n at h
    unfold decimalStep at h
    split at h
    · change List.foldlM decimalStep (acc * 10 + (b.toNat - 0x30)) rest' = some n at h
      have hge := ih _ h
      omega
    · cases h

private theorem parseDecimalLoop_eq_foldlM (acc : BitVec 64) (rest : List (BitVec 8)) :
    (match List.foldlM decimalStep acc.toNat rest with
     | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
     | none => none) = parseDecimalLoop acc rest := by
  induction rest generalizing acc with
  | nil =>
    change (if acc.toNat < 2 ^ 64 then some (BitVec.ofNat 64 acc.toNat) else none) = some acc
    simp only [acc.isLt, ↓reduceIte, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | cons b rest' ih =>
    dsimp only [parseDecimalLoop]
    change (match (decimalStep acc.toNat b >>= fun y => List.foldlM decimalStep y rest') with
            | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
            | none => none) = _
    unfold decimalStep
    by_cases hdig : (0x30#8 ≤ b && b ≤ 0x39#8) = true
    · simp only [hdig, ↓reduceIte]
      change (match List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
              | some n => if n < 2 ^ 64 then some (BitVec.ofNat 64 n) else none
              | none => none) = _
      by_cases hlt : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64
      · simp only [hlt, ↓reduceIte]
        have hmod : (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))).toNat =
            acc.toNat * 10 + (b.toNat - 0x30) := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
        rw [← ih (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))), hmod]
      · simp only [hlt, ↓reduceIte]
        cases hfm : List.foldlM decimalStep (acc.toNat * 10 + (b.toNat - 0x30)) rest' with
        | none => rfl
        | some n =>
          have hge := foldlM_decimalStep_ge _ _ hfm
          have hnot : ¬ n < 2 ^ 64 := by omega
          simp only [hnot, ↓reduceIte]
    · have hdig_f : (0x30#8 ≤ b && b ≤ 0x39#8) = false :=
        Bool.eq_false_iff.mpr hdig
      simp only [hdig_f, Bool.false_eq_true, ↓reduceIte]
      rfl

private theorem parseDecimalU64_cons_eq_loop (b : BitVec 8) (rest : List (BitVec 8)) :
    Arm64.parseDecimalU64 (b :: rest) = parseDecimalLoop 0#64 (b :: rest) := by
  unfold Arm64.parseDecimalU64 Arm64.parseDecimalUInt Arm64.parseDecimalNat
  dsimp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  exact parseDecimalLoop_eq_foldlM 0#64 (b :: rest)

private theorem subDigit32_toNat (b : BitVec 8) :
    (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64).toNat =
      (b.toNat + (2 ^ 32 - 48)) % 2 ^ 32 := by
  have hb32 : b.toNat < 2 ^ 32 := by have := b.isLt; omega
  rw [show BitVec.truncate 32 48#64 = 48#32 from rfl,
    BitVec.toNat_sub, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt hb32, show (48#32).toNat = 48 from rfl, Nat.add_comm (2 ^ 32 - 48)]

private theorem isDigit_false_of_hi (b : BitVec 8)
    (hhi : decide (BitVec.truncate 32 9#64 < BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) = true) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = false := by
  have hlt : 9 < (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64).toNat := by
    have hd := of_decide_eq_true hhi
    rwa [BitVec.lt_def] at hd
  rw [subDigit32_toNat] at hlt
  have hb256 : b.toNat < 256 := b.isLt
  apply Bool.eq_false_iff.mpr
  intro hboth
  rcases Bool.and_eq_true_iff.mp hboth with ⟨hle1, hle2⟩
  have h1 : 0x30 ≤ b.toNat := by simpa [BitVec.le_def] using hle1
  have h2 : b.toNat ≤ 0x39 := by simpa [BitVec.le_def] using hle2
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hlt
  omega

private theorem isDigit_true_and_uxtb_of_not_hi (b : BitVec 8)
    (hnhi : decide (BitVec.truncate 32 9#64 < BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) = false) :
    (0x30#8 ≤ b && b ≤ 0x39#8) = true ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64)))).toNat = b.toNat - 0x30 := by
  have hle9 : (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64).toNat ≤ 9 := by
    have hd := of_decide_eq_false hnhi
    rw [BitVec.lt_def] at hd
    change ¬ 9 < _ at hd
    omega
  rw [subDigit32_toNat] at hle9
  have hb256 : b.toNat < 256 := b.isLt
  have hge30 : 0x30 ≤ b.toNat := by
    apply Classical.byContradiction
    intro hlt30
    have hlt : b.toNat + (2 ^ 32 - 48) < 2 ^ 32 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hle9
    omega
  have hsum : b.toNat + (2 ^ 32 - 48) = 2 ^ 32 + (b.toNat - 48) := by omega
  have hmod : (2 ^ 32 + (b.toNat - 48)) % 2 ^ 32 = b.toNat - 48 := by
    rw [Nat.add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hsum, hmod] at hle9
  have hle39 : b.toNat ≤ 0x39 := by omega
  refine ⟨?_, ?_⟩
  · apply Bool.and_eq_true_iff.mpr
    exact ⟨by simpa [BitVec.le_def] using hge30, by simpa [BitVec.le_def] using hle39⟩
  · have hd32 : (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64).toNat = b.toNat - 48 := by
      rw [subDigit32_toNat, hsum, hmod]
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, hd32,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem umulh10_eq_zero_iff (acc : BitVec 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64) = 0#64 ↔
      acc.toNat * 10 < 2 ^ 64 := by
  have hacc : acc.toNat < 2 ^ 64 := acc.isLt
  have hpow : (2 : Nat) ^ 64 * 10 ≤ 2 ^ 128 := by decide
  have hacc128 : acc.toNat < 2 ^ 128 := by omega
  have hprod_lt : acc.toNat * 10 < 2 ^ 128 := by omega
  have hmul : (BitVec.zeroExtend 128 acc * 10#128).toNat = acc.toNat * 10 := by
    rw [BitVec.toNat_mul, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt hacc128, show (10#128).toNat = 10 from rfl, Nat.mod_eq_of_lt hprod_lt]
  have hshr : (BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64)).toNat =
      (acc.toNat * 10) / 2 ^ 64 := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, hmul,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro hz
    have ht := congrArg BitVec.toNat hz
    rw [hshr] at ht
    change (acc.toNat * 10) / 2 ^ 64 = 0 at ht
    omega
  · intro hlt
    apply BitVec.eq_of_toNat_eq
    rw [hshr]
    change (acc.toNat * 10) / 2 ^ 64 = 0
    exact Nat.div_eq_of_lt hlt

private theorem mul10_shift_toNat_of_lt (acc : BitVec 64) (hlt : acc.toNat * 10 < 2 ^ 64) :
    (((acc + (acc <<< 2)) <<< 1)).toNat = acc.toNat * 10 := by
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hsh2 : acc.toNat <<< 2 = acc.toNat * 4 := Nat.shiftLeft_eq acc.toNat 2
  have h4 : acc.toNat * 4 < 2 ^ 64 := by omega
  have h5 : acc.toNat + acc.toNat * 4 < 2 ^ 64 := by omega
  rw [hsh2, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5, Nat.shiftLeft_eq]
  have h10 : (acc.toNat + acc.toNat * 4) * 2 ^ 1 = acc.toNat * 10 := by omega
  rw [h10, Nat.mod_eq_of_lt hlt]

private theorem ubfm_lsl1_eq (x : BitVec 64) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then x <<< 1
     else (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) = x <<< 1 := rfl

/-- AAPCS64 contract for `hashbrown_cli::parse_decimal_u64(bsPtr, bs.length) -> Option<u64>`. -/
def parseDecimalU64Spec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs
  post := fun _ rb' =>
    ⌜match Arm64.parseDecimalU64 bs with
      | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs

#derive_abi_frames parseDecimalU64Spec

private theorem parse_decimal_u64_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (rb0 : MachineRegs) (dqBs : Dfrac)
    (bs : List (BitVec 8)) (ptr acc : BitVec 64) (rb : MachineRegs) (frame : SepProp)
    (hbnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hlt : bs.length < 2 ^ 64)
    (hx0 : rb.x0 = ptr)
    (hx1 : rb.x1 = acc)
    (hx8 : rb.x8 = BitVec.ofNat 64 bs.length)
    (hx10 : rb.x10 = 10#64)
    (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr parseDecimalU64Atom.id + 0x10#64)
      (ctx ∗ regsOwn rb ∗ StackBelow rb0.sp 0 ∗ (ptsTo ptr dqBs bs ∗ frame))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (⌜match parseDecimalLoop acc bs with
          | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
          | none => rb'.x0 = 0#64⌝ ∗
          ptsTo ptr dqBs bs ∗ frame)) := by
  induction bs generalizing ptr acc rb frame with
  | nil =>
    have hrb : rb = { rb with x0 := ptr, x1 := acc, x8 := 0#64, x10 := 10#64, x30 := rb0.x30 } := by
      cases rb; dsimp only at hx0 hx1 hx8 hx10 hx30; subst hx0 hx1 hx8 hx10 hx30; rfl
    rw [hrb]
    sym_branch _hcbz
    sym_steps 2
    dsimp only [parseDecimalLoop]
    rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    sym_ret
  | cons b rest ih =>
    have hlt' : rest.length + 1 < 2 ^ 64 := by dsimp at hlt; exact hlt
    have hne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      apply beq_false_of_ne; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at ht
      change rest.length + 1 = 0 at ht
      omega
    have hsub1 : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by
      rw [BitVec.ofNat_add, show BitVec.ofNat 64 1 = 1#64 from rfl, BitVec.add_sub_cancel]
    have hsplit := ptsTo_cons_eq ptr dqBs b rest hbnd
    have hrb : rb =
        { rb with
          x0 := ptr,
          x1 := acc,
          x8 := BitVec.ofNat 64 (rest.length + 1),
          x10 := 10#64,
          x30 := rb0.x30 } := by
      cases rb; dsimp only at hx0 hx1 hx8 hx10 hx30; subst hx0 hx1 hx8 hx10 hx30; rfl
    rw [hrb]
    (conv => arg 3; rw [hsplit])
    sym_branch _hcbz
    sym_steps 3
    sym_branch hhi
    · -- Non-digit byte: `b.hi` jumps to `+0x54: mov x9, xzr; mov x0, x9; ret`
      have hndig := isDigit_false_of_hi b hhi
      sym_steps 2
      (conv =>
        arg 4; intro pc'
        dsimp only [parseDecimalLoop]
        simp only [hndig, Bool.false_eq_true, ↓reduceIte]
        rw [hsplit])
      rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      sym_ret
    · -- Valid ASCII digit `'0'..'9'`
      obtain ⟨hdig, huxtb⟩ := isDigit_true_and_uxtb_of_not_hi b hhi
      sym_steps 8
      conv in (regsOwn _) => rw [ubfm_lsl1_eq (acc + acc <<< 2)]
      by_cases hmul : acc.toNat * 10 < 2 ^ 64
      · -- `umulh == 0`, so `w12 = 0` and `+0x44: tbnz w12, #0` falls through to `+0x48`
        have humul0 : BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64) = 0#64 :=
          (umulh10_eq_zero_iff acc).mpr hmul
        have hx12_z :
            BitVec.zeroExtend 64 (BitVec.truncate 32
              (if (0#64 == BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64)) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := by
          rw [humul0]; rfl
        conv in (regsOwn _) => rw [hx12_z]
        sym_branch _htbnz12
        sym_steps 1
        have hx13_nat : (((acc + (acc <<< 2)) <<< 1)).toNat = acc.toNat * 10 :=
          mul10_shift_toNat_of_lt acc hmul
        by_cases hadd : acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64
        · -- No `adds` carry-out: `w11 = 0`, `+0x4c: tbz w11, #0` loops back to `+0x10`
          have hdec_lt :
              decide ((((acc + acc <<< 2) <<< 1).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
                  (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64)))).toNat <
                18446744073709551616)) = true := by
            rw [hx13_nat, huxtb]
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            exact decide_eq_true (by omega)
          have hx11_z :
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (if decide ((((acc + acc <<< 2) <<< 1).toNat +
                    (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
                      (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64)))).toNat <
                    18446744073709551616)) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 0#64 := by
            rw [hdec_lt]; rfl
          conv in (regsOwn _) => rw [hx11_z]
          sym_branch _htbz11
          have hx1_eq :
              ((acc + acc <<< 2) <<< 1) +
                BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
                  (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64))) =
              BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30)) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, hx13_nat, huxtb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hadd]
          have hptr' := ptr_add1_len_le hbnd
          refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
          have hih := ih (ptr + 1#64) (BitVec.ofNat 64 (acc.toNat * 10 + (b.toNat - 0x30))) rc
            (ptsToU8 ptr dqBs b ∗ frame)
            hptr' (by omega)
            (by subst hrc; rfl)
            (by subst hrc; exact hx1_eq)
            (by subst hrc; exact hsub1)
            (by subst hrc; rfl)
            (by subst hrc; rfl)
            (by
              subst hrc
              rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
                hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
              exact ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
                hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩)
          refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hih)
          intro pc'
          apply sepConj_mono_right; apply sepExists_mono; intro rb'
          apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
          dsimp only [parseDecimalLoop]
          simp only [hdig, hadd, ↓reduceIte]
          rw [hsplit]
          sep_cancel
        · -- `adds` overflow (`2 ^ 64 ≤ next`): `w11 = 1`, falls through `+0x4c -> +0x50 -> +0x58`
          have hdec_lt :
              decide ((((acc + acc <<< 2) <<< 1).toNat +
                (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
                  (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64)))).toNat <
                18446744073709551616)) = false := by
            rw [hx13_nat, huxtb]
            have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
            exact decide_eq_false (by omega)
          have hx11_one :
              BitVec.zeroExtend 64 (BitVec.truncate 32
                (if decide ((((acc + acc <<< 2) <<< 1).toNat +
                    (BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.zeroExtend 64
                      (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64)))).toNat <
                    18446744073709551616)) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
            rw [hdec_lt]; rfl
          conv in (regsOwn _) => rw [hx11_one]
          sym_branch _htbz11
          sym_steps 2
          (conv =>
            arg 4; intro pc'
            dsimp only [parseDecimalLoop]
            simp only [hdig, hadd, ↓reduceIte]
            rw [hsplit])
          rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
            hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
          sym_ret
      · -- `umulh != 0` (`2 ^ 64 ≤ acc * 10`): `w12 = 1`, `+0x44: tbnz w12, #0` jumps to `+0x58`
        have humul_ne : BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64) ≠ 0#64 :=
          fun hz => hmul ((umulh10_eq_zero_iff acc).mp hz)
        have hbeq_false :
            (0#64 == BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64)) = false :=
          beq_false_of_ne humul_ne.symm
        have hx12_one :
            BitVec.zeroExtend 64 (BitVec.truncate 32
              (if (0#64 == BitVec.truncate 64 ((BitVec.zeroExtend 128 acc * 10#128) >>> 64)) = true then
                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := by
          rw [hbeq_false]; rfl
        conv in (regsOwn _) => rw [hx12_one]
        sym_branch _htbnz12
        sym_steps 1
        have hnot_add : ¬ (acc.toNat * 10 + (b.toNat - 0x30) < 2 ^ 64) := by omega
        (conv =>
          arg 4; intro pc'
          dsimp only [parseDecimalLoop]
          simp only [hdig, hnot_add, ↓reduceIte]
          rw [hsplit])
        rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret

/-- `parseDecimalU64Atom` satisfies `parseDecimalU64Spec`. -/
theorem parse_decimal_u64_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.atomAddr parseDecimalU64Atom.id) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [parseDecimalU64Spec]
  apply Reaches.assert_pure
    (φ := rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      bsPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hbnd, hlt⟩
  have hrb : rb = { rb with x0 := bsPtr, x1 := BitVec.ofNat 64 bs.length } := by
    cases rb; dsimp only at hx0 hx1; subst hx0 hx1; rfl
  conv in (regsOwn rb) => rw [hrb]
  cases bs with
  | nil =>
    sym_branch _hcbz
    sym_steps 2
    dsimp only [Arm64.parseDecimalU64, Arm64.parseDecimalUInt, Arm64.parseDecimalNat,
      List.isEmpty_nil, ↓reduceIte]
    sym_ret
  | cons b rest =>
    have hlt' : rest.length + 1 < 2 ^ 64 := by dsimp at hlt; exact hlt
    have hne0 : (BitVec.ofNat 64 (rest.length + 1) == 0#64) = false := by
      apply beq_false_of_ne; intro heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt'] at ht
      change rest.length + 1 = 0 at ht
      omega
    sym_branch _hcbz
    sym_steps 3
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    have hih := parse_decimal_u64_loop (onExit := onExit) hcode rb dqBs (b :: rest) bsPtr 0#64 rc emp
      hbnd hlt
      (by subst hrc; rfl)
      (by subst hrc; rfl)
      (by subst hrc; rfl)
      (by subst hrc; rfl)
      (by subst hrc; rfl)
      (by subst hrc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    refine Reaches.mono_pre (by sep_cancel) (Reaches.mono_post ?_ hih)
    intro pc'
    apply sepConj_mono_right; apply sepExists_mono; intro rb'
    apply sepConj_mono_right; apply sepConj_mono_right; apply sepConj_mono_right
    rw [parseDecimalU64_cons_eq_loop]
    sep_cancel

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64"]
theorem parse_decimal_u64_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl) :
    AbiCallOk onExit (pl.symAddr parseDecimalU64Sym) ctx
      (parseDecimalU64Spec bsPtr dqBs bs) := by
  rw [hpl.sym_parse_decimal_u64]
  exact parse_decimal_u64_atom_ok bsPtr dqBs bs hcode

/-! ## 6. `parse_command` (`parseCommandAtom`, `@[fn_spec]`) -/

/-- 24-byte indirect return slot layout for `Option<CliCmd>` written to `[x8]` by `parse_command`. -/
def CliCmdSlotOwn (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd) : SepProp :=
  match cmd with
  | some (.insert k v) =>
    ptsToU64 outPtr .full 0#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToU64 (outPtr + 16#64) .full v
  | some (.get k) =>
    ptsToU64 outPtr .full 1#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.remove k) =>
    ptsToU64 outPtr .full 2#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.contains k) =>
    ptsToU64 outPtr .full 3#64 ∗
    ptsToU64 (outPtr + 8#64) .full k ∗
    ptsToUninit (outPtr + 16#64) 8
  | some (.withCapacity cap) =>
    ptsToU64 outPtr .full 4#64 ∗
    ptsToU64 (outPtr + 8#64) .full cap ∗
    ptsToUninit (outPtr + 16#64) 8
  | some .len =>
    ptsToU64 outPtr .full 5#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .isEmpty =>
    ptsToU64 outPtr .full 6#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | some .clear =>
    ptsToU64 outPtr .full 7#64 ∗
    ptsToUninit (outPtr + 8#64) 16
  | none =>
    ptsToU64 outPtr .full 0xffffffffffffffff#64 ∗
    ptsToUninit (outPtr + 8#64) 16

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

/-- Reclaim any `CliCmdSlotOwn outPtr cmd` back to `ptsToUninit outPtr 24` inside `Reaches`. -/
theorem reaches_reclaim_cliCmdSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr : BitVec 64) (cmd : Option Pure.PureCliCmd)
    (hperm : P ⊢ CliCmdSlotOwn outPtr cmd ∗ R)
    (h : Reaches onExit pc (ptsToUninit outPtr 24 ∗ R) post) :
    Reaches onExit pc P post := by
  have h8_16 : ptsToUninit outPtr 24 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 16) :=
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)
  have h8_8 : ptsToUninit (outPtr + 8#64) 16 =
      (ptsToUninit (outPtr + 8#64) 8 ∗ ptsToUninit (outPtr + 16#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 8) (n := 8) (by decide)]
    have hadd : (outPtr + 8#64) + 8#64 = outPtr + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
  refine Reaches.mono_pre hperm ?_
  cases cmd with
  | none =>
    dsimp only [CliCmdSlotOwn]; unfold ptsToU64
    refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel
  | some c =>
    cases c with
    | insert k v =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 16#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | get k | remove k | contains k | withCapacity k =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16, h8_8]; sep_cancel
    | len | isEmpty | clear =>
      dsimp only [CliCmdSlotOwn]; unfold ptsToU64
      refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine Reaches.mono_pre ?_ h; rw [h8_16]; sep_cancel

/-- AAPCS64 contract for `hashbrown_cli::parse_command(linePtr, line.length)` writing to `[x8]`. -/
def parseCommandSpec (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = linePtr ∧
      rb.x1 = BitVec.ofNat 64 line.length ∧
      rb.x8 = outPtr ∧
      linePtr ≠ 0#64 ∧
      linePtr.toNat + line.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsTo linePtr dqLine line ∗
    ptsToUninit outPtr 24
  post := fun _ _ =>
    ptsTo linePtr dqLine line ∗
    CliCmdSlotOwn outPtr (Pure.parseCliCommand line)

#derive_abi_frames parseCommandSpec

attribute [local simp]
  splitOnceSpaceSpec_frameX16 splitOnceSpaceSpec_frameX30
  parseDecimalU64Spec_frameX16 parseDecimalU64Spec_frameX30
  parseCommandSpec_frameX16 parseCommandSpec_frameX30

private def parseFromLen (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  if line == lenCmdAtom.bytes then some .len
  else if line == isEmptyCmdAtom.bytes then some .isEmpty
  else if line == clearCmdAtom.bytes then some .clear
  else none

private def parseFromWithCap (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | some rest =>
    match Arm64.parseDecimalU64 rest with
    | some cap => if cap.toNat ≤ Pure.PureMaxWithCapacity then some (.withCapacity cap) else none
    | none => none
  | none => parseFromLen line

private def parseFromContains (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix containsPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .contains
  | none => parseFromWithCap line

private def parseFromGet (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix getPfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .get
  | none => parseFromContains line

private def parseFromRemove (line : List (BitVec 8)) : Option Pure.PureCliCmd :=
  match Pure.stripBytePrefix removePfxAtom.bytes line with
  | some rest => (Arm64.parseDecimalU64 rest).map .remove
  | none => parseFromGet line

private theorem parseCliCommand_of_insert_some {line rest : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = some rest) :
    Pure.parseCliCommand line =
      match Pure.splitFirstByte 0x20#8 rest with
      | none => none
      | some (ks, vs) =>
        match Arm64.parseDecimalU64 ks with
        | none => none
        | some k =>
          match Arm64.parseDecimalU64 vs with
          | none => none
          | some v => some (.insert k v) := by
  have hpfx : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  unfold Pure.parseCliCommand
  rw [hpfx, h]
  dsimp only
  cases hsp : Pure.splitFirstByte 0x20#8 rest with
  | none => rfl
  | some pair =>
    rcases pair with ⟨ks, vs⟩
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    cases hpk : Arm64.parseDecimalU64 ks with
    | none => rfl
    | some k =>
      dsimp only [Option.bind_some]
      cases hpv : Arm64.parseDecimalU64 vs <;> rfl

private theorem parseCliCommand_of_insert_none {line : List (BitVec 8)}
    (h : Pure.stripBytePrefix insertPfxAtom.bytes line = none) :
    Pure.parseCliCommand line = parseFromRemove line := by
  have hi : bytesOfString "insert " = insertPfxAtom.bytes := rfl
  have hr : bytesOfString "remove " = removePfxAtom.bytes := rfl
  have hg : bytesOfString "get " = getPfxAtom.bytes := rfl
  have hc : bytesOfString "contains " = containsPfxAtom.bytes := rfl
  have hw : bytesOfString "with_capacity " = withCapPfxAtom.bytes := rfl
  have hl : bytesOfString "len" = lenCmdAtom.bytes := rfl
  have he : bytesOfString "is_empty" = isEmptyCmdAtom.bytes := rfl
  have hcl : bytesOfString "clear" = clearCmdAtom.bytes := rfl
  unfold Pure.parseCliCommand parseFromRemove parseFromGet parseFromContains parseFromWithCap parseFromLen
  rw [hi, hr, hg, hc, hw, hl, he, hcl, h]
  dsimp only
  cases hrem : Pure.stripBytePrefix removePfxAtom.bytes line with
  | some r => dsimp only; cases Arm64.parseDecimalU64 r <;> rfl
  | none =>
    dsimp only
    cases hget : Pure.stripBytePrefix getPfxAtom.bytes line with
    | some r => dsimp only; cases Arm64.parseDecimalU64 r <;> rfl
    | none =>
      dsimp only
      cases hcon : Pure.stripBytePrefix containsPfxAtom.bytes line with
      | some r => dsimp only; cases Arm64.parseDecimalU64 r <;> rfl
      | none =>
        dsimp only
        cases hwc : Pure.stripBytePrefix withCapPfxAtom.bytes line with
        | some r =>
          dsimp only
          cases hpr : Arm64.parseDecimalU64 r with
          | none => rfl
          | some cap =>
            dsimp only [Option.bind_eq_bind, Option.bind_some, guard]
            by_cases hle : cap.toNat ≤ Pure.PureMaxWithCapacity <;> simp only [hle, ↓reduceIte] <;> rfl
        | none =>
          dsimp only
          cases line == lenCmdAtom.bytes <;> cases line == isEmptyCmdAtom.bytes <;>
            cases line == clearCmdAtom.bytes <;> rfl

private theorem reaches_reclaim_splitOnceSlot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (outPtr bsPtr : BitVec 64) (res : Option (List (BitVec 8) × List (BitVec 8)))
    (hperm : P ⊢ SplitOnceSlotOwn outPtr bsPtr res ∗ R)
    (h : Reaches onExit pc (ptsToUninit outPtr 32 ∗ R) post) :
    Reaches onExit pc P post := by
  have h8_24 : ptsToUninit outPtr 32 = (ptsToUninit outPtr 8 ∗ ptsToUninit (outPtr + 8#64) 24) :=
    ptsToUninit_add (addr := outPtr) (m := 8) (n := 24) (by decide)
  have h16_8 : ptsToUninit (outPtr + 8#64) 24 =
      (ptsToUninit (outPtr + 8#64) 16 ∗ ptsToUninit (outPtr + 24#64) 8) := by
    rw [ptsToUninit_add (addr := outPtr + 8#64) (m := 16) (n := 8) (by decide)]
    have hadd : (outPtr + 8#64) + 16#64 = outPtr + 24#64 := by rw [BitVec.add_assoc]; rfl
    rw [hadd]
  refine Reaches.mono_pre hperm ?_
  cases res with
  | none =>
    dsimp only [SplitOnceSlotOwn]; unfold ptsToU64
    refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine Reaches.mono_pre ?_ h; rw [h8_24]; sep_cancel
  | some p =>
    rcases p with ⟨lhs, rhs⟩
    dsimp only [SplitOnceSlotOwn]; unfold ptsToU64
    refine uninit_of_ptsTo_left (addr := outPtr) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_left (addr := outPtr + 8#64) (n := 16) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine uninit_of_ptsTo_left (addr := outPtr + 24#64) (n := 8) (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
    refine Reaches.mono_pre ?_ h; rw [h8_24, h16_8]; sep_cancel

private theorem ptsTo_pair_u64_split (outPtr a b : BitVec 64) :
    ptsTo outPtr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 outPtr .full a ∗ ptsToU64 (outPtr + 8#64) .full b) := by
  unfold ptsToU64
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
  rfl

private theorem ptr_add_pfx_bounds {linePtr : BitVec 64} {pfx rest line : List (BitVec 8)}
    (hline : line = pfx ++ rest) (hbnd : linePtr.toNat + line.length < 2 ^ 64) :
    (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length < 18446744073709551616 ∧
      (linePtr + BitVec.ofNat 64 pfx.length).toNat + rest.length ≤ 18446744073709551616 ∧
      rest.length < 18446744073709551616 := by
  have hlen : line.length = pfx.length + rest.length := by rw [hline, List.length_append]
  have hpfx_lt : pfx.length < 2 ^ 64 := by omega
  have hpfx_sum : linePtr.toNat + pfx.length < 2 ^ 64 := by omega
  have hadd : (linePtr + BitVec.ofNat 64 pfx.length).toNat = linePtr.toNat + pfx.length := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpfx_lt, Nat.mod_eq_of_lt hpfx_sum]
  exact ⟨by omega, by omega, by omega⟩

private structure ParseCmdSaved (rb : MachineRegs) (outPtr linePtr : BitVec 64) (lineLen : Nat)
    (rc : MachineRegs) : Prop where
  x19_eq : rc.x19 = outPtr
  x20_eq : rc.x20 = BitVec.ofNat 64 lineLen
  x21_eq : rc.x21 = linePtr
  x23_eq : rc.x23 = rb.x23
  x24_eq : rc.x24 = rb.x24
  x25_eq : rc.x25 = rb.x25
  x26_eq : rc.x26 = rb.x26
  x27_eq : rc.x27 = rb.x27
  x28_eq : rc.x28 = rb.x28
  sp_eq  : rc.sp = rb.sp - 80#64
  d8_eq  : rc.simd.v8.truncate 64 = rb.simd.v8.truncate 64
  d9_eq  : rc.simd.v9.truncate 64 = rb.simd.v9.truncate 64
  d10_eq : rc.simd.v10.truncate 64 = rb.simd.v10.truncate 64
  d11_eq : rc.simd.v11.truncate 64 = rb.simd.v11.truncate 64
  d12_eq : rc.simd.v12.truncate 64 = rb.simd.v12.truncate 64
  d13_eq : rc.simd.v13.truncate 64 = rb.simd.v13.truncate 64
  d14_eq : rc.simd.v14.truncate 64 = rb.simd.v14.truncate 64
  d15_eq : rc.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem ParseCmdSaved.step_call {rb rc_gpr rc_simd r_pre rb_ret : MachineRegs}
    {outPtr linePtr : BitVec 64} {lineLen : Nat}
    (hgpr : ParseCmdSaved rb outPtr linePtr lineLen rc_gpr)
    (hsimd : ParseCmdSaved rb outPtr linePtr lineLen rc_simd)
    (hcs : CalleeSavedPreserved r_pre rb_ret)
    (hx19 : r_pre.x19 = rc_gpr.x19 := by rfl)
    (hx20 : r_pre.x20 = BitVec.ofNat 64 lineLen := by rfl)
    (hx21 : r_pre.x21 = linePtr := by rfl)
    (hx23 : r_pre.x23 = rc_gpr.x23 := by rfl)
    (hx24 : r_pre.x24 = rc_gpr.x24 := by rfl)
    (hx25 : r_pre.x25 = rc_gpr.x25 := by rfl)
    (hx26 : r_pre.x26 = rc_gpr.x26 := by rfl)
    (hx27 : r_pre.x27 = rc_gpr.x27 := by rfl)
    (hx28 : r_pre.x28 = rc_gpr.x28 := by rfl)
    (hsp  : r_pre.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_pre.simd.v8.truncate 64 = rc_simd.simd.v8.truncate 64 := by rfl)
    (hd9  : r_pre.simd.v9.truncate 64 = rc_simd.simd.v9.truncate 64 := by rfl)
    (hd10 : r_pre.simd.v10.truncate 64 = rc_simd.simd.v10.truncate 64 := by rfl)
    (hd11 : r_pre.simd.v11.truncate 64 = rc_simd.simd.v11.truncate 64 := by rfl)
    (hd12 : r_pre.simd.v12.truncate 64 = rc_simd.simd.v12.truncate 64 := by rfl)
    (hd13 : r_pre.simd.v13.truncate 64 = rc_simd.simd.v13.truncate 64 := by rfl)
    (hd14 : r_pre.simd.v14.truncate 64 = rc_simd.simd.v14.truncate 64 := by rfl)
    (hd15 : r_pre.simd.v15.truncate 64 = rc_simd.simd.v15.truncate 64 := by rfl) :
    ParseCmdSaved rb outPtr linePtr lineLen rb_ret :=
  ⟨hcs.x19_eq.trans (hx19.trans hgpr.x19_eq), hcs.x20_eq.trans hx20, hcs.x21_eq.trans hx21,
   hcs.x23_eq.trans (hx23.trans hgpr.x23_eq), hcs.x24_eq.trans (hx24.trans hgpr.x24_eq),
   hcs.x25_eq.trans (hx25.trans hgpr.x25_eq), hcs.x26_eq.trans (hx26.trans hgpr.x26_eq),
   hcs.x27_eq.trans (hx27.trans hgpr.x27_eq), hcs.x28_eq.trans (hx28.trans hgpr.x28_eq),
   hcs.sp_eq.trans hsp,
   hcs.d8_eq.trans (hd8.trans hsimd.d8_eq), hcs.d9_eq.trans (hd9.trans hsimd.d9_eq),
   hcs.d10_eq.trans (hd10.trans hsimd.d10_eq), hcs.d11_eq.trans (hd11.trans hsimd.d11_eq),
   hcs.d12_eq.trans (hd12.trans hsimd.d12_eq), hcs.d13_eq.trans (hd13.trans hsimd.d13_eq),
   hcs.d14_eq.trans (hd14.trans hsimd.d14_eq), hcs.d15_eq.trans (hd15.trans hsimd.d15_eq)⟩

private theorem ParseCmdSaved.step_cur {rb rc_gpr rc_simd r_cur : MachineRegs}
    {outPtr linePtr : BitVec 64} {lineLen : Nat}
    (hgpr : ParseCmdSaved rb outPtr linePtr lineLen rc_gpr)
    (hsimd : ParseCmdSaved rb outPtr linePtr lineLen rc_simd)
    (hx19 : r_cur.x19 = rc_gpr.x19 := by rfl)
    (hx20 : r_cur.x20 = BitVec.ofNat 64 lineLen := by rfl)
    (hx21 : r_cur.x21 = linePtr := by rfl)
    (hx23 : r_cur.x23 = rc_gpr.x23 := by rfl)
    (hx24 : r_cur.x24 = rc_gpr.x24 := by rfl)
    (hx25 : r_cur.x25 = rc_gpr.x25 := by rfl)
    (hx26 : r_cur.x26 = rc_gpr.x26 := by rfl)
    (hx27 : r_cur.x27 = rc_gpr.x27 := by rfl)
    (hx28 : r_cur.x28 = rc_gpr.x28 := by rfl)
    (hsp  : r_cur.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_cur.simd.v8.truncate 64 = rc_simd.simd.v8.truncate 64 := by rfl)
    (hd9  : r_cur.simd.v9.truncate 64 = rc_simd.simd.v9.truncate 64 := by rfl)
    (hd10 : r_cur.simd.v10.truncate 64 = rc_simd.simd.v10.truncate 64 := by rfl)
    (hd11 : r_cur.simd.v11.truncate 64 = rc_simd.simd.v11.truncate 64 := by rfl)
    (hd12 : r_cur.simd.v12.truncate 64 = rc_simd.simd.v12.truncate 64 := by rfl)
    (hd13 : r_cur.simd.v13.truncate 64 = rc_simd.simd.v13.truncate 64 := by rfl)
    (hd14 : r_cur.simd.v14.truncate 64 = rc_simd.simd.v14.truncate 64 := by rfl)
    (hd15 : r_cur.simd.v15.truncate 64 = rc_simd.simd.v15.truncate 64 := by rfl) :
    ParseCmdSaved rb outPtr linePtr lineLen r_cur :=
  ⟨hx19.trans hgpr.x19_eq, hx20, hx21,
   hx23.trans hgpr.x23_eq, hx24.trans hgpr.x24_eq,
   hx25.trans hgpr.x25_eq, hx26.trans hgpr.x26_eq,
   hx27.trans hgpr.x27_eq, hx28.trans hgpr.x28_eq,
   hsp,
   hd8.trans hsimd.d8_eq, hd9.trans hsimd.d9_eq,
   hd10.trans hsimd.d10_eq, hd11.trans hsimd.d11_eq,
   hd12.trans hsimd.d12_eq, hd13.trans hsimd.d13_eq,
   hd14.trans hsimd.d14_eq, hd15.trans hsimd.d15_eq⟩

private def parseCmdFrameOwn (rb : MachineRegs) : SepProp :=
  let sp0 := rb.sp - 80#64
  ptsToUninit sp0 32 ∗
  ptsTo (sp0 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem pc_stp_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem sp_sub80_align {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hcap : 128 ≤ sp.toNat) :
    (sp - 80#64).toNat % 16 = 0 ∧
      (sp - 80#64).toNat % 8 = 0 ∧
      (sp - 80#64).toNat + 80 ≤ 2 ^ 64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hle : 80#64 ≤ sp := BitVec.le_def.mpr (by show 80 ≤ sp.toNat; omega)
  have hsub : (sp - 80#64).toNat = sp.toNat - 80 := BitVec.toNat_sub_of_le hle
  exact ⟨by omega, by omega, by omega⟩

private theorem parse_command_at_1a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (cmd : Option Pure.PureCliCmd)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hcmd : Pure.parseCliCommand line = cmd) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x1a4#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr cmd)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  rcases hsaved with ⟨_hx19, _hx20, _hx21, hx23, hx24, hx25, hx26, hx27, hx28, hsp_rc,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrc : rc = { rc with sp := rb.sp - 80#64 } := by
    cases rc; dsimp only at hsp_rc; subst hsp_rc; rfl
  rw [hrc, hcmd]
  dsimp only [parseCmdFrameOwn]
  sym_steps
  sym_stack_free
  sym_ret

private theorem parse_command_at_1a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr tag : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (cmd : Option Pure.PureCliCmd)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hx8 : rc.x8 = tag)
    (hslot : (ptsToU64 outPtr .full tag ∗ ptsToUninit (outPtr + 8#64) 16) = CliCmdSlotOwn outPtr cmd)
    (hcmd : Pure.parseCliCommand line = cmd) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x1a0#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hout_al; have _ := hout_bnd
  have hx19 := hsaved.x19_eq
  have hrc : rc = { rc with x8 := tag, x19 := outPtr } := by
    cases rc; dsimp only at hx8 hx19; subst hx8 hx19; rfl
  rw [hrc, ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
  sym_steps 1
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rc1 := by
    subst hrc1
    exact ⟨rfl, hsaved.x20_eq, hsaved.x21_eq, hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq,
      hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.sp_eq,
      hsaved.d8_eq, hsaved.d9_eq, hsaved.d10_eq, hsaved.d11_eq,
      hsaved.d12_eq, hsaved.d13_eq, hsaved.d14_eq, hsaved.d15_eq⟩
  have hgo := parse_command_at_1a4 (onExit := onExit) hcode rb rc1 outPtr linePtr dqLine line cmd
    hsp hcap hs1 hcmd
  refine Reaches.mono_pre ?_ hgo
  rw [← hslot]; unfold ptsToU64; sep_cancel

private theorem parse_command_at_19c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hcmd : Pure.parseCliCommand line = none) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  sym_steps 1
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rc1 := by
    subst hrc1
    exact ⟨hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq,
      hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.sp_eq,
      hsaved.d8_eq, hsaved.d9_eq, hsaved.d10_eq, hsaved.d11_eq,
      hsaved.d12_eq, hsaved.d13_eq, hsaved.d14_eq, hsaved.d15_eq⟩
  have hgo := parse_command_at_1a0 (onExit := onExit) hcode rb rc1 outPtr linePtr
    0xffffffffffffffff#64 dqLine line none hsp hcap hout_al hout_bnd hs1
    (by subst hrc1; rfl) rfl hcmd
  exact Reaches.mono_pre (by sep_cancel) hgo

private theorem parse_command_at_f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr tag val : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (cmd : Option Pure.PureCliCmd)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hx8 : rc.x8 = tag) (hx1 : rc.x1 = val)
    (hslot : (ptsToU64 outPtr .full tag ∗ ptsToU64 (outPtr + 8#64) .full val ∗
        ptsToUninit (outPtr + 16#64) 8) = CliCmdSlotOwn outPtr cmd)
    (hcmd : Pure.parseCliCommand line = cmd) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0xf4#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hout_al; have _ := hout_bnd
  have hx19 := hsaved.x19_eq
  have hrc : rc = { rc with x1 := val, x8 := tag, x19 := outPtr } := by
    cases rc; dsimp only at hx1 hx8 hx19; subst hx1 hx8 hx19; rfl
  rw [hrc, ptsToUninit_add (addr := outPtr) (m := 16) (n := 8) (by decide)]
  sym_steps 2
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rc1 := by
    subst hrc1
    exact ⟨rfl, hsaved.x20_eq, hsaved.x21_eq, hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq,
      hsaved.x26_eq, hsaved.x27_eq, hsaved.x28_eq, hsaved.sp_eq,
      hsaved.d8_eq, hsaved.d9_eq, hsaved.d10_eq, hsaved.d11_eq,
      hsaved.d12_eq, hsaved.d13_eq, hsaved.d14_eq, hsaved.d15_eq⟩
  have hgo := parse_command_at_1a4 (onExit := onExit) hcode rb rc1 outPtr linePtr dqLine line cmd
    hsp hcap hs1 hcmd
  refine Reaches.mono_pre ?_ hgo
  rw [ptsTo_pair_u64_split, ← hslot]; sep_cancel

private def bytesEqRoSpec (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (pl : LinkPlacement) (atom : ObjDataAtom) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptrA ∧ rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
      ptrA.toNat + bsA.length < 2 ^ 64⌝ ∗
    ptsTo ptrA dqA bsA
  post := fun _ rb' =>
    ⌜rb'.x0 = (if bsA == atom.bytes then 1#64 else 0#64)⌝ ∗
    ptsTo ptrA dqA bsA

private #derive_abi_frames bytesEqRoSpec

private theorem bytes_eq_ro_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (ptrA : BitVec 64) (dqA : Dfrac) (bsA : List (BitVec 8))
    (pl : LinkPlacement) (atom : ObjDataAtom)
    (hcode : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hlt64 : atom.bytes.length < 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr bytesEqAtom.id) ctx
      (bytesEqRoSpec ptrA dqA bsA pl atom) := by
  intro rb cap hsp hcap
  dsimp only [bytesEqRoSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = ptrA ∧ rb.x1 = BitVec.ofNat 64 bsA.length ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
      ptrA.toNat + bsA.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hbndA_lt⟩
  have hbndA : ptrA.toNat + bsA.length ≤ 2 ^ 64 := by omega
  have hltA : bsA.length < 2 ^ 64 := by omega
  apply reaches_with_roDataAtom atom pl hro hnorel hlen; intro hbndB
  have hok := bytes_eq_atom_ok (onExit := onExit)
    ptrA dqA bsA (pl.atomAddr atom.id) .discarded atom.bytes hcode rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [bytesEqSpec]
    have hp : rb.x0 = ptrA ∧ rb.x1 = BitVec.ofNat 64 bsA.length ∧
        rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
        ptrA.toNat + bsA.length ≤ 2 ^ 64 ∧ bsA.length < 2 ^ 64 ∧
        (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 ∧ atom.bytes.length < 2 ^ 64 :=
      ⟨hx0, hx1, hx2, hx3, hbndA, hltA, hbndB, hlt64⟩
    sep_cancel
  · intro pc'; dsimp only [bytesEqSpec]
    exact sepConj_mono_right _ (sepExists_mono fun rb' => by sep_cancel)

private def stripPrefixRoSpec (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pl : LinkPlacement) (atom : ObjDataAtom) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
      bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64⌝ ∗
    ptsTo bsPtr dqBs bs
  post := fun _ rb' =>
    ⌜match Pure.stripBytePrefix atom.bytes bs with
      | some rest =>
        rb'.x0 = bsPtr + BitVec.ofNat 64 atom.bytes.length ∧
        rb'.x0 ≠ 0#64 ∧
        rb'.x1 = BitVec.ofNat 64 rest.length ∧
        rest = bs.drop atom.bytes.length
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo bsPtr dqBs bs

private #derive_abi_frames stripPrefixRoSpec

attribute [local simp]
  bytesEqRoSpec_frameX16 bytesEqRoSpec_frameX30
  stripPrefixRoSpec_frameX16 stripPrefixRoSpec_frameX30

private theorem strip_prefix_ro_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    (bsPtr : BitVec 64) (dqBs : Dfrac) (bs : List (BitVec 8))
    (pl : LinkPlacement) (atom : ObjDataAtom)
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide)
    (hlt64 : atom.bytes.length < 2 ^ 64 := by decide) :
    AbiCallOk onExit (pl.atomAddr stripPrefixAtom.id) ctx
      (stripPrefixRoSpec bsPtr dqBs bs pl atom) := by
  intro rb cap hsp hcap
  dsimp only [stripPrefixRoSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
      bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hbs_ne0, hbs_bnd⟩
  apply reaches_with_roDataAtom atom pl hro hnorel hlen; intro hbndB
  have hok := strip_prefix_atom_ok (onExit := onExit)
    bsPtr dqBs bs (pl.atomAddr atom.id) .discarded atom.bytes hpl hcode hcode_beq rb cap hsp hcap
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hok)
  · dsimp only [stripPrefixSpec]
    have hp : rb.x0 = bsPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        rb.x2 = pl.atomAddr atom.id ∧ rb.x3 = BitVec.ofNat 64 atom.bytes.length ∧
        bsPtr ≠ 0#64 ∧ bsPtr.toNat + bs.length < 2 ^ 64 ∧
        (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 ∧ atom.bytes.length < 2 ^ 64 :=
      ⟨hx0, hx1, hx2, hx3, hbs_ne0, hbs_bnd, hbndB, hlt64⟩
    sep_cancel
  · intro pc'; dsimp only [stripPrefixSpec]
    exact sepConj_mono_right _ (sepExists_mono fun rb' => by sep_cancel)

private theorem parse_command_from_130 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl)
    (hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl)
    (hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hpure : Pure.parseCliCommand line = parseFromLen line) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x130#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hpl.ven_pc_beq_len; have _ := hpl.ven_pc_beq_emp; have _ := hpl.ven_pc_beq_clr
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  have hlt64 : line.length < 2 ^ 64 := by omega
  have hrc : rc = { rc with x20 := BitVec.ofNat 64 line.length, x21 := linePtr, sp := rb.sp - 80#64 } := by
    have hx20 := hsaved.x20_eq; have hx21 := hsaved.x21_eq; have hsp_rc := hsaved.sp_eq
    cases rc; dsimp only at hx20 hx21 hsp_rc; subst hx20 hx21 hsp_rc; rfl
  conv in (regsOwn rc) => rw [hrc]
  sym_steps; norm_regs
  have hcall_len := bytes_eq_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl lenCmdAtom hcode_beq hro_len
  sym_call hcall_len
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hsaved hcs
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = (if line == lenCmdAtom.bytes then 1#64 else 0#64)) (by sep_frame)
  intro hx0_1
  by_cases h1 : (line == lenCmdAtom.bytes) = true
  · simp only [h1, ↓reduceIte] at hx0_1
    conv in (regsOwn _) => rw [hx0_1]
    sym_branch _htbz1
    sym_steps 2
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ hsaved.step_cur hs1
    have hcmd : Pure.parseCliCommand line = some .len := by
      rw [hpure]; unfold parseFromLen; simp only [h1, ↓reduceIte]
    exact Reaches.mono_pre (by sep_cancel)
      (parse_command_at_1a0 (onExit := onExit) hcode rb rc2 outPtr linePtr 5#64 dqLine line
        (some .len) hsp hcap hout_al hout_bnd hs2 (by subst hrc2; rfl) rfl hcmd)
  · have h1f : (line == lenCmdAtom.bytes) = false := Bool.eq_false_iff.mpr h1
    simp only [h1f, Bool.false_eq_true, ↓reduceIte] at hx0_1
    conv in (regsOwn _) => rw [hx0_1]
    sym_branch _htbz1
    sym_steps; norm_regs
    have hcall_emp := bytes_eq_ro_atom_ok (onExit := onExit)
      linePtr dqLine line pl isEmptyCmdAtom hcode_beq hro_emp
    sym_call hcall_emp
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs1 hcs
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = (if line == isEmptyCmdAtom.bytes then 1#64 else 0#64)) (by sep_frame)
    intro hx0_2
    by_cases h2 : (line == isEmptyCmdAtom.bytes) = true
    · simp only [h2, ↓reduceIte] at hx0_2
      conv in (regsOwn _) => rw [hx0_2]
      sym_branch _htbz2
      sym_steps 2
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = some .isEmpty := by
        rw [hpure]; unfold parseFromLen; simp only [h1f, h2, Bool.false_eq_true, ↓reduceIte]
      exact Reaches.mono_pre (by sep_cancel)
        (parse_command_at_1a0 (onExit := onExit) hcode rb rc3 outPtr linePtr 6#64 dqLine line
          (some .isEmpty) hsp hcap hout_al hout_bnd hs3 (by subst hrc3; rfl) rfl hcmd)
    · have h2f : (line == isEmptyCmdAtom.bytes) = false := Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, ↓reduceIte] at hx0_2
      conv in (regsOwn _) => rw [hx0_2]
      sym_branch _htbz2
      sym_steps; norm_regs
      have hcall_clr := bytes_eq_ro_atom_ok (onExit := onExit)
        linePtr dqLine line pl clearCmdAtom hcode_beq hro_clr
      sym_call hcall_clr
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs2 hcs
      apply Reaches.assert_pure
        (φ := rb_ret.x0 = (if line == clearCmdAtom.bytes then 1#64 else 0#64)) (by sep_frame)
      intro hx0_3
      by_cases h3 : (line == clearCmdAtom.bytes) = true
      · simp only [h3, ↓reduceIte] at hx0_3
        conv in (regsOwn _) => rw [hx0_3]
        sym_branch _htbz3
        sym_steps 2
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc4 hrc4 => ?_
        have hs4 : ParseCmdSaved rb outPtr linePtr line.length rc4 := hrc4 ▸ hsaved.step_cur hs3
        have hcmd : Pure.parseCliCommand line = some .clear := by
          rw [hpure]; unfold parseFromLen; simp only [h1f, h2f, h3, Bool.false_eq_true, ↓reduceIte]
        exact Reaches.mono_pre (by sep_cancel)
          (parse_command_at_1a0 (onExit := onExit) hcode rb rc4 outPtr linePtr 7#64 dqLine line
            (some .clear) hsp hcap hout_al hout_bnd hs4 (by subst hrc4; rfl) rfl hcmd)
      · have h3f : (line == clearCmdAtom.bytes) = false := Bool.eq_false_iff.mpr h3
        simp only [h3f, Bool.false_eq_true, ↓reduceIte] at hx0_3
        conv in (regsOwn _) => rw [hx0_3]
        sym_branch _htbz3
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc4 hrc4 => ?_
        have hs4 : ParseCmdSaved rb outPtr linePtr line.length rc4 := hrc4 ▸ hsaved.step_cur hs3
        have hcmd : Pure.parseCliCommand line = none := by
          rw [hpure]; unfold parseFromLen; simp only [h1f, h2f, h3f, Bool.false_eq_true, ↓reduceIte]
        exact Reaches.mono_pre (by sep_cancel)
          (parse_command_at_19c (onExit := onExit) hcode rb rc4 outPtr linePtr dqLine line
            hsp hcap hout_al hout_bnd hs4 hcmd)

private theorem cap_hi_not_le {c cap : BitVec 64}
    (hc : c.toNat = 4096 := by rfl) (hhi : decide (c < cap) = true) :
    ¬ cap.toNat ≤ Pure.PureMaxWithCapacity := by
  have hlt : c.toNat < cap.toNat := BitVec.lt_def.mp (of_decide_eq_true hhi)
  rw [hc] at hlt
  unfold Pure.PureMaxWithCapacity; omega

private theorem cap_not_hi_le {c cap : BitVec 64}
    (hc : c.toNat = 4096 := by rfl) (hnhi : decide (c < cap) = false) :
    cap.toNat ≤ Pure.PureMaxWithCapacity := by
  have hnlt : ¬ c.toNat < cap.toNat := mt BitVec.lt_def.mpr (of_decide_eq_false hnhi)
  rw [hc] at hnlt
  unfold Pure.PureMaxWithCapacity; omega

private theorem parse_command_from_fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl)
    (hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl)
    (hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl)
    (hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hpure : Pure.parseCliCommand line = parseFromWithCap line) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0xfc#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hpl.ven_pc_sp_wc; have _ := hpl.ven_pc_dec_wc
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  have hrc : rc = { rc with x20 := BitVec.ofNat 64 line.length, x21 := linePtr, sp := rb.sp - 80#64 } := by
    have hx20 := hsaved.x20_eq; have hx21 := hsaved.x21_eq; have hsp_rc := hsaved.sp_eq
    cases rc; dsimp only at hx20 hx21 hsp_rc; subst hx20 hx21 hsp_rc; rfl
  conv in (regsOwn rc) => rw [hrc]
  sym_steps; norm_regs
  have hcall_sp := strip_prefix_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl withCapPfxAtom hpl hcode_sp hcode_beq hro_wc
  sym_call hcall_sp
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hsaved hcs
  apply Reaches.assert_pure
    (φ := match Pure.stripBytePrefix withCapPfxAtom.bytes line with
      | some rest =>
          rb_ret.x0 = linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length ∧
          rb_ret.x0 ≠ 0#64 ∧ rb_ret.x1 = BitVec.ofNat 64 rest.length ∧
          rest = line.drop withCapPfxAtom.bytes.length
      | none => rb_ret.x0 = 0#64)
    (by sep_frame)
  intro hpost1
  cases hstrip : Pure.stripBytePrefix withCapPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hpost1
    conv in (regsOwn _) => rw [hpost1]
    sym_branch _hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ hsaved.step_cur hs1
    have hpure' : Pure.parseCliCommand line = parseFromLen line := by
      rw [hpure]; unfold parseFromWithCap; rw [hstrip]
    exact Reaches.mono_pre (by sep_cancel)
      (parse_command_from_130 (onExit := onExit) hpl hcode hcode_beq hro_len hro_emp hro_clr
        rb rc2 outPtr linePtr dqLine line hsp hcap hline_bnd hout_al hout_bnd hs2 hpure')
  | some rest =>
    rw [hstrip] at hpost1
    rcases hpost1 with ⟨hx0_1, hx0_ne0, hx1_1, _hdrop⟩
    have hline_eq := Pure.stripBytePrefix_eq_append withCapPfxAtom.bytes line rest hstrip
    obtain ⟨hrest_bnd, hrest_le64, hrest_lt64⟩ := ptr_add_pfx_bounds hline_eq hline_bnd
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine withCapPfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [hline_eq, List.length_append] at hline_bnd; omega)
    have hbeq0 : (rb_ret.x0 == 0#64) = false := beq_false_of_ne hx0_ne0
    conv in (regsOwn _) => rw [hx1_1]
    sym_branch _hcbz
    (conv => arg 3; rw [hsplit_line])
    have hcall_dec := parse_decimal_u64_atom_ok (onExit := onExit)
      (linePtr + BitVec.ofNat 64 withCapPfxAtom.bytes.length) dqLine rest hcode_dec
    conv in (regsOwn _) => rw [hx0_1]
    sym_call hcall_dec
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs1 hcs
    apply Reaches.assert_pure
      (φ := match Arm64.parseDecimalU64 rest with
        | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
        | none => rb_ret.x0 = 0#64)
      (by sep_frame)
    intro hpost2
    cases hdec : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hdec] at hpost2
      conv in (regsOwn _) => rw [hpost2]
      sym_branch _htbz
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = none := by
        rw [hpure]; unfold parseFromWithCap; rw [hstrip]; dsimp only; rw [hdec]
      refine Reaches.mono_pre ?_ (parse_command_at_19c (onExit := onExit) hcode rb rc3 outPtr linePtr
        dqLine line hsp hcap hout_al hout_bnd hs3 hcmd)
      rw [hsplit_line]; sep_cancel
    | some cap =>
      rw [hdec] at hpost2
      rcases hpost2 with ⟨hx0_2, hx1_2⟩
      conv in (regsOwn _) => rw [hx0_2, hx1_2]
      sym_branch _htbz
      sym_steps
      sym_branch hhi
      · have hnle := cap_hi_not_le (by rfl) hhi
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
        have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
        have hcmd : Pure.parseCliCommand line = none := by
          rw [hpure]; unfold parseFromWithCap; rw [hstrip]; dsimp only; rw [hdec]
          simp only [hnle, ↓reduceIte]
        refine Reaches.mono_pre ?_ (parse_command_at_19c (onExit := onExit) hcode rb rc3 outPtr linePtr
          dqLine line hsp hcap hout_al hout_bnd hs3 hcmd)
        rw [hsplit_line]; sep_cancel
      · have hle := cap_not_hi_le (by rfl) hhi
        sym_steps 2
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
        have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
        have hcmd : Pure.parseCliCommand line = some (.withCapacity cap) := by
          rw [hpure]; unfold parseFromWithCap; rw [hstrip]; dsimp only; rw [hdec]
          simp only [hle, ↓reduceIte]
        refine Reaches.mono_pre ?_ (parse_command_at_f4 (onExit := onExit) hcode rb rc3 outPtr linePtr
          4#64 cap dqLine line (some (.withCapacity cap)) hsp hcap hout_al hout_bnd hs3
          (by subst hrc3; rfl) (by subst hrc3; rfl) rfl hcmd)
        rw [hsplit_line]; sep_cancel

private theorem parse_command_from_cc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl)
    (hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl)
    (hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl)
    (hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl)
    (hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hpure : Pure.parseCliCommand line = parseFromContains line) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0xcc#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hpl.ven_pc_sp_con; have _ := hpl.ven_pc_dec_con
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  have hrc : rc = { rc with x20 := BitVec.ofNat 64 line.length, x21 := linePtr, sp := rb.sp - 80#64 } := by
    have hx20 := hsaved.x20_eq; have hx21 := hsaved.x21_eq; have hsp_rc := hsaved.sp_eq
    cases rc; dsimp only at hx20 hx21 hsp_rc; subst hx20 hx21 hsp_rc; rfl
  conv in (regsOwn rc) => rw [hrc]
  sym_steps; norm_regs
  have hcall_sp := strip_prefix_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl containsPfxAtom hpl hcode_sp hcode_beq hro_con
  sym_call hcall_sp
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hsaved hcs
  apply Reaches.assert_pure
    (φ := match Pure.stripBytePrefix containsPfxAtom.bytes line with
      | some rest =>
          rb_ret.x0 = linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length ∧
          rb_ret.x0 ≠ 0#64 ∧ rb_ret.x1 = BitVec.ofNat 64 rest.length ∧
          rest = line.drop containsPfxAtom.bytes.length
      | none => rb_ret.x0 = 0#64)
    (by sep_frame)
  intro hpost1
  cases hstrip : Pure.stripBytePrefix containsPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hpost1
    conv in (regsOwn _) => rw [hpost1]
    sym_branch _hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ hsaved.step_cur hs1
    have hpure' : Pure.parseCliCommand line = parseFromWithCap line := by
      rw [hpure]; unfold parseFromContains; rw [hstrip]
    exact Reaches.mono_pre (by sep_cancel)
      (parse_command_from_fc (onExit := onExit) hpl hcode hcode_sp hcode_dec hcode_beq
        hro_wc hro_len hro_emp hro_clr rb rc2 outPtr linePtr dqLine line
        hsp hcap hline_ne0 hline_bnd hout_al hout_bnd hs2 hpure')
  | some rest =>
    rw [hstrip] at hpost1
    rcases hpost1 with ⟨hx0_1, hx0_ne0, hx1_1, _hdrop⟩
    have hline_eq := Pure.stripBytePrefix_eq_append containsPfxAtom.bytes line rest hstrip
    obtain ⟨hrest_bnd, hrest_le64, hrest_lt64⟩ := ptr_add_pfx_bounds hline_eq hline_bnd
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine containsPfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [hline_eq, List.length_append] at hline_bnd; omega)
    have hbeq0 : (rb_ret.x0 == 0#64) = false := beq_false_of_ne hx0_ne0
    conv in (regsOwn _) => rw [hx1_1]
    sym_branch _hcbz
    (conv => arg 3; rw [hsplit_line])
    have hcall_dec := parse_decimal_u64_atom_ok (onExit := onExit)
      (linePtr + BitVec.ofNat 64 containsPfxAtom.bytes.length) dqLine rest hcode_dec
    conv in (regsOwn _) => rw [hx0_1]
    sym_call hcall_dec
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs1 hcs
    apply Reaches.assert_pure
      (φ := match Arm64.parseDecimalU64 rest with
        | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
        | none => rb_ret.x0 = 0#64)
      (by sep_frame)
    intro hpost2
    cases hdec : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hdec] at hpost2
      conv in (regsOwn _) => rw [hpost2]
      sym_branch _htbz
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = none := by
        rw [hpure]; unfold parseFromContains; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_19c (onExit := onExit) hcode rb rc3 outPtr linePtr
        dqLine line hsp hcap hout_al hout_bnd hs3 hcmd)
      rw [hsplit_line]; sep_cancel
    | some k =>
      rw [hdec] at hpost2
      rcases hpost2 with ⟨hx0_2, hx1_2⟩
      conv in (regsOwn _) => rw [hx0_2, hx1_2]
      sym_branch _htbz
      sym_steps 1
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = some (.contains k) := by
        rw [hpure]; unfold parseFromContains; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_f4 (onExit := onExit) hcode rb rc3 outPtr linePtr
        3#64 k dqLine line (some (.contains k)) hsp hcap hout_al hout_bnd hs3
        (by subst hrc3; rfl) (by subst hrc3; rfl) rfl hcmd)
      rw [hsplit_line]; sep_cancel

private theorem parse_command_from_a0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro_get : ctx ⊢ RODataAtomLoaded getPfxAtom pl)
    (hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl)
    (hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl)
    (hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl)
    (hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl)
    (hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hpure : Pure.parseCliCommand line = parseFromGet line) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0xa0#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hpl.ven_pc_sp_get; have _ := hpl.ven_pc_dec_get
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  have hrc : rc = { rc with x20 := BitVec.ofNat 64 line.length, x21 := linePtr, sp := rb.sp - 80#64 } := by
    have hx20 := hsaved.x20_eq; have hx21 := hsaved.x21_eq; have hsp_rc := hsaved.sp_eq
    cases rc; dsimp only at hx20 hx21 hsp_rc; subst hx20 hx21 hsp_rc; rfl
  conv in (regsOwn rc) => rw [hrc]
  sym_steps; norm_regs
  have hcall_sp := strip_prefix_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl getPfxAtom hpl hcode_sp hcode_beq hro_get
  sym_call hcall_sp
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hsaved hcs
  apply Reaches.assert_pure
    (φ := match Pure.stripBytePrefix getPfxAtom.bytes line with
      | some rest =>
          rb_ret.x0 = linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length ∧
          rb_ret.x0 ≠ 0#64 ∧ rb_ret.x1 = BitVec.ofNat 64 rest.length ∧
          rest = line.drop getPfxAtom.bytes.length
      | none => rb_ret.x0 = 0#64)
    (by sep_frame)
  intro hpost1
  cases hstrip : Pure.stripBytePrefix getPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hpost1
    conv in (regsOwn _) => rw [hpost1]
    sym_branch _hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ hsaved.step_cur hs1
    have hpure' : Pure.parseCliCommand line = parseFromContains line := by
      rw [hpure]; unfold parseFromGet; rw [hstrip]
    exact Reaches.mono_pre (by sep_cancel)
      (parse_command_from_cc (onExit := onExit) hpl hcode hcode_sp hcode_dec hcode_beq
        hro_con hro_wc hro_len hro_emp hro_clr rb rc2 outPtr linePtr dqLine line
        hsp hcap hline_ne0 hline_bnd hout_al hout_bnd hs2 hpure')
  | some rest =>
    rw [hstrip] at hpost1
    rcases hpost1 with ⟨hx0_1, hx0_ne0, hx1_1, _hdrop⟩
    have hline_eq := Pure.stripBytePrefix_eq_append getPfxAtom.bytes line rest hstrip
    obtain ⟨hrest_bnd, hrest_le64, hrest_lt64⟩ := ptr_add_pfx_bounds hline_eq hline_bnd
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine getPfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [hline_eq, List.length_append] at hline_bnd; omega)
    have hbeq0 : (rb_ret.x0 == 0#64) = false := beq_false_of_ne hx0_ne0
    conv in (regsOwn _) => rw [hx1_1]
    sym_branch _hcbz
    (conv => arg 3; rw [hsplit_line])
    have hcall_dec := parse_decimal_u64_atom_ok (onExit := onExit)
      (linePtr + BitVec.ofNat 64 getPfxAtom.bytes.length) dqLine rest hcode_dec
    conv in (regsOwn _) => rw [hx0_1]
    sym_call hcall_dec
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs1 hcs
    apply Reaches.assert_pure
      (φ := match Arm64.parseDecimalU64 rest with
        | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
        | none => rb_ret.x0 = 0#64)
      (by sep_frame)
    intro hpost2
    cases hdec : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hdec] at hpost2
      conv in (regsOwn _) => rw [hpost2]
      sym_branch _htbz
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = none := by
        rw [hpure]; unfold parseFromGet; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_19c (onExit := onExit) hcode rb rc3 outPtr linePtr
        dqLine line hsp hcap hout_al hout_bnd hs3 hcmd)
      rw [hsplit_line]; sep_cancel
    | some k =>
      rw [hdec] at hpost2
      rcases hpost2 with ⟨hx0_2, hx1_2⟩
      conv in (regsOwn _) => rw [hx0_2, hx1_2]
      sym_branch _htbz
      sym_steps 2
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = some (.get k) := by
        rw [hpure]; unfold parseFromGet; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_f4 (onExit := onExit) hcode rb rc3 outPtr linePtr
        1#64 k dqLine line (some (.get k)) hsp hcap hout_al hout_bnd hs3
        (by subst hrc3; rfl) (by subst hrc3; rfl) rfl hcmd)
      rw [hsplit_line]; sep_cancel

private theorem parse_command_from_74 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hpl : CliHelpersPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl)
    (hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl)
    (hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl)
    (hro_rem : ctx ⊢ RODataAtomLoaded removePfxAtom pl)
    (hro_get : ctx ⊢ RODataAtomLoaded getPfxAtom pl)
    (hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl)
    (hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl)
    (hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl)
    (hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl)
    (hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hline_ne0 : linePtr ≠ 0#64) (hline_bnd : linePtr.toNat + line.length < 2 ^ 64)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdSaved rb outPtr linePtr line.length rc)
    (hpure : Pure.parseCliCommand line = parseFromRemove line) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x74#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hpl.ven_pc_sp_rem; have _ := hpl.ven_pc_dec_rem
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  have hrc : rc = { rc with x20 := BitVec.ofNat 64 line.length, x21 := linePtr, sp := rb.sp - 80#64 } := by
    have hx20 := hsaved.x20_eq; have hx21 := hsaved.x21_eq; have hsp_rc := hsaved.sp_eq
    cases rc; dsimp only at hx20 hx21 hsp_rc; subst hx20 hx21 hsp_rc; rfl
  conv in (regsOwn rc) => rw [hrc]
  sym_steps; norm_regs
  have hcall_sp := strip_prefix_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl removePfxAtom hpl hcode_sp hcode_beq hro_rem
  sym_call hcall_sp
  have hs1 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hsaved hcs
  apply Reaches.assert_pure
    (φ := match Pure.stripBytePrefix removePfxAtom.bytes line with
      | some rest =>
          rb_ret.x0 = linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length ∧
          rb_ret.x0 ≠ 0#64 ∧ rb_ret.x1 = BitVec.ofNat 64 rest.length ∧
          rest = line.drop removePfxAtom.bytes.length
      | none => rb_ret.x0 = 0#64)
    (by sep_frame)
  intro hpost1
  cases hstrip : Pure.stripBytePrefix removePfxAtom.bytes line with
  | none =>
    rw [hstrip] at hpost1
    conv in (regsOwn _) => rw [hpost1]
    sym_branch _hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ hsaved.step_cur hs1
    have hpure' : Pure.parseCliCommand line = parseFromGet line := by
      rw [hpure]; unfold parseFromRemove; rw [hstrip]
    exact Reaches.mono_pre (by sep_cancel)
      (parse_command_from_a0 (onExit := onExit) hpl hcode hcode_sp hcode_dec hcode_beq
        hro_get hro_con hro_wc hro_len hro_emp hro_clr rb rc2 outPtr linePtr dqLine line
        hsp hcap hline_ne0 hline_bnd hout_al hout_bnd hs2 hpure')
  | some rest =>
    rw [hstrip] at hpost1
    rcases hpost1 with ⟨hx0_1, hx0_ne0, hx1_1, _hdrop⟩
    have hline_eq := Pure.stripBytePrefix_eq_append removePfxAtom.bytes line rest hstrip
    obtain ⟨hrest_bnd, hrest_le64, hrest_lt64⟩ := ptr_add_pfx_bounds hline_eq hline_bnd
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine removePfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [hline_eq, List.length_append] at hline_bnd; omega)
    have hbeq0 : (rb_ret.x0 == 0#64) = false := beq_false_of_ne hx0_ne0
    conv in (regsOwn _) => rw [hx1_1]
    sym_branch _hcbz
    (conv => arg 3; rw [hsplit_line])
    have hcall_dec := parse_decimal_u64_atom_ok (onExit := onExit)
      (linePtr + BitVec.ofNat 64 removePfxAtom.bytes.length) dqLine rest hcode_dec
    conv in (regsOwn _) => rw [hx0_1]
    sym_call hcall_dec
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rb_ret := hsaved.step_call hs1 hcs
    apply Reaches.assert_pure
      (φ := match Arm64.parseDecimalU64 rest with
        | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
        | none => rb_ret.x0 = 0#64)
      (by sep_frame)
    intro hpost2
    cases hdec : Arm64.parseDecimalU64 rest with
    | none =>
      rw [hdec] at hpost2
      conv in (regsOwn _) => rw [hpost2]
      sym_branch _htbz
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = none := by
        rw [hpure]; unfold parseFromRemove; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_19c (onExit := onExit) hcode rb rc3 outPtr linePtr
        dqLine line hsp hcap hout_al hout_bnd hs3 hcmd)
      rw [hsplit_line]; sep_cancel
    | some k =>
      rw [hdec] at hpost2
      rcases hpost2 with ⟨hx0_2, hx1_2⟩
      conv in (regsOwn _) => rw [hx0_2, hx1_2]
      sym_branch _htbz
      sym_steps 2
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdSaved rb outPtr linePtr line.length rc3 := hrc3 ▸ hsaved.step_cur hs2
      have hcmd : Pure.parseCliCommand line = some (.remove k) := by
        rw [hpure]; unfold parseFromRemove; rw [hstrip]; dsimp only; rw [hdec]; rfl
      refine Reaches.mono_pre ?_ (parse_command_at_f4 (onExit := onExit) hcode rb rc3 outPtr linePtr
        2#64 k dqLine line (some (.remove k)) hsp hcap hout_al hout_bnd hs3
        (by subst hrc3; rfl) (by subst hrc3; rfl) rfl hcmd)
      rw [hsplit_line]; sep_cancel

private theorem sp_sub80_slots {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hcap : 128 ≤ sp.toNat) :
    let sp0 := sp - 80#64
    sp0.toNat % 16 = 0 ∧ sp0.toNat % 8 = 0 ∧ sp0.toNat + 80 ≤ 2 ^ 64 ∧
      sp0.toNat + 32 ≤ 2 ^ 64 ∧ sp0.toNat ≤ 18446744073709551584 ∧
      (sp0 + 8#64).toNat % 8 = 0 ∧ (sp0 + 8#64).toNat + 16 ≤ 2 ^ 64 ∧
      (sp0 + 24#64).toNat % 8 = 0 ∧ (sp0 + 24#64).toNat + 8 ≤ 2 ^ 64 := by
  intro sp0
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hle : 80#64 ≤ sp := BitVec.le_def.mpr (by show 80 ≤ sp.toNat; omega)
  have hsub : sp0.toNat = sp.toNat - 80 := BitVec.toNat_sub_of_le hle
  have ha8 : (sp0 + 8#64).toNat = sp0.toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have ha24 : (sp0 + 24#64).toNat = sp0.toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem split_rest_bounds {restPtr : BitVec 64} {dq : Dfrac} {rest ks vs : List (BitVec 8)}
    (heq : rest = ks ++ (0x20#8 :: vs))
    (hbnd : restPtr.toNat + rest.length < 2 ^ 64) :
    let vsPtr := restPtr + BitVec.ofNat 64 (ks.length + 1)
    restPtr.toNat + ks.length < 18446744073709551616 ∧
      restPtr.toNat + ks.length ≤ 18446744073709551616 ∧ ks.length < 18446744073709551616 ∧
      vsPtr ≠ 0#64 ∧ vsPtr.toNat + vs.length < 18446744073709551616 ∧
      vsPtr.toNat + vs.length ≤ 18446744073709551616 ∧ vs.length < 18446744073709551616 ∧
      ptsTo restPtr dq rest =
        (ptsTo restPtr dq ks ∗
          ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
          ptsTo vsPtr dq vs) := by
  intro vsPtr
  have hlen : rest.length = ks.length + 1 + vs.length := by
    rw [heq, List.length_append, List.length_cons]; omega
  have hks1_lt : ks.length + 1 < 2 ^ 64 := by omega
  have hvsPtr_nat : vsPtr.toNat = restPtr.toNat + (ks.length + 1) := by
    dsimp only [vsPtr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hks1_lt,
      Nat.mod_eq_of_lt (by omega)]
  have hvs_ne0 : vsPtr ≠ 0#64 := by
    intro hz; have ht := congrArg BitVec.toNat hz; rw [hvsPtr_nat] at ht
    change restPtr.toNat + (ks.length + 1) = 0 at ht; omega
  have hpts : ptsTo restPtr dq rest =
      (ptsTo restPtr dq ks ∗
        ptsTo (restPtr + BitVec.ofNat 64 ks.length) dq [0x20#8] ∗
        ptsTo vsPtr dq vs) := by
    have hcons : (0x20#8 :: vs : List (BitVec 8)) = [0x20#8] ++ vs := rfl
    rw [heq, hcons, ptsTo_append (by rw [List.length_append]; change ks.length + (1 + vs.length) ≤ 2 ^ 64; omega),
      ptsTo_append (by change 1 + vs.length ≤ 2 ^ 64; omega)]
    have hadd : (restPtr + BitVec.ofNat 64 ks.length) + BitVec.ofNat 64 ([0x20#8] : List (BitVec 8)).length = vsPtr := by
      dsimp only [vsPtr, List.length_cons, List.length_nil]
      rw [BitVec.add_assoc]; congr 1; exact (BitVec.ofNat_add ks.length 1).symm
    rw [hadd]
  exact ⟨by omega, by omega, by omega, hvs_ne0, by omega, by omega, by omega, hpts⟩

private structure ParseCmdTailSaved (rb : MachineRegs) (outPtr : BitVec 64) (rc : MachineRegs) : Prop where
  x19_eq : rc.x19 = outPtr
  x23_eq : rc.x23 = rb.x23
  x24_eq : rc.x24 = rb.x24
  x25_eq : rc.x25 = rb.x25
  x26_eq : rc.x26 = rb.x26
  x27_eq : rc.x27 = rb.x27
  x28_eq : rc.x28 = rb.x28
  sp_eq  : rc.sp = rb.sp - 80#64
  d8_eq  : rc.simd.v8.truncate 64 = rb.simd.v8.truncate 64
  d9_eq  : rc.simd.v9.truncate 64 = rb.simd.v9.truncate 64
  d10_eq : rc.simd.v10.truncate 64 = rb.simd.v10.truncate 64
  d11_eq : rc.simd.v11.truncate 64 = rb.simd.v11.truncate 64
  d12_eq : rc.simd.v12.truncate 64 = rb.simd.v12.truncate 64
  d13_eq : rc.simd.v13.truncate 64 = rb.simd.v13.truncate 64
  d14_eq : rc.simd.v14.truncate 64 = rb.simd.v14.truncate 64
  d15_eq : rc.simd.v15.truncate 64 = rb.simd.v15.truncate 64

private theorem ParseCmdTailSaved.init {rb r_pre rb_ret : MachineRegs} {outPtr : BitVec 64}
    (hcs : CalleeSavedPreserved r_pre rb_ret)
    (hx19 : r_pre.x19 = outPtr := by rfl)
    (hx23 : r_pre.x23 = rb.x23 := by rfl)
    (hx24 : r_pre.x24 = rb.x24 := by rfl)
    (hx25 : r_pre.x25 = rb.x25 := by rfl)
    (hx26 : r_pre.x26 = rb.x26 := by rfl)
    (hx27 : r_pre.x27 = rb.x27 := by rfl)
    (hx28 : r_pre.x28 = rb.x28 := by rfl)
    (hsp  : r_pre.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_pre.simd.v8.truncate 64 = rb.simd.v8.truncate 64 := by rfl)
    (hd9  : r_pre.simd.v9.truncate 64 = rb.simd.v9.truncate 64 := by rfl)
    (hd10 : r_pre.simd.v10.truncate 64 = rb.simd.v10.truncate 64 := by rfl)
    (hd11 : r_pre.simd.v11.truncate 64 = rb.simd.v11.truncate 64 := by rfl)
    (hd12 : r_pre.simd.v12.truncate 64 = rb.simd.v12.truncate 64 := by rfl)
    (hd13 : r_pre.simd.v13.truncate 64 = rb.simd.v13.truncate 64 := by rfl)
    (hd14 : r_pre.simd.v14.truncate 64 = rb.simd.v14.truncate 64 := by rfl)
    (hd15 : r_pre.simd.v15.truncate 64 = rb.simd.v15.truncate 64 := by rfl) :
    ParseCmdTailSaved rb outPtr rb_ret :=
  ⟨hcs.x19_eq.trans hx19, hcs.x23_eq.trans hx23, hcs.x24_eq.trans hx24,
   hcs.x25_eq.trans hx25, hcs.x26_eq.trans hx26, hcs.x27_eq.trans hx27,
   hcs.x28_eq.trans hx28, hcs.sp_eq.trans hsp,
   hcs.d8_eq.trans hd8, hcs.d9_eq.trans hd9, hcs.d10_eq.trans hd10, hcs.d11_eq.trans hd11,
   hcs.d12_eq.trans hd12, hcs.d13_eq.trans hd13, hcs.d14_eq.trans hd14, hcs.d15_eq.trans hd15⟩

private theorem ParseCmdTailSaved.step_call {rb rc_simd r_pre rb_ret : MachineRegs} {outPtr : BitVec 64}
    (hsimd : ParseCmdTailSaved rb outPtr rc_simd)
    (hcs : CalleeSavedPreserved r_pre rb_ret)
    (hx19 : r_pre.x19 = outPtr := by rfl)
    (hx23 : r_pre.x23 = rb.x23 := by rfl)
    (hx24 : r_pre.x24 = rb.x24 := by rfl)
    (hx25 : r_pre.x25 = rb.x25 := by rfl)
    (hx26 : r_pre.x26 = rb.x26 := by rfl)
    (hx27 : r_pre.x27 = rb.x27 := by rfl)
    (hx28 : r_pre.x28 = rb.x28 := by rfl)
    (hsp  : r_pre.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_pre.simd.v8.truncate 64 = rc_simd.simd.v8.truncate 64 := by rfl)
    (hd9  : r_pre.simd.v9.truncate 64 = rc_simd.simd.v9.truncate 64 := by rfl)
    (hd10 : r_pre.simd.v10.truncate 64 = rc_simd.simd.v10.truncate 64 := by rfl)
    (hd11 : r_pre.simd.v11.truncate 64 = rc_simd.simd.v11.truncate 64 := by rfl)
    (hd12 : r_pre.simd.v12.truncate 64 = rc_simd.simd.v12.truncate 64 := by rfl)
    (hd13 : r_pre.simd.v13.truncate 64 = rc_simd.simd.v13.truncate 64 := by rfl)
    (hd14 : r_pre.simd.v14.truncate 64 = rc_simd.simd.v14.truncate 64 := by rfl)
    (hd15 : r_pre.simd.v15.truncate 64 = rc_simd.simd.v15.truncate 64 := by rfl) :
    ParseCmdTailSaved rb outPtr rb_ret :=
  ⟨hcs.x19_eq.trans hx19, hcs.x23_eq.trans hx23, hcs.x24_eq.trans hx24,
   hcs.x25_eq.trans hx25, hcs.x26_eq.trans hx26, hcs.x27_eq.trans hx27,
   hcs.x28_eq.trans hx28, hcs.sp_eq.trans hsp,
   hcs.d8_eq.trans (hd8.trans hsimd.d8_eq), hcs.d9_eq.trans (hd9.trans hsimd.d9_eq),
   hcs.d10_eq.trans (hd10.trans hsimd.d10_eq), hcs.d11_eq.trans (hd11.trans hsimd.d11_eq),
   hcs.d12_eq.trans (hd12.trans hsimd.d12_eq), hcs.d13_eq.trans (hd13.trans hsimd.d13_eq),
   hcs.d14_eq.trans (hd14.trans hsimd.d14_eq), hcs.d15_eq.trans (hd15.trans hsimd.d15_eq)⟩

private theorem ParseCmdTailSaved.step_cur {rb rc_simd r_cur : MachineRegs} {outPtr : BitVec 64}
    (hsimd : ParseCmdTailSaved rb outPtr rc_simd)
    (hx19 : r_cur.x19 = outPtr := by rfl)
    (hx23 : r_cur.x23 = rb.x23 := by rfl)
    (hx24 : r_cur.x24 = rb.x24 := by rfl)
    (hx25 : r_cur.x25 = rb.x25 := by rfl)
    (hx26 : r_cur.x26 = rb.x26 := by rfl)
    (hx27 : r_cur.x27 = rb.x27 := by rfl)
    (hx28 : r_cur.x28 = rb.x28 := by rfl)
    (hsp  : r_cur.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_cur.simd.v8.truncate 64 = rc_simd.simd.v8.truncate 64 := by rfl)
    (hd9  : r_cur.simd.v9.truncate 64 = rc_simd.simd.v9.truncate 64 := by rfl)
    (hd10 : r_cur.simd.v10.truncate 64 = rc_simd.simd.v10.truncate 64 := by rfl)
    (hd11 : r_cur.simd.v11.truncate 64 = rc_simd.simd.v11.truncate 64 := by rfl)
    (hd12 : r_cur.simd.v12.truncate 64 = rc_simd.simd.v12.truncate 64 := by rfl)
    (hd13 : r_cur.simd.v13.truncate 64 = rc_simd.simd.v13.truncate 64 := by rfl)
    (hd14 : r_cur.simd.v14.truncate 64 = rc_simd.simd.v14.truncate 64 := by rfl)
    (hd15 : r_cur.simd.v15.truncate 64 = rc_simd.simd.v15.truncate 64 := by rfl) :
    ParseCmdTailSaved rb outPtr r_cur :=
  ⟨hx19, hx23, hx24, hx25, hx26, hx27, hx28, hsp,
   hd8.trans hsimd.d8_eq, hd9.trans hsimd.d9_eq,
   hd10.trans hsimd.d10_eq, hd11.trans hsimd.d11_eq,
   hd12.trans hsimd.d12_eq, hd13.trans hsimd.d13_eq,
   hd14.trans hsimd.d14_eq, hd15.trans hsimd.d15_eq⟩

private theorem ParseCmdTailSaved.to_saved_cur {rb rc_simd r_cur : MachineRegs}
    {outPtr linePtr : BitVec 64} {lineLen : Nat}
    (hsimd : ParseCmdTailSaved rb outPtr rc_simd)
    (hx19 : r_cur.x19 = outPtr := by rfl)
    (hx20 : r_cur.x20 = BitVec.ofNat 64 lineLen := by rfl)
    (hx21 : r_cur.x21 = linePtr := by rfl)
    (hx23 : r_cur.x23 = rb.x23 := by rfl)
    (hx24 : r_cur.x24 = rb.x24 := by rfl)
    (hx25 : r_cur.x25 = rb.x25 := by rfl)
    (hx26 : r_cur.x26 = rb.x26 := by rfl)
    (hx27 : r_cur.x27 = rb.x27 := by rfl)
    (hx28 : r_cur.x28 = rb.x28 := by rfl)
    (hsp  : r_cur.sp = rb.sp - 80#64 := by rfl)
    (hd8  : r_cur.simd.v8.truncate 64 = rc_simd.simd.v8.truncate 64 := by rfl)
    (hd9  : r_cur.simd.v9.truncate 64 = rc_simd.simd.v9.truncate 64 := by rfl)
    (hd10 : r_cur.simd.v10.truncate 64 = rc_simd.simd.v10.truncate 64 := by rfl)
    (hd11 : r_cur.simd.v11.truncate 64 = rc_simd.simd.v11.truncate 64 := by rfl)
    (hd12 : r_cur.simd.v12.truncate 64 = rc_simd.simd.v12.truncate 64 := by rfl)
    (hd13 : r_cur.simd.v13.truncate 64 = rc_simd.simd.v13.truncate 64 := by rfl)
    (hd14 : r_cur.simd.v14.truncate 64 = rc_simd.simd.v14.truncate 64 := by rfl)
    (hd15 : r_cur.simd.v15.truncate 64 = rc_simd.simd.v15.truncate 64 := by rfl) :
    ParseCmdSaved rb outPtr linePtr lineLen r_cur :=
  ⟨hx19, hx20, hx21, hx23, hx24, hx25, hx26, hx27, hx28, hsp,
   hd8.trans hsimd.d8_eq, hd9.trans hsimd.d9_eq,
   hd10.trans hsimd.d10_eq, hd11.trans hsimd.d11_eq,
   hd12.trans hsimd.d12_eq, hd13.trans hsimd.d13_eq,
   hd14.trans hsimd.d14_eq, hd15.trans hsimd.d15_eq⟩

private theorem parse_command_tail_1a4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8)) (cmd : Option Pure.PureCliCmd)
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hsaved : ParseCmdTailSaved rb outPtr rc)
    (hcmd : Pure.parseCliCommand line = cmd) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x1a4#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr cmd)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  obtain ⟨_hsp16, _hsp8, _hsp_bnd⟩ := sp_sub80_align hsp hcap
  rcases hsaved with ⟨_hx19, hx23, hx24, hx25, hx26, hx27, hx28, hsp_rc,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrc : rc = { rc with sp := rb.sp - 80#64 } := by
    cases rc; dsimp only at hsp_rc; subst hsp_rc; rfl
  rw [hrc, hcmd]; dsimp only [parseCmdFrameOwn]
  sym_steps; sym_stack_free; sym_ret

private theorem parse_command_tail_19c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl)
    (rb rc : MachineRegs) (outPtr linePtr : BitVec 64) (dqLine : Dfrac)
    (line : List (BitVec 8))
    (hsp : rb.sp.toNat % 16 = 0) (hcap : 128 ≤ rb.sp.toNat)
    (hout_al : outPtr.toNat % 8 = 0) (hout_bnd : outPtr.toNat + 24 ≤ 2 ^ 64)
    (hsaved : ParseCmdTailSaved rb outPtr rc)
    (hcmd : Pure.parseCliCommand line = none) :
    Reaches onExit (pl.atomAddr parseCommandAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rc ∗ StackBelow (rb.sp - 80#64) 48 ∗
        parseCmdFrameOwn rb ∗ ptsTo linePtr dqLine line ∗ ptsToUninit outPtr 24)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp 128 ∗
        (ptsTo linePtr dqLine line ∗ CliCmdSlotOwn outPtr (Pure.parseCliCommand line))) := by
  have _ := hout_al; have _ := hout_bnd
  have hx19 := hsaved.x19_eq
  have hrc : rc = { rc with x19 := outPtr } := by cases rc; dsimp only at hx19; subst hx19; rfl
  rw [hrc, ptsToUninit_add (addr := outPtr) (m := 8) (n := 16) (by decide)]
  sym_steps 2
  refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc1 hrc1 => ?_
  have hs1 : ParseCmdTailSaved rb outPtr rc1 := by
    subst hrc1
    exact ⟨rfl, hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
      hsaved.x28_eq, hsaved.sp_eq, hsaved.d8_eq, hsaved.d9_eq, hsaved.d10_eq, hsaved.d11_eq,
      hsaved.d12_eq, hsaved.d13_eq, hsaved.d14_eq, hsaved.d15_eq⟩
  refine Reaches.mono_pre ?_
    (parse_command_tail_1a4 (onExit := onExit) hcode rb rc1 outPtr linePtr dqLine line none hsp hcap hs1 hcmd)
  dsimp only [CliCmdSlotOwn]; unfold ptsToU64; sep_cancel

set_option maxHeartbeats 800000 in
/-- `parseCommandAtom` satisfies `parseCommandSpec`, matching `Pure.parseCliCommand line` 1:1. -/
theorem parse_command_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.atomAddr parseCommandAtom.id) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  have hcode_beq : ctx ⊢ CodeAtomLoaded bytesEqAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hcode_sp : ctx ⊢ CodeAtomLoaded stripPrefixAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hcode_split : ctx ⊢ CodeAtomLoaded splitOnceSpaceAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hcode_dec : ctx ⊢ CodeAtomLoaded parseDecimalU64Atom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hcode : ctx ⊢ CodeAtomLoaded parseCommandAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_ins : ctx ⊢ RODataAtomLoaded insertPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_rem : ctx ⊢ RODataAtomLoaded removePfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_get : ctx ⊢ RODataAtomLoaded getPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_con : ctx ⊢ RODataAtomLoaded containsPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_wc : ctx ⊢ RODataAtomLoaded withCapPfxAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_len : ctx ⊢ RODataAtomLoaded lenCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_emp : ctx ⊢ RODataAtomLoaded isEmptyCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have hro_clr : ctx ⊢ RODataAtomLoaded clearCmdAtom pl :=
    Entails.trans hctx (by unfold CliHelpersCodeCtx; sep_cancel)
  have _ := hpl.ven_pc_sp_ins; have _ := hpl.ven_pc_split
  have _ := hpl.ven_pc_dec_ik; have _ := hpl.ven_pc_dec_iv
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [parseCommandSpec]
  apply Reaches.assert_pure (φ := 128 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  apply Reaches.assert_pure
    (φ := rb.x0 = linePtr ∧ rb.x1 = BitVec.ofNat 64 line.length ∧ rb.x8 = outPtr ∧
      linePtr ≠ 0#64 ∧ linePtr.toNat + line.length < 2 ^ 64 ∧
      outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 24 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx8, hline_ne0, hline_bnd, hout_al, hout_bnd⟩
  obtain ⟨hsp16, hsp8, hsp_bnd, hsp32_bnd, hsp32_le, hsp8_al, hsp8_bnd, hsp24_al, hsp24_bnd⟩ :=
    sp_sub80_slots hsp hcap
  have hrb : rb = { rb with x0 := linePtr, x1 := BitVec.ofNat 64 line.length, x8 := outPtr } := by
    cases rb; dsimp only at hx0 hx1 hx8; subst hx0 hx1 hx8; rfl
  conv in (regsOwn rb) => rw [hrb]
  sym_stack_alloc 80
  sym_steps; norm_regs
  simp only [pc_stp_off_64]
  have hcall_sp := strip_prefix_ro_atom_ok (onExit := onExit)
    linePtr dqLine line pl insertPfxAtom hpl hcode_sp hcode_beq hro_ins
  sym_call hcall_sp
  have htail1 : ParseCmdTailSaved rb outPtr rb_ret := ParseCmdTailSaved.init hcs
  apply Reaches.assert_pure
    (φ := match Pure.stripBytePrefix insertPfxAtom.bytes line with
      | some rest =>
          rb_ret.x0 = linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length ∧
          rb_ret.x0 ≠ 0#64 ∧ rb_ret.x1 = BitVec.ofNat 64 rest.length ∧
          rest = line.drop insertPfxAtom.bytes.length
      | none => rb_ret.x0 = 0#64)
    (by sep_frame)
  intro hpost1
  cases hstrip : Pure.stripBytePrefix insertPfxAtom.bytes line with
  | none =>
    rw [hstrip] at hpost1
    conv in (regsOwn _) => rw [hpost1]
    sym_branch _hcbz
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc2 hrc2 => ?_
    have hs2 : ParseCmdSaved rb outPtr linePtr line.length rc2 := hrc2 ▸ htail1.to_saved_cur
    exact Reaches.mono_pre (by dsimp only [parseCmdFrameOwn]; sep_cancel)
      (parse_command_from_74 (onExit := onExit) hpl hcode hcode_sp hcode_dec hcode_beq
        hro_rem hro_get hro_con hro_wc hro_len hro_emp hro_clr
        rb rc2 outPtr linePtr dqLine line hsp hcap hline_ne0 hline_bnd hout_al hout_bnd
        hs2 (parseCliCommand_of_insert_none hstrip))
  | some rest =>
    rw [hstrip] at hpost1
    rcases hpost1 with ⟨hx0_1, hx0_ne0, hx1_1, _hdrop⟩
    have hrest_ne0 : linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length ≠ 0#64 := by rwa [← hx0_1]
    have hline_eq := Pure.stripBytePrefix_eq_append insertPfxAtom.bytes line rest hstrip
    obtain ⟨hrest_bnd, hrest_le64, _hrest_lt64⟩ := ptr_add_pfx_bounds hline_eq hline_bnd
    have hrest_bnd_num :
        (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length).toNat + rest.length < 18446744073709551616 :=
      hrest_bnd
    have hpre_split :
        linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length ≠ 0#64 ∧
          (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length).toNat + rest.length < 18446744073709551616 ∧
          (rb.sp - 80#64).toNat % 8 = 0 ∧
          (rb.sp - 80#64).toNat ≤ 18446744073709551584 :=
      ⟨hrest_ne0, hrest_bnd_num, hsp8, hsp32_le⟩
    have hsplit_line : ptsTo linePtr dqLine line =
        (ptsTo linePtr dqLine insertPfxAtom.bytes ∗
          ptsTo (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length) dqLine rest) := by
      conv => lhs; rw [hline_eq]
      exact ptsTo_append (by rw [hline_eq, List.length_append] at hline_bnd; omega)
    have hbeq0 : (rb_ret.x0 == 0#64) = false := beq_false_of_ne hx0_ne0
    conv in (regsOwn _) => rw [hx1_1]
    sym_branch _hcbz
    (conv => arg 3; rw [hsplit_line])
    conv in (regsOwn _) => rw [hx0_1]
    sym_steps 1; norm_regs
    have hcall_split := split_once_space_atom_ok (onExit := onExit)
      (rb.sp - 80#64) (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length) dqLine rest hcode_split
    sym_call hcall_split
    have htail_sp : ParseCmdTailSaved rb outPtr rb_ret := htail1.step_call hcs
    cases hsp_res : Pure.splitFirstByte 0x20#8 rest with
    | none =>
      (conv => arg 3; dsimp only [SplitOnceSlotOwn]; unfold ptsToU64)
      sym_steps 1
      sym_branch _hcbz2
      refine uninit_of_ptsTo_left (addr := rb.sp - 80#64) (n := 8)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
      have hs3 : ParseCmdTailSaved rb outPtr rc3 := hrc3 ▸ htail_sp.step_cur
      have hcmd : Pure.parseCliCommand line = none := by
        rw [parseCliCommand_of_insert_some hstrip, hsp_res]
      refine Reaches.mono_pre ?_
        (parse_command_tail_19c (onExit := onExit) hcode rb rc3 outPtr linePtr dqLine line
          hsp hcap hout_al hout_bnd hs3 hcmd)
      rw [hsplit_line]; dsimp only [parseCmdFrameOwn]
      rw [ptsToUninit_add (addr := rb.sp - 80#64) (m := 8) (n := 24) (by decide)]
      sep_cancel
    | some pair =>
      rcases pair with ⟨ks, vs⟩
      obtain ⟨hks_bnd, hks_le64, hks_lt64, hvs_ne0, hvs_bnd, hvs_le64, hvs_lt64, hsplit_rest⟩ :=
        split_rest_bounds (dq := dqLine) (Pure.splitFirstByte_eq_append 0x20#8 rest ks vs hsp_res) hrest_bnd
      have hbeq_rest0 : ((linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length) == 0#64) = false :=
        beq_false_of_ne hrest_ne0
      (conv => arg 3; dsimp only [SplitOnceSlotOwn]; unfold ptsToU64)
      sym_steps 1
      sym_branch _hcbz2
      sym_steps 2; norm_regs
      refine uninit_of_ptsTo_left (addr := rb.sp - 80#64) (n := 8)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine uninit_of_ptsTo_left (addr := rb.sp - 80#64 + 8#64) (n := 16)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      refine uninit_of_ptsTo_left (addr := rb.sp - 80#64 + 24#64) (n := 8)
        (by sep_frame; exact Entails.rfl) (by simp [leBytes64]) ?_
      have hmerge32 : ptsToUninit (rb.sp - 80#64) 32 =
          (ptsToUninit (rb.sp - 80#64) 8 ∗
            ptsToUninit (rb.sp - 80#64 + 8#64) 16 ∗
            ptsToUninit (rb.sp - 80#64 + 24#64) 8) := by
        rw [ptsToUninit_add (addr := rb.sp - 80#64) (m := 8) (n := 24) (by decide),
          ptsToUninit_add (addr := rb.sp - 80#64 + 8#64) (m := 16) (n := 8) (by decide)]
        have hadd24 : rb.sp - 80#64 + 8#64 + 16#64 = rb.sp - 80#64 + 24#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [hadd24]
      (conv => arg 3; rw [hsplit_rest])
      have hcall_dk := parse_decimal_u64_atom_ok (onExit := onExit)
        (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length) dqLine ks hcode_dec
      sym_call hcall_dk
      have htail_dk : ParseCmdTailSaved rb outPtr rb_ret := htail_sp.step_call hcs
      apply Reaches.assert_pure
        (φ := match Arm64.parseDecimalU64 ks with
          | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
          | none => rb_ret.x0 = 0#64)
        (by sep_frame)
      intro hpost_dk
      cases hdec_k : Arm64.parseDecimalU64 ks with
      | none =>
        rw [hdec_k] at hpost_dk
        conv in (regsOwn _) => rw [hpost_dk]
        sym_branch _htbz_k
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc3 hrc3 => ?_
        have hs3 : ParseCmdTailSaved rb outPtr rc3 := hrc3 ▸ htail_dk.step_cur
        have hcmd : Pure.parseCliCommand line = none := by
          rw [parseCliCommand_of_insert_some hstrip, hsp_res]; dsimp only; rw [hdec_k]
        refine Reaches.mono_pre ?_
          (parse_command_tail_19c (onExit := onExit) hcode rb rc3 outPtr linePtr dqLine line
            hsp hcap hout_al hout_bnd hs3 hcmd)
        rw [hsplit_line, hsplit_rest]; dsimp only [parseCmdFrameOwn]; rw [hmerge32]; sep_cancel
      | some k =>
        rw [hdec_k] at hpost_dk
        rcases hpost_dk with ⟨hx0_dk, hx1_dk⟩
        conv in (regsOwn _) => rw [hx0_dk, hx1_dk]
        sym_branch _htbz_k
        sym_steps 3; norm_regs
        have hvs_addr :
            (linePtr + BitVec.ofNat 64 insertPfxAtom.bytes.length) + BitVec.ofNat 64 (ks.length + 1) =
              linePtr + BitVec.ofNat 64 (insertPfxAtom.bytes.length + (ks.length + 1)) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have hvs_le64' :
            (linePtr + BitVec.ofNat 64 (insertPfxAtom.bytes.length + (ks.length + 1))).toNat + vs.length ≤
              18446744073709551616 := by
          rwa [← hvs_addr]
        (conv => arg 3; rw [hvs_addr])
        have hcall_dv := parse_decimal_u64_atom_ok (onExit := onExit)
          (linePtr + BitVec.ofNat 64 (insertPfxAtom.bytes.length + (ks.length + 1)))
          dqLine vs hcode_dec
        sym_call hcall_dv
        have htail_dv : ParseCmdTailSaved rb outPtr rb_ret := htail_dk.step_call hcs
        apply Reaches.assert_pure
          (φ := match Arm64.parseDecimalU64 vs with
            | some v => rb_ret.x0 = 1#64 ∧ rb_ret.x1 = v
            | none => rb_ret.x0 = 0#64)
          (by sep_frame)
        intro hpost_dv
        cases hdec_v : Arm64.parseDecimalU64 vs with
        | none =>
          rw [hdec_v] at hpost_dv
          conv in (regsOwn _) => rw [hpost_dv]
          sym_branch _htbz_v
          refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc4 hrc4 => ?_
          have hs4 : ParseCmdTailSaved rb outPtr rc4 := hrc4 ▸ htail_dv.step_cur
          have hcmd : Pure.parseCliCommand line = none := by
            rw [parseCliCommand_of_insert_some hstrip, hsp_res]; dsimp only
            rw [hdec_k]; dsimp only; rw [hdec_v]
          refine Reaches.mono_pre ?_
            (parse_command_tail_19c (onExit := onExit) hcode rb rc4 outPtr linePtr dqLine line
              hsp hcap hout_al hout_bnd hs4 hcmd)
          rw [hsplit_line, hsplit_rest, hvs_addr]; dsimp only [parseCmdFrameOwn]; rw [hmerge32]; sep_cancel
        | some v =>
          rw [hdec_v] at hpost_dv
          rcases hpost_dv with ⟨hx0_dv, hx1_dv⟩
          conv in (regsOwn _) => rw [hx0_dv, hx1_dv]
          sym_branch _htbz_v
          rw [ptsToUninit_add (addr := outPtr) (m := 16) (n := 8) (by decide)]
          sym_steps 3
          refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc4 hrc4 => ?_
          have hs4 : ParseCmdTailSaved rb outPtr rc4 := hrc4 ▸ htail_dv.step_cur
          have hcmd : Pure.parseCliCommand line = some (.insert k v) := by
            rw [parseCliCommand_of_insert_some hstrip, hsp_res]; dsimp only
            rw [hdec_k]; dsimp only; rw [hdec_v]
          refine Reaches.mono_pre ?_
            (parse_command_tail_1a4 (onExit := onExit) hcode rb rc4 outPtr linePtr dqLine line
              (some (.insert k v)) hsp hcap hs4 hcmd)
          rw [hsplit_line, hsplit_rest, hvs_addr, ptsTo_pair_u64_split]
          dsimp only [CliCmdSlotOwn, parseCmdFrameOwn]; unfold ptsToU64
          rw [hmerge32]; sep_cancel

@[fn_spec "_RNvCsgSBH4q8JdHO_13hashbrown_cli13parse_command"]
theorem parse_command_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (outPtr linePtr : BitVec 64) (dqLine : Dfrac) (line : List (BitVec 8))
    (hpl : CliHelpersPlacement pl)
    (hctx : ctx ⊢ CliHelpersCodeCtx pl) :
    AbiCallOk onExit (pl.symAddr parseCommandSym) ctx
      (parseCommandSpec outPtr linePtr dqLine line) := by
  rw [hpl.sym_parse_command]
  exact parse_command_atom_ok outPtr linePtr dqLine line hpl hctx

/-! ## 7. `Stdout` Literal Fast Path, `print_bool`, & `print_u64` -/

/-- Lift `StdoutFmtWriteDeps` to a stronger persistent context `ctx ⊢ ctx0`. -/
theorem liftStdoutFmtWriteDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx0 ctx : SepProp} [SepPersistent ctx0] [SepPersistent ctx]
    {outBytes : List (BitVec 8)}
    (hctx : ctx ⊢ ctx0) (d : StdoutFmtWriteDeps onExit pl ctx0 outBytes) :
    StdoutFmtWriteDeps onExit pl ctx outBytes where
  hvtab_adapt := Entails.trans hctx d.hvtab_adapt
  hcode_astr  := Entails.trans hctx d.hcode_astr
  hcode_lwa   := Entails.trans hctx d.hcode_lwa
  hcode_mr    := Entails.trans hctx d.hcode_mr
  hcode_fl    := Entails.trans hctx d.hcode_fl
  hcode_uw    := Entails.trans hctx d.hcode_uw
  hgot_os     := Entails.trans hctx d.hgot_os
  hsym_lwa    := d.hsym_lwa
  hsym_mr     := d.hsym_mr
  hven_astr   := d.hven_astr
  hven_mr     := d.hven_mr
  hven_mc1    := d.hven_mc1
  hven_fl     := d.hven_fl
  hven_mc2    := d.hven_mc2
  hven_uw     := d.hven_uw
  hven_mc3    := d.hven_mc3
  hven_fl_wr  := d.hven_fl_wr
  hven_fl_mm  := d.hven_fl_mm
  hven_uw_wr  := d.hven_uw_wr
  hwrite      := fun dq bs out => AbiCallOk.mono_ctx hctx (d.hwrite dq bs out)
  hmemcpy     := fun dq s => AbiCallOk.mono_ctx hctx (d.hmemcpy dq s)
  hmemmove    := AbiCallOk.mono_ctx hctx d.hmemmove
  hsym_fw     := d.hsym_fw
  hcode_fw    := Entails.trans hctx d.hcode_fw
  hcode_disp  := Entails.trans hctx d.hcode_disp
  hcode_inner := Entails.trans hctx d.hcode_inner
  hlut        := Entails.trans hctx d.hlut
  hsym_pad    := d.hsym_pad
  hcode_pad   := Entails.trans hctx d.hcode_pad
  hcode_wp    := Entails.trans hctx d.hcode_wp
  hven_inner  := d.hven_inner
  hven_pad    := d.hven_pad
  hven_wp     := d.hven_wp

/-- Thread and `STDOUT` global invariants shared across all CLI `Stdout` calls. -/
structure StdoutCliInvs (pl : LinkPlacement) (tp tid : BitVec 64) : Prop where
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64
  tid_nonnull : tid ≠ 0#64
  tls_align : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0

/-- Read-only runtime environment (`OUTPUT_CAPTURE_USED`, `tpidr_el0`, TLS thread ID, LSE flag)
    preserved verbatim across every CLI `Stdout` call. -/
def StdoutCliEnv (pl : LinkPlacement) (tp tid : BitVec 64)
    (dqCap dqTp dqTid dqLse : Dfrac) (lseFlag : BitVec 8) : SepProp :=
  ptsToU8 (pl.atomAddr outputCaptureUsedAtom.id) dqCap 0#8 ∗
  tpidrOwn dqTp tp ∗
  ptsToU64 (tp + currentThreadIdTlsOff pl) dqTid tid ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag

/-- Unified `Stdout` global + stream ownership across cold-start (`sc = true`: uninitialized
    `RWDataAtomInit stdoutGlobalAtom pl`) and steady-state (`sc = false`: initialized
    `StdoutInstanceReady pl m []` with empty `LineWriter` buffer). -/
def StdoutCliOwn {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (sc : Bool) (outBytes : List (BitVec 8)) : SepProp :=
  (if sc then RWDataAtomInit stdoutGlobalAtom pl else StdoutInstanceReady pl m []) ∗
  stdoutStream outBytes

/-- Stack budget upper-bounding both cold-start and steady-state `stdio::_print` calls. -/
def stdioPrintCliStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {m : MallocngIface onExit pl} (rs : RustStdIface onExit pl m) : Nat :=
  96 + Nat.max (176 + rs.allocStackNeed) 576

private theorem lineWriterStep_empty_of_last_newline (outBytes bs : List (BitVec 8))
    (hne : 0 < bs.length)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1)) :
    RustStd.Pure.lineWriterStep outBytes [] bs = (outBytes ++ bs, []) := by
  rw [RustStd.Pure.lineWriterStep_of_some hlast]
  have h1 : bs.length - 1 + 1 = bs.length := by omega
  rw [h1, List.nil_append, List.take_length, List.drop_length]

private theorem fw_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by rw [BitVec.add_assoc]; rfl
private theorem fw_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by rw [BitVec.add_assoc]; rfl

private theorem step_atom_tail_call_br_framed {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {rn : Reg} {entry : BitVec 64}
    {ctx P R : SepProp} [SepPersistent ctx]
    {rb rb_cur : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {callerPost : MachineRegs → SepProp}
    (hpre : P ⊢ spec.pre rb_cur ∗ ctx ∗ StackBelow rb.sp cap ∗ R)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.br rn))
    (htarget : rb_cur.readReg64 rn = entry)
    (hcs : CalleeSavedPreserved rb rb_cur)
    (hx30 : rb_cur.x30 = rb.x30)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcap : spec.stackNeed ≤ cap)
    (hok : AbiCallOk onExit entry ctx spec)
    (hpost : ∀ rb', CalleeSavedPreserved rb rb' →
      spec.post rb_cur rb' ∗ R ⊢ callerPost rb') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (regsOwn rb_cur ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ callerPost rb') := by
  refine Reaches.mono_pre ?_
    (step_atom_tail_call_br hcode hoff_align hoff_bound hnone halign_atom hdec
      htarget hcs hx30 hsp hcap hok hpost)
  refine Entails.trans (sepConj_mono_right (regsOwn rb_cur) hpre) ?_
  sep_perm

/-- `core::fmt::write` fast path (`x3 = 2 * bs.length + 1`, odd `as_str()` representation) on
    `Adapter<StdoutLock>` for newline-terminated static byte slices of length `5` or `6`
    (`"true\n"`, `"false\n"`, `"none\n"`), flushing `bs` directly to `stdoutStream`. -/
theorem core_fmt_write_literal_stdout_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr lockPtr bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8))
    (hlen_cases : bs.length = 5 ∨ bs.length = 6)
    (hlast : RustStd.Pure.findLastByte bs RustStd.Pure.NEWLINE_BYTE = some (bs.length - 1))
    (hstr_bnd : strPtr.toNat + bs.length ≤ 2 ^ 64)
    (hab : StdoutAdapterBounds adapterPtr lockPtr (stdoutGlobalAddr pl) 1024#64 bufPtr)
    (hdeps : StdoutFmtWriteDeps onExit pl ctx outBytes) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr (adapterStdoutLockVtableAddr pl)
        strPtr (BitVec.ofNat 64 (2 * bs.length + 1)) 256
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream outBytes)
        (ptsToU64 adapterPtr .full lockPtr ∗ ptsToU64 lockPtr .full (stdoutGlobalAddr pl) ∗
          stdoutRefCellWriter (stdoutGlobalAddr pl) 1024#64 bufPtr [] ∗
          ptsTo strPtr dq bs ∗ stdoutStream (outBytes ++ bs))
        0#32) := by
  rw [hdeps.hsym_fw]
  have hcode_fw := hdeps.hcode_fw
  have hws_ok := adapter_stdout_lock_write_str_of_deps adapterPtr .full lockPtr .full
    (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes
    (RustStd.Pure.LineWriterBufInv_init _) hdeps
  rcases hab with ⟨hadapt_al, hlock_al, hr_al, hr_bnd, hbuf_bnd, hcap_err⟩
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [coreFmtWriteTargetSpec]
  apply Reaches.assert_pure
    (φ := rb.x0 = adapterPtr ∧ rb.x1 = adapterStdoutLockVtableAddr pl ∧
      rb.x2 = strPtr ∧ rb.x3 = BitVec.ofNat 64 (2 * bs.length + 1))
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3⟩
  apply Reaches.assert_pure (φ := (adapterStdoutLockVtableAddr pl + 24#64).toNat % 8 = 0)
    (Entails.trans (by sep_frame : _ ⊢ ctx)
      (Entails.trans hdeps.hvtab_adapt (adapterVtable_slot24_align pl)))
  intro hvt_slot_align
  have hvtab_slot : ctx ⊢ ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
      (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)) :=
    Entails.trans hdeps.hvtab_adapt (adapterStdoutLockVtable_write_str_slot pl)
  sym_stack_alloc 112
  sym_steps 10
  simp only [fw_off_64, fw_off_80, fw_off_96]; rw [hx0, hx1, hx2, hx3]
  rcases hlen_cases with hlen | hlen
  · have hargs : BitVec.ofNat 64 (2 * bs.length + 1) = 11#64 := by rw [hlen]
    have hfit : ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat := by
      rw [hlen]; decide
    have hlws := lineWriterStep_empty_of_last_newline outBytes bs (by omega) hlast
    conv in (regsOwn _) => rw [hargs]
    sym_branch _htbnz
    apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
    sym_steps 11
    norm_regs
    sym_stack_free
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    refine step_atom_tail_call_br_framed
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
      (pl := pl) (off := 0x188) (rn := .gpr 3#5)
      (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
      (ctx := ctx)
      (R := ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
        (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)))
      (rb := rb) (rb_cur := rc) (cap := 256)
      (spec := adapterStdoutLockWriteStrSpec adapterPtr .full lockPtr .full
        (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes)
      ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by subst hrc; rfl)
      (by subst hrc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrc; rfl) hsp (Nat.le_refl 256) hws_ok ?_
    · dsimp only [adapterStdoutLockWriteStrSpec]
      have hx_rc : rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length := by
        subst hrc; rw [hlen]; exact ⟨rfl, rfl, rfl⟩
      have hp : (rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 56 ≤ 2 ^ 64 ∧
          bufPtr.toNat + (1024#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          (1024#64 : BitVec 64).toNat < MuslRust.syscallErrThreshold.toNat ∧
          ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat) = True :=
        propext ⟨fun _ => trivial, fun _ =>
          ⟨hx_rc.1, hx_rc.2.1, hx_rc.2.2, hadapt_al, hlock_al, hr_al, hr_bnd,
           hbuf_bnd, hstr_bnd, hcap_err, hfit⟩⟩
      rw [hp, pure_true]; sep_cancel
    · intro rb' _hcs'
      dsimp only [adapterStdoutLockWriteStrSpec]
      rw [hlws]
      dsimp only
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hx0_ret
      have htr : (rb'.x0.truncate 32 = 0#32) = True :=
        propext ⟨fun _ => trivial, fun _ => by rw [hx0_ret]; rfl⟩
      rw [htr, pure_true]; sep_frame
  · have hargs : BitVec.ofNat 64 (2 * bs.length + 1) = 13#64 := by rw [hlen]
    have hfit : ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat := by
      rw [hlen]; decide
    have hlws := lineWriterStep_empty_of_last_newline outBytes bs (by omega) hlast
    conv in (regsOwn _) => rw [hargs]
    sym_branch _htbnz
    apply Reaches.with_ctx_ptsTo_discarded hvtab_slot
    sym_steps 11
    norm_regs
    sym_stack_free
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rc hrc => ?_
    refine step_atom_tail_call_br_framed
      (atom := rNvNtCs2kXltWtc1W_4core3fmt5writeAtom)
      (pl := pl) (off := 0x188) (rn := .gpr 3#5)
      (entry := pl.atomAddr adapterStdoutLockWriteStrAtom.id)
      (ctx := ctx)
      (R := ptsTo (adapterStdoutLockVtableAddr pl + 24#64) .discarded
        (leBytes64 (pl.atomAddr adapterStdoutLockWriteStrAtom.id)))
      (rb := rb) (rb_cur := rc) (cap := 256)
      (spec := adapterStdoutLockWriteStrSpec adapterPtr .full lockPtr .full
        (stdoutGlobalAddr pl) 1024#64 bufPtr strPtr dq bs [] outBytes)
      ?_ hcode_fw (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by subst hrc; rfl)
      (by subst hrc; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (by subst hrc; rfl) hsp (Nat.le_refl 256) hws_ok ?_
    · dsimp only [adapterStdoutLockWriteStrSpec]
      have hx_rc : rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length := by
        subst hrc; rw [hlen]; exact ⟨rfl, rfl, rfl⟩
      have hp : (rc.x0 = adapterPtr ∧ rc.x1 = strPtr ∧ rc.x2 = BitVec.ofNat 64 bs.length ∧
          adapterPtr.toNat % 8 = 0 ∧ lockPtr.toNat % 8 = 0 ∧
          (stdoutGlobalAddr pl).toNat % 8 = 0 ∧ (stdoutGlobalAddr pl).toNat + 56 ≤ 2 ^ 64 ∧
          bufPtr.toNat + (1024#64 : BitVec 64).toNat ≤ 2 ^ 64 ∧
          strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          (1024#64 : BitVec 64).toNat < MuslRust.syscallErrThreshold.toNat ∧
          ([] : List (BitVec 8)).length + bs.length < (1024#64 : BitVec 64).toNat) = True :=
        propext ⟨fun _ => trivial, fun _ =>
          ⟨hx_rc.1, hx_rc.2.1, hx_rc.2.2, hadapt_al, hlock_al, hr_al, hr_bnd,
           hbuf_bnd, hstr_bnd, hcap_err, hfit⟩⟩
      rw [hp, pure_true]; sep_cancel
    · intro rb' _hcs'
      dsimp only [adapterStdoutLockWriteStrSpec]
      rw [hlws]
      dsimp only
      simp only [sepConj_assoc]
      apply pure_sepConj_elim_left; intro hx0_ret
      have htr : (rb'.x0.truncate 32 = 0#32) = True :=
        propext ⟨fun _ => trivial, fun _ => by rw [hx0_ret]; rfl⟩
      rw [htr, pure_true]; sep_frame

end CaseStudies.Hashbrown

end
