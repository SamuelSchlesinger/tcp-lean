/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure

/-!
# `core::slice::memchr::memchr_aligned` Proof (`VerifiedLibraries.RustStd.Proofs.Fmt.MemchrAligned`)

Verifies `rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom`
(`@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned"]`) across all three phases:
1. Unaligned prefix byte-by-byte forward scan (`+0x34 .. +0x48`),
2. 16-byte SWAR Mycroft forward scan (`+0x74 .. +0xa8`, backed by `Pure.swar16_forward_no_match`),
3. Remaining tail byte-by-byte forward scan (`+0xac .. +0xd8`),
proving exact functional equivalence with `Pure.findFirstByte bs (rb.x0.truncate 8)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-- Pure postcondition encoding Rust's `Option<usize>` return in `(x0, x1)`:
    `(1, idx)` for `some idx` and `x0 = 0` for `none`. -/
@[expose] def memchrOptionPost (res : Option Nat) (rb' : MachineRegs) : Prop :=
  Option.casesOn res (rb'.x0 = 0#64) (fun idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx)

/-- ABI contract for `core::slice::memchr::memchr_aligned(needle: u8, text: &[u8]) -> Option<usize>`.
    Requires `16 ≤ bs.length` (the `2 * size_of::<usize>()` slice-length precondition of
    `memchr_aligned`). Returns `(x0 = 1, x1 = idx)` when `Pure.findFirstByte bs needle = some idx`
    and `x0 = 0` when `none`, preserving `ptsTo ptr dq bs` with zero stack usage. -/
@[expose] def memchrAlignedSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun rb rb' =>
    ⌜memchrOptionPost (Pure.findFirstByte bs (rb.x0.truncate 8)) rb'⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memchrAlignedSpec

/-! ## Pure BitVec & Slice Read Helpers -/

private abbrev memchrAtom : CodeAtom :=
  rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom

private theorem readSlice1_eq_singleton {bs : List (BitVec 8)} {idx : Nat} (h : idx < bs.length) :
    AtomSep.Pure.readSlice bs idx 1 = [bs[idx]'h] := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    have hi : i = 0 := by simp at h2; omega
    subst hi
    simp

private theorem readSlice16_eq_leBytes64_pair {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 16 =
      leBytes64 (word64OfBytesLE bs off) ++ leBytes64 (word64OfBytesLE bs (off + 8)) := by
  unfold AtomSep.Pure.readSlice
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off) (by omega),
    AtomSep.Pure.leBytes64_word64OfBytesLE (xs := bs) (off := off + 8) (by omega)]
  rw [show (16 : Nat) = 8 + 8 by rfl, List.take_add, List.drop_drop]

private theorem and_w0_ff_eq_zext8 (x : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x) &&& 1095216660735#64)) =
      (x.truncate 8).zeroExtend 64 := by
  have hmask : ∀ j : Fin 32, (1095216660735#64 : BitVec 64).getLsbD j.val = decide (j.val < 8) := by
    decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.truncate_eq_setWidth,
    BitVec.zeroExtend, hi, decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · have hm := hmask ⟨i, hi32⟩
    simp only [hi32, decide_true, Bool.true_and, hm]
    by_cases hi8 : i < 8 <;> simp [hi8]
  · simp [hi32, show ¬(i < 8) by omega]

private theorem zext32_of_zext64_8 (b : BitVec 8) :
    BitVec.setWidth 32 (b.zeroExtend 64) = b.zeroExtend 32 :=
  BitVec.setWidth_setWidth_of_le b (by decide)

private theorem zeroExtend32_eq_iff_8 {a b : BitVec 8} :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  cases h : (a == b)
  · have hne : a ≠ b := beq_eq_false_iff_ne.mp h
    exact beq_eq_false_iff_ne.mpr fun heq => hne (by
      have := congrArg (BitVec.truncate 8) heq
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using this)
  · rw [beq_iff_eq.mp h]; simp

private theorem bv64_ofNat_add {a b : Nat} (_h : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, hp]
  omega

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  have hbv : BitVec.ofNat 64 b ≤ BitVec.ofNat 64 a := by
    rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat, hp]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le hbv]; simp only [BitVec.toNat_ofNat, hp]; omega

private theorem bv64_ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a == BitVec.ofNat 64 b) = decide (a = b) := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  by_cases h : a = b
  · subst h; simp
  · simp only [h, decide_false]
    exact beq_eq_false_iff_ne.mpr fun heq => h (by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact this)

private theorem bv64_ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem bv64_ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem swar_movk_const :
    (0x0101010101010101#64 &&& ~~~(0xffff#64 <<< 0)) ||| (BitVec.zeroExtend 64 256#16 <<< 0) =
      0x0101010101010100#64 := by
  decide

/-! ## Phase 3: Tail Byte-by-Byte Scan (`+0xac .. +0xd8`) -/

private theorem memchr_tail_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64) (_hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ∀ (rem cur : Nat) (_hpos : 1 ≤ rem) (_hsum : cur + rem = bs.length)
      (_hfind : Pure.findFirstByte bs (rb.x0.truncate 8) =
        Pure.findFirstByteFrom bs (rb.x0.truncate 8) cur)
      (rb_cur : MachineRegs)
      (_hcs : CalleeSavedPreserved rb rb_cur)
      (_hx30 : rb_cur.x30 = rb.x30)
      (_hx0 : rb_cur.x0 = 1#64)
      (_hx1 : rb_cur.x1 = ptr)
      (_hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
      (_hx8 : rb_cur.x8 = BitVec.ofNat 64 cur)
      (_hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64),
      Reaches onExit (pl.atomAddr memchrAtom.id + 0xb8#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb.sp 0 ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗ (memchrAlignedSpec ptr dq bs).post rb rb') := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro cur _ hsum hfind rb_cur hcs hx30 hx0 hx1 hx2 hx8 hx9
    have hcur_lt : cur < bs.length := by omega
    norm_regs
    conv => arg 3; rw [hx0, hx1, hx2, hx8, hx9]
    ptsTo_focus ptr cur 1
    have hpts1 : ptsTo (ptr + BitVec.ofNat 64 cur) dq (AtomSep.Pure.readSlice bs cur 1) =
        ptsTo (ptr + BitVec.ofNat 64 cur) dq [bs[cur]'hcur_lt] := by
      rw [readSlice1_eq_singleton hcur_lt]
    sep_rw [hpts1]
    sym_steps to 0xc0
    sep_rw [← hpts1]
    ptsTo_unfocus ptr
    conv => arg 3; simp only [zext32_of_zext64_8, zeroExtend32_eq_iff_8]
    sym_branch heq_b
    · have hmatch : bs[cur]'hcur_lt = rb.x0.truncate 8 := beq_iff_eq.mp heq_b
      have hres : Pure.findFirstByte bs (rb.x0.truncate 8) = some cur := by
        rw [hfind, Pure.findFirstByteFrom_step_eq hcur_lt hmatch]
      sym_steps to 0xd8
      dsimp only [memchrAlignedSpec]
      sym_ret
      rw [hres]; exact ⟨rfl, rfl⟩
    · have hne : bs[cur]'hcur_lt ≠ rb.x0.truncate 8 := beq_eq_false_iff_ne.mp heq_b
      have hfind' : Pure.findFirstByte bs (rb.x0.truncate 8) =
          Pure.findFirstByteFrom bs (rb.x0.truncate 8) (cur + 1) := by
        rw [hfind, Pure.findFirstByteFrom_step_ne hcur_lt hne]
      sym_steps to 0xcc
      conv =>
        arg 3
        rw [show BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) from
          bv64_ofNat_add (by omega)]
      sym_branch hne_end
      · have hne_nat : bs.length ≠ cur + 1 := by
          have hfalse : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 (cur + 1)) = false := by
            simpa [bne] using hne_end
          rw [bv64_ofNat_eq_iff hlen64 (by omega)] at hfalse
          exact of_decide_eq_false hfalse
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
          v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8, x9]
        refine Reaches.mono_pre (by sep_perm)
          (ih (cur + 1) (by omega) (by omega) hfind' rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption,
            by simp [*], by simp [*], by simp [*], by simp [*],
            by simp [*], by simp [*], by simp [*], by simp [*]⟩
        · rw [← hx30]; assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
      · have heq_nat : bs.length = cur + 1 := by
          have htrue : (BitVec.ofNat 64 bs.length == BitVec.ofNat 64 (cur + 1)) = true := by
            simpa [bne] using hne_end
          rw [bv64_ofNat_eq_iff hlen64 (by omega)] at htrue
          exact of_decide_eq_true htrue
        have hres : Pure.findFirstByte bs (rb.x0.truncate 8) = none := by
          rw [hfind', Pure.findFirstByteFrom_ge (by omega)]
        sym_steps to 0xd8
        dsimp only [memchrAlignedSpec]
        sym_ret
        rw [hres]; rfl

private theorem memchr_tail_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64) (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (cur : Nat) (hcur : cur ≤ bs.length)
    (hfind : Pure.findFirstByte bs (rb.x0.truncate 8) =
      Pure.findFirstByteFrom bs (rb.x0.truncate 8) cur)
    (rb_cur : MachineRegs)
    (hcs : CalleeSavedPreserved rb rb_cur) (hx30 : rb_cur.x30 = rb.x30)
    (hx1 : rb_cur.x1 = ptr) (hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
    (hx8 : rb_cur.x8 = BitVec.ofNat 64 cur)
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64) :
    Reaches onExit (pl.atomAddr memchrAtom.id + 0xac#64)
      (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb.sp 0 ∗ ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗ (memchrAlignedSpec ptr dq bs).post rb rb') := by
  norm_regs
  conv => arg 3; rw [hx1, hx2, hx8, hx9]
  sym_steps to 0xb0
  sym_branch heq
  · have hcur_eq : bs.length = cur := by
      rw [bv64_ofNat_eq_iff hlen64 (by omega)] at heq
      exact of_decide_eq_true heq
    have hres : Pure.findFirstByte bs (rb.x0.truncate 8) = none := by
      rw [hfind, Pure.findFirstByteFrom_ge (by omega)]
    sym_steps to 0xd8
    dsimp only [memchrAlignedSpec]
    sym_ret
    rw [hres]; rfl
  · have hcur_lt : cur < bs.length := by
      rw [bv64_ofNat_eq_iff hlen64 (by omega)] at heq
      have hne := of_decide_eq_false heq
      omega
    sym_steps to 0xb8
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8, x9]
    refine Reaches.mono_pre (by sep_perm)
      (memchr_tail_loop rb ptr dq bs hlen64 hptr_bnd (bs.length - cur) cur (by omega) (by omega)
        hfind rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption,
        by simp [*], by simp [*], by simp [*], by simp [*],
        by simp [*], by simp [*], by simp [*], by simp [*]⟩
    · rw [← hx30]; assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption

/-! ## Phase 2: 16-Byte Forward SWAR Loop (`+0x5c .. +0xa8`) -/

private theorem memchr_swar_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    ∀ (q cur : Nat) (_hcur16 : cur + 16 ≤ bs.length)
      (_hq : (bs.length - cur - 16) / 16 = q)
      (_hfind : Pure.findFirstByte bs (rb.x0.truncate 8) =
        Pure.findFirstByteFrom bs (rb.x0.truncate 8) cur)
      (rb_cur : MachineRegs)
      (_hcs : CalleeSavedPreserved rb rb_cur) (_hx30 : rb_cur.x30 = rb.x30)
      (_hx1 : rb_cur.x1 = ptr) (_hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
      (_hx8 : rb_cur.x8 = BitVec.ofNat 64 cur)
      (_hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
      (_hx11 : rb_cur.x11 = BitVec.ofNat 64 (bs.length - 16))
      (_hx12 : rb_cur.x12 = Pure.repeatByte64 (rb.x0.truncate 8))
      (_hx13 : rb_cur.x13 = 0x0101010101010100#64)
      (_hx14 : rb_cur.x14 = 0x8080808080808080#64),
      Reaches onExit (pl.atomAddr memchrAtom.id + 0x74#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb.sp 0 ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗ (memchrAlignedSpec ptr dq bs).post rb rb') := by
  intro q
  induction q with
  | zero =>
    intro cur hcur16 hq hfind rb_cur hcs hx30 hx1 hx2 hx8 hx9 hx11 hx12 hx13 hx14
    norm_regs
    conv => arg 3; rw [hx1, hx2, hx8, hx9, hx11, hx12, hx13, hx14]
    ptsTo_focus ptr cur 16
    have hpts16 : ptsTo (ptr + BitVec.ofNat 64 cur) dq (AtomSep.Pure.readSlice bs cur 16) =
        ptsTo (ptr + BitVec.ofNat 64 cur) dq
          (leBytes64 (word64OfBytesLE bs cur) ++ leBytes64 (word64OfBytesLE bs (cur + 8))) := by
      rw [readSlice16_eq_leBytes64_pair hcur16]
    sep_rw [hpts16]
    sym_steps to 0x9c
    sep_rw [← hpts16]
    ptsTo_unfocus ptr
    sym_branch hhit
    · sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
        v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9]
      refine Reaches.mono_pre (by sep_perm)
        (memchr_tail_entry rb ptr dq bs hlen64 hptr_bnd cur (by omega) hfind rbNext ?_ ?_ ?_ ?_ ?_ ?_)
      · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption,
          by simp [*], by simp [*], by simp [*], by simp [*],
          by simp [*], by simp [*], by simp [*], by simp [*]⟩
      · rw [← hx30]; assumption
      · assumption
      · assumption
      · assumption
      · assumption
    · have hzero : Pure.swarPairTest
          (word64OfBytesLE bs cur ^^^ Pure.repeatByte64 (rb.x0.truncate 8))
          (word64OfBytesLE bs (cur + 8) ^^^ Pure.repeatByte64 (rb.x0.truncate 8)) = 0#64 := by
        simpa [Pure.swarPairTest, Pure.swarMask, bne] using hhit
      have hfind' : Pure.findFirstByte bs (rb.x0.truncate 8) =
          Pure.findFirstByteFrom bs (rb.x0.truncate 8) (cur + 16) := by
        rw [hfind, Pure.swar16_forward_no_match hcur16 hzero]
      sym_steps to 0xa8
      conv =>
        arg 3
        rw [show BitVec.ofNat 64 cur + 16#64 = BitVec.ofNat 64 (cur + 16) from
          bv64_ofNat_add (by omega)]
      sym_branch hls
      · exfalso
        have hle : cur + 16 ≤ bs.length - 16 :=
          (bv64_ofNat_le_iff (by omega) (by omega)).mp (of_decide_eq_true (by simpa using hls))
        omega
      · sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
          v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9]
        refine Reaches.mono_pre (by sep_perm)
          (memchr_tail_entry rb ptr dq bs hlen64 hptr_bnd (cur + 16) hcur16 hfind' rbNext
            ?_ ?_ ?_ ?_ ?_ ?_)
        · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption,
            by simp [*], by simp [*], by simp [*], by simp [*],
            by simp [*], by simp [*], by simp [*], by simp [*]⟩
        · rw [← hx30]; assumption
        · assumption
        · assumption
        · assumption
        · assumption
  | succ q' ih =>
    intro cur hcur16 hq hfind rb_cur hcs hx30 hx1 hx2 hx8 hx9 hx11 hx12 hx13 hx14
    norm_regs
    conv => arg 3; rw [hx1, hx2, hx8, hx9, hx11, hx12, hx13, hx14]
    ptsTo_focus ptr cur 16
    have hpts16 : ptsTo (ptr + BitVec.ofNat 64 cur) dq (AtomSep.Pure.readSlice bs cur 16) =
        ptsTo (ptr + BitVec.ofNat 64 cur) dq
          (leBytes64 (word64OfBytesLE bs cur) ++ leBytes64 (word64OfBytesLE bs (cur + 8))) := by
      rw [readSlice16_eq_leBytes64_pair hcur16]
    sep_rw [hpts16]
    sym_steps to 0x9c
    sep_rw [← hpts16]
    ptsTo_unfocus ptr
    sym_branch hhit
    · sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
        v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9]
      refine Reaches.mono_pre (by sep_perm)
        (memchr_tail_entry rb ptr dq bs hlen64 hptr_bnd cur (by omega) hfind rbNext ?_ ?_ ?_ ?_ ?_ ?_)
      · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption,
          by simp [*], by simp [*], by simp [*], by simp [*],
          by simp [*], by simp [*], by simp [*], by simp [*]⟩
      · rw [← hx30]; assumption
      · assumption
      · assumption
      · assumption
      · assumption
    · have hzero : Pure.swarPairTest
          (word64OfBytesLE bs cur ^^^ Pure.repeatByte64 (rb.x0.truncate 8))
          (word64OfBytesLE bs (cur + 8) ^^^ Pure.repeatByte64 (rb.x0.truncate 8)) = 0#64 := by
        simpa [Pure.swarPairTest, Pure.swarMask, bne] using hhit
      have hfind' : Pure.findFirstByte bs (rb.x0.truncate 8) =
          Pure.findFirstByteFrom bs (rb.x0.truncate 8) (cur + 16) := by
        rw [hfind, Pure.swar16_forward_no_match hcur16 hzero]
      sym_steps to 0xa8
      conv =>
        arg 3
        rw [show BitVec.ofNat 64 cur + 16#64 = BitVec.ofNat 64 (cur + 16) from
          bv64_ofNat_add (by omega)]
      sym_branch hls
      · sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
          v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9, x11, x12, x13, x14]
        refine Reaches.mono_pre (by sep_perm)
          (ih (cur + 16) (by omega) (by omega) hfind' rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption,
            by simp [*], by simp [*], by simp [*], by simp [*],
            by simp [*], by simp [*], by simp [*], by simp [*]⟩
        · rw [← hx30]; assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
      · exfalso
        have hnle : ¬(cur + 16 ≤ bs.length - 16) := by
          intro hle
          have hbv : BitVec.ofNat 64 (cur + 16) ≤ BitVec.ofNat 64 (bs.length - 16) :=
            (bv64_ofNat_le_iff (by omega) (by omega)).mpr hle
          simp [hbv] at hls
        omega

private theorem memchr_swar_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (cur : Nat) (hcur16 : cur + 16 ≤ bs.length)
    (hfind : Pure.findFirstByte bs (rb.x0.truncate 8) =
      Pure.findFirstByteFrom bs (rb.x0.truncate 8) cur)
    (rb_cur : MachineRegs)
    (hcs : CalleeSavedPreserved rb rb_cur) (hx30 : rb_cur.x30 = rb.x30)
    (hx1 : rb_cur.x1 = ptr) (hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
    (hx10 : rb_cur.x10 = BitVec.ofNat 64 cur)
    (hx11 : rb_cur.x11 = BitVec.ofNat 64 (bs.length - 16)) :
    Reaches onExit (pl.atomAddr memchrAtom.id + 0x5c#64)
      (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb.sp 0 ∗ ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 0 ∗ (memchrAlignedSpec ptr dq bs).post rb rb') := by
  norm_regs
  conv => arg 3; rw [hx1, hx2, hx9, hx10, hx11]
  sym_steps to 0x74
  sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
    v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9, x11, x12, x13, x14]
  refine Reaches.mono_pre (by sep_perm)
    (memchr_swar_loop rb ptr dq bs h16 hlen64 hptr_bnd ((bs.length - cur - 16) / 16) cur
      hcur16 rfl hfind rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption, by assumption,
      by assumption, by assumption, by assumption, by assumption,
      by simp [*], by simp [*], by simp [*], by simp [*],
      by simp [*], by simp [*], by simp [*], by simp [*]⟩
  · rw [← hx30]; assumption
  · assumption
  · assumption
  · assumption
  · assumption
  · assumption
  · simp only [Pure.repeatByte64]; assumption
  · rw [← swar_movk_const]; assumption
  · assumption

/-! ## Phase 1: Unaligned Prefix Byte-by-Byte Scan (`+0x34 .. +0x58`) -/

private theorem memchr_prefix_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h16 : 16 ≤ bs.length) (hlen64 : bs.length < 2 ^ 64)
    (hptr_bnd : ptr.toNat + bs.length ≤ 2 ^ 64)
    (off : Nat) (hoff_lt : off < 8) :
    ∀ (rem cur : Nat) (_hpos : 1 ≤ rem) (_hsum : cur + rem = off)
      (_hfind : Pure.findFirstByte bs (rb.x0.truncate 8) =
        Pure.findFirstByteFrom bs (rb.x0.truncate 8) cur)
      (rb_cur : MachineRegs)
      (_hcs : CalleeSavedPreserved rb rb_cur) (_hx30 : rb_cur.x30 = rb.x30)
      (_hx0 : rb_cur.x0 = 1#64)
      (_hx1 : rb_cur.x1 = ptr) (_hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
      (_hx8 : rb_cur.x8 = BitVec.ofNat 64 cur)
      (_hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
      (_hx10 : rb_cur.x10 = BitVec.ofNat 64 off),
      Reaches onExit (pl.atomAddr memchrAtom.id + 0x34#64)
        (CodeAtomLoaded memchrAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb.sp 0 ∗ ptsTo ptr dq bs)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb.sp 0 ∗ (memchrAlignedSpec ptr dq bs).post rb rb') := by
  intro rem
  induction rem with
  | zero => intro _ hpos; omega
  | succ rem' ih =>
    intro cur _ hsum hfind rb_cur hcs hx30 hx0 hx1 hx2 hx8 hx9 hx10
    have hcur_lt : cur < bs.length := by omega
    norm_regs
    conv => arg 3; rw [hx0, hx1, hx2, hx8, hx9, hx10]
    ptsTo_focus ptr cur 1
    have hpts1 : ptsTo (ptr + BitVec.ofNat 64 cur) dq (AtomSep.Pure.readSlice bs cur 1) =
        ptsTo (ptr + BitVec.ofNat 64 cur) dq [bs[cur]'hcur_lt] := by
      rw [readSlice1_eq_singleton hcur_lt]
    sep_rw [hpts1]
    sym_steps to 0x3c
    sep_rw [← hpts1]
    ptsTo_unfocus ptr
    conv => arg 3; simp only [zext32_of_zext64_8, zeroExtend32_eq_iff_8]
    sym_branch heq_b
    · have hmatch : bs[cur]'hcur_lt = rb.x0.truncate 8 := beq_iff_eq.mp heq_b
      have hres : Pure.findFirstByte bs (rb.x0.truncate 8) = some cur := by
        rw [hfind, Pure.findFirstByteFrom_step_eq hcur_lt hmatch]
      sym_steps to 0xd8
      dsimp only [memchrAlignedSpec]
      sym_ret
      rw [hres]; exact ⟨rfl, rfl⟩
    · have hne : bs[cur]'hcur_lt ≠ rb.x0.truncate 8 := beq_eq_false_iff_ne.mp heq_b
      have hfind' : Pure.findFirstByte bs (rb.x0.truncate 8) =
          Pure.findFirstByteFrom bs (rb.x0.truncate 8) (cur + 1) := by
        rw [hfind, Pure.findFirstByteFrom_step_ne hcur_lt hne]
      sym_steps to 0x48
      conv =>
        arg 3
        rw [show BitVec.ofNat 64 cur + 1#64 = BitVec.ofNat 64 (cur + 1) from
          bv64_ofNat_add (by omega)]
      sym_branch hne_off
      · have hne_nat : off ≠ cur + 1 := by
          have hfalse : (BitVec.ofNat 64 off == BitVec.ofNat 64 (cur + 1)) = false := by
            simpa [bne] using hne_off
          rw [bv64_ofNat_eq_iff (by omega) (by omega)] at hfalse
          exact of_decide_eq_false hfalse
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
          v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8, x9, x10]
        refine Reaches.mono_pre (by sep_perm)
          (ih (cur + 1) (by omega) (by omega) hfind' rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
        · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption, by assumption,
            by assumption, by assumption, by assumption, by assumption,
            by simp [*], by simp [*], by simp [*], by simp [*],
            by simp [*], by simp [*], by simp [*], by simp [*]⟩
        · rw [← hx30]; assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
        · assumption
      · have heq_nat : off = cur + 1 := by
          have htrue : (BitVec.ofNat 64 off == BitVec.ofNat 64 (cur + 1)) = true := by
            simpa [bne] using hne_off
          rw [bv64_ofNat_eq_iff (by omega) (by omega)] at htrue
          exact of_decide_eq_true htrue
        rw [← heq_nat] at hfind'
        sym_steps to 0x58
        conv =>
          arg 3
          rw [show BitVec.ofNat 64 bs.length - 16#64 = BitVec.ofNat 64 (bs.length - 16) from
            bv64_ofNat_sub h16 hlen64]
        sym_branch hhi
        · sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
            v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x8, x9]
          refine Reaches.mono_pre (by sep_perm)
            (memchr_tail_entry rb ptr dq bs hlen64 hptr_bnd off (by omega) hfind' rbNext
              ?_ ?_ ?_ ?_ ?_ ?_)
          · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, by assumption,
              by simp [*], by simp [*], by simp [*], by simp [*],
              by simp [*], by simp [*], by simp [*], by simp [*]⟩
          · rw [← hx30]; assumption
          · assumption
          · assumption
          · assumption
          · assumption
        · have hoff16 : off + 16 ≤ bs.length := by
            have hle : BitVec.ofNat 64 off ≤ BitVec.ofNat 64 (bs.length - 16) :=
              Classical.byContradiction fun hnot => by
                have hlt : BitVec.ofNat 64 (bs.length - 16) < BitVec.ofNat 64 off := by
                  rw [BitVec.lt_def]; rw [BitVec.le_def] at hnot; omega
                simp [hlt] at hhi
            have hnat := (bv64_ofNat_le_iff (by omega) (by omega)).mp hle
            omega
          sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
            v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x9, x10, x11]
          refine Reaches.mono_pre (by sep_perm)
            (memchr_swar_entry rb ptr dq bs h16 hlen64 hptr_bnd off hoff16 hfind' rbNext
              ?_ ?_ ?_ ?_ ?_ ?_ ?_)
          · exact CalleeSavedPreserved.trans hcs ⟨by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, by assumption, by assumption,
              by assumption, by assumption, by assumption, by assumption,
              by simp [*], by simp [*], by simp [*], by simp [*],
              by simp [*], by simp [*], by simp [*], by simp [*]⟩
          · rw [← hx30]; assumption
          · assumption
          · assumption
          · assumption
          · assumption
          · assumption

/-! ## Top-Level Entry & Exported `@[fn_spec]` -/

/-- `rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom` satisfies `memchrAlignedSpec`. -/
theorem memchr_aligned_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_alignedAtom pl)
      (memchrAlignedSpec ptr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [memchrAlignedSpec]
  apply Reaches.assert_pure
    (φ := rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      16 ≤ bs.length ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx1, hx2, h16, hptr_bnd, hlen64⟩
  have hno_wrap7 : ptr.toNat + 7 < 2 ^ 64 := by omega
  let off : Nat := (8 - ptr.toNat % 8) % 8
  have hoff_lt : off < 8 := by dsimp [off]; omega
  have hoff_bv : ((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [Pure.alignUp8_sub_toNat hno_wrap7, BitVec.toNat_ofNat]
    have hmod : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
  norm_regs
  conv => arg 3; rw [hx1, hx2]
  sym_steps to 0x10
  conv => arg 3; rw [and_w0_ff_eq_zext8, hoff_bv]
  sym_branch hne_aligned
  · -- Unaligned pointer (`off ∈ [1, 7]`)
    have hoff_pos : 1 ≤ off := by
      have hne0 : off ≠ 0 := by
        intro h0
        apply bne_iff_ne.mp hne_aligned
        have hsub0 : ((ptr + 7#64) &&& 0xfffffffffffffff8#64) - ptr = 0#64 := by
          rw [hoff_bv, h0]
        have := congrArg (· + ptr) hsub0
        simpa [BitVec.sub_add_cancel] using this
      omega
    sym_steps to 0x28
    have hlo_false : decide (BitVec.ofNat 64 bs.length < BitVec.ofNat 64 off) = false := by
      rw [decide_eq_false_iff_not, bv64_ofNat_lt_iff hlen64 (by omega)]
      omega
    conv => arg 3; simp only [hlo_false, Bool.false_eq_true, ↓reduceIte]
    sym_branch hcbz
    · exfalso
      have heq0 : BitVec.ofNat 64 bs.length = BitVec.ofNat 64 0 := beq_iff_eq.mp hcbz
      have := congrArg BitVec.toNat heq0
      have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
      simp only [BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt hlen64, Nat.zero_mod] at this
      omega
    · sym_steps to 0x34
      sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
        v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x2, x8, x9, x10]
      refine Reaches.mono_pre (by sep_perm)
        (memchr_prefix_loop rb ptr dq bs h16 hlen64 hptr_bnd off hoff_lt off 0 hoff_pos
          (by omega) rfl rbNext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by assumption, by assumption, by assumption,
          by assumption, by assumption, by simp [*], by simp [*], by simp [*], by simp [*],
          by simp [*], by simp [*], by simp [*], by simp [*]⟩
      · assumption
      · assumption
      · assumption
      · assumption
      · assumption
      · assumption
      · assumption
  · -- Already 8-byte aligned (`off = 0`)
    sym_steps to 0x5c
    conv =>
      arg 3
      rw [show BitVec.ofNat 64 bs.length - 16#64 = BitVec.ofNat 64 (bs.length - 16) from
        bv64_ofNat_sub h16 hlen64]
    sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29,
      v8, v9, v10, v11, v12, v13, v14, v15, x30, x1, x2, x9, x10, x11]
    refine Reaches.mono_pre (by sep_perm)
      (memchr_swar_entry rb ptr dq bs h16 hlen64 hptr_bnd 0 (by omega) rfl rbNext
        ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by assumption, by assumption, by assumption,
        by assumption, by assumption, by simp [*], by simp [*], by simp [*], by simp [*],
        by simp [*], by simp [*], by simp [*], by simp [*]⟩
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption
    · assumption

#derive_fn_specs sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned"
  from memchr_aligned_atom_ok as memchr_aligned_sym_ok

end VerifiedLibraries.RustStd

end
