/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Memrchr

/-!
# `core::slice::memchr::memrchr` Proof (`VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr`)

Verifies `rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom`
(`@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"]`) across all three phases:
1. Unaligned suffix byte-by-byte reverse scan (`+0x50 .. +0x74`),
2. 16-byte SWAR Mycroft reverse scan (`+0x8c .. +0xc4`, backed by `Pure.swar16_no_match`),
3. Remaining prefix byte-by-byte reverse scan (`+0xd8 .. +0x100`),
proving exact functional equivalence with `Pure.findLastByte bs (rb.x0.truncate 8)`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- ABI contract for `core::slice::memchr::memrchr(needle: u8, text: &[u8]) -> Option<usize>`.
    Returns `(x0 = 1, x1 = idx)` when `Pure.findLastByte bs (rb.x0.truncate 8) = some idx`
    and `x0 = 0` when `none`, preserving `ptsTo ptr dq bs`. -/
def memrchrSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    ptsTo ptr dq bs
  post := fun rb rb' =>
    ⌜match Pure.findLastByte bs (rb.x0.truncate 8) with
      | some idx => rb'.x0 = 1#64 ∧ rb'.x1 = BitVec.ofNat 64 idx
      | none => rb'.x0 = 0#64⌝ ∗
    ptsTo ptr dq bs

#derive_abi_frames memrchrSpec

/-! ## Pure BitVec & Slice Read Helpers -/

private structure MemrchrSaved (rb rb_cur : MachineRegs) : Prop where
  sp_eq : rb_cur.sp = rb.sp - 16#64
  x19_eq : rb_cur.x19 = rb.x19
  x20_eq : rb_cur.x20 = rb.x20
  x21_eq : rb_cur.x21 = rb.x21
  x22_eq : rb_cur.x22 = rb.x22
  x23_eq : rb_cur.x23 = rb.x23
  x24_eq : rb_cur.x24 = rb.x24
  x25_eq : rb_cur.x25 = rb.x25
  x26_eq : rb_cur.x26 = rb.x26
  x27_eq : rb_cur.x27 = rb.x27
  x28_eq : rb_cur.x28 = rb.x28
  simd_eq : rb_cur.simd = rb.simd

private def MemrchrFrame (rb : MachineRegs) : SepProp :=
  ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30)

private theorem readSlice_one_getD {bs : List (BitVec 8)} {idx : Nat} (h : idx < bs.length) :
    (AtomSep.Pure.readSlice bs idx 1).getD 0 0#8 = bs[idx] := by
  unfold AtomSep.Pure.readSlice
  simp [h]

private theorem word64OfBytesLE_readSlice16_zero {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0 = word64OfBytesLE bs off := by
  have hle1 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      ((AtomSep.Pure.readSlice bs off 16).drop 0).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [AtomSep.Pure.readSlice_length h]; decide)
  have hle2 : leBytes64 (word64OfBytesLE bs off) = (bs.drop off).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)
  have heq : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 0) =
      leBytes64 (word64OfBytesLE bs off) := by
    rw [hle1, hle2]
    unfold AtomSep.Pure.readSlice
    simp [List.take_take]
  have hw := congrArg (fun l => word64OfBytesLE l 0) heq
  simpa using hw

private theorem word64OfBytesLE_readSlice16_eight {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8 = word64OfBytesLE bs (off + 8) := by
  have hle1 : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8) =
      ((AtomSep.Pure.readSlice bs off 16).drop 8).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [AtomSep.Pure.readSlice_length h]; decide)
  have hle2 : leBytes64 (word64OfBytesLE bs (off + 8)) = (bs.drop (off + 8)).take 8 :=
    AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)
  have heq : leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice bs off 16) 8) =
      leBytes64 (word64OfBytesLE bs (off + 8)) := by
    rw [hle1, hle2]
    unfold AtomSep.Pure.readSlice
    rw [List.drop_take, List.drop_drop, List.take_take]
    simp
  have hw := congrArg (fun l => word64OfBytesLE l 0) heq
  simpa using hw

private theorem zeroExtend32_eq_iff_8 {a b : BitVec 8} :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.zeroExtend 32 ≠ b.zeroExtend 32 := by
      intro heq
      apply h
      apply BitVec.eq_of_toNat_eq
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] at ht
      exact ht
    rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h]

private theorem bv64_sub_one_add_succ (ptr : BitVec 64) (m : Nat) :
    (ptr - 1#64) + BitVec.ofNat 64 (m + 1) = ptr + BitVec.ofNat 64 m := by
  have h1 : BitVec.ofNat 64 (m + 1) = 1#64 + BitVec.ofNat 64 m := by
    rw [Nat.add_comm m 1]
    exact BitVec.ofNat_add 1 m
  rw [h1, ← BitVec.add_assoc, BitVec.sub_add_cancel]

private theorem bv64_ofNat_sub_ofNat {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  have hb : b < 2 ^ 64 := by omega
  have hab : a - b < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hab]
  let M := 2 ^ 64
  have hM : 18446744073709551616 = M := rfl
  change (M - b + a) % M = a - b
  have hsum : M - b + a = (a - b) + M * 1 := by omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hab]

private theorem bv64_ptr_len_sub (ptr : BitVec 64) {len k : Nat}
    (hle : k ≤ len) (_hlen : len < 2 ^ 64) :
    (ptr + BitVec.ofNat 64 len) - BitVec.ofNat 64 k = ptr + BitVec.ofNat 64 (len - k) := by
  have hsplit : BitVec.ofNat 64 len = BitVec.ofNat 64 (len - k) + BitVec.ofNat 64 k := by
    conv => lhs; rw [show len = (len - k) + k by omega]
    exact BitVec.ofNat_add (len - k) k
  rw [hsplit, ← BitVec.add_assoc, BitVec.add_sub_cancel]

private theorem tail_mask_mod16 {len64 gap : BitVec 64} (hle : gap.toNat ≤ len64.toNat) :
    (BitVec.zeroExtend 64 (len64.truncate 32 - gap.truncate 32) &&& 15#64).toNat =
      (len64.toNat - gap.toNat) % 16 := by
  have ha : (len64.truncate 32).toNat = len64.toNat % 4294967296 :=
    BitVec.toNat_setWidth 32 len64
  have hb : (gap.truncate 32).toNat = gap.toNat % 4294967296 :=
    BitVec.toNat_setWidth 32 gap
  rw [BitVec.toNat_and, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
  have hlt32 : (len64.truncate 32 - gap.truncate 32).toNat < 2 ^ 64 := by
    have := (len64.truncate 32 - gap.truncate 32).isLt
    omega
  rw [Nat.mod_eq_of_lt hlt32]
  change (len64.truncate 32 - gap.truncate 32).toNat &&& (2 ^ 4 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod _ 4]
  rw [BitVec.toNat_sub, ha, hb]
  have hmod16 : ∀ X : Nat, (X % 4294967296) % 16 = X % 16 := by
    intro X
    have hmul : 4294967296 = 16 * 268435456 := rfl
    rw [hmul, Nat.mod_mul_right_mod]
  rw [hmod16]
  let A := len64.toNat
  let B := gap.toNat
  let rA := A % 4294967296
  let qA := A / 4294967296
  let rB := B % 4294967296
  let qB := B / 4294967296
  have hA : A = 4294967296 * qA + rA := (Nat.div_add_mod A 4294967296).symm
  have hB : B = 4294967296 * qB + rB := (Nat.div_add_mod B 4294967296).symm
  have hrB : rB < 4294967296 := Nat.mod_lt B (by decide)
  have heq : (4294967296 - rB + rA) + 16 * (268435456 * qA) =
      (A - B) + 16 * (268435456 * (qB + 1)) := by
    have h1 : 16 * (268435456 * qA) = 4294967296 * qA := by omega
    have h2 : 16 * (268435456 * (qB + 1)) = 4294967296 * qB + 4294967296 := by omega
    omega
  have hm := congrArg (· % 16) heq
  simpa [Nat.add_mul_mod_self_left] using hm

/-! ## Phase 3: Prefix Byte-by-Byte Scan (`+0xd8 .. +0x100`) -/

private theorem memrchr_loop3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64)
    (rem : Nat) (hrem : rem ≤ bs.length)
    (hfind : Pure.findLastByte bs (rb.x0.truncate 8) =
      Pure.findLastByteUpTo bs (rb.x0.truncate 8) rem)
    (rb_cur : MachineRegs)
    (hx0 : rb_cur.x0 = 1#64)
    (hx8 : rb_cur.x8 = BitVec.ofNat 64 rem)
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
    (hx10 : rb_cur.x10 = ptr - 1#64)
    (hsaved : MemrchrSaved rb rb_cur) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id + 0xd8#64)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
        regsOwn rb_cur ∗
        MemrchrFrame rb ∗
        StackBelow (rb.sp - 16#64) 0 ∗
        ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 16 ∗
          (memrchrSpec ptr dq bs).post rb rb') := by
  induction rem generalizing rb_cur with
  | zero =>
    have _ := hsp; have _ := hsp_bound; have _ := hlen64; have _ := hrem; have _ := hx0; have _ := hx9; have _ := hx10
    rcases hsaved with ⟨hsp_cur, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd⟩
    dsimp only [MemrchrFrame, memrchrSpec]
    sym_branch hcbz
    · -- Taken (`x8 == 0`): `mov x0, xzr; ldp x29, x30, [sp], #16; ret`
      sym_steps 1
      rw [hsp_cur]
      sym_steps 2
      sym_stack_free
      rw [hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd]
      have hres : Pure.findLastByte bs (rb.x0.truncate 8) = none := by
        rw [hfind, Pure.findLastByteUpTo_zero]
      rw [hres]
      sym_ret
    · rw [hx8] at hcbz
      simp at hcbz
  | succ m ih =>
    have hm_lt : m < bs.length := Nat.lt_of_succ_le hrem
    have hm1_lt64 : m + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt hrem hlen64
    sym_branch hcbz
    · exfalso
      rw [hx8] at hcbz
      have heq0 : BitVec.ofNat 64 (m + 1) = 0#64 := by simpa using hcbz
      have ht := congrArg BitVec.toNat heq0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm1_lt64] at ht
      simp at ht
    · -- Load `bs[m]` at `(ptr - 1) + (m + 1) = ptr + m`
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn rb_cur ∗
          ptsTo ptr dq bs ∗
          (MemrchrFrame rb ∗ StackBelow (rb.sp - 16#64) 0))
        (by sep_cancel) ?_
      refine step_atom_memRead_slice_noReloc
        (atom := rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom)
        (inst := .ldr .W32 .B8 false .x11 (.RegOffset .x10 .x8 .UXTX 0))
        (Entails.refl _) (off := 0xdc)
        (addr := rb_cur.x10 + (rb_cur.x8 <<< (0 : Nat))) (offSlice := m)
        (hoff_align := by decide)
        (hoff_bound := by decide +kernel) (hnone := by decide +kernel)
        (halign_atom := by decide +kernel)
        (width := 1) (hdec := by decide +kernel) (hsp := rfl) (had := rfl)
        (haddr := by rw [BitVec.shiftLeft_zero, hx10, hx8]; exact bv64_sub_one_add_succ ptr m)
        (hbnd := hrem) (hfin := rfl) (hcont := ?_)
      rw [BitVec.add_assoc, show (220#64 : BitVec 64) + 4#64 = 224#64 from rfl]
      norm_regs
      rw [readSlice_one_getD hm_lt]
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          MemrchrFrame rb ∗
          StackBelow (rb.sp - 16#64) 0 ∗
          ptsTo ptr dq bs)
        (by sep_cancel) ?_
      sym_steps 3
      sym_branch hne
      · -- `bs[m] ≠ needle`: loop back to `+0xd8` with `rem = m`
        have hb_ne : bs[m]'hm_lt ≠ rb.x0.truncate 8 := by
          intro heq
          rw [hx9, heq] at hne
          simp at hne
        have hfind' : Pure.findLastByte bs (rb.x0.truncate 8) =
            Pure.findLastByteUpTo bs (rb.x0.truncate 8) m := by
          rw [hfind, Pure.findLastByteUpTo_succ_ne hm_lt hb_ne]
        have hsub1 : rb_cur.x8 - 1#64 = BitVec.ofNat 64 m := by
          rw [hx8]
          exact bv64_ofNat_sub_ofNat (b := 1) (by omega) hm1_lt64
        norm_regs
        exact ih (Nat.le_of_lt hm_lt) hfind' _ hx0 hsub1 hx9 hx10
          ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
           hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
           hsaved.x28_eq, hsaved.simd_eq⟩
      · -- `bs[m] = needle`: found at `m`! `x0 = 1#64`, `x1 = BitVec.ofNat 64 m`
        have hb_eq : bs[m]'hm_lt = rb.x0.truncate 8 := by
          rw [hx9] at hne
          have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (rb.x0.truncate 8)) =
              (rb.x0.truncate 8).zeroExtend 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          have heq32 : ((bs[m]'hm_lt).zeroExtend 32 == (rb.x0.truncate 8).zeroExtend 32) = true := by
            rw [h2] at hne
            simpa using hne
          rw [zeroExtend32_eq_iff_8] at heq32
          exact beq_iff_eq.mp heq32
        have hres : Pure.findLastByte bs (rb.x0.truncate 8) = some m := by
          rw [hfind, Pure.findLastByteUpTo_succ_eq hm_lt hb_eq]
        have hsub1 : rb_cur.x8 - 1#64 = BitVec.ofNat 64 m := by
          rw [hx8]
          exact bv64_ofNat_sub_ofNat (b := 1) (by omega) hm1_lt64
        rcases hsaved with ⟨hsp_cur, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd⟩
        dsimp only [MemrchrFrame, memrchrSpec]
        rw [hsp_cur]
        sym_steps 2
        rw [hx0, hsub1]
        sym_stack_free
        rw [hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd, hres]
        sym_ret

/-! ## Bridge `+0xc8` (`0x26c450`) to Phase 3 -/

private theorem memrchr_bridge_c8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64)
    (rem : Nat) (hrem : rem ≤ bs.length)
    (hfind : Pure.findLastByte bs (rb.x0.truncate 8) =
      Pure.findLastByteUpTo bs (rb.x0.truncate 8) rem)
    (rb_cur : MachineRegs)
    (hx1 : rb_cur.x1 = ptr)
    (hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
    (hx8 : rb_cur.x8 = BitVec.ofNat 64 rem)
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
    (hsaved : MemrchrSaved rb rb_cur) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id + 0xc8#64)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
        regsOwn rb_cur ∗
        MemrchrFrame rb ∗
        StackBelow (rb.sp - 16#64) 0 ∗
        ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 16 ∗
          (memrchrSpec ptr dq bs).post rb rb') := by
  sym_steps 1
  sym_branch hbhi
  · -- Impossible: `rem > bs.length` (`b.hi`)
    exfalso
    rw [hx8, hx2] at hbhi
    have hrem_lt : rem < 2 ^ 64 := Nat.lt_of_le_of_lt hrem hlen64
    have hgt := BitVec.lt_def.mp (of_decide_eq_true hbhi)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64, Nat.mod_eq_of_lt hrem_lt] at hgt
    omega
  · sym_steps 2
    norm_regs
    exact memrchr_loop3 rb hsp hsp_bound ptr dq bs hlen64 rem hrem hfind _
      rfl hx8 hx9 (by rw [hx1])
      ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
       hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
       hsaved.x28_eq, hsaved.simd_eq⟩

/-! ## Phase 2: 16-Byte SWAR Reverse Scan (`+0x8c .. +0xc4`) -/

private theorem memrchr_loop2 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64)
    (lo q : Nat) (hlo_bnd : lo + 16 * q ≤ bs.length)
    (hfind : Pure.findLastByte bs (rb.x0.truncate 8) =
      Pure.findLastByteUpTo bs (rb.x0.truncate 8) (lo + 16 * q))
    (rb_cur : MachineRegs)
    (hx0 : rb_cur.x0 = BitVec.ofNat 64 (lo + 16 * q))
    (hx1 : rb_cur.x1 = ptr)
    (hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
    (hx10 : rb_cur.x10 = BitVec.ofNat 64 lo)
    (hx11 : rb_cur.x11 = Pure.repeatByte64 (rb.x0.truncate 8))
    (hx12 : rb_cur.x12 = 0x0101010101010100#64)
    (hx13 : rb_cur.x13 = 0x8080808080808080#64)
    (hsaved : MemrchrSaved rb rb_cur) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id + 0x8c#64)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
        regsOwn rb_cur ∗
        MemrchrFrame rb ∗
        StackBelow (rb.sp - 16#64) 0 ∗
        ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 16 ∗
          (memrchrSpec ptr dq bs).post rb rb') := by
  induction q generalizing rb_cur with
  | zero =>
    have hlo_eq : lo + 16 * 0 = lo := by omega
    rw [hlo_eq] at hx0 hfind hlo_bnd
    sym_steps 2
    sym_branch hbls
    · norm_regs
      exact memrchr_bridge_c8 rb hsp hsp_bound ptr dq bs hlen64 lo hlo_bnd hfind _
        hx1 hx2 hx0 hx9
        ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
         hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
         hsaved.x28_eq, hsaved.simd_eq⟩
    · exfalso
      rw [hx0, hx10] at hbls
      simp at hbls
  | succ q' ih =>
    let off := lo + 16 * q'
    have hoff_eq : lo + 16 * (q' + 1) = off + 16 := by dsimp [off]; omega
    rw [hoff_eq] at hx0 hfind hlo_bnd
    have hoff16_lt : off + 16 < 2 ^ 64 := Nat.lt_of_le_of_lt hlo_bnd hlen64
    have hlo_lt : lo < 2 ^ 64 := Nat.lt_of_le_of_lt (by dsimp [off] at hlo_bnd; omega) hlen64
    sym_steps 2
    sym_branch hbls
    · -- Impossible: `off + 16 ≤ lo`
      exfalso
      rw [hx0, hx10] at hbls
      have hle := BitVec.le_def.mp (of_decide_eq_true hbls)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hoff16_lt, Nat.mod_eq_of_lt hlo_lt] at hle
      dsimp [off] at hle
      omega
    · -- Step `+0x98, +0x9c`: `add x14, x1, x8; sub x0, x8, #16`
      sym_steps 2
      -- Step `+0xa0`: `ldp x15, x14, [x14, #-16]` reading `[ptr + off .. ptr + off + 16)`
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          ptsTo ptr dq bs ∗
          (MemrchrFrame rb ∗ StackBelow (rb.sp - 16#64) 0))
        (by sep_cancel) ?_
      refine step_atom_memRead_slice_noReloc
        (atom := rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom)
        (inst := .ldp .W64 false .x15 .x14 (.Offset .x14 (-16#64)))
        (Entails.refl _) (off := 0xa0)
        (addr := (rb_cur.x1 + rb_cur.x0) + (-16#64)) (offSlice := off)
        (hoff_align := by decide)
        (hoff_bound := by decide +kernel) (hnone := by decide +kernel)
        (halign_atom := by decide +kernel)
        (width := 16) (hdec := by decide +kernel) (hsp := rfl) (had := rfl)
        (haddr := by
          rw [hx1, hx0, ← BitVec.sub_eq_add_neg, BitVec.ofNat_add off 16]
          change (ptr + (BitVec.ofNat 64 off + 16#64)) - 16#64 = ptr + BitVec.ofNat 64 off
          rw [← BitVec.add_assoc, BitVec.add_sub_cancel])
        (hbnd := hlo_bnd) (hfin := rfl) (hcont := ?_)
      rw [BitVec.add_assoc, show (160#64 : BitVec 64) + 4#64 = 164#64 from rfl]
      norm_regs
      rw [word64OfBytesLE_readSlice16_zero hlo_bnd, word64OfBytesLE_readSlice16_eight hlo_bnd]
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          MemrchrFrame rb ∗
          StackBelow (rb.sp - 16#64) 0 ∗
          ptsTo ptr dq bs)
        (by sep_cancel) ?_
      -- Steps `+0xa4 .. +0xc0`: 8 SWAR ALU instructions (`eor`, `sub`, `orr`, `and`, `bics`)
      sym_steps 8
      sym_branch hswar_eq
      · -- Taken (`bics == 0`, i.e., `Pure.swarPairTest ... = 0#64`): no match in `[off .. off + 16)`!
        have htest0 : Pure.swarPairTest
            (word64OfBytesLE bs off ^^^ Pure.repeatByte64 (rb.x0.truncate 8))
            (word64OfBytesLE bs (off + 8) ^^^ Pure.repeatByte64 (rb.x0.truncate 8)) = 0#64 := by
          rw [hx11, hx12, hx13] at hswar_eq
          exact beq_iff_eq.mp hswar_eq
        have hfind' : Pure.findLastByte bs (rb.x0.truncate 8) =
            Pure.findLastByteUpTo bs (rb.x0.truncate 8) off := by
          rw [hfind]
          have hstep := Pure.swar16_no_match (bs := bs) (needle := rb.x0.truncate 8)
            (cur := off + 16) (by omega) hlo_bnd
            (by simpa [Nat.add_sub_cancel, show off + 16 - 8 = off + 8 by omega] using htest0)
          simpa [Nat.add_sub_cancel] using hstep
        have hx0' : rb_cur.x0 - 16#64 = BitVec.ofNat 64 off := by
          rw [hx0]
          exact bv64_ofNat_sub_ofNat (b := 16) (by omega) hoff16_lt
        norm_regs
        exact ih (by dsimp [off] at hlo_bnd ⊢; omega) hfind' _
          hx0' hx1 hx2 hx9 hx10 hx11 hx12 hx13
          ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
           hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
           hsaved.x28_eq, hsaved.simd_eq⟩
      · -- Fallthrough (`bics ≠ 0`): jump to Bridge `+0xc8` with `rem = off + 16`!
        norm_regs
        exact memrchr_bridge_c8 rb hsp hsp_bound ptr dq bs hlen64 (off + 16) hlo_bnd hfind _
          hx1 hx2 hx0 hx9
          ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
           hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
           hsaved.x28_eq, hsaved.simd_eq⟩

/-! ## Phase 1: Unaligned Suffix Scan (`+0x50 .. +0x88`) -/

private theorem memrchr_loop1 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 16 ≤ rb.sp.toNat)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hlen64 : bs.length < 2 ^ 64)
    (lo q : Nat) (hlo_bnd : lo + 16 * q ≤ bs.length)
    (t k : Nat) (htk : k + t = bs.length - (lo + 16 * q))
    (hfind : Pure.findLastByte bs (rb.x0.truncate 8) =
      Pure.findLastByteUpTo bs (rb.x0.truncate 8) (bs.length - k))
    (rb_cur : MachineRegs)
    (hx0 : rb_cur.x0 = BitVec.ofNat 64 (lo + 16 * q))
    (hx1 : rb_cur.x1 = ptr)
    (hx2 : rb_cur.x2 = BitVec.ofNat 64 bs.length)
    (hx8 : rb_cur.x8 = BitVec.ofNat 64 (bs.length - (lo + 16 * q)))
    (hx9 : rb_cur.x9 = (rb.x0.truncate 8).zeroExtend 64)
    (hx10 : rb_cur.x10 = BitVec.ofNat 64 lo)
    (hx11 : rb_cur.x11 = BitVec.ofNat 64 k)
    (hx12 : rb_cur.x12 = (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (k + 1))
    (hsaved : MemrchrSaved rb rb_cur) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id + 0x50#64)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
        regsOwn rb_cur ∗
        MemrchrFrame rb ∗
        StackBelow (rb.sp - 16#64) 0 ∗
        ptsTo ptr dq bs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb.sp 16 ∗
          (memrchrSpec ptr dq bs).post rb rb') := by
  induction t generalizing k rb_cur with
  | zero =>
    have hk_eq : k = bs.length - (lo + 16 * q) := by omega
    subst hk_eq
    sym_steps 1
    sym_branch hbeq
    · -- Taken (`k == tailLen`): setup SWAR constants (`+0x78 .. +0x88`) and enter `memrchr_loop2`
      sym_steps 5
      norm_regs
      have hfind2 : Pure.findLastByte bs (rb.x0.truncate 8) =
          Pure.findLastByteUpTo bs (rb.x0.truncate 8) (lo + 16 * q) := by
        have hsub : bs.length - (bs.length - (lo + 16 * q)) = lo + 16 * q := by omega
        rwa [hsub] at hfind
      have hmul : rb_cur.x9 * 72340172838076673#64 = Pure.repeatByte64 (rb.x0.truncate 8) := by
        rw [hx9]; rfl
      exact memrchr_loop2 rb hsp hsp_bound ptr dq bs hlen64 lo q hlo_bnd hfind2 _
        hx0 hx1 hx2 hx9 hx10 hmul rfl rfl
        ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
         hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
         hsaved.x28_eq, hsaved.simd_eq⟩
    · exfalso
      rw [hx8, hx11] at hbeq
      simp at hbeq
  | succ t' ih =>
    let idx := bs.length - (k + 1)
    have hidx_lt : idx < bs.length := by dsimp [idx]; omega
    have hrem_eq : bs.length - k = idx + 1 := by dsimp [idx]; omega
    sym_steps 1
    sym_branch hbeq
    · exfalso
      rw [hx8, hx11] at hbeq
      have h1 : bs.length - (lo + 16 * q) < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlen64
      have h2 : k < 2 ^ 64 := Nat.lt_of_le_of_lt (by omega) hlen64
      have heq := beq_iff_eq.mp hbeq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at ht
      omega
    · -- Step `+0x58`: `ldrb w13, [x12], #-1` reading `bs[idx]`
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          ptsTo ptr dq bs ∗
          (MemrchrFrame rb ∗ StackBelow (rb.sp - 16#64) 0))
        (by sep_cancel) ?_
      refine step_atom_memRead_slice_noReloc
        (atom := rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom)
        (inst := .ldr .W32 .B8 false .x13 (.PostIndex .x12 (-1#64)))
        (Entails.refl _) (off := 0x58) (addr := rb_cur.x12) (offSlice := idx)
        (hoff_align := by decide)
        (hoff_bound := by decide +kernel) (hnone := by decide +kernel)
        (halign_atom := by decide +kernel)
        (width := 1) (hdec := by decide +kernel) (hsp := rfl) (had := rfl)
        (haddr := by
          rw [hx12]
          exact bv64_ptr_len_sub ptr (by omega) hlen64)
        (hbnd := Nat.succ_le_of_lt hidx_lt) (hfin := rfl) (hcont := ?_)
      rw [BitVec.add_assoc, show (88#64 : BitVec 64) + 4#64 = 92#64 from rfl]
      norm_regs
      rw [readSlice_one_getD hidx_lt]
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          MemrchrFrame rb ∗
          StackBelow (rb.sp - 16#64) 0 ∗
          ptsTo ptr dq bs)
        (by sep_cancel) ?_
      sym_steps 2
      sym_branch hne
      · -- `bs[idx] ≠ needle`: loop back with `k' = k + 1`
        have hb_ne : bs[idx]'hidx_lt ≠ rb.x0.truncate 8 := by
          intro heq
          rw [hx9, heq] at hne
          simp at hne
        have hfind' : Pure.findLastByte bs (rb.x0.truncate 8) =
            Pure.findLastByteUpTo bs (rb.x0.truncate 8) (bs.length - (k + 1)) := by
          rw [hfind, hrem_eq, Pure.findLastByteUpTo_succ_ne hidx_lt hb_ne]
        have hx11' : rb_cur.x11 + 1#64 = BitVec.ofNat 64 (k + 1) := by
          rw [hx11]; exact (BitVec.ofNat_add k 1).symm
        have hx12' : rb_cur.x12 - 1#64 =
            (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (k + 1 + 1) := by
          rw [hx12, BitVec.sub_sub, BitVec.ofNat_add (k + 1) 1]
        norm_regs
        exact ih (k + 1) (by omega) hfind' _
          hx0 hx1 hx2 hx8 hx9 hx10 hx11' hx12'
          ⟨hsaved.sp_eq, hsaved.x19_eq, hsaved.x20_eq, hsaved.x21_eq, hsaved.x22_eq,
           hsaved.x23_eq, hsaved.x24_eq, hsaved.x25_eq, hsaved.x26_eq, hsaved.x27_eq,
           hsaved.x28_eq, hsaved.simd_eq⟩
      · -- `bs[idx] = needle`: return `(1, idx)`!
        have hb_eq : bs[idx]'hidx_lt = rb.x0.truncate 8 := by
          rw [hx9] at hne
          have h2 : BitVec.truncate 32 (BitVec.zeroExtend 64 (rb.x0.truncate 8)) =
              (rb.x0.truncate 8).zeroExtend 32 := by
            apply BitVec.eq_of_toNat_eq; simp
          have heq32 : ((bs[idx]'hidx_lt).zeroExtend 32 == (rb.x0.truncate 8).zeroExtend 32) = true := by
            rw [h2] at hne
            simpa using hne
          rw [zeroExtend32_eq_iff_8] at heq32
          exact beq_iff_eq.mp heq32
        have hres : Pure.findLastByte bs (rb.x0.truncate 8) = some idx := by
          rw [hfind, hrem_eq, Pure.findLastByteUpTo_succ_eq hidx_lt hb_eq]
        have hx1_ret : rb_cur.x2 - (rb_cur.x11 + 1#64) = BitVec.ofNat 64 idx := by
          rw [hx2, hx11, ← BitVec.ofNat_add k 1]
          exact bv64_ofNat_sub_ofNat (b := k + 1) (by omega) hlen64
        rcases hsaved with ⟨hsp_cur, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd⟩
        dsimp only [MemrchrFrame, memrchrSpec]
        rw [hsp_cur]
        sym_steps 4
        sym_stack_free
        rw [hx1_ret, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hsimd, hres]
        sym_ret

/-! ## Top-Level Entry & Exported `@[fn_spec]` -/

/-- `rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom` satisfies `memrchrSpec`. -/
theorem memrchr_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl)
      (memrchrSpec ptr dq bs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [memrchrSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x1 = ptr ∧ rb.x2 = BitVec.ofNat 64 bs.length ∧
      ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
    (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
      regsOwn rb ∗
      StackBelow rb.sp 16 ∗
      ptsTo ptr dq bs))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx1, hx2, _hptr_bnd, hlen64⟩
  sym_stack_alloc 16
  -- Steps `+0x00 .. +0x20`: prologue & alignment gap `x9 = ((ptr + 7) &&& ~7) - ptr`
  sym_steps 9
  let gap : BitVec 64 := ((rb.x1 + 7#64) &&& 0xfffffffffffffff8#64) - rb.x1
  have hneedle_mask :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 rb.x0))) &&&
            1095216660735#64)) =
        (rb.x0.truncate 8).zeroExtend 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmask : ∀ j : Fin 64, (255#64)[j.val]'j.isLt = decide (j.val < 8) := by
      decide
    have hm := hmask ⟨i, hi⟩
    by_cases h32 : i < 32
    · by_cases h8 : i < 8 <;> simp [hm, hi, h32, h8]
    · have hnot8 : ¬ (i < 8) := by omega
      simp [hi, h32, hnot8]
  sym_branch hblo_gap
  · -- Case A (`len < gap`): jumps directly to `+0x3c` with `x0 = len`, `x10 = len` (`q = 0`)
    sym_steps 5
    norm_regs
    refine Reaches.mono_pre (P' :=
      CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
        regsOwn _ ∗
        MemrchrFrame rb ∗
        StackBelow (rb.sp - 16#64) 0 ∗
        ptsTo ptr dq bs)
      (by dsimp only [MemrchrFrame]; sep_cancel) ?_
    have hx8_zero : (0#64 : BitVec 64) = BitVec.ofNat 64 (bs.length - (bs.length + 16 * 0)) := by
      simp
    have hx12_init : (rb.x2 + rb.x1) - 1#64 =
        (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (0 + 1) := by
      rw [hx1, hx2, BitVec.add_comm]
    exact memrchr_loop1 rb hsp hsp_bound ptr dq bs hlen64
      bs.length 0 (by omega) 0 0 (by omega) rfl _
      (by simp [hx2]) hx1 hx2 hx8_zero hneedle_mask hx2 rfl hx12_init
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · -- Case B (`gap ≤ len`): computes `tail = ((w2 - w9) &&& 15)` and `x0 = len - tail`
    have hlen_nat : rb.x2.toNat = bs.length := by
      rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
    have hgap_le : gap.toNat ≤ bs.length :=
      Nat.le_of_not_lt fun hlt =>
        of_decide_eq_false hblo_gap (BitVec.lt_def.mpr (by rwa [hlen_nat]))
    sym_steps 3
    let tailBv : BitVec 64 := BitVec.zeroExtend 64 (rb.x2.truncate 32 - gap.truncate 32) &&& 15#64
    have htail_nat : tailBv.toNat = (bs.length - gap.toNat) % 16 := by
      have hm := tail_mask_mod16 (len64 := rb.x2) (gap := gap) (by omega)
      rwa [hlen_nat] at hm
    have htail_le : tailBv.toNat ≤ bs.length := by
      rw [htail_nat]
      have : (bs.length - gap.toNat) % 16 ≤ bs.length - gap.toNat := Nat.mod_le _ _
      omega
    sym_branch hblo_tail
    · -- Impossible: `b.lo` on `subs x0, x2, tailBv` when `tailBv ≤ x2`
      exfalso
      have hlt := BitVec.lt_def.mp (of_decide_eq_true hblo_tail)
      rw [hlen_nat] at hlt
      dsimp [tailBv, gap] at htail_le hlt
      omega
    · -- Steps `+0x38 .. +0x4c`: `mov x10, x9` + 5 setup instructions into `memrchr_loop1`
      sym_steps 6
      norm_regs
      refine Reaches.mono_pre (P' :=
        CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl ∗
          regsOwn _ ∗
          MemrchrFrame rb ∗
          StackBelow (rb.sp - 16#64) 0 ∗
          ptsTo ptr dq bs)
        (by dsimp only [MemrchrFrame]; sep_cancel) ?_
      let D := bs.length - gap.toNat
      let q := D / 16
      have hn1_eq : gap.toNat + 16 * q = bs.length - (D % 16) := by
        have hd : D = 16 * q + D % 16 := (Nat.div_add_mod D 16).symm
        dsimp [D] at hd ⊢
        omega
      have hx0_eq : rb.x2 - tailBv = BitVec.ofNat 64 (gap.toNat + 16 * q) := by
        have htbv : tailBv = BitVec.ofNat 64 (D % 16) := by
          apply BitVec.eq_of_toNat_eq
          have hmod_lt : D % 16 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt D (by decide)) (by decide)
          rw [htail_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmod_lt]
        have hd_le : D % 16 ≤ bs.length := by
          have : D % 16 ≤ D := Nat.mod_le D 16
          dsimp [D] at this
          omega
        rw [hx2, htbv, bv64_ofNat_sub_ofNat (b := D % 16) hd_le hlen64, hn1_eq]
      have hx8_eq : rb.x2 - (rb.x2 - tailBv) =
          BitVec.ofNat 64 (bs.length - (gap.toNat + 16 * q)) := by
        have hn1_le : gap.toNat + 16 * q ≤ bs.length := by omega
        rw [hx0_eq, hx2, bv64_ofNat_sub_ofNat (b := gap.toNat + 16 * q) hn1_le hlen64]
      have hx10_eq : gap = BitVec.ofNat 64 gap.toNat := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt gap.isLt]
      have hx12_init : (rb.x2 + rb.x1) - 1#64 =
          (ptr + BitVec.ofNat 64 bs.length) - BitVec.ofNat 64 (0 + 1) := by
        rw [hx1, hx2, BitVec.add_comm]
      exact memrchr_loop1 rb hsp hsp_bound ptr dq bs hlen64
        gap.toNat q (by omega) (bs.length - (gap.toNat + 16 * q)) 0 (by omega) rfl _
        hx0_eq hx1 hx2 hx8_eq hneedle_mask hx10_eq rfl hx12_init
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"]
theorem memrchr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hsym : pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr" =
      pl.atomAddr rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom.id) :
    AbiCallOk onExit (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr")
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchrAtom pl)
      (memrchrSpec ptr dq bs) := by
  rw [hsym]
  exact memrchr_atom_ok onExit pl ptr dq bs

end VerifiedLibraries.RustStd

end
