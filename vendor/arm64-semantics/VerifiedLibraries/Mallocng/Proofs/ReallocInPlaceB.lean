/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceA

/-!
# `__libc_realloc` Large `size_to_class` & In-Place Commit (`ReallocInPlaceB`)

Proves `step_realloc_sizeToClass_large_1e4` (`+0x1e4 .. +0x258`), IB header encoding lemmas,
and `step_realloc_inplace_commit_2fc` (`+0x2fc .. +0x30c -> +0x294`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 2. `size_to_class` (`+0x1d0 .. +0x25c`, FVar-Abstracted `.rodata` Loads) -/

theorem sw32_64_r (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by ext i hi; simp
theorem sw32_or_r (a b : BitVec 64) :
    BitVec.setWidth 32 (a ||| b) = BitVec.setWidth 32 a ||| BitVec.setWidth 32 b := by ext i hi; simp
theorem sw32_and_r (a b : BitVec 64) :
    BitVec.setWidth 32 (a &&& b) = BitVec.setWidth 32 a &&& BitVec.setWidth 32 b := by ext i hi; simp
theorem sw32_not_r (a : BitVec 64) :
    BitVec.setWidth 32 (~~~a) = ~~~BitVec.setWidth 32 a := by ext i hi; simp
theorem debruijn_const32_eq_r :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64) &&& 0xffffffff0000ffff#64 |||
        124452864#64) = 0x076be629#32 := by
  have htr_a : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64)) = 58921#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have htr_m : BitVec.setWidth 32 0xffffffff0000ffff#64 = 65535#32 := by apply BitVec.eq_of_toNat_eq; simp
  have htr_b : BitVec.setWidth 32 124452864#64 = 124452864#32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [sw32_or_r, sw32_and_r, htr_a, htr_m, htr_b]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  exact (by decide : ∀ k : Fin 32,
    ((decide (58921 / 2 ^ k.val % 2 = 1) && decide (65535 / 2 ^ k.val % 2 = 1)) ||
      decide (124452864 / 2 ^ k.val % 2 = 1)) =
    decide (0x076be629 / 2 ^ k.val % 2 = 1)) ⟨i, hi⟩
theorem sw32_shr64_r (x : BitVec 32) (s : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x >>> s) = x >>> s := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
theorem sw32_shl64_r (x : BitVec 32) (s : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x <<< s) = x <<< s := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]

/-- FVar-abstracted stepper for `+0x1e4 .. +0x258` (`9 < q < 8191`), computing `w2 = newSc + 1`. -/
theorem step_realloc_sizeToClass_large_1e4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) {rb0 rb : MachineRegs}
    {q debIdx k base cur : Nat} {bDeb : BitVec 8} {u1 uCur : BitVec 16}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hq_hi : q < 8191) (_hidx_lt : debIdx < 32)
    (hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = debIdx)
    (hk_eq : bDeb.toNat = k) (hk_lo : 3 ≤ k) (hk_hi : k ≤ 12)
    (hbase : base = (k - 1) * 4)
    (hcur : cur = if u1.toNat < q + 1 then base + 2 else base)
    (hf : ReallocFrame rb0 rb) (hx1 : rb.x1 = BitVec.ofNat 64 q)
    (hcont : ∀ rb' : MachineRegs,
      ReallocFrame rb0 rb' →
      rb'.x2 = BitVec.ofNat 64 ((if uCur.toNat < q + 1 then cur + 1 else cur) + 1) →
      rb'.x3 = rb.x3 → rb'.x4 = rb.x4 → rb'.x5 = rb.x5 → rb'.x6 = rb.x6 →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x258#64)
        (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x1e4#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
          BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
          BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) post := by
  let uNeed := q + 1
  have hcur_lt : cur < 48 := by rw [hcur]; split <;> omega
  have hregs0 : regsOwn rb = regsOwn { rb with x1 := BitVec.ofNat 64 q } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx1]
  rw [hregs0]; sym_steps 16
  refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
  have hf1 : ReallocFrame rb0 rb1 :=
    ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
      (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
  have hx1_1 : rb1.x1 = BitVec.ofNat 64 uNeed := by
    rw [hrb1]; apply BitVec.eq_of_toNat_eq
    simp [uNeed, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  have hx2_1 : rb1.x2 = pl.atomAddr debruijn32_5048AtomId := by
    rw [hrb1]; dsimp only; exact add_pageOf_lo12Of _
  have hx8_1 : rb1.x8 = pl.atomAddr malloc_size_classesAtomId := by
    rw [hrb1]; dsimp only; rw [add_pageOf_lo12Of, hpl.sym_size_classes]; rfl
  have hx7_1 : rb1.x7 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) := by
    rw [hrb1]; dsimp only; rw [hpl.sym_size_classes]; rfl
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hze32 : ∀ u : BitVec 32, BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat := by
    intro u; have := u.isLt; apply BitVec.eq_of_toNat_eq; simp
  have hx0_idx : BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x0) = BitVec.ofNat 64 debIdx := by
    have hw1 : BitVec.setWidth 32 (BitVec.ofNat 64 q + 1#64) = BitVec.ofNat 32 (q + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hc0 : BitVec.setWidth 32 0#64 = 0#32 := rfl
    have hc1 : BitVec.setWidth 32 1#64 = 1#32 := rfl
    rw [hrb1, ← hidx_eq]
    dsimp only [Pure.sizeClassDebruijnIdx, Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear,
      BitVec.truncate, BitVec.zeroExtend]
    simp only [hubfm, ↓reduceIte, debruijn_const32_eq_r, hw1, hc0, hc1]
    simp only [BitVec.zero_add, sw32_64_r, sw32_or_r, sw32_and_r, sw32_not_r, sw32_shr64_r]
    exact hze32 _
  rw [← hx0_idx]
  have hregs1 : regsOwn rb1 = regsOwn {
      rb1 with
      x1 := BitVec.ofNat 64 uNeed,
      x2 := pl.atomAddr debruijn32_5048AtomId,
      x7 := Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId),
      x8 := pl.atomAddr malloc_size_classesAtomId } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb1, hx1_1, hx2_1, hx7_1, hx8_1]
  rw [hregs1]; sym_steps 4
  refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
  have hf2 : ReallocFrame rb0 rb2 :=
    ReallocFrame.of_simd_eq hf1 (by rw [hrb2]; exact hf1.sp_eq)
      (by rw [hrb2]; exact hf1.x27_eq) (by rw [hrb2]; exact hf1.x28_eq) (by rw [hrb2])
  have hb8_32 : (BitVec.setWidth 32 bDeb).toNat = k := by
    simp [hk_eq, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hx0_base : rb2.x0 = BitVec.ofNat 64 base := by
    rw [hrb2, hbase]; dsimp only [BitVec.truncate, BitVec.zeroExtend]
    simp only [decide_true, ↓reduceIte, sw32_64_r, sw32_shl64_r]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  have hx2_b1 : rb2.x2 = BitVec.ofNat 64 (base + 1) := by
    rw [hrb2, hbase]; dsimp only [BitVec.truncate, BitVec.zeroExtend]
    simp only [decide_true, ↓reduceIte, sw32_64_r, sw32_shl64_r]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  rw [← realloc_sxtw32_lsl1_ofNat (show base + 1 < 48 by omega)]
  have hregs2 : regsOwn rb2 = regsOwn {
      rb2 with
      x0 := BitVec.ofNat 64 base,
      x1 := BitVec.ofNat 64 uNeed, x2 := BitVec.ofNat 64 (base + 1),
      x7 := Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId),
      x8 := pl.atomAddr malloc_size_classesAtomId } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hx0_base, hx2_b1]; rw [hrb2]
  rw [hregs2]; sym_steps 2
  -- Factor `0x248 .. 0x258` once `x0 = cur` and `x2 = cur + 1`:
  have hjoin_248 : ∀ rb3 : MachineRegs,
      ReallocFrame rb0 rb3 →
      rb3.x0 = BitVec.ofNat 64 cur → rb3.x1 = BitVec.ofNat 64 uNeed →
      rb3.x2 = BitVec.ofNat 64 (cur + 1) →
      rb3.x7 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) →
      rb3.x3 = rb.x3 → rb3.x4 = rb.x4 → rb3.x5 = rb.x5 → rb3.x6 = rb.x6 →
      rb3.x19 = rb.x19 → rb3.x20 = rb.x20 → rb3.x21 = rb.x21 → rb3.x22 = rb.x22 →
      rb3.x23 = rb.x23 → rb3.x24 = rb.x24 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x248#64)
        (ctx ∗ regsOwn rb3 ∗
          ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
            BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
          ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
            BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) post := by
    intro rb3 hf3 hx0_3 hx1_3 hx2_3 hx7_3 hx3_3 hx4_3 hx5_3 hx6_3 hx19_3 hx20_3 hx21_3 hx22_3 hx23_3 hx24_3
    rw [← realloc_sxtw32_lsl1_ofNat hcur_lt]
    have hregs3 : regsOwn rb3 = regsOwn {
        rb3 with
        x0 := BitVec.ofNat 64 cur,
        x1 := BitVec.ofNat 64 uNeed, x2 := BitVec.ofNat 64 (cur + 1),
        x7 := Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb3, hx0_3, hx1_3, hx2_3, hx7_3]
    have hsym_lo : Arm64.Obj.lo12Of (pl.symAddr "__malloc_size_classes") =
        Arm64.Obj.lo12Of (pl.atomAddr malloc_size_classesAtomId) := by
      rw [hpl.sym_size_classes]; rfl
    rw [hregs3]; sym_step; rw [hsym_lo, add_pageOf_lo12Of]; sym_steps 3
    refine reaches_bind_regs_realloc fun rb' hrb' => ?_
    have hf' : ReallocFrame rb0 rb' :=
      ReallocFrame.of_simd_eq hf3 (by rw [hrb']; exact hf3.sp_eq)
        (by rw [hrb']; exact hf3.x27_eq) (by rw [hrb']; exact hf3.x28_eq) (by rw [hrb'])
    have hls_cur : (BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64) ↔ uNeed ≤ uCur.toNat := by
      rw [BitVec.le_def]
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans uCur.isLt (by decide : 2 ^ 16 < 2 ^ 64)),
        Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
    have hx2_out : rb'.x2 = BitVec.ofNat 64 ((if uCur.toNat < q + 1 then cur + 1 else cur) + 1) := by
      rw [hrb']; dsimp only
      by_cases hc : uCur.toNat < q + 1
      · have hnle : ¬(BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64) :=
          fun h => by have := hls_cur.mp h; omega
        simp only [hc, decide_eq_false hnle, Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_add,
          Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : cur + 1 + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cur + 1 + 1 < 2 ^ 64)]
      · have hle : BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64 := hls_cur.mpr (by omega)
        simp only [hc, decide_eq_true hle, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, BitVec.zeroExtend,
          Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 64)]
    refine Reaches.mono_pre (by sep_frame)
      (hcont rb' hf' hx2_out (by rw [hrb', hx3_3]) (by rw [hrb', hx4_3]) (by rw [hrb', hx5_3])
        (by rw [hrb', hx6_3]) (by rw [hrb', hx19_3]) (by rw [hrb', hx20_3])
        (by rw [hrb', hx21_3]) (by rw [hrb', hx22_3]) (by rw [hrb', hx23_3]) (by rw [hrb', hx24_3]))
  have hls_u1 : (BitVec.ofNat 64 uNeed ≤ u1.zeroExtend 64) ↔ uNeed ≤ u1.toNat := by
    rw [BitVec.le_def]
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans u1.isLt (by decide : 2 ^ 16 < 2 ^ 64)),
      Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
  sym_branch hbls_u1
  · -- `uNeed ≤ u1` (`cur = base`):
    have hle_u1 : uNeed ≤ u1.toNat := hls_u1.mp (by simpa using hbls_u1)
    have hcur_b : cur = base := by rw [hcur]; simp [show ¬(u1.toNat < q + 1) by omega]
    refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
    have hf3 : ReallocFrame rb0 rb3 :=
      ReallocFrame.of_simd_eq hf2 (by rw [hrb3]; exact hf2.sp_eq)
        (by rw [hrb3]; exact hf2.x27_eq) (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
    refine Reaches.mono_pre
      (by rw [hx0_idx, realloc_sxtw32_lsl1_ofNat (show base + 1 < 48 by omega)]; sep_frame)
      (hjoin_248 rb3 hf3 (by rw [hrb3, hcur_b]) (by rw [hrb3]) (by rw [hrb3, hcur_b])
        (by rw [hrb3]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]))
  · -- `u1 < uNeed` (`cur = base + 2`):
    have hlt_u1 : u1.toNat < q + 1 := by
      have hnle : ¬(BitVec.ofNat 64 uNeed ≤ u1.zeroExtend 64) := by simpa using hbls_u1
      exact Classical.byContradiction fun hge => hnle (hls_u1.mpr (by omega))
    have hcur_b2 : cur = base + 2 := by rw [hcur]; simp [hlt_u1]
    sym_steps 2
    refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
    have hf3 : ReallocFrame rb0 rb3 :=
      ReallocFrame.of_simd_eq hf2 (by rw [hrb3]; exact hf2.sp_eq)
        (by rw [hrb3]; exact hf2.x27_eq) (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
    have hx0_b2 : rb3.x0 = BitVec.ofNat 64 cur := by
      rw [hrb3, hcur_b2]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 64)]
    have hx2_b3 : rb3.x2 = BitVec.ofNat 64 (cur + 1) := by
      rw [hrb3, hcur_b2]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : base < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : base + 3 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base + 2 + 1 < 2 ^ 64)]
    refine Reaches.mono_pre
      (by rw [hx0_idx, realloc_sxtw32_lsl1_ofNat (show base + 1 < 48 by omega)]; sep_frame)
      (hjoin_248 rb3 hf3 hx0_b2 (by rw [hrb3]) hx2_b3
        (by rw [hrb3]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1])
        (by rw [hrb3, hrb2, hrb1]) (by rw [hrb3, hrb2, hrb1]))


/-! ## 3. In-Place Slack Resize (`+0x2cc .. +0x320 -> +0x294`) -/

theorem neg32_sxtw_add {slotEnd : BitVec 64} {n : Nat}
    (hn_lo : 1 ≤ n) (hn_hi : n < 2 ^ 31) :
    slotEnd + ((0#32 - BitVec.ofNat 32 n).signExtend 64) = slotEnd - BitVec.ofNat 64 n := by
  have hse : (0#32 - BitVec.ofNat 32 n).signExtend 64 = -BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    have hsub32 : (0#32 - BitVec.ofNat 32 n).toNat = 2 ^ 32 - n := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]
      simp [Nat.mod_eq_of_lt (by omega : 2 ^ 32 - n < 2 ^ 32)]
    have hmsb : (0#32 - BitVec.ofNat 32 n).msb = true := by
      rw [BitVec.msb_eq_true_iff_two_mul_ge, hsub32]; omega
    rw [BitVec.toNat_signExtend, hmsb, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans (0#32 - BitVec.ofNat 32 n).isLt (by decide : 2 ^ 32 < 2 ^ 64)),
      hsub32, BitVec.toNat_neg, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 ^ 64 - n < 2 ^ 64)]
    simp; omega
  rw [hse, BitVec.sub_eq_add_neg]

theorem ibHeaderBytes_split_b3 (ptr : BitVec 64) (idx remSlack offset16 : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) := by
  have hs3 : (ptr - 4#64) + 1#64 = ptr - 3#64 := by bv_omega
  have hs2 : (ptr - 3#64) + 1#64 = ptr - 2#64 := by bv_omega
  unfold Pure.ibHeaderBytes
  have heq : [0#8, Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16) =
      [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)) := rfl
  rw [heq, ptsTo_append (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs3, ptsTo_append (bs1 := [Pure.ibHdrByte idx remSlack]) (by simp [leBytes16])]
  dsimp only [List.length]
  rw [hs2]
  dsimp only [ptsToU8]


theorem ibHdrByte_and1f_w32 {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) &&& 133143986207#64) =
      BitVec.truncate 32 (BitVec.ofNat 64 idx) := by
  rw [truncate32_and]
  change (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) &&& 0x1f#32) = _
  have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) &&& 0x1f#32 =
      BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack &&& 0x1f#8) := by
    ext i hi; simp [BitVec.truncate, BitVec.zeroExtend]
  rw [htr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, Pure.ibHdrByte_idx (remSlack := remSlack) hidx]
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32)]

theorem ibHdrByte_zero_tr8 {idx : Nat} (hidx : idx < 32) :
    BitVec.truncate 8 (BitVec.ofNat 64 idx) = Pure.ibHdrByte idx 0 := by
  unfold Pure.ibHdrByte Pure.ibHdrTag5; simp [Nat.mod_eq_of_lt hidx, BitVec.truncate]

theorem ibHdrByte_le4_tr8 {idx s : Nat} (hidx : idx < 32) (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 idx) +
              (BitVec.truncate 32 (BitVec.ofNat 64 s) <<< 5)) &&& 1095216660735#64))) =
      Pure.ibHdrByte idx s := by
  rw [truncate32_and, truncate32_zeroExtend64]
  change BitVec.truncate 8 (BitVec.zeroExtend 64
    ((BitVec.truncate 32 (BitVec.ofNat 64 idx) +
      (BitVec.truncate 32 (BitVec.ofNat 64 s) <<< 5)) &&& 0xff#32)) = Pure.ibHdrByte idx s
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), Bool.false_eq_true, hs4, ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hfin : ∀ (a : Fin 32) (b : Fin 5),
      BitVec.truncate 8 (BitVec.zeroExtend 64
        ((BitVec.ofNat 32 a.val + (BitVec.ofNat 32 b.val <<< 5)) &&& 0xff#32)) =
      BitVec.ofNat 8 (a.val ||| (b.val <<< 5)) := by decide
  have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 s) = BitVec.ofNat 32 s := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [ht1, ht2]; exact hfin ⟨idx, hidx⟩ ⟨s, by omega⟩

theorem ibHdrByte_ge5_tr8 {idx s : Nat} (hidx : idx < 32) (hs5 : 5 ≤ s) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 idx) - BitVec.truncate 32 96#64) &&& 1095216660735#64))) =
      Pure.ibHdrByte idx s := by
  rw [truncate32_and, truncate32_zeroExtend64]
  change BitVec.truncate 8 (BitVec.zeroExtend 64
    ((BitVec.truncate 32 (BitVec.ofNat 64 idx) - 0x60#32) &&& 0xff#32)) = Pure.ibHdrByte idx s
  unfold Pure.ibHdrByte Pure.ibHdrTag5
  simp only [beq_false_of_ne (by omega : s ≠ 0), Bool.false_eq_true, show ¬(s ≤ 4) by omega,
    ↓reduceIte, Nat.mod_eq_of_lt hidx]
  have hfin : ∀ a : Fin 32,
      BitVec.truncate 8 (BitVec.zeroExtend 64 ((BitVec.ofNat 32 a.val - 0x60#32) &&& 0xff#32)) =
      BitVec.ofNat 8 (a.val ||| (5 <<< 5)) := by decide
  have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [ht1]; exact hfin ⟨idx, hidx⟩

/-- Shared commit join at `+0x2fc .. +0x30c -> +0x294` once `rb2.x4.truncate 8 = Pure.ibHdrByte idx newRemSlack`
    and `activeSlotSuffixSep` has been constructed, parameterized by `vg : VaGranularity`. -/
theorem step_realloc_inplace_commit_2fc_p_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off remSlack : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT)
    (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf2 : ReallocFrame rb0 rb2)
    (hw4 : BitVec.truncate 8 rb2.x4 =
      Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + newReq)))
    (hx19_2 : rb2.x19 = ptr) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages
    }
    let newRemSlack := (g.stride - 4) - (16 * off + newReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        (ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          (reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))))
      (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g st' newInfo newRemSlack offset16
  have hfit_old :=
    (Pure.reallocSlotFacts_of_userAlloc (inv_groups_wf hinv g (List.getElem_mem hgPos)) hidx hsl).fit_stride
  dsimp only [g] at hfit_old
  have ⟨hinv', _, hma_len', hphys_sum'⟩ :=
    Pure.inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by omega)
  have hptr_ge16 : 16 ≤ ptr.toNat := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    omega
  have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    have := ptr.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]
    omega
  have hsp80 : 80 ≤ rb0.sp.toNat := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 hsp80
  have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
    have := rb0.sp.isLt
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega)), BitVec.toNat_ofNat]
    omega
  unfold reallocStackFullSep
  have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := sp', x19 := ptr } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb2, hf2.sp_eq, hx19_2]
  rw [hregs2]; sym_steps 5
  change Reaches onExit _ _ _
  have hw4_g : BitVec.truncate 8 rb2.x4 = Pure.ibHdrByte idx newRemSlack := hw4
  rw [hw4_g]
  refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
  have hf3 : ReallocFrame rb0 rb3 :=
    ReallocFrame.of_simd_eq hf2 (by rw [hrb3]) (by rw [hrb3]; exact hf2.x27_eq)
      (by rw [hrb3]; exact hf2.x28_eq) (by rw [hrb3])
  have hptr_64 : ptr.toNat + newReq ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  let g' : Pure.GroupDesc := { g with slots := g.slots.set idx (.userAlloc allocId newReq off) }
  have hst'_eq : st' = { st with groups := st.groups.set gPos g' } := by
    simp [st', Pure.inPlaceResizeState, hgPos, g, g']
  have hptr_ga : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := hptr
  have hpEnd_eq : g.slotAddr idx + BitVec.ofNat 64 (16 * off + newReq) = ptr + BitVec.ofNat 64 newReq := by
    rw [hptr_ga, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot'_eq :
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
        ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack) =
      slotSep g (.userAlloc allocId newReq off, idx) := by
    have hib := ibHeaderBytes_split_b3 ptr idx newRemSlack offset16
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx newRemSlack (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr_ga] at hexp
    unfold slotSep; dsimp only [offset16] at hib ⊢; rw [hpEnd_eq, hexp, hib]; dsimp only [newRemSlack]; ac_rfl
  have hgroups_eq :
      (slotSep g (.userAlloc allocId newReq off, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
      sepList (groupSepAt vg) st'.groups := by
    rw [hst'_eq]; dsimp only
    have hrep := groupSepAt_replace_slot (vg := vg) g idx hidx (.userAlloc allocId newReq off)
    change _ = sepList (groupSepAt vg) (st.groups.set gPos g')
    rw [← sepList_set (groupSepAt vg) st.groups gPos hgPos g']; unfold Pure.eraseAt at hrep ⊢
    rw [← hrep]; ac_rfl
  have hctx_eq : mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' := by
    rw [hst'_eq]; exact (mallocCtxSep_set_group _ st gPos hgPos g' rfl rfl).symm
  have ⟨hb_phys, hb_slots⟩ := Pure.realloc_inplace_budget_le (slotsAvail := slotsAvail) hle_grow hphys_avail
  refine Reaches.mono_pre ?_
    (step_realloc_epilogue_294_gen hcode hsp0 hsp_bound hf3 (by rw [hrb3])
      (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3])
      hnewReq_rb0 hptr_nz hptr_al hptr_va hptr_64)
  have hblk_intro :
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ⊢
        MallocngBlock γ ptr newReq := by
    unfold MallocngBlock
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ newInfo)
    have hp : ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + newReq ≤ 2 ^ 64 ∧
        newInfo.ptr = ptr ∧ newInfo.reqSize = newReq :=
      ⟨hptr_nz, hptr_al, hptr_64, hptr_ga.symm, rfl⟩
    sep_frame
  have hheap_intro :
      (ghostNatMapAuth γ st'.allocTable ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        sepList (groupSepAt vg) st'.groups ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      MallocngHeapPAt vg P γ pl
        (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
        (slotsAvail - Pure.reallocSlotsCost newReq) := by
    let pa' := physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq
    let pe' := physAvail - pa' + physExtra
    let sa' := slotsAvail - Pure.reallocSlotsCost newReq
    let se' := slotsAvail - sa' + slotsExtra
    have hpa_eq : physAvail + physExtra = pa' + pe' := by dsimp only [pe']; omega
    have hsa_eq : slotsAvail + slotsExtra = sa' + se' := by dsimp only [se']; omega
    unfold MallocngHeapPAt
    refine Entails.trans ?_ (sepExists_intro _ st')
    refine Entails.trans ?_ (sepExists_intro _ pe')
    refine Entails.trans ?_ (sepExists_intro _ se')
    refine Entails.trans ?_ (sepExists_intro _ retiredIds)
    have hcap' : 4096 * st'.metaAreas.length + (st'.groups.map Pure.GroupDesc.physBytes).sum +
        pa' + pe' ≤ maxHeapPhysInit vg := by
      rw [hma_len', hphys_sum']; omega
    refine pure_sepConj_intro_left ⟨hinv', hcap', hP_next⟩ ?_
    rw [hst'_eq, hpa_eq, hsa_eq]; dsimp only; exact Entails.rfl
  unfold reallocStackFullSep
  rw [hctx_eq]
  let EpilRest : SepProp :=
    ctx ∗ regsOwn rb3 ∗
      (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
        StackBelow sp' 4880) ∗
      ptsTo ptr .full bs ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length)
  have hreord :
      (ctx ∗ regsOwn rb3 ∗
        ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        ghostNatMapAuth γ st'.allocTable ∗
        ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        (ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsTo (sp' + 0x40#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
          StackBelow sp' 4880) ∗
        ptsTo ptr .full bs ∗
        sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
        brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗
        ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
        activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
      (ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
        ((ptsToU8 (ptr - 4#64) .full 0#8 ∗
          ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx newRemSlack) ∗
          ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack) ∗
         groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
         sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
         sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
        (EpilRest ∗
          ghostNatMapAuth γ st'.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) := by
    dsimp only [EpilRest]; sep_frame
  refine Entails.trans ?_ (Entails.trans hreord ?_)
  · dsimp only [ptsToU8]; sep_frame
  · rw [hslot'_eq, hgroups_eq]
    refine Entails.trans (sepConj_mono_left _ hblk_intro) ?_
    have hreord2 :
        (MallocngBlock γ ptr newReq ∗ sepList (groupSepAt vg) st'.groups ∗
          (EpilRest ∗
            ghostNatMapAuth γ st'.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))) ⊢
        ((ghostNatMapAuth γ st'.allocTable ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st' ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            sepList (groupSepAt vg) st'.groups ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ∗
          (MallocngBlock γ ptr newReq ∗ EpilRest)) := by sep_frame
    refine Entails.trans hreord2 ?_
    refine Entails.trans (sepConj_mono_left (MallocngBlock γ ptr newReq ∗ EpilRest) hheap_intro) ?_
    dsimp only [EpilRest, sp']; sep_frame

theorem step_realloc_inplace_commit_2fc_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off remSlack : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT)
    (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf2 : ReallocFrame rb0 rb2)
    (hw4 : BitVec.truncate 8 rb2.x4 =
      Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + newReq)))
    (hx19_2 : rb2.x19 = ptr) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages
    }
    let newRemSlack := (g.stride - 4) - (16 * off + newReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        (ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          (reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
            sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))))
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g st' newInfo newRemSlack offset16
  unfold reallocGrowRetPostAt
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact step_realloc_inplace_commit_2fc_p_at hcode hsp0 hsp_bound hinv hcap
    trivial hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hptr_va
    hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf2 hw4 hx19_2

theorem step_realloc_inplace_commit_2fc_p {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off remSlack : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP_next : P (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT)
    (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf2 : ReallocFrame rb0 rb2)
    (hw4 : BitVec.truncate 8 rb2.x4 =
      Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + newReq)))
    (hx19_2 : rb2.x19 = ptr) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages
    }
    let newRemSlack := (g.stride - 4) - (16 * off + newReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        (ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          (reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
            sepList groupSep (Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra))))
      (reallocGrowGenRetPost (MallocngHeapP P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g st' newInfo newRemSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapPAt_gib64] using
    step_realloc_inplace_commit_2fc_p_at (vg := .gib64) hcode hsp0 hsp_bound hinv hcap
      hP_next hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hptr_va
      hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf2 hw4 hx19_2

theorem step_realloc_inplace_commit_2fc {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb2 : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off remSlack : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT)
    (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf2 : ReallocFrame rb0 rb2)
    (hw4 : BitVec.truncate 8 rb2.x4 =
      Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + newReq)))
    (hx19_2 : rb2.x19 = ptr) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
    let newInfo : Pure.BlockInfo := {
      ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      reqSize := newReq
      groupId := g.groupId
      slotIdx := idx
      offUnits := off
      sc := g.sc
      mapPages := g.mapPages
    }
    let newRemSlack := (g.stride - 4) - (16 * off + newReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
      (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 newReq) (g.slotEndAddr idx) newRemSlack ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        (ghostNatMapAuth γ st'.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗
          (reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
            sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
            ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
            brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
            protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
            ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
            activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
            groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
            sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
            sepList groupSep (Pure.eraseAt st.groups gPos) ∗
            physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra))))
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g st' newInfo newRemSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, reallocGrowRetPostAt_gib64] using
    step_realloc_inplace_commit_2fc_at (vg := .gib64) hcode hsp0 hsp_bound hinv hcap
      hgPos hidx hsl hsc48 hptr hptr_nz hptr_al hptr_va
      hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf2 hw4 hx19_2

end VerifiedLibraries.Mallocng

end
