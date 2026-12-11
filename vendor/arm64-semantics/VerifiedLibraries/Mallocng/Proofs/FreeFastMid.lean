/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeFastBase

/-!
# `__libc_free` Prologue, `get_meta` Decode, & Canary Verification (`FreeFastMid`)

Proves the straight-line and branch-verified `get_meta(p)` decode and IB slack/canary checks of
`__libc_free` for `p ≠ 0#64`:
- `step_free_getmeta_0_to_164` (`+0x000 .. +0x164`): alignment check, 48-byte stack frame spill,
  IB header decode (`[p - 4 .. p)`), `group`/`meta` cross-check, `lastIdx`/`availMask`/`freedMask`
  checks, `meta_area.check == ctx.secret`, and `sc < 48` vs `sc = 63` offset-range check.
- `step_free_stride_and_canaries_164_to_200` (`+0x164 .. +0x200` via `+0x304 .. +0x348` and
  `+0x190 .. +0x1f0`): `get_stride(g)` (`mapPages` vs `sizeClassStride`), IB slack decode, and
  `[p + req] == 0` / `[slotEnd] == 0` canary verification.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Bitfield & Suffix Helpers for `get_meta` and IB Canaries -/

theorem add_sub_cancel_left64_free (a b : BitVec 64) : (a + b) - a = b := by bv_omega

theorem truncate32_and_free (a b : BitVec 64) :
    BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b := by
  ext i hi; simp [BitVec.truncate]

theorem free_packMetaFlags_lo8_and1f_w32 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
          ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#32) =
      BitVec.ofNat 64 lastIdx := by
  have h64 := free_packMetaFlags_lo8_and1f (sc := sc) (mapPages := mapPages) (freeable := freeable) hlast
  rw [← h64]; ext i hi
  by_cases h32 : i < 32 <;> simp [BitVec.zeroExtend, BitVec.truncate, hi]

theorem bv32_sle_ofNat_true {a b : Nat} (hb : b < 2 ^ 31) (hab : a ≤ b) :
    (BitVec.ofNat 32 a).sle (BitVec.ofNat 32 b) = true := by
  have hm1 : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]; omega
  have hm2 : (BitVec.ofNat 32 b).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]; omega
  rw [BitVec.sle_eq_ule_of_msb_eq (hm1.trans hm2.symm)]
  simp [BitVec.ule, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), hab]

theorem bv32_slt_ofNat_true {a b : Nat} (hb : b < 2 ^ 31) (hab : a < b) :
    (BitVec.ofNat 32 a).slt (BitVec.ofNat 32 b) = true := by
  have hm1 : (BitVec.ofNat 32 a).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 32)]; omega
  have hm2 : (BitVec.ofNat 32 b).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    simp [Nat.mod_eq_of_lt (by omega : b < 2 ^ 32)]; omega
  rw [BitVec.slt_eq_ult, hm1, hm2]
  simp [BitVec.ult, Nat.mod_eq_of_lt (by omega : a < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 32), hab]

theorem free_truncate32_mod32 {idx : Nat} (hidx : idx < 32) :
    (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx := by
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt hidx]

theorem free_lsr32_bit0_false {m : BitVec 32} {idx : Nat} (_hidx : idx < 32)
    (hf : m.getLsbD idx = false) :
    BitVec.getLsbD (BitVec.zeroExtend 64 (m >>> idx)) 0 = false ∧
      (BitVec.zeroExtend 64 (m >>> idx) &&& 1#64) = 0#64 := by
  refine ⟨by simp [BitVec.zeroExtend, hf], ?_⟩
  ext i hi
  by_cases hi0 : i = 0
  · subst hi0; simp [BitVec.zeroExtend, hf]
  · have h1 : (1#64 : BitVec 64)[i] = false := by
      change (1#64 : BitVec 64).getLsbD i = false
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ i)))
    simp [h1]

theorem ibHdrByte_lsr5_32_free {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5))
         else
          if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
            BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack)).sshiftRight 5)
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5 &&&
                  BitVec.ofNat 64 (Nat.shiftLeft 1 27 - 1))))) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [hif]; simp only [↓reduceIte]
  have htag : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, htn,
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]; omega

theorem activeSlotSuffix_ge5_split_free (pEnd slotEnd : BitVec 64) {remSlack : Nat}
    (hge5 : 5 ≤ remSlack) :
    ∃ Mid : SepProp,
      activeSlotSuffixSep pEnd slotEnd remSlack =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗
         ptsToU32 (slotEnd - 4#64) .full (BitVec.ofNat 32 remSlack) ∗ Mid) := by
  have hsub4 : (slotEnd - 5#64) + 1#64 = slotEnd - 4#64 := by bv_omega
  have hsplit5 : ∀ v : BitVec 32,
      ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) =
        (ptsToU8 (slotEnd - 5#64) .full 0#8 ∗ ptsToU32 (slotEnd - 4#64) .full v) := by
    intro v
    have ha := ptsTo_append (addr := slotEnd - 5#64) (dq := .full) (bs1 := [0#8]) (bs2 := leBytes32 v) (by simp)
    dsimp only [ptsToU8, ptsToU32]; rw [ha]; dsimp only [List.length]; rw [hsub4]
  unfold activeSlotSuffixSep
  simp only [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h5 : remSlack == 5
  · have hr := beq_iff_eq.mp h5; subst hr
    simp only [beq_self_eq_true, ↓reduceIte]; rw [hsplit5]; exact ⟨emp, by simp⟩
  · simp only [h5, Bool.false_eq_true, ↓reduceIte]; rw [hsplit5]
    exact ⟨ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6),
      Entails.antisymm (by sep_frame) (by sep_frame)⟩

theorem free_ubfiz_sizeClassStride {sc : Nat} (hsc : sc < 48) :
    ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits sc)) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride sc) :=
  (show ∀ k : Fin 48,
      ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits k.val)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
        BitVec.ofNat 64 (Pure.sizeClassStride k.val) by decide) ⟨sc, hsc⟩

theorem free_sizeClassUnits_bounds {sc : Nat} (hsc : sc < 48) :
    1 ≤ Pure.sizeClassUnits sc ∧ Pure.sizeClassUnits sc ≤ 8192 :=
  (show ∀ k : Fin 48, 1 ≤ Pure.sizeClassUnits k.val ∧ Pure.sizeClassUnits k.val ≤ 8192 by decide) ⟨sc, hsc⟩

theorem exists_mallocCtxSecret_split (ctxAddr : BitVec 64) (st : Pure.MallocngState) :
    ∃ Rest : SepProp, mallocCtxSep ctxAddr st = (ptsToU64 ctxAddr .full st.secret ∗ Rest) :=
  ⟨_, rfl⟩

theorem exists_metaAreaSecret_split (secret : BitVec 64) (ma : Pure.MetaAreaDesc) :
    ∃ Rest : SepProp, metaAreaSep secret ma = (ptsToU64 ma.base .full secret ∗ Rest) :=
  ⟨_, rfl⟩

/-! ## 2. Prologue & `get_meta` Header/Secret/Class Verification (`+0x000 .. +0x164`) -/

/-- Steps `+0x100 .. +0x164` of `libc_freeAtom`: `sc < 48` offset-range check vs `sc = 63`. -/
theorem step_free_class_100_to_164 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs} {st : Pure.MallocngState} {gPos idx allocId req off : Nat}
    {ptr : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (_hm32_al2 : ((st.groups[gPos]'hgPos).metaAddr + 32#64).toNat % 2 = 0)
    (_hm32_bnd2 : ((st.groups[gPos]'hgPos).metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64)
    (hf : FreeFrame rb0 rb) (hx0 : rb.x0 = ptr)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + req))).zeroExtend 64)
    (hx4 : rb.x4 = BitVec.ofNat 64 (idx * ((st.groups[gPos]'hgPos).stride / 16) + off))
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).groupAddr)
    (hx7 : rb.x7 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx (st.groups[gPos]'hgPos).freeable
      (st.groups[gPos]'hgPos).sc (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 8).zeroExtend 64)
    (hx9 : rb.x9 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).lastIdx)
    (hx19 : rb.x19 = (st.groups[gPos]'hgPos).metaAddr) (hx20 : rb.x20 = BitVec.ofNat 64 idx)
    (hcont : ∀ rb1 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      FreeFrame rb0 rb1 → rb1.x0 = ptr → rb1.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb1.x4 = BitVec.ofNat 64 offset16 → rb1.x5 = g.groupAddr →
      rb1.x7 = (flags.extractLsb' 0 8).zeroExtend 64 → rb1.x8 = BitVec.ofNat 64 g.sc →
      rb1.x9 = BitVec.ofNat 64 g.lastIdx → rb1.x19 = g.metaAddr → rb1.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x164#64)
        (ctx ∗ regsOwn rb1 ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x100#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post := by
  intro g flags
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hsc_lt64 : g.sc < 64 := by
    have : Pure.MMAP_SC = 63 := rfl
    rcases hsf.sc_cases with h | h <;> omega
  have hregs0 : regsOwn rb = regsOwn {
      etaRegs rb with
      x0 := ptr, x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64,
      x4 := BitVec.ofNat 64 offset16, x5 := g.groupAddr,
      x7 := (flags.extractLsb' 0 8).zeroExtend 64, x9 := BitVec.ofNat 64 g.lastIdx,
      x19 := g.metaAddr, x20 := BitVec.ofNat 64 idx } := by
    congr 1; rw [etaRegs_eq rb]; dsimp only [etaRegs]
    rw [hx0, hx2, hx4, hx5, hx7, hx9, hx19, hx20]
  rw [hregs0]; dsimp only [etaRegs]
  rw [free_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
  sym_step
  rw [← sepConj_assoc (ptsToU16 _ _ _) (ptsTo _ _ _), ← free_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
  sym_step
  have hubfx_sc :
      ((BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) >>> 6) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = BitVec.ofNat 64 g.sc := by
    simpa using free_packMetaFlags_lo16_ubfx6 (lastIdx := g.lastIdx)
      (mapPages := g.mapPages) (freeable := g.freeable) hsc_lt64
  rw [hubfx_sc]
  rcases hsf.sc_cases with hsc48 | hsc63
  · sym_step
    sym_branch hbhi47
    · exfalso
      have hgt := BitVec.lt_def.mp (show 47#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc) by simpa using hbhi47)
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)] at hgt; omega
    · let scSym := pl.symAddr "__malloc_size_classes"
      obtain ⟨u, hu_eq⟩ : ∃ u : Nat, Pure.sizeClassUnits g.sc = u := ⟨_, rfl⟩
      have hu_bnds : 1 ≤ u ∧ u ≤ 8192 := hu_eq ▸ free_sizeClassUnits_bounds hsc48
      have hidx_u_le : idx * u ≤ 31 * 8192 := Nat.mul_le_mul (by omega) hu_bnds.2
      have hidx1_u_le : (idx + 1) * u ≤ 32 * 8192 := Nat.mul_le_mul (by omega) hu_bnds.2
      have ⟨hlo_off, hhi_off⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
      rw [hu_eq] at hlo_off hhi_off
      refine Reaches.assert_pure
        (Entails.trans (sepConj_elim_left _ _)
          (Entails.trans hsc_ro (roDataAtomLoaded_bounds malloc_size_classesAtom pl)))
        fun ⟨hsc_al0, hsc_bnd0⟩ => ?_
      have hdup : ctx ⊢ ptsToU16 (scSym + BitVec.ofNat 64 (2 * g.sc)) .discarded (BitVec.ofNat 16 u) := by
        dsimp only [scSym]; rw [hpl.sym_size_classes]
        exact hu_eq ▸ Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
      have hal_sc : (scSym + BitVec.ofNat 64 (2 * g.sc)).toNat % 2 = 0 ∧
          (scSym + BitVec.ofNat 64 (2 * g.sc)).toNat + 2 ≤ 2 ^ 64 := by
        dsimp only [scSym]; rw [hpl.sym_size_classes]
        have hdvd2 : 2 ∣ Nat.max malloc_size_classesAtom.align 1 := by decide
        have hsc_al2 : (pl.atomAddr malloc_size_classesAtom.id).toNat % 2 = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hdvd2 (Nat.dvd_of_mod_eq_zero hsc_al0))
        have hsz : malloc_size_classesAtom.size = 96 := by decide
        have hsc_bnd1 : (pl.atomAddr malloc_size_classesAtom.id).toNat + 96 ≤ 2 ^ 48 := by
          rw [← hsz]; exact hsc_bnd0
        have ht : (pl.atomAddr malloc_size_classesAtom.id + BitVec.ofNat 64 (2 * g.sc)).toNat =
            (pl.atomAddr malloc_size_classesAtom.id).toNat + 2 * g.sc := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 2 * g.sc < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_size_classesAtom.id).toNat + 2 * g.sc < 2 ^ 64)]
        exact ⟨by rw [ht]; omega, by rw [ht]; omega⟩
      have haddr_sc : scSym + BitVec.ofNat 64 (2 * g.sc) =
          scSym + ((BitVec.ofNat 64 g.sc).truncate 32).signExtend 64 <<< 1 := by
        rw [free_sxtw32_lsl1_ofNat hsc48]
      rw [haddr_sc] at hal_sc
      refine reaches_bind_regs_free fun rb_110 hrb_110 => ?_
      refine Reaches.dupl_pers (Reaches.mono_pre
        (sepConj_mono_right ctx (sepConj_mono_left _ hdup)) ?_)
      rw [← sepConj_assoc (ptsToU16 _ _ _) (regsOwn rb_110),
          sepConj_comm (ptsToU16 _ _ _) (regsOwn rb_110),
          sepConj_assoc (regsOwn rb_110) (ptsToU16 _ _ _), haddr_sc, hrb_110]
      sym_steps 2
      have hu_ze : (BitVec.ofNat 16 u).zeroExtend 64 = BitVec.ofNat 64 u := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : u < 2 ^ 16),
          Nat.mod_eq_of_lt (by omega : u < 2 ^ 64)]
      rw [hu_ze]
      sym_steps 2
      sym_branch hbge_lo
      rotate_left
      · exfalso
        have hmul32 : (0#32 : BitVec 32) + BitVec.ofNat 32 idx * BitVec.ofNat 32 u =
            BitVec.ofNat 32 (idx * u) := by
          apply BitVec.eq_of_toNat_eq
          simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
            Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32)]
        have hsle : (BitVec.ofNat 32 (idx * u)).sle (BitVec.ofNat 32 offset16) = true :=
          bv32_sle_ofNat_true (by have := hsf.offset16_le; omega) hlo_off
        have hbge' : ((0#32 : BitVec 32) + BitVec.ofNat 32 idx * BitVec.ofNat 32 u).sle
            (BitVec.ofNat 32 offset16) = false := by
          simpa using hbge_lo
        rw [hmul32, hsle] at hbge'; cases hbge'
      · sym_steps 2
        sym_branch hblt_hi
        rotate_left
        · exfalso
          have hadd32 : BitVec.ofNat 32 u + ((0#32 : BitVec 32) + BitVec.ofNat 32 idx * BitVec.ofNat 32 u) =
              BitVec.ofNat 32 ((idx + 1) * u) := by
            apply BitVec.eq_of_toNat_eq
            simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : u + idx * u < 2 ^ 32),
              Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32)]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          have hslt : (BitVec.ofNat 32 offset16).slt (BitVec.ofNat 32 ((idx + 1) * u)) = true :=
            bv32_slt_ofNat_true (by omega) hhi_off
          have hblt' : (BitVec.ofNat 32 offset16).slt
              (BitVec.ofNat 32 u + ((0#32 : BitVec 32) + BitVec.ofNat 32 idx * BitVec.ofNat 32 u)) = false := by
            simpa using hblt_hi
          rw [hadd32, hslt] at hblt'; cases hblt'
        · refine reaches_bind_regs_free fun rb1 hrb1 => ?_
          have hf1 : FreeFrame rb0 rb1 :=
            FreeFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
              (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
              (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          refine Reaches.mono_pre
            (P' := ptsToU16 (scSym + ((BitVec.ofNat 64 g.sc).truncate 32).signExtend 64 <<< 1)
                .discarded (BitVec.ofNat 16 u) ∗
              (ctx ∗ regsOwn rb1 ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F))
            (by sep_frame)
            (Reaches.mono_pre (sepConj_elim_right _ _)
              (hcont rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
                (by rw [hrb1]) (by rw [hrb1])))
  · have hsc63' : g.sc = 63 := hsc63
    rw [hsc63']
    sym_steps 3
    have hand_fc0 :
        BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32) =
          0xfc0#64 := by
      dsimp only [flags]; rw [hsc63']
      exact free_packMetaFlags_lo16_and_fc0
    rw [truncate32_and_free, show BitVec.truncate 32 17317308141504#64 = 0xfc0#32 from rfl,
      hand_fc0]
    sym_steps 2
    refine reaches_bind_regs_free fun rb1 hrb1 => ?_
    have hf1 : FreeFrame rb0 rb1 :=
      FreeFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
    exact hcont rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1, hsc63']) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1])

/-- Steps `+0x000 .. +0x164` of `libc_freeAtom` for `ptr ≠ 0#64`. -/
theorem step_free_getmeta_0_to_164 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) {rb0 : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hx0_in : rb0.x0 = ptr)
    (hcont_164 : ∀ rb : MachineRegs,
      let sp' := rb0.sp - 0x30#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let offset16 := idx * (g.stride / 16) + off
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      1680 ≤ rb0.sp.toNat →
      FreeFrame rb0 rb →
      rb.x0 = ptr →
      rb.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb.x4 = BitVec.ofNat 64 offset16 →
      rb.x5 = g.groupAddr →
      rb.x7 = (flags.extractLsb' 0 8).zeroExtend 64 →
      rb.x8 = BitVec.ofNat 64 g.sc →
      rb.x9 = BitVec.ofNat 64 g.lastIdx →
      rb.x19 = g.metaAddr →
      rb.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x164#64)
        (ctx ∗ regsOwn rb ∗ freeStackFullSep rb0 sp' ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        groupMetaOnlySep g ∗ groupHdrOnlySep g ∗ F) post := by
  intro g remSlack offset16
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hsc_lt64 : g.sc < 64 := by
    have : Pure.MMAP_SC = 63 := rfl
    rcases hsf.sc_cases with h | h <;> omega
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
  rw [stackBelow_split_bottom (Nat.le_refl 1680)]
  apply Reaches.assert_pure (φ := 1680 ≤ rb0.sp.toNat) (by sep_frame); intro hsp1680
  rw [← stackBelow_split_bottom (Nat.le_refl 1680)]
  have hsp'_al : (rb0.sp - 48#64).toNat % 16 = 0 := sp_sub48_aligned16 hsp0 (by omega)
  have hptr_ge16 : 16 ≤ ptr.toNat := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h); omega
  have hp_and_f : ptr &&& 0xf#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    change (ptr.toNat &&& (2 ^ 4 - 1)) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact hptr_al
  have hp_m4_bnd : (ptr - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ ptr.toNat; omega))]
    have := ptr.isLt; change (ptr.toNat - 4) + 1 ≤ 2 ^ 64; omega
  have hp_m3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega))]
    have := ptr.isLt; change (ptr.toNat - 3) + 1 ≤ 2 ^ 64; omega
  have hp_m2_bnd : (ptr - 2#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega))]
    have := ptr.isLt; change (ptr.toNat - 2) + 2 ≤ 2 ^ 64; omega
  have hp_m2_al : (ptr - 2#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega))]
    change (ptr.toNat - 2) % 2 = 0; omega
  have hg_al8 : g.groupAddr.toNat % 8 = 0 := by have := hgw.2.2.2.2.1; omega
  have hg_bnd8 : g.groupAddr.toNat + 8 ≤ 2 ^ 64 := by have := hsf.va_end_le; omega
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  have hma_wf := (by
    rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmwf, _⟩
    exact hmwf ma hma_mem :
    ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧ Pure.PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧ ma.carvedSlots ≤ Pure.META_AREA_NSLOTS)
  have hnslots : Pure.META_AREA_NSLOTS = 101 := rfl
  have hm_tn : g.metaAddr.toNat = ma.base.toNat + (24 + 40 * k) := by
    rw [hmeta_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + 40 * k) < 2 ^ 64)]
  have hm_al8 : g.metaAddr.toNat % 8 = 0 := by rw [hm_tn]; omega
  have hm_lim : g.metaAddr.toNat + 40 ≤ 2 ^ 64 := by rw [hm_tn]; omega
  have hm_off : ∀ d : Nat, d ≤ 32 → (g.metaAddr + BitVec.ofNat 64 d).toNat = g.metaAddr.toNat + d := by
    intro d hd
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + d < 2 ^ 64)]
  have hm16_al8 : (g.metaAddr + 16#64).toNat % 8 = 0 := by rw [hm_off 16 (by decide)]; omega
  have hm16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by rw [hm_off 16 (by decide)]; omega
  have hm24_al4 : (g.metaAddr + 24#64).toNat % 4 = 0 := by rw [hm_off 24 (by decide)]; omega
  have hm24_bnd : (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by rw [hm_off 24 (by decide)]; omega
  have hm28_al4 : (g.metaAddr + 28#64).toNat % 4 = 0 := by rw [hm_off 28 (by decide)]; omega
  have hm28_bnd : (g.metaAddr + 28#64).toNat + 4 ≤ 2 ^ 64 := by rw [hm_off 28 (by decide)]; omega
  have hm32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by rw [hm_off 32 (by decide)]; omega
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 := by omega
  have hm32_bnd8 : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by rw [hm_off 32 (by decide)]; omega
  have hm32_bnd2 : (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by omega
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  have hma_al8 : ma.base.toNat % 8 = 0 := by omega
  have hma_bnd8 : ma.base.toNat + 8 ≤ 2 ^ 64 := by omega
  have hctx_al8 : (pl.symAddr "__malloc_context").toNat % 8 = 0 := by
    rw [hpl.sym_malloc_context]; exact hpl.ctx_align
  have hctx_bnd8 : (pl.symAddr "__malloc_context").toNat + 8 ≤ 2 ^ 64 := by
    rw [hpl.sym_malloc_context]; have := hpl.ctx_bound; omega
  have hm_page : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    rw [hmeta_eq]; exact free_page_and_of_lt4096 hma_wf.2.1 (by omega) (by omega)
  -- Step `0x000`: `cbz x0, 0x358`
  have hregs_in : regsOwn rb0 = regsOwn { etaRegs rb0 with x0 := ptr } := by
    congr 1; rw [etaRegs_eq rb0]; dsimp only [etaRegs]; rw [hx0_in]
  rw [hregs_in]; dsimp only [etaRegs]
  sym_branch hcbz0
  · exfalso; exact hptr_nz (eq_of_beq (by simpa using hcbz0))
  · -- `0x004: ands x5, x0, #0xf`; `0x008: b.eq 0x18`:
    sym_step
    rw [hp_and_f]
    sym_step
    -- At `0x018`: allocate 48-byte stack frame and step `0x018 .. 0x038`:
    sym_stack_alloc 0x30
    have hsp_lt : (rb0.sp - 48#64).toNat + 48 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ rb0.sp.toNat; omega))]
      have := rb0.sp.isLt; change (rb0.sp.toNat - 48) + 48 ≤ 2 ^ 64; omega
    let sp' := rb0.sp - 0x30#64
    rw [stack48_split_free (rb0.sp - 48#64), ibHeaderBytes_split_free ptr idx remSlack offset16]
    sym_steps 9
    have hoff16_ze : (BitVec.ofNat 16 offset16).zeroExtend 64 = BitVec.ofNat 64 offset16 := by
      have := hsf.offset16_le
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 16),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
    rw [truncate32_and_free, show BitVec.truncate 32 133143986207#64 = 0x1f#32 from rfl,
      ibHdrByte_and1f_free hidx_lt32, hoff16_ze]
    -- At `0x060`: step `0x060 .. 0x07c`:
    have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      have hm16 := hsf.offset16_mul16
      dsimp only [g, offset16] at hptr hm16 ⊢
      rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have hlsl4 :
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
              BitVec.zeroExtend 64
                (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) <<< 4))
             else
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  ((BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) &&&
                    BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)) <<< 4)))) =
          BitVec.ofNat 64 (16 * offset16) := by
      have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
      rw [hif]; simp only [↓reduceIte]
      have := hsf.offset16_le
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_shiftLeft,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]; omega
    have hsxtw_off :
        (0xfffffffffffffff0#64 : BitVec 64) -
          BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (16 * offset16))) =
          -(BitVec.ofNat 64 (16 + 16 * offset16)) := by
      have := hsf.offset16_le
      have htr : (BitVec.ofNat 64 (16 * offset16)).truncate 32 = BitVec.ofNat 32 (16 * offset16) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      have hse : (BitVec.ofNat 32 (16 * offset16)).signExtend 64 = BitVec.ofNat 64 (16 * offset16) := by
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
        have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
          rw [BitVec.msb_eq_false_iff_two_mul_lt]
          simp [Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
        simp [hmsb, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
      rw [htr, hse]; bv_omega
    have hadd_g : ptr + -(BitVec.ofNat 64 (16 + 16 * offset16)) = g.groupAddr := by
      rw [hptr_g]; bv_omega
    unfold groupHdrOnlySep groupMetaOnlySep
    sym_step; rw [hlsl4]
    sym_steps 3; rw [hsxtw_off, hadd_g]
    -- `0x070: ldr x19, [x0, x3]`; `0x074: ldr x5, [x19, #0x10]`; `0x078: cmp x6, x5`; `0x07c: b.eq 0x8c`:
    have hg_hdr_addr : ptsToU64 g.groupAddr .full g.metaAddr =
        ptsToU64 (ptr + -(BitVec.ofNat 64 (16 + 16 * offset16))) .full g.metaAddr := by
      rw [hadd_g]
    have hg_al8' : (ptr + -(BitVec.ofNat 64 (16 + 16 * offset16))).toNat % 8 = 0 := by
      rw [hadd_g]; exact hg_al8
    have hg_bnd8' : (ptr + -(BitVec.ofNat 64 (16 + 16 * offset16))).toNat + 8 ≤ 2 ^ 64 := by
      rw [hadd_g]; exact hg_bnd8
    rw [hg_hdr_addr]
    sym_step
    rw [← hg_hdr_addr]
    sym_steps 3
    -- At `0x08c`: `ldrb w7, [x19, #0x20]`; `and w3, w7, #0x1f`; `cmp w20, w3`; `ubfx x9, x7, #0, #5`; `b.le 0xac`:
    rw [free_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
    sym_steps 2
    rw [truncate32_and_free, show BitVec.truncate 32 133143986207#64 = 0x1f#32 from rfl,
      free_packMetaFlags_lo8_and1f_w32 hsf.last_lt32]
    sym_steps 2
    have hubfx_last :
        BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) = BitVec.ofNat 64 g.lastIdx := by
      simpa using free_packMetaFlags_lo8_and1f (sc := g.sc) (mapPages := g.mapPages)
        (freeable := g.freeable) hsf.last_lt32
    rw [hubfx_last]
    sym_branch hble_idx
    rotate_left
    · exfalso
      have hsle : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 g.lastIdx) = true :=
        bv32_sle_ofNat_true (by have := hsf.last_lt32; omega)
          (Nat.le_trans hsf.idx_le_act hsf.act_le_last)
      have hble' : (BitVec.ofNat 32 idx).sle (BitVec.ofNat 32 g.lastIdx) = false := by
        simpa using hble_idx
      rw [hsle] at hble'; cases hble'
    · -- At `0x0ac .. 0x0cc`: `availMask` and `freedMask` bit checks:
      sym_steps 2
      rw [free_truncate32_mod32 hidx_lt32]
      have ⟨hav_b0, hav_and1⟩ := free_lsr32_bit0_false hidx_lt32 hsf.avail_false
      try rw [hav_b0]
      try rw [hav_and1]
      sym_steps 3
      rw [free_truncate32_mod32 hidx_lt32]
      have ⟨hfr_b0, hfr_and1⟩ := free_lsr32_bit0_false hidx_lt32 hsf.freed_false
      try rw [hfr_b0]
      try rw [hfr_and1]
      sym_step
      -- At `0x0dc .. 0x0f0`: `meta_area.check == ctx.secret`:
      obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
      have hma_sep : sepList (metaAreaSep st.secret) st.metaAreas =
          (metaAreaSep st.secret ma ∗
            sepList (metaAreaSep st.secret)
              (st.metaAreas.take maIdx ++ st.metaAreas.drop (maIdx + 1))) := by
        rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
      obtain ⟨CtxRest, hctx_sec⟩ := exists_mallocCtxSecret_split (pl.atomAddr malloc_contextAtom.id) st
      obtain ⟨MaRest, hma_sec⟩ := exists_metaAreaSecret_split st.secret ma
      rw [hma_sep, hma_sec, hctx_sec, ← hpl.sym_malloc_context]
      sym_step
      rw [hm_page]
      sym_steps 5
      -- At `0x100 .. 0x164`: repack and invoke `step_free_class_100_to_164`:
      have hx21_u64 : ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x21) =
          ptsToU64 (rb0.sp - 48#64 + 32#64) .full rb0.x21 := rfl
      rw [hx21_u64]
      refine reaches_bind_regs_free fun rb_100 hrb_100 => ?_
      have hf_100 : FreeFrame rb0 rb_100 := by
        rw [hrb_100]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb_100 ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          (freeStackFullSep rb0 sp' ∗
            ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
            mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
            sepList (metaAreaSep st.secret) st.metaAreas ∗
            ptsToU64 g.metaAddr .full g.prevMeta ∗
            ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            groupHdrOnlySep g ∗ F))
        (by
          rw [free_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags,
            ibHeaderBytes_split_free ptr idx remSlack offset16,
            hma_sep, hma_sec, hctx_sec, ← hpl.sym_malloc_context]
          unfold freeStackFullSep freeStackLocalSep groupHdrOnlySep
          dsimp only [sp']
          sep_frame) ?_
      exact step_free_class_100_to_164 hpl hcode hsc_ro hinv hgPos hidx hsl
        hm32_al2 hm32_bnd2 hf_100
        (by rw [hrb_100]) (by rw [hrb_100]) (by rw [hrb_100]) (by rw [hrb_100])
        (by rw [hrb_100]) (by rw [hrb_100]) (by rw [hrb_100]) (by rw [hrb_100])
        fun rb1 hf1 hx0_1 hx2_1 hx4_1 hx5_1 hx7_1 hx8_1 hx9_1 hx19_1 hx20_1 =>
          Reaches.mono_pre (by unfold groupMetaOnlySep; sep_frame)
            (hcont_164 rb1 hsp1680 hf1 hx0_1 hx2_1 hx4_1 hx5_1 hx7_1 hx8_1 hx9_1 hx19_1 hx20_1)

end VerifiedLibraries.Mallocng
end
