/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.FreeFastMid

/-!
# `__libc_free` Stride Computation & Canary Verification (`FreeFastCanary`)

Proves `+0x164 .. +0x200` (via `+0x304 .. +0x348` and `+0x190 .. +0x1f0`) of `libc_freeAtom`:
1. `step_free_stride_164_to_320`: decodes `g.stride` (`mapPages` vs `sizeClassStride g.sc`) and
   verifies `offset16 ≤ g.mapPages * 256 - 1` when `0 < g.mapPages`.
2. `step_free_canaries_320_to_200`: decodes `remSlack` from the IB header (and 4-byte footer when
   `5 ≤ remSlack`) and verifies `[p + req] == 0` and `[slotEnd] == 0` via `slotEndCanary_extract`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. `get_stride(g)` & `mapPages` Offset Bound (`+0x164 .. +0x320`) -/

/-- Steps `+0x164 .. +0x320` (via `+0x304` / `+0x310`): computes `x3 = BitVec.ofNat 64 g.stride`. -/
theorem step_free_stride_164_to_320 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hf : FreeFrame rb0 rb)
    (hx0 : rb.x0 = ptr)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx
      (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + req))).zeroExtend 64)
    (hx4 : rb.x4 = BitVec.ofNat 64 (idx * ((st.groups[gPos]'hgPos).stride / 16) + off))
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).groupAddr)
    (hx7 : rb.x7 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 8).zeroExtend 64)
    (hx8 : rb.x8 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx9 : rb.x9 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).lastIdx)
    (hx19 : rb.x19 = (st.groups[gPos]'hgPos).metaAddr)
    (hx20 : rb.x20 = BitVec.ofNat 64 idx)
    (hcont_320 : ∀ rb1 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
      FreeFrame rb0 rb1 →
      rb1.x0 = ptr →
      rb1.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb1.x3 = BitVec.ofNat 64 g.stride →
      rb1.x5 = g.groupAddr →
      rb1.x9 = BitVec.ofNat 64 g.lastIdx →
      rb1.x19 = g.metaAddr →
      rb1.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x320#64)
        (ctx ∗ regsOwn rb1 ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
    Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x164#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post := by
  intro g flags
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ :=
    (mallocngStateInv_group_props hinv).2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hm32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by
    have heq : g.metaAddr + 32#64 = ma.base + BitVec.ofNat 64 (56 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 56 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (56 + 40 * k) < 2 ^ 64)]; omega
  have hm32_bnd8 : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    have heq : g.metaAddr + 32#64 = ma.base + BitVec.ofNat 64 (56 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 56 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (56 + 40 * k) < 2 ^ 64)]; omega
  -- Shared `+0x310 .. +0x320` helper when `g.sc < 48` and `g.stride = Pure.sizeClassStride g.sc`:
  have hstep_310 : ∀ rb_s : MachineRegs,
      g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      FreeFrame rb0 rb_s →
      rb_s.x0 = ptr →
      rb_s.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb_s.x5 = g.groupAddr →
      rb_s.x8 = BitVec.ofNat 64 g.sc →
      rb_s.x9 = BitVec.ofNat 64 g.lastIdx →
      rb_s.x19 = g.metaAddr →
      rb_s.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x310#64)
        (ctx ∗ regsOwn rb_s ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post := by
    intro rb_s hsc48 hstr_eq hf_s hx0_s hx2_s hx5_s hx8_s hx9_s hx19_s hx20_s
    let scSym := pl.symAddr "__malloc_size_classes"
    obtain ⟨u, hu_eq⟩ : ∃ u : Nat, Pure.sizeClassUnits g.sc = u := ⟨_, rfl⟩
    have hu_bnds : 1 ≤ u ∧ u ≤ 8192 := hu_eq ▸ free_sizeClassUnits_bounds hsc48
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
    refine Reaches.dupl_pers (Reaches.mono_pre
      (sepConj_mono_right ctx (sepConj_mono_left _ hdup)) ?_)
    rw [← sepConj_assoc (ptsToU16 _ _ _) (regsOwn rb_s),
        sepConj_comm (ptsToU16 _ _ _) (regsOwn rb_s),
        sepConj_assoc (regsOwn rb_s) (ptsToU16 _ _ _), haddr_sc]
    have hregs_s : regsOwn rb_s = regsOwn { etaRegs rb_s with x8 := BitVec.ofNat 64 g.sc } := by
      congr 1; rw [etaRegs_eq rb_s]; dsimp only [etaRegs]; rw [hx8_s]
    rw [hregs_s]; dsimp only [etaRegs]
    sym_steps 3 -- `0x310+0x314: adrp+add x3`; `0x318: ldrh w3`; `0x31c: ubfiz x3, x3, #4, #16`
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
    have hubfiz_eq :
        ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
          BitVec.ofNat 64 g.stride := by
      rw [hstr_eq, ← hu_eq]; exact free_ubfiz_sizeClassStride hsc48
    refine reaches_bind_regs_free fun rb1 hrb1 => ?_
    have hf1 : FreeFrame rb0 rb1 :=
      FreeFrame.of_simd_eq hf_s (by rw [hrb1]; exact hf_s.sp_eq)
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
    have hx3_1 : rb1.x3 = BitVec.ofNat 64 g.stride := by
      rw [hrb1]; dsimp only
      try rw [hubfm]; try simp only [↓reduceIte]
      exact hubfiz_eq
    refine Reaches.mono_pre
      (P' := ptsToU16 (scSym + ((BitVec.ofNat 64 g.sc).truncate 32).signExtend 64 <<< 1)
          .discarded (BitVec.ofNat 16 u) ∗
        (ctx ∗ regsOwn rb1 ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F))
      (by sep_frame)
      (Reaches.mono_pre (sepConj_elim_right _ _)
        (hcont_320 rb1 hf1 (by rw [hrb1, hx0_s]) (by rw [hrb1, hx2_s]) hx3_1
          (by rw [hrb1, hx5_s]) (by rw [hrb1, hx9_s]) (by rw [hrb1, hx19_s])
          (by rw [hrb1, hx20_s])))
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
    · omega
  have hregs0 : regsOwn rb = regsOwn {
      etaRegs rb with
      x0 := ptr, x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64,
      x4 := BitVec.ofNat 64 offset16, x5 := g.groupAddr,
      x7 := (flags.extractLsb' 0 8).zeroExtend 64, x8 := BitVec.ofNat 64 g.sc,
      x9 := BitVec.ofNat 64 g.lastIdx, x19 := g.metaAddr, x20 := BitVec.ofNat 64 idx } := by
    congr 1; rw [etaRegs_eq rb]; dsimp only [etaRegs]
    rw [hx0, hx2, hx4, hx5, hx7, hx8, hx9, hx19, hx20]
  rw [hregs0]; dsimp only [etaRegs]
  -- `+0x164: ldr x3, [x19, #0x20]; +0x168: tst x3, #0xfffffffffffff000; +0x16c: b.eq 0x310`:
  sym_steps 2
  rw [free_packMetaFlags_and_hi52 hmp_lt52]
  sym_branch hbeq_mp
  · -- `b.eq 0x310` TAKEN (`g.mapPages = 0`):
    have hmp0 : g.mapPages = 0 := by
      have hz : BitVec.ofNat 64 (g.mapPages * 4096) = 0#64 := by simpa using hbeq_mp
      have htn := congrArg BitVec.toNat hz
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
      omega
    have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
    have hstr_eq : g.stride = Pure.sizeClassStride g.sc :=
      Pure.groupStride_multi_slot hsc48 (Or.inr hmp0)
    refine reaches_bind_regs_free fun rb_s hrb_s => ?_
    have hf_s : FreeFrame rb0 rb_s :=
      FreeFrame.of_simd_eq hf (by rw [hrb_s]; exact hf.sp_eq)
        (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
        (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
    exact hstep_310 rb_s hsc48 hstr_eq hf_s
      (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
      (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
  · -- `b.eq 0x310` NOT taken (`0 < g.mapPages`):
    have hmp_pos : 0 < g.mapPages := by
      have hnz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by simpa using hbeq_mp
      exact Classical.byContradiction fun h0 => by
        have : g.mapPages = 0 := by omega
        rw [this] at hnz; exact hnz rfl
    have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    have hsxtw_w4 : ((BitVec.ofNat 64 offset16).truncate 32).signExtend 64 = BitVec.ofNat 64 offset16 := by
      have htr : (BitVec.ofNat 64 offset16).truncate 32 = BitVec.ofNat 32 offset16 := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
      have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
        have := hsf.offset16_le; rw [BitVec.msb_eq_false_iff_two_mul_lt]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
      have := hsf.offset16_le
      simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
    have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
      rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
    have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 =
        BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
    -- `0x170: and; 0x174: lsr; 0x178: sub; 0x17c: cmp x6, w4, sxtw; 0x180: b.hs 0x304`:
    sym_steps 4
    dsimp only [flags]
    rw [free_packMetaFlags_and_hi52 hmp_lt52]
    try simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte]
    rw [hlsr_mp, hsxtw_w4]
    sym_branch hbhs_mp
    rotate_left
    · exfalso
      have hnle : ¬(BitVec.ofNat 64 offset16 ≤ BitVec.ofNat 64 (g.mapPages * 256 - 1)) := by
        simpa using hbhs_mp
      apply hnle; apply BitVec.le_def.mpr
      have := hsf.offset16_le
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]; omega
    · -- `0x304: sub x3, x3, #0x10; 0x308: tst x7, #0x1f; 0x30c: b.eq 0x320`:
      sym_steps 2
      rw [hsub16_mp, free_packMetaFlags_lo8_and1f hsf.last_lt32]
      sym_branch hbeq_last0
      · -- `b.eq 0x320` TAKEN (`g.lastIdx = 0`, `0 < g.mapPages`):
        have hlast0 : g.lastIdx = 0 := by
          have hz : BitVec.ofNat 64 g.lastIdx = 0#64 := by simpa using hbeq_last0
          have htn := congrArg BitVec.toNat hz
          have := hsf.last_lt32
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn
          exact htn
        have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride; simp [hlast0, hmp_pos]
        refine reaches_bind_regs_free fun rb1 hrb1 => ?_
        have hf1 : FreeFrame rb0 rb1 :=
          FreeFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        exact hcont_320 rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1, hstr_mp])
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      · -- `b.eq 0x320` NOT taken (`0 < g.lastIdx` -> `0x310`):
        have hlast_pos : 0 < g.lastIdx := by
          have hnz : BitVec.ofNat 64 g.lastIdx ≠ 0#64 := by simpa using hbeq_last0
          exact Classical.byContradiction fun h0 => by
            have : g.lastIdx = 0 := by omega
            rw [this] at hnz; exact hnz rfl
        have hsc48 : g.sc < 48 := by
          rcases hsf.sc_cases with h | h
          · exact h
          · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).1; omega
        have hstr_eq : g.stride = Pure.sizeClassStride g.sc :=
          Pure.groupStride_multi_slot hsc48 (Or.inl (Nat.ne_of_gt hlast_pos))
        refine reaches_bind_regs_free fun rb_s hrb_s => ?_
        have hf_s : FreeFrame rb0 rb_s :=
          FreeFrame.of_simd_eq hf (by rw [hrb_s]; exact hf.sp_eq)
            (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
            (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
        exact hstep_310 rb_s hsc48 hstr_eq hf_s
          (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
          (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])

/-! ## 2. IB Slack Decode & Canary Verification (`+0x320 .. +0x200`) -/

/-- Steps `+0x320 .. +0x200` (via `+0x190 .. +0x1f0`): decodes `remSlack` and verifies
    `[p + req] == 0` and `[slotEnd] == 0` via `slotEndCanary_extract`. -/
theorem step_free_canaries_320_to_200 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId req off : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hf : FreeFrame rb0 rb)
    (hx0 : rb.x0 = ptr)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx
      (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + req))).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).stride)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).groupAddr)
    (hx9 : rb.x9 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).lastIdx)
    (hx19 : rb.x19 = (st.groups[gPos]'hgPos).metaAddr)
    (hx20 : rb.x20 = BitVec.ofNat 64 idx)
    (hcont_200 : ∀ rb' : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + req)
      FreeFrame rb0 rb' →
      rb'.x0 = ptr →
      rb'.x9 = BitVec.ofNat 64 g.lastIdx →
      rb'.x19 = g.metaAddr →
      rb'.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x200#64)
        (ctx ∗ regsOwn rb' ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x320#64)
      (ctx ∗ regsOwn rb ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post := by
  intro g remSlack
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  let maxReq := (g.stride - 4) - 16 * off
  have hfit := hsf.fit_stride
  have hmax_eq : maxReq = req + remSlack := by omega
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hstr_mod16 := hsf.stride_mod16
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  let slotAddr := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let pEnd := ptr + BitVec.ofNat 64 req
  let endOff := idx * g.stride + (g.stride - 4)
  have hslot_eq : slotAddr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride) := rfl
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_eq : slotEnd = slotAddr + BitVec.ofNat 64 (g.stride - 4) := by
    rw [hslotEnd_g, hslot_eq, BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hslotEnd_x5x3 : (g.groupAddr + 16#64) + BitVec.ofNat 64 endOff = slotEnd := by
    rw [hslotEnd_g, BitVec.add_assoc]; congr 1
    change 16#64 + BitVec.ofNat 64 (idx * g.stride + (g.stride - 4)) = _
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
    congr 1; omega
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    rw [hslotEnd_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hpEnd_add_rem : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [show pEnd = ptr + BitVec.ofNat 64 req from rfl, hptr,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
      hslotEnd_eq]; dsimp only [slotAddr, remSlack, g] at *; congr 2; omega
  -- Join point at `+0x1bc`:
  have hjoin_1bc : ∀ rb1 : MachineRegs,
      FreeFrame rb0 rb1 →
      rb1.x0 = ptr →
      rb1.x2 = BitVec.ofNat 64 remSlack →
      rb1.x3 = BitVec.ofNat 64 endOff →
      rb1.x4 = slotEnd →
      rb1.x5 = g.groupAddr + 16#64 →
      rb1.x9 = BitVec.ofNat 64 g.lastIdx →
      rb1.x19 = g.metaAddr →
      rb1.x20 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x1bc#64)
        (ctx ∗ regsOwn rb1 ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗ F) post := by
    intro rb1 hf1 hx0_1 hx2_1 hx3_1 hx4_1 hx5_1 hx9_1 hx19_1 hx20_1
    have hsub_max : slotEnd - ptr = BitVec.ofNat 64 maxReq := by
      rw [← hpEnd_add_rem]; dsimp only [pEnd]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← hmax_eq, add_sub_cancel_left64_free]
    have hsub_pEnd : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
      rw [← hpEnd_add_rem, BitVec.add_sub_cancel]
    have hregs1 : regsOwn rb1 = regsOwn {
        etaRegs rb1 with
        x0 := ptr, x2 := BitVec.ofNat 64 remSlack, x3 := BitVec.ofNat 64 endOff,
        x4 := slotEnd, x5 := g.groupAddr + 16#64, x9 := BitVec.ofNat 64 g.lastIdx,
        x19 := g.metaAddr, x20 := BitVec.ofNat 64 idx } := by
      congr 1; rw [etaRegs_eq rb1]; dsimp only [etaRegs]
      rw [hx0_1, hx2_1, hx3_1, hx4_1, hx5_1, hx9_1, hx19_1, hx20_1]
    rw [hregs1]; dsimp only [etaRegs]
    -- `1bc: sub x6, x4, x0; 1c0: cmp x6, x2; 1c4: b.hs 0x1d4`:
    sym_steps 2; rw [hsub_max]
    sym_branch hbhs_max
    rotate_left
    · exfalso
      have hnle : ¬(BitVec.ofNat 64 remSlack ≤ BitVec.ofNat 64 maxReq) := by simpa using hbhs_max
      apply hnle; apply BitVec.le_def.mpr
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 64)]; omega
    · -- `1d4: sub x4, x4, x2`:
      sym_step; rw [hsub_pEnd]
      obtain ⟨CanRest, hcan⟩ := slotEndCanary_extract (vg := vg) hinv hgPos hidx
      change (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) = (ptsTo slotEnd .full [0#8] ∗ CanRest) at hcan
      have hslotEnd_norm : g.groupAddr + BitVec.ofNat 64 (16 + endOff) = slotEnd := by
        rw [← hslotEnd_x5x3, BitVec.add_assoc]; congr 1
        change BitVec.ofNat 64 (16 + endOff) = BitVec.ofNat 64 16 + BitVec.ofNat 64 endOff
        exact @BitVec.ofNat_add 64 16 endOff
      have hslotEnd_bnd1 : slotEnd.toNat + 1 ≤ 2 ^ 64 := by omega
      have _hslotEnd_bnd1' : (g.groupAddr + BitVec.ofNat 64 (16 + endOff)).toNat + 1 ≤ 2 ^ 64 := by
        rw [hslotEnd_norm]; exact hslotEnd_bnd1
      have hcan_eq : ptsTo slotEnd .full [0#8] =
          ptsTo (g.groupAddr + BitVec.ofNat 64 (16 + endOff)) .full [0#8] := by
        rw [hslotEnd_norm]
      have hpEnd_bnd1 : pEnd.toNat + 1 ≤ 2 ^ 64 := by
        have hp_eq : pEnd = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off + req) := by
          dsimp only [pEnd, g] at hptr ⊢; rw [hptr]; unfold Pure.GroupDesc.slotAddr
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hp_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off + req < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off + req) < 2 ^ 64)]
        omega
      refine reaches_bind_regs_free fun rb_pre hrb_pre => ?_
      by_cases hr0 : remSlack = 0
      · have hpEnd_eq : pEnd = slotEnd := by
          have h := hpEnd_add_rem; rw [hr0] at h; simpa using h
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rb_pre ∗ activeSlotSuffixSep slotEnd slotEnd remSlack ∗
            (ptsTo pEnd .full [0#8] ∗ CanRest) ∗ F)
          (Entails.trans (show _ ⊢
            (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
              sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
            (ctx ∗ regsOwn rb_pre ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) by sep_frame)
            (by rw [hcan, hpEnd_eq]; sep_frame)) ?_
        rw [hrb_pre]
        sym_steps 2
        rw [hpEnd_eq, hcan_eq]
        sym_steps 2
        rw [← hcan_eq]
        refine reaches_bind_regs_free fun rb' hrb' => ?_
        have hf' : FreeFrame rb0 rb' :=
          FreeFrame.of_simd_eq hf1 (by rw [hrb']; exact hf1.sp_eq)
            (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
            (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        refine Reaches.mono_pre
          (Entails.trans
            (show _ ⊢ ctx ∗ regsOwn rb' ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗
              (ptsTo slotEnd .full [0#8] ∗ CanRest) ∗ F by rw [hpEnd_eq]; sep_frame)
            (by rw [← hcan]; dsimp only [g, pEnd, slotEnd, remSlack]; sep_frame))
          (hcont_200 rb' hf' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))
      · obtain ⟨SufRest, hsuf⟩ := activeSlotSuffixSep_first_byte_zero pEnd slotEnd
          (Nat.pos_of_ne_zero hr0) hpEnd_add_rem
        refine Reaches.mono_pre
          (P' := ctx ∗ regsOwn rb_pre ∗ (ptsTo pEnd .full [0#8] ∗ SufRest) ∗
            (ptsTo (g.groupAddr + BitVec.ofNat 64 (16 + endOff)) .full [0#8] ∗ CanRest) ∗ F)
          (Entails.trans (show _ ⊢
            (sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
              sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ∗
            (ctx ∗ regsOwn rb_pre ∗ activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) by sep_frame)
            (by rw [hcan, hsuf, hcan_eq]; sep_frame)) ?_
        rw [hrb_pre]
        sym_steps 4
        rw [← hcan_eq]
        refine reaches_bind_regs_free fun rb' hrb' => ?_
        have hf' : FreeFrame rb0 rb' :=
          FreeFrame.of_simd_eq hf1 (by rw [hrb']; exact hf1.sp_eq)
            (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
            (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        refine Reaches.mono_pre
          (Entails.trans
            (show _ ⊢ ctx ∗ regsOwn rb' ∗ (ptsTo pEnd .full [0#8] ∗ SufRest) ∗
              (ptsTo slotEnd .full [0#8] ∗ CanRest) ∗ F by sep_frame)
            (by rw [← hsuf, ← hcan]; dsimp only [g, pEnd, slotEnd, remSlack]; sep_frame))
          (hcont_200 rb' hf' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))
  -- Step `+0x320 .. +0x348`:
  have hand_idx : (BitVec.ofNat 64 idx &&& 0xff#64) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    change (idx % 2 ^ 64 &&& (2 ^ 8 - 1)) = idx % 2 ^ 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 8)]
  have hstr_sub4 : BitVec.ofNat 64 g.stride - 4#64 = BitVec.ofNat 64 (g.stride - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64)]; omega))]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64)]
  have hmadd_endOff :
      BitVec.ofNat 64 (g.stride - 4) + BitVec.ofNat 64 idx * BitVec.ofNat 64 g.stride =
        BitVec.ofNat 64 endOff := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, endOff,
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride + (g.stride - 4) < 2 ^ 64)]; omega
  have hregs0 : regsOwn rb = regsOwn {
      etaRegs rb with
      x0 := ptr, x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64,
      x3 := BitVec.ofNat 64 g.stride, x5 := g.groupAddr,
      x9 := BitVec.ofNat 64 g.lastIdx, x19 := g.metaAddr, x20 := BitVec.ofNat 64 idx } := by
    congr 1; rw [etaRegs_eq rb]; dsimp only [etaRegs]
    rw [hx0, hx2, hx3, hx5, hx9, hx19, hx20]
  rw [hregs0]; dsimp only [etaRegs]
  have hlsr5_x7 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) >>> 5)) =
        BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
    have hif : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    have h := ibHdrByte_lsr5_32_free (remSlack := remSlack) hidx_lt32
    rw [hif] at h; simpa using h
  sym_steps 8 -- `0x320 .. 0x33c` (leaving PC at `0x340: b.ls 0x1bc`)
  try simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte]
  rw [hand_idx, hstr_sub4, hmadd_endOff, hslotEnd_x5x3,
    ibHdrByte_ubfx5_3_free hidx_lt32, hlsr5_x7]
  sym_branch hbls_ib
  · -- `ibHdrByte ≤ 0x9f` (`remSlack ≤ 4`) -> jumps to `0x1bc`:
    have hrem_le4 : remSlack ≤ 4 := by
      have hle := BitVec.le_def.mp (show BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) ≤ 159#32 by simpa using hbls_ib)
      have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx_lt32
      have htag_le5 : Pure.ibHdrTag5 remSlack ≤ 5 := by
        unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
      simp [BitVec.zeroExtend, htn,
        Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32)] at hle
      exact Classical.byContradiction fun hgt4 => by
        have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
          unfold Pure.ibHdrTag5; simp [show remSlack ≠ 0 by omega, show ¬(remSlack ≤ 4) by omega]
        omega
    have htag_eq : Pure.ibHdrTag5 remSlack = remSlack := by
      unfold Pure.ibHdrTag5; split <;> (try split) <;> simp_all <;> omega
    refine reaches_bind_regs_free fun rb1 hrb1 => ?_
    have hf1 : FreeFrame rb0 rb1 :=
      FreeFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
    exact hjoin_1bc rb1 hf1 (by rw [hrb1]) (by rw [hrb1, htag_eq]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  · -- `ibHdrByte > 0x9f` (`5 ≤ remSlack`) -> `0x344: cmp w7, #5; 0x348: b.eq 0x190`:
    have hrem_ge5 : 5 ≤ remSlack := by
      have hnle : ¬(BitVec.zeroExtend 32 (Pure.ibHdrByte idx remSlack) ≤ 159#32) := by
        simpa using hbls_ib
      exact Classical.byContradiction fun hlt5 => by
        have htag_le4 : Pure.ibHdrTag5 remSlack ≤ 4 := by
          unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
        have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx_lt32
        apply hnle; apply BitVec.le_def.mpr
        simp [BitVec.zeroExtend, htn,
          Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32)]; omega
    have htag5 : Pure.ibHdrTag5 remSlack = 5 := by
      unfold Pure.ibHdrTag5; simp [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega]
    rw [htag5]
    sym_steps 2 -- `0x344: cmp w7, #5; 0x348: b.eq 0x190` (concrete `5 == 5` jumps to `0x190`!)
    obtain ⟨MidSuf, hsuf5⟩ := activeSlotSuffix_ge5_split_free pEnd slotEnd hrem_ge5
    have hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
      have hs4 : g.stride % 4 = 0 := by omega
      have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by rw [Nat.mul_mod, hs4, Nat.mul_zero]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hslotEnd_tn]
      omega
    have hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
    have hze32_rem : (BitVec.ofNat 32 remSlack).zeroExtend 64 = BitVec.ofNat 64 remSlack := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
    rw [hsuf5]
    -- `0x190: ldur w2, [x4, #-4]; 0x194: cmp x2, #4; 0x198: b.hi 0x1a8`:
    sym_steps 2; rw [hze32_rem]
    sym_branch hbhi4
    rotate_left
    · exfalso
      have hnlt : ¬(4#64 < BitVec.ofNat 64 remSlack) := by simpa using hbhi4
      apply hnlt; apply BitVec.lt_def.mpr
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
    · -- `0x1a8: ldurb w6, [x4, #-5]; 0x1ac: cbz w6, 0x1bc`:
      sym_steps 2
      refine reaches_bind_regs_free fun rb1 hrb1 => ?_
      have hf1 : FreeFrame rb0 rb1 :=
        FreeFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      refine Reaches.mono_pre (by rw [hsuf5]; sep_frame)
        (hjoin_1bc rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
          (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]))

end VerifiedLibraries.Mallocng
end
