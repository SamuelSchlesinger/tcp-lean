/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocEntryA

/-!
# `__libc_realloc` `get_stride` & Full Entry Unpack (`+0x00 .. +0x158`) (`ReallocEntry`)

Completes the non-null entry proof (`+0x00 .. +0x158`) for `libc_reallocAtom`:
1. `step_realloc_stride_11c_to_158`: computes `x3 = BitVec.ofNat 64 g.stride` (`get_stride(g)`) across
   `mapPages = 0`, single-slot `0 < mapPages ∧ lastIdx = 0`, and multi-slot `0 < mapPages ∧ lastIdx ≠ 0`.
2. `step_realloc_entry_to_158`: unpacks `MallocngBlock` + `MallocngHeap`, resolves the live
   `.userAlloc` slot via `ghostNatMap_lookup` + `Pure.lookupUserAlloc`, and composes
   `+0x00 .. +0x3c .. +0xa8 .. +0x11c .. +0x158`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

private theorem stepPull {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ A ∗ B ∗ R2 :=
  Entails.trans h1 (sepConj_mono_right A h2)

/-- Steps `+0x11c .. +0x158`: computes `x3 = BitVec.ofNat 64 g.stride` (`get_stride(g)`). -/
theorem step_realloc_stride_11c_to_158 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId oldReq newReq off k : Nat} {ptr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hf : ReallocFrame rb0 rb)
    (hx0 : rb.x0 = (st.groups[gPos]'hgPos).groupAddr)
    (hx2 : rb.x2 = (Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + oldReq))).zeroExtend 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (idx * ((st.groups[gPos]'hgPos).stride / 16) + off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 8).zeroExtend 64)
    (hx6 : rb.x6 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).sc)
    (hx7 : rb.x7 = ((Pure.packMetaFlags (st.groups[gPos]'hgPos).lastIdx
      (st.groups[gPos]'hgPos).freeable (st.groups[gPos]'hgPos).sc
      (st.groups[gPos]'hgPos).mapPages).extractLsb' 0 16).zeroExtend 64)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hx22 : rb.x22 = (st.groups[gPos]'hgPos).metaAddr)
    (hcont : ∀ rb4 : MachineRegs,
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      ReallocFrame rb0 rb4 →
      rb4.x0 = g.groupAddr →
      rb4.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb4.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb4.x3 = BitVec.ofNat 64 g.stride →
      rb4.x4 = BitVec.ofNat 64 idx →
      rb4.x6 = BitVec.ofNat 64 g.sc →
      rb4.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb4.x19 = ptr → rb4.x21 = BitVec.ofNat 64 newReq → rb4.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
        (ctx ∗ regsOwn rb4 ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) post) :
    let g := st.groups[gPos]'hgPos
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x11c#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F) post := by
  intro g
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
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
  -- Shared `+0x148 .. +0x158` helper when `g.sc < 48` and `g.stride = Pure.sizeClassStride g.sc`:
  have hstep_148 : ∀ rb_s : MachineRegs,
      g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
      ReallocFrame rb0 rb_s →
      rb_s.x0 = g.groupAddr → rb_s.x1 = flags →
      rb_s.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb_s.x4 = BitVec.ofNat 64 idx → rb_s.x6 = BitVec.ofNat 64 g.sc →
      rb_s.x7 = (flags.extractLsb' 0 16).zeroExtend 64 →
      rb_s.x19 = ptr → rb_s.x21 = BitVec.ofNat 64 newReq → rb_s.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x148#64)
        (ctx ∗ regsOwn rb_s ∗ ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F) post := by
    intro rb_s hsc48 hstr_eq hf_s hx0_s hx1_s hx2_s hx4_s hx6_s hx7_s hx19_s hx21_s hx22_s
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : ctx ⊢ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
    refine Reaches.dupl_pers (Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_s ∗
        ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) ∗
        (ptsToU64 (g.metaAddr + 32#64) .full flags ∗ F))
      (Entails.trans (sepConj_mono_left _ hro_u) (Entails.of_eq (by ac_rfl))) ?_)
    have hregs_s : regsOwn rb_s = regsOwn { rb_s with x6 := BitVec.ofNat 64 g.sc } := by
      apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_s, hx6_s]
    rw [hregs_s, ← realloc_sxtw32_lsl1_ofNat hsc48]
    sym_steps 3 -- `0x148+0x14c: adrp+add x3; 0x150: ldrh w20; 0x154: ubfiz x3, x20, #4, #16`
    have hubfiz_eq :
        ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
          BitVec.ofNat 64 g.stride := by
      have hstr16 : g.stride = 16 * u := by
        rw [hstr_eq]; unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
      have hu_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
      rw [hu_ze, hstr16]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_and,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hmask16 : Nat.shiftLeft 1 16 - 1 = 2 ^ 16 - 1 := rfl
      rw [hmask16, Nat.mod_eq_of_lt (by decide : 2 ^ 16 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu_lt16,
        Nat.shiftLeft_eq, Nat.mul_comm _ 16]
    refine reaches_bind_regs_realloc fun rb4 hrb4 => ?_
    have hf4 : ReallocFrame rb0 rb4 :=
      ReallocFrame.of_simd_eq hf_s (by rw [hrb4]; exact hf_s.sp_eq)
        (by rw [hrb4]; exact hf_s.x27_eq) (by rw [hrb4]; exact hf_s.x28_eq) (by rw [hrb4])
    have hx3_4 : rb4.x3 = BitVec.ofNat 64 g.stride := by
      rw [hrb4]
      change ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) = _
      exact hubfiz_eq
    refine Reaches.mono_pre (by sep_frame)
      (hcont rb4 hf4 (by rw [hrb4, hx0_s]) (by rw [hrb4, hx1_s]) (by rw [hrb4, hx2_s])
        hx3_4 (by rw [hrb4, hx4_s]) (by rw [hrb4]) (by rw [hrb4, hx7_s])
        (by rw [hrb4, hx19_s]) (by rw [hrb4, hx21_s]) (by rw [hrb4, hx22_s]))
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
    · omega
  have hregs0 : regsOwn rb = regsOwn {
      rb with
      x0 := g.groupAddr, x2 := (Pure.ibHdrByte idx remSlack).zeroExtend 64,
      x3 := BitVec.ofNat 64 offset16, x4 := BitVec.ofNat 64 idx,
      x5 := (flags.extractLsb' 0 8).zeroExtend 64, x6 := BitVec.ofNat 64 g.sc,
      x7 := (flags.extractLsb' 0 16).zeroExtend 64,
      x19 := ptr, x21 := BitVec.ofNat 64 newReq, x22 := g.metaAddr } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx3, hx4, hx5, hx6, hx7, hx19, hx21, hx22]
  rw [hregs0]
  -- `+0x11c: ldr x1, [x22, #0x20]; +0x120: tst x1, #0xfffffffffffff000; +0x124: b.eq 0x148`:
  sym_steps 3
  rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
  sym_branch hbeq_mp
  · -- `b.eq 0x148` TAKEN (`g.mapPages = 0`):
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
    refine reaches_bind_regs_realloc fun rb_s hrb_s => ?_
    have hf_s : ReallocFrame rb0 rb_s :=
      ReallocFrame.of_simd_eq hf (by rw [hrb_s]; exact hf.sp_eq)
        (by rw [hrb_s]; exact hf.x27_eq) (by rw [hrb_s]; exact hf.x28_eq) (by rw [hrb_s])
    exact hstep_148 rb_s hsc48 hstr_eq hf_s
      (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
      (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
  · -- `b.eq 0x148` NOT taken (`0 < g.mapPages`):
    have hmp_pos : 0 < g.mapPages := by
      have hnz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by simpa using hbeq_mp
      exact Classical.byContradiction fun h0 => by
        have : g.mapPages = 0 := by omega
        rw [this] at hnz; exact hnz rfl
    have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    have hsxtw_w3 : ((BitVec.ofNat 64 offset16).truncate 32).signExtend 64 = BitVec.ofNat 64 offset16 := by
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
    have hubfm_mp :
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then BitVec.ofNat 64 (g.mapPages * 4096) >>> 4
         else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
           (BitVec.ofNat 64 (g.mapPages * 4096)).sshiftRight 4
         else BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
        BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 := rfl
    sym_steps 5 -- `0x128, 0x12c, 0x130, 0x134, 0x138`
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hubfm_mp, hlsr_mp, hsxtw_w3]
    sym_branch hblo_mp
    · exfalso
      have hlt : BitVec.ofNat 64 (g.mapPages * 256 - 1) < BitVec.ofNat 64 offset16 := by
        simpa using hblo_mp
      rw [BitVec.lt_def] at hlt
      have := hsf.offset16_le
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)] at hlt
      omega
    sym_steps 3 -- `0x13c: sub x3, x20, #0x10; 0x140: tst x5, #0x1f; 0x144: b.eq 0x158`
    rw [hsub16_mp, realloc_packMetaFlags_lo8_and1f hsf.last_lt32]
    sym_branch hbeq_last0
    · -- `b.eq 0x158` TAKEN (`g.lastIdx = 0`, `0 < g.mapPages` -> `g.stride = g.mapPages * 4096 - 16`):
      have hlast0 : g.lastIdx = 0 := by
        have hz : BitVec.ofNat 64 g.lastIdx = 0#64 := by simpa using hbeq_last0
        have htn := congrArg BitVec.toNat hz
        have := hsf.last_lt32
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn
        exact htn
      have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride
        simp [hlast0, hmp_pos]
      refine reaches_bind_regs_realloc fun rb4 hrb4 => ?_
      have hf4 : ReallocFrame rb0 rb4 :=
        ReallocFrame.of_simd_eq hf (by rw [hrb4]; exact hf.sp_eq)
          (by rw [hrb4]; exact hf.x27_eq) (by rw [hrb4]; exact hf.x28_eq) (by rw [hrb4])
      exact hcont rb4 hf4 (by rw [hrb4]) (by rw [hrb4]) (by rw [hrb4])
        (by rw [hrb4, hstr_mp]) (by rw [hrb4]) (by rw [hrb4]) (by rw [hrb4])
        (by rw [hrb4]) (by rw [hrb4]) (by rw [hrb4])
    · -- `b.eq 0x158` NOT taken (`g.lastIdx ≠ 0` -> `g.sc < 48`):
      have hlast_nz : g.lastIdx ≠ 0 := by
        have hnz : BitVec.ofNat 64 g.lastIdx ≠ 0#64 := by simpa using hbeq_last0
        exact fun h0 => by rw [h0] at hnz; exact hnz rfl
      have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · exfalso; exact hlast_nz (hgw.2.2.2.2.2.2.2.2.2.1 h).1
      have hstr_eq : g.stride = Pure.sizeClassStride g.sc :=
        Pure.groupStride_multi_slot hsc48 (Or.inl hlast_nz)
      refine reaches_bind_regs_realloc fun rb_s hrb_s => ?_
      have hf_s : ReallocFrame rb0 rb_s :=
        ReallocFrame.of_simd_eq hf (by rw [hrb_s]; exact hf.sp_eq)
          (by rw [hrb_s]; exact hf.x27_eq) (by rw [hrb_s]; exact hf.x28_eq) (by rw [hrb_s])
      exact hstep_148 rb_s hsc48 hstr_eq hf_s
        (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])
        (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s])

/-- Full `+0x00 .. +0x158` entry theorem (`vg`-parametric): unpacks `MallocngBlock` +
    `MallocngHeapPAt vg`, resolves the live `.userAlloc` slot via `ghostNatMap_lookup` +
    `Pure.lookupUserAlloc`, and steps to `+0x158`. -/
theorem step_realloc_entry_to_158_p_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 : MachineRegs}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = ptr) (hx1 : rb0.x1.toNat = newReq)
    (hptr_nz : ptr ≠ 0#64) (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont_158 : ∀ (st : Pure.MallocngState) (physExtra slotsExtra : Nat)
      (retiredIds : List Nat) (allocId : Nat) (info : Pure.BlockInfo)
      (gPos idx : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat) (rb4 : MachineRegs),
      let sp' := rb0.sp - 0x50#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg →
      P st physAvail physExtra slotsAvail slotsExtra →
      st.allocTable allocId = some (Pure.encodeBlockInfo info) →
      g.slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) →
      ptr.toNat % 16 = 0 →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      info.ptr = ptr →
      info.reqSize = oldReq →
      ReallocFrame rb0 rb4 →
      rb4.x0 = g.groupAddr →
      rb4.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb4.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb4.x3 = BitVec.ofNat 64 g.stride →
      rb4.x4 = BitVec.ofNat 64 idx →
      rb4.x6 = BitVec.ofNat 64 g.sc →
      rb4.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb4.x19 = ptr → rb4.x21 = BitVec.ofNat 64 newReq → rb4.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
        (ctx ∗ regsOwn rb4 ∗ reallocStackFullSep rb0 sp' ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        MallocngHeapPAt vg P γ pl physAvail slotsAvail) post := by
  simp only [MallocngBlock, sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro allocId
  apply Reaches.exists_left; intro info
  simp only [MallocngHeapPAt, sepExists_sepConj_right]
  apply Reaches.exists_left; intro st
  apply Reaches.exists_left; intro physExtra
  apply Reaches.exists_left; intro slotsExtra
  apply Reaches.exists_left; intro retiredIds
  apply Reaches.assert_pure
    (φ := (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + oldReq ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧ info.reqSize = oldReq) ∧
      (Pure.MallocngStateInv st ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physAvail + physExtra ≤ maxHeapPhysInit vg ∧
        P st physAvail physExtra slotsAvail slotsExtra))
    (by sep_frame)
  rintro ⟨⟨_, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩, ⟨hinv, hcap, hP⟩⟩
  apply Reaches.assert_pure (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (transR_ent (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
      (pullR_ent (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)))
  intro htbl
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off := by
    rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + oldReq)
  let offset16 := idx * (g.stride / 16) + off
  -- Decompose `sepList (groupSepAt vg) st.groups` & `slotSep`:
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + oldReq) = ptr + BitVec.ofNat 64 oldReq := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + oldReq)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
  -- Extract `ma` for `g.metaAddr`:
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  -- Step `+0x00 .. +0x3c`:
  refine step_realloc_prologue_00_to_3c hcode hsp0 hsp_bound hx0 hx1 hptr_nz hptr_al hnew_lo hnew_hi
    fun rb1 hf1 hx19_1 hx21_1 => ?_
  -- Expose `groupHdrOnlySep g` (`ptsToU64 g.groupAddr .full g.metaAddr`) and `groupMetaOnlySep g`:
  have hhdr_split : ∃ HdrRest : SepProp,
      groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) :=
    ⟨_, rfl⟩
  obtain ⟨HdrRest, hhdr_eq⟩ := hhdr_split
  unfold groupMetaOnlySep
  rw [hhdr_eq]
  -- Step `+0x3c .. +0xa8`:
  refine Reaches.mono_pre
    (stepPull (by sep_frame; exact Entails.rfl)
      (stepPull (by sep_frame; exact Entails.rfl)
        (stepPull (by sep_frame; exact Entails.rfl)
          (stepPull (by sep_frame; exact Entails.rfl)
            (by sep_frame; exact Entails.rfl)))))
    (step_realloc_ibHdr_3c_to_a8 hcode hinv hgPos hidx hsl hptr hptr_al hf1 hx19_1 hx21_1
      fun rb2 hf2 hx0_2 hx2_2 hx3_2 hx4_2 hx19_2 hx21_2 hx22_2 => ?_)
  -- Expose `ptsToU64 (ctxAddr) .full st.secret` and `ptsToU64 ma.base .full st.secret`:
  have hctx_split : ∃ CtxRest : SepProp,
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) :=
    ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ := hctx_split
  have hma_split : ∃ MaRest : SepProp,
      sepList (metaAreaSep st.secret) st.metaAreas =
        (ptsToU64 ma.base .full st.secret ∗ MaRest) := by
    refine ⟨((if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8 else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
        ptsToU32 (ma.base + 16#64) .full 101#32 ∗ ptsToUninit (ma.base + 20#64) 4 ∗
        ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots))
          (40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
        ptsToUninit (ma.base + 4064#64) 32 ∗
        (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)) ∗
      sepList (metaAreaSep st.secret) (st.metaAreas.take maIdx ++ st.metaAreas.drop (maIdx + 1)), ?_⟩
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
    unfold metaAreaSep; sep_perm
  obtain ⟨MaRest, hma_eq_sep⟩ := hma_split
  rw [hctx_eq, hma_eq_sep]
  -- Step `+0xa8 .. +0x11c`:
  refine Reaches.mono_pre
    (stepPull (by sep_frame; exact Entails.rfl)
      (stepPull (by sep_frame; exact Entails.rfl)
        (stepPull (by sep_frame; exact Entails.rfl)
          (stepPull (by sep_frame; exact Entails.rfl)
            (stepPull (by sep_frame; exact Entails.rfl)
              (stepPull (by sep_frame; exact Entails.rfl)
                (by sep_frame; exact Entails.rfl)))))))
    (step_realloc_metaCheck_a8_to_11c hpl hcode hsc_ro hinv hgPos hidx hsl
      hma_mem hk_lt hmeta_eq hf2 hx0_2 hx2_2 hx3_2 hx4_2 hx19_2 hx21_2 hx22_2
      fun rb3 hf3 hx0_3 hx2_3 hx3_3 hx4_3 hx5_3 hx6_3 hx7_3 hx19_3 hx21_3 hx22_3 => ?_)
  -- Step `+0x11c .. +0x158`:
  refine Reaches.mono_pre
    (stepPull (by sep_frame; exact Entails.rfl)
      (stepPull (by sep_frame; exact Entails.rfl)
        (by sep_frame; exact Entails.rfl)))
    (step_realloc_stride_11c_to_158 hpl hcode hsc_ro hinv hgPos hidx hsl
      hma_mem hk_lt hmeta_eq hf3 hx0_3 hx2_3 hx3_3 hx4_3 hx5_3 hx6_3 hx7_3 hx19_3 hx21_3 hx22_3
      fun rb4 hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4 => ?_)
  -- Reassemble `mallocCtxSep`, `sepList metaAreaSep`, `groupHdrOnlySep`, and `groupMetaOnlySep`:
  refine Reaches.mono_pre ?_
    (hcont_158 st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap hP htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
      hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4)
  dsimp only [g, remSlack, offset16] at hhdr_eq ⊢
  unfold groupMetaOnlySep
  rw [hhdr_eq, hctx_eq, hma_eq_sep]
  sep_frame

theorem step_realloc_entry_to_158_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 : MachineRegs}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = ptr) (hx1 : rb0.x1.toNat = newReq)
    (hptr_nz : ptr ≠ 0#64) (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont_158 : ∀ (st : Pure.MallocngState) (physExtra slotsExtra : Nat)
      (retiredIds : List Nat) (allocId : Nat) (info : Pure.BlockInfo)
      (gPos idx : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat) (rb4 : MachineRegs),
      let sp' := rb0.sp - 0x50#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg →
      st.allocTable allocId = some (Pure.encodeBlockInfo info) →
      g.slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) →
      ptr.toNat % 16 = 0 →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      info.ptr = ptr →
      info.reqSize = oldReq →
      ReallocFrame rb0 rb4 →
      rb4.x0 = g.groupAddr →
      rb4.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb4.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb4.x3 = BitVec.ofNat 64 g.stride →
      rb4.x4 = BitVec.ofNat 64 idx →
      rb4.x6 = BitVec.ofNat 64 g.sc →
      rb4.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb4.x19 = ptr → rb4.x21 = BitVec.ofNat 64 newReq → rb4.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
        (ctx ∗ regsOwn rb4 ∗ reallocStackFullSep rb0 sp' ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        MallocngHeapAt vg γ pl physAvail slotsAvail) post := by
  rw [← MallocngHeapPAt_true_eq]
  exact step_realloc_entry_to_158_p_at hpl hcode hsc_ro hsp0 hsp_bound hx0 hx1 hptr_nz hnew_lo hnew_hi
    fun st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap _hP => hcont_158 st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap

theorem step_realloc_entry_to_158_p {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 : MachineRegs}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = ptr) (hx1 : rb0.x1.toNat = newReq)
    (hptr_nz : ptr ≠ 0#64) (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont_158 : ∀ (st : Pure.MallocngState) (physExtra slotsExtra : Nat)
      (retiredIds : List Nat) (allocId : Nat) (info : Pure.BlockInfo)
      (gPos idx : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat) (rb4 : MachineRegs),
      let sp' := rb0.sp - 0x50#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT →
      P st physAvail physExtra slotsAvail slotsExtra →
      g.slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) →
      ptr.toNat % 16 = 0 →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      info.ptr = ptr →
      info.reqSize = oldReq →
      ReallocFrame rb0 rb4 →
      rb4.x0 = g.groupAddr →
      rb4.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb4.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb4.x3 = BitVec.ofNat 64 g.stride →
      rb4.x4 = BitVec.ofNat 64 idx →
      rb4.x6 = BitVec.ofNat 64 g.sc →
      rb4.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb4.x19 = ptr → rb4.x21 = BitVec.ofNat 64 newReq → rb4.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
        (ctx ∗ regsOwn rb4 ∗ reallocStackFullSep rb0 sp' ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
          sepList groupSep (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        MallocngHeapP P γ pl physAvail slotsAvail) post := by
  rw [← MallocngHeapPAt_gib64]
  exact step_realloc_entry_to_158_p_at (vg := .gib64) hpl hcode hsc_ro hsp0 hsp_bound
    hx0 hx1 hptr_nz hnew_lo hnew_hi
    fun st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap hP _htbl hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
      hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4 => by
      simpa only [groupSepAt_gib64, vaSlotsAt_gib64] using
        hcont_158 st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
          hinv hcap hP hsl hptr hptr_al hptr_64 hinfo_ptr hinfo_req
          hf4 hx0_4 hx1_4 hx2_4 hx3_4 hx4_4 hx6_4 hx7_4 hx19_4 hx21_4 hx22_4

theorem step_realloc_entry_to_158 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 : MachineRegs}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {oldReq newReq physAvail slotsAvail : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = ptr) (hx1 : rb0.x1.toNat = newReq)
    (hptr_nz : ptr ≠ 0#64) (hnew_lo : 1 ≤ newReq) (hnew_hi : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hcont_158 : ∀ (st : Pure.MallocngState) (physExtra slotsExtra : Nat)
      (retiredIds : List Nat) (allocId : Nat) (info : Pure.BlockInfo)
      (gPos idx : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat) (rb4 : MachineRegs),
      let sp' := rb0.sp - 0x50#64
      let g := st.groups[gPos]'hgPos
      let remSlack := (g.stride - 4) - (16 * off + oldReq)
      let offset16 := idx * (g.stride / 16) + off
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT →
      g.slots[idx]'hidx = .userAlloc allocId oldReq off →
      ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) →
      ptr.toNat % 16 = 0 →
      ptr.toNat + oldReq ≤ 2 ^ 64 →
      info.ptr = ptr →
      info.reqSize = oldReq →
      ReallocFrame rb0 rb4 →
      rb4.x0 = g.groupAddr →
      rb4.x1 = Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages →
      rb4.x2 = (Pure.ibHdrByte idx remSlack).zeroExtend 64 →
      rb4.x3 = BitVec.ofNat 64 g.stride →
      rb4.x4 = BitVec.ofNat 64 idx →
      rb4.x6 = BitVec.ofNat 64 g.sc →
      rb4.x7 = ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16).zeroExtend 64 →
      rb4.x19 = ptr → rb4.x21 = BitVec.ofNat 64 newReq → rb4.x22 = g.metaAddr →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x158#64)
        (ctx ∗ regsOwn rb4 ∗ reallocStackFullSep rb0 sp' ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) st.metaAreas ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 oldReq) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSep g ∗
          sepList groupSep (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra)) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 4960 ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        MallocngBlock γ ptr oldReq ∗
        MallocngHeap γ pl physAvail slotsAvail) post := by
  rw [← MallocngHeapP_true_eq]
  exact step_realloc_entry_to_158_p hpl hcode hsc_ro hsp0 hsp_bound hx0 hx1 hptr_nz hnew_lo hnew_hi
    fun st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap _hP => hcont_158 st physExtra slotsExtra retiredIds allocId info gPos idx hgPos hidx off rb4
      hinv hcap

end VerifiedLibraries.Mallocng

end
