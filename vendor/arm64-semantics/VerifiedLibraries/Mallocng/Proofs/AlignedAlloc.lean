/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase

/-!
# Top-Level Verification of `aligned_alloc` & `posix_memalign` (`VerifiedLibraries.Mallocng.Proofs.AlignedAlloc`)

Proves meta/stride validation (`+0x104 .. +0x1b4`), idempotent tail-slack/IB-header rewrite and
epilogue (`+0x1b4 .. +0xa8`), and closed open-state, `MallocngHeapPAt vg` (`P → Q`),
`MallocngHeapAt vg`, and `.gib64` `@[fn_spec]` contracts for `aligned_alloc` and `posix_memalign`.
-/

set_option autoImplicit false
@[expose] public section

namespace VerifiedLibraries.Mallocng
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem stepPullAA {A B P R1 R2 : SepProp}
    (h1 : P ⊢ A ∗ R1) (h2 : R1 ⊢ B ∗ R2) : P ⊢ A ∗ B ∗ R2 :=
  Entails.trans h1 (sepConj_mono_right A h2)

abbrev aaMetaRestSep (pl : LinkPlacement) (st : Pure.MallocngState)
    (ma : Pure.MetaAreaDesc) (g : Pure.GroupDesc) (F : SepProp) : SepProp :=
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
  ptsToU64 ma.base .full st.secret ∗ F

/-! ## 1. `get_meta(p)` Validation & `get_stride(g)` (`+0x104 .. +0x1b4`) -/

/-- Steps `+0x104 .. +0x1b4`: validates `idx ≤ lastIdx`, `availMask`, `freedMask`, `secret`, and `sc`,
    then computes `x4 = BitVec.ofNat 64 g.stride`. -/
theorem step_aligned_alloc_meta_104_to_1b4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (hpl : MallocngPlacement pl)
    {rb0 rb : MachineRegs} {st : Pure.MallocngState} {ma : Pure.MetaAreaDesc}
    {gPos idx allocId req off k : Nat} {ptr : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hma_mem : ma ∈ st.metaAreas) (hk_lt : k < ma.carvedSlots)
    (hmeta_eq : (st.groups[gPos]'hgPos).metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k))
    (hf : AlignedAllocFrame rb0 rb) (hx0 : rb.x0 = ptr)
    (hx1 : rb.x1 = (st.groups[gPos]'hgPos).metaAddr) (hx2 : rb.x2 = BitVec.ofNat 64 idx)
    (hx4 : rb.x4 = BitVec.ofNat 64 (idx * ((st.groups[gPos]'hgPos).stride / 16) + off))
    (hx6 : rb.x6 = (st.groups[gPos]'hgPos).groupAddr)
    (hx19 : rb.x19 = 16#64) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hcont : ∀ rb3 : MachineRegs, let g := st.groups[gPos]'hgPos
      AlignedAllocFrame rb0 rb3 → rb3.x0 = ptr → rb3.x2 = BitVec.ofNat 64 idx →
      rb3.x4 = BitVec.ofNat 64 g.stride → rb3.x6 = g.groupAddr →
      rb3.x19 = 16#64 → rb3.x20 = BitVec.ofNat 64 req →
      Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x1b4#64)
        (ctx ∗ regsOwn rb3 ∗ aaMetaRestSep pl st ma g F) post) :
    let g := st.groups[gPos]'hgPos
    Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x104#64)
      (ctx ∗ regsOwn rb ∗ aaMetaRestSep pl st ma g F) post := by
  intro g
  let offset16 := idx * (g.stride / 16) + off
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt hidx_le_last hlast_lt32
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hma_bnd8 : ma.base.toNat + 8 ≤ 2 ^ 64 := by omega
  have hma_al8 : ma.base.toNat % 8 = 0 := by omega
  have hctx_al8 : (pl.symAddr "__malloc_context").toNat % 8 = 0 := by
    rw [hpl.sym_malloc_context]; exact hpl.ctx_align
  have hctx_bnd8 : (pl.symAddr "__malloc_context").toNat + 8 ≤ 2 ^ 64 := by
    have := hpl.ctx_bound; have : USER_VA_LIMIT < 2 ^ 64 := by decide
    rw [hpl.sym_malloc_context]; omega
  have hm_tn : ∀ d : Nat, d ≤ 32 → (g.metaAddr + BitVec.ofNat 64 d).toNat = ma.base.toNat + (24 + d + 40 * k) := by
    intro d hd
    have heq : g.metaAddr + BitVec.ofNat 64 d = ma.base + BitVec.ofNat 64 (24 + d + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [heq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + d + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + d + 40 * k) < 2 ^ 64)]
  have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 := by have := hm_tn 24 (by decide); omega
  have hm24_bnd : (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by have := hm_tn 24 (by decide); omega
  have hm28_al : (g.metaAddr + 28#64).toNat % 4 = 0 := by have := hm_tn 28 (by decide); omega
  have hm28_bnd : (g.metaAddr + 28#64).toNat + 4 ≤ 2 ^ 64 := by have := hm_tn 28 (by decide); omega
  have hm32_al8 : (g.metaAddr + 32#64).toNat % 8 = 0 := by have := hm_tn 32 (by decide); omega
  have hm32_bnd8 : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by have := hm_tn 32 (by decide); omega
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 := by omega
  have hm32_bnd2 : (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by omega
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  have hjoin_178 : ∀ rb_m : MachineRegs, AlignedAllocFrame rb0 rb_m →
      rb_m.x0 = ptr → rb_m.x1 = g.metaAddr → rb_m.x2 = BitVec.ofNat 64 idx →
      rb_m.x4 = BitVec.ofNat 64 offset16 → rb_m.x5 = BitVec.ofNat 64 g.sc →
      rb_m.x6 = g.groupAddr → rb_m.x7 = (flags.extractLsb' 0 8).zeroExtend 64 →
      rb_m.x19 = 16#64 → rb_m.x20 = BitVec.ofNat 64 req →
      Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x178#64)
        (ctx ∗ regsOwn rb_m ∗ aaMetaRestSep pl st ma g F) post := by
    intro rb_m hf_m hx0_m hx1_m hx2_m hx4_m hx5_m hx6_m hx7_m hx19_m hx20_m
    have hstep_1a4 : ∀ rb_s : MachineRegs, g.sc < 48 → g.stride = Pure.sizeClassStride g.sc →
        AlignedAllocFrame rb0 rb_s → rb_s.x0 = ptr → rb_s.x2 = BitVec.ofNat 64 idx →
        rb_s.x5 = BitVec.ofNat 64 g.sc → rb_s.x6 = g.groupAddr →
        rb_s.x19 = 16#64 → rb_s.x20 = BitVec.ofNat 64 req →
        Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x1a4#64)
          (ctx ∗ regsOwn rb_s ∗ aaMetaRestSep pl st ma g F) post := by
      intro rb_s hsc48 hstr_eq hf_s hx0_s hx2_s hx5_s hx6_s hx19_s hx20_s
      let u := Pure.sizeClassUnits g.sc
      have hu_lt16 : u < 65536 := by
        have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
      have hro_u : ctx ⊢ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) := by
        rw [hpl.sym_size_classes]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
      refine Reaches.dupl_pers (Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb_s ∗ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) ∗ aaMetaRestSep pl st ma g F)
        (Entails.trans (sepConj_mono_left _ hro_u) (Entails.of_eq (by ac_rfl))) ?_)
      have hregs_s : regsOwn rb_s = regsOwn { rb_s with x5 := BitVec.ofNat 64 g.sc } := by
        apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_s, hx5_s]
      rw [hregs_s, ← realloc_sxtw32_lsl1_ofNat hsc48]; sym_steps 3
      have hubfiz_eq :
          ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
            BitVec.ofNat 64 g.stride := by
        have hstr16 : g.stride = 16 * u := by
          rw [hstr_eq]; unfold Pure.sizeClassStride Pure.UNIT; rw [Nat.mul_comm]
        have hu_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
        rw [hu_ze, hstr16]; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        rw [show Nat.shiftLeft 1 16 - 1 = 2 ^ 16 - 1 from rfl,
          Nat.mod_eq_of_lt (by decide : 2 ^ 16 - 1 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu_lt16, Nat.shiftLeft_eq, Nat.mul_comm _ 16]
      refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
      have hx4_3 : rb3.x4 = BitVec.ofNat 64 g.stride := by
        rw [hrb3]; exact hubfiz_eq
      exact Reaches.mono_pre (by dsimp only [aaMetaRestSep]; sep_frame) (hcont rb3
        (AlignedAllocFrame.step hf_s (by rw [hrb3]; exact hf_s.sp_eq) (by rw [hrb3]) (by rw [hrb3]))
        (by rw [hrb3, hx0_s]) (by rw [hrb3, hx2_s]) hx4_3
        (by rw [hrb3, hx6_s]) (by rw [hrb3, hx19_s]) (by rw [hrb3, hx20_s]))
    have hmp_lt52 : g.mapPages < 2 ^ 52 := by
      by_cases hmp : 0 < g.mapPages
      · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
      · omega
    have hregs_m : regsOwn rb_m = regsOwn { rb_m with
        x0 := ptr, x1 := g.metaAddr, x2 := BitVec.ofNat 64 idx,
        x4 := BitVec.ofNat 64 offset16, x5 := BitVec.ofNat 64 g.sc, x6 := g.groupAddr,
        x7 := (flags.extractLsb' 0 8).zeroExtend 64, x19 := 16#64, x20 := BitVec.ofNat 64 req } := by
      apply congrArg regsOwn
      rw [AtomSep.MachineRegs.eta_eq rb_m, hx0_m, hx1_m, hx2_m, hx4_m, hx5_m, hx6_m, hx7_m, hx19_m, hx20_m]
    dsimp only [aaMetaRestSep]; rw [hregs_m]; sym_steps 3
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
    sym_branch hbeq_mp
    · have hmp0 : g.mapPages = 0 := by
        have htn := congrArg BitVec.toNat (show BitVec.ofNat 64 (g.mapPages * 4096) = 0#64 by simpa using hbeq_mp)
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn; omega
      have hsc48 : g.sc < 48 := by
        rcases hsf.sc_cases with h | h
        · exact h
        · have := (hgw.2.2.2.2.2.2.2.2.2.1 h).2.1; omega
      refine reaches_bind_regs_realloc fun rb_s hrb_s => ?_
      exact Reaches.mono_pre (by dsimp only [aaMetaRestSep, ptsToU64]; sep_frame)
        (hstep_1a4 rb_s hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inr hmp0))
          (AlignedAllocFrame.step hf_m (by rw [hrb_s]; exact hf_m.sp_eq) (by rw [hrb_s]) (by rw [hrb_s]))
          (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]))
    · have hmp_pos : 0 < g.mapPages := Classical.byContradiction fun h0 => by
        have hz : g.mapPages = 0 := by omega
        simp [hz] at hbeq_mp
      have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
      have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
      have hsxtw_w4 : ((BitVec.ofNat 64 offset16).truncate 32).signExtend 64 = BitVec.ofNat 64 offset16 := by
        have := hsf.offset16_le
        have htr : (BitVec.ofNat 64 offset16).truncate 32 = BitVec.ofNat 32 offset16 := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
          rw [BitVec.msb_eq_false_iff_two_mul_lt]
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
        rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
        simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
      have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
        apply BitVec.eq_of_toNat_eq
        rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 = BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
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
      sym_steps 5
      rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hubfm_mp, hlsr_mp, hsxtw_w4]
      sym_branch hblo_mp
      · exfalso
        have hlt := BitVec.lt_def.mp (show BitVec.ofNat 64 (g.mapPages * 256 - 1) < BitVec.ofNat 64 offset16 by
          simpa using hblo_mp)
        have := hsf.offset16_le
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)] at hlt; omega
      sym_steps 3
      rw [hsub16_mp, realloc_packMetaFlags_lo8_and1f hlast_lt32]
      sym_branch hbeq_last0
      · have hlast0 : g.lastIdx = 0 := by
          have htn := congrArg BitVec.toNat (show BitVec.ofNat 64 g.lastIdx = 0#64 by simpa using hbeq_last0)
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn; exact htn
        have hstr_mp : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride; simp [hlast0, hmp_pos]
        refine reaches_bind_regs_realloc fun rb3 hrb3 => ?_
        exact Reaches.mono_pre (by dsimp only [aaMetaRestSep, ptsToU64]; sep_frame)
          (hcont rb3
            (AlignedAllocFrame.step hf_m (by rw [hrb3]; exact hf_m.sp_eq) (by rw [hrb3]) (by rw [hrb3]))
            (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3, hstr_mp]) (by rw [hrb3]) (by rw [hrb3]) (by rw [hrb3]))
      · have hlast_nz : g.lastIdx ≠ 0 := fun h0 => by simp [h0] at hbeq_last0
        have hsc48 : g.sc < 48 := by
          rcases hsf.sc_cases with h | h
          · exact h
          · exfalso; exact hlast_nz (hgw.2.2.2.2.2.2.2.2.2.1 h).1
        refine reaches_bind_regs_realloc fun rb_s hrb_s => ?_
        exact Reaches.mono_pre (by dsimp only [aaMetaRestSep, ptsToU64]; sep_frame)
          (hstep_1a4 rb_s hsc48 (Pure.groupStride_multi_slot hsc48 (Or.inl hlast_nz))
            (AlignedAllocFrame.step hf_m (by rw [hrb_s]; exact hf_m.sp_eq) (by rw [hrb_s]) (by rw [hrb_s]))
            (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]) (by rw [hrb_s]))
  have hregs0 : regsOwn rb = regsOwn { rb with
      x0 := ptr, x1 := g.metaAddr, x2 := BitVec.ofNat 64 idx,
      x4 := BitVec.ofNat 64 offset16, x6 := g.groupAddr, x19 := 16#64, x20 := BitVec.ofNat 64 req } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx1, hx2, hx4, hx6, hx19, hx20]
  dsimp only [aaMetaRestSep]
  rw [hregs0, realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags,
    sepConj_assoc (ptsToU8 _ _ _) (ptsTo _ _ _)]
  sym_step
  rw [← sepConj_assoc (ptsToU8 (g.metaAddr + 32#64) .full _) (ptsTo (g.metaAddr + 32#64 + 1#64) .full _),
    ← realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
  have hw3_last : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 133143986207#64)) =
      BitVec.ofNat 64 g.lastIdx := by
    have h1f := realloc_packMetaFlags_lo8_and1f (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hlast_lt32
    rw [truncate32_and]
    change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) &&& 31#32) = _
    rw [show (31#32 : BitVec 32) = BitVec.truncate 32 0x1f#64 from rfl, ← truncate32_and, h1f]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)]
  sym_step; rw [hw3_last]; sym_steps 2
  sym_branch hbgt_last
  · exfalso
    have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx))
        (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = true := by simpa using hbgt_last
    rw [slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last] at hslt; exact Bool.false_ne_true hslt
  have htr_idx : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx % 32 := by
    simp [BitVec.truncate, Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
  sym_steps 3
  sym_branch htbnz_av
  · exfalso
    rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero, Nat.mod_eq_of_lt hidx_lt32, hsf.avail_false] at htbnz_av
    exact Bool.false_ne_true htbnz_av
  sym_steps 3
  sym_branch htbnz_fr
  · exfalso
    rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero, Nat.mod_eq_of_lt hidx_lt32, hsf.freed_false] at htbnz_fr
    exact Bool.false_ne_true htbnz_fr
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]; exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  sym_step; rw [hpage_ma, ← hpl.sym_malloc_context]; sym_steps 2; rw [hpl.sym_malloc_context]; sym_steps 3
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h; · omega
    · change g.sc = 63 at h; omega
  have hubfx_sc : ((BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) >>> 6) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = BitVec.ofNat 64 g.sc :=
    realloc_packMetaFlags_lo16_ubfx6 hsc_lt64
  rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
  sym_step; sym_steps 3; rw [hubfx_sc]
  sym_branch hbhi_sc
  · have hsc63 : g.sc = Pure.MMAP_SC := by
      rcases hsf.sc_cases with h | h
      · exfalso
        have hlt := BitVec.lt_def.mp (show 0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc) by simpa using hbhi_sc)
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)] at hlt; omega
      · exact h
    have hw3_fc0 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16) &&& 17317308141504#64)) = 0xfc0#64 := by
      rw [truncate32_and]
      change BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32) = _
      dsimp only [flags]; rw [hsc63]; exact realloc_packMetaFlags_lo16_and_fc0
    sym_step; rw [hw3_fc0]; sym_steps 3
    refine reaches_bind_regs_realloc fun rb_m hrb_m => ?_
    refine Reaches.mono_pre
      (by dsimp only [aaMetaRestSep]
          rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
            realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
          dsimp only [ptsToU64, ptsToU32, ptsToU16]; sep_frame)
      (hjoin_178 rb_m
        (AlignedAllocFrame.step hf (by rw [hrb_m]; exact hf.sp_eq) (by rw [hrb_m]) (by rw [hrb_m]))
        (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m])
        (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m]))
  · have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · exfalso; change g.sc = 63 at h
        exact (show ¬(0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) by simpa using hbhi_sc)
          (by rw [h]; decide)
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2; unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : ctx ⊢ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) := by
      rw [hpl.sym_size_classes]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
    refine reaches_bind_regs_realloc fun rb_154 hrb_154 => ?_
    refine Reaches.dupl_pers (Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_154 ∗ ptsToU16 (pl.symAddr "__malloc_size_classes" + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) ∗ aaMetaRestSep pl st ma g F)
      (Entails.trans (sepConj_mono_left _ hro_u)
        (by dsimp only [aaMetaRestSep]
            rw [show Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages = flags from rfl,
              realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
            dsimp only [ptsToU64, ptsToU32, ptsToU16]; sep_frame)) ?_)
    have hf_154 : AlignedAllocFrame rb0 rb_154 :=
      AlignedAllocFrame.step hf (by rw [hrb_154]; exact hf.sp_eq) (by rw [hrb_154]) (by rw [hrb_154])
    have hx2_154 : rb_154.x2 = BitVec.ofNat 64 idx := by rw [hrb_154]
    have hx4_154 : rb_154.x4 = BitVec.ofNat 64 offset16 := by rw [hrb_154]
    have hx5_154 : rb_154.x5 = BitVec.ofNat 64 g.sc := by rw [hrb_154]
    have hregs_154 : regsOwn rb_154 = regsOwn { rb_154 with
        x2 := BitVec.ofNat 64 idx, x4 := BitVec.ofNat 64 offset16, x5 := BitVec.ofNat 64 g.sc } := by
      apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_154, hx2_154, hx4_154, hx5_154]
    rw [hregs_154, ← realloc_sxtw32_lsl1_ofNat hsc48]
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (by omega : idx + 1 ≤ 32) (by omega : u ≤ 65535)) (by decide)
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hmul_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 + BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.truncate 32 (BitVec.ofNat 64 u)) =
        BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 64)]
    sym_steps 2; rw [hu_ze]; sym_step; rw [hmul_iu]; sym_steps 2
    sym_branch hblt_u
    · exfalso
      have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 offset16))
          (BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) = true := by simpa using hblt_u
      rw [slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide)))
        (by have := hsf.offset16_le; omega) hu_lo] at hslt; exact Bool.false_ne_true hslt
    have hadd_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) =
        BitVec.ofNat 64 ((idx + 1) * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_add, show u + idx * u = (idx + 1) * u by
          rw [Nat.succ_mul, Nat.add_comm], Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 64)]
    sym_step; rw [hadd_iu]; sym_steps 2
    sym_branch hbge_u
    · exfalso
      have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u)))
          (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) = true := by simpa using hbge_u
      rw [sle32_ofNat_false_of_lt (by have := hsf.offset16_le; omega)
        (Nat.lt_trans hiu1_lt (by decide)) hu_hi] at hsle; exact Bool.false_ne_true hsle
    refine reaches_bind_regs_realloc fun rb_m hrb_m => ?_
    exact Reaches.mono_pre (by sep_frame) (hjoin_178 rb_m
      (AlignedAllocFrame.step hf_154 (by rw [hrb_m]; exact hf_154.sp_eq) (by rw [hrb_m]) (by rw [hrb_m]))
      (by rw [hrb_m, hrb_154]) (by rw [hrb_m, hrb_154]) (by rw [hrb_m]) (by rw [hrb_m]) (by rw [hrb_m])
      (by rw [hrb_m, hrb_154]) (by rw [hrb_m, hrb_154]) (by rw [hrb_m, hrb_154]) (by rw [hrb_m, hrb_154]))

/-! ## 2. Idempotent Tail-Slack Write & Epilogue (`+0x1b4 .. +0xa8`) -/

/-- Steps `+0x1b4 .. +0x1d4 -> +0x26c .. +0x2bc -> +0x2a0 .. +0xa8`: checks `(-ptr) &&& 15 == 0`,
    rewrites the active slot's tail slack and IB header byte `[ptr - 3]`, and returns `ptr`. -/
theorem step_aligned_alloc_slack_1b4_to_ret {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {gPos idx allocId req off stackNeed : Nat} {ptr : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_need : 32 ≤ stackNeed) (hsp_bound : stackNeed ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length) (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_al : ptr.toNat % 16 = 0) (hf : AlignedAllocFrame rb0 rb)
    (hx0 : rb.x0 = ptr) (hx2 : rb.x2 = BitVec.ofNat 64 idx)
    (hx4 : rb.x4 = BitVec.ofNat 64 (st.groups[gPos]'hgPos).stride)
    (hx6 : rb.x6 = (st.groups[gPos]'hgPos).groupAddr)
    (hx19 : rb.x19 = 16#64) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x1b4#64)
      (ctx ∗ regsOwn rb ∗ alignedAllocSavedSep rb0 (rb0.sp - 0x20#64) ∗
        StackBelow (rb0.sp - 0x20#64) (stackNeed - 32) ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗ F)
      (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ ⌜rb'.x0 = ptr⌝ ∗
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗ F) := by
  intro g remSlack offset16
  let pEnd := ptr + BitVec.ofNat 64 req
  let slotEnd := g.slotEndAddr idx
  change ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) at hptr
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hfit := hsf.fit_stride
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hrem_lt : remSlack < 2 ^ 31 := hsf.remSlack_lt_2p31 (hinv.stride_lt_2pow31 g hg_mem)
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hgw.2.2.2.1 (BitVec.eq_of_toNat_eq h); omega
  have hcnt : idx + 1 ≤ g.lastIdx + 1 := by have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt
  have hidx_mul : idx * g.stride + g.stride = (idx + 1) * g.stride := (Nat.succ_mul idx g.stride).symm
  have hslotEnd_eq : slotEnd = g.slotAddr idx + BitVec.ofNat 64 (g.stride - 4) := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr, Pure.GroupDesc.slotAddr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hpEnd_add : pEnd + BitVec.ofNat 64 remSlack = slotEnd := by
    rw [show pEnd = ptr + BitVec.ofNat 64 req from rfl, hptr,
      BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, hslotEnd_eq]
    congr 2; dsimp only [remSlack]; omega
  have hpEnd_eq_sub : slotEnd - BitVec.ofNat 64 remSlack = pEnd := by
    rw [← hpEnd_add, BitVec.add_sub_cancel]
  have hse_sub_ptr : slotEnd - ptr = BitVec.ofNat 64 (req + remSlack) := by
    rw [← hpEnd_add]; dsimp only [pEnd]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_sub_cancel_left64]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) := by
    rw [hptr]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]
  have hpEnd_tn : pEnd.toNat + remSlack = slotEnd.toNat := by
    have hp_tn : pEnd.toNat = ptr.toNat + req := by
      dsimp only [pEnd]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : req < 2 ^ 64), Nat.mod_eq_of_lt (by omega : ptr.toNat + req < 2 ^ 64)]
    rw [hp_tn, hptr_tn, hslotEnd_tn]; dsimp only [remSlack]; omega
  have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hrem_bupd := activeSlotSuffixSep_to_uninit pEnd slotEnd (by omega) hpEnd_add
  let Rpre : SepProp :=
    ctx ∗ regsOwn rb ∗ alignedAllocSavedSep rb0 (rb0.sp - 0x20#64) ∗
    StackBelow (rb0.sp - 0x20#64) (stackNeed - 32) ∗
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ F
  refine Reaches.bupd_left
    (Entails.trans (show _ ⊢ activeSlotSuffixSep pEnd slotEnd remSlack ∗ Rpre by
        dsimp only [Rpre, pEnd, slotEnd]; sep_frame)
      (Entails.trans (sepConj_mono_left Rpre hrem_bupd) (bupd_frame_r _ Rpre))) ?_
  dsimp only [Rpre]
  conv => arg 3; rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16]
  let Rest2a0 : SepProp :=
    alignedAllocSavedSep rb0 (rb0.sp - 0x20#64) ∗ StackBelow (rb0.sp - 0x20#64) (stackNeed - 32) ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ F
  have hjoin_2a0 : ∀ rb2 : MachineRegs,
      AlignedAllocFrame rb0 rb2 → BitVec.truncate 8 rb2.x2 = Pure.ibHdrByte idx remSlack → rb2.x0 = ptr →
      Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x2a0#64)
        (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          activeSlotSuffixSep pEnd slotEnd remSlack ∗ Rest2a0)
        (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ ⌜rb'.x0 = ptr⌝ ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotSuffixSep pEnd slotEnd remSlack ∗ F) := by
    intro rb2 hf2 hw2 hx0_2
    have hsp'_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub32_al16 hsp0 (by omega)
    have hsp_sub : (rb0.sp - 32#64).toNat = rb0.sp.toNat - 32 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 32 ≤ rb0.sp.toNat; omega))]; rfl
    have hsp_lt : (rb0.sp - 32#64).toNat + 32 ≤ 2 ^ 64 := by have := rb0.sp.isLt; omega
    rcases hf2 with ⟨hsp2, hx21_2, hx22_2, hx23_2, hx24_2, hx25_2, hx26_2, hx27_2, hx28_2,
      hd8_2, hd9_2, hd10_2, hd11_2, hd12_2, hd13_2, hd14_2, hd15_2⟩
    have hregs2 : regsOwn rb2 = regsOwn { rb2 with sp := rb0.sp - 32#64, x0 := ptr } := by
      apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb2, hsp2, hx0_2]
    dsimp only [Rest2a0, alignedAllocSavedSep]
    rw [show (0x20#64 : BitVec 64) = 32#64 from rfl, hregs2]; sym_steps 4; rw [hw2]
    have hib_join : (ptsTo (ptr - 3#64) .full [Pure.ibHdrByte idx remSlack] ∗
        ptsToU8 (ptr - 4#64) .full 0#8 ∗ ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) =
        ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) := by
      rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16]; dsimp only [ptsToU8]; ac_rfl
    let tailRes : SepProp :=
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      activeSlotSuffixSep pEnd slotEnd remSlack ∗ F
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn _ ∗ StackBelow (rb0.sp - 32#64) (stackNeed - 32) ∗
        ptsTo (rb0.sp - 32#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 32#64) + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗ tailRes)
      (by dsimp only [tailRes, ptsToU8] at hib_join ⊢; rw [← hib_join]; sep_frame) ?_
    sym_stack_free; dsimp only [tailRes]; sym_ret
  have hsxtw_idx1 :
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx) + BitVec.truncate 32 1#64) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if (BitVec.truncate 32 (BitVec.ofNat 64 idx) + BitVec.truncate 32 1#64).getLsbD 31 = true then
          18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 (idx + 1) := by
    have htr1 : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    have hfin : ∀ a : Fin 32,
        (BitVec.zeroExtend 64 (BitVec.ofNat 32 a.val + BitVec.truncate 32 1#64) &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if (BitVec.ofNat 32 a.val + BitVec.truncate 32 1#64).getLsbD 31 = true then
            18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.zeroExtend 64 (BitVec.ofNat 32 (a.val + 1)) := by decide
    rw [htr1, hfin ⟨idx, hidx_lt32⟩]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
  have hslotEnd_madd :
      (g.groupAddr + 16#64) + BitVec.ofNat 64 (idx + 1) * BitVec.ofNat 64 g.stride - 4#64 = slotEnd := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    rw [← BitVec.ofNat_mul, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64)]
          omega)),
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + (idx + 1) * g.stride) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]
    omega
  have hregs0 : regsOwn rb = regsOwn { rb with
      x0 := ptr, x2 := BitVec.ofNat 64 idx, x4 := BitVec.ofNat 64 g.stride,
      x6 := g.groupAddr, x19 := 16#64, x20 := BitVec.ofNat 64 req } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4, hx6, hx19, hx20]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      ptsToUninit pEnd remSlack ∗ Rest2a0) (by dsimp only [Rest2a0]; sep_frame) ?_
  rw [hregs0]; sym_steps 8; rw [neg_and_0xf_zero_aa hptr_al]
  sym_branch _hbeq16
  refine reaches_bind_regs_realloc fun rb_26c hrb_26c => ?_
  have hf_26c : AlignedAllocFrame rb0 rb_26c :=
    AlignedAllocFrame.step hf (by rw [hrb_26c]; exact hf.sp_eq) (by rw [hrb_26c]) (by rw [hrb_26c])
  have hx3_26c : rb_26c.x3 = slotEnd := by
    rw [hrb_26c]; dsimp only; rw [hsxtw_idx1, hslotEnd_madd]
  have hx0_26c : rb_26c.x0 = ptr := by rw [hrb_26c]
  have hx2_26c : rb_26c.x2 = BitVec.ofNat 64 idx := by rw [hrb_26c]
  have hx20_26c : rb_26c.x20 = BitVec.ofNat 64 req := by rw [hrb_26c]
  have hregs_26c : regsOwn rb_26c = regsOwn { rb_26c with
      x0 := ptr, x2 := BitVec.ofNat 64 idx, x3 := slotEnd, x20 := BitVec.ofNat 64 req } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb_26c, hx0_26c, hx2_26c, hx3_26c, hx20_26c]
  have htr_sum : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) =
      BitVec.truncate 32 (BitVec.ofNat 64 req) + BitVec.ofNat 32 remSlack := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.toNat_add, Nat.add_mod]
  have hsub_w20 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) - BitVec.truncate 32 (BitVec.ofNat 64 req)) =
      BitVec.ofNat 64 remSlack := by
    have hdiff : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) -
        BitVec.truncate 32 (BitVec.ofNat 64 req) = BitVec.ofNat 32 remSlack := by
      rw [htr_sum, BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]
  rw [hregs_26c]; sym_step; rw [hse_sub_ptr]; sym_step; rw [hsub_w20]
  sym_branch hbeq0
  · have hr0 : remSlack = 0 := by
      have hb : BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) =
          BitVec.truncate 32 (BitVec.ofNat 64 req) := beq_iff_eq.mp (by simpa using hbeq0)
      rw [htr_sum] at hb
      have h0 : BitVec.ofNat 32 remSlack = 0#32 := by
        have hsub := congrArg (fun v => v - BitVec.truncate 32 (BitVec.ofNat 64 req)) hb
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.sub_self] at hsub; exact hsub
      have htn := congrArg BitVec.toNat h0
      simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)] at htn; exact htn
    refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
    conv => arg 3; rw [show ptsToUninit pEnd remSlack = activeSlotSuffixSep pEnd slotEnd remSlack by
      rw [hr0]; unfold activeSlotSuffixSep; simp]
    exact hjoin_2a0 rb2
      (AlignedAllocFrame.step hf_26c (by rw [hrb2]; exact hf_26c.sp_eq) (by rw [hrb2]) (by rw [hrb2]))
      (by rw [hrb2, hr0]; exact ibHdrByte_zero_tr8 hidx_lt32) (by rw [hrb2])
  · have hnr_pos : 1 ≤ remSlack := Classical.byContradiction fun h0 => by
      have hr0 : remSlack = 0 := by omega
      simp [hr0] at hbeq0
    have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 remSlack) = BitVec.ofNat 32 remSlack := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    have haddr_strb : slotEnd +
        BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) = pEnd := by
      change slotEnd + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 remSlack)).signExtend 64) = pEnd
      rw [htr_nr, neg32_sxtw_add hnr_pos hrem_lt, hpEnd_eq_sub]
    have hpEnd_bnd1 : pEnd.toNat + 1 ≤ 2 ^ 64 := by omega
    by_cases hnr4 : remSlack ≤ 4
    · have hu_split : ptsToUninit pEnd remSlack =
          (ptsToUninit pEnd 1 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) := by
        conv => lhs; rw [show remSlack = 1 + (remSlack - 1) by omega]
        rw [ptsToUninit_add (by omega)]
      conv => arg 3; rw [hu_split]
      sym_steps 2; rw [← haddr_strb]; sym_step; conv => arg 3; rw [haddr_strb]
      sym_branch hble4
      · sym_steps 5
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hsuf_eq : (ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) =
            activeSlotSuffixSep pEnd slotEnd remSlack := by
          unfold activeSlotSuffixSep; simp [beq_false_of_ne (by omega : remSlack ≠ 0), hnr4]
        refine Reaches.mono_pre ?_
          (hjoin_2a0 rb2
            (AlignedAllocFrame.step hf_26c (by rw [hrb2]; exact hf_26c.sp_eq) (by rw [hrb2]) (by rw [hrb2]))
            (by rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; try rw [truncate32_zeroExtend64]
                exact ibHdrByte_le4_tr8 hidx_lt32 hnr_pos hnr4)
            (by rw [hrb2]))
        dsimp only [ptsToU8]; rw [← hsuf_eq]; sep_frame
      · exfalso
        have hstrue : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) (BitVec.truncate 32 4#64) = true := by
          change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) 4#32 = true
          rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond]
          simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), show 2 * remSlack < 2 ^ 32 by omega]; omega
        rw [hstrue] at hble4; exact Bool.noConfusion hble4
    · have hnr5_ge : 5 ≤ remSlack := by omega
      have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by
        rw [Nat.mul_mod, show g.stride % 4 = 0 by have := hsf.stride_mod16; omega, Nat.mul_zero]
      have hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
          BitVec.toNat_ofNat, hslotEnd_tn]; omega
      have hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
      have hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]; omega
      have hnot_sle4 : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) (BitVec.truncate 32 4#64) = false := by
        change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 remSlack)) 4#32 = false
        rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond]
        simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), show 2 * remSlack < 2 ^ 32 by omega]; omega
      have hsplit5_join : ∀ v : BitVec 32,
          (ptsTo (slotEnd - 5#64) .full [0#8] ∗ ptsTo (slotEnd - 4#64) .full (leBytes32 v)) =
          ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := fun v => by
        rw [show slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length from
          (sub5_add1_eq_sub4 slotEnd).symm]
        exact (ptsTo_append (by simp)).symm
      by_cases hnr_eq5 : remSlack = 5
      · have hp5 : pEnd = slotEnd - 5#64 := by rw [← hpEnd_eq_sub, hnr_eq5]
        have hu5 : ptsToUninit pEnd remSlack = (ptsToUninit pEnd 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
          conv => lhs; rw [hp5, hnr_eq5, show (5 : Nat) = 1 + 4 from rfl]
          rw [ptsToUninit_add (by decide)]
          change (ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit ((slotEnd - 5#64) + 1#64) 4) = _
          rw [sub5_add1_eq_sub4 slotEnd, ← hp5]
        conv => arg 3; rw [hu5]
        sym_steps 2; rw [← haddr_strb]; sym_step; conv => arg 3; rw [haddr_strb, hp5]
        sym_branch _hble4; sym_steps 6
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hsuf_eq : ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
            activeSlotSuffixSep pEnd slotEnd 5 := by unfold activeSlotSuffixSep; simp
        refine Reaches.mono_pre ?_
          (hjoin_2a0 rb2
            (AlignedAllocFrame.step hf_26c (by rw [hrb2]; exact hf_26c.sp_eq) (by rw [hrb2]) (by rw [hrb2]))
            (by rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; try rw [truncate32_zeroExtend64]
                exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge)
            (by rw [hrb2]))
        rw [htr_nr, hnr_eq5]
        have hreord5 :
            (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx 5) ∗
              (ptsTo (slotEnd - 5#64) .full [0#8] ∗
                ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 5))) ∗ Rest2a0) ⊢
            ((ptsTo (slotEnd - 5#64) .full [0#8] ∗
                ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 5))) ∗
             (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx 5) ∗ Rest2a0)) := by
          dsimp only [ptsToU8, ptsToU32]; sep_frame
        refine Entails.trans ?_ (Entails.trans hreord5 ?_)
        · dsimp only [ptsToU8, ptsToU32]; sep_frame
        · rw [hsplit5_join, hsuf_eq]; sep_frame
      · have hnr6 : 6 ≤ remSlack := by omega
        have hu6 : ptsToUninit pEnd remSlack =
            (ptsToUninit pEnd 1 ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
             ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
          conv => lhs; rw [show remSlack = 1 + ((remSlack - 6) + (1 + 4)) by omega]
          rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
          have ha_s5 : (pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6) = slotEnd - 5#64 := by
            rw [← hpEnd_eq_sub]; exact sub_add1_add_sub6_eq_sub5 hnr6
          change (ptsToUninit pEnd 1 ∗ (ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
            (ptsToUninit ((pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6)) 1 ∗
             ptsToUninit (((pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6)) + 1#64) 4))) = _
          rw [ha_s5, sub5_add1_eq_sub4 slotEnd]
        conv => arg 3; rw [hu6]
        sym_steps 2; rw [← haddr_strb]; sym_step; conv => arg 3; rw [haddr_strb]
        sym_branch _hble4; sym_steps 6
        refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
        have hsuf_eq :
            (ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
              ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack))) =
            activeSlotSuffixSep pEnd slotEnd remSlack := by
          unfold activeSlotSuffixSep
          simp [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega, beq_false_of_ne hnr_eq5]
        refine Reaches.mono_pre ?_
          (hjoin_2a0 rb2
            (AlignedAllocFrame.step hf_26c (by rw [hrb2]; exact hf_26c.sp_eq) (by rw [hrb2]) (by rw [hrb2]))
            (by rw [hrb2]; dsimp only; rw [ibHdrByte_and1f_w32 hidx_lt32]; try rw [truncate32_zeroExtend64]
                exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge)
            (by rw [hrb2]))
        rw [htr_nr]
        have hreord6 :
            (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
              (ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
                ptsTo (slotEnd - 5#64) .full [0#8] ∗
                ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 remSlack))) ∗ Rest2a0) ⊢
            ((ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
              (ptsTo (slotEnd - 5#64) .full [0#8] ∗
                ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 remSlack)))) ∗
             (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗ Rest2a0)) := by
          dsimp only [ptsToU8, ptsToU32]; sep_frame
        refine Entails.trans ?_ (Entails.trans hreord6 ?_)
        · dsimp only [ptsToU8, ptsToU32]; sep_frame
        · rw [hsplit5_join, hsuf_eq]; sep_frame

/-! ## 3. Full Post-`__libc_malloc_impl` Stepper (`+0x64 .. ret`) -/

/-- Steps `+0x64 .. ret` over any live `MallocngBlockWithId` + `mmapOpenHeapSepAt vg`. -/
theorem step_aligned_alloc_after_malloc_64 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) {rb0 rb : MachineRegs} {st : Pure.MallocngState} {retiredIds : List Nat}
    {allocId req physRem slotsRem stackNeed : Nat} {ptr : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_need : 32 ≤ stackNeed) (hsp_bound : stackNeed ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st) (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hf : AlignedAllocFrame rb0 rb) (hx0 : rb.x0 = ptr)
    (hx19 : rb.x19 = 16#64) (hx20 : rb.x20 = BitVec.ofNat 64 req) :
    Reaches onExit (pl.atomAddr aligned_allocAtom.id + 0x64#64)
      (ctx ∗ regsOwn rb ∗ alignedAllocSavedSep rb0 (rb0.sp - 0x20#64) ∗
        StackBelow (rb0.sp - 0x20#64) (stackNeed - 32) ∗
        ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem)
      (fun retPc => ⌜retPc = rb0.x30⌝ ∗ ∃ₛ rb' : MachineRegs,
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗
        ⌜rb'.x0 = ptr⌝ ∗ ptsToUninit ptr req ∗ MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physRem slotsRem) := by
  conv => lhs; unfold MallocngBlockWithId mmapOpenHeapSepAt allocMetaStateSepAt
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun info => ?_
  refine Reaches.assert_pure
    (φ := ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req)
    (by sep_frame) fun ⟨_, _, hptr_64, hinfo_ptr, hinfo_req⟩ => ?_
  refine Reaches.assert_pure (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (transR_ent (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
      (pullR_ent (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))) fun htbl => ?_
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ := Pure.lookupUserAlloc hinv hreq_lt htbl
  have hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off := by rwa [hinfo_req] at hsl_raw
  have hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off) := by rwa [hinfo_ptr] at hptr_raw
  let g := st.groups[gPos]'hgPos
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢; rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp
    rw [hexp, show g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req by
      rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add], sepConj_assoc]
  have hgroups_eq : sepList (groupSepAt vg) st.groups =
      (slotSep g (g.slots[idx]'hidx, idx) ∗ groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
        sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
        sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) := by
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_extract_slot (vg := vg) g idx hidx]
    unfold Pure.eraseAt; ac_rfl
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  obtain ⟨HdrRest, hhdr_eq⟩ : ∃ HdrRest, groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ : ∃ CtxRest, mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
      (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq_sep⟩ : ∃ MaRest : SepProp,
      sepList (metaAreaSep st.secret) st.metaAreas = (ptsToU64 ma.base .full st.secret ∗ MaRest) := by
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx, hma_get]
    unfold metaAreaSep
    rw [sepConj_assoc]
    exact ⟨_, rfl⟩
  rw [hgroups_eq, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  refine Reaches.mono_pre
    (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
      (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
        (by sep_frame; exact Entails.rfl)))))
    (step_aligned_alloc_ibHdr_64_to_104 hcode hinv hgPos hidx hsl hptr hptr_nz hptr_al hf hx0 hx19 hx20
      fun rb2 hf2 hx0_2 hx1_2 hx2_2 hx4_2 hx6_2 hx19_2 hx20_2 => ?_)
  refine Reaches.mono_pre
    (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
      (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
        (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
          (by sep_frame; exact Entails.rfl)))))))
    (step_aligned_alloc_meta_104_to_1b4 hpl hcode hsc_ro hinv hgPos hidx hsl hma_mem hk_lt hmeta_eq
      hf2 hx0_2 hx1_2 hx2_2 hx4_2 hx6_2 hx19_2 hx20_2
      fun rb3 hf3 hx0_3 hx2_3 hx4_3 hx6_3 hx19_3 hx20_3 => ?_)
  dsimp only [aaMetaRestSep]
  refine Reaches.mono_pre
    (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
      (stepPullAA (by sep_frame; exact Entails.rfl) (stepPullAA (by sep_frame; exact Entails.rfl)
        (stepPullAA (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl))))))
    (Reaches.mono_post (fun retPc => ?_)
      (step_aligned_alloc_slack_1b4_to_ret hcode hsp0 hsp_need hsp_bound hinv hgPos hidx hsl hptr hptr_al
        hf3 hx0_3 hx2_3 hx4_3 hx6_3 hx19_3 hx20_3))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))))
  have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
      MallocngBlockWithId γ allocId ptr req := by
    unfold MallocngBlockWithId
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
  unfold mmapOpenHeapSepAt allocMetaStateSepAt
  rw [hgroups_eq, hslot_eq, hhdr_eq, hctx_eq, hma_eq_sep]; unfold groupMetaOnlySep
  exact Entails.trans (by sep_frame) (sepConj_mono_right _ (sepConj_mono_left _ hblk_intro))

/-! ## 4. Closed `aligned_alloc` & `posix_memalign` Contracts -/

/-- Core (non-`mremap`, non-`realloc`) closed ID-exposing open-state `AbiCallOk` for
    `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_id_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  dsimp only [alignedAllocOpenIdSpecAt]
  rw [stackBelow_split_bottom (Nat.le_refl stackNeed)]
  refine Reaches.assert_pure (φ := stackNeed ≤ rb0.sp.toNat) (by sep_frame) fun hsp_bound => ?_
  rw [← stackBelow_split_bottom (Nat.le_refl stackNeed)]
  let mPre : Prop := if fastSmall then
      ∀ sc, SlottedSizeClassChoice rb0.x1.toNat sc →
        AllocSlotFastSmallPre sc rb0.x1.toNat st physBudget slotsBudget
    else
      Pure.mallocPhysCost rb0.x1.toNat ≤ physBudget ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsBudget
  have hpre_split :
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb0 ⊢
      ⌜(rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
        1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧ mPre ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg⌝ ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget := by
    cases fastSmall
    · dsimp only [alignedAllocOpenIdSpecAt, mPre]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, ⟨h5, h6⟩, h7⟩ Entails.rfl
    · dsimp only [alignedAllocOpenIdSpecAt, mPre]
      exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ Entails.rfl
  refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_right _ hpre_split))) ?_
  refine Reaches.assert_pure
    (φ := (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧ mPre ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (by sep_frame) fun ⟨ha, hreq1, hlt, hinv, hmpre, hcap⟩ => ?_
  let openRest : SepProp := allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    sepList (groupSepAt vg) st.groups
  conv => arg 3; unfold mmapOpenHeapSepAt
  refine Reaches.mono_pre (by dsimp only [openRest]; sep_frame)
    (step_aligned_alloc_prologue_00_to_60 (F := openRest) hpl hcode_aa hsp0 (by omega) hsp_bound ha rfl hreq1
      (Nat.le_trans (Nat.le_of_lt hlt) (by decide)) fun rb1 hf1 hx0_1 hx19_1 hx20_1 => ?_)
  have hsp1_al : rb1.sp.toNat % 16 = 0 := by rw [hf1.sp_eq]; exact sp_sub32_al16 hsp0 (by omega)
  have hx0_1_tn : rb1.x0.toNat = rb0.x1.toNat := by
    rw [hx0_1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))]
  have hm_in : (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ openRest) ⊢
      (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall).pre rb1 := by
    refine Entails.trans (Q := mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)
      (by unfold mmapOpenHeapSepAt; dsimp only [openRest]; sep_frame) ?_
    cases fastSmall
    · dsimp only [mallocImplSlottedOpenIdSpecAt, mPre] at hmpre ⊢; rw [hx0_1_tn]
      exact pure_sepConj_intro_left ⟨hreq1, hlt, hinv, hmpre.1, hmpre.2, hcap, hmeta_guard rfl⟩ Entails.rfl
    · dsimp only [mallocImplSlottedOpenIdSpecAt, mPre] at hmpre ⊢; rw [hx0_1_tn]
      exact pure_sepConj_intro_left ⟨hreq1, hlt, hinv, hmpre, hcap⟩ Entails.rfl
  have hmalloc := libc_malloc_impl_slotted_id_open_core_ok_at (vg := vg) (γ := γ) hpl deps hctx
    st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall (by omega)
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp (stackNeed - 32) ∗
      (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall).pre rb1 ∗
      alignedAllocSavedSep rb0 (rb0.sp - 0x20#64))
    (Entails.trans
      (Q := ctx ∗ regsOwn rb1 ∗ StackBelow rb1.sp (stackNeed - 32) ∗
        (ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗ openRest) ∗
        alignedAllocSavedSep rb0 (rb0.sp - 0x20#64))
      (by rw [hf1.sp_eq]; sep_frame)
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hm_in))))) ?_
  refine step_atom_call26_frameX30 (off := 0x60)
    (spec := mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget (stackNeed - 32) fastSmall)
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
    hcode_aa (r := ⟨0x60, .call26, .sym "__libc_malloc_impl" false, 0⟩)
    (by decide +kernel) (by decide) (by decide) rfl (by decide +kernel) (by decide) hsp1_al (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hven_aa_malloc, LinkPlacement.targetBase]; exact hmalloc)
    fun rb2 hcs2 => ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0x60 + 4#64 = 0x64#64 from rfl]
  conv => arg 3; dsimp only [mallocImplSlottedOpenIdSpecAt]; rw [hf1.sp_eq, hx0_1_tn]
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocId => Reaches.exists_left fun st'' =>
    Reaches.exists_left fun physRem => Reaches.exists_left fun slotsRem => ?_
  refine Reaches.assert_pure
    (φ := rb2.x0 ≠ 0#64 ∧ rb2.x0.toNat % 16 = 0 ∧ rb2.x0.toNat + rb0.x1.toNat ≤ USER_VA_LIMIT ∧
      rb2.x0.toNat + rb0.x1.toNat ≤ 2 ^ 64 ∧
      SlottedOpenIdStepAt vg fastSmall rb0.x1.toNat physBudget slotsBudget st st'' allocId physRem slotsRem)
    (by sep_frame) fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
  refine Reaches.mono_pre (by sep_frame)
    (Reaches.mono_post (fun retPc => ?_)
      (step_aligned_alloc_after_malloc_64 hpl hcode_aa hsc_ro hsp0 (by omega) hsp_bound hstep.1
        hptr_nz hptr_16 (AlignedAllocFrame.of_call hf1 hcs2) rfl
        (hcs2.x19_eq.trans hx19_1) (hcs2.x20_eq.trans hx20_1)))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  refine pure_sepConj_elim_left fun hx0' => ?_
  rw [hx0']
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ st'')
  refine Entails.trans ?_ (sepExists_intro _ physRem)
  refine Entails.trans ?_ (sepExists_intro _ slotsRem)
  exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, mod_align_of_mod16 hptr_16 ha, hptr_va, hptr_64, hstep⟩
    (by sep_frame)

/-- Closed ID-exposing open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_id_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_id_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  refine Reaches.mono_post (fun retPc => ?_)
    (aligned_alloc_open_id_core_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc
      st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard rb0 stackNeed hsp0 (Nat.le_refl _))
  refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
    (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
  dsimp only [alignedAllocOpenIdSpecAt, alignedAllocOpenSpecAt]
  refine sepExists_elim fun allocId => sepExists_mono fun st'' =>
    sepExists_mono fun physRem => sepExists_mono fun slotsRem => ?_
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, hstep⟩ =>
    pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hstep.to_step⟩
      (sepConj_mono_right _ (sepConj_mono_left _ MallocngBlockWithId_to_block))

/-- Closed open-state `AbiCallOk` for `aligned_allocAtom` (`1 ≤ req < MMAP_THRESHOLD`). -/
theorem aligned_alloc_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4912) (fastSmall : Bool := false)
    (hsp_need : 928 ≤ stackNeed := by decide)
    (hmeta_guard : fastSmall = false → metaShiftGuardAt vg st 25 := by
      intros
      simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
        metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
      first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  aligned_alloc_open_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need hmeta_guard

/-- Core closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [alignedAllocStepSpec, alignedAllocNonOomSpec]
  refine Reaches.assert_pure
    (φ := (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MMAP_THRESHOLD - 1 ∧
      Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨ha, hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  have hlt : rb0.x1.toNat < Pure.MMAP_THRESHOLD := by have : Pure.MMAP_THRESHOLD = 131052 := rfl; omega
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hopen := aligned_alloc_open_core_atom_ok_at (vg := vg) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc
    st retiredIds (physAvail + pe) (slotsAvail + se) 4912 false (by decide)
    (fun _ => hmeta_guard st pe se hinv hcap hP) rb0 4912 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [alignedAllocOpenSpecAt, alignedAllocOpenIdSpecAt]; unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp_in : (rb0.x0.toNat = 1 ∨ rb0.x0.toNat = 2 ∨ rb0.x0.toNat = 4 ∨ rb0.x0.toNat = 8 ∨ rb0.x0.toNat = 16) ∧
        1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        Pure.mallocPhysCost rb0.x1.toNat ≤ physAvail + pe ∧ Pure.mallocSlotsCost rb0.x1.toNat ≤ slotsAvail + se ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + (physAvail + pe) ≤ maxHeapPhysInit vg :=
      ⟨ha, hreq1, hlt, hinv, by omega, by omega, by omega⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [alignedAllocOpenSpecAt]
    refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
    refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64, hstep⟩ => ?_
    have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
    have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
    have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
    have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x1.toNat hlt
    let pa' := physAvail - Pure.mallocPhysCost rb0.x1.toNat
    let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x1.toNat
    have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
    have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
    have hQ'' := hslot st st'' pe se rb0.x1.toNat physRem slotsRem hreq1 hlt hpcost hscost hinv hcap hP hstep
    have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢ MallocngHeapPAt vg Q γ pl pa' sa' := by
      rw [← hp_eq, ← hs_eq]
      exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
    exact pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_al, hptr_va, hptr_64⟩
      (sepConj_mono_right _ (sepConj_mono_right _ hfold))

/-- Closed `MallocngHeapPAt vg` (`P → Q`) `AbiCallOk` for `aligned_allocAtom` (`stackNeed := 4912`). -/
theorem aligned_alloc_pq_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocStepSpec (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail (Pure.MMAP_THRESHOLD - 1) 4912) :=
  aligned_alloc_pq_core_atom_ok_at hpl deps.toCore
    (Entails.trans hctx (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte))
    hcode_aa hven_aa_malloc physAvail slotsAvail hslot hmeta_guard

/-- Closed `AbiCallOk` for `aligned_allocAtom` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr aligned_allocAtom.id) ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  have h0 := aligned_alloc_pq_atom_ok_at (vg := vg) (P := fun _ _ _ _ _ => True)
    (Q := fun _ _ _ _ _ => True) (γ := γ) hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
  rw [MallocngHeapPAt_true_fn_eq vg γ pl, alignedAllocStepSpec_self] at h0; exact h0

/-- Closed symbol-level `AbiCallOk` for `aligned_alloc` over `MallocngHeapAt vg` (`stackNeed := 4912`). -/
theorem aligned_alloc_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  rw [hsym_aa]; exact aligned_alloc_atom_ok_at hpl deps hctx hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `aligned_alloc(align, req)` on `.gib64` (`stackNeed := 4912`). -/
@[fn_spec "aligned_alloc"]
theorem aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4912) := by
  simpa only [MallocngHeapAt_gib64] using
    aligned_alloc_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail

/-- Generic symbol-level `posix_memalign` lifter (`ptsToUninit memptr 8`). -/
theorem posix_memalign_uninit_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat}
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec heap block physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm haa

/-- Generic symbol-level `posix_memalign` lifter (`ptsToU64 memptr .full oldVal`). -/
theorem posix_memalign_of_aligned_alloc_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedAllocStack : Nat} (oldVal : BitVec 64)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (haa : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedAllocStack)) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec heap block oldVal physAvail slotsAvail maxReq (alignedAllocStack + 32)) := by
  rw [hsym_pm]; exact posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm haa

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_uninit_of_aligned_alloc_atom_ok hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed `AbiCallOk` for `posix_memalignAtom` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.atomAddr posix_memalignAtom.id) ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) :=
  posix_memalign_of_aligned_alloc_atom_ok oldVal hcode_pm hven_pm
    (aligned_alloc_sym_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc physAvail slotsAvail hmeta_guard)

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToUninit memptr 8`, `stackNeed := 4944`). -/
theorem posix_memalign_uninit_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_uninit_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    physAvail slotsAvail hmeta_guard

/-- Closed symbol-level `AbiCallOk` for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `stackNeed := 4944`). -/
theorem posix_memalign_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  rw [hsym_pm]
  exact posix_memalign_atom_ok_at hpl deps hctx hsym_aa hcode_aa hven_aa_malloc hcode_pm hven_pm
    oldVal physAvail slotsAvail hmeta_guard

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToUninit memptr 8`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_uninit_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignUninitNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_uninit_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm physAvail slotsAvail

/-- Symbol-level `@[fn_spec]` contract for `posix_memalign` (`ptsToU64 memptr .full oldVal`, `.gib64`, `stackNeed := 4944`). -/
@[fn_spec "posix_memalign"]
theorem posix_memalign_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIface onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsym_aa : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id)
    (hcode_aa : ctx ⊢ CodeAtomLoaded aligned_allocAtom pl)
    (hven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none)
    (hsym_pm : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id)
    (hcode_pm : ctx ⊢ CodeAtomLoaded posix_memalignAtom pl)
    (hven_pm : pl.veneerAt posix_memalignAtom.id 0x24 = none)
    (oldVal : BitVec 64) (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "posix_memalign") ctx
      (posixMemalignNonOomSpec (MallocngHeap γ pl) (MallocngBlock γ) oldVal physAvail slotsAvail
        (Pure.MMAP_THRESHOLD - 1) 4944) := by
  simpa only [MallocngHeapAt_gib64] using
    posix_memalign_sym_ok_at (vg := .gib64) hpl deps.toAtGib64 hctx hsym_aa hcode_aa hven_aa_malloc
      hsym_pm hcode_pm hven_pm oldVal physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
