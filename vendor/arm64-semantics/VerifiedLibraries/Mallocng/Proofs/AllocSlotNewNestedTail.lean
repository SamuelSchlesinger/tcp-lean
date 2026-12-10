/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedMid
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase

/-!
# Zero-Slack Parent `enframe` & Child Canary Tail (`AllocSlotNewNestedTail`)

Proves `alloc_slot+0x7b8 .. 0x8bc -> 0x4a4` for nested child-group creation:
1. `step_7b8_to_82c`: zero-slack parent-slot cycling check (`0x7b8 .. 0x82c`).
2. `step_82c_to_8a0`: parent-slot `.nestedGroup` header write and `[m + 32]` flag mask (`0x82c .. 0x8a0`).
3. `step_8a0_to_4a4_nested`: child-slot canary loop (`i = 0 .. cnt - 1`), final child end-canary
   store (`i = cnt`, handling both `12 + cnt * stride < pg.stride - 4` and exact-fit
   `12 + cnt * stride = pg.stride - 4` via `slotEndCanary_extract`), and branch to `0x4a4`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Zero-Slack Parent `enframe` (`0x7b8 .. 0x8a0`) -/

theorem step_7b8_to_82c {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb_in rb : MachineRegs} {pg : Pure.GroupDesc} {pIdx c0 : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hf : Post7b8Frame rb0 rb_in rb) (hc0 : c0 < 256)
    (hsl_lo : 4 ≤ (pg.slotAddr pIdx).toNat) (hsl_hi : (pg.slotAddr pIdx).toNat < USER_VA_LIMIT)
    (hx0 : rb.x0 = pg.slotAddr pIdx) (hx2 : rb.x2 = BitVec.ofNat 64 c0)
    (hx3 : rb.x3 = 0#64) (hx9 : rb.x9 = 0#64)
    (hcont : ∀ rb' : MachineRegs, Post7b8Frame rb0 rb_in rb' →
      rb'.x0 = pg.slotAddr pIdx → rb'.x1 = rb.x1 → rb'.x4 = rb.x4 → rb'.x5 = rb.x5 →
      rb'.x6 = 0#64 → rb'.x8 = rb.x8 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x82c#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (pg.slotAddr pIdx - 4#64) .full [0#8] ∗
          ptsToUninit (pg.slotAddr pIdx - 3#64) 1 ∗ ptsToUninit (pg.slotAddr pIdx - 2#64) 2 ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x7b8#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (pg.slotAddr pIdx - 4#64) .full [0#8] ∗
        ptsToUninit (pg.slotAddr pIdx - 3#64) 1 ∗ ptsToUninit (pg.slotAddr pIdx - 2#64) 2 ∗ F) post := by
  let slot := pg.slotAddr pIdx
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hslm4_al : (slot - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by dsimp only [slot]; change 4 ≤ (pg.slotAddr pIdx).toNat; omega))]
    dsimp only [slot]; omega
  let R7cc := ptsToUninit (slot - 3#64) 1 ∗ ptsToUninit (slot - 2#64) 2 ∗ F
  have hgo7cc : ∀ (rb_c : MachineRegs) (c : Nat), Post7b8Frame rb0 rb_in rb_c → c < 256 →
      rb_c.x0 = slot → rb_c.x1 = rb.x1 → rb_c.x2 = BitVec.ofNat 64 c → rb_c.x3 = 0#64 →
      rb_c.x4 = rb.x4 → rb_c.x5 = rb.x5 → rb_c.x8 = rb.x8 → rb_c.x9 = 0#64 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x7cc#64)
        (ctx ∗ regsOwn rb_c ∗ ptsTo (slot - 4#64) .full [0#8] ∗ R7cc) post := by
    intro rb_c c hfc hc_lt h0 h1 h2 h3 h4 h5 h8 h9
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_c, h0, h2, h3, h9]
    sym_steps 3
    have hsx_c : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c)) = BitVec.ofNat 64 c := by
      have hmsb : (BitVec.truncate 32 (BitVec.ofNat 64 c)).msb = false := by
        rw [BitVec.msb_eq_false_iff_two_mul_lt]
        simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]
        omega
      rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64), Nat.mod_eq_of_lt (by omega : c < 2 ^ 32)]
    rw [hsx_c]
    sym_branch hhs
    · sym_branch hz2
      · refine reaches_bind_regs_nested fun rb' hrb' => Reaches.mono_pre (by dsimp only [R7cc, slot]; sep_frame)
          (hcont rb' (by rw [hrb']; exact ⟨⟨hfc.simd.sp_eq, hfc.simd.d8_eq, hfc.simd.d9_eq, hfc.simd.d10_eq, hfc.simd.d11_eq, hfc.simd.d12_eq, hfc.simd.d13_eq, hfc.simd.d14_eq, hfc.simd.d15_eq⟩, hfc.x19_eq, hfc.x20_eq, hfc.x21_eq, hfc.x22_eq, hfc.x23_eq, hfc.x24_eq, hfc.x28_eq⟩)
            (by rw [hrb']) (by rw [hrb', h1]) (by rw [hrb', h4]) (by rw [hrb', h5]) (by rw [hrb']; rfl) (by rw [hrb', h8]))
      · exfalso
        have hle0 : BitVec.ofNat 64 c ≤ 0#64 := by simpa [BitVec.le_def] using hhs
        have hc_z : c = 0 := by have := BitVec.le_def.mp hle0; simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)] at this; omega
        subst hc_z; simp at hz2
    · sym_steps 6
      simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.and_zero]
      sym_steps 6
      exact reaches_bind_regs_nested fun rb' hrb' => Reaches.mono_pre (by dsimp only [R7cc, slot]; sep_frame)
        (hcont rb' (by rw [hrb']; exact ⟨⟨hfc.simd.sp_eq, hfc.simd.d8_eq, hfc.simd.d9_eq, hfc.simd.d10_eq, hfc.simd.d11_eq, hfc.simd.d12_eq, hfc.simd.d13_eq, hfc.simd.d14_eq, hfc.simd.d15_eq⟩, hfc.x19_eq, hfc.x20_eq, hfc.x21_eq, hfc.x22_eq, hfc.x23_eq, hfc.x24_eq, hfc.x28_eq⟩)
          (by rw [hrb']) (by rw [hrb', h1]) (by rw [hrb', h4]) (by rw [hrb', h5]) (by rw [hrb']) (by rw [hrb', h8]))
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsToUninit (slot - 3#64) 1 ∗
      (ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 2#64) 2 ∗ F)) (by dsimp only [slot]; sep_frame) ?_
  let inst7b8 : Instr := .ldr .W32 .B8 false (.gpr 6#5) (.UnscaledOffset (.gpr 0#5) (-3#64))
  have hdec7b8 : Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x7b8) = some inst7b8 := by
    have hw : word32OfBytesLE alloc_slotAtom.bytes 0x7b8 = 0x385fd006#32 := by decide +kernel
    rw [hw]; decide
  have had7b8 : AtomSep.evalMemReadAddr? (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 0x7b8)
      inst7b8 rb = some (slot - 3#64, 1) := by
    dsimp only [inst7b8, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
    change some (rb.x0 + (-3#64), 1) = _; rw [hx0, ← BitVec.sub_eq_add_neg]
  refine step_noReloc_read_uninit deps hcode (off := 0x7b8) (inst := inst7b8)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec7b8 rfl had7b8 ?_
  intro bs1 hbs1
  match bs1, hbs1 with
  | [b3], _ =>
    refine ⟨_, rfl, ?_⟩
    rw [BitVec.add_assoc]
    dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure, MachineRegs.writeReg, MachineRegs.writeGpr]
    sym_branch hb3_z
    · refine reaches_bind_regs_nested fun rb_c hrb_c => Reaches.mono_pre (by dsimp only [R7cc]; sep_frame)
        (hgo7cc rb_c c0 (by rw [hrb_c]; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq, hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩, hf.x19_eq, hf.x20_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x28_eq⟩)
          hc0 (by rw [hrb_c, hx0]) (by rw [hrb_c]) (by rw [hrb_c, hx2]) (by rw [hrb_c, hx3])
          (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c, hx9]))
    · refine reaches_bind_regs_nested fun rb_7c0 hrb_7c0 => ?_
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_7c0 ∗ ptsToUninit (slot - 2#64) 2 ∗
          (ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 3#64) 1 ∗ F)) (by sep_frame) ?_
      let inst7c0 : Instr := .ldr .W32 .H16 false (.gpr 2#5) (.UnscaledOffset (.gpr 0#5) (-2#64))
      have hdec7c0 : Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x7c0) = some inst7c0 := by
        have hw : word32OfBytesLE alloc_slotAtom.bytes 0x7c0 = 0x785fe002#32 := by decide +kernel
        rw [hw]; decide
      have had7c0 : AtomSep.evalMemReadAddr? (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 0x7c0)
          inst7c0 rb_7c0 = some (slot - 2#64, 2) := by
        dsimp only [inst7c0, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
        change some (rb_7c0.x0 + (-2#64), 2) = _; rw [hrb_7c0, hx0, ← BitVec.sub_eq_add_neg]
      refine step_noReloc_read_uninit deps hcode (off := 0x7c0) (inst := inst7c0)
        (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec7c0 rfl had7c0 ?_
      intro bs2 hbs2
      match bs2, hbs2 with
      | [lo, hi], _ =>
        refine ⟨_, rfl, ?_⟩
        rw [BitVec.add_assoc]
        dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure, MachineRegs.writeReg, MachineRegs.writeGpr]
        sym_steps 2
        refine reaches_bind_regs_nested fun rb_c hrb_c => ?_
        have hc_lt : rb_c.x2.toNat < 256 := by
          rw [hrb_c]; dsimp only [BitVec.zeroExtend, BitVec.truncate]
          simp only [BitVec.setWidth_and, BitVec.toNat_setWidth, BitVec.toNat_and]
          change _ &&& 255 < 256
          rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have hx2_eq : rb_c.x2 = BitVec.ofNat 64 rb_c.x2.toNat :=
          BitVec.eq_of_toNat_eq (by simp)
        exact Reaches.mono_pre (by dsimp only [R7cc]; sep_frame)
          (hgo7cc rb_c rb_c.x2.toNat
            (by rw [hrb_c, hrb_7c0]; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq, hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩, hf.x19_eq, hf.x20_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x28_eq⟩)
            hc_lt (by rw [hrb_c, hrb_7c0, hx0]) (by rw [hrb_c, hrb_7c0]) hx2_eq (by rw [hrb_c, hrb_7c0, hx3])
            (by rw [hrb_c, hrb_7c0]) (by rw [hrb_c, hrb_7c0]) (by rw [hrb_c, hrb_7c0]) (by rw [hrb_c, hrb_7c0, hx9]))

theorem step_82c_to_8a0 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb_in rb : MachineRegs} {pg : Pure.GroupDesc} {m : BitVec 64}
    {gid pSc pIdx cnt : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hf : Post7b8Frame rb0 rb_in rb) (hpSc : pSc ≤ 23) (hpIdx : pIdx < 32)
    (hcnt31 : cnt ≤ 31) (hpg_str : pg.stride = Pure.sizeClassStride pSc)
    (hga_al : pg.groupAddr.toNat % 16 = 0)
    (hsl_lo : 4 ≤ (pg.slotAddr pIdx).toNat) (hsl_hi : (pg.slotAddr pIdx).toNat < USER_VA_LIMIT)
    (hm_al : m.toNat % 8 = 0) (hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = pg.slotAddr pIdx) (hx1 : rb.x1 = BitVec.ofNat 64 pIdx)
    (hx4 : rb.x4 = pg.groupAddr + 16#64) (hx5 : rb.x5 = BitVec.ofNat 64 (pg.stride - 4))
    (hx6 : rb.x6 = 0#64) (hx8 : rb.x8 = pg.slotEndAddr pIdx)
    (hx19 : rb_in.x19 = m) (hx20 : rb_in.x20 = BitVec.ofNat 64 cnt)
    (hcont : ∀ (rb' : MachineRegs) (w_flags0 : BitVec 64),
      Post7b8Frame rb0 rb_in rb' → (w_flags0 &&& 0xfffffffffffff000#64) = 0#64 →
      rb'.x0 = pg.slotAddr pIdx → rb'.x1 = pg.slotAddr pIdx + 12#64 →
      rb'.x2 = 0#64 → rb'.x3 = BitVec.ofNat 64 (cnt + 1) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a0#64)
        (ctx ∗ regsOwn rb' ∗ slotSep pg (.nestedGroup gid (pg.stride - 4) 0, pIdx) ∗
          ptsToU64 (m + 32#64) .full w_flags0 ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x82c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (pg.slotAddr pIdx - 4#64) .full [0#8] ∗
        ptsToUninit (pg.slotAddr pIdx - 3#64) 1 ∗ ptsToUninit (pg.slotAddr pIdx - 2#64) 2 ∗
        ptsToUninit (m + 32#64) 8 ∗ F) post := by
  let slot := pg.slotAddr pIdx
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hpSc48 : pSc < 48 := by omega
  have hstr_lo : 16 ≤ pg.stride := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).1
  have hstr_hi : pg.stride ≤ 131056 := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).2
  have hstr_mod16 : pg.stride % 16 = 0 := by rw [hpg_str]; dsimp only [Pure.sizeClassStride, Pure.UNIT]; omega
  have hmul : pIdx * pg.stride ≤ 31 * 131056 := Nat.mul_le_mul (by omega) hstr_hi
  have hm2 : (pIdx * pg.stride) % 2 = 0 := by rw [Nat.mul_mod, show pg.stride % 2 = 0 by omega, Nat.mul_zero]
  have hsl_al2 : slot.toNat % 2 = 0 := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    have hsl_tn := hsl_hi; unfold Pure.GroupDesc.slotAddr at hsl_tn
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + pIdx * pg.stride < 2 ^ 64)] at hsl_tn ⊢
    by_cases hov : pg.groupAddr.toNat + (16 + pIdx * pg.stride) < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov]; omega
    · have hlt2 : pg.groupAddr.toNat + (16 + pIdx * pg.stride) < 2 ^ 64 + 2 ^ 64 := by
        have := pg.groupAddr.isLt; omega
      have hmod : (pg.groupAddr.toNat + (16 + pIdx * pg.stride)) % 2 ^ 64 =
          pg.groupAddr.toNat + (16 + pIdx * pg.stride) - 2 ^ 64 := by omega
      rw [hmod]; omega
  have hslm3_al : (slot - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by dsimp only [slot]; change 3 ≤ (pg.slotAddr pIdx).toNat; omega))]
    change (pg.slotAddr pIdx).toNat - 3 + 1 ≤ 2 ^ 64; omega
  have hslm2_al : (slot - 2#64).toNat % 2 = 0 ∧ (slot - 2#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by dsimp only [slot]; change 2 ≤ (pg.slotAddr pIdx).toNat; omega))]
    change (slot.toNat - 2) % 2 = 0 ∧ (pg.slotAddr pIdx).toNat - 2 + 2 ≤ 2 ^ 64
    exact ⟨by omega, by omega⟩
  have hm32_al : (m + 32#64).toNat % 8 = 0 ∧ (m + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m.toNat + 32 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hsub_sl : slot - (pg.groupAddr + 16#64) = BitVec.ofNat 64 (pIdx * pg.stride) := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    change ((pg.groupAddr + 16#64) + BitVec.ofNat 64 (pIdx * pg.stride)) - (pg.groupAddr + 16#64) = _
    rw [BitVec.add_comm (pg.groupAddr + 16#64), BitVec.add_sub_cancel]
  have hsub_end : pg.slotEndAddr pIdx - slot = BitVec.ofNat 64 (pg.stride - 4) := by
    dsimp only [slot]; unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr
    have heq_n : 12 + (pIdx + 1) * pg.stride = (16 + pIdx * pg.stride) + (pg.stride - 4) := by
      rw [Nat.succ_mul]; omega
    rw [heq_n, BitVec.ofNat_add, ← BitVec.add_assoc,
      BitVec.add_comm (pg.groupAddr + BitVec.ofNat 64 (16 + pIdx * pg.stride)), BitVec.add_sub_cancel]
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hx19_rb : rb.x19 = m := hf.x19_eq.trans hx19
  have hx20_rb : rb.x20 = BitVec.ofNat 64 cnt := hf.x20_eq.trans hx20
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx1, hx4, hx5, hx6, hx8, hx19_rb, hx20_rb]
  sym_steps 4
  rw [hsub_sl, hsub_end]
  sym_steps 10
  refine reaches_bind_regs_nested fun rb_884 hrb_884 => ?_
  have hb878_eq : BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pIdx)) &&& 1095216660735#64)) &&&
              133143986207#64))) = BitVec.ofNat 8 (pIdx % 32) :=
    (by decide : ∀ k : Fin 32,
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 +
            BitVec.truncate 32
              (BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) &&& 1095216660735#64)) &&&
                133143986207#64))) = BitVec.ofNat 8 (k.val % 32)) ⟨pIdx, hpIdx⟩
  -- Keep the exact pre-884 frame by simplifying the byte written at `0x878`:
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_884 ∗ ptsToUninit (m + 32#64) 8 ∗
      (ptsTo (slot - 4#64) .full [0#8] ∗
        ptsTo (slot - 3#64) .full [BitVec.ofNat 8 (pIdx % 32)] ∗
        ptsTo (slot - 2#64) .full (leBytes16 (BitVec.truncate 16 (BitVec.ofNat 64 (pIdx * pg.stride) >>> 4))) ∗ F))
    (by dsimp only [slot]; rw [hb878_eq]; sep_frame) ?_
  let inst884 : Instr := .ldr .W64 .X64 false (.gpr 4#5) (.Offset (.gpr 19#5) 32#64)
  have hdec884 : Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x884) = some inst884 := by
    have hw : word32OfBytesLE alloc_slotAtom.bytes 0x884 = 0xf9401264#32 := by decide +kernel
    rw [hw]; decide
  have had884 : AtomSep.evalMemReadAddr? (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 0x884)
      inst884 rb_884 = some (m + 32#64, 8) := by
    dsimp only [inst884, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
    change some (rb_884.x19 + 32#64, 8) = _; rw [hrb_884]
  refine step_noReloc_read_uninit deps hcode (off := 0x884) (inst := inst884)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec884 rfl had884 ?_
  intro bs8 _hbs8; refine ⟨_, rfl, ?_⟩
  rw [BitVec.add_assoc]
  dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure, MachineRegs.writeReg, MachineRegs.writeGpr]
  refine reaches_bind_regs_nested fun rb_888 hrb_888 => ?_
  have hx0_888 : rb_888.x0 = slot := by rw [hrb_888, hrb_884]; rfl
  have hx4_888 : rb_888.x4 = AtomSep.decodeMemSizedPure .X64 false bs8 0 := by rw [hrb_888]; rfl
  have hx19_888 : rb_888.x19 = m := by rw [hrb_888, hrb_884]; rfl
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_888, hx0_888, hx4_888, hx19_888]
  sym_steps 6
  refine reaches_bind_regs_nested fun rb' hrb' => ?_
  let w_flags0 := (AtomSep.decodeMemSizedPure .X64 false bs8 0) &&& 0xfff#64
  have hw_hi : (w_flags0 &&& 0xfffffffffffff000#64) = 0#64 := by
    dsimp only [w_flags0]; rw [BitVec.and_assoc]; simp
  have hb3_eq : BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.ofNat 8 (pIdx % 32)) &&& 133143986207#64)) |||
            18446743803126611904#64))) =
      (BitVec.ofNat 8 (pIdx % 32)) ||| 0xc0#8 :=
    (by decide : ∀ k : Fin 32,
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.ofNat 8 (k.val % 32)) &&& 133143986207#64)) |||
              18446743803126611904#64))) =
      (BitVec.ofNat 8 (k.val % 32)) ||| 0xc0#8) ⟨pIdx, hpIdx⟩
  have hoff16_eq : BitVec.truncate 16 (BitVec.ofNat 64 (pIdx * pg.stride) >>> 4) =
      BitVec.ofNat 16 (pIdx * (pg.stride / 16)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : pIdx * pg.stride < 2 ^ 64), Nat.shiftRight_eq_div_pow]
    have hdiv16 : (pIdx * pg.stride) / 2 ^ 4 = pIdx * (pg.stride / 16) := by
      have hdiv : pg.stride = 16 * (pg.stride / 16) := by omega
      conv => lhs; rw [show (2 ^ 4 : Nat) = 16 from rfl, hdiv, ← Nat.mul_assoc, Nat.mul_comm pIdx 16, Nat.mul_assoc]
      exact Nat.mul_div_right _ (by decide : 0 < 16)
    rw [hdiv16]
  have hcnt_add1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt) + BitVec.truncate 32 1#64) =
      BitVec.ofNat 64 (cnt + 1) :=
    (by decide : ∀ c : Fin 32,
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 c.val) + BitVec.truncate 32 1#64) =
      BitVec.ofNat 64 (c.val + 1)) ⟨cnt, by omega⟩
  have hf' : Post7b8Frame rb0 rb_in rb' := by
    rw [hrb', hrb_888, hrb_884]
    exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq, hf.simd.d11_eq,
      hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
      hx19.symm, hx20.symm, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x28_eq⟩
  refine Reaches.mono_pre ?_
    (hcont rb' w_flags0 hf' hw_hi (by rw [hrb'])
      (by rw [hrb', hrb_888, hrb_884]; rfl) (by rw [hrb', hrb_888, hrb_884]; rfl)
      (by rw [hrb', hrb_888, hrb_884]; exact hcnt_add1))
  have hreasm := nestedSlot_reassemble pg gid pIdx
  dsimp only at hreasm; dsimp only [slot, w_flags0]
  rw [← hreasm, ← ptsToU64, hb3_eq, hoff16_eq]
  sep_frame

/-! ## 2. Child Slot Canary Loop + Final End-Canary Store (`0x8a0 .. 0x8bc -> 0x4a4`) -/

private theorem newGroupBodyTailSep_nested_lt {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hmp0 : childG.mapPages = 0)
    (hlt : 12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes) :
    let cnt := childG.lastIdx + 1
    let endAll := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)
    (sepList (slotSep childG) childG.slots.zipIdx ∗
      ptsTo endAll .full [0#8] ∗
      ptsToUninit (endAll + 1#64) (childG.nestedBytes - (13 + cnt * childG.stride))) =
    newGroupBodyTailSepAt vg childG := by
  unfold newGroupBodyTailSepAt
  simp [isTrimmedSingleMmapGroup, hmp0, hlt]

private theorem newGroupBodyTailSep_nested_ge {vg : VaGranularity} (childG : Pure.GroupDesc)
    (hmp0 : childG.mapPages = 0)
    (hnlt : ¬(12 + (childG.lastIdx + 1) * childG.stride < childG.nestedBytes)) :
    sepList (slotSep childG) childG.slots.zipIdx = newGroupBodyTailSepAt vg childG := by
  unfold newGroupBodyTailSepAt
  simp [isTrimmedSingleMmapGroup, hmp0, hnlt]

theorem step_8a0_to_4a4_nested {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb : MachineRegs}
    {st3 : Pure.MallocngState} {pPos pIdx sc cnt : Nat} {m : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hinv3 : Pure.MallocngStateInv st3)
    (hpPos : pPos < st3.groups.length)
    (hpIdx : pIdx < (st3.groups[pPos]'hpPos).slots.length)
    (hf : Post7b8Frame rb0 rb_in rb)
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (hcnt31 : cnt ≤ 31)
    (hpg_str_hi : (st3.groups[pPos]'hpPos).stride ≤ 131056)
    (hva_end : ((st3.groups[pPos]'hpPos).slotAddr pIdx).toNat + ((st3.groups[pPos]'hpPos).stride - 4) < USER_VA_LIMIT)
    (hfit : 12 + cnt * Pure.sizeClassStride sc ≤ (st3.groups[pPos]'hpPos).stride - 4)
    (hx0 : rb.x0 = (st3.groups[pPos]'hpPos).slotAddr pIdx)
    (hx1 : rb.x1 = (st3.groups[pPos]'hpPos).slotAddr pIdx + 12#64)
    (hx2 : rb.x2 = 0#64) (hx3 : rb.x3 = BitVec.ofNat 64 (cnt + 1))
    (hx20 : rb_in.x20 = BitVec.ofNat 64 cnt)
    (hx24 : rb_in.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hcont : ∀ rb' : MachineRegs,
      let pg := st3.groups[pPos]'hpPos
      let pg' : Pure.GroupDesc := { pg with
        availMask := Pure.popLowestBit32 pg.availMask
        slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
      let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
      CanaryLoopFrame rb0 rb rb' →
      rb'.x0 = childG.groupAddr →
      rb'.x1 = BitVec.ofNat 64 (cnt - 1) → rb'.x2 = BitVec.ofNat 64 (cnt - 1) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x4a4#64)
        (ctx ∗ regsOwn rb' ∗ sepList (groupSepAt vg) (st3.groups.set pPos pg') ∗
          ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
          ptsToUninit (childG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg childG ∗ F) post) :
    let pg := st3.groups[pPos]'hpPos
    let pg_pop : Pure.GroupDesc := { pg with availMask := Pure.popLowestBit32 pg.availMask }
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a0#64)
      (ctx ∗ regsOwn rb ∗
        slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
        ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) ∗
        groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F) post := by
  intro pg pg_pop
  change pg.stride ≤ 131056 at hpg_str_hi
  change (pg.slotAddr pIdx).toNat + (pg.stride - 4) < USER_VA_LIMIT at hva_end
  change 12 + cnt * Pure.sizeClassStride sc ≤ pg.stride - 4 at hfit
  change rb.x0 = pg.slotAddr pIdx at hx0
  change rb.x1 = pg.slotAddr pIdx + 12#64 at hx1
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  let pg' : Pure.GroupDesc := { pg with
    availMask := Pure.popLowestBit32 pg.availMask
    slots := pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) }
  let childG := Pure.mkNestedChildGroup st3 pg pIdx 0 m sc (cnt - 1) (pg.stride - 4)
  have hc_ga : childG.groupAddr = pg.slotAddr pIdx := by
    dsimp only [childG, Pure.mkNestedChildGroup]
    rw [show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  have hc_str : childG.stride = Pure.sizeClassStride sc := by
    dsimp only [Pure.GroupDesc.stride, Pure.groupStride, childG, Pure.mkNestedChildGroup]
    simp [hsc]
  have hc_str_lo : 16 ≤ childG.stride := by rw [hc_str]; exact (Pure.sizeClassStride_bounds hsc).1
  have hc_cnt : childG.lastIdx + 1 = cnt := by dsimp only [childG, Pure.mkNestedChildGroup]; omega
  have hc_slots : childG.slots = List.replicate cnt (.free none) := by
    dsimp only [childG, Pure.mkNestedChildGroup]; rw [show cnt - 1 + 1 = cnt by omega]
  have hfit_c : 12 + cnt * childG.stride ≤ pg.stride - 4 := by rw [hc_str]; exact hfit
  have hva_c : childG.groupAddr.toNat + 12 + cnt * childG.stride < USER_VA_LIMIT := by
    rw [hc_ga]; omega
  let endAll := childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride)
  have hend_al : endAll.toNat + 1 ≤ 2 ^ 64 := by
    dsimp only [endAll]; rw [hc_ga, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + cnt * childG.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pg.slotAddr pIdx).toNat + (12 + cnt * childG.stride) < 2 ^ 64)]
    omega
  have hsplit_body : ptsToUninit (pg.slotAddr pIdx) (pg.stride - 4) =
      (ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗
        ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride)) (cnt * childG.stride) ∗
        ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride))) := by
    rw [← hc_ga]
    conv => lhs; rw [show pg.stride - 4 =
      8 + (1 + (3 + (cnt * childG.stride + ((pg.stride - 4) - (12 + cnt * childG.stride))))) by omega]
    rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
    change ptsToUninit childG.groupAddr 8 ∗ (ptsToUninit (childG.groupAddr + 8#64) 1 ∗
      (ptsToUninit (childG.groupAddr + 8#64 + 1#64) 3 ∗
        (ptsToUninit (childG.groupAddr + 8#64 + 1#64 + 3#64) (cnt * childG.stride) ∗
          ptsToUninit (childG.groupAddr + 8#64 + 1#64 + 3#64 + BitVec.ofNat 64 (cnt * childG.stride)) _))) = _
    have ha9 : childG.groupAddr + 8#64 + 1#64 = childG.groupAddr + 9#64 := by rw [BitVec.add_assoc]; rfl
    have ha12 : childG.groupAddr + 9#64 + 3#64 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) := by
      simp only [Nat.zero_mul, Nat.add_zero, BitVec.add_assoc]; rfl
    have haEnd : childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) + BitVec.ofNat 64 (cnt * childG.stride) =
        endAll := by dsimp only [endAll]; rw [bv64_add_ofNat_nb]; congr 2; omega
    rw [ha9, ha12, haEnd]
  have hf_rb : CanaryLoopFrame rb0 rb rb := ⟨hf.simd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hx1_0 : rb.x1 = childG.groupAddr + BitVec.ofNat 64 (12 + 0 * childG.stride) := by
    rw [hx1, hc_ga, Nat.zero_mul]
  have hx24_rb : rb.x24 = BitVec.ofNat 64 childG.stride := by rw [hc_str]; exact hf.x24_eq.trans hx24
  have hx20_rb : rb.x20 = BitVec.ofNat 64 cnt := hf.x20_eq.trans hx20
  have hgo8a4 : ∀ rb2 : MachineRegs, CanaryLoopFrame rb0 rb rb2 →
      rb2.x2 = BitVec.ofNat 64 cnt → rb2.x3 = BitVec.ofNat 64 (cnt + 1) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a4#64)
        (ctx ∗ regsOwn rb2 ∗
          (sepList (groupSepAt vg) (st3.groups.set pPos pg') ∗
            ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
            ptsToUninit (childG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg childG ∗ F)) post := by
    intro rb2 hf2 hx2_2 hx3_2
    exact step_8a4_to_4a4 hcode hcnt2 hcnt31 hf2 hx2_2 hx3_2 hx20_rb fun rb' hf' hx1' hx2' =>
      Reaches.mono_pre (by sep_frame)
        (hcont rb' hf' (hf'.x0_eq.trans (hx0.trans hc_ga.symm)) hx1' hx2')
  rw [hsplit_body]
  refine Reaches.mono_pre (by sep_frame)
    (step_child_slot_canaries_8a0 hcode hcnt31 hc_str_lo hva_c cnt 0
      (ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
        ptsToUninit (childG.groupAddr + 9#64) 3 ∗
        ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) ∗
        slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
        groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F)
      rb (by omega) hf_rb hx1_0 hx2 hx3 hx24_rb fun rb1 hf1 hx1_1 hx2_1 hx3_1 _hx24_1 => ?_)
  have hparent_reasm :
      (slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
        groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗
        sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗
        groupTailSepAt vg pg ∗ sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos)) =
      sepList (groupSepAt vg) (st3.groups.set pPos pg') := by
    have hgrp := groupSepAt_replace_slot (vg := vg) pg_pop pIdx hpIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0)
    have hset := sepList_set (groupSepAt vg) st3.groups pPos hpPos pg'
    have heq_pg' : { pg_pop with slots := pg_pop.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) } = pg' := rfl
    rw [heq_pg'] at hgrp
    change (slotSep pg_pop (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
      groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg_pop ∗
      sepList (slotSep pg_pop) (Pure.eraseAt pg_pop.slots.zipIdx pIdx) ∗
      groupTailSepAt vg pg_pop ∗ sepList (groupSepAt vg) (st3.groups.take pPos ++ st3.groups.drop (pPos + 1))) = _
    rw [← hset, ← hgrp]; ac_rfl
  have hslots_eq : sepList (slotSep childG) ((List.replicate cnt (Pure.SlotStatus.free none)).zipIdx 0) =
      sepList (slotSep childG) childG.slots.zipIdx := by rw [hc_slots]
  rw [hslots_eq]
  by_cases hlt : 12 + cnt * childG.stride < pg.stride - 4
  · have hsp_tail : ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) =
        (ptsToUninit endAll 1 ∗ ptsToUninit (endAll + 1#64) ((pg.stride - 4) - (13 + cnt * childG.stride))) := by
      conv => lhs; rw [show (pg.stride - 4) - (12 + cnt * childG.stride) =
        1 + ((pg.stride - 4) - (13 + cnt * childG.stride)) by omega]
      exact ptsToUninit_add (by omega)
    rw [hsp_tail]
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx1_1]
    sym_steps 1
    refine reaches_bind_regs_nested fun rb2 hrb2 => ?_
    have hf2 : CanaryLoopFrame rb0 rb rb2 := by
      rw [hrb2]; exact ⟨⟨hf1.simd.sp_eq, hf1.simd.d8_eq, hf1.simd.d9_eq, hf1.simd.d10_eq,
        hf1.simd.d11_eq, hf1.simd.d12_eq, hf1.simd.d13_eq, hf1.simd.d14_eq, hf1.simd.d15_eq⟩,
        hf1.x0_eq, hf1.x19_eq, hf1.x20_eq, hf1.x21_eq, hf1.x22_eq, hf1.x23_eq, hf1.x28_eq⟩
    have htail_eq := newGroupBodyTailSep_nested_lt (vg := vg) childG rfl (by rw [hc_cnt]; exact hlt)
    dsimp only at htail_eq; rw [hc_cnt] at htail_eq
    refine Reaches.mono_pre ?_ (hgo8a4 rb2 hf2 (by rw [hrb2]; exact hx2_1) (by rw [hrb2]; exact hx3_1))
    rw [← htail_eq, ← hparent_reasm]; dsimp only [endAll, childG, Pure.mkNestedChildGroup]; sep_frame
  · have heq_fit : 12 + cnt * childG.stride = pg.stride - 4 := by omega
    have hzero_tail : ptsToUninit endAll ((pg.stride - 4) - (12 + cnt * childG.stride)) = emp := by
      rw [heq_fit, Nat.sub_self, ptsToUninit_zero]
    have hend_slot : pg.slotEndAddr pIdx = endAll := by
      dsimp only [endAll]; rw [hc_ga, heq_fit]
      unfold Pure.GroupDesc.slotEndAddr Pure.GroupDesc.slotAddr
      rw [bv64_add_ofNat_nb]; congr 2; rw [Nat.succ_mul]; omega
    obtain ⟨Rest, hRest⟩ := slotEndCanary_extract (vg := vg) hinv3 hpPos hpIdx
    have hRestF : (sepList (slotSep pg) (Pure.eraseAt pg.slots.zipIdx pIdx) ∗ groupTailSepAt vg pg ∗
        sepList (groupSepAt vg) (Pure.eraseAt st3.groups pPos) ∗ F) =
        (ptsTo (pg.slotEndAddr pIdx) .full [0#8] ∗ Rest ∗ F) :=
      Eq.trans (by dsimp only [pg]; ac_rfl) (Eq.trans (congrArg (· ∗ F) hRest) (by dsimp only [pg]; ac_rfl))
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ ptsTo endAll .full [0#8] ∗
        (sepList (slotSep childG) childG.slots.zipIdx ∗
          ptsToUninit childG.groupAddr 8 ∗ ptsToUninit (childG.groupAddr + 8#64) 1 ∗
          ptsToUninit (childG.groupAddr + 9#64) 3 ∗
          slotSep pg (.nestedGroup st3.nextGroupId (pg.stride - 4) 0, pIdx) ∗
          groupMetaOnlySep pg_pop ∗ groupHdrOnlySep pg ∗ Rest ∗ F))
      (by rw [hzero_tail, hRestF, hend_slot]; sep_frame) ?_
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx1_1]
    sym_steps 1
    refine reaches_bind_regs_nested fun rb2 hrb2 => ?_
    have hf2 : CanaryLoopFrame rb0 rb rb2 := by
      rw [hrb2]; exact ⟨⟨hf1.simd.sp_eq, hf1.simd.d8_eq, hf1.simd.d9_eq, hf1.simd.d10_eq,
        hf1.simd.d11_eq, hf1.simd.d12_eq, hf1.simd.d13_eq, hf1.simd.d14_eq, hf1.simd.d15_eq⟩,
        hf1.x0_eq, hf1.x19_eq, hf1.x20_eq, hf1.x21_eq, hf1.x22_eq, hf1.x23_eq, hf1.x28_eq⟩
    have htail_eq := newGroupBodyTailSep_nested_ge (vg := vg) childG rfl (by rw [hc_cnt]; exact hlt)
    refine Reaches.mono_pre ?_ (hgo8a4 rb2 hf2 (by rw [hrb2]; exact hx2_1) (by rw [hrb2]; exact hx3_1))
    have hb0 : BitVec.truncate 8 0#64 = 0#8 := rfl
    try rw [hb0]
    rw [← htail_eq, ← hparent_reasm, hRest, hend_slot]; sep_frame

end VerifiedLibraries.Mallocng

end
