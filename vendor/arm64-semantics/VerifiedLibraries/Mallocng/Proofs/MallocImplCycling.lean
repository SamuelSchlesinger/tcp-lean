/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplFast

/-!
# Shared `__unlock`, `get_stride`, & Slot-Offset Cycling (`0x19c .. 0x3c4`, `MallocImplCycling`)

Verifies the first two stages of the shared `__libc_malloc_impl` tail (`0x19c .. 0x3c4`) shared by
both the slotted path (`sc < 48`) and the individual-`mmap` path (`sc = 63`):
1. `step_unlock_stride_19c_to_344`: `__unlock(&__malloc_lock)` and `get_stride(g)` (`0x19c .. 0x344`),
2. `step_cycling_344_to_3c4`: slot-offset cycling & power-of-two mask reduction (`0x344 .. 0x3c4`),
   including uninitialized header reads via `slotSep_free_bupd_uninit` + `step_noReloc_read_uninit`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `__unlock` & `get_stride` (`0x19c .. 0x344`) -/

theorem step_unlock_stride_19c_to_344_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat} {g : Pure.GroupDesc}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx22 : rb.x22 = g.metaAddr)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hcont : ∀ rb' : MachineRegs,
      MallocImplFrame rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x22 = g.metaAddr → rb'.x23 = rb.x23 →
      rb'.x4 = BitVec.ofNat 64 g.stride →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
        (ctx ∗ regsOwn rb' ∗
          mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
        post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
      post := by
  let sp' := rb0.sp - 0x50#64
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_al16 hsp0 (by omega)
  have hunl : AbiCallOk onExit (pl.symAddr "__unlock") ctx (unlockNoopSpec .full) :=
    AbiCallOk.mono_ctx hdeps (deps.unlock_ok .full)
  have hven := hpl.ven_mi_unlock1
  have hm32_al : (g.metaAddr + 32#64).toNat % 8 = 0 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hadd : (g.metaAddr + 32#64).toNat = g.metaAddr.toNat + 32 := by bv_omega
    omega
  have hm32_bnd8 : (g.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    bv_omega
  unfold mallocImplStackSep
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq, hx24, hx22]
  sym_step
  rw [add_pageOf_lo12Of, hpl.sym_malloc_lock]
  sym_call hunl
  have h_go32c : ∀ (rb_c : MachineRegs) (hfc : MallocImplFrame rb0 rb_c)
      (_ : rb_c.x19 = rb.x19) (_ : rb_c.x20 = rb.x20) (_ : rb_c.x21 = rb.x21)
      (_ : rb_c.x22 = g.metaAddr) (_ : rb_c.x23 = rb.x23)
      (hsc48 : g.sc < 48) (hstr : g.stride = Pure.sizeClassStride g.sc),
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x32c#64)
        (ctx ∗ regsOwn rb_c ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          (mallocImplStackSep rb0 sp' stackNeed ∗
            ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ F))
        post := by
    intro rb_c hfc h19 h20 h21 h22 h23 hsc48 hstr
    refine step_stride_32c_to_344 hcode hsc_ro h22 hm_al hm_bnd hsc48 hstr ?_
    intro rb' hsp' h19' h20' h21' h22' h23' _ _ h26' h27' h28' _ _ hsimd' hx4
    have hf' : MallocImplFrame rb0 rb' :=
      ⟨hsp'.trans hfc.sp_eq, h26'.trans hfc.x26_eq, h27'.trans hfc.x27_eq, h28'.trans hfc.x28_eq,
        by rw [hsimd']; exact hfc.d8_eq, by rw [hsimd']; exact hfc.d9_eq,
        by rw [hsimd']; exact hfc.d10_eq, by rw [hsimd']; exact hfc.d11_eq,
        by rw [hsimd']; exact hfc.d12_eq, by rw [hsimd']; exact hfc.d13_eq,
        by rw [hsimd']; exact hfc.d14_eq, by rw [hsimd']; exact hfc.d15_eq⟩
    refine Reaches.mono_pre ?_
      (hcont rb' hf' (h19'.trans h19) (h20'.trans h20) (h21'.trans h21) h22' (h23'.trans h23) hx4)
    sep_frame
  rw [mi_ptsToU64_eq_u8_rest (g.metaAddr + 32#64)]
  sym_steps 2
  refine reaches_bind_regs fun rb_ac hrb_ac => ?_
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_ac ∗
      ptsToU64 (g.metaAddr + 32#64) .full
        (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      mallocImplStackSep rb0 sp' stackNeed ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗ F)
    (by unfold mallocImplStackSep; rw [mi_ptsToU64_eq_u8_rest (g.metaAddr + 32#64)]; sep_frame) ?_
  rw [hrb_ac]
  sym_branch hlast_nz
  · have hl_ne : g.lastIdx ≠ 0 := by
      intro hl0
      have heq := mi_packMetaFlags_lo8_and1f (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hlast
      rw [heq, hl0] at hlast_nz; simp at hlast_nz
    have hsc48 : g.sc < 48 := by rcases hsc_cases with h | ⟨_, h0, _⟩; exact h; exact absurd h0 hl_ne
    have hstr : g.stride = Pure.sizeClassStride g.sc :=
      Pure.groupStride_multi_slot hsc48 (Or.inl hl_ne)
    refine reaches_bind_regs fun rb_c hrb_c => ?_
    refine Reaches.mono_pre ?_
      (h_go32c rb_c (by rw [hrb_c]; exact ⟨rfl, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
          hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
          hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩)
        (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c])
        hsc48 hstr)
    unfold mallocImplStackSep; sep_frame
  · have hl_eq : g.lastIdx = 0 := by
      have heq := mi_packMetaFlags_lo8_and1f (freeable := g.freeable) (sc := g.sc) (mapPages := g.mapPages) hlast
      have hz : (BitVec.ofNat 64 g.lastIdx == 0#64) = true := by
        rw [← heq]; simpa using hlast_nz
      have hv := congrArg BitVec.toNat (eq_of_beq hz)
      simp [Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at hv; exact hv
    sym_steps 2
    sym_branch hmp_z
    · have hmp0 : g.mapPages = 0 := by
        have heq := packMetaFlags_and_hi52 (lastIdx := g.lastIdx) (freeable := g.freeable) (sc := g.sc) hmp52
        have hz : (BitVec.ofNat 64 (g.mapPages * 4096) == 0#64) = true := by
          rw [← heq]; simpa using hmp_z
        have hv := congrArg BitVec.toNat (eq_of_beq hz)
        simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at hv; omega
      have hsc48 : g.sc < 48 := by rcases hsc_cases with h | ⟨_, _, hpos⟩; exact h; omega
      have hstr : g.stride = Pure.sizeClassStride g.sc :=
        Pure.groupStride_multi_slot hsc48 (Or.inr hmp0)
      refine reaches_bind_regs fun rb_c hrb_c => ?_
      refine Reaches.mono_pre ?_
        (h_go32c rb_c (by rw [hrb_c]; exact ⟨rfl, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
            hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
            hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩)
          (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c]) (by rw [hrb_c])
          hsc48 hstr)
      unfold mallocImplStackSep; sep_frame
    · have hmp_pos : 0 < g.mapPages := by
        apply Nat.pos_of_ne_zero; intro h0
        have heq := packMetaFlags_and_hi52 (lastIdx := g.lastIdx) (freeable := g.freeable) (sc := g.sc) hmp52
        rw [heq, h0] at hmp_z; simp at hmp_z
      sym_steps 3
      refine reaches_bind_regs fun rb' hrb' => ?_
      have hx4 : rb'.x4 = BitVec.ofNat 64 g.stride := by
        have hstr_eq : g.stride = g.mapPages * 4096 - 16 := by
          unfold Pure.GroupDesc.stride Pure.groupStride
          simp [hl_eq, hmp_pos]
        rw [hrb', hstr_eq]
        dsimp only
        rw [packMetaFlags_and_hi52 hmp52]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
        simp [Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
      have hf' : MallocImplFrame rb0 rb' := by
        rw [hrb']; exact ⟨rfl, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
          hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
          hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩
      refine Reaches.mono_pre ?_
        (hcont rb' hf' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) hx4)
      unfold mallocImplStackSep; sep_frame

theorem step_unlock_stride_19c_to_344 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat} {g : Pure.GroupDesc}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx22 : rb.x22 = g.metaAddr)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hcont : ∀ rb' : MachineRegs,
      MallocImplFrame rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x22 = g.metaAddr → rb'.x23 = rb.x23 →
      rb'.x4 = BitVec.ofNat 64 g.stride →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
        (ctx ∗ regsOwn rb' ∗
          mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
        post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
      post :=
  step_unlock_stride_19c_to_344_at deps.toAtGib64.toCore hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hx24 hx22
    hm_al hm_bnd hlast hmp52 hsc_cases hcont

/-! ## 2. Slot-Offset Cycling & Mask Reduction (`0x344 .. 0x3c4`) -/

private def cycMaskNat (maxOff : Nat) : Nat :=
  let m1 := maxOff ||| (maxOff / 2)
  let m2 := m1 ||| (m1 / 4)
  m2 ||| (m2 / 16)

private theorem cycMaskNat_props {k : Nat} (hk : k < 256) :
    cycMaskNat k < 256 ∧ cycMaskNat k < 2 * (k + 1) := by
  have h16 : ∀ (hi lo : Fin 16),
      cycMaskNat (hi.val * 16 + lo.val) < 256 ∧
      cycMaskNat (hi.val * 16 + lo.val) < 2 * (hi.val * 16 + lo.val + 1) := by decide
  have h := h16 ⟨k / 16, by omega⟩ ⟨k % 16, by omega⟩
  dsimp only at h
  rwa [show (k / 16) * 16 + k % 16 = k by omega] at h

private theorem bv64_or_ofNat_lt256 {a b : Nat} (ha : a < 256) (hb : b < 256) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  have hor_lt : a ||| b < 256 := Nat.or_lt_two_pow (n := 8) ha hb
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_or, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]

private theorem bv64_lsr_ofNat_lt4096 {a s : Nat} (ha : a < 4096) :
    BitVec.ofNat 64 a >>> s = BitVec.ofNat 64 (a / 2 ^ s) := by
  have hdiv_lt : a / 2 ^ s ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a / 2 ^ s < 2 ^ 64)]

private theorem sxtw32_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hmsb : (BitVec.ofNat 32 n).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
  simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem step_cycling_37c_to_3c4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {g : Pure.GroupDesc}
    {idx req rawOff : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hraw : rawOff < 256)
    (hx0 : rb.x0 = g.slotAddr idx)
    (hx1 : rb.x1 = BitVec.ofNat 64 rawOff)
    (hx2 : rb.x2 = g.groupAddr + 16#64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (g.stride - 4 - req))
    (hx5 : rb.x5 = BitVec.ofNat 64 ((g.stride - 4 - req) / 16))
    (hx6 : rb.x6 = g.slotEndAddr idx)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hcont : ∀ (rb' : MachineRegs) (off : Nat),
      MallocImplFrame rb0 rb' →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      rb'.x0 = g.slotAddr idx →
      rb'.x1 = BitVec.ofNat 64 off →
      rb'.x2 = g.groupAddr + 16#64 →
      rb'.x4 = 0#64 →
      rb'.x6 = g.slotEndAddr idx →
      rb'.x20 = BitVec.ofNat 64 req →
      rb'.x22 = g.metaAddr →
      rb'.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
        (ctx ∗ regsOwn rb' ∗ ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x37c#64)
      (ctx ∗ regsOwn rb ∗ ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ F) post := by
  let slot := g.slotAddr idx
  let maxSlack := g.stride - 4 - req
  let maxOff := maxSlack / 16
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hga_pos : 0 < g.groupAddr.toNat := Nat.pos_of_ne_zero fun h0 =>
    hga_nz (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hmul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right g.stride (by omega)
  have hstr_le : g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hsl_tn : slot.toNat = g.groupAddr.toNat + (16 + idx * g.stride) := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]
  have hslm4_bnd : (slot - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slot.toNat; omega))]
    change (slot.toNat - 4) + 1 ≤ 2 ^ 64; omega
  have hmaxOff_lt2p64 : maxOff < 2 ^ 64 := by dsimp only [maxOff, maxSlack]; omega
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx1, hx2, hx3, hx5, hx6, hx20, hx22, hx23]
  -- 0x37c: ldurb w4, [x0, #-0x4]; 0x380: cbz w4, 0x390
  sym_step
  sym_branch hz4
  -- Taken -> 0x390; `x4 = 0#64`!
  -- 0x390: cmp x5, w1, sxtw; 0x394: b.hs 0x3c4
  sym_step
  rw [sxtw32_ofNat_lt2p31 (show rawOff < 2 ^ 31 by omega)]
  sym_branch hhs
  · -- `rawOff ≤ maxOff`: jump straight to `0x3c4`!
    have hle : rawOff ≤ maxOff := by
      have hge : BitVec.ofNat 64 rawOff ≤ BitVec.ofNat 64 maxOff := by
        simpa [BitVec.le_def] using hhs
      have htn := BitVec.le_def.mp hge
      simp [Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 64), Nat.mod_eq_of_lt hmaxOff_lt2p64] at htn
      exact htn
    refine reaches_bind_regs fun rb' hrb' => ?_
    refine Reaches.mono_pre (by sep_frame) (hcont rb' rawOff
      (by rw [hrb']; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
      (by omega) (by dsimp only [maxOff, maxSlack] at hle; omega)
      (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']; rfl) (by rw [hrb'])
      (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))
  · -- `maxOff < rawOff < 256`: power-of-two mask reduction `0x398 .. 0x3c0`!
    have hgt : maxOff < rawOff := by
      have hnle : ¬(BitVec.ofNat 64 rawOff ≤ BitVec.ofNat 64 maxOff) := by
        simpa [BitVec.le_def] using hhs
      have htn : ¬(rawOff ≤ maxOff) := fun h => hnle (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 64), Nat.mod_eq_of_lt hmaxOff_lt2p64]; exact h))
      omega
    have hmo_256 : maxOff < 256 := by omega
    have hms_4096 : maxSlack < 4096 := by dsimp only [maxOff] at hmo_256; omega
    have ⟨hm_256, hm_bnd⟩ := cycMaskNat_props hmo_256
    let m1 := maxOff ||| (maxOff / 2)
    let m2 := m1 ||| (m1 / 4)
    let m := cycMaskNat maxOff
    have hm1_256 : m1 < 256 := Nat.or_lt_two_pow (n := 8) hmo_256 (by omega)
    have hm2_256 : m2 < 256 := Nat.or_lt_two_pow (n := 8) hm1_256 (by omega)
    have hdiv32 : maxSlack / 2 ^ 5 = maxOff / 2 := by change maxSlack / 32 = (maxSlack / 16) / 2; omega
    sym_steps 4
    rw [bv64_lsr_ofNat_lt4096 hms_4096, hdiv32, bv64_or_ofNat_lt256 hmo_256 (by omega),
      bv64_lsr_ofNat_lt4096 (a := m1) (s := 2) (by omega), bv64_or_ofNat_lt256 hm1_256 (by omega),
      bv64_lsr_ofNat_lt4096 (a := m2) (s := 4) (by omega), bv64_or_ofNat_lt256 hm2_256 (by omega)]
    let off1 := rawOff &&& m
    have hoff1_le_m : off1 ≤ m := Nat.and_le_right
    have hoff1_256 : off1 < 256 := by omega
    have hand32 : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 rawOff)) &&&
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 m)))) =
        BitVec.ofNat 64 off1 := by
      dsimp only [off1]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and, BitVec.truncate, Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : m < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
    have hm_fold : (m2 ||| m2 / 2 ^ 4) = m := rfl
    rw [hm_fold]
    sym_steps 5
    simp only [hand32]
    let off := if maxOff < off1 then off1 - (maxOff + 1) else off1
    have hoff_le_mo : off ≤ maxOff := by dsimp only [off]; split <;> omega
    have hoff_256 : off < 256 := by omega
    refine reaches_bind_regs fun rb_cs hrb_cs => ?_
    have hx5_cs : rb_cs.x5 = BitVec.ofNat 64 maxOff := by rw [hrb_cs]
    have hx1_cs : rb_cs.x1 = BitVec.ofNat 64 off := by
      rw [hrb_cs]; dsimp only
      split
      · rename_i hc
        have hlt_o1 : maxOff < off1 := by
          simp [BitVec.lt_def,
            Nat.mod_eq_of_lt (by omega : (g.stride - 4 - req) / 16 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64)] at hc
          dsimp only [maxOff, maxSlack] at hc ⊢; omega
        simp only [off, hlt_o1, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_and, BitVec.truncate,
          Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : (g.stride - 4 - req) / 16 < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : off1 - (maxOff + 1) < 2 ^ 64)]
        dsimp only [off1, maxOff, maxSlack] at hlt_o1 hoff1_256 hmo_256 ⊢
        omega
      · rename_i hc
        have hnlt_o1 : ¬ maxOff < off1 := by
          simp [BitVec.lt_def,
            Nat.mod_eq_of_lt (by omega : (g.stride - 4 - req) / 16 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64)] at hc
          dsimp only [maxOff, maxSlack] at hc ⊢; omega
        simp only [off, hnlt_o1, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_and, BitVec.truncate, off1,
          Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : rawOff < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : m < 2 ^ 64)]
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb_cs, hx1_cs, hx5_cs]
    sym_step
    rw [sxtw32_ofNat_lt2p31 (show off < 2 ^ 31 by omega)]
    sym_branch hlo_bad
    · exfalso
      have hlt_bad : BitVec.ofNat 64 maxOff < BitVec.ofNat 64 off := by
        simpa [BitVec.lt_def] using hlo_bad
      have htn := BitVec.lt_def.mp hlt_bad
      simp [Nat.mod_eq_of_lt hmaxOff_lt2p64, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)] at htn
      omega
    · refine reaches_bind_regs fun rb' hrb' => ?_
      refine Reaches.mono_pre (by sep_frame) (hcont rb' off
        (by rw [hrb', hrb_cs]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
        (by omega) (by dsimp only [maxOff, maxSlack] at hoff_le_mo; omega)
        (by rw [hrb', hrb_cs]) (by rw [hrb']) (by rw [hrb', hrb_cs])
        (by rw [hrb', hrb_cs]; rfl) (by rw [hrb', hrb_cs])
        (by rw [hrb', hrb_cs]) (by rw [hrb', hrb_cs]) (by rw [hrb', hrb_cs]))

private theorem w32_and_mask_lt256 (a m : BitVec 64)
    (hm : (BitVec.truncate 32 m).toNat < 256) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (a &&& m))).toNat < 256 := by
  have h1 : BitVec.truncate 32 (a &&& m) = BitVec.truncate 32 a &&& BitVec.truncate 32 m := by
    ext i hi; simp
  rw [h1]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.and_lt_two_pow _ (n := 8) hm)

private theorem add_neg3_eq_sub3 (x : BitVec 64) : x + (-3#64) = x - 3#64 := by bv_omega
private theorem add_neg2_eq_sub2 (x : BitVec 64) : x + (-2#64) = x - 2#64 := by bv_omega

private theorem step_cycling_368_to_3c4 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {g : Pure.GroupDesc} {slot : BitVec 64}
    {idx req off0 : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hsl_eq : slot = g.slotAddr idx)
    (hoff0_256 : off0 < 256)
    (hx0 : rb.x0 = slot)
    (hx1 : rb.x1 = BitVec.ofNat 64 off0)
    (hx2 : rb.x2 = g.groupAddr + 16#64)
    (hx3 : rb.x3 = BitVec.ofNat 64 (g.stride - 4 - req))
    (hx5 : rb.x5 = BitVec.ofNat 64 ((g.stride - 4 - req) / 16))
    (hx6 : rb.x6 = g.slotEndAddr idx)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hcont : ∀ (rb' : MachineRegs) (off : Nat),
      MallocImplFrame rb0 rb' →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      rb'.x0 = g.slotAddr idx →
      rb'.x1 = BitVec.ofNat 64 off →
      rb'.x2 = g.groupAddr + 16#64 →
      rb'.x4 = 0#64 →
      rb'.x6 = g.slotEndAddr idx →
      rb'.x20 = BitVec.ofNat 64 req →
      rb'.x22 = g.metaAddr →
      rb'.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
        (ctx ∗ regsOwn rb' ∗
          ptsTo (slot - 4#64) .full [0#8] ∗
          ptsToUninit (slot - 3#64) 1 ∗
          ptsToUninit (slot - 2#64) 2 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x368#64)
      (ctx ∗ regsOwn rb ∗
        ptsTo (slot - 4#64) .full [0#8] ∗
        ptsToUninit (slot - 3#64) 1 ∗
        ptsToUninit (slot - 2#64) 2 ∗ F) post := by
  let R37c := ptsToUninit (slot - 3#64) 1 ∗ ptsToUninit (slot - 2#64) 2 ∗ F
  have hgo37c : ∀ (rb_c : MachineRegs) (ro : Nat),
      MallocImplFrame rb0 rb_c → ro < 256 →
      rb_c.x0 = slot → rb_c.x1 = BitVec.ofNat 64 ro → rb_c.x2 = g.groupAddr + 16#64 →
      rb_c.x3 = BitVec.ofNat 64 (g.stride - 4 - req) →
      rb_c.x5 = BitVec.ofNat 64 ((g.stride - 4 - req) / 16) →
      rb_c.x6 = g.slotEndAddr idx → rb_c.x20 = BitVec.ofNat 64 req →
      rb_c.x22 = g.metaAddr → rb_c.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x37c#64)
        (ctx ∗ regsOwn rb_c ∗ ptsTo (slot - 4#64) .full [0#8] ∗ R37c) post := by
    intro rb_c ro hfc hro h0 h1 h2 h3 h5 h6 h20 h22 h23
    have h0_sl : rb_c.x0 = g.slotAddr idx := h0.trans hsl_eq
    refine Reaches.mono_pre (by rw [hsl_eq]; sep_frame)
      (step_cycling_37c_to_3c4 (F := R37c) hcode hfc hga_nz hidx_le hfit0 hva hro h0_sl h1 h2 h3 h5 h6 h20 h22 h23 ?_)
    intro rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23'
    refine Reaches.mono_pre (by rw [← hsl_eq]; dsimp only [R37c]; sep_frame)
      (hcont rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23')
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsToUninit (slot - 3#64) 1 ∗
      (ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 2#64) 2 ∗ F))
    (by sep_frame) ?_
  let inst368 : Instr := .ldr .W32 .B8 false (.gpr 4#5) (.UnscaledOffset (.gpr 0#5) (-3#64))
  have hdec368 : Arm64.decode (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x368) = some inst368 := by
    have hw : word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x368 = 0x385fd004#32 := by decide +kernel
    rw [hw]; decide
  have had368 : AtomSep.evalMemReadAddr? (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + BitVec.ofNat 64 0x368)
      inst368 rb = some (slot - 3#64, 1) := by
    dsimp only [inst368, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
    have hr0 : rb.readReg64 (.gpr 0#5) = rb.x0 := rfl
    rw [hr0, hx0, add_neg3_eq_sub3]
  refine step_noReloc_read_uninit deps hcode (off := 0x368) (inst := inst368)
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec368 rfl had368 ?_
  intro bs1 hbs1
  rcases bs1 with _ | ⟨b3, _ | _⟩
  · simp at hbs1
  · refine ⟨_, rfl, ?_⟩
    rw [BitVec.add_assoc]
    dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
      MachineRegs.writeReg, MachineRegs.writeGpr]
    sym_branch hb3_z
    · refine reaches_bind_regs fun rb_c hrb_c => ?_
      refine Reaches.mono_pre (by dsimp only [R37c]; sep_frame)
        (hgo37c rb_c off0
          (by rw [hrb_c]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
          hoff0_256 (by rw [hrb_c, hx0]) (by rw [hrb_c, hx1]) (by rw [hrb_c, hx2])
          (by rw [hrb_c, hx3]) (by rw [hrb_c, hx5]) (by rw [hrb_c, hx6])
          (by rw [hrb_c, hx20]) (by rw [hrb_c, hx22]) (by rw [hrb_c, hx23]))
    · refine reaches_bind_regs fun rb_370 hrb_370 => ?_
      have hx0_370 : rb_370.x0 = slot := by rw [hrb_370, hx0]
      refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_370 ∗ ptsToUninit (slot - 2#64) 2 ∗
          (ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 3#64) 1 ∗ F))
        (by sep_frame) ?_
      let inst370 : Instr := .ldr .W32 .H16 false (.gpr 1#5) (.UnscaledOffset (.gpr 0#5) (-2#64))
      have hdec370 : Arm64.decode (word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x370) = some inst370 := by
        have hw : word32OfBytesLE mallocng_malloc_libc_malloc_implAtom.bytes 0x370 = 0x785fe001#32 := by decide +kernel
        rw [hw]; decide
      have had370 : AtomSep.evalMemReadAddr? (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + BitVec.ofNat 64 0x370)
          inst370 rb_370 = some (slot - 2#64, 2) := by
        dsimp only [inst370, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
        have hr0 : rb_370.readReg64 (.gpr 0#5) = rb_370.x0 := rfl
        rw [hr0, hx0_370, add_neg2_eq_sub2]
      refine step_noReloc_read_uninit deps hcode (off := 0x370) (inst := inst370)
        (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec370 rfl had370 ?_
      intro bs2 hbs2
      rcases bs2 with _ | ⟨lo8, _ | ⟨hi8, _ | _⟩⟩
      · simp at hbs2
      · simp at hbs2
      · refine ⟨_, rfl, ?_⟩
        rw [BitVec.add_assoc]
        dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
          MachineRegs.writeReg, MachineRegs.writeGpr]
        sym_steps 2
        refine reaches_bind_regs fun rb_c hrb_c => ?_
        let ro1 := rb_c.x1.toNat
        have hx1_c : rb_c.x1 = BitVec.ofNat 64 ro1 := by
          apply BitVec.eq_of_toNat_eq; simp [ro1]
        have hro1_256 : ro1 < 256 := by
          dsimp only [ro1]; rw [hrb_c]; dsimp only
          exact w32_and_mask_lt256 _ _ (by decide)
        refine Reaches.mono_pre (by dsimp only [R37c]; sep_frame)
          (hgo37c rb_c ro1
            (by rw [hrb_c, hrb_370]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
              hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
            hro1_256 (by rw [hrb_c, hx0_370]) hx1_c (by rw [hrb_c, hrb_370, hx2])
            (by rw [hrb_c, hrb_370, hx3]) (by rw [hrb_c, hrb_370, hx5])
            (by rw [hrb_c, hrb_370, hx6]) (by rw [hrb_c, hrb_370, hx20])
            (by rw [hrb_c, hrb_370, hx22]) (by rw [hrb_c, hrb_370, hx23]))
      · simp at hbs2
  · simp at hbs1

/-- Slot-offset cycling (`0x344 .. 0x3c4`) over the 4-byte slot header only, framing the slot
    payload bytes (`[slot .. slot + stride - 4)`) untouched inside `F`. -/
theorem step_cycling_344_to_3c4_hdr_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {g : Pure.GroupDesc}
    {idx req : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx4 : rb.x4 = BitVec.ofNat 64 g.stride)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 idx)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hcont : ∀ (rb' : MachineRegs) (off : Nat),
      MallocImplFrame rb0 rb' →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      rb'.x0 = g.slotAddr idx →
      rb'.x1 = BitVec.ofNat 64 off →
      rb'.x2 = g.groupAddr + 16#64 →
      rb'.x4 = 0#64 →
      rb'.x6 = g.slotEndAddr idx →
      rb'.x20 = BitVec.ofNat 64 req →
      rb'.x22 = g.metaAddr →
      rb'.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
        (ctx ∗ regsOwn rb' ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
          ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
          ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
        ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
        ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ F) post := by
  let slot := g.slotAddr idx
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16_al : (g.metaAddr + 16#64).toNat % 8 = 0 := by
    have : (g.metaAddr + 16#64).toNat = g.metaAddr.toNat + 16 := by bv_omega
    omega
  have hm16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by bv_omega
  have hmul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right g.stride (by omega)
  have hstr_le : g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.le_mul_of_pos_left _ (by omega)
  have hstr_lt : g.stride < 2 ^ 64 := by omega
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx4, hx20, hx21, hx22, hx23]
  -- 0x344 .. 0x364 (9 instructions):
  sym_steps 9
  refine reaches_bind_regs fun rb_368 hrb_368 => ?_
  have hm1_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right g.stride (by omega)
  have hx0_368 : rb_368.x0 = slot := by
    rw [hrb_368]; dsimp only [slot, Pure.GroupDesc.slotAddr]
    have h1 : g.groupAddr + 16#64 + BitVec.ofNat 64 g.stride * BitVec.ofNat 64 idx =
        g.groupAddr + (16#64 + BitVec.ofNat 64 g.stride * BitVec.ofNat 64 idx) := by ac_rfl
    rw [h1]; congr 1; apply BitVec.eq_of_toNat_eq
    have hmc : g.stride * idx = idx * g.stride := Nat.mul_comm _ _
    simp [BitVec.toNat_add, BitVec.toNat_mul, hmc, Nat.mod_eq_of_lt hstr_lt,
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64)]
  have hx3_368 : rb_368.x3 = BitVec.ofNat 64 (g.stride - 4 - req) := by
    rw [hrb_368]; dsimp only; apply BitVec.eq_of_toNat_eq
    have hsub1 : BitVec.ofNat 64 g.stride - BitVec.ofNat 64 req = BitVec.ofNat 64 (g.stride - req) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64)]; omega))]
      simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64)]
    rw [hsub1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : g.stride - req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 - req < 2 ^ 64)]; omega
  have hx5_368 : rb_368.x5 = BitVec.ofNat 64 ((g.stride - 4 - req) / 16) := by
    have : rb_368.x5 = rb_368.x3 >>> 4 := by subst hrb_368; rfl
    rw [this, hx3_368]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : g.stride - 4 - req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (g.stride - 4 - req) / 16 < 2 ^ 64)]
  have hx6_368 : rb_368.x6 = g.slotEndAddr idx := by
    have h6_raw : rb_368.x6 = rb_368.x0 + (BitVec.ofNat 64 g.stride - 4#64) := by subst hrb_368; rfl
    rw [h6_raw, hx0_368]; dsimp only [slot, Pure.GroupDesc.slotAddr, Pure.GroupDesc.slotEndAddr]
    have hsub4 : BitVec.ofNat 64 g.stride - 4#64 = BitVec.ofNat 64 (g.stride - 4) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt hstr_lt]; omega))]
      simp [Nat.mod_eq_of_lt hstr_lt, Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64)]
    rw [hsub4, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.stride - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + (g.stride - 4) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64)]
    omega
  let off0 := rb_368.x1.toNat
  have hx1_368 : rb_368.x1 = BitVec.ofNat 64 off0 := by
    apply BitVec.eq_of_toNat_eq; simp [off0]
  have hoff0_256 : off0 < 256 := by
    dsimp only [off0]; rw [hrb_368]; dsimp only
    exact w32_and_mask_lt256 _ _ (by decide)
  refine Reaches.mono_pre (by sep_frame)
    (step_cycling_368_to_3c4 (F := ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F) deps hcode
      (by rw [hrb_368]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
      hga_nz hidx_le hfit0 hva rfl hoff0_256 hx0_368 hx1_368
      (by rw [hrb_368]) hx3_368 hx5_368 hx6_368
      (by rw [hrb_368]) (by rw [hrb_368]) (by rw [hrb_368]) ?_)
  intro rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23'
  refine Reaches.mono_pre (by sep_frame)
    (hcont rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23')

theorem step_cycling_344_to_3c4_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {g : Pure.GroupDesc}
    {idx req : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx4 : rb.x4 = BitVec.ofNat 64 g.stride)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 idx)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hcont : ∀ (rb' : MachineRegs) (off : Nat),
      MallocImplFrame rb0 rb' →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      rb'.x0 = g.slotAddr idx →
      rb'.x1 = BitVec.ofNat 64 off →
      rb'.x2 = g.groupAddr + 16#64 →
      rb'.x4 = 0#64 →
      rb'.x6 = g.slotEndAddr idx →
      rb'.x20 = BitVec.ofNat 64 req →
      rb'.x22 = g.metaAddr →
      rb'.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
        (ctx ∗ regsOwn rb' ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
          ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
          ptsToUninit (g.slotAddr idx - 2#64) 2 ∗
          ptsToUninit (g.slotAddr idx) (g.stride - 4) ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.free hdr3, idx) ∗ F) post := by
  let slot := g.slotAddr idx
  have hbupd :
      (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.free hdr3, idx) ∗ F) ⊢
      |==> (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 3#64) 1 ∗
            ptsToUninit (slot - 2#64) 2 ∗ (ptsToUninit slot (g.stride - 4) ∗ F)) := by
    refine Entails.trans (Q := slotSep g (.free hdr3, idx) ∗
        (ctx ∗ regsOwn rb ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗ F))
      (by sep_frame) ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left _ (slotSep_free_bupd_uninit g idx hdr3))
      (bupd_frame_r _ _)) (bupd_mono ?_)
    dsimp only [slot]; sep_perm
  refine Reaches.bupd_left hbupd ?_
  exact step_cycling_344_to_3c4_hdr_at (F := ptsToUninit (g.slotAddr idx) (g.stride - 4) ∗ F)
    deps hcode hf hm_al hm_bnd hga_nz hlast hidx_le hfit0 hva hx4 hx20 hx21 hx22 hx23
    fun rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23' =>
      Reaches.mono_pre (by sep_perm)
        (hcont rb' off hf' hoff255 hfit' h0' h1' h2' h4' h6' h20' h22' h23')

theorem step_cycling_344_to_3c4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {rb0 rb : MachineRegs} {g : Pure.GroupDesc}
    {idx req : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hfit0 : req + 4 ≤ g.stride)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx4 : rb.x4 = BitVec.ofNat 64 g.stride)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 idx)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hcont : ∀ (rb' : MachineRegs) (off : Nat),
      MallocImplFrame rb0 rb' →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      rb'.x0 = g.slotAddr idx →
      rb'.x1 = BitVec.ofNat 64 off →
      rb'.x2 = g.groupAddr + 16#64 →
      rb'.x4 = 0#64 →
      rb'.x6 = g.slotEndAddr idx →
      rb'.x20 = BitVec.ofNat 64 req →
      rb'.x22 = g.metaAddr →
      rb'.x23 = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
        (ctx ∗ regsOwn rb' ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
          ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
          ptsToUninit (g.slotAddr idx - 2#64) 2 ∗
          ptsToUninit (g.slotAddr idx) (g.stride - 4) ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.free hdr3, idx) ∗ F) post :=
  step_cycling_344_to_3c4_at deps.toAtGib64.toCore hcode hf hm_al hm_bnd hga_nz hlast hidx_le hfit0 hva
    hx4 hx20 hx21 hx22 hx23 hcont

end VerifiedLibraries.Mallocng
end
