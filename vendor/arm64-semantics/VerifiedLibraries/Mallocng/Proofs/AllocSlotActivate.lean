/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotActivateBase

/-!
# Slot Activation & Page-Cross `active_idx` Bump in `alloc_slot` (`AllocSlotActivate`)

Verifies `alloc_slotAtom` cut-points `0xa8 .. 0x1bc` matching `hcont_a8` of `allocSlot_dequeue_44`,
connecting to `step_llsc_108_to_204` in `AllocSlotActivateBase`:
1. `0x150 .. 0x1bc` (`step_bump_150_to_1bc`): page-cross `active_idx` bump loop
   (`Pure.bumpActiveIdx_mask_ne_zero` with FVar-abstracted `malloc_size_classes` load),
2. `0xa8 .. 0x104` + `0x134 .. 0x14c` (`allocSlot_activate_a8`): `freed_mask` full-group /
   active-mask check and circular-ring rotation (`rotateActiveRing_inv` + `GroupWf` uniqueness of
   `activeIdx < lastIdx` per `sc`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Page-Cross `active_idx` Bump (`0x150 .. 0x1bc`) -/

private theorem sizeClassUnits_lsl4_eq {sc : Nat} (hsc : sc < 48) :
    BitVec.truncate 32 ((BitVec.ofNat 16 (Pure.sizeClassUnits sc)).zeroExtend 64 <<< 4) =
      BitVec.ofNat 32 (Pure.sizeClassStride sc) := by
  have hfin : ∀ s : Fin 48,
      BitVec.truncate 32 ((BitVec.ofNat 16 (Pure.sizeClassUnits s.val)).zeroExtend 64 <<< 4) =
        BitVec.ofNat 32 (Pure.sizeClassStride s.val) := by decide
  exact hfin ⟨sc, hsc⟩

private theorem sizeClass_off_lsl1 {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc) <<< 1 = BitVec.ofNat 64 (2 * sc) := by
  have hfin : ∀ s : Fin 48, (BitVec.ofNat 64 s.val) <<< 1 = BitVec.ofNat 64 (2 * s.val) := by decide
  exact hfin ⟨sc, hsc⟩

private theorem sizeClassElem_bounds {pl : LinkPlacement} {sc : Nat} (hsc : sc < 48)
    (hbnd : (pl.atomAddr malloc_size_classesAtom.id).toNat %
              Nat.max malloc_size_classesAtom.align 1 = 0 ∧
            (pl.atomAddr malloc_size_classesAtom.id).toNat +
              malloc_size_classesAtom.size ≤ 2 ^ 48) :
    (pl.atomAddr malloc_size_classesAtom.id + (BitVec.ofNat 64 sc) <<< 1).toNat % 2 = 0 ∧
    (pl.atomAddr malloc_size_classesAtom.id + (BitVec.ofNat 64 sc) <<< 1).toNat + 2 ≤ 2 ^ 64 := by
  have hal : Nat.max malloc_size_classesAtom.align 1 % 2 = 0 := by decide
  have hm2 : (pl.atomAddr malloc_size_classesAtom.id).toNat % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp
      (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hal) (Nat.dvd_iff_mod_eq_zero.mpr hbnd.1))
  have hsz : malloc_size_classesAtom.size = 96 := by decide
  have hbnd_sz := hbnd.2; rw [hsz] at hbnd_sz
  have hpow : 2 ^ 48 < 2 ^ 64 := by decide
  rw [sizeClass_off_lsl1 hsc, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * sc < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_size_classesAtom.id).toNat + 2 * sc < 2 ^ 64)]
  exact ⟨by omega, by omega⟩

private theorem bfxil5_mask_eq {b : BitVec 8} {na : Nat} (hna : na < 32) :
    BitVec.truncate 8
      (evalBitfield .W32 .BFM (b.zeroExtend 64) ((BitVec.ofNat 32 na).zeroExtend 64) 0 4) &&&
      0x1f#8 = BitVec.ofNat 8 (na % 32) := by
  have hfin : ∀ (hi lo : Fin 16) (n : Fin 32),
      let b0 : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
      BitVec.truncate 8
        (evalBitfield .W32 .BFM (b0.zeroExtend 64) ((BitVec.ofNat 32 n.val).zeroExtend 64) 0 4) &&&
        0x1f#8 = BitVec.ofNat 8 (n.val % 32) := by decide
  have hb_eq : BitVec.ofNat 8 (16 * (b.toNat / 16) + b.toNat % 16) = b := by
    apply BitVec.eq_of_toNat_eq
    have := b.isLt
    simp [Nat.mod_eq_of_lt (by omega : 16 * (b.toNat / 16) + b.toNat % 16 < 256)]
    omega
  simpa [hb_eq] using hfin ⟨b.toNat / 16, by have := b.isLt; omega⟩ ⟨b.toNat % 16, by omega⟩ ⟨na, hna⟩

private theorem bump_clamp_eq {lo8 : BitVec 8} {lastIdx c' : Nat}
    (hlo8 : lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 lastIdx)
    (hlast : lastIdx < 32) (hc_lo : 2 ≤ c') (hc_hi : c' < 256) :
    let w0 := BitVec.truncate 32 (lo8.zeroExtend 64 &&& 133143986207#64) + BitVec.truncate 32 1#64
    let w3 := BitVec.ofNat 32 c'
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (if w0.sle w3 = true then w0.zeroExtend 64 else w3.zeroExtend 64) -
        BitVec.truncate 32 1#64) =
    (BitVec.ofNat 32 (Nat.min lastIdx (c' - 1))).zeroExtend 64 := by
  have hlo8_tr : lo8 &&& 0x1f#8 = BitVec.ofNat 8 lastIdx := by
    have h := congrArg (BitVec.truncate 8) hlo8
    simpa using h
  have hw0 :
      BitVec.truncate 32 (lo8.zeroExtend 64 &&& 133143986207#64) =
      BitVec.ofNat 32 lastIdx := by
    have hfin : ∀ (hi lo : Fin 16) (l : Fin 32),
        let b : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
        decide (b &&& 0x1f#8 = BitVec.ofNat 8 l.val →
          BitVec.truncate 32 (b.zeroExtend 64 &&& 133143986207#64) =
            BitVec.ofNat 32 l.val) = true := by decide
    have hb_split : BitVec.ofNat 8 (16 * (lo8.toNat / 16) + lo8.toNat % 16) = lo8 := by
      apply BitVec.eq_of_toNat_eq
      have := lo8.isLt
      simp [Nat.mod_eq_of_lt (by omega : 16 * (lo8.toNat / 16) + lo8.toNat % 16 < 256)]
      omega
    have h := of_decide_eq_true (hfin ⟨lo8.toNat / 16, by have := lo8.isLt; omega⟩
      ⟨lo8.toNat % 16, by omega⟩ ⟨lastIdx, hlast⟩)
    rw [hb_split] at h
    exact h hlo8_tr
  dsimp only
  rw [hw0]
  have hc_split : 16 * (c' / 16) + c' % 16 = c' := by omega
  have hfin : ∀ (l : Fin 32) (hi lo : Fin 16),
      let c := 16 * hi.val + lo.val
      let w0 := BitVec.ofNat 32 l.val + BitVec.truncate 32 1#64
      let w3 := BitVec.ofNat 32 c
      decide (2 ≤ c →
        BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if w0.sle w3 = true then w0.zeroExtend 64 else w3.zeroExtend 64) -
            BitVec.truncate 32 1#64) =
        (BitVec.ofNat 32 (Nat.min l.val (c - 1))).zeroExtend 64) = true := by decide
  have h := of_decide_eq_true (hfin ⟨lastIdx, hlast⟩ ⟨c' / 16, by omega⟩ ⟨c' % 16, by omega⟩)
  rw [hc_split] at h
  exact h hc_lo

/-- Frame-polymorphic stepper for the page-cross loop at `alloc_slot+0x180 .. 0x190` (back-edge `0x178`). -/
private theorem step_bump_loop_180 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {stride : BitVec 32} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) :
    ∀ (fuel c : Nat) (w1 : BitVec 32) (rb : MachineRegs),
      c + fuel < 2 ^ 32 →
      bumpExitsAux stride fuel w1 = true →
      rb.x6 = stride.zeroExtend 64 →
      rb.x3 = (BitVec.ofNat 32 c).zeroExtend 64 →
      rb.x1 = w1.zeroExtend 64 →
      (∀ (c' : Nat) (rb' : MachineRegs),
        c ≤ c' → c' ≤ c + fuel →
        rb'.sp = rb.sp → rb'.x3 = (BitVec.ofNat 32 c').zeroExtend 64 →
        rb'.x4 = rb.x4 → rb'.x5 = rb.x5 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
        rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
        rb'.simd = rb.simd →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x194#64)
          (ctx ∗ regsOwn rb' ∗ F) post) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x180#64)
        (ctx ∗ regsOwn rb ∗ F) post := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hexit; simp [bumpExitsAux] at hexit
  | succ n ih =>
    intro c w1 rb hcf hexit hx6 hx3 hx1 hcont
    unfold bumpExitsAux at hexit; dsimp only at hexit
    have hrb : rb = { etaRegs rb with
        x6 := stride.zeroExtend 64, x3 := (BitVec.ofNat 32 c).zeroExtend 64,
        x1 := w1.zeroExtend 64 } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx6, hx3, hx1, AtomSep.SimdRegs.eta_eq rb.simd]
    rw [hrb]
    sym_steps 4
    have hw0 :
        BitVec.truncate 32
          (BitVec.zeroExtend 64 (stride + w1 - BitVec.truncate 32 1#64) ^^^ BitVec.zeroExtend 64 w1) =
        (stride + w1 - 1#32) ^^^ w1 := by simp
    rw [hw0]
    sym_branch hle
    · have hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32 = true := by simpa using hle
      rw [hsle] at hexit; simp only [↓reduceIte] at hexit
      sym_steps 2
      have hc1 : BitVec.ofNat 32 c + BitVec.truncate 32 1#64 = BitVec.ofNat 32 (c + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.mod_eq_of_lt (by omega : c < 2 ^ 32), Nat.mod_eq_of_lt (by omega : c + 1 < 2 ^ 32)]
      let rb_nx : MachineRegs := { etaRegs rb with
        x0 := ((stride + w1 - 1#32) ^^^ w1).zeroExtend 64,
        x1 := (stride + w1).zeroExtend 64, x2 := (stride + w1).zeroExtend 64,
        x3 := (BitVec.ofNat 32 (c + 1)).zeroExtend 64, x6 := stride.zeroExtend 64,
        pstate := subPState ((stride + w1 - 1#32) ^^^ w1) (BitVec.truncate 32 0xfff#64) }
      refine Reaches.mono_pre ?_
        (ih (c + 1) (stride + w1) rb_nx (by omega) hexit rfl rfl rfl
          fun c' rb' hlo hhi hsp hx3' hx4 hx5 hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx30 hsimd =>
            hcont c' rb' (by omega) (by omega) hsp hx3' hx4 hx5
              hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx30
              (hsimd.trans (AtomSep.SimdRegs.eta_eq rb.simd).symm))
      have hw1_mov : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (stride + w1)) = stride + w1 := by simp
      dsimp only [rb_nx, etaRegs]
      rw [hw1_mov, hc1]; sep_frame
    · let rb_ex : MachineRegs := { etaRegs rb with
        x0 := ((stride + w1 - 1#32) ^^^ w1).zeroExtend 64,
        x1 := w1.zeroExtend 64, x2 := (stride + w1).zeroExtend 64,
        x3 := (BitVec.ofNat 32 c).zeroExtend 64, x6 := stride.zeroExtend 64,
        pstate := subPState ((stride + w1 - 1#32) ^^^ w1) (BitVec.truncate 32 0xfff#64) }
      refine Reaches.mono_pre ?_
        (hcont c rb_ex (Nat.le_refl c) (by omega) rfl rfl rfl rfl
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm)
      dsimp only [rb_ex, etaRegs]; sep_frame

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb' : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb1 : MachineRegs, rb1 = rb' → Reaches onExit pc (ctx ∗ regsOwn rb1 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post :=
  h rb' rfl

/-- Steps `alloc_slot+0x150 .. 0x1bc` (page-cross `active_idx` bump) into `step_llsc_108_to_204`. -/
theorem step_bump_150_to_1bc {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {activeByte : BitVec 8} {rest : List Nat}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hsc_ne0 : sc ≠ 0)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hact_lt : (st1.groups[gPos]'hgPos).activeIdx < (st1.groups[gPos]'hgPos).lastIdx)
    (_hact_byte : activeByte &&& 0x1f#8 = BitVec.ofNat 8 ((st1.groups[gPos]'hgPos).activeIdx % 32))
    (hx3 : rb.x3 = BitVec.ofNat 64 (st1.groups[gPos]'hgPos).activeIdx)
    (hx4 : rb.x4 = (st1.groups[gPos]'hgPos).metaAddr)
    (hx5 : rb.x5 = (st1.groups[gPos]'hgPos).groupAddr)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x150#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc :=
    hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring (by simp)
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_freeable : g.freeable = true := hwf_g.2.2.2.2.2.2.2.1
  have hg_virgin : ∀ idx, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true :=
    hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hact_lt' : g.activeIdx < g.lastIdx := hg_def ▸ hact_lt
  have hact_lt31 : g.activeIdx < 31 := by omega
  obtain ⟨_, hm_al, hm_lim⟩ := metaAddr_props_of_inv hinv1 hg_mem
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm32_al : (g.metaAddr + 32#64).toNat % 2 = 0 ∧ (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  have hg8_bnd : (g.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := groupAddr_off8_bound hinv1 hg_mem
  have hro_bnd_ent : ctx ⊢
      ⌜(pl.atomAddr malloc_size_classesAtom.id).toNat % Nat.max malloc_size_classesAtom.align 1 = 0 ∧
        (pl.atomAddr malloc_size_classesAtom.id).toNat + malloc_size_classesAtom.size ≤ 2 ^ 48⌝ :=
    Entails.trans hsc_ro (roDataAtomLoaded_bounds malloc_size_classesAtom pl)
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) hro_bnd_ent) fun hro_bnd => ?_
  have hsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have ⟨hsc_el_al, hsc_el_bnd⟩ :
      (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 sc) <<< 1).toNat % 2 = 0 ∧
      (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 sc) <<< 1).toNat + 2 ≤ 2 ^ 64 := by
    rw [← hsc_id]; exact sizeClassElem_bounds hsc hro_bnd
  generalize hu16_eq : BitVec.ofNat 16 (Pure.sizeClassUnits sc) = u16
  have hro_u16 : ctx ⊢
      ptsToU16 (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 sc) <<< 1) .discarded u16 := by
    rw [← hsc_id, sizeClass_off_lsl1 hsc, ← hu16_eq]
    exact Entails.trans hsc_ro (roData_sizeClass_u16 hsc)
  refine Reaches.dupl_pers ?_
  refine Reaches.mono_pre (sepConj_mono_left _ hro_u16) ?_
  unfold allocSlotActGroupSepAt
  simp only [hg_def, hg_freeable, hg_sc]
  let flags64 := Pure.packMetaFlags g.lastIdx true sc g.mapPages
  generalize hlo16_eq : BitVec.truncate 16 flags64 = lo16
  have hsplit16 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
      (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
        ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2)) := by
    rw [ptsToU64_eq_u16_rest, hlo16_eq]
  rw [hsplit16]
  have hx3' : rb.x3 = BitVec.ofNat 64 g.activeIdx := hg_def ▸ hx3
  have hx4' : rb.x4 = g.metaAddr := hg_def ▸ hx4
  have hx5' : rb.x5 = g.groupAddr := hg_def ▸ hx5
  have hrb : rb = { etaRegs rb with
      sp := sp', x3 := BitVec.ofNat 64 g.activeIdx, x4 := g.metaAddr,
      x5 := g.groupAddr, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) } := by
    dsimp only [etaRegs]
    conv => lhs; rw [MachineRegs.eta_eq rb, hsimd.sp_eq, hx3', hx4', hx5', hx22, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]
  sym_steps 5
  have hubfx_sc : BitVec.zeroExtend 64 lo16 >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) =
      BitVec.ofNat 64 sc := by rw [← hlo16_eq]; exact packMetaFlags_lo16_sc hg_last (by omega)
  rw [hubfx_sc]
  sym_steps 5
  let stride32 : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride sc)
  have hw6_ubfm :
      BitVec.truncate 32
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 u16 <<< 4))
        else
          BitVec.zeroExtend 64
            (BitVec.truncate 32
              ((BitVec.zeroExtend 64 u16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)) <<< 4))) =
      stride32 := by
    have h1 :
        BitVec.truncate 32
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
            BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 u16 <<< 4))
          else
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                ((BitVec.zeroExtend 64 u16 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 28 - 1)) <<< 4))) =
        BitVec.truncate 32 (BitVec.zeroExtend 64 u16 <<< 4) := by
      have hc : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
      rw [hc]; simp
    rw [h1, ← hu16_eq]; exact sizeClassUnits_lsl4_eq hsc
  have hw3_init : BitVec.truncate 32 (BitVec.ofNat 64 g.activeIdx) + BitVec.truncate 32 2#64 =
      BitVec.ofNat 32 (g.activeIdx + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (by omega : g.activeIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.activeIdx + 2 < 2 ^ 32)]
  rw [hw6_ubfm, hw3_init]
  have hw0_mul : BitVec.truncate 32 0#64 + BitVec.ofNat 32 (g.activeIdx + 2) * stride32 =
      BitVec.ofNat 32 (g.activeIdx + 2) * stride32 := by simp
  rw [hw0_mul]
  let w1_init : BitVec 32 := BitVec.ofNat 32 (g.activeIdx + 2) * stride32 + 0x10#32
  have hw1_eq : BitVec.ofNat 32 (g.activeIdx + 2) * stride32 + BitVec.truncate 32 16#64 =
      w1_init := rfl
  rw [hw1_eq]
  let F_bump : SepProp :=
    ptsToU16 (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 sc) <<< 1) .discarded u16 ∗
    allocSlotFullStackSep rb0 sp' sc ∗
    allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
    ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
    ptsToU64 (g.metaAddr + 32#64) .full flags64 ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte] ∗
    groupSepActRestAt vg g ∗
    sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))
  let rb_180 : MachineRegs := { etaRegs rb with
    sp := sp', x0 := (BitVec.ofNat 32 (g.activeIdx + 2) * stride32).zeroExtend 64,
    x1 := w1_init.zeroExtend 64, x3 := (BitVec.ofNat 32 (g.activeIdx + 2)).zeroExtend 64,
    x4 := g.metaAddr, x5 := g.groupAddr, x6 := stride32.zeroExtend 64,
    x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) }
  refine Reaches.mono_pre ?_
    (step_bump_loop_180 (F := F_bump) (stride := stride32) hcode
      192 (g.activeIdx + 2) w1_init rb_180 (by omega)
      (bumpExitsAux_192 hsc_ne0 hsc hact_lt31) rfl rfl rfl
      fun c' rb1 hc_lo hc_hi hsp1 hx3_1 hx4_1 hx5_1 _ _ _ hx22_1 _ _ _ _ _ _ _ _ hsimd1 => ?_)
  · dsimp only [F_bump, rb_180, etaRegs]
    rw [hsplit16]; sep_frame
  · dsimp only [F_bump]
    generalize hlo8_eq : BitVec.truncate 8 flags64 = lo8
    have hsplit8 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
        (ptsTo (g.metaAddr + 32#64) .full [lo8] ∗
          ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) := by
      rw [ptsToU64_eq_u8_rest, hlo8_eq]; rfl
    rw [hsplit8]
    have hrb1 : rb1 = { etaRegs rb1 with
        sp := sp', x3 := (BitVec.ofNat 32 c').zeroExtend 64, x4 := g.metaAddr,
        x5 := g.groupAddr, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) } := by
      dsimp only [etaRegs]
      conv => lhs; rw [MachineRegs.eta_eq rb1, hsp1, hx3_1, hx4_1, hx5_1, hx22_1, AtomSep.SimdRegs.eta_eq rb1.simd]
    rw [hrb1]
    sym_steps 8
    have hlo8_bits : lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx := by
      have ⟨h, _⟩ := packMetaFlags_lo8_bits (mapPages := g.mapPages) hg_last (by omega : sc < 64)
      rw [← hlo8_eq]; exact h
    let newActive := Nat.min g.lastIdx (c' - 1)
    have hact_lt_new : g.activeIdx < newActive :=
      Nat.lt_min.mpr ⟨by omega, by omega⟩
    have hnew_le_last : newActive ≤ g.lastIdx := Nat.min_le_left _ _
    have hnew_lt32 : newActive < 32 := by omega
    have hw0_clamp := bump_clamp_eq hlo8_bits hg_last (by omega : 2 ≤ c') (by omega : c' < 256)
    dsimp only at hw0_clamp
    rw [hw0_clamp]
    sym_steps 3
    let activeByte' : BitVec 8 := BitVec.truncate 8
      (evalBitfield .W32 .BFM (activeByte.zeroExtend 64) ((BitVec.ofNat 32 newActive).zeroExtend 64) 0 4)
    have hab'_mask : activeByte' &&& 0x1f#8 = BitVec.ofNat 8 (newActive % 32) :=
      bfxil5_mask_eq hnew_lt32
    have hne_new : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32 := by
      rw [hg_def]
      exact Pure.bumpActiveIdx_mask_ne_zero hact_lt_new hnew_le_last hg_last hg_virgin
    refine reaches_bind_regs fun rb_1bc hrb_1bc => ?_
    have hsp_1bc : rb_1bc.sp = rb0.sp - 96#64 := by rw [hrb_1bc]
    have hx22_1bc : rb_1bc.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by rw [hrb_1bc]
    have hsimd_1bc : AllocSlotSimd rb0 rb_1bc :=
      allocSlotSimd_of_eq hsimd hsp_1bc (by rw [hrb_1bc]; exact (AtomSep.SimdRegs.eta_eq rb1.simd).symm.trans hsimd1)
    have hx2_1bc : rb_1bc.x2 = (st1.groups[gPos]'hgPos).metaAddr := by rw [hrb_1bc, hg_def]
    refine Reaches.mono_pre ?_
      (step_llsc_108_to_204 (rb := rb_1bc) (newActive := newActive) (activeByte' := activeByte')
        hpl hcode hdeb hsp0 hsp_bound hsimd_1bc hsc hreq_sc hx22_1bc hgPos hinv1 hring hring_lt htbl hmono hrel
        hav0 (by rw [hg_def]; omega) (by rw [hg_def]; exact hnew_le_last) hab'_mask hne_new hx2_1bc
        hphys_cap)
    unfold allocSlotActGroupSepAt
    simp only [hg_def, hg_freeable, hg_sc]
    change _ ⊢ ctx ∗ regsOwn rb_1bc ∗ allocSlotFullStackSep rb0 sp' sc ∗
      allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
      (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full flags64 ∗
        ptsTo (g.groupAddr + 8#64) .full [activeByte'] ∗
        groupSepActRestAt vg g ∗
        sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1)))
    rw [hsplit8]
    dsimp only [activeByte', newActive, evalBitfield]
    sep_frame

/-! ## 2. Circular-Ring Rotation & `allocSlot_activate_a8` (`0xa8 .. 0x104` + `0x134 .. 0x14c`) -/

private theorem reaches_extract_actGroup {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {st : Pure.MallocngState} {gPos : Nat} (hgPos : gPos < st.groups.length)
    {post : BitVec 64 → SepProp}
    (h : ∀ ab : BitVec 8,
      ab &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32) →
      Reaches onExit pc (P ∗ allocSlotActGroupSepAt vg st gPos hgPos ab) post) :
    Reaches onExit pc (P ∗ sepList (groupSepAt vg) st.groups) post := by
  let g := st.groups[gPos]'hgPos
  have h1 : sepList (groupSepAt vg) st.groups =
      (∃ₛ ab : BitVec 8,
        ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        allocSlotActGroupSepAt vg st gPos hgPos ab) := by
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_act g]
    unfold allocSlotActGroupSepAt; dsimp only [g]
    have hperm :
        (ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          (∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
            ptsTo (g.groupAddr + 8#64) .full [ab]) ∗
          groupSepActRestAt vg g) ∗
          sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1)) =
        (∃ₛ ab : BitVec 8, ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [ab]) ∗
        (ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          groupSepActRestAt vg g ∗
          sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))) := by ac_rfl
    rw [hperm, sepExists_sepConj_left]
    exact sepExists_congr fun ab => by ac_rfl
  rw [h1, sepExists_sepConj_right]
  refine Reaches.exists_left fun ab => ?_
  have h2 : (P ∗ ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
      allocSlotActGroupSepAt vg st gPos hgPos ab) =
      (⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        (P ∗ allocSlotActGroupSepAt vg st gPos hgPos ab)) := by ac_rfl
  rw [h2]
  exact Reaches.pure_left (h ab)

private theorem entails_reassemble_actGroup {vg : VaGranularity} {st : Pure.MallocngState} {gPos : Nat}
    (hgPos : gPos < st.groups.length) {ab : BitVec 8}
    (hab : ab &&& 0x1f#8 = BitVec.ofNat 8 ((st.groups[gPos]'hgPos).activeIdx % 32)) :
    allocSlotActGroupSepAt vg st gPos hgPos ab ⊢ sepList (groupSepAt vg) st.groups := by
  let g := st.groups[gPos]'hgPos
  rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos, groupSepAt_eq_act g]
  unfold allocSlotActGroupSepAt; dsimp only [g]
  have hex : ptsTo (g.groupAddr + 8#64) .full [ab] ⊢
      (∃ₛ b : BitVec 8, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
        ptsTo (g.groupAddr + 8#64) .full [b]) :=
    Entails.trans (pure_sepConj_intro_left hab (Entails.refl _))
      (sepExists_intro
        (fun b : BitVec 8 => ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [b]) ab)
  refine Entails.trans ?_
    (sepConj_mono_left _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hex))))))))
  sep_frame

private theorem activeByte_and31_eq {ab : BitVec 8} {na : Nat}
    (hna : na < 32) (hab : ab &&& 0x1f#8 = BitVec.ofNat 8 (na % 32)) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (ab.zeroExtend 64 &&& 133143986207#64)) =
      BitVec.ofNat 64 na := by
  rw [Nat.mod_eq_of_lt hna] at hab
  have hfin : ∀ (hi lo : Fin 16) (n : Fin 32),
      let b : BitVec 8 := BitVec.ofNat 8 (16 * hi.val + lo.val)
      decide (b &&& 0x1f#8 = BitVec.ofNat 8 n.val →
        BitVec.zeroExtend 64 (BitVec.truncate 32 (b.zeroExtend 64 &&& 133143986207#64)) =
          BitVec.ofNat 64 n.val) = true := by decide
  have hb_split : BitVec.ofNat 8 (16 * (ab.toNat / 16) + ab.toNat % 16) = ab := by
    apply BitVec.eq_of_toNat_eq
    have := ab.isLt
    simp [Nat.mod_eq_of_lt (by omega : 16 * (ab.toNat / 16) + ab.toNat % 16 < 256)]
    omega
  have h := of_decide_eq_true (hfin ⟨ab.toNat / 16, by have := ab.isLt; omega⟩
    ⟨ab.toNat % 16, by omega⟩ ⟨na, hna⟩)
  rw [hb_split] at h
  exact h hab

private theorem shift2_eq_of_lt32 {na : Nat} (hna : na < 32) :
    BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 na)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 na := by
  have hfin : ∀ k : Fin 32,
      BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 k.val := by decide
  exact hfin ⟨na, hna⟩

/-- Steps `alloc_slot+0xc8 .. 0x104` into `step_llsc_108_to_204` or `step_bump_150_to_1bc`. -/
theorem step_activate_c8 {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hfm_ne : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hx2 : rb.x2 = (st1.groups[gPos]'hgPos).metaAddr)
    (hx4 : rb.x4 = ((st1.groups[gPos]'hgPos).freedMask).zeroExtend 64)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0xc8#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
        sepList (groupSepAt vg) st1.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  let physBudget' := physBudget
  let slotsBudget' := slotsBudget
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring List.mem_cons_self
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_act_le : g.activeIdx ≤ g.lastIdx := hwf_g.2.2.2.2.2.2.1
  have hg_act_lt32 : g.activeIdx < 32 := by omega
  have hg_fm_bnd : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
    hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg_uniq_act := hwf_g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, hm_al, hm_lim⟩ := metaAddr_props_of_inv hinv1 hg_mem
  obtain ⟨_, _, hm8_al, hm8_bnd, _, _⟩ := metaAddr_off_bounds hm_al hm_lim
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16_al : (g.metaAddr + 16#64).toNat % 8 = 0 ∧ (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hg8_bnd : (g.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := groupAddr_off8_bound hinv1 hg_mem
  have hx2' : rb.x2 = g.metaAddr := hg_def ▸ hx2
  have hx4' : rb.x4 = g.freedMask.zeroExtend 64 := hg_def ▸ hx4
  have hx22' : rb.x22 = Arm64.Obj.pageOf ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact hx22
  have hassoc :
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st1.groups) =
      ((ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget') ∗ sepList (groupSepAt vg) st1.groups) := by ac_rfl
  rw [hassoc]
  refine reaches_extract_actGroup hgPos fun activeByte hab_mask => ?_
  have hab_mask' : activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32) := hg_def ▸ hab_mask
  have hrb : rb = { etaRegs rb with
      sp := sp', x2 := g.metaAddr, x4 := g.freedMask.zeroExtend 64,
      x22 := Arm64.Obj.pageOf ctxAddr, x23 := BitVec.ofNat 64 sc } := by
    dsimp only [etaRegs]
    conv => lhs; rw [MachineRegs.eta_eq rb, hsimd.sp_eq, hx2', hx4', hx22', hx23, AtomSep.SimdRegs.eta_eq rb.simd]
  have hflat :
      ((ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget') ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte) =
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte) := by ac_rfl
  rw [hflat, hrb]
  unfold allocSlotActGroupSepAt
  simp only [hg_def]
  sym_steps 8
  have hubfx_act :
      BitVec.zeroExtend 64 activeByte &&& BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) =
      BitVec.ofNat 64 g.activeIdx := activeByte_ubfx5_eq hg_act_lt32 hab_mask'
  have hw3_act := activeByte_and31_eq hg_act_lt32 hab_mask'
  have hsh_act := shift2_eq_of_lt32 hg_act_lt32
  rw [hubfx_act, hw3_act, hsh_act]
  have htst_eq :
      BitVec.truncate 32
        (BitVec.zeroExtend 64 (2#32 <<< BitVec.ofNat 32 g.activeIdx - BitVec.truncate 32 1#64) &&&
          BitVec.zeroExtend 64 g.freedMask) =
      Pure.fullSlotMask32 g.activeIdx &&& g.freedMask := by
    dsimp only [Pure.fullSlotMask32]; simp
  rw [htst_eq]
  sym_branch htst
  · -- `b.ne 0x108` taken: `(fullSlotMask32 g.activeIdx &&& g.freedMask) ≠ 0#32`
    have hne : (Pure.fullSlotMask32 (st1.groups[gPos]'hgPos).activeIdx &&&
        (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32 := by
      rw [hg_def]; intro hz; rw [hz] at htst; simp at htst
    refine reaches_bind_regs fun rb_cur hrb_cur => ?_
    have hsimd_cur : AllocSlotSimd rb0 rb_cur := by
      subst hrb_cur; exact allocSlotSimd_of_eq hsimd rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
    have hx22_cur : rb_cur.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by
      subst hrb_cur; dsimp only [etaRegs, ctxAddr]; rw [hmca]
    have hx2_cur : rb_cur.x2 = (st1.groups[gPos]'hgPos).metaAddr := by
      subst hrb_cur; dsimp only [etaRegs]; exact congrArg Pure.GroupDesc.metaAddr hg_def.symm
    refine Reaches.mono_pre ?_
      (step_llsc_108_to_204 (rb := rb_cur) (newActive := (st1.groups[gPos]'hgPos).activeIdx)
        (activeByte' := activeByte) hpl hcode hdeb hsp0 hsp_bound hsimd_cur hsc hreq_sc
        hx22_cur hgPos hinv1 hring hring_lt htbl hmono hrel hav0 (Nat.le_refl _)
        (by rw [hg_def]; exact hg_act_le) hab_mask hne hx2_cur
        hphys_cap)
    unfold allocSlotActGroupSepAt; simp only [hg_def]; sep_frame
  · -- `b.ne 0x108` not taken: `activeIdx < lastIdx`
    have hand0 : Pure.fullSlotMask32 g.activeIdx &&& g.freedMask = 0#32 :=
      eq_of_beq (by simpa using htst)
    have hact_lt : g.activeIdx < g.lastIdx :=
      activeIdx_lt_of_mask_and_zero hg_act_le hg_last hg_fm_bnd (hg_def ▸ hfm_ne) hand0
    obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv1
    obtain ⟨hnd_gid, hnd_ma⟩ := inv_groups_nodup hinv1
    have hsc_lt : sc < st1.activeRings.length := by omega
    have hring0 : st1.activeRings[sc]? = some (g.groupId :: rest) := hg_def ▸ hring
    have hring_get : st1.activeRings[sc]'hsc_lt = g.groupId :: rest :=
      Option.some.inj ((List.getElem?_eq_getElem hsc_lt).symm.trans hring0)
    obtain ⟨hring_nd, hring_mem, hring_tail, hring_links⟩ := hrings_wf sc hsc_lt
    rw [hring_get] at hring_nd hring_mem hring_tail hring_links
    have hlinks0 := (hring_links 0 (by simp) g hg_mem rfl).2
    sym_steps 2
    cases rest with
    | nil =>
      have hnext0 : g.nextMeta = g.metaAddr := by
        simpa [Pure.ringNext, find_gid_eq_some hnd_gid hg_mem] using hlinks0
      rw [hnext0]
      sym_branch hcmp
      -- `b.eq 0x150` always taken (`g.metaAddr == g.metaAddr`) -> `step_bump_150_to_1bc`
      have hsc_ne0 : sc ≠ 0 := by
        intro h0
        have heq := hinv1.sc0_active_eq_last g hg_mem (hg_sc.trans h0)
        omega
      refine reaches_bind_regs fun rb_cur hrb_cur => ?_
      have hsimd_cur : AllocSlotSimd rb0 rb_cur := by
        subst hrb_cur; exact allocSlotSimd_of_eq hsimd rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
      have hx22_cur : rb_cur.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by
        subst hrb_cur; dsimp only [etaRegs, ctxAddr]; rw [hmca]
      have hx3_cur : rb_cur.x3 = BitVec.ofNat 64 (st1.groups[gPos]'hgPos).activeIdx := by
        subst hrb_cur; dsimp only [etaRegs]; rw [hg_def]
      have hx4_cur : rb_cur.x4 = (st1.groups[gPos]'hgPos).metaAddr := by
        subst hrb_cur; dsimp only [etaRegs]; rw [hg_def]
      have hx5_cur : rb_cur.x5 = (st1.groups[gPos]'hgPos).groupAddr := by
        subst hrb_cur; dsimp only [etaRegs]; rw [hg_def]
      refine Reaches.mono_pre ?_
        (step_bump_150_to_1bc (rb := rb_cur) (activeByte := activeByte)
          hpl hcode hdeb hsc_ro hsp0 hsp_bound hsimd_cur hsc_ne0 hsc hreq_sc hx22_cur
          hgPos hinv1 hring hring_lt htbl hmono hrel hav0 (by rw [hg_def]; exact hact_lt) hab_mask
          hx3_cur hx4_cur hx5_cur hphys_cap)
      unfold allocSlotActGroupSepAt; simp only [hg_def, hnext0]; sep_frame
    | cons gid1 tail =>
      obtain ⟨g1, hg1_mem, hg1_id, hg1_sc⟩ := hring_mem gid1 (by simp)
      obtain ⟨g1Pos, hg1Pos, hg1_def⟩ := List.mem_iff_getElem.mp hg1_mem
      have hne_01 : g.groupId ≠ gid1 := by
        rw [List.nodup_cons] at hring_nd
        exact fun heq => hring_nd.1 (heq ▸ List.mem_cons_self)
      have hne_pos : gPos ≠ g1Pos := fun hp => by
        subst hp; rw [hg_def] at hg1_def; exact hne_01 (hg1_def ▸ hg1_id)
      have hne_ma : g.metaAddr ≠ g1.metaAddr := fun hma =>
        hne_pos (Pure.nodup_map_getElem_eq hnd_ma hgPos hg1Pos (by rw [hg_def, hg1_def]; exact hma))
      have hnext0 : g.nextMeta = g1.metaAddr := by
        have hfind1 : st1.groups.find? (fun x => x.groupId == gid1) = some g1 := by
          rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
        simpa [Pure.ringNext, hfind1] using hlinks0
      rw [hnext0]
      sym_branch hcmp
      · exfalso; exact hne_ma (eq_of_beq (by simpa using hcmp))
      · -- Rotate `ctx.active[sc] := g1.metaAddr` (`0xf8 .. 0x104`) and jump into `step_llsc_108_to_204` on `g1`
        have hal_act : (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat % 8 = 0 ∧
            (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
          rw [active_addr_lsl3 ctxAddr hsc]
          have h8 := hpl.ctx_align
          have hc := hpl.ctx_bound
          have hb8 : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 := by
            dsimp only [ctxAddr]; rw [← hmca]
            exact ctxAddr_off_bound (0x50 + 8 * sc) 8 hc (by omega)
          refine ⟨?_, hb8⟩
          dsimp only [ctxAddr]; rw [← hmca] at *
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 0x50 + 8 * sc < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_contextAtom.id).toNat + (0x50 + 8 * sc) < 2 ^ 64)]
          omega
        have hact0 : activeHeadMetaAddr st1 sc = g.metaAddr :=
          activeHeadMetaAddr_of_head hinv1 hring0 hg_mem rfl
        have hctx_pre :
            allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.metaAddr ∗
              mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget') := by
          rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
            hact0, ← active_addr_lsl3 ctxAddr hsc]
        rw [hctx_pre]
        sym_steps 3
        rw [add_pageOf_lo12Of]
        sym_step
        -- Build rotated state `st2`
        have hhead_masks : ∀ gx ∈ st1.groups, gx.groupId = g.groupId →
            gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
          intro gx hgx hgid_eq
          obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hgx
          have hk_eq : k1 = gPos :=
            Pure.nodup_map_getElem_eq hnd_gid hk1 hgPos (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg_def.symm))
          subst hk_eq; rw [hg_def]; exact ⟨hg_def ▸ hav0, hg_def ▸ hfm_ne⟩
        have ⟨hinv2, htbl2, hgrps2⟩ := Pure.rotateActiveRing_inv hinv1 hsc hring0 hhead_masks
        let st2 := Pure.rotateActiveRingState st1 sc g.groupId (gid1 :: tail)
        have hring2 : st2.activeRings[sc]? = some (gid1 :: (tail ++ [g.groupId])) := by
          dsimp only [st2, Pure.rotateActiveRingState]; rw [List.getElem?_set_self hsc_lt]; rfl
        have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
          dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
        have hrest_act2 : ∀ i, i ≠ sc → activeHeadMetaAddr st2 i = activeHeadMetaAddr st1 i := by
          intro i hi; unfold activeHeadMetaAddr; dsimp only [st2, Pure.rotateActiveRingState]
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
        have hnon_act2 :
            mallocCtxNonActiveSepAt vg ctxAddr st2 sc physBudget' slotsBudget' =
            mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget' :=
          mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
            rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act2
        have hact2 : activeHeadMetaAddr st2 sc = g1.metaAddr :=
          activeHeadMetaAddr_of_head hinv2 hring2 (hgrps2 ▸ hg1_mem) hg1_id
        have hctx_post2 :
            allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' =
            (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g1.metaAddr ∗
              mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget') := by
          rw [allocMetaStateSepAt_eq_active_split pl st2 hsc physBudget' slotsBudget',
            hact2, hnon_act2, active_addr_lsl3 ctxAddr hsc]
        -- Show `g1.activeIdx = g1.lastIdx`, hence `(fullSlotMask32 g1.activeIdx &&& g1.freedMask) ≠ 0#32`
        obtain ⟨hav1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
        have hwf_g1 := inv_groups_wf hinv1 g1 hg1_mem
        have hg1_last : g1.lastIdx < 32 := hwf_g1.2.2.2.2.2.1
        have hg1_act_le : g1.activeIdx ≤ g1.lastIdx := hwf_g1.2.2.2.2.2.2.1
        have hg1_fm_bnd : g1.freedMask.toNat < 2 ^ (g1.lastIdx + 1) :=
          hwf_g1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hg1_act_eq : g1.activeIdx = g1.lastIdx := by
          have hnot_lt : ¬ (g1.activeIdx < g1.lastIdx) := fun hlt =>
            hne_01 ((hg_uniq_act (hg_sc ▸ hsc) hact_lt g1 hg1_mem (hg1_sc.trans hg_sc.symm) hlt).symm.trans hg1_id)
          omega
        have hg1_mask_ne : (Pure.fullSlotMask32 g1.activeIdx &&& g1.freedMask) ≠ 0#32 := by
          rw [hg1_act_eq, fullSlotMask32_and_eq_self hg1_last hg1_fm_bnd]
          exact hfm1
        -- Reassemble `sepList (groupSepAt vg) st2.groups` (`= sepList (groupSepAt vg) st1.groups`) and extract `g1`
        have hg1Pos2 : g1Pos < st2.groups.length := hgrps2 ▸ hg1Pos
        have hg1_st2 : st2.groups[g1Pos]'hg1Pos2 = g1 := hg1_def
        refine reaches_bind_regs fun rb_cur hrb_cur => ?_
        have hsimd_cur : AllocSlotSimd rb0 rb_cur := by
          subst hrb_cur; exact allocSlotSimd_of_eq hsimd rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
        have hx22_cur : rb_cur.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by
          subst hrb_cur; dsimp only [etaRegs, ctxAddr]; rw [hmca]
        have hx2_cur : rb_cur.x2 = (st2.groups[g1Pos]'hg1Pos2).metaAddr := by
          subst hrb_cur; dsimp only [etaRegs]; exact congrArg Pure.GroupDesc.metaAddr hg1_st2.symm
        refine Reaches.mono_pre
          (P' := (ctx ∗ regsOwn rb_cur ∗ allocSlotFullStackSep rb0 sp' sc ∗
            allocMetaStateSepAt vg pl st2 physBudget' slotsBudget') ∗ sepList (groupSepAt vg) st2.groups)
          ?_ ?_
        · rw [hctx_post2, hgrps2]
          refine Entails.trans ?_
            (sepConj_mono_right _ (entails_reassemble_actGroup hgPos hab_mask))
          unfold allocSlotActGroupSepAt; simp only [hg_def, hnext0]; sep_frame
        · refine reaches_extract_actGroup hg1Pos2 fun ab1 hab1 => ?_
          have hflat2 :
              ((ctx ∗ regsOwn rb_cur ∗ allocSlotFullStackSep rb0 sp' sc ∗
                allocMetaStateSepAt vg pl st2 physBudget' slotsBudget') ∗
                allocSlotActGroupSepAt vg st2 g1Pos hg1Pos2 ab1) =
              (ctx ∗ regsOwn rb_cur ∗ allocSlotFullStackSep rb0 sp' sc ∗
                allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗
                allocSlotActGroupSepAt vg st2 g1Pos hg1Pos2 ab1) := by ac_rfl
          rw [hflat2]
          exact step_llsc_108_to_204 (rb := rb_cur) (st1 := st2) (gPos := g1Pos)
            (newActive := (st2.groups[g1Pos]'hg1Pos2).activeIdx) (activeByte' := ab1)
            (rest := tail ++ [g.groupId])
            hpl hcode hdeb hsp0 hsp_bound hsimd_cur hsc hreq_sc hx22_cur
            hg1Pos2 hinv2 (by rw [hg1_st2, hg1_id]; exact hring2) hring_lt2
            (htbl2.trans htbl) (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
            (AllocSlotPreActRel_rotate hrel hsc_lt hring0)
            (by rw [hg1_st2]; exact hav1)
            (Nat.le_refl _) (by rw [hg1_st2]; exact hg1_act_le) hab1
            (by rw [hg1_st2]; exact hg1_mask_ne) hx2_cur
            (by dsimp only [st2, Pure.rotateActiveRingState]; exact hphys_cap)

/-- Main activation entry `alloc_slot+0xa8 .. 0x204` matching `hcont_a8` of `allocSlot_dequeue_44`. -/
theorem allocSlot_activate_a8 {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hsc : sc < 48)
    (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hgPos : gPos < st1.groups.length)
    (hinv1 : Pure.MallocngStateInv st1)
    (hring : st1.activeRings[sc]? = some ((st1.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st1.activeRings[k]? = st0.activeRings[k]?)
    (htbl : st1.allocTable = st0.allocTable)
    (hmono : Pure.AllocSlotMetaMono st0 st1)
    (hrel : AllocSlotPreActRel st0 st1)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hfm_ne : (st1.groups[gPos]'hgPos).freedMask ≠ 0#32)
    (hx2 : rb.x2 = (st1.groups[gPos]'hgPos).metaAddr)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0xa8#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
        sepList (groupSepAt vg) st1.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  let physBudget' := physBudget
  let slotsBudget' := slotsBudget
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring List.mem_cons_self
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_freeable : g.freeable = true := hwf_g.2.2.2.2.2.2.2.1
  obtain ⟨_, hm_al, hm_lim⟩ := metaAddr_props_of_inv hinv1 hg_mem
  obtain ⟨_, _, hm8_al, hm8_bnd, hm28_al, hm28_bnd⟩ := metaAddr_off_bounds hm_al hm_lim
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]
    omega
  have hx2' : rb.x2 = g.metaAddr := hg_def ▸ hx2
  have hx22' : rb.x22 = Arm64.Obj.pageOf ctxAddr := by dsimp only [ctxAddr]; rw [← hmca]; exact hx22
  have hass :
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st1.groups) =
      ((ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget') ∗ sepList (groupSepAt vg) st1.groups) := by ac_rfl
  rw [hass]
  refine reaches_extract_actGroup hgPos fun activeByte hab_mask => ?_
  have hflat :
      ((ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget') ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte) =
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte) := by ac_rfl
  rw [hflat]
  unfold allocSlotActGroupSepAt
  simp only [hg_def, hg_freeable, hg_sc]
  let flags64 := Pure.packMetaFlags g.lastIdx true sc g.mapPages
  generalize hlo8_eq : BitVec.truncate 8 flags64 = lo8
  have hsplit8 : ptsToU64 (g.metaAddr + 32#64) .full flags64 =
      (ptsTo (g.metaAddr + 32#64) .full [lo8] ∗
        ptsTo ((g.metaAddr + 32#64) + 1#64) .full ((leBytes64 flags64).drop 1)) := by
    rw [ptsToU64_eq_u8_rest, hlo8_eq]; rfl
  rw [hsplit8]
  have hrb : rb = { etaRegs rb with
      sp := sp', x2 := g.metaAddr, x22 := Arm64.Obj.pageOf ctxAddr, x23 := BitVec.ofNat 64 sc } := by
    dsimp only [etaRegs]
    conv => lhs; rw [MachineRegs.eta_eq rb, hsimd.sp_eq, hx2', hx22', hx23, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]
  have ⟨hlo8_last, hlo8_bit5⟩ :
      lo8.zeroExtend 64 &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx ∧ lo8.getLsbD 5 = true := by
    rw [← hlo8_eq]; exact packMetaFlags_lo8_bits (mapPages := g.mapPages) hg_last (by omega)
  sym_steps 7
  have hubfx_last :
      BitVec.zeroExtend 64 lo8 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) =
      BitVec.ofNat 64 g.lastIdx := hlo8_last
  rw [hubfx_last, shift2_eq_of_lt32 hg_last]
  sym_branch hcmp_full
  · -- `b.eq 0x134` taken (`g.freedMask == fullSlotMask32 g.lastIdx`)
    sym_branch htbz
    · -- `tbz w1, #5, 0xc8`: impossible since `freeable = true` (`lo8.getLsbD 5 = true`)
      exfalso
      have hbit5 : (lo8.zeroExtend 64).getLsbD 5 = true := by
        simp [hlo8_bit5]
      rw [hbit5] at htbz; simp at htbz
    · -- `0x138 .. 0x14c`: rotate `ctx.active[sc] := g.nextMeta`, load `w4 := [x2 + 0x1c]`, jump to `0xc8`
      obtain ⟨hlen_rings, hrings_wf⟩ := inv_activeRings_wf hinv1
      obtain ⟨hnd_gid, _⟩ := inv_groups_nodup hinv1
      have hsc_lt : sc < st1.activeRings.length := by omega
      have hring0 : st1.activeRings[sc]? = some (g.groupId :: rest) := hg_def ▸ hring
      have hring_get : st1.activeRings[sc]'hsc_lt = g.groupId :: rest :=
        Option.some.inj ((List.getElem?_eq_getElem hsc_lt).symm.trans hring0)
      obtain ⟨_, hring_mem, hring_tail, hring_links⟩ := hrings_wf sc hsc_lt
      rw [hring_get] at hring_mem hring_tail hring_links
      have hlinks0 := (hring_links 0 (by simp) g hg_mem rfl).2
      have hal_act : (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat % 8 = 0 ∧
          (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3).toNat + 8 ≤ 2 ^ 64 := by
        rw [active_addr_lsl3 ctxAddr hsc]
        have h8 := hpl.ctx_align
        have hc := hpl.ctx_bound
        have hb8 : (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)).toNat + 8 ≤ 2 ^ 64 := by
          dsimp only [ctxAddr]; rw [← hmca]
          exact ctxAddr_off_bound (0x50 + 8 * sc) 8 hc (by omega)
        refine ⟨?_, hb8⟩
        dsimp only [ctxAddr]; rw [← hmca] at *
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 0x50 + 8 * sc < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_contextAtom.id).toNat + (0x50 + 8 * sc) < 2 ^ 64)]
        omega
      have hact0 : activeHeadMetaAddr st1 sc = g.metaAddr :=
        activeHeadMetaAddr_of_head hinv1 hring0 hg_mem rfl
      have hctx_pre :
          allocMetaStateSepAt vg pl st1 physBudget' slotsBudget' =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.metaAddr ∗
            mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget') := by
        rw [allocMetaStateSepAt_eq_active_split pl st1 hsc physBudget' slotsBudget',
          hact0, ← active_addr_lsl3 ctxAddr hsc]
      rw [hctx_pre]
      sym_steps 3
      rw [add_pageOf_lo12Of]
      sym_step
      -- Build rotated state `st2` (works uniformly for `rest = []` and `rest = gid1 :: tail`!)
      have hhead_masks : ∀ gx ∈ st1.groups, gx.groupId = g.groupId →
          gx.availMask = 0#32 ∧ gx.freedMask ≠ 0#32 := by
        intro gx hgx hgid_eq
        obtain ⟨k1, hk1, rfl⟩ := List.mem_iff_getElem.mp hgx
        have hk_eq : k1 = gPos :=
          Pure.nodup_map_getElem_eq hnd_gid hk1 hgPos (hgid_eq.trans (congrArg Pure.GroupDesc.groupId hg_def.symm))
        subst hk_eq; rw [hg_def]; exact ⟨hg_def ▸ hav0, hg_def ▸ hfm_ne⟩
      have ⟨hinv2, htbl2, hgrps2⟩ := Pure.rotateActiveRing_inv hinv1 hsc hring0 hhead_masks
      let st2 := Pure.rotateActiveRingState st1 sc g.groupId rest
      have hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getElem?_set_ne (by omega)]; exact hring_lt k hk
      have hrest_act2 : ∀ i, i ≠ sc → activeHeadMetaAddr st2 i = activeHeadMetaAddr st1 i := by
        intro i hi; unfold activeHeadMetaAddr; dsimp only [st2, Pure.rotateActiveRingState]
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi)]
      have hnon_act2 :
          mallocCtxNonActiveSepAt vg ctxAddr st2 sc physBudget' slotsBudget' =
          mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget' :=
        mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hrest_act2
      obtain ⟨g2Pos, hg2Pos, rest2, hring2, hnext_eq, hav2, hfm2⟩ :
          ∃ (g2Pos : Nat) (hg2Pos : g2Pos < st2.groups.length) (rest2 : List Nat),
            st2.activeRings[sc]? = some ((st2.groups[g2Pos]'hg2Pos).groupId :: rest2) ∧
            g.nextMeta = (st2.groups[g2Pos]'hg2Pos).metaAddr ∧
            (st2.groups[g2Pos]'hg2Pos).availMask = 0#32 ∧
            (st2.groups[g2Pos]'hg2Pos).freedMask ≠ 0#32 := by
        cases rest with
        | nil =>
          have hgPos2 : gPos < st2.groups.length := hgrps2 ▸ hgPos
          have hget2 : st2.groups[gPos]'hgPos2 = g := hg_def
          refine ⟨gPos, hgPos2, [], ?_, ?_, hget2 ▸ hg_def ▸ hav0, hget2 ▸ hg_def ▸ hfm_ne⟩
          · rw [hget2]; dsimp only [st2, Pure.rotateActiveRingState]
            rw [List.getElem?_set_self hsc_lt]; rfl
          · rw [hget2]; simpa [Pure.ringNext, find_gid_eq_some hnd_gid hg_mem] using hlinks0
        | cons gid1 tail =>
          obtain ⟨g1, hg1_mem, hg1_id, _⟩ := hring_mem gid1 (by simp)
          obtain ⟨g1Pos, hg1Pos, hg1_def⟩ := List.mem_iff_getElem.mp hg1_mem
          obtain ⟨hav1, hfm1⟩ := hring_tail gid1 (by simp) g1 hg1_mem hg1_id
          have hg1Pos2 : g1Pos < st2.groups.length := hgrps2 ▸ hg1Pos
          have hget2 : st2.groups[g1Pos]'hg1Pos2 = g1 := hg1_def
          refine ⟨g1Pos, hg1Pos2, tail ++ [g.groupId], ?_, ?_, hget2 ▸ hav1, hget2 ▸ hfm1⟩
          · rw [hget2, hg1_id]; dsimp only [st2, Pure.rotateActiveRingState]
            rw [List.getElem?_set_self hsc_lt]; rfl
          · rw [hget2]
            have hfind1 : st1.groups.find? (fun x => x.groupId == gid1) = some g1 := by
              rw [← hg1_id]; exact find_gid_eq_some hnd_gid hg1_mem
            simpa [Pure.ringNext, hfind1] using hlinks0
      have hact2 : activeHeadMetaAddr st2 sc = g.nextMeta := by
        rw [hnext_eq]
        exact activeHeadMetaAddr_of_head hinv2 hring2 (List.getElem_mem hg2Pos) rfl
      have hctx_post2 :
          allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' =
          (ptsToU64 (ctxAddr + (BitVec.ofNat 64 sc + 10#64) <<< 3) .full g.nextMeta ∗
            mallocCtxNonActiveSepAt vg ctxAddr st1 sc physBudget' slotsBudget') := by
        rw [allocMetaStateSepAt_eq_active_split pl st2 hsc physBudget' slotsBudget',
          hact2, hnon_act2, active_addr_lsl3 ctxAddr hsc]
      -- Reassemble `st2` state, extract `g2 := st2.groups[g2Pos]` to step `ldr w4, [x2, #0x1c]; b 0xc8`
      refine reaches_bind_regs fun rb_148 hrb_148 => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb_148 ∗ allocSlotFullStackSep rb0 sp' sc ∗
          allocMetaStateSepAt vg pl st2 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st2.groups)
        ?_ ?_
      · rw [hctx_post2, hgrps2]
        have hreasm := entails_reassemble_actGroup (vg := vg) hgPos hab_mask
        unfold allocSlotActGroupSepAt at hreasm
        simp only [hg_def, hg_freeable, hg_sc] at hreasm
        rw [show Pure.packMetaFlags g.lastIdx true sc g.mapPages = flags64 from rfl, hsplit8] at hreasm
        refine Entails.trans ?_
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ hreasm))))
        sep_frame
      · obtain ⟨g2, hg2_def⟩ : ∃ g2, st2.groups[g2Pos]'hg2Pos = g2 := ⟨_, rfl⟩
        have hg2_mem : g2 ∈ st2.groups := hg2_def ▸ List.getElem_mem hg2Pos
        obtain ⟨_, hm2_al, hm2_lim⟩ := metaAddr_props_of_inv hinv2 hg2_mem
        obtain ⟨_, _, _, _, hm2_28al, hm2_28bnd⟩ := metaAddr_off_bounds hm2_al hm2_lim
        have hnd2_gid := (inv_groups_nodup hinv2).1
        rw [sepList_extract_gid (groupSepAt vg) hnd2_gid hg2_mem rfl, groupSepAt_eq_links g2]
        have hx2_148 : rb_148.x2 = g2.metaAddr := by
          subst hrb_148; dsimp only [etaRegs]; exact hnext_eq.trans (congrArg Pure.GroupDesc.metaAddr hg2_def)
        have hrb_148_rw : rb_148 = { etaRegs rb_148 with x2 := g2.metaAddr } := by
          dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb_148, hx2_148, AtomSep.SimdRegs.eta_eq rb_148.simd]
        rw [hrb_148_rw]
        sym_steps 2
        refine reaches_bind_regs fun rb_c8 hrb_c8 => ?_
        have hsimd_c8 : AllocSlotSimd rb0 rb_c8 := by
          subst hrb_c8 hrb_148
          exact allocSlotSimd_of_eq hsimd rfl
            ((AtomSep.SimdRegs.eta_eq _).symm.trans (AtomSep.SimdRegs.eta_eq rb.simd).symm)
        have hx22_c8 : rb_c8.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by
          subst hrb_c8 hrb_148; dsimp only [etaRegs, ctxAddr]; rw [hmca]
        have hx23_c8 : rb_c8.x23 = BitVec.ofNat 64 sc := by
          subst hrb_c8 hrb_148; rfl
        have hx2_c8 : rb_c8.x2 = (st2.groups[g2Pos]'hg2Pos).metaAddr := by
          subst hrb_c8; dsimp only [etaRegs]; exact congrArg Pure.GroupDesc.metaAddr hg2_def.symm
        have hx4_c8 : rb_c8.x4 = ((st2.groups[g2Pos]'hg2Pos).freedMask).zeroExtend 64 := by
          subst hrb_c8; dsimp only [etaRegs]; rw [hg2_def]
        refine Reaches.mono_pre ?_
          (step_activate_c8 (rb := rb_c8) (st1 := st2) (gPos := g2Pos) (rest := rest2)
            hpl hcode hdeb hsc_ro hsp0 hsp_bound hsimd_c8 hsc hreq_sc
            hx22_c8 hx23_c8 hg2Pos hinv2 hring2 hring_lt2 (htbl2.trans htbl)
            (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
            (AllocSlotPreActRel_rotate hrel hsc_lt hring0)
            hav2 hfm2 hx2_c8 hx4_c8
            (by dsimp only [st2, Pure.rotateActiveRingState]; exact hphys_cap))
        rw [sepList_extract_gid (groupSepAt vg) hnd2_gid hg2_mem rfl, groupSepAt_eq_links g2]
        sep_frame
  · -- `b.eq 0x134` not taken: fall straight through to `0xc8`
    refine reaches_bind_regs fun rb_c8 hrb_c8 => ?_
    have hsimd_c8 : AllocSlotSimd rb0 rb_c8 := by
      subst hrb_c8; exact allocSlotSimd_of_eq hsimd rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm
    have hx22_c8 : rb_c8.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) := by
      subst hrb_c8; dsimp only [etaRegs, ctxAddr]; rw [hmca]
    have hx23_c8 : rb_c8.x23 = BitVec.ofNat 64 sc := by
      subst hrb_c8; rfl
    have hx2_c8 : rb_c8.x2 = (st1.groups[gPos]'hgPos).metaAddr := by
      subst hrb_c8; dsimp only [etaRegs]; exact congrArg Pure.GroupDesc.metaAddr hg_def.symm
    have hx4_c8 : rb_c8.x4 = ((st1.groups[gPos]'hgPos).freedMask).zeroExtend 64 := by
      subst hrb_c8; dsimp only [etaRegs]; rw [hg_def]
    refine Reaches.mono_pre ?_
      (step_activate_c8 (rb := rb_c8) hpl hcode hdeb hsc_ro hsp0 hsp_bound hsimd_c8
        hsc hreq_sc hx22_c8 hx23_c8 hgPos hinv1 hring hring_lt htbl hmono hrel hav0 hfm_ne
        hx2_c8 hx4_c8 hphys_cap)
    have hreasm := entails_reassemble_actGroup (vg := vg) hgPos hab_mask
    unfold allocSlotActGroupSepAt at hreasm
    simp only [hg_def, hg_freeable, hg_sc] at hreasm
    rw [show Pure.packMetaFlags g.lastIdx true sc g.mapPages = flags64 from rfl, hsplit8] at hreasm
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ hreasm))))
    sep_frame

end VerifiedLibraries.Mallocng

end
