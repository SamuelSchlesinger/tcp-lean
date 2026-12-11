/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase

/-!
# Slot Activation Base & LL/SC Mask Update in `alloc_slot` (`AllocSlotActivateBase`)

Provides:
1. `groupSepActRest` / `groupSep_eq_act` decomposition and pure bitfield / page-cross termination
   witnesses (`bumpExitsAux_192`),
2. `activateHeadGroupState_sc0_act` and `activateHeadGroupState_last0_sc` invariant preservation,
3. `step_llsc_108_to_204`: `alloc_slot+0x108 .. 0x130` + `0x1c0 .. 0x204` (`ldaxr`/`stlxr` atomic
   mask activation via `Reaches.intro_exclFuel` + `sym_stxr` + `Pure.activateHeadGroup_inv`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `groupSep` Decomposition & Pure Bitfield / Loop Arithmetic -/

/-- Portion of `groupSep g` untouched during `alloc_slot+0xa8 .. 0x1e4` activation
    (invariant under updating `activeIdx`, `availMask`, and `freedMask`). -/
@[irreducible] def groupSepActRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗
     vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

abbrev groupSepActRest (g : Pure.GroupDesc) : SepProp := groupSepActRestAt .gib64 g

@[simp] theorem groupSepActRestAt_gib64 : groupSepActRestAt .gib64 = groupSepActRest := rfl

theorem groupSepAt_eq_act {vg : VaGranularity} (g : Pure.GroupDesc) :
    groupSepAt vg g =
      (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        groupSepActRestAt vg g) := by
  unfold groupSepAt groupSepActRestAt
  dsimp only
  ac_rfl

theorem groupSep_eq_act (g : Pure.GroupDesc) :
    groupSep g =
      (ptsToU64 g.metaAddr .full g.prevMeta ∗
        ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        (∃ₛ activeByte : BitVec 8,
          ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
          ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
        groupSepActRest g) := by
  simpa [groupSepAt_gib64] using groupSepAt_eq_act (vg := .gib64) g

theorem groupSepActRestAt_activate {vg : VaGranularity} (g : Pure.GroupDesc)
    (na : Nat) (av fm : BitVec 32) :
    groupSepActRestAt vg { g with activeIdx := na, availMask := av, freedMask := fm } =
      groupSepActRestAt vg g := by
  unfold groupSepActRestAt
  have hslot : slotSep { g with activeIdx := na, availMask := av, freedMask := fm } = slotSep g := by
    funext ⟨sl, idx⟩
    unfold slotSep Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr Pure.GroupDesc.stride
    rfl
  rw [hslot]
  rfl

theorem groupSepActRest_activate (g : Pure.GroupDesc)
    (na : Nat) (av fm : BitVec 32) :
    groupSepActRest { g with activeIdx := na, availMask := av, freedMask := fm } =
      groupSepActRest g :=
  groupSepActRestAt_activate (vg := .gib64) g na av fm

/-- If `freed ≠ 0#32` and `freed.toNat < 2 ^ (lastIdx + 1)` with `lastIdx < 32`, then
    `(fullSlotMask32 lastIdx &&& freed) = freed`. -/
theorem fullSlotMask32_and_eq_self {lastIdx : Nat} {freed : BitVec 32}
    (hlast : lastIdx < 32) (hbound : freed.toNat < 2 ^ (lastIdx + 1)) :
    Pure.fullSlotMask32 lastIdx &&& freed = freed := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, Pure.fullSlotMask32_getLsbD hlast]
  by_cases hle : i ≤ lastIdx
  · simp [hle]
  · have hf := Pure.getLsbD_false_of_toNat_lt_pow32 hbound (by omega : lastIdx + 1 ≤ i)
    simp [hle, hf]

/-- If `(fullSlotMask32 activeIdx &&& freed) = 0#32` while `freed ≠ 0#32` and
    `freed.toNat < 2 ^ (lastIdx + 1)` with `activeIdx ≤ lastIdx < 32`, then `activeIdx < lastIdx`. -/
theorem activeIdx_lt_of_mask_and_zero {activeIdx lastIdx : Nat} {freed : BitVec 32}
    (hact_le : activeIdx ≤ lastIdx) (hlast : lastIdx < 32)
    (hbound : freed.toNat < 2 ^ (lastIdx + 1))
    (hfm_ne : freed ≠ 0#32)
    (hand0 : (Pure.fullSlotMask32 activeIdx &&& freed) = 0#32) :
    activeIdx < lastIdx := by
  refine Nat.lt_of_le_of_ne hact_le fun heq => ?_
  subst heq
  rw [fullSlotMask32_and_eq_self hlast hbound] at hand0
  exact hfm_ne hand0

/-- Tail-recursive termination witness for `alloc_slot+0x178 .. 0x190`:
    for `1 ≤ sc < 48` and `oldAct < 31`, advancing `w1 := stride + w1` while
    `((w2 - 1) ^^^ w1).sle 0xfff#32` exits within `192` (`12 × 16`) iterations. -/
def bumpExitsAux (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpExitsAux stride n w2 else true

private def bumpChunk (stride : BitVec 32) : Nat → BitVec 32 → Option (BitVec 32)
  | 0, w1 => some w1
  | n + 1, w1 =>
      let w2 := stride + w1
      let w0 := (w2 - 1#32) ^^^ w1
      if w0.sle 0xfff#32 then bumpChunk stride n w2 else none

private def bumpChunksExit (stride : BitVec 32) : Nat → BitVec 32 → Bool
  | 0, _ => false
  | c + 1, w1 =>
      match bumpChunk stride 16 w1 with
      | none => true
      | some w1' => bumpChunksExit stride c w1'

private theorem bumpChunk_sound (stride : BitVec 32) :
    ∀ (m k : Nat) (w1 : BitVec 32),
      (match bumpChunk stride m w1 with
       | none => true
       | some w1' => bumpExitsAux stride k w1') = true →
      bumpExitsAux stride (m + k) w1 = true
  | 0, k, w1, h => by simpa [bumpChunk] using h
  | m + 1, k, w1, h => by
      unfold bumpChunk at h
      rw [Nat.succ_add]
      unfold bumpExitsAux
      dsimp only at h ⊢
      cases hsle : ((stride + w1 - 1#32) ^^^ w1).sle 0xfff#32
      · rfl
      · simp only [hsle, ↓reduceIte] at h ⊢
        exact bumpChunk_sound stride m k (stride + w1) h

private theorem bumpChunksExit_sound (stride : BitVec 32) :
    ∀ (c : Nat) (w1 : BitVec 32),
      bumpChunksExit stride c w1 = true →
      bumpExitsAux stride (16 * c) w1 = true
  | 0, _, h => by simp [bumpChunksExit] at h
  | c + 1, w1, h => by
      unfold bumpChunksExit at h
      have hmul : 16 * (c + 1) = 16 + 16 * c := by omega
      rw [hmul]
      apply bumpChunk_sound stride 16 (16 * c) w1
      cases hch : bumpChunk stride 16 w1 with
      | none => rfl
      | some w1' =>
          rw [hch] at h
          exact bumpChunksExit_sound stride c w1' h

private def bumpExits192ForPair (s : Fin 48) (oldAct : Fin 31) : Bool :=
  if s.val == 0 then true
  else
    let stride : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride s.val)
    bumpChunksExit stride 12 (BitVec.ofNat 32 (oldAct.val + 2) * stride + 0x10#32)

private theorem bumpExits192_fin (s : Fin 48) (oldAct : Fin 31) :
    bumpExits192ForPair s oldAct = true := by
  revert s oldAct; decide

theorem bumpExitsAux_192 {sc oldAct : Nat}
    (hsc0 : sc ≠ 0) (hsc48 : sc < 48) (hold : oldAct < 31) :
    let stride : BitVec 32 := BitVec.ofNat 32 (Pure.sizeClassStride sc)
    bumpExitsAux stride 192 (BitVec.ofNat 32 (oldAct + 2) * stride + 0x10#32) = true := by
  have h := bumpExits192_fin ⟨sc, hsc48⟩ ⟨oldAct, hold⟩
  unfold bumpExits192ForPair at h
  dsimp only at h
  have hne : (sc == 0) = false := beq_false_of_ne hsc0
  rw [hne] at h
  exact bumpChunksExit_sound _ 12 _ h

theorem activateHeadGroupState_sc0_act {st : Pure.MallocngState}
    (hsc0_act : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx)
    {gPos newActive : Nat} (hgPos : gPos < st.groups.length)
    (hact_ge : (st.groups[gPos]'hgPos).activeIdx ≤ newActive)
    (hact_le : newActive ≤ (st.groups[gPos]'hgPos).lastIdx) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos newActive).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.activateHeadGroupState
  rw [List.getElem?_eq_getElem hgPos]
  intro gx hgx hsc0
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
  have hi_old : i < st.groups.length := by simpa using hi
  by_cases hij : i = gPos
  · subst hij
    simp only [List.getElem_set_self] at hsc0 ⊢
    have h0 := hsc0_act (st.groups[i]'hi_old) (List.getElem_mem hi_old) hsc0
    omega
  · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc0 ⊢
    exact hsc0_act (st.groups[i]'hi_old) (List.getElem_mem hi_old) hsc0

theorem activateHeadGroupState_last0_sc {st : Pure.MallocngState}
    (hlast0_sc : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc)
    {gPos newActive : Nat} (hgPos : gPos < st.groups.length) :
    ∀ g ∈ (Pure.activateHeadGroupState st gPos newActive).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  unfold Pure.activateHeadGroupState
  rw [List.getElem?_eq_getElem hgPos]
  intro gx hgx hsc48 hlast0 hmp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
  have hi_old : i < st.groups.length := by simpa using hi
  by_cases hij : i = gPos
  · subst hij
    simp only [List.getElem_set_self] at hsc48 hlast0 hmp ⊢
    exact hlast0_sc (st.groups[i]'hi_old) (List.getElem_mem hi_old) hsc48 hlast0 hmp
  · simp only [List.getElem_set_ne (Ne.symm hij)] at hsc48 hlast0 hmp ⊢
    exact hlast0_sc (st.groups[i]'hi_old) (List.getElem_mem hi_old) hsc48 hlast0 hmp

/-! ## 2. `packMetaFlags` Subslice Splits & LL/SC Activation (`0x108 .. 0x130` + `0x1c0 .. 0x204`) -/

theorem ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (BitVec.truncate 8 v) ∗
        ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have hb0 : v.extractLsb' 0 8 = BitVec.truncate 8 v := by
    ext i hi; simp [BitVec.extractLsb', BitVec.truncate]
  have hbytes : leBytes64 v = [BitVec.truncate 8 v] ++ (leBytes64 v).drop 1 := by
    unfold leBytes64; simp [hb0]
  unfold ptsToU64 ptsToU8
  rw [hbytes, ptsTo_append (by simp)]
  rfl

theorem ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (BitVec.truncate 16 v) ∗
        ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : v.extractLsb' 0 8 = (BitVec.truncate 16 v).extractLsb' 0 8 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb', BitVec.truncate]
  have hb1 : v.extractLsb' 8 8 = (BitVec.truncate 16 v).extractLsb' 8 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', BitVec.truncate, BitVec.toNat_ofNat, BitVec.toNat_setWidth,
      Nat.shiftRight_eq_div_pow]
    omega
  have hbytes : leBytes64 v = leBytes16 (BitVec.truncate 16 v) ++ (leBytes64 v).drop 2 := by
    unfold leBytes64 leBytes16; simp [hb0, hb1]
  unfold ptsToU64 ptsToU16
  rw [hbytes, ptsTo_append (by simp)]
  rfl

theorem packMetaFlags_lo8_eq {lastIdx sc mapPages : Nat}
    (hlast : lastIdx < 32) (hsc : sc < 64) :
    BitVec.truncate 8 (Pure.packMetaFlags lastIdx true sc mapPages) =
      BitVec.truncate 8 (Pure.packMetaFlags lastIdx true sc 0) := by
  unfold Pure.packMetaFlags
  rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt hsc]
  ext i hi
  simp [BitVec.truncate]

theorem packMetaFlags_lo8_bits {lastIdx sc mapPages : Nat}
    (hlast : lastIdx < 32) (hsc : sc < 64) :
    let b8 := BitVec.truncate 8 (Pure.packMetaFlags lastIdx true sc mapPages)
    (b8.zeroExtend 64 &&& 0x1f#64) = BitVec.ofNat 64 lastIdx ∧
    b8.getLsbD 5 = true := by
  dsimp only
  rw [packMetaFlags_lo8_eq hlast hsc]
  have hfin : ∀ (l : Fin 32) (s : Fin 64),
      let b8 := BitVec.truncate 8 (Pure.packMetaFlags l.val true s.val 0)
      decide ((b8.zeroExtend 64 &&& 0x1f#64) = BitVec.ofNat 64 l.val ∧
        b8.getLsbD 5 = true) = true := by decide
  exact of_decide_eq_true (hfin ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩)

theorem packMetaFlags_lo16_sc {lastIdx sc mapPages : Nat}
    (hlast : lastIdx < 32) (hsc : sc < 64) :
    let h16 := BitVec.truncate 16 (Pure.packMetaFlags lastIdx true sc mapPages)
    ((h16.zeroExtend 64 >>> 6) &&& 0x3f#64) = BitVec.ofNat 64 sc := by
  dsimp only
  have h0 :
      ((BitVec.truncate 16 (Pure.packMetaFlags lastIdx true sc mapPages)).zeroExtend 64 >>> 6) &&& 0x3f#64 =
      ((BitVec.truncate 16 (Pure.packMetaFlags lastIdx true sc 0)).zeroExtend 64 >>> 6) &&& 0x3f#64 := by
    unfold Pure.packMetaFlags
    rw [Nat.mod_eq_of_lt hlast, Nat.mod_eq_of_lt hsc]
    ext i hi
    by_cases hi6 : i < 6
    · have h16 : 6 + i < 16 := by omega
      have h12 : 6 + i < 12 := by omega
      simp [BitVec.truncate, BitVec.zeroExtend, h16, h12]
    · have hm6 : (0x3f#64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 0x3f < 2 ^ 6) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hm6]
  rw [h0]
  have hfin : ∀ (l : Fin 32) (s : Fin 64),
      (((BitVec.truncate 16 (Pure.packMetaFlags l.val true s.val 0)).zeroExtend 64 >>> 6) &&& 0x3f#64) =
        BitVec.ofNat 64 s.val := by decide
  exact hfin ⟨lastIdx, hlast⟩ ⟨sc, hsc⟩

/-- Frame-polymorphic stepper for the `ldaxr`/`stlxr` atomic mask loop at `alloc_slot+0x1cc .. 0x1e0`. -/
private theorem step_llsc_loop_1cc {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {mAddr : BitVec 64} {fm fm' : BitVec 32}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hm28_al : (mAddr + 28#64).toNat % 4 = 0)
    (_hm28_bnd : (mAddr + 28#64).toNat + 4 ≤ 2 ^ 64) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x5 = mAddr + 28#64 →
      rb.x1 = fm.zeroExtend 64 →
      rb.x4 = fm'.zeroExtend 64 →
      (∀ rb' : MachineRegs,
        rb'.sp = rb.sp → rb'.x0 = rb.x0 → rb'.x1 = rb.x1 → rb'.x2 = rb.x2 →
        rb'.x3 = rb.x3 → rb'.x4 = rb.x4 → rb'.x5 = rb.x5 →
        rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 → rb'.x22 = rb.x22 →
        rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
        rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
        rb'.simd = rb.simd →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x1e0#64)
          (ctx ∗ regsOwn rb' ∗ ptsToU32 (mAddr + 28#64) .full fm' ∗ F)
          post) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x1cc#64)
        (ctx ∗ regsOwn rb ∗ ptsToU32 (mAddr + 28#64) .full fm ∗ exclFuel k ∗ F)
        post := by
  intro k rb hx5 hx1 hx4 hcont
  induction k generalizing rb with
  | zero =>
    have hrb : rb = { etaRegs rb with x5 := mAddr + 28#64, x1 := fm.zeroExtend 64, x4 := fm'.zeroExtend 64 } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx5, hx1, hx4, AtomSep.SimdRegs.eta_eq rb.simd]
    rw [hrb]; unfold ptsToU32; sym_steps 3
    sym_stxr hk
    · sym_step
      let rb_ok := { etaRegs rb with
        x1 := fm.zeroExtend 64, x4 := fm'.zeroExtend 64,
        x5 := mAddr + 28#64, x6 := BitVec.zeroExtend 64 (BitVec.truncate 32 0#64), pstate := subPState fm fm }
      refine Reaches.mono_pre ?_ (hcont rb_ok rfl rfl hx1.symm rfl rfl hx4.symm hx5.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm)
      dsimp only [rb_ok, etaRegs]; unfold ptsToU32; sep_frame
    · omega
  | succ k ih =>
    have hrb : rb = { etaRegs rb with x5 := mAddr + 28#64, x1 := fm.zeroExtend 64, x4 := fm'.zeroExtend 64 } := by
      dsimp only [etaRegs]; conv => lhs; rw [MachineRegs.eta_eq rb, hx5, hx1, hx4, AtomSep.SimdRegs.eta_eq rb.simd]
    rw [hrb]; unfold ptsToU32; sym_steps 3
    sym_stxr _hk
    · sym_step
      let rb_ok := { etaRegs rb with
        x1 := fm.zeroExtend 64, x4 := fm'.zeroExtend 64,
        x5 := mAddr + 28#64, x6 := BitVec.zeroExtend 64 (BitVec.truncate 32 0#64), pstate := subPState fm fm }
      refine Reaches.mono_pre ?_ (hcont rb_ok rfl rfl hx1.symm rfl rfl hx4.symm hx5.symm
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (AtomSep.SimdRegs.eta_eq rb.simd).symm)
      dsimp only [rb_ok, etaRegs]; unfold ptsToU32; sep_frame
    · sym_step
      let rb_fail := { etaRegs rb with
        x1 := fm.zeroExtend 64, x4 := fm'.zeroExtend 64,
        x5 := mAddr + 28#64, x6 := BitVec.zeroExtend 64 (BitVec.truncate 32 1#64), pstate := subPState fm fm }
      refine Reaches.mono_pre ?_ (ih rb_fail rfl rfl rfl fun rb' hsp hx0 hx1' hx2 hx3 hx4' hx5'
        hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx30 hsimd =>
        hcont rb' hsp hx0 (hx1'.trans hx1.symm) hx2 hx3 (hx4'.trans hx4.symm) (hx5'.trans hx5.symm)
          hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28 hx29 hx30
          (hsimd.trans (AtomSep.SimdRegs.eta_eq rb.simd).symm))
      dsimp only [rb_fail, etaRegs]; unfold ptsToU32; sep_frame

theorem groupAddr_off8_bound {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hmem : g ∈ st.groups) :
    (g.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := by
  have hwf := inv_groups_wf hinv g hmem
  unfold Pure.GroupWf at hwf
  obtain ⟨_, _, _, _, _, _, _, _, hsc_or, hsc63, _, hmp_pos, hmp_zero, _, _⟩ := hwf
  have hlim_val : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hg16 : g.groupAddr.toNat + 16 ≤ USER_VA_LIMIT := by
    by_cases hmp : 0 < g.mapPages
    · obtain ⟨_, _, _, hfit, hlim⟩ := hmp_pos hmp
      rw [hlim_val] at hlim
      omega
    · have hmp0 : g.mapPages = 0 := by omega
      obtain ⟨_, hfit, hlim⟩ := hmp_zero hmp0
      rw [hlim_val] at hlim
      rcases hsc_or with h48 | h63
      · have hstr : g.stride = Pure.sizeClassStride g.sc := by
          unfold Pure.GroupDesc.stride Pure.groupStride
          simp [hmp0, h48]
        have hbnd := (Pure.sizeClassStride_bounds h48).1
        have hmul : 16 ≤ (g.lastIdx + 1) * g.stride := by
          rw [hstr]
          exact Nat.le_trans hbnd (Nat.le_mul_of_pos_left _ (by omega))
        omega
      · exfalso
        have := (hsc63 h63).2.1
        omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 8 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 8 < 2 ^ 64)]
  omega

/-- Spatial group state at `alloc_slot+0x108` where group `gPos` has `[groupAddr + 8]` holding
    `activeByte'` (either unchanged from `g.activeIdx` or bumped to `newActive`). -/
def allocSlotActGroupSepAt (vg : VaGranularity) (st : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st.groups.length) (activeByte' : BitVec 8) : SepProp :=
  let g := st.groups[gPos]'hgPos
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsTo (g.groupAddr + 8#64) .full [activeByte'] ∗
  groupSepActRestAt vg g ∗
  sepList (groupSepAt vg) (st.groups.take gPos ++ st.groups.drop (gPos + 1))

abbrev allocSlotActGroupSep (st : Pure.MallocngState) (gPos : Nat)
    (hgPos : gPos < st.groups.length) (activeByte' : BitVec 8) : SepProp :=
  allocSlotActGroupSepAt .gib64 st gPos hgPos activeByte'

private theorem sc_sub7_ule31 {sc : Nat} (hsc : sc < 48)
    (hle : BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32 ≤ 31#32) :
    sc - 7 < 32 ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32) =
      BitVec.ofNat 64 (sc - 7) := by
  have hfin : ∀ s : Fin 48,
      decide (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 7#32 ≤ 31#32 →
        s.val - 7 < 32 ∧
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 s.val) - 7#32) =
          BitVec.ofNat 64 (s.val - 7)) = true := by decide
  exact (of_decide_eq_true (hfin ⟨sc, hsc⟩)) hle

theorem activeByte_ubfx5_eq {b : BitVec 8} {na : Nat}
    (hna : na < 32) (hb : b &&& 0x1f#8 = BitVec.ofNat 8 (na % 32)) :
    (b.zeroExtend 64 &&& 0x1f#64) = BitVec.ofNat 64 na := by
  rw [Nat.mod_eq_of_lt hna] at hb
  have h1 : b.zeroExtend 64 &&& 0x1f#64 = (b &&& 0x1f#8).zeroExtend 64 := by
    ext i hi
    by_cases hi8 : i < 8
    · simp [BitVec.zeroExtend, hi8]
    · have hm : (0x1f#64)[i] = false := by
        rw [BitVec.getElem_eq_testBit_toNat]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (by decide : 0x1f < 2 ^ 8) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [BitVec.zeroExtend, hm]
  rw [h1, hb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : na < 256),
    Nat.mod_eq_of_lt (by omega : na < 2 ^ 64)]

private theorem find_set_metaAddr (gs : List Pure.GroupDesc) (pos : Nat) (g' : Pure.GroupDesc)
    (hpos : pos < gs.length)
    (hgid : g'.groupId = (gs[pos]'hpos).groupId)
    (hma : g'.metaAddr = (gs[pos]'hpos).metaAddr) (id : Nat) :
    (match (gs.set pos g').find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) =
    (match gs.find? (fun x => x.groupId == id) with
     | some x => x.metaAddr | none => 0#64) := by
  induction gs generalizing pos with
  | nil => cases hpos
  | cons hd tl ih =>
    cases pos with
    | zero =>
      simp only [List.getElem_cons_zero] at hgid hma
      simp only [List.set_cons_zero, List.find?_cons, hgid]
      cases hd.groupId == id <;> simp [hma]
    | succ p' =>
      simp only [List.set_cons_succ, List.find?_cons]
      cases hd.groupId == id
      · exact ih p' (Nat.lt_of_succ_lt_succ hpos) hgid hma
      · rfl

theorem allocMetaStateSepAt_set_group {vg : VaGranularity} (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos : Nat) (g' : Pure.GroupDesc)
    (hgPos : gPos < st.groups.length)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hma : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr)
    (physB slotsB : Nat) :
    allocMetaStateSepAt vg pl st physB slotsB =
      allocMetaStateSepAt vg pl { st with groups := st.groups.set gPos g' } physB slotsB := by
  let st' : Pure.MallocngState := { st with groups := st.groups.set gPos g' }
  have hhead : ∀ i, activeHeadMetaAddr st' i = activeHeadMetaAddr st i := by
    intro i; unfold activeHeadMetaAddr; dsimp only [st']
    cases (st.activeRings.getD i []).head? with
    | none => rfl
    | some gid_i => exact find_set_metaAddr st.groups gPos g' hgPos hgid hma gid_i
  rw [allocMetaStateSepAt_eq_active_split pl st (by decide : 0 < 48),
    allocMetaStateSepAt_eq_active_split pl st' (by decide : 0 < 48), hhead 0,
    mallocCtxNonActiveSepAt_congr_ring _ (st := st) (st' := st') physB slotsB
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun i _ => hhead i)]

theorem allocMetaStateSep_set_group (pl : LinkPlacement)
    (st : Pure.MallocngState) (gPos : Nat) (g' : Pure.GroupDesc)
    (hgPos : gPos < st.groups.length)
    (hgid : g'.groupId = (st.groups[gPos]'hgPos).groupId)
    (hma : g'.metaAddr = (st.groups[gPos]'hgPos).metaAddr)
    (physB slotsB : Nat) :
    allocMetaStateSep pl st physB slotsB =
      allocMetaStateSep pl { st with groups := st.groups.set gPos g' } physB slotsB := by
  simpa [allocMetaStateSepAt_gib64] using
    allocMetaStateSepAt_set_group (vg := .gib64) pl st gPos g' hgPos hgid hma physB slotsB

theorem allocSlotSimd_of_eq {rb0 rb rb' : MachineRegs}
    (hsimd : AllocSlotSimd rb0 rb) (hsp : rb'.sp = rb0.sp - 0x60#64)
    (hs : rb'.simd = rb.simd) : AllocSlotSimd rb0 rb' :=
  ⟨hsp, hs ▸ hsimd.d8_eq, hs ▸ hsimd.d9_eq, hs ▸ hsimd.d10_eq, hs ▸ hsimd.d11_eq,
    hs ▸ hsimd.d12_eq, hs ▸ hsimd.d13_eq, hs ▸ hsimd.d14_eq, hs ▸ hsimd.d15_eq⟩

/-- Pre-activation relation from `st0` to `st1` across `rotateActiveRingState` /
    `dequeueEmptyHeadState` steps that preserve `PoolStructInvWithInFlight`, group metadata/slots,
    `metaAreas`, `freeMetaRing`, `availMetaCount`, and `nextGroupId`. -/
def AllocSlotPreActRel (st0 st1 : Pure.MallocngState) : Prop :=
  (∀ k, Pure.PoolStructInvWithInFlight st0 k → Pure.PoolStructInvWithInFlight st1 k) ∧
  st1.groups.length = st0.groups.length ∧
  (∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    let g1 := st1.groups[i]'h1
    let g0 := st0.groups[i]'h0
    g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.lastIdx = g0.lastIdx ∧
    g1.mapPages = g0.mapPages ∧ g1.stride = g0.stride ∧ g1.slots = g0.slots) ∧
  st1.metaAreas.length = st0.metaAreas.length ∧
  st1.freeMetaRing.length + st1.availMetaCount = st0.freeMetaRing.length + st0.availMetaCount ∧
  st1.nextGroupId = st0.nextGroupId

theorem AllocSlotPreActRel_refl (st : Pure.MallocngState) :
    AllocSlotPreActRel st st :=
  ⟨fun _ h => h, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem AllocSlotPreActRel_rotate {st0 st1 : Pure.MallocngState} {sc gid : Nat} {rest : List Nat}
    (hrel : AllocSlotPreActRel st0 st1)
    (hsc_len : sc < st1.activeRings.length)
    (hring : st1.activeRings[sc]? = some (gid :: rest)) :
    AllocSlotPreActRel st0 (Pure.rotateActiveRingState st1 sc gid rest) :=
  ⟨fun k hp => (Pure.PoolStructInvWithInFlight_rotateActiveRing (hrel.1 k hp) hsc_len hring).1,
    hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2⟩

theorem filter_map_eq_of_getElem {α : Type} {gs1 gs0 : List α} (p : α → Bool) (f : α → Nat)
    (hlen : gs1.length = gs0.length)
    (hpt : ∀ (i : Nat) (h1 : i < gs1.length) (h0 : i < gs0.length),
      p (gs1[i]'h1) = p (gs0[i]'h0) ∧ f (gs1[i]'h1) = f (gs0[i]'h0)) :
    (gs1.filter p).map f = (gs0.filter p).map f := by
  induction gs1 generalizing gs0 with
  | nil =>
    cases gs0 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x1 xs1 ih =>
    cases gs0 with
    | nil => simp at hlen
    | cons x0 xs0 =>
      obtain ⟨hp0, hf0⟩ := hpt 0 (by simp) (by simp)
      have htail := ih (Nat.succ.inj hlen) fun i h1 h0 =>
        hpt (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h0)
      simp only [List.getElem_cons_zero] at hp0 hf0
      dsimp only [List.filter]
      rw [hp0]
      cases p x0 <;> simp [hf0, htail]

theorem AllocSlotExtraPost_of_preActRel (fastSmall : Bool) (sc req : Nat)
    {st0 st1 : Pure.MallocngState} {gPos physBudget slotsBudget : Nat}
    (hrel : AllocSlotPreActRel st0 st1) :
    AllocSlotExtraPost fastSmall sc req st0 st1 gPos physBudget slotsBudget physBudget slotsBudget := by
  rcases hrel with ⟨hpool, hlen, hpt, hma, hcnt, hng⟩
  have hsl : Pure.slottedUserAllocCount st1 = Pure.slottedUserAllocCount st0 := by
    unfold Pure.slottedUserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hmm : Pure.mmap63UserAllocCount st1 = Pure.mmap63UserAllocCount st0 := by
    unfold Pure.mmap63UserAllocCount
    refine congrArg List.sum (filter_map_eq_of_getElem _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨_, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hsla : ∀ gidLo, Pure.slottedUserAllocCountAfter st1 gidLo =
      Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
    unfold Pure.slottedUserAllocCountAfter
    refine congrArg List.sum (filter_map_eq_of_getElem _ _ hlen fun i h1 h0 => ?_)
    obtain ⟨hgid_eq, hsc_eq, _, _, _, hsl_eq⟩ := hpt i h1 h0
    exact ⟨by simp [hsc_eq, hgid_eq], by unfold Pure.GroupDesc.userAllocCount; rw [hsl_eq]⟩
  have hphys : st1.groups.map Pure.GroupDesc.physBytes = st0.groups.map Pure.GroupDesc.physBytes := by
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi0
    simp only [List.getElem_map]
    obtain ⟨_, _, _, hmp_eq, _, _⟩ := hpt i (by simpa using hi1) (by simpa using hi0)
    unfold Pure.GroupDesc.physBytes; rw [hmp_eq]
  exact AllocSlotExtraPost_of_no_mmap fastSmall sc req
    (fun k hp => (hpool k hp).toExceptAt gPos) hsl hmm hsla (by omega) ⟨hlen, hpt⟩ hma (by omega)
    (congrArg List.sum hphys)

private theorem AllocSlotPreActRel_activateHeadGroup {st0 st1 : Pure.MallocngState}
    {gPos newActive : Nat}
    (hrel : AllocSlotPreActRel st0 st1)
    (hinv1 : Pure.MallocngStateInv st1)
    (hgPos : gPos < st1.groups.length)
    (hav0 : (st1.groups[gPos]'hgPos).availMask = 0#32)
    (hact_le : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hne : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32) :
    AllocSlotPreActRel st0 (Pure.activateHeadGroupState st1 gPos newActive) := by
  rcases hrel with ⟨hpool, hlen, hpt, hma, hcnt, hng⟩
  let g := st1.groups[gPos]'hgPos
  let g' : Pure.GroupDesc := { g with
    activeIdx := newActive
    availMask := Pure.fullSlotMask32 newActive &&& g.freedMask
    freedMask := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)) }
  have hst'_eq : Pure.activateHeadGroupState st1 gPos newActive =
      { st1 with groups := st1.groups.set gPos g' } := by
    unfold Pure.activateHeadGroupState; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨fun k hp => (Pure.PoolStructInvWithInFlight_activateHeadGroup hinv1 (hpool k hp) hgPos hav0 hact_le hne).1,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst'_eq]; simp [hlen]
  · intro i hi' hi0
    have hi1 : i < st1.groups.length := hlen ▸ hi0
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hpt i hi1 hi0
    by_cases hij : i = gPos
    · subst hij
      have hget' : (Pure.activateHeadGroupState st1 i newActive).groups[i]'hi' = g' := by
        simp [hst'_eq]
      rw [hget']
      exact ⟨e1, e2, e3, e4, e5, e6⟩
    · have hget' : (Pure.activateHeadGroupState st1 gPos newActive).groups[i]'hi' = st1.groups[i]'hi1 := by
        simp [hst'_eq, List.getElem_set_ne (Ne.symm hij)]
      rw [hget']
      exact ⟨e1, e2, e3, e4, e5, e6⟩
  · rw [hst'_eq]; exact hma
  · rw [hst'_eq]; exact hcnt
  · rw [hst'_eq]; exact hng

/-- Steps `alloc_slot+0x108 .. 0x130` + `0x1c0 .. 0x204` (`ldaxr`/`stlxr` mask activation)
    into `allocSlot_bounces_dec_254` or `allocSlot_restore_pop_200`. -/
theorem step_llsc_108_to_204 {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st0 st1 : Pure.MallocngState}
    {gPos newActive : Nat} {activeByte' : BitVec 8} {rest : List Nat}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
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
    (hact_ge : (st1.groups[gPos]'hgPos).activeIdx ≤ newActive)
    (hact_le : newActive ≤ (st1.groups[gPos]'hgPos).lastIdx)
    (hact_byte : activeByte' &&& 0x1f#8 = BitVec.ofNat 8 (newActive % 32))
    (hne : (Pure.fullSlotMask32 newActive &&& (st1.groups[gPos]'hgPos).freedMask) ≠ 0#32)
    (hx2 : rb.x2 = (st1.groups[gPos]'hgPos).metaAddr)
    (hphys_cap : 4096 * st1.metaAreas.length +
      (st1.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
        allocSlotActGroupSepAt vg st1 gPos hgPos activeByte')
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  obtain ⟨g, hg_def⟩ : ∃ g, st1.groups[gPos]'hgPos = g := ⟨_, rfl⟩
  have hg_mem : g ∈ st1.groups := hg_def ▸ List.getElem_mem hgPos
  have hwf_g := inv_groups_wf hinv1 g hg_mem
  have hg_sc : g.sc = sc := hg_def ▸ group_sc_of_mem_activeRing hinv1 hgPos hring List.mem_cons_self
  have hg_last : g.lastIdx < 32 := hwf_g.2.2.2.2.2.1
  have hg_freeable : g.freeable = true := hwf_g.2.2.2.2.2.2.2.1
  have hact_le' : newActive ≤ g.lastIdx := hg_def ▸ hact_le
  have hna_lt32 : newActive < 32 := by omega
  obtain ⟨_, hm_al, hm_lim⟩ := metaAddr_props_of_inv hinv1 hg_mem
  obtain ⟨_, _, _, _, hm28_al, hm28_bnd⟩ := metaAddr_off_bounds hm_al hm_lim
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm16_al : (g.metaAddr + 16#64).toNat % 8 = 0 ∧ (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 ∧ (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 24 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hm32_al : (g.metaAddr + 32#64).toNat % 2 = 0 ∧ (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 32 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hg8_bnd : (g.groupAddr + 8#64).toNat + 1 ≤ 2 ^ 64 := groupAddr_off8_bound hinv1 hg_mem
  have hx2' : rb.x2 = g.metaAddr := hg_def ▸ hx2
  have hav0' : g.availMask = 0#32 := hg_def ▸ hav0
  have hrb : rb = { etaRegs rb with
      sp := sp', x2 := g.metaAddr,
      x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) } := by
    dsimp only [etaRegs, sp']
    conv => lhs; rw [MachineRegs.eta_eq rb, hsimd.sp_eq, hx2', hx22, AtomSep.SimdRegs.eta_eq rb.simd]
  unfold allocSlotActGroupSepAt
  dsimp only
  rw [hg_def, hav0', hg_freeable, hg_sc, hrb]
  sym_steps 13
  let maskAct := Pure.fullSlotMask32 newActive
  let fm' := g.freedMask &&& (0#32 - (2#32 <<< BitVec.ofNat 32 newActive))
  have hubfx_act :
      BitVec.zeroExtend 64 activeByte' &&& BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1) =
      BitVec.ofNat 64 newActive :=
    activeByte_ubfx5_eq hna_lt32 hact_byte
  have hsh_eq :
      BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 newActive)).toNat % 32) =
      2#32 <<< BitVec.ofNat 32 newActive := by
    have hfin : ∀ k : Fin 32,
        BitVec.truncate 32 2#64 <<< ((BitVec.truncate 32 (BitVec.ofNat 64 k.val)).toNat % 32) =
        2#32 <<< BitVec.ofNat 32 k.val := by decide
    exact hfin ⟨newActive, hna_lt32⟩
  rw [hubfx_act, hsh_eq]
  have hw0_eq :
      BitVec.zeroExtend 64 (2#32 <<< BitVec.ofNat 32 newActive - BitVec.truncate 32 1#64) =
      maskAct.zeroExtend 64 := rfl
  have hw3_eq :
      BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - (2#32 <<< BitVec.ofNat 32 newActive)) =
      (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)).zeroExtend 64 := rfl
  have hw4_eq :
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 g.freedMask &&&
            BitVec.zeroExtend 64 (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)))) =
      fm'.zeroExtend 64 := by dsimp only [fm']; simp
  rw [hw0_eq, hw3_eq, hw4_eq]
  refine Reaches.intro_exclFuel fun k => ?_
  let F_llsc : SepProp :=
    allocSlotFullStackSep rb0 sp' sc ∗
    allocMetaStateSepAt vg pl st1 physBudget slotsBudget ∗
    ptsToU64 g.metaAddr .full g.prevMeta ∗
    ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
    ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
    ptsToU32 (g.metaAddr + 24#64) .full 0#32 ∗
    ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx true sc g.mapPages) ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte'] ∗
    groupSepActRestAt vg g ∗
    sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))
  let rb_cc : MachineRegs := { etaRegs rb with
    sp := sp', x0 := maskAct.zeroExtend 64, x1 := g.freedMask.zeroExtend 64, x2 := g.metaAddr,
    x3 := (0#32 - (2#32 <<< BitVec.ofNat 32 newActive)).zeroExtend 64,
    x4 := fm'.zeroExtend 64, x5 := g.metaAddr + 28#64,
    x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) }
  refine Reaches.mono_pre ?_
    (step_llsc_loop_1cc (F := F_llsc) (mAddr := g.metaAddr) (fm := g.freedMask) (fm' := fm')
      hcode hm28_al hm28_bnd k rb_cc rfl rfl rfl
      fun rb1 hsp1 hx0_1 hx1_1 hx2_1 _ _ _ _ _ _ hx22_1 _ _ _ _ _ _ _ _ hsimd1 => ?_)
  · dsimp only [F_llsc, rb_cc, etaRegs]; sep_frame
  · dsimp only [F_llsc]
    let flags64 := Pure.packMetaFlags g.lastIdx true sc g.mapPages
    generalize hlo16_eq : BitVec.truncate 16 flags64 = lo16
    have hsplit32 :
        ptsToU64 (g.metaAddr + 32#64) .full flags64 =
        (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
          ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2)) := by
      rw [ptsToU64_eq_u16_rest, hlo16_eq]
    rw [hsplit32]
    have hrb1 : rb1 = { etaRegs rb1 with
        sp := sp', x0 := maskAct.zeroExtend 64,
        x1 := g.freedMask.zeroExtend 64, x2 := g.metaAddr,
        x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) } := by
      dsimp only [etaRegs]
      conv => lhs; rw [MachineRegs.eta_eq rb1, hsp1, hx0_1, hx1_1, hx2_1, hx22_1,
        AtomSep.SimdRegs.eta_eq rb1.simd]
    rw [hrb1]
    sym_steps 2
    let avail' := maskAct &&& g.freedMask
    have hav_ne : avail' ≠ 0#32 := by dsimp only [avail', maskAct]; rw [← hg_def]; exact hne
    have hav_tr : BitVec.truncate 32 (BitVec.zeroExtend 64 maskAct &&& BitVec.zeroExtend 64 g.freedMask) =
        avail' := by dsimp only [avail']; simp
    rw [hav_tr]
    sym_branch hz
    · exfalso; exact hav_ne (eq_of_beq (by simpa using hz))
    · sym_steps 4
      have hubfx_sc : BitVec.zeroExtend 64 lo16 >>> 6 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) =
          BitVec.ofNat 64 sc := by rw [← hlo16_eq]; exact packMetaFlags_lo16_sc hg_last (by omega)
      rw [hubfx_sc]
      let st' := Pure.activateHeadGroupState st1 gPos newActive
      let g' : Pure.GroupDesc := { g with activeIdx := newActive, availMask := avail', freedMask := fm' }
      have hst'_eq : st' = { st1 with groups := st1.groups.set gPos g' } := by
        dsimp only [st', Pure.activateHeadGroupState, g', avail', maskAct, fm']
        rw [List.getElem?_eq_getElem hgPos, hg_def]
      have ⟨hinv', htbl'⟩ := Pure.activateHeadGroup_inv hinv1 hsc hgPos hring rfl hav0 hact_ge hact_le hne
      have hgPos' : gPos < st'.groups.length := by simp [hst'_eq, hgPos]
      have hg'_get : st'.groups[gPos]'hgPos' = g' := by simp [hst'_eq]
      have hring' : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos').groupId :: rest) := by
        rw [hg'_get]; simp [hst'_eq, g', ← hg_def, hring]
      have hring_lt' : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
        simp [hst'_eq]; exact hring_lt k hk
      have hctx_eq : allocMetaStateSepAt vg pl st1 physBudget slotsBudget =
          allocMetaStateSepAt vg pl st' physBudget slotsBudget := by
        rw [hst'_eq]
        exact allocMetaStateSepAt_set_group pl st1 gPos g' hgPos
          (by simp [g', hg_def]) (by simp [g', hg_def]) physBudget slotsBudget
      have hphys_cap' : 4096 * st'.metaAreas.length +
          (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg := by
        have hmap_phys : st'.groups.map Pure.GroupDesc.physBytes =
            st1.groups.map Pure.GroupDesc.physBytes := by
          rw [hst'_eq]; dsimp only
          apply List.ext_getElem (by simp)
          intro idx h1 h2
          by_cases hij : idx = gPos
          · subst hij; simp [Pure.GroupDesc.physBytes, g', hg_def]
          · simp [List.getElem_set_ne (Ne.symm hij)]
        have hmas : st'.metaAreas.length = st1.metaAreas.length := by simp [hst'_eq]
        rw [hmas, hmap_phys]; exact hphys_cap
      have hreq_fit' : req + 4 ≤ (st'.groups[gPos]'hgPos').stride := by
        have hwf' := inv_groups_wf hinv' (st'.groups[gPos]'hgPos') (List.getElem_mem hgPos')
        have hsc' : (st'.groups[gPos]'hgPos').sc = sc := by rw [hg'_get]; exact hg_sc
        have hav_ne' : (st'.groups[gPos]'hgPos').availMask ≠ 0#32 := by rw [hg'_get]; exact hav_ne
        have hstr_ge := hwf'.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by rw [hsc']; exact hsc) (Or.inl hav_ne')
        rw [hsc'] at hstr_ge; omega
      have hextra' : AllocSlotExtraPost fastSmall sc req st0 st' gPos
          physBudget slotsBudget physBudget slotsBudget :=
        AllocSlotExtraPost_of_preActRel fastSmall sc req
          (AllocSlotPreActRel_activateHeadGroup hrel hinv1 hgPos hav0 hact_le hne)
      have hex_ab : ptsTo (g.groupAddr + 8#64) .full [activeByte'] ⊢
          (∃ₛ ab : BitVec 8,
            ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (newActive % 32)⌝ ∗
            ptsTo (g.groupAddr + 8#64) .full [ab]) :=
        Entails.trans (pure_sepConj_intro_left hact_byte (Entails.refl _))
          (sepExists_intro
            (fun ab : BitVec 8 =>
              ⌜ab &&& 0x1f#8 = BitVec.ofNat 8 (newActive % 32)⌝ ∗
              ptsTo (g.groupAddr + 8#64) .full [ab])
            activeByte')
      have hgrp_ent :
          (ptsToU16 (g.metaAddr + 32#64) .full lo16 ∗
            ptsTo ((g.metaAddr + 32#64) + 2#64) .full ((leBytes64 flags64).drop 2) ∗
            ptsToU64 g.metaAddr .full g.prevMeta ∗
            ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsToU32 (g.metaAddr + 24#64) .full avail' ∗
            ptsToU32 (g.metaAddr + 28#64) .full fm' ∗
            ptsTo (g.groupAddr + 8#64) .full [activeByte'] ∗
            groupSepActRestAt vg g ∗
            sepList (groupSepAt vg) (st1.groups.take gPos ++ st1.groups.drop (gPos + 1))) ⊢
          sepList (groupSepAt vg) st'.groups := by
        have hset_eq : st'.groups = st1.groups.set gPos g' := by simp [hst'_eq]
        rw [← sepConj_assoc, ← hsplit32, hset_eq, ← sepList_set (groupSepAt vg) st1.groups gPos hgPos g',
          groupSepAt_eq_act g']
        dsimp only [g', flags64]
        rw [groupSepActRestAt_activate g newActive avail' fm', hg_freeable, hg_sc]
        refine Entails.trans
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_left _ hex_ab)))))))
          ?_
        sep_frame
      let rb_1fc : MachineRegs := { etaRegs rb1 with
        sp := sp', x0 := avail'.zeroExtend 64,
        x1 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32),
        x2 := g.metaAddr, x22 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id),
        pstate := subPState (BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32) 31#32 }
      have hsimd_1fc : AllocSlotSimd rb0 rb_1fc :=
        allocSlotSimd_of_eq hsimd rfl ((AtomSep.SimdRegs.eta_eq rb1.simd).symm.trans hsimd1)
      have hx2_1fc : rb_1fc.x2 = (st'.groups[gPos]'hgPos').metaAddr := by rw [hg'_get]
      have hx0_1fc : rb_1fc.x0 = ((st'.groups[gPos]'hgPos').availMask).zeroExtend 64 := by rw [hg'_get]
      have hav_ne' : (st'.groups[gPos]'hgPos').availMask ≠ 0#32 := by rw [hg'_get]; exact hav_ne
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rb_1fc ∗ allocSlotFullStackSep rb0 sp' sc ∗
          allocMetaStateSepAt vg pl st' physBudget slotsBudget ∗ sepList (groupSepAt vg) st'.groups)
        ?_ ?_
      · dsimp only [rb_1fc, etaRegs]; rw [hctx_eq]
        refine Entails.trans (Entails.of_eq (by ac_rfl))
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ hgrp_ent))))
      · sym_branch hls
        · have hule : BitVec.truncate 32 (BitVec.ofNat 64 sc) - 7#32 ≤ 31#32 := by simpa using hls
          obtain ⟨hbIdx, hx1_bIdx⟩ := sc_sub7_ule31 hsc hule
          exact allocSlot_bounces_dec_254 (rb := rb_1fc) (st := st0) (st' := st') (bIdx := sc - 7)
            hpl hcode hdeb hsp0 hsp_bound hsimd_1fc hbIdx rfl hx1_bIdx
            hgPos' hinv' hreq_fit' hring' hring_lt' (htbl'.trans htbl)
            (allocSlotMetaMono_of_metaAreas_eq hmono (by simp [hst'_eq]))
            hav_ne' hx2_1fc hx0_1fc
            hextra' (Nat.le_refl _) (Nat.le_refl _) hphys_cap'
        · have hsc' : (st'.groups[gPos]'hgPos').sc = sc := by rw [hg'_get]; exact hg_sc
          have hok' : Pure.AllocSlotPostOk sc req st' gPos :=
            Pure.AllocSlotPostOk.of_inv hinv' hgPos' hsc' hav_ne' hreq_fit'
          exact allocSlot_restore_pop_200 (rb := rb_1fc) (st := st0) (st' := st')
            hcode hdeb hsp0 hsp_bound hsimd_1fc
            hgPos' hinv' hok' (allocSlotMetaMono_of_metaAreas_eq hmono (by simp [hst'_eq]))
            hring' hring_lt' (htbl'.trans htbl) hav_ne' hx2_1fc hx0_1fc
            hextra' (Nat.le_refl _) (Nat.le_refl _) hphys_cap'

end VerifiedLibraries.Mallocng

end
