/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocSlotFast

/-!
# Fast Pop, `bounces` Decrement, & Empty-Head Ring Dequeue (`AllocSlotDequeue`)

Verifies `alloc_slotAtom` cut-points:
1. `0x208 .. 0x250`: `avail_mask` lowest-bit pop + `debruijn32` trailing-zeros (`allocSlot_fast_pop_208`),
2. `0x200 .. 0x204` and `0x254 .. 0x274`: callee-saved restore & `bounces[sc - 7]` decrement,
3. `0x44 .. 0xa4`: circular-ring advance (`g0.freedMask ≠ 0`) & empty-head unlink (`g0.freedMask = 0`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. `groupSep` Decomposition & Fast Pop (`0x208 .. 0x250`) -/

/-- Non-`availMask` portion of `groupSepAt vg g`, invariant under modifying `g.availMask`. -/
def groupSepRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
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

abbrev groupSepRest (g : Pure.GroupDesc) : SepProp := groupSepRestAt .gib64 g

theorem groupSepAt_eq_avail {vg : VaGranularity} (g : Pure.GroupDesc) :
    groupSepAt vg g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ groupSepRestAt vg g) := by
  unfold groupSepAt groupSepRestAt
  dsimp only
  sep_perm

theorem groupSep_eq_avail (g : Pure.GroupDesc) :
    groupSep g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ groupSepRest g) := by
  simpa [groupSepAt_gib64] using groupSepAt_eq_avail (vg := .gib64) g

theorem groupSepRestAt_with_availMask {vg : VaGranularity} (g : Pure.GroupDesc) (m : BitVec 32) :
    groupSepRestAt vg { g with availMask := m } = groupSepRestAt vg g := by
  unfold groupSepRestAt
  have hstr : ({ g with availMask := m } : Pure.GroupDesc).stride = g.stride := rfl
  dsimp only
  rw [hstr, slotSep_with_availMask g m]

theorem groupSepRest_with_availMask (g : Pure.GroupDesc) (m : BitVec 32) :
    groupSepRest { g with availMask := m } = groupSepRest g :=
  groupSepRestAt_with_availMask (vg := .gib64) g m

attribute [irreducible] groupSepRestAt

private theorem debruijn_const32_eq :
    BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64) &&& 18446744069414649855#64 |||
        124452864#64) = 0x076be629#32 := by
  have hor32 : ∀ a b : BitVec 64,
      BitVec.truncate 32 (a ||| b) = BitVec.truncate 32 a ||| BitVec.truncate 32 b := by
    intro a b; ext i hi; simp [BitVec.truncate]
  have hand32 : ∀ a b : BitVec 64,
      BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b := by
    intro a b; ext i hi; simp [BitVec.truncate]
  have htr_a : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64)) = 58921#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]
  have htr_m : BitVec.truncate 32 18446744069414649855#64 = 65535#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have htr_b : BitVec.truncate 32 124452864#64 = 124452864#32 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [hor32, hand32, htr_a, htr_m, htr_b]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  have hfin : ∀ k : Fin 32,
      ((decide (58921 / 2 ^ k.val % 2 = 1) && decide (65535 / 2 ^ k.val % 2 = 1)) ||
        decide (124452864 / 2 ^ k.val % 2 = 1)) =
      decide (0x076be629 / 2 ^ k.val % 2 = 1) := by decide
  exact hfin ⟨i, hi⟩

private theorem debruijn_mul_eval {availMask : BitVec 32} (hmask_ne : availMask ≠ 0#32) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 +
              BitVec.truncate 32
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 0#64 -
                    BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                        BitVec.zeroExtend 64 availMask)) &&&
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                        BitVec.zeroExtend 64 availMask))) *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64) &&& 18446744069414649855#64 |||
                  124452864#64)) >>>
            27))
    else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
      BitVec.zeroExtend 64
        ((BitVec.truncate 32 0#64 +
          BitVec.truncate 32
            (BitVec.zeroExtend 64
              (BitVec.truncate 32 0#64 -
                BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                    BitVec.zeroExtend 64 availMask)) &&&
              BitVec.zeroExtend 64
                (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                    BitVec.zeroExtend 64 availMask))) *
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64) &&& 18446744069414649855#64 |||
              124452864#64)).sshiftRight 27)
    else
      BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 +
              BitVec.truncate 32
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32 0#64 -
                    BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                        BitVec.zeroExtend 64 availMask)) &&&
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                        BitVec.zeroExtend 64 availMask))) *
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64) &&& 18446744069414649855#64 |||
                  124452864#64)) >>>
            27 &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 5 - 1)))) =
    BitVec.ofNat 64 (Pure.ctz32DebruijnIdx availMask) := by
  have hidem : (0#32 - ((0#32 - availMask) &&& availMask)) &&&
      ((0#32 - availMask) &&& availMask) = (0#32 - availMask) &&& availMask :=
    (Pure.lsb_idempotent32 hmask_ne).2.1
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [hubfm]
  simp only [↓reduceIte]
  rw [debruijn_const32_eq]
  have hmul :
      BitVec.truncate 32 0#64 +
        BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 -
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                  BitVec.zeroExtend 64 availMask)) &&&
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                  BitVec.zeroExtend 64 availMask))) *
        0x076be629#32 =
      ((0#32 - availMask) &&& availMask) * 0x076be629#32 := by
    have ht1 :
        BitVec.truncate 32
          (BitVec.zeroExtend 64
            (BitVec.truncate 32 0#64 -
              BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                  BitVec.zeroExtend 64 availMask)) &&&
            BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                  BitVec.zeroExtend 64 availMask))) =
        (0#32 - ((0#32 - availMask) &&& availMask)) &&&
          ((0#32 - availMask) &&& availMask) := by
      simp
    rw [ht1, hidem]
    simp
  rw [hmul]
  unfold Pure.ctz32DebruijnIdx
  have hze32 : ∀ v : BitVec 32,
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 v >>> 27)) =
        BitVec.ofNat 64 (v >>> 27).toNat := by
    intro v
    have htr : BitVec.truncate 32 (BitVec.zeroExtend 64 v >>> 27) = v >>> 27 := by
      ext i hi
      simp [BitVec.truncate, BitVec.zeroExtend, show 27 + i < 64 by omega]
    rw [htr]
    apply BitVec.eq_of_toNat_eq
    have hv64 : v.toNat < 2 ^ 64 := by have := v.isLt; omega
    have hvsh : v.toNat >>> 27 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]
      omega
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvsh]
  exact hze32 (((0#32 - availMask) &&& availMask) * 0x076be629#32)

/-- Frame-abstracted stepper for `alloc_slot+0x208 .. 0x240` (`neg; bic; str; ands; b.eq; debruijn32`). -/
private theorem step_pop_208_to_240 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {mAddr : BitVec 64} {availMask : BitVec 32}
    {idx : Nat} {bOut : BitVec 8}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (_hm24_al : (mAddr + 24#64).toNat % 4 = 0)
    (_hm24_bnd : (mAddr + 24#64).toNat + 4 ≤ 2 ^ 64)
    (hmask_ne : availMask ≠ 0#32)
    (hidx_lt : idx < 32)
    (hidx_eq : Pure.ctz32DebruijnIdx availMask = idx)
    (hx2 : rb.x2 = mAddr)
    (hx0 : rb.x0 = availMask.zeroExtend 64)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x19 = rb.x19 → rb'.x20 = rb.x20 →
      rb'.x21 = rb.x21 → rb'.x22 = rb.x22 → rb'.x23 = rb.x23 →
      rb'.x24 = rb.x24 → rb'.x25 = rb.x25 → rb'.x26 = rb.x26 →
      rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 → rb'.x30 = rb.x30 →
      rb'.simd = rb.simd →
      rb'.x0 = bOut.zeroExtend 64 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x240#64)
        (ctx ∗ regsOwn rb' ∗
          ptsToU32 (mAddr + 24#64) .full (Pure.popLowestBit32 availMask) ∗
          ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
            BitVec.ofNat 64 idx) .discarded bOut ∗
          F)
        post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU32 (mAddr + 24#64) .full availMask ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
          BitVec.ofNat 64 idx) .discarded bOut ∗
        F)
      post := by
  have hlsb := Pure.lsb_idempotent32 hmask_ne
  have hrb : rb = { etaRegs rb with x2 := mAddr, x0 := availMask.zeroExtend 64 } := by
    dsimp only [etaRegs]
    rw [← hx2, ← hx0, ← AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hrb]
  sym_steps 4
  sym_branch hzero
  · exfalso
    apply hlsb.1
    have hz32 : ((0#32 - availMask) &&& availMask == 0#32) = true := by
      simpa using hzero
    exact eq_of_beq hz32
  · sym_steps 8
    have huxtw_idx :
        BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.ofNat 64 idx)) =
        BitVec.ofNat 64 idx := by
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
    rw [debruijn_mul_eval hmask_ne, hidx_eq, huxtw_idx]
    have hro_uxtw :
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
          BitVec.ofNat 64 idx) .discarded bOut =
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
          BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.ofNat 64 idx))) .discarded bOut := by
      rw [huxtw_idx]
    rw [hro_uxtw]
    sym_step
    have hpop_eq :
        ptsToU32 (mAddr + 24#64) .full
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 availMask &&&
              ~~~BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask))) =
        ptsToU32 (mAddr + 24#64) .full (Pure.popLowestBit32 availMask) := by
      congr 1
      simp [Pure.popLowestBit32]
    rw [hpop_eq, ← hro_uxtw]
    let rb_end : MachineRegs :=
      { etaRegs rb with
        x0 := BitVec.zeroExtend 64 bOut
        x1 := pl.atomAddr debruijn32_4681AtomId
        x2 := BitVec.zeroExtend 64
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 58921#64) &&& 18446744069414649855#64 ||| 124452864#64))
        x3 := BitVec.zeroExtend 64
          (BitVec.truncate 32 0#64 -
            BitVec.truncate 32
              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
                BitVec.zeroExtend 64 availMask))
        pstate := logicalPState
          (BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64 - availMask) &&&
              BitVec.zeroExtend 64 availMask)) }
    refine Reaches.mono_pre ?_
      (hcont rb_end rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (AtomSep.SimdRegs.eta_eq rb.simd).symm rfl)
    dsimp only [rb_end, etaRegs]
    sep_frame

/-- Steps `alloc_slot+0x208 .. 0x250` (`neg; bic; str [x2, #0x18]; ands; b.eq; debruijn32; epilogue`)
    from an unpopped `sepList groupSep st'.groups` with `g = st'.groups[gPos]'hgPos`,
    `g.availMask ≠ 0#32`, `rb.x2 = g.metaAddr`, and `rb.x0 = g.availMask.zeroExtend 64`. -/
theorem allocSlot_fast_pop_208 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hf : AllocSlotFrameFast rb0 rb)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hx2 : rb.x2 = (st'.groups[gPos]'hgPos).metaAddr)
    (hx0 : rb.x0 = ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x208#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFastStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st'.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st physBudget slotsBudget fastSmall) := by
  intro sp'
  let g := st'.groups[gPos]'hgPos
  obtain ⟨hm_al, hm_lim⟩ := metaAddr_align_bound_of_postOk hok hgPos
  change g.metaAddr.toNat % 8 = 0 at hm_al
  change g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT at hm_lim
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 24 < 2 ^ 64)]
    omega
  have hm24_bnd : (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 24 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 24 < 2 ^ 64)]
    omega
  have hdeb_idx_lt : Pure.ctz32DebruijnIdx g.availMask < 32 :=
    Pure.ctz32DebruijnIdx_lt_32 g.availMask
  have hdeb_id : debruijn32_4681Atom.id = debruijn32_4681AtomId := rfl
  have hro_byte : ctx ⊢
      ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
        BitVec.ofNat 64 (Pure.ctz32DebruijnIdx g.availMask)) .discarded
        (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx g.availMask) 0#8) := by
    rw [← hdeb_id]
    exact Entails.trans hdeb (roData_debruijn4681_u8 hdeb_idx_lt)
  refine Reaches.dupl_pers ?_
  refine Reaches.mono_pre (sepConj_mono_left _ hro_byte) ?_
  let F : SepProp :=
    allocSlotFastStackSep rb0 sp' sc ∗
    allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
    groupSepRestAt vg g ∗
    sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))
  have hpre_grp :
      sepList (groupSepAt vg) st'.groups =
      (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
        (groupSepRestAt vg g ∗
          sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)))) := by
    rw [sepList_extract (groupSepAt vg) st'.groups gPos hgPos, groupSepAt_eq_avail g, sepConj_assoc]
  refine Reaches.mono_pre ?_
    (step_pop_208_to_240 (F := F)
      (idx := Pure.ctz32DebruijnIdx g.availMask)
      (bOut := Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx g.availMask) 0#8)
      hcode hm24_al hm24_bnd hmask_ne hdeb_idx_lt rfl hx2 hx0
      fun rb' hsp hx19 hx20 _ _ _ _ _ _ hx27 hx28 _ _ hsimd hx0_bOut => ?_)
  · dsimp only [F]
    have hlhs :
        (ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
            BitVec.ofNat 64 (Pure.ctz32DebruijnIdx g.availMask)) .discarded
            (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx g.availMask) 0#8) ∗
          (ctx ∗ regsOwn rb ∗
            allocSlotFastStackSep rb0 sp' sc ∗
            allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
            sepList (groupSepAt vg) st'.groups)) =
        (ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
            BitVec.ofNat 64 (Pure.ctz32DebruijnIdx g.availMask)) .discarded
            (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx g.availMask) 0#8) ∗
          (ctx ∗ regsOwn rb ∗
            allocSlotFastStackSep rb0 sp' sc ∗
            allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
            (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              (groupSepRestAt vg g ∗
                sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)))))) :=
      congrArg (fun X =>
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId +
            BitVec.ofNat 64 (Pure.ctz32DebruijnIdx g.availMask)) .discarded
            (Pure.debruijn32Bytes.getD (Pure.ctz32DebruijnIdx g.availMask) 0#8) ∗
          (ctx ∗ regsOwn rb ∗
            allocSlotFastStackSep rb0 sp' sc ∗
            allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ X)) hpre_grp
    rw [hlhs]
    sep_perm
  · have hx0_ctz : rb'.x0 = BitVec.ofNat 64 (Pure.ctz32Pure g.availMask) := by
      rw [hx0_bOut]
      unfold Pure.ctz32Pure
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hf' : AllocSlotFrameFast rb0 rb' :=
      ⟨hsp.trans hf.sp_eq, hx19.trans hf.x19_eq, hx20.trans hf.x20_eq,
        hx27.trans hf.x27_eq, hx28.trans hf.x28_eq,
        by rw [hsimd]; exact hf.d8_eq, by rw [hsimd]; exact hf.d9_eq,
        by rw [hsimd]; exact hf.d10_eq, by rw [hsimd]; exact hf.d11_eq,
        by rw [hsimd]; exact hf.d12_eq, by rw [hsimd]; exact hf.d13_eq,
        by rw [hsimd]; exact hf.d14_eq, by rw [hsimd]; exact hf.d15_eq⟩
    have hg_pop :
        (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
          groupSepRestAt vg { g with availMask := Pure.popLowestBit32 g.availMask }) =
        groupSepAt vg { g with availMask := Pure.popLowestBit32 g.availMask } :=
      (groupSepAt_eq_avail { g with availMask := Pure.popLowestBit32 g.availMask }).symm
    have hpost_grp :
        (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
          (groupSepRestAt vg g ∗
            sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1)))) =
        allocSlotGroupsPostSepAt vg st' gPos := by
      rw [← groupSepRestAt_with_availMask g (Pure.popLowestBit32 g.availMask),
        ← sepConj_assoc, hg_pop, sepList_set (groupSepAt vg) st'.groups gPos hgPos]
      exact (allocSlotGroupsPostSepAt_eq_of_not_trimmed vg st' hgPos
        (isTrimmedSingleMmapGroup_false_of_inv hinv' hgPos hmask_ne)).symm
    refine Reaches.mono_pre ?_
      (allocSlot_epilogue_240 (rb := rb') hcode hsp0 hsp_bound hf'
        hgPos hok hmono hring hring_lt htbl hmask_ne hx0_ctz
        hextra hphys_hi hslots_hi hphys_cap)
    dsimp only [F]
    have hrhs :
        (ctx ∗ regsOwn rb' ∗
          allocSlotFastStackSep rb0 sp' sc ∗
          allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
          allocSlotGroupsPostSepAt vg st' gPos) =
        (ctx ∗ regsOwn rb' ∗
          allocSlotFastStackSep rb0 sp' sc ∗
          allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
          (ptsToU32 (g.metaAddr + 24#64) .full (Pure.popLowestBit32 g.availMask) ∗
            (groupSepRestAt vg g ∗
              sepList (groupSepAt vg) (st'.groups.take gPos ++ st'.groups.drop (gPos + 1))))) :=
      congrArg (fun X =>
        ctx ∗ regsOwn rb' ∗
          allocSlotFastStackSep rb0 sp' sc ∗
          allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗ X) hpost_grp.symm
    rw [hrhs]
    sep_frame

/-! ## 2. Callee-Saved Restore (`0x200 .. 0x204`) & `bounces` Decrement (`0x254 .. 0x274`) -/

/-- Steps `alloc_slot+0x200 .. 0x204` (`ldp x19, x20; ldp x27, x28`) into `allocSlot_fast_pop_208`. -/
theorem allocSlot_restore_pop_200 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hok : Pure.AllocSlotPostOk sc req st' gPos)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hx2 : rb.x2 = (st'.groups[gPos]'hgPos).metaAddr)
    (hx0 : rb.x0 = ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x200#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st'.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st physBudget slotsBudget fastSmall) := by
  intro sp'
  have hneed_ge : 240 ≤ allocSlotStackNeed sc := by unfold allocSlotStackNeed; omega
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub96_aligned16 hsp0 (by omega)
  have hrb : rb = { rb with sp := sp' } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hsimd.sp_eq]
  unfold allocSlotFullStackSep
  rw [hrb]
  sym_steps 2
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn { rb with sp := sp', x19 := rb0.x19, x20 := rb0.x20,
                                  x27 := rb0.x27, x28 := rb0.x28 } ∗
      allocSlotFastStackSep rb0 sp' sc ∗
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
      sepList (groupSepAt vg) st'.groups)
    (by unfold allocSlotFastStackSep; sep_frame) ?_
  exact allocSlot_fast_pop_208 hcode hdeb hsp0 hsp_bound
    ⟨rfl, rfl, rfl, rfl, rfl,
      hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
      hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    hgPos hinv' hok hmono hring hring_lt htbl hmask_ne hx2 hx0
    hextra hphys_hi hslots_hi hphys_cap

theorem inv_aux_lengths {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    st.mmapCounter < 2 ^ 32 ∧
    st.usageByClass.length = 48 ∧
    st.unmapSeq.length = 32 ∧
    st.bounces.length = 32 := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, hmc, _, _, husg, hunm, hbnc, _⟩
  exact ⟨hmc, husg, hunm, hbnc⟩

theorem mallocCtxActiveSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (hrings : st'.activeRings = st.activeRings) (hgrps : st'.groups = st.groups) :
    mallocCtxActiveSep ctxAddr st' = mallocCtxActiveSep ctxAddr st := by
  unfold mallocCtxActiveSep activeHeadMetaAddr
  rw [hrings, hgrps]

theorem mallocCtxUsageSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.usageByClass = st.usageByClass) :
    mallocCtxUsageSep ctxAddr st' = mallocCtxUsageSep ctxAddr st := by
  unfold mallocCtxUsageSep; rw [h]

theorem mallocCtxUnmapSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.unmapSeq = st.unmapSeq) :
    mallocCtxUnmapSep ctxAddr st' = mallocCtxUnmapSep ctxAddr st := by
  unfold mallocCtxUnmapSep; rw [h]

theorem mallocCtxBouncesSep_congr (ctxAddr : BitVec 64) {st st' : Pure.MallocngState}
    (h : st'.bounces = st.bounces) :
    mallocCtxBouncesSep ctxAddr st' = mallocCtxBouncesSep ctxAddr st := by
  unfold mallocCtxBouncesSep; rw [h]

/-- Any group whose `groupId` is in `st.activeRings[sc]` under `MallocngStateInv` has `g.sc = sc`. -/
theorem group_sc_of_mem_activeRing {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {sc gPos : Nat} {ring : List Nat}
    (hgPos : gPos < st.groups.length)
    (hring : st.activeRings[sc]? = some ring)
    (hmem_ring : (st.groups[gPos]'hgPos).groupId ∈ ring) :
    (st.groups[gPos]'hgPos).sc = sc := by
  obtain ⟨hlen, hrings⟩ := inv_activeRings_wf hinv
  obtain ⟨hgid_nd, _⟩ := inv_groups_nodup hinv
  have hsc_lt : sc < st.activeRings.length :=
    Classical.byContradiction fun hge => by
      rw [List.getElem?_eq_none (by omega)] at hring
      cases hring
  have hring_eq : st.activeRings[sc]'hsc_lt = ring := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hsc_lt, hring]
  obtain ⟨_, hmem, _, _⟩ := hrings sc hsc_lt
  rw [hring_eq] at hmem
  obtain ⟨gx, hgx, hx_id, hx_sc⟩ := hmem _ hmem_ring
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgx
  have hkg : k = gPos := Pure.nodup_map_getElem_eq hgid_nd hk hgPos hx_id
  subst hkg
  exact hx_sc

private theorem sxtw32_ofNat_lt32 {n : Nat} (hn : n < 32) :
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  have hfin : ∀ k : Fin 32,
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)) = BitVec.ofNat 64 k.val := by
    decide
  exact hfin ⟨n, hn⟩

private theorem add_bounces_off (base : BitVec 64) {n : Nat} (hn : n < 32) :
    base + BitVec.ofNat 64 n + 0x370#64 = base + BitVec.ofNat 64 (0x370 + n) := by
  rw [BitVec.add_assoc]
  have hfin : ∀ k : Fin 32,
      BitVec.ofNat 64 k.val + 0x370#64 = BitVec.ofNat 64 (0x370 + k.val) := by
    decide
  rw [hfin ⟨n, hn⟩]

private def mallocCtxNonBouncesSepAt (vg : VaGranularity) (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) (bIdx physBudget slotsBudget : Nat) : SepProp :=
  mallocCtxHeadSep ctxAddr st ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveSep ctxAddr st ∗
  mallocCtxUsageSep ctxAddr st ∗
  mallocCtxUnmapSep ctxAddr st ∗
  mallocCtxBouncesRestSep ctxAddr st bIdx ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

private theorem allocMetaStateSep_eq_bounces_split {vg : VaGranularity}
    (pl : LinkPlacement) (st : Pure.MallocngState)
    {bIdx : Nat} (hbIdx : bIdx < 32) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtomId
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full [st.bounces.getD bIdx 0#8] ∗
        mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget) := by
  intro ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rw [allocMetaStateSep_eq_slotFields]
  dsimp only [ctxAddr, mallocCtxNonBouncesSepAt]
  rw [hmca, mallocCtxBouncesSep_extract ctxAddr st hbIdx]
  sep_perm

private theorem mallocCtxNonBouncesSep_set_bounces {vg : VaGranularity}
    (ctxAddr : BitVec 64) (st : Pure.MallocngState)
    (bIdx : Nat) (v : BitVec 8) (physBudget slotsBudget : Nat) :
    mallocCtxNonBouncesSepAt vg ctxAddr { st with bounces := st.bounces.set bIdx v }
      bIdx physBudget slotsBudget =
    mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget := by
  let st1 : Pure.MallocngState := { st with bounces := st.bounces.set bIdx v }
  change mallocCtxNonBouncesSepAt vg ctxAddr st1 bIdx physBudget slotsBudget =
    mallocCtxNonBouncesSepAt vg ctxAddr st bIdx physBudget slotsBudget
  unfold mallocCtxNonBouncesSepAt
  have hrest :
      mallocCtxBouncesRestSep ctxAddr st1 bIdx =
      mallocCtxBouncesRestSep ctxAddr st bIdx :=
    mallocCtxBouncesRestSep_congr ctxAddr fun i hi => by
      dsimp only [st1]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_set_ne (Ne.symm hi)]
  rw [hrest,
    mallocCtxHeadSep_congr ctxAddr (st := st) (st' := st1) rfl rfl,
    mallocCtxMidSep_congr ctxAddr (st := st) (st' := st1) rfl rfl rfl rfl rfl rfl rfl rfl,
    mallocCtxActiveSep_congr ctxAddr (st := st) (st' := st1) rfl rfl,
    mallocCtxUsageSep_congr ctxAddr (st := st) (st' := st1) rfl,
    mallocCtxUnmapSep_congr ctxAddr (st := st) (st' := st1) rfl,
    mallocCtxTailSep_congr ctxAddr (st := st) (st' := st1) rfl rfl rfl rfl rfl rfl rfl rfl]

attribute [irreducible] mallocCtxNonBouncesSepAt

/-- Steps `alloc_slot+0x254 .. 0x274` (`bounces[bIdx]` saturating decrement + callee-saved restore)
    into `allocSlot_restore_pop_200` (`bounces[bIdx] = 0`) or `allocSlot_fast_pop_208` (`bounces[bIdx] > 0`). -/
theorem allocSlot_bounces_dec_254 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {sc req bIdx : Nat} {st st' : Pure.MallocngState}
    {gPos : Nat} {rest : List Nat}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {fastSmall : Bool}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hbIdx : bIdx < 32)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx1 : rb.x1 = BitVec.ofNat 64 bIdx)
    (hgPos : gPos < st'.groups.length)
    (hinv' : Pure.MallocngStateInv st')
    (hreq_fit : req + 4 ≤ (st'.groups[gPos]'hgPos).stride)
    (hring : st'.activeRings[sc]? = some ((st'.groups[gPos]'hgPos).groupId :: rest))
    (hring_lt : ∀ k, k < sc → st'.activeRings[k]? = st.activeRings[k]?)
    (htbl : st'.allocTable = st.allocTable)
    (hmono : Pure.AllocSlotMetaMono st st')
    (hmask_ne : (st'.groups[gPos]'hgPos).availMask ≠ 0#32)
    (hx2 : rb.x2 = (st'.groups[gPos]'hgPos).metaAddr)
    (hx0 : rb.x0 = ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64)
    (hextra : AllocSlotExtraPost fastSmall sc req st st' gPos physBudget slotsBudget physBudget' slotsBudget')
    (hphys_hi : physBudget' ≤ physBudget)
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st'.metaAreas.length +
      (st'.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x254#64)
      (ctx ∗ regsOwn rb ∗
        allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st' physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st'.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st physBudget slotsBudget fastSmall) := by
  intro sp'
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  have hbnd_b : (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)).toNat + 1 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]
    rw [← hmca]
    exact ctxAddr_off_bound (0x370 + bIdx) 1 hpl.ctx_bound (by omega)
  have hx22' : rb.x22 = Arm64.Obj.pageOf ctxAddr := by
    dsimp only [ctxAddr]; rw [← hmca]; exact hx22
  have hneed_ge : 240 ≤ allocSlotStackNeed sc := by unfold allocSlotStackNeed; omega
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub96_aligned16 hsp0 (by omega)
  have hrb : rb = { etaRegs rb with sp := sp', x1 := BitVec.ofNat 64 bIdx,
                                    x2 := (st'.groups[gPos]'hgPos).metaAddr,
                                    x0 := ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64,
                                    x22 := Arm64.Obj.pageOf ctxAddr } := by
    dsimp only [etaRegs, sp']
    rw [← hsimd.sp_eq, ← hx1, ← hx2, ← hx0, ← hx22', ← AtomSep.SimdRegs.eta_eq rb.simd]
  generalize hbVal : st'.bounces.getD bIdx 0#8 = bVal
  have hctx_eq :
      allocMetaStateSepAt vg pl st' physBudget' slotsBudget' =
      (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full [bVal] ∗
        mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget') := by
    rw [allocMetaStateSep_eq_bounces_split pl st' hbIdx physBudget' slotsBudget', hbVal]
  rw [hctx_eq, hrb]
  sym_steps 2
  rw [add_pageOf_lo12Of, sxtw32_ofNat_lt32 hbIdx]
  have hpts_rw :
      ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full [bVal] =
      ptsTo (ctxAddr + BitVec.ofNat 64 (bIdx + 880)) .full [bVal] := by
    rw [show 0x370 + bIdx = bIdx + 880 by omega]
  rw [hpts_rw]
  sym_steps 2
  sym_branch hb0
  · -- `bVal == 0`: branch to `0x200` without modifying `st'`
    let rb1 := { etaRegs rb with sp := sp',
                                 x0 := ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64,
                                 x1 := ctxAddr + BitVec.ofNat 64 bIdx,
                                 x2 := (st'.groups[gPos]'hgPos).metaAddr,
                                 x3 := bVal.zeroExtend 64,
                                 x22 := Arm64.Obj.pageOf ctxAddr }
    have hsimd1 : AllocSlotSimd rb0 rb1 :=
      ⟨rfl, hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    have hg_sc : (st'.groups[gPos]'hgPos).sc = sc :=
      group_sc_of_mem_activeRing hinv' hgPos hring List.mem_cons_self
    have hok : Pure.AllocSlotPostOk sc req st' gPos :=
      Pure.AllocSlotPostOk.of_inv hinv' hgPos hg_sc hmask_ne hreq_fit
    refine Reaches.mono_pre ?_
      (allocSlot_restore_pop_200 (rb := rb1) hcode hdeb hsp0 hsp_bound hsimd1
        hgPos hinv' hok hmono hring hring_lt htbl hmask_ne rfl rfl
        hextra hphys_hi hslots_hi hphys_cap)
    dsimp only [rb1, etaRegs]
    rw [← hpts_rw, hctx_eq]
    sep_frame
  · -- `bVal ≠ 0`: decrement `bounces[bIdx]`, restore `x19,x20,x27,x28`, jump to `0x208`
    unfold allocSlotFullStackSep
    sym_steps 5
    obtain ⟨hmc, husg, hunm, hbnc⟩ := inv_aux_lengths hinv'
    let st'' : Pure.MallocngState :=
      { st' with bounces := st'.bounces.set bIdx (bVal - 1#8) }
    have hbnc_set : (st'.bounces.set bIdx (bVal - 1#8)).length = 32 := by simp [hbnc]
    have ⟨hinv'', htbl''⟩ : Pure.MallocngStateInv st'' ∧ st''.allocTable = st'.allocTable :=
      Pure.updateAuxCounters_inv hinv'
        (mmapCnt' := st'.mmapCounter) (usage' := st'.usageByClass)
        (unmap' := st'.unmapSeq) (bounces' := st'.bounces.set bIdx (bVal - 1#8))
        (seq' := st'.seq) hmc husg hunm hbnc_set
    have hsub8 :
        BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.zeroExtend 32 bVal - BitVec.truncate 32 1#64)) =
        bVal - 1#8 := by
      apply BitVec.eq_of_toNat_eq
      have hb : bVal.toNat < 256 := bVal.isLt
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth,
        BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hget_set : st''.bounces.getD bIdx 0#8 = bVal - 1#8 := by
      dsimp only [st'']
      have hlt_len : bIdx < st'.bounces.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hlt_len]
      rfl
    have hctx''_eq :
        allocMetaStateSepAt vg pl st'' physBudget' slotsBudget' =
        (ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full [bVal - 1#8] ∗
          mallocCtxNonBouncesSepAt vg ctxAddr st' bIdx physBudget' slotsBudget') := by
      rw [allocMetaStateSep_eq_bounces_split pl st'' hbIdx physBudget' slotsBudget',
        hget_set, mallocCtxNonBouncesSep_set_bounces]
    let rb2 := { etaRegs rb with sp := sp',
                                 x0 := ((st'.groups[gPos]'hgPos).availMask).zeroExtend 64,
                                 x1 := ctxAddr + BitVec.ofNat 64 bIdx,
                                 x2 := (st'.groups[gPos]'hgPos).metaAddr,
                                 x3 := BitVec.zeroExtend 64
                                   (BitVec.zeroExtend 32 bVal - BitVec.truncate 32 1#64),
                                 x19 := rb0.x19, x20 := rb0.x20,
                                 x22 := Arm64.Obj.pageOf ctxAddr,
                                 x27 := rb0.x27, x28 := rb0.x28 }
    have hf2 : AllocSlotFrameFast rb0 rb2 :=
      ⟨rfl, rfl, rfl, rfl, rfl,
        hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
    have hgPos'' : gPos < st''.groups.length := hgPos
    have hg_sc'' : (st''.groups[gPos]'hgPos'').sc = sc :=
      group_sc_of_mem_activeRing hinv' hgPos hring List.mem_cons_self
    have hok'' : Pure.AllocSlotPostOk sc req st'' gPos :=
      Pure.AllocSlotPostOk.of_inv hinv'' hgPos'' hg_sc'' hmask_ne hreq_fit
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb2 ∗
        allocSlotFastStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st'' physBudget' slotsBudget' ∗
        sepList (groupSepAt vg) st''.groups)
      ?_ ?_
    · dsimp only [rb2, etaRegs]
      unfold allocSlotFastStackSep
      have hpts_store :
          ptsTo (ctxAddr + BitVec.ofNat 64 (bIdx + 880)) .full
            [BitVec.truncate 8
              (BitVec.zeroExtend 64
                (BitVec.zeroExtend 32 bVal - BitVec.truncate 32 1#64))] =
          ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + bIdx)) .full [bVal - 1#8] := by
        rw [show bIdx + 880 = 0x370 + bIdx by omega, hsub8]
      rw [hpts_store, hctx''_eq]
      dsimp only [st'']
      sep_frame
    · exact allocSlot_fast_pop_208 (rb := rb2) (st' := st'') hcode hdeb hsp0 hsp_bound hf2
        hgPos'' hinv'' hok'' (allocSlotMetaMono_of_metaAreas_eq hmono rfl)
        hring hring_lt (htbl''.trans htbl) hmask_ne rfl rfl
        (AllocSlotExtraPost_set_bounces _ hextra) hphys_hi hslots_hi hphys_cap

end VerifiedLibraries.Mallocng
end
