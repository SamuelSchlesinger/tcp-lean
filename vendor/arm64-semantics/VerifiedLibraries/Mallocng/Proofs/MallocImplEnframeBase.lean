/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplCycling

/-!
# Shared In-Band Framing Base Helpers & Tail (`0x418 .. 0x448`, `MallocImplEnframeBase`)

Provides arithmetic/spatial helpers and the inner `enframe` tail lemmas for `MallocImplEnframe`:
1. `enframeOuterPrefixSep` & `enframeOuterPrefixSep_merge`: merges optional `0xe0` cycling header
   with the in-band header at `p - 4`.
2. `step_ret_428_to_448`: writes `[p - 3] = ibHdrByte idx remSlack`, restores `x19..x25, x29, x30`,
   frees the `80`-byte stack frame, and returns `p` in `x0`.
3. `step_ib_418_to_448`: writes slack footer for `remSlack = 5` and `remSlack ≥ 6` and branches
   into `step_ret_428_to_448`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Pure Arithmetic & Spatial Merging Helpers for `enframe` (`0x3c4 .. 0x454`) -/

def enframeOuterPrefixSep (slot : BitVec 64) (off : Nat) : SepProp :=
  if off == 0 then emp
  else
    ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) ∗
    ptsToUninit slot (16 * off - 4)

theorem enframeOuterPrefixSep_merge (slot : BitVec 64) (idx remSlack baseOffUnits off : Nat) :
    let p := slot + BitVec.ofNat 64 (16 * off)
    (enframeOuterPrefixSep slot off ∗
      ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack (baseOffUnits + off))) =
    activeSlotPrefixSep slot idx remSlack baseOffUnits off := by
  dsimp only [enframeOuterPrefixSep, activeSlotPrefixSep]
  by_cases h0 : off = 0
  · subst h0; simp [emp_sepConj]
  · have hb : (off == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [sepConj_assoc]

theorem groupStride_mod16 {g : Pure.GroupDesc}
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages)) :
    g.stride % 16 = 0 := by
  rcases hsc_cases with h48 | ⟨hmm, _, hmp⟩
  · unfold Pure.GroupDesc.stride Pure.groupStride
    simp only [h48, ↓reduceIte]
    by_cases hc : (g.lastIdx == 0 && decide (0 < g.mapPages)) = true
    · simp only [hc, ↓reduceIte]
      have hpos : 0 < g.mapPages := by simp at hc; exact hc.2
      omega
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      unfold Pure.sizeClassStride Pure.UNIT
      omega
  · unfold Pure.GroupDesc.stride
    rw [hmm, Pure.groupStride_mmap]
    omega

theorem sxtw_neg_ofNat {k : Nat} (hk0 : 1 ≤ k) (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 k) = 0#64 - BitVec.ofNat 64 k := by
  have hsub32 : (0#32 - BitVec.ofNat 32 k).toNat = 2 ^ 32 - k := by
    rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]; omega
  have hmsb : (0#32 - BitVec.ofNat 32 k).msb = true := by
    rw [BitVec.msb_eq_toNat, hsub32, decide_eq_true_eq]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hmsb]; simp only [↓reduceIte]
  rw [BitVec.toNat_setWidth, hsub32, Nat.mod_eq_of_lt (by omega : 2 ^ 32 - k < 2 ^ 64), BitVec.toNat_sub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem sxtw32_pos {k : Nat} (hk : k < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k := by
  have hmsb : (BitVec.ofNat 32 k).msb = false := by
    rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
      decide_eq_false_iff_not]; omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_signExtend, hmsb]; simp only [Bool.false_eq_true, ↓reduceIte]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

private theorem sub5_sxtw (x : BitVec 64) :
    x + BitVec.signExtend 64 (0#32 - 5#32) = x - 5#64 := by
  have hse : BitVec.signExtend 64 (0#32 - 5#32) = 0xfffffffffffffffb#64 := rfl
  rw [hse]; bv_omega

theorem bv_add_sub4 (a b : BitVec 64) :
    (a + b) - 4#64 = a + (b - 4#64) := by bv_omega

theorem ubfm_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

theorem ubfm_true_eq : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl

theorem tr32_and (a b : BitVec 64) :
    BitVec.truncate 32 (a &&& b) = BitVec.truncate 32 a &&& BitVec.truncate 32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

theorem tr32_ze64 (a : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a) = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]

theorem bv_sub_steps (x : BitVec 64) :
    ((x - 4#64) + 1#64 = x - 3#64) ∧
    ((x - 3#64) + 1#64 = x - 2#64) ∧
    ((x - 2#64) + 2#64 = x) ∧
    ((x - 5#64) + 1#64 = x - 4#64) ∧
    (x + 0xfffffffffffffffb#64 = x - 5#64) ∧
    (x + 0xfffffffffffffffc#64 = x - 4#64) ∧
    (x + 0xfffffffffffffffd#64 = x - 3#64) ∧
    (x + 0xfffffffffffffffe#64 = x - 2#64) := by
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega,
    by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

theorem bv_sub_bound {x : BitVec 64} {k w : Nat}
    (hk : k ≤ x.toNat) (hw : x.toNat - k + w ≤ 2 ^ 64) :
    (x - BitVec.ofNat 64 k).toNat + w ≤ 2 ^ 64 := by
  have hk64 : k < 2 ^ 64 := Nat.lt_of_le_of_lt hk x.isLt
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hk))]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64]; exact hw

private theorem ibHdr_byte_calc {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.truncate 8
      (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack * 32)) +
          BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) &&& 133143986207#64))) =
    Pure.ibHdrByte idx remSlack := by
  rw [tr32_and, tr32_ze64]
  have hm32 : BitVec.truncate 32 133143986207#64 = 0x1f#32 := rfl
  rw [hm32]
  have htag : Pure.ibHdrTag5 remSlack < 8 := by
    unfold Pure.ibHdrTag5
    by_cases h0 : remSlack == 0
    · simp [h0]
    · by_cases h4 : remSlack ≤ 4
      · simp [h0, h4]; omega
      · simp [h0, h4]
  unfold Pure.ibHdrByte
  revert hidx htag
  generalize Pure.ibHdrTag5 remSlack = t
  intro hidx ht
  have htr_t : BitVec.truncate 32 (BitVec.ofNat 64 (t * 32)) = BitVec.ofNat 32 (t <<< 5) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, Nat.shiftLeft_eq]
  have htr_i : BitVec.truncate 32 (BitVec.ofNat 64 idx) = BitVec.ofNat 32 idx := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  rw [htr_t, htr_i]
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.ofNat 32 (j.val <<< 5) + (BitVec.ofNat 32 i.val &&& 0x1f#32))) =
      BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5)) := by decide
  exact hfin ⟨idx, hidx⟩ ⟨t, ht⟩

theorem ubfiz32_tag_le4 {remSlack : Nat} (h1 : 1 ≤ remSlack) (h4 : remSlack ≤ 4) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        ((BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1)) <<< 5)) =
    BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5) := by
  have htag : Pure.ibHdrTag5 remSlack = remSlack := by
    unfold Pure.ibHdrTag5
    have hne : (remSlack == 0) = false := beq_false_of_ne (by omega)
    simp [hne, h4]
  rw [htag]
  rcases (by omega : remSlack = 1 ∨ remSlack = 2 ∨ remSlack = 3 ∨ remSlack = 4) with rfl | rfl | rfl | rfl <;> rfl

theorem tr16_ofNat64 (n : Nat) :
    BitVec.truncate 16 (BitVec.ofNat 64 n) = BitVec.ofNat 16 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

theorem tr32_ofNat64 (n : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]

theorem tr32_add_sub_cancel (req remSlack : Nat) :
    BitVec.truncate 32 (BitVec.ofNat 64 (req + remSlack)) -
      BitVec.truncate 32 (BitVec.ofNat 64 req) =
    BitVec.ofNat 32 remSlack := by
  rw [tr32_ofNat64, tr32_ofNat64, BitVec.ofNat_add]; bv_omega

theorem ze64_tr8_ofNat_lt256 {n : Nat} (hn : n < 256) :
    BitVec.zeroExtend 64 (BitVec.truncate 8 (BitVec.ofNat 64 n)) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : n < 256),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

theorem and32_ff_ofNat_lt256 {n : Nat} (hn : n < 256) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n) &&& 0xff#32) =
    BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have hand : n &&& 255 = n := Nat.and_two_pow_sub_one_eq_mod n 8 ▸ Nat.mod_eq_of_lt hn
  simp [BitVec.toNat_and, BitVec.truncate, hand,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

/-! ## 2. `0x428 .. 0x448`: IB `[p - 3]` Tag Write & Epilogue Return -/

theorem step_ret_428_to_448 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {stackNeed : Nat}
    {p : BitVec 64} {idx remSlack offset16 : Nat} {oldB : BitVec 8}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hp_lo : 4 ≤ p.toNat)
    (_hp_hi : p.toNat ≤ USER_VA_LIMIT)
    (hidx : idx < 32)
    (hx0 : rb.x0 = p)
    (hx1 : rb.x1 = BitVec.ofNat 64 idx)
    (hx4 : rb.x4 = BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x428#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsTo (p - 4#64) .full [0#8] ∗
        ptsTo (p - 3#64) .full [oldB] ∗
        ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗ R)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp stackNeed ∗
          ⌜rb'.x0 = p⌝ ∗
          ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ R) := by
  let sp' := rb0.sp - 0x50#64
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_al16 hsp0 (by omega)
  have hp3_bnd : (p - 3#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 3) (by omega) (by omega)
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hsp_back : sp' + 80#64 = rb0.sp := by dsimp only [sp']; bv_omega
  rcases hf with ⟨hsp_eq, hx26, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  simp only [Nat.shiftLeft_eq] at hx4
  have hrb_eq : rb = { rb with sp := sp', x0 := p,
                               x1 := BitVec.ofNat 64 idx,
                               x4 := BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack * 32) } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx0, hx1, hx4]
  unfold mallocImplStackSep
  rw [hrb_eq]
  sym_steps 3
  have hhdr_merge :
      (ptsTo (p - 4#64) .full [0#8] ∗
        ptsTo (p - 3#64) .full [Pure.ibHdrByte idx remSlack] ∗
        ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) =
      ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) := by
    have hm2 := ptsTo_append (addr := p - 3#64) (dq := .full)
      (bs1 := [Pure.ibHdrByte idx remSlack])
      (bs2 := leBytes16 (BitVec.ofNat 16 offset16)) (by simp [leBytes16])
    have hm1 := ptsTo_append (addr := p - 4#64) (dq := .full)
      (bs1 := [0#8])
      (bs2 := [Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16))
      (by simp [leBytes16])
    dsimp only [List.length] at hm1 hm2
    dsimp only [Pure.ibHeaderBytes]
    change _ = ptsTo (p - 4#64) .full
      ([0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)))
    rw [hm1, (bv_sub_steps p).1, hm2, (bv_sub_steps p).2.1]
  rw [ibHdr_byte_calc hidx]
  refine reaches_bind_regs fun rb_434 hrb_434 => ?_
  have hpre_434 :
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x434#64)
        (ctx ∗ regsOwn rb_434 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
          ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
          ptsToU64 (sp' + 0x40#64) .full rb0.x25 ∗
          ptsToUninit (sp' + 0x48#64) 8 ∗
          StackBelow sp' (stackNeed - 80) ∗
          (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ R))
        (fun retPc =>
          ⌜retPc = rb0.x30⌝ ∗
          ∃ₛ rb' : MachineRegs,
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗
            ⌜rb'.x0 = p⌝ ∗
            StackBelow rb0.sp stackNeed ∗
            (ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗ R)) := by
    rw [hrb_434]
    sym_steps 5
    rw [hsp_back]
    dsimp only [sp']
    sym_stack_free
    sym_ret
  refine Reaches.conseq ?_ (fun _ => ?_) hpre_434
  · rw [← hhdr_merge]; sep_perm
  · exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)

/-! ## 3. `0x3e8 .. 0x454`: IB `offset16` & Slack Footer Cases (`remSlack = 0`, `1..4`, `5`, `≥ 6`) -/

theorem step_ib_418_to_448 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {stackNeed : Nat}
    {p pEnd slotEnd : BitVec 64} {idx remSlack offset16 : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hp_lo : 4 ≤ p.toNat)
    (hp_hi : p.toNat ≤ USER_VA_LIMIT)
    (_hse_hi : slotEnd.toNat ≤ USER_VA_LIMIT)
    (hse_eq : slotEnd.toNat = pEnd.toNat + remSlack)
    (hidx : idx < 32)
    (hrem5_ge : 5 ≤ remSlack)
    (hrem_lt : remSlack < 2 ^ 31)
    (hx0 : rb.x0 = p)
    (hx6 : rb.x6 = slotEnd)
    (hx20 : rb.x20 = BitVec.zeroExtend 64 (BitVec.ofNat 32 remSlack)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x418#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsTo (p - 4#64) .full [0#8] ∗
        ptsTo (p - 3#64) .full [BitVec.truncate 8 (BitVec.ofNat 64 idx)] ∗
        ptsTo (p - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
        ptsTo pEnd .full [0#8] ∗
        ptsToUninit (pEnd + 1#64) (remSlack - 1) ∗ R)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp stackNeed ∗
          ⌜rb'.x0 = p⌝ ∗
          ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) := by
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hp3_bnd : (p - 3#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 3) (by omega) (by omega)
  have hse5_bnd : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 5) (by omega) (by omega)
  have hse4_bnd : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := bv_sub_bound (k := 4) (by omega) (by omega)
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hneg5 := (bv_sub_steps slotEnd).2.2.2.2.1
  have hneg4 := (bv_sub_steps slotEnd).2.2.2.2.2.1
  have ha54 := (bv_sub_steps slotEnd).2.2.2.1
  have htr8_0 : BitVec.truncate 8 0#64 = 0#8 := rfl
  have htag_ge5 : BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack <<< 5) = 0xa0#64 := by
    simp [Pure.ibHdrTag5, beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega]
  have hf_mk : ∀ r : MachineRegs, r.sp = rb.sp → r.x26 = rb.x26 → r.x27 = rb.x27 → r.x28 = rb.x28 →
      r.simd = rb.simd → MallocImplFrame rb0 r := fun r hs h26 h27 h28 hsi =>
    ⟨hs.trans hf.sp_eq, h26.trans hf.x26_eq, h27.trans hf.x27_eq, h28.trans hf.x28_eq,
      by rw [hsi]; exact hf.d8_eq, by rw [hsi]; exact hf.d9_eq, by rw [hsi]; exact hf.d10_eq,
      by rw [hsi]; exact hf.d11_eq, by rw [hsi]; exact hf.d12_eq, by rw [hsi]; exact hf.d13_eq,
      by rw [hsi]; exact hf.d14_eq, by rw [hsi]; exact hf.d15_eq⟩
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx6, hx20]
  by_cases hrem5 : remSlack = 5
  · have hpEnd_se5 : pEnd = slotEnd - 5#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]
      simp; omega
    conv => lhs; rw [hpEnd_se5, ha54, show remSlack - 1 = 4 by omega]
    sym_steps 4
    simp only [htr8_0, ze64_tr8_ofNat_lt256 (by omega : idx < 256)]
    have hsuf5 :
        (ptsTo (slotEnd - 5#64) .full [0#8] ∗
          ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 remSlack))) =
        activeSlotSuffixSep pEnd slotEnd remSlack := by
      have happ := ptsTo_append (addr := slotEnd - 5#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := leBytes32 5#32) (by simp [leBytes32])
      dsimp only [List.length] at happ
      dsimp only [activeSlotSuffixSep]
      simp only [hrem5, show (5 == 0) = false by decide, show ¬(5 ≤ 4) by omega,
        show (5 == 5) = true by decide, ↓reduceIte]
      rw [happ, ha54]; rfl
    refine reaches_bind_regs fun rb_428 hrb_428 => ?_
    have hgo := step_ret_428_to_448 (onExit := onExit) (rb := rb_428) (p := p) (idx := idx)
      (remSlack := remSlack) (offset16 := offset16) (oldB := BitVec.truncate 8 (BitVec.ofNat 64 idx))
      (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R)
      hcode hsp0 hsp_bnd
      (hf_mk rb_428 (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]))
      hp_lo hp_hi hidx (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428, htag_ge5]; rfl)
    exact Reaches.conseq (by rw [← hsuf5]; sep_perm)
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hgo
  · have hp1_add : (pEnd + 1#64) + BitVec.ofNat 64 (remSlack - 6) = slotEnd - 5#64 := by
      apply BitVec.eq_of_toNat_eq
      have hse5_tn : (slotEnd - 5#64).toNat = slotEnd.toNat - 5 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
      rw [BitVec.toNat_add, BitVec.toNat_add, hse5_tn]
      simp only [BitVec.toNat_ofNat]; omega
    have hpu6 : ptsToUninit (pEnd + 1#64) (remSlack - 1) =
        (ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
          ptsToUninit (slotEnd - 5#64) 1 ∗
          ptsToUninit (slotEnd - 4#64) 4) := by
      have hs2 := ptsToUninit_add (addr := pEnd + 1#64) (m := remSlack - 6) (n := 5) (by omega)
      have hs3 := ptsToUninit_add (addr := slotEnd - 5#64) (m := 1) (n := 4) (by decide)
      rw [show (remSlack - 6) + 5 = remSlack - 1 by omega, hp1_add] at hs2
      rw [ha54] at hs3; rw [hs2, hs3]
    rw [hpu6]; sym_steps 4
    simp only [htr8_0, ze64_tr8_ofNat_lt256 (by omega : idx < 256)]
    have hsuf6 :
        (ptsTo pEnd .full [0#8] ∗
          ptsToUninit (pEnd + 1#64) (remSlack - 6) ∗
          ptsTo (slotEnd - 5#64) .full [0#8] ∗
          ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 remSlack))) =
        activeSlotSuffixSep pEnd slotEnd remSlack := by
      have happ := ptsTo_append (addr := slotEnd - 5#64) (dq := .full)
        (bs1 := [0#8]) (bs2 := leBytes32 (BitVec.ofNat 32 remSlack)) (by simp [leBytes32])
      dsimp only [List.length] at happ
      dsimp only [activeSlotSuffixSep]
      simp only [beq_false_of_ne (by omega : remSlack ≠ 0), show ¬(remSlack ≤ 4) by omega,
        beq_false_of_ne hrem5, Bool.false_eq_true, ↓reduceIte]
      rw [← ha54, ← happ]
    refine reaches_bind_regs fun rb_428 hrb_428 => ?_
    have hgo := step_ret_428_to_448 (onExit := onExit) (rb := rb_428) (p := p) (idx := idx)
      (remSlack := remSlack) (offset16 := offset16) (oldB := BitVec.truncate 8 (BitVec.ofNat 64 idx))
      (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R)
      hcode hsp0 hsp_bnd
      (hf_mk rb_428 (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]))
      hp_lo hp_hi hidx (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428, htag_ge5]; rfl)
    exact Reaches.conseq (by rw [← hsuf6]; sep_perm)
      (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hgo


end VerifiedLibraries.Mallocng
end
