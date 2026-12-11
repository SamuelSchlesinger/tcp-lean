/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplEnframeBase

/-!
# Shared In-Band Framing & Epilogue (`0x19c .. 0x454`, `MallocImplEnframe`)

Completes the shared `__libc_malloc_impl` tail (`0x19c .. 0x454`) used by both the slotted path
(`sc < 48`) and the individual-`mmap` path (`sc = 63`):
1. `step_ib_3e8_to_448`: writes in-band `offset16` and slack footer (`remSlack = 0`, `1..4`, `5`, `≥ 6`),
   handling `req ≤ 20 GiB` modular 32-bit `subs w20, w3, w20`.
2. `step_ib_3c4_to_448`: writes optional outer `0xe0` cycling header when `0 < off` (`0x3c4 .. 0x3e8`)
   and merges into `step_ib_3e8_to_448`.
3. `mallocImpl_enframe_19c`: composes `step_unlock_stride_19c_to_344`, `step_cycling_344_to_3c4`,
   and `step_ib_3c4_to_448` over `groupSep g` -> `groupSep g'` + `ptsToUninit ptr req`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem step_ib_3e8_to_448 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {idx off req : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hoff : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - (16 * off + req) < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = g.slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hx2 : rb.x2 = g.groupAddr + 16#64)
    (hx4 : rb.x4 = 0#64)
    (hx6 : rb.x6 = g.slotEndAddr idx)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx) :
    let slot := g.slotAddr idx
    let slotEnd := g.slotEndAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
    let remSlack := (g.stride - 4) - (16 * off + req)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3e8#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsTo (p - 4#64) .full [0#8] ∗
        ptsToUninit (p - 3#64) 1 ∗
        ptsToUninit (p - 2#64) 2 ∗
        ptsToUninit pEnd remSlack ∗ R)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp stackNeed ∗
          ⌜rb'.x0 = p⌝ ∗
          ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotSuffixSep pEnd slotEnd remSlack ∗ R) := by
  dsimp only
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let p := slot + BitVec.ofNat 64 (16 * off)
  let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hga_pos : 1 ≤ g.groupAddr.toNat := by
    cases h0 : g.groupAddr.toNat with
    | zero => exfalso; exact hga_nz (BitVec.eq_of_toNat_eq h0)
    | succ _ => omega
  have hm1_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right g.stride (by omega)
  have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hstr_mod16 : g.stride % 16 = 0 := groupStride_mod16 hsc_cases
  have hslot_tn : slot.toNat = g.groupAddr.toNat + 16 + idx * g.stride := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]
    omega
  have hp_tn : p.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    dsimp only [p]
    simp [BitVec.toNat_add, hslot_tn, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 + idx * g.stride + 16 * off < 2 ^ 64)]
  have hpEnd_eq : p + BitVec.ofNat 64 req = pEnd := by
    dsimp only [p, pEnd]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off + req < 2 ^ 64)]
  have hpEnd_tn : pEnd.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off + req := by
    rw [← hpEnd_eq]
    simp [BitVec.toNat_add, hp_tn, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 + idx * g.stride + 16 * off + req < 2 ^ 64)]
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    dsimp only [slotEnd, Pure.GroupDesc.slotEndAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]
    omega
  have hp_lo : 4 ≤ p.toNat := by omega
  have hp_hi : p.toNat ≤ USER_VA_LIMIT := by omega
  have hp3_bnd : (p - 3#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 3) (by omega) (by omega)
  have hp2_bnd : (p - 2#64).toNat + 2 ≤ 2 ^ 64 := bv_sub_bound (k := 2) (by omega) (by omega)
  have hneg3 := (bv_sub_steps p).2.2.2.2.2.2.1
  have hneg2 := (bv_sub_steps p).2.2.2.2.2.2.2
  have hsub_x2 : (p - (g.groupAddr + 16#64)) >>> 4 = BitVec.ofNat 64 offset16 := by
    have hdiff : p - (g.groupAddr + 16#64) = BitVec.ofNat 64 (idx * g.stride + 16 * off) := by
      apply BitVec.eq_of_toNat_eq
      have hg16 : (g.groupAddr + 16#64).toNat = g.groupAddr.toNat + 16 := by
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 < 2 ^ 64)]
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hp_tn, hg16]
      simp [Nat.mod_eq_of_lt (by omega : idx * g.stride + 16 * off < 2 ^ 64)]; omega
    rw [hdiff]; apply BitVec.eq_of_toNat_eq
    have h16 : g.stride = (g.stride / 16) * 16 := by omega
    have hdiv : (idx * g.stride + 16 * off) / 16 = offset16 := by
      rw [h16, ← Nat.mul_assoc]; dsimp only [offset16]; omega
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hdiv,
      Nat.mod_eq_of_lt (by omega : idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
  have hsub_x3 : slotEnd - p = BitVec.ofNat 64 (req + remSlack) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hslotEnd_tn, hp_tn]
    simp [Nat.mod_eq_of_lt (by omega : req + remSlack < 2 ^ 64)]
    dsimp only [remSlack]; omega
  change rb.x0 = p at hx0; change rb.x6 = slotEnd at hx6
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4, hx6, hx20, hx23]
  sym_steps 7
  have hmff : BitVec.truncate 32 1095216660735#64 = 0xff#32 := rfl
  simp only [tr32_and, tr32_ze64, hmff, and32_ff_ofNat_lt256 (by omega : idx < 256),
    ubfm_eq, ite_true, hsub_x2, tr16_ofNat64, hsub_x3, tr32_add_sub_cancel]
  have hf_mk : ∀ r : MachineRegs, r.sp = rb.sp → r.x26 = rb.x26 → r.x27 = rb.x27 → r.x28 = rb.x28 →
      r.simd = rb.simd → MallocImplFrame rb0 r := fun r hs h26 h27 h28 hsi =>
    ⟨hs.trans hf.sp_eq, h26.trans hf.x26_eq, h27.trans hf.x27_eq, h28.trans hf.x28_eq,
      by rw [hsi]; exact hf.d8_eq, by rw [hsi]; exact hf.d9_eq, by rw [hsi]; exact hf.d10_eq,
      by rw [hsi]; exact hf.d11_eq, by rw [hsi]; exact hf.d12_eq, by rw [hsi]; exact hf.d13_eq,
      by rw [hsi]; exact hf.d14_eq, by rw [hsi]; exact hf.d15_eq⟩
  by_cases hrem0 : remSlack = 0
  · have hsuf0 : ptsToUninit pEnd remSlack = activeSlotSuffixSep pEnd slotEnd remSlack := by
      simp [activeSlotSuffixSep, hrem0]
    rw [hsuf0]
    sym_branch hbr0
    · refine reaches_bind_regs fun rb_428 hrb_428 => ?_
      have htag0 : Pure.ibHdrTag5 remSlack <<< 5 = 0 := by simp [Pure.ibHdrTag5, hrem0]
      have hgo := step_ret_428_to_448 (onExit := onExit) (rb := rb_428) (p := p) (idx := idx)
        (remSlack := remSlack) (offset16 := offset16) (oldB := BitVec.truncate 8 (BitVec.ofNat 64 idx))
        (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R)
        hcode hsp0 hsp_bnd
        (hf_mk rb_428 (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]))
        hp_lo hp_hi (by omega) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428, htag0])
      dsimp only [p, pEnd, slot, slotEnd, remSlack, offset16] at hgo ⊢
      exact Reaches.conseq (by sep_perm)
        (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hgo
    · exfalso; simp [hrem0] at hbr0
  · have hrem1 : 1 ≤ remSlack := by omega
    have hrem_nz32 : BitVec.ofNat 32 remSlack ≠ 0#32 := by
      intro heq; have htn := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32)] at htn; omega
    sym_branch hbr0
    · exfalso
      have heq := beq_iff_eq.mp hbr0
      have hsub := congrArg (· - BitVec.truncate 32 (BitVec.ofNat 64 req)) heq
      simp only [tr32_add_sub_cancel, BitVec.sub_self] at hsub
      exact hrem_nz32 hsub
    · have hpEnd_sxtw : slotEnd + BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 remSlack) = pEnd := by
        rw [sxtw_neg_ofNat hrem1 hrem_lt, BitVec.zero_sub, ← BitVec.sub_eq_add_neg]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [hslotEnd_tn, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega))]
        simp [hslotEnd_tn, hpEnd_tn, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 64)]; omega
      have htr0 : BitVec.truncate 32 0#64 = 0#32 := rfl
      have htr8_0 : BitVec.truncate 8 0#64 = 0#8 := rfl
      have hsxAddr :
          slotEnd + BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.ofNat 32 remSlack) = pEnd := by
        rw [htr0]; exact hpEnd_sxtw
      have hpEnd_bnd1 : pEnd.toNat + 1 ≤ 2 ^ 64 := by omega
      have hsxAddr_bnd :
          (slotEnd + BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.ofNat 32 remSlack)).toNat + 1 ≤ 2 ^ 64 := by
        rw [hsxAddr]; exact hpEnd_bnd1
      have hpu1 : ptsToUninit pEnd remSlack =
          (ptsToUninit (slotEnd + BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.ofNat 32 remSlack)) 1 ∗
            ptsToUninit (pEnd + 1#64) (remSlack - 1)) := by
        have := ptsToUninit_add (addr := pEnd) (m := 1) (n := remSlack - 1) (by omega)
        rw [show 1 + (remSlack - 1) = remSlack by omega] at this
        rw [this, hsxAddr]
      rw [hpu1]; sym_steps 3; rw [hsxAddr]; simp only [htr8_0]
      sym_branch hble
      · have hrem4 : remSlack ≤ 4 := by
          have hs32 := BitVec.sle_iff_toInt_le.mp (show BitVec.sle (BitVec.ofNat 32 remSlack) 4#32 = true from hble)
          have h4i : (4#32).toInt = 4 := rfl
          have hlt2 : 2 * remSlack < 2 ^ 32 := by omega
          rw [h4i, BitVec.toInt_eq_toNat_cond] at hs32
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), hlt2, ↓reduceIte] at hs32
          omega
        sym_steps 3
        simp only [ze64_tr8_ofNat_lt256 (by omega : idx < 256), ubfiz32_tag_le4 hrem1 hrem4]
        have hsuf_le4 : (ptsTo pEnd .full [0#8] ∗ ptsToUninit (pEnd + 1#64) (remSlack - 1)) =
            activeSlotSuffixSep pEnd slotEnd remSlack := by
          simp [activeSlotSuffixSep, beq_false_of_ne hrem0, hrem4]
        refine reaches_bind_regs fun rb_428 hrb_428 => ?_
        have hgo := step_ret_428_to_448 (onExit := onExit) (rb := rb_428) (p := p) (idx := idx)
          (remSlack := remSlack) (offset16 := offset16) (oldB := BitVec.truncate 8 (BitVec.ofNat 64 idx))
          (R := activeSlotSuffixSep pEnd slotEnd remSlack ∗ R)
          hcode hsp0 hsp_bnd
          (hf_mk rb_428 (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428]))
          hp_lo hp_hi (by omega) (by rw [hrb_428]) (by rw [hrb_428]) (by rw [hrb_428])
        dsimp only [p, pEnd, slot, slotEnd, remSlack, offset16] at hgo hsuf_le4 ⊢
        exact Reaches.conseq (by rw [← hsuf_le4]; sep_perm)
          (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hgo
      · have hrem5_ge : 5 ≤ remSlack :=
          Classical.byContradiction fun hlt5 => by
            have hsle : BitVec.sle (BitVec.ofNat 32 remSlack) (BitVec.truncate 32 4#64) = true := by
              rw [BitVec.sle_iff_toInt_le]
              have h4i : (BitVec.truncate 32 4#64).toInt = 4 := rfl
              have hlt2 : 2 * remSlack < 2 ^ 32 := by omega
              rw [h4i, BitVec.toInt_eq_toNat_cond]
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : remSlack < 2 ^ 32), hlt2, ↓reduceIte]
              omega
            rw [hsle] at hble; exact Bool.noConfusion hble
        refine reaches_bind_regs fun rb_418 hrb_418 => ?_
        have hgo := step_ib_418_to_448 (onExit := onExit) (rb := rb_418)
          (p := p) (pEnd := pEnd) (slotEnd := slotEnd) (idx := idx)
          (remSlack := remSlack) (offset16 := offset16)
          (R := R)
          hcode hsp0 hsp_bnd
          (hf_mk rb_418 (by rw [hrb_418]) (by rw [hrb_418]) (by rw [hrb_418]) (by rw [hrb_418]) (by rw [hrb_418]))
          hp_lo hp_hi (by omega) (by dsimp only [remSlack]; omega) (by omega) hrem5_ge hrem_lt
          (by rw [hrb_418]) (by rw [hrb_418]) (by rw [hrb_418])
        dsimp only [p, pEnd, slot, slotEnd, remSlack, offset16] at hgo ⊢
        exact Reaches.conseq (by sep_perm)
          (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)) hgo

/-! ## 4. `0x3c4 .. 0x454` & Top-Level Shared `mallocImpl_enframe_19c` -/

private theorem tr32_shl_ze64 (v : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 v <<< 4) = v <<< 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]

private def enframePayloadSep : Bool → BitVec 64 → Nat → SepProp
  | true, addr, n => ptsTo addr .full (List.replicate n 0#8)
  | false, addr, n => ptsToUninit addr n

private theorem ptsTo_zero_split_enf (addr : BitVec 64) (m n : Nat)
    (hbnd : addr.toNat + (m + n) ≤ 2 ^ 64) :
    ptsTo addr .full (List.replicate (m + n) 0#8) =
      (ptsTo addr .full (List.replicate m 0#8) ∗
        ptsTo (addr + BitVec.ofNat 64 m) .full (List.replicate n 0#8)) := by
  have hrep : List.replicate (m + n) (0#8 : BitVec 8) =
      List.replicate m 0#8 ++ List.replicate n 0#8 := by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih (by omega)]
  rw [hrep, ptsTo_append (addr := addr) (dq := .full)
    (bs1 := List.replicate m 0#8) (bs2 := List.replicate n 0#8) (by simp; omega)]
  simp only [List.length_replicate]

private theorem ptsTo_zero_to_uninit_enf (addr : BitVec 64) (n : Nat) :
    ptsTo addr .full (List.replicate n 0#8) ⊢ |==> ptsToUninit addr n := by
  simpa only [List.length_replicate] using ptsTo_uninit_of_full addr (List.replicate n 0#8)

private theorem enf_bupd_sep_right {P Q Q' : SepProp} (h : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P ∗ Q') :=
  Entails.trans (sepConj_mono_right P h) (bupd_frame_l P Q')

private theorem enf_bupd_sep_both {P P' Q Q' : SepProp}
    (h1 : P ⊢ |==> P') (h2 : Q ⊢ |==> Q') :
    (P ∗ Q) ⊢ |==> (P' ∗ Q') :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj P' Q')

private theorem enframePayload_split_off0 (zeroInit : Bool) (p pEnd : BitVec 64)
    (req remSlack : Nat)
    (hpEnd : p + BitVec.ofNat 64 req = pEnd)
    (hbnd : p.toNat + (req + remSlack) ≤ 2 ^ 64) :
    enframePayloadSep zeroInit p (req + remSlack) ⊢
      |==> (enframePayloadSep zeroInit p req ∗ ptsToUninit pEnd remSlack) := by
  cases zeroInit
  · dsimp only [enframePayloadSep]
    rw [ptsToUninit_add (by omega : req + remSlack ≤ 2 ^ 64), hpEnd]
    exact bupd_intro _
  · dsimp only [enframePayloadSep]
    rw [ptsTo_zero_split_enf p req remSlack hbnd, hpEnd]
    exact enf_bupd_sep_right (ptsTo_zero_to_uninit_enf pEnd remSlack)

private theorem enframePayload_split_off_pos (zeroInit : Bool) (slot p pEnd : BitVec 64)
    (stride off req remSlack : Nat)
    (hoff1 : 1 ≤ off)
    (hsum : 16 * off + req + remSlack = stride - 4)
    (hp : p = slot + BitVec.ofNat 64 (16 * off))
    (hpEnd : p + BitVec.ofNat 64 req = pEnd)
    (hbnd : slot.toNat + (stride - 4) < 2 ^ 64) :
    enframePayloadSep zeroInit slot (stride - 4) ⊢
      |==> (ptsToUninit slot (16 * off - 4) ∗
            ptsToUninit (p - 4#64) 1 ∗
            ptsToUninit (p - 3#64) 1 ∗
            ptsToUninit (p - 2#64) 2 ∗
            enframePayloadSep zeroInit p req ∗
            ptsToUninit pEnd remSlack) := by
  have hb4 : BitVec.ofNat 64 (16 * off) - 4#64 = BitVec.ofNat 64 (16 * off - 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
      simp [Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64)]; omega))]
    simp [Nat.mod_eq_of_lt (by omega : 16 * off - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64)]
  have ha_p4 : slot + BitVec.ofNat 64 (16 * off - 4) = p - 4#64 := by
    rw [hp, bv_add_sub4, hb4]
  have hp_tn : p.toNat = slot.toNat + 16 * off := by
    rw [hp, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : slot.toNat + 16 * off < 2 ^ 64)]
  have hp4_tn : (p - 4#64).toNat = slot.toNat + (16 * off - 4) := by
    rw [← ha_p4, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 * off - 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 4) < 2 ^ 64)]
  have hp3_tn : (p - 3#64).toNat = slot.toNat + (16 * off - 3) := by
    rw [← (bv_sub_steps p).1, BitVec.toNat_add, hp4_tn]
    simp [Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 4) + 1 < 2 ^ 64)]; omega
  have hp2_tn : (p - 2#64).toNat = slot.toNat + (16 * off - 2) := by
    rw [← (bv_sub_steps p).2.1, BitVec.toNat_add, hp3_tn]
    simp [Nat.mod_eq_of_lt (by omega : slot.toNat + (16 * off - 3) + 1 < 2 ^ 64)]; omega
  have hlen_eq : stride - 4 = (16 * off - 4) + (1 + (1 + (2 + (req + remSlack)))) := by omega
  cases zeroInit
  · dsimp only [enframePayloadSep]
    rw [hlen_eq, ptsToUninit_add (by omega), ha_p4,
      ptsToUninit_add (by omega), (bv_sub_steps p).1,
      ptsToUninit_add (by omega), (bv_sub_steps p).2.1,
      ptsToUninit_add (by omega), (bv_sub_steps p).2.2.1,
      ptsToUninit_add (by omega), hpEnd]
    exact bupd_intro _
  · dsimp only [enframePayloadSep]
    rw [hlen_eq, ptsTo_zero_split_enf slot _ _ (by omega), ha_p4,
      ptsTo_zero_split_enf (p - 4#64) 1 _ (by omega), (bv_sub_steps p).1,
      ptsTo_zero_split_enf (p - 3#64) 1 _ (by omega), (bv_sub_steps p).2.1,
      ptsTo_zero_split_enf (p - 2#64) 2 _ (by omega), (bv_sub_steps p).2.2.1,
      ptsTo_zero_split_enf p req remSlack (by omega), hpEnd]
    exact enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
      (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
        (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
          (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ _)
            (enf_bupd_sep_right (ptsTo_zero_to_uninit_enf _ _)))))

private theorem step_ib_3c4_to_448 {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {idx off req : Nat} (zeroInit : Bool := false)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hidx_le : idx ≤ g.lastIdx)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hoff : off ≤ 255)
    (hfit : 16 * off + req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - (16 * off + req) < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = g.slotAddr idx)
    (hx1 : rb.x1 = BitVec.ofNat 64 off)
    (hx2 : rb.x2 = g.groupAddr + 16#64)
    (hx4 : rb.x4 = 0#64)
    (hx6 : rb.x6 = g.slotEndAddr idx)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx) :
    let slot := g.slotAddr idx
    let p := slot + BitVec.ofNat 64 (16 * off)
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c4#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (slot - 4#64) .full [0#8] ∗
        ptsToUninit (slot - 3#64) 1 ∗
        ptsToUninit (slot - 2#64) 2 ∗
        enframePayloadSep zeroInit slot (g.stride - 4) ∗ R)
      (fun retPc =>
        ⌜retPc = rb0.x30⌝ ∗
        ∃ₛ rb' : MachineRegs,
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          StackBelow rb0.sp stackNeed ∗
          ⌜rb'.x0 = p⌝ ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          slotSep g (.userAlloc 0 req off, idx) ∗
          enframePayloadSep zeroInit p req ∗ R) := by
  dsimp only
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let p := slot + BitVec.ofNat 64 (16 * off)
  let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
  let remSlack := (g.stride - 4) - (16 * off + req)
  let baseOffUnits := idx * (g.stride / 16)
  let offset16 := baseOffUnits + off
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hga_pos : 1 ≤ g.groupAddr.toNat := by
    cases h0 : g.groupAddr.toNat with
    | zero => exfalso; exact hga_nz (BitVec.eq_of_toNat_eq h0)
    | succ _ => omega
  have hm1_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
    Nat.mul_le_mul_right g.stride (by omega)
  have hsm : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hslot_tn : slot.toNat = g.groupAddr.toNat + 16 + idx * g.stride := by
    dsimp only [slot, Pure.GroupDesc.slotAddr]
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride) < 2 ^ 64)]; omega
  have hpEnd_eq : p + BitVec.ofNat 64 req = pEnd := by
    dsimp only [p, pEnd]; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 16 * off + req < 2 ^ 64)]
  have hslot_merge_post :
      (enframeOuterPrefixSep slot off ∗
        ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
        activeSlotSuffixSep pEnd slotEnd remSlack) =
      slotSep g (.userAlloc 0 req off, idx) := by
    dsimp only [slotSep, p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16]
    rw [← sepConj_assoc, enframeOuterPrefixSep_merge]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx1, hx2, hx4, hx6, hx20, hx22, hx23]
  by_cases hoff0 : off = 0
  · sym_branch hbr0
    · have hp_eq : p = slot := by dsimp only [p]; simp [hoff0]
      have hstr_eq : g.stride - 4 = req + remSlack := by dsimp only [remSlack]; omega
      have hpre0 : enframeOuterPrefixSep slot off = emp := by simp [enframeOuterPrefixSep, hoff0]
      refine reaches_bind_regs fun rb_3e8 hrb_3e8 => ?_
      have hbupd0 :
          (ctx ∗ regsOwn rb_3e8 ∗
            mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsTo (slot - 4#64) .full [0#8] ∗
            ptsToUninit (slot - 3#64) 1 ∗
            ptsToUninit (slot - 2#64) 2 ∗
            enframePayloadSep zeroInit slot (g.stride - 4) ∗ R) ⊢
          |==> (ctx ∗ regsOwn rb_3e8 ∗
            mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
            ptsTo (p - 4#64) .full [0#8] ∗
            ptsToUninit (p - 3#64) 1 ∗
            ptsToUninit (p - 2#64) 2 ∗
            ptsToUninit pEnd remSlack ∗
            (enframeOuterPrefixSep slot off ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              enframePayloadSep zeroInit p req ∗ R)) := by
        rw [hp_eq, hstr_eq, hpre0]
        refine Entails.trans (Q := enframePayloadSep zeroInit slot (req + remSlack) ∗
            (ctx ∗ regsOwn rb_3e8 ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
              ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              ptsTo (slot - 4#64) .full [0#8] ∗ ptsToUninit (slot - 3#64) 1 ∗
              ptsToUninit (slot - 2#64) 2 ∗ R)) (by sep_perm) ?_
        have hsp0_b := enframePayload_split_off0 zeroInit slot pEnd req remSlack
          (by rw [← hp_eq]; exact hpEnd_eq) (by dsimp only [remSlack]; omega)
        refine Entails.trans (Entails.trans (sepConj_mono_left _ hsp0_b) (bupd_frame_r _ _))
          (bupd_mono (by sep_perm))
      refine Reaches.bupd_left hbupd0 ?_
      have hgo := step_ib_3e8_to_448 (onExit := onExit) (rb := rb_3e8)
        (R := enframeOuterPrefixSep slot off ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          enframePayloadSep zeroInit p req ∗ R)
        hcode hsp0 hsp_bnd
        (by rw [hrb_3e8]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
        hga_nz hlast hidx_le hsc_cases hoff hfit hrem_lt hva
        (by rw [hrb_3e8]; exact hp_eq.symm) (by rw [hrb_3e8]) (by rw [hrb_3e8])
        (by rw [hrb_3e8]) (by rw [hrb_3e8]) (by rw [hrb_3e8])
      dsimp only [p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16] at hgo hslot_merge_post ⊢
      exact Reaches.conseq (by sep_perm)
        (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by rw [← hslot_merge_post]; sep_perm)) hgo
    · exfalso; simp [hoff0] at hbr0
  · have hoff1 : 1 ≤ off := by omega
    have hoff_nz32 : BitVec.truncate 32 (BitVec.ofNat 64 off) ≠ 0#32 := by
      rw [tr32_ofNat64]; intro heq; have htn := congrArg BitVec.toNat heq
      simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 32)] at htn; omega
    sym_branch hbr0
    · exfalso; exact hoff_nz32 (beq_iff_eq.mp hbr0)
    · have hm16_tn : (g.metaAddr + 16#64).toNat = g.metaAddr.toNat + 16 := by
        simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : g.metaAddr.toNat + 16 < 2 ^ 64)]
      have hm16_al : (g.metaAddr + 16#64).toNat % 8 = 0 := by omega
      have hm16_bnd : (g.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by omega
      have hsl3_bnd : (slot - 3#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 3) (by omega) (by omega)
      have hsl2_bnd : (slot - 2#64).toNat + 2 ≤ 2 ^ 64 := bv_sub_bound (k := 2) (by omega) (by omega)
      have hneg3_sl := (bv_sub_steps slot).2.2.2.2.2.2.1
      have hneg2_sl := (bv_sub_steps slot).2.2.2.2.2.2.2
      have hp_tn : p.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
        dsimp only [p]
        simp [BitVec.toNat_add, hslot_tn, Nat.mod_eq_of_lt (by omega : 16 * off < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + 16 + idx * g.stride + 16 * off < 2 ^ 64)]
      have hp4_bnd : (p - 4#64).toNat + 1 ≤ 2 ^ 64 := bv_sub_bound (k := 4) (by omega) (by omega)
      have hneg4_p := (bv_sub_steps p).2.2.2.2.2.1
      have hlsl4 : (BitVec.truncate 32 (BitVec.ofNat 64 off)) <<< 4 = BitVec.ofNat 32 (16 * off) := by
        rw [tr32_ofNat64]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
          Nat.mod_eq_of_lt (by omega : off < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : off * 16 < 2 ^ 32)]; omega
      have hsx_p : g.slotAddr idx + BitVec.signExtend 64 ((BitVec.truncate 32 (BitVec.ofNat 64 off)) <<< 4) = p := by
        dsimp only [p, slot]
        rw [hlsl4, sxtw32_pos (by omega : 16 * off < 2 ^ 31)]
      have hsp_pos := enframePayload_split_off_pos zeroInit slot p pEnd g.stride off req remSlack
        hoff1 (by dsimp only [remSlack]; omega) rfl hpEnd_eq (by omega)
      refine Reaches.bupd_left
        (Entails.trans (Q := enframePayloadSep zeroInit slot (g.stride - 4) ∗ _) (by sep_perm)
          (Entails.trans (Entails.trans (sepConj_mono_left _ hsp_pos) (bupd_frame_r _ _))
            (bupd_mono (by sep_perm)))) ?_
      change rb.x0 = slot at hx0
      sym_steps 5
      simp only [ubfm_true_eq, ite_true, tr32_ze64, tr32_shl_ze64, hsx_p, tr16_ofNat64]
      sym_steps 3
      have houter_merge :
          (ptsTo (slot - 4#64) .full [0#8] ∗
            ptsTo (slot - 3#64) .full [0xe0#8] ∗
            ptsToU16 (slot - 2#64) .full (BitVec.ofNat 16 off) ∗
            ptsToUninit slot (16 * off - 4)) =
          enframeOuterPrefixSep slot off := by
        have hm2 := ptsTo_append (addr := slot - 3#64) (dq := .full)
          (bs1 := [0xe0#8]) (bs2 := leBytes16 (BitVec.ofNat 16 off)) (by simp [leBytes16])
        have hm1 := ptsTo_append (addr := slot - 4#64) (dq := .full)
          (bs1 := [0#8]) (bs2 := [0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) (by simp [leBytes16])
        dsimp only [List.length] at hm1 hm2
        dsimp only [ptsToU16, enframeOuterPrefixSep]
        simp only [beq_false_of_ne hoff0, Bool.false_eq_true, ↓reduceIte]
        have hdr_eq : [0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off) =
            [0#8] ++ ([0xe0#8] ++ leBytes16 (BitVec.ofNat 16 off)) := rfl
        rw [hdr_eq, hm1, (bv_sub_steps slot).1, hm2, (bv_sub_steps slot).2.1]; sep_perm
      refine reaches_bind_regs fun rb_3e8 hrb_3e8 => ?_
      have hgo := step_ib_3e8_to_448 (onExit := onExit) (rb := rb_3e8)
        (R := enframeOuterPrefixSep slot off ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          enframePayloadSep zeroInit p req ∗ R)
        hcode hsp0 hsp_bnd
        (by rw [hrb_3e8]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
        hga_nz hlast hidx_le hsc_cases hoff hfit hrem_lt hva
        (by rw [hrb_3e8]) (by rw [hrb_3e8]) (by rw [hrb_3e8])
        (by rw [hrb_3e8]) (by rw [hrb_3e8]) (by rw [hrb_3e8])
      dsimp only [p, pEnd, slot, slotEnd, remSlack, baseOffUnits, offset16] at hgo hslot_merge_post ⊢
      refine Reaches.conseq (by rw [← houter_merge]; sep_perm)
        (fun _ => sepConj_mono_right _ (sepExists_mono fun _ => by rw [← hslot_merge_post]; sep_perm)) hgo

theorem mallocImpl_enframe_19c_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {idx req allocId : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hidx_le : idx ≤ g.lastIdx)
    (hidx_len : idx < g.slots.length)
    (hsl_free : g.slots[idx]'hidx_len = .free hdr3)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 idx)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hpost : ∀ (rb' : MachineRegs) (off : Nat),
      let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set idx (.userAlloc allocId req off) }
      CalleeSavedPreserved rb0 rb' →
      rb'.x0 = p →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g' ∗
        ptsToUninit p req ∗ F) ⊢ |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g ∗ F)
      post := by
  rw [groupSepAt_eq_enframe vg g hidx_len, hsl_free]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.free hdr3, idx) ∗ groupSepEnframeRestAt vg g idx ∗ F))
    (by sep_perm) ?_
  refine step_unlock_stride_19c_to_344_at deps hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hx24 hx22
    hm_al hm_bnd hlast hmp52 hsc_cases ?_
  intro rb_344 hf_344 _ hx20_344 hx21_344 hx22_344 hx23_344 hx4_344
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_344 ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      slotSep g (.free hdr3, idx) ∗
      (mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        groupSepEnframeRestAt vg g idx ∗ F))
    (by sep_perm) ?_
  refine step_cycling_344_to_3c4_at deps hcode hf_344 hm_al hm_bnd hga_nz hlast hidx_le hfit0 hva
    hx4_344 (hx20_344.trans hx20) (hx21_344.trans hx21) hx22_344 (hx23_344.trans hx23) ?_
  intro rb_3c4 off hf_3c4 hoff255 hfit' hx0_c hx1_c hx2_c hx4_c hx6_c hx20_c hx22_c hx23_c
  apply Reaches.dupl_pers
  let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
  let g' := { g with slots := g.slots.set idx (.userAlloc allocId req off) }
  have hsl_id : slotSep g (.userAlloc 0 req off, idx) = slotSep g (.userAlloc allocId req off, idx) := rfl
  have hgo := step_ib_3c4_to_448 (onExit := onExit) (zeroInit := false)
    (R := ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      groupSepEnframeRestAt vg g idx ∗ F)
    hcode hsp0 hsp_bnd hf_3c4 hm_al hm_bnd hga_nz hlast hidx_le hsc_cases hoff255 hfit'
    (by omega) hva hx0_c hx1_c hx2_c hx4_c hx6_c hx20_c hx22_c hx23_c
  dsimp only [enframePayloadSep] at hgo
  refine Reaches.bupd_post (Reaches.conseq (by sep_perm) (fun retPc => ?_) hgo)
  refine pure_sepConj_elim_left fun hret => ?_
  subst hret
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  have hex0 :
      (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ ⌜rb'.x0 = p⌝ ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.userAlloc 0 req off, idx) ∗
        ptsToUninit p req ∗
        (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          groupSepEnframeRestAt vg g idx ∗ F)) ⊢
      ⌜rb'.x0 = p⌝ := by sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hr0 => ?_)
  have hg_set := groupSepAt_set_slot vg g hidx_len (.userAlloc allocId req off)
  refine Entails.trans ?_ (hpost rb' off hcs hr0 hoff255 hfit')
  rw [hsl_id, ← hg_set]; sep_frame

theorem mallocImpl_enframe_19c {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {idx req allocId : Nat}
    {hdr3 : Option (BitVec 8 × BitVec 16)}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hlast : g.lastIdx < 32)
    (hmp52 : g.mapPages < 2 ^ 52)
    (hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages))
    (hidx_le : idx ≤ g.lastIdx)
    (hidx_len : idx < g.slots.length)
    (hsl_free : g.slots[idx]'hidx_len = .free hdr3)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 idx)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 idx)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hpost : ∀ (rb' : MachineRegs) (off : Nat),
      let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set idx (.userAlloc allocId req off) }
      CalleeSavedPreserved rb0 rb' →
      rb'.x0 = p →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSep g' ∗
        ptsToUninit p req ∗ F) ⊢ |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSep g ∗ F)
      post := by
  simpa [groupSepAt_gib64] using
    mallocImpl_enframe_19c_at deps.toAtGib64.toCore hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hm_al hm_bnd
      hga_nz hlast hmp52 hsc_cases hidx_le hidx_len hsl_free hfit0 hrem_lt hva hx20 hx21 hx22 hx23
      hx24 (fun rb' off hcs hr0 hoff hfit' => by
        simpa [groupSepAt_gib64] using hpost rb' off hcs hr0 hoff hfit')

/-- Zero-preserving single-slot root-`mmap` specialization of `mallocImpl_enframe_19c_at`
    (`g.sc < 48 ∨ g.sc = Pure.MMAP_SC`, `g.lastIdx = 0`, `0 < g.mapPages`,
    `g.stride = g.mapPages * 4096 - 16`): covers both individual `mmap` (`sc = 63`) and trimmed
    single-slot root-`mmap` groups (`sc < 48`), keeping the freshly `mmap`-ed slot payload
    zero-filled (`ptsTo p .full (List.replicate req 0#8)`) instead of weakening it to
    `ptsToUninit`. -/
theorem mallocImpl_enframe_19c_zero_single_mmap_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {req allocId : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hsc_or : g.sc < 48 ∨ g.sc = Pure.MMAP_SC)
    (hlast0 : g.lastIdx = 0)
    (hmp_pos : 0 < g.mapPages)
    (hstr_mp : g.stride = g.mapPages * 4096 - 16)
    (hmp52 : g.mapPages < 2 ^ 52)
    (h0_len : 0 < g.slots.length)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 0)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 0)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hpost : ∀ (rb' : MachineRegs) (off : Nat),
      let p := g.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set 0 (.userAlloc allocId req off) }
      CalleeSavedPreserved rb0 rb' →
      rb'.x0 = p →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g' ∗
        ptsTo p .full (List.replicate req 0#8) ∗ F) ⊢ |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F)
      post := by
  have hlast : g.lastIdx < 32 := by omega
  have hsc_cases : g.sc < 48 ∨ (g.sc = Pure.MMAP_SC ∧ g.lastIdx = 0 ∧ 0 < g.mapPages) :=
    hsc_or.elim Or.inl (fun hsc63 => Or.inr ⟨hsc63, hlast0, hmp_pos⟩)
  have hsl0 : g.slotAddr 0 = g.groupAddr + 16#64 := by
    unfold Pure.GroupDesc.slotAddr; simp
  have hstr_sub4 : g.stride - 4 = g.mapPages * 4096 - 20 := by omega
  have huv : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hm1 : (g.lastIdx + 1) * g.stride = g.stride := by rw [hlast0]; simp
  have hga_bnd16 : g.groupAddr.toNat + 16 ≤ 2 ^ 64 := by omega
  have hhdr_bupd :
      ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ⊢
        |==> (ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
              ptsToUninit (g.slotAddr 0 - 3#64) 1 ∗
              ptsToUninit (g.slotAddr 0 - 2#64) 2) := by
    have h4 : ([0#8, 0#8] ++ leBytes16 0#16 : List (BitVec 8)) = List.replicate 4 0#8 := rfl
    have h12 : g.slotAddr 0 - 4#64 = g.groupAddr + 12#64 := by rw [hsl0]; bv_omega
    have h13 : g.slotAddr 0 - 3#64 = g.groupAddr + 13#64 := by rw [hsl0]; bv_omega
    have h14 : g.slotAddr 0 - 2#64 = g.groupAddr + 14#64 := by rw [hsl0]; bv_omega
    rw [h4, show (4 : Nat) = 1 + (1 + 2) from rfl,
      ptsTo_zero_split_enf (g.groupAddr + 12#64) 1 (1 + 2) (by bv_omega),
      show (g.groupAddr + 12#64) + BitVec.ofNat 64 1 = g.groupAddr + 13#64 by bv_omega,
      ptsTo_zero_split_enf (g.groupAddr + 13#64) 1 2 (by bv_omega),
      show (g.groupAddr + 13#64) + BitVec.ofNat 64 1 = g.groupAddr + 14#64 by bv_omega,
      h12, h13, h14]
    exact enf_bupd_sep_right
      (enf_bupd_sep_both (ptsTo_zero_to_uninit_enf _ 1) (ptsTo_zero_to_uninit_enf _ 2))
  refine Reaches.bupd_left
    (Entails.trans (Q := ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗ _)
      (by sep_perm)
      (Entails.trans (Entails.trans (sepConj_mono_left _ hhdr_bupd) (bupd_frame_r _ _))
        (bupd_mono (by sep_perm)))) ?_
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
        ptsToUninit (g.slotAddr 0 - 3#64) 1 ∗
        ptsToUninit (g.slotAddr 0 - 2#64) 2 ∗
        ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F))
    (by sep_perm) ?_
  refine step_unlock_stride_19c_to_344_at deps hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hx24 hx22
    hm_al hm_bnd hlast hmp52 hsc_cases ?_
  intro rb_344 hf_344 _ hx20_344 hx21_344 hx22_344 hx23_344 hx4_344
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb_344 ∗ ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsTo (g.slotAddr 0 - 4#64) .full [0#8] ∗
      ptsToUninit (g.slotAddr 0 - 3#64) 1 ∗
      ptsToUninit (g.slotAddr 0 - 2#64) 2 ∗
      (mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F))
    (by sep_perm) ?_
  refine step_cycling_344_to_3c4_hdr_at deps hcode hf_344 hm_al hm_bnd hga_nz hlast (by omega)
    hfit0 hva hx4_344 (hx20_344.trans hx20) (hx21_344.trans hx21) hx22_344 (hx23_344.trans hx23) ?_
  intro rb_3c4 off hf_3c4 hoff255 hfit' hx0_c hx1_c hx2_c hx4_c hx6_c hx20_c hx22_c hx23_c
  apply Reaches.dupl_pers
  let p := g.slotAddr 0 + BitVec.ofNat 64 (16 * off)
  let g' := { g with slots := g.slots.set 0 (.userAlloc allocId req off) }
  have hsl_id : slotSep g (.userAlloc 0 req off, 0) = slotSep g (.userAlloc allocId req off, 0) := rfl
  have hgo := step_ib_3c4_to_448 (onExit := onExit) (zeroInit := true)
    (R := ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      groupSepEnframeRestAt vg g 0 ∗ F)
    hcode hsp0 hsp_bnd hf_3c4 hm_al hm_bnd hga_nz hlast (by omega) hsc_cases hoff255 hfit'
    (by omega) hva hx0_c hx1_c hx2_c hx4_c hx6_c hx20_c hx22_c hx23_c
  dsimp only [enframePayloadSep] at hgo
  rw [hstr_sub4] at hgo
  refine Reaches.bupd_post (Reaches.conseq (by rw [← hsl0]; sep_perm) (fun retPc => ?_) hgo)
  refine pure_sepConj_elim_left fun hret => ?_
  subst hret
  refine sepExists_elim fun rb' => ?_
  refine pure_sepConj_elim_left fun hcs => ?_
  have hex0 :
      (regsOwn rb' ∗ StackBelow rb0.sp stackNeed ∗ ⌜rb'.x0 = p⌝ ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        slotSep g (.userAlloc 0 req off, 0) ∗
        ptsTo p .full (List.replicate req 0#8) ∗
        (ctx ∗ ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
          groupSepEnframeRestAt vg g 0 ∗ F)) ⊢
      ⌜rb'.x0 = p⌝ := by sep_frame
  refine Entails.trans (assert_pure_left hex0) (pure_sepConj_elim_left fun hr0 => ?_)
  have hg_set := groupSepAt_set_slot vg g h0_len (.userAlloc allocId req off)
  refine Entails.trans ?_ (hpost rb' off hcs hr0 hoff255 hfit')
  rw [hsl_id, ← hg_set]; sep_frame

/-- Zero-preserving `sc = 63` specialization of `mallocImpl_enframe_19c_at` (`g.sc = Pure.MMAP_SC`,
    `g.lastIdx = 0`, `0 < g.mapPages`): keeps the freshly `mmap`-ed slot payload zero-filled
    (`ptsTo p .full (List.replicate req 0#8)`) instead of weakening it to `ptsToUninit`. -/
theorem mallocImpl_enframe_19c_zero_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {req allocId : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hsc63 : g.sc = Pure.MMAP_SC)
    (hlast0 : g.lastIdx = 0)
    (hmp_pos : 0 < g.mapPages)
    (hmp52 : g.mapPages < 2 ^ 52)
    (h0_len : 0 < g.slots.length)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 0)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 0)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hpost : ∀ (rb' : MachineRegs) (off : Nat),
      let p := g.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set 0 (.userAlloc allocId req off) }
      CalleeSavedPreserved rb0 rb' →
      rb'.x0 = p →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSepAt vg g' ∗
        ptsTo p .full (List.replicate req 0#8) ∗ F) ⊢ |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRestAt vg g 0 ∗ F)
      post :=
  mallocImpl_enframe_19c_zero_single_mmap_at deps hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf
    hm_al hm_bnd hga_nz (Or.inr hsc63) hlast0 hmp_pos
    (by unfold Pure.GroupDesc.stride Pure.groupStride; rw [hsc63]; simp [Pure.MMAP_SC])
    hmp52 h0_len hfit0 hrem_lt hva hx20 hx21 hx22 hx23 hx24 hpost

/-- `.gib64` specialization of `mallocImpl_enframe_19c_zero_at`. -/
theorem mallocImpl_enframe_19c_zero {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    {rb0 rb : MachineRegs} {stackNeed : Nat}
    {g : Pure.GroupDesc} {req allocId : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hdeps : ctx ⊢ deps.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 80 ≤ stackNeed ∧ stackNeed ≤ rb0.sp.toNat)
    (hf : MallocImplFrame rb0 rb)
    (hm_al : g.metaAddr.toNat % 8 = 0)
    (hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hga_nz : g.groupAddr ≠ 0#64)
    (hsc63 : g.sc = Pure.MMAP_SC)
    (hlast0 : g.lastIdx = 0)
    (hmp_pos : 0 < g.mapPages)
    (hmp52 : g.mapPages < 2 ^ 52)
    (h0_len : 0 < g.slots.length)
    (hfit0 : req + 4 ≤ g.stride)
    (hrem_lt : (g.stride - 4) - req < 2 ^ 31)
    (hva : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride ≤ USER_VA_LIMIT)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx21 : rb.x21 = BitVec.ofNat 64 0)
    (hx22 : rb.x22 = g.metaAddr)
    (hx23 : rb.x23 = BitVec.ofNat 64 0)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hpost : ∀ (rb' : MachineRegs) (off : Nat),
      let p := g.slotAddr 0 + BitVec.ofNat 64 (16 * off)
      let g' := { g with slots := g.slots.set 0 (.userAlloc allocId req off) }
      CalleeSavedPreserved rb0 rb' →
      rb'.x0 = p →
      off ≤ 255 →
      16 * off + req + 4 ≤ g.stride →
      (ctx ∗ regsOwn rb' ∗
        StackBelow rb0.sp stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        groupSep g' ∗
        ptsTo p .full (List.replicate req 0#8) ∗ F) ⊢ |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x19c#64)
      (ctx ∗ regsOwn rb ∗
        mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
        ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        ptsTo (g.groupAddr + 12#64) .full ([0#8, 0#8] ++ leBytes16 0#16) ∗
        ptsTo (g.groupAddr + 16#64) .full (List.replicate (g.mapPages * 4096 - 20) 0#8) ∗
        groupSepEnframeRest g 0 ∗ F)
      post := by
  simpa [groupSepAt_gib64, groupSepEnframeRestAt_gib64] using
    mallocImpl_enframe_19c_zero_at deps.toAtGib64.toCore hpl hcode hsc_ro hdeps hsp0 hsp_bnd hf hm_al
      hm_bnd hga_nz hsc63 hlast0 hmp_pos hmp52 h0_len hfit0 hrem_lt hva hx20 hx21 hx22 hx23 hx24
      (fun rb' off hcs hr0 hoff hfit' => by
        simpa [groupSepAt_gib64] using hpost rb' off hcs hr0 hoff hfit')

end VerifiedLibraries.Mallocng
end
