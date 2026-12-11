/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.ReallocInPlaceB

/-! # `__libc_realloc` `size_to_class` Dispatch & In-Place Resize (`ReallocInPlace`) -/

@[expose] public section
set_option autoImplicit false
namespace VerifiedLibraries.Mallocng
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-- Steps `+0x1d0 .. +0x25c` (`size_to_class(newReq)` + `cmp w6, w2; b.le 0x2cc`), handling
    both the in-place `g.sc ≤ newSc + 1` branch (`+0x2cc`, implying `g.sc < 48`) and the
    shrink-by-more-than-1 / `MMAP_SC` fallback branch (`+0x260`). -/
theorem step_realloc_sizeToClass_1d0_to_25c {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (hpl : MallocngPlacement pl) {rb0 rb : MachineRegs} {sc newReq : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hreq_lo : 1 ≤ newReq) (hreq_hi : newReq ≤ 131051)
    (hsc_cases : sc < 48 ∨ sc = Pure.MMAP_SC)
    (hf : ReallocFrame rb0 rb)
    (hx6 : rb.x6 = BitVec.ofNat 64 sc) (hx21 : rb.x21 = BitVec.ofNat 64 newReq)
    (hcont_2cc : ∀ rb' : MachineRegs,
      sc < 48 → ReallocFrame rb0 rb' →
      rb'.x3 = rb.x3 → rb'.x4 = rb.x4 → rb'.x5 = rb.x5 →
      rb'.x19 = rb.x19 → rb'.x21 = BitVec.ofNat 64 newReq → rb'.x22 = rb.x22 →
      rb'.x23 = rb.x23 → rb'.x24 = rb.x24 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64) (ctx ∗ regsOwn rb' ∗ F) post)
    (hcont_260 : ∀ rb' : MachineRegs,
      ReallocFrame rb0 rb' →
      rb'.x19 = rb.x19 → rb'.x21 = BitVec.ofNat 64 newReq → rb'.x23 = rb.x23 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x260#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x1d0#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hth : newReq < Pure.MMAP_THRESHOLD := by change newReq < 131052; omega
  let q := (newReq + 3) / 16
  have hq_hi : q < 8191 := by omega
  let newSc := Pure.sizeToClass newReq
  have hnewSc_lt48 : newSc < 48 := Pure.sizeToClass_lt_48 hth
  -- Join point `+0x258 .. +0x25c` once `w2 = newSc + 1`:
  have hjoin_258 : ∀ rb1 : MachineRegs,
      ReallocFrame rb0 rb1 →
      rb1.x2 = BitVec.ofNat 64 (newSc + 1) →
      rb1.x3 = rb.x3 → rb1.x4 = rb.x4 → rb1.x5 = rb.x5 → rb1.x6 = BitVec.ofNat 64 sc →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = BitVec.ofNat 64 newReq →
      rb1.x22 = rb.x22 → rb1.x23 = rb.x23 → rb1.x24 = rb.x24 →
      Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x258#64) (ctx ∗ regsOwn rb1 ∗ F) post := by
    intro rb1 hf1 hx2_1 hx3_1 hx4_1 hx5_1 hx6_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1 hx24_1
    have hsc_le63 : sc ≤ 63 := by
      rcases hsc_cases with h | h
      · omega
      · have : Pure.MMAP_SC = 63 := rfl; omega
    have hregs1 : regsOwn rb1 = regsOwn {
        rb1 with
        x2 := BitVec.ofNat 64 (newSc + 1),
        x6 := BitVec.ofNat 64 sc } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb1, hx2_1, hx6_1]
    rw [hregs1]; sym_step
    sym_branch hble
    · -- `b.le 0x2cc` taken (`sc ≤ newSc + 1` -> `sc < 48`):
      have hsc_lt48 : sc < 48 := by
        rcases hsc_cases with h | h
        · exact h
        · exfalso; change sc = 63 at h; subst h
          have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 63))
              (BitVec.truncate 32 (BitVec.ofNat 64 (newSc + 1))) = true := by simpa using hble
          rw [BitVec.sle_eq_decide, decide_eq_true_iff] at hsle
          have h1 : (BitVec.truncate 32 (BitVec.ofNat 64 63)).toInt = 63 := rfl
          have h2 : (BitVec.truncate 32 (BitVec.ofNat 64 (newSc + 1))).toInt = ((newSc + 1 : Nat) : Int) := by
            have htr : BitVec.truncate 32 (BitVec.ofNat 64 (newSc + 1)) = BitVec.ofNat 32 (newSc + 1) := by
              apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
            rw [htr, BitVec.toInt_eq_toNat_cond]
            simp [Nat.mod_eq_of_lt (by omega : newSc + 1 < 2 ^ 32), show 2 * (newSc + 1) < 2 ^ 32 by omega]
          rw [h1, h2] at hsle; dsimp only [newSc] at hnewSc_lt48 hsle; omega
      refine reaches_bind_regs_realloc fun rb' hrb' => ?_
      have hf' : ReallocFrame rb0 rb' :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb']; exact hf1.sp_eq)
          (by rw [hrb']; exact hf1.x27_eq) (by rw [hrb']; exact hf1.x28_eq) (by rw [hrb'])
      exact hcont_2cc rb' hsc_lt48 hf' (by rw [hrb', hx3_1]) (by rw [hrb', hx4_1])
        (by rw [hrb', hx5_1]) (by rw [hrb', hx19_1]) (by rw [hrb', hx21_1])
        (by rw [hrb', hx22_1]) (by rw [hrb', hx23_1]) (by rw [hrb', hx24_1])
    · -- `b.le 0x2cc` not taken -> `+0x260`:
      refine reaches_bind_regs_realloc fun rb' hrb' => ?_
      have hf' : ReallocFrame rb0 rb' :=
        ReallocFrame.of_simd_eq hf1 (by rw [hrb']; exact hf1.sp_eq)
          (by rw [hrb']; exact hf1.x27_eq) (by rw [hrb']; exact hf1.x28_eq) (by rw [hrb'])
      exact hcont_260 rb' hf' (by rw [hrb', hx19_1]) (by rw [hrb', hx21_1]) (by rw [hrb', hx23_1])
  have hlsr_q : (BitVec.ofNat 64 newReq + 3#64) >>> 4 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hregs0 : regsOwn rb = regsOwn { rb with x6 := BitVec.ofNat 64 sc, x21 := BitVec.ofNat 64 newReq } := by
    congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx6, hx21]
  rw [hregs0]; sym_steps 4; rw [hlsr_q]
  sym_branch hls
  · -- `q ≤ 9`:
    have hq_le9 : q ≤ 9 := by
      have htn := BitVec.le_def.mp (show BitVec.ofNat 64 newReq + 3#64 ≤ 159#64 by simpa using hls)
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)] at htn; omega
    have hsc_eq : newSc = q := by
      dsimp only [newSc]; unfold Pure.sizeToClass Pure.sizeToClassFromQ; simp [q, hq_le9]
    refine reaches_bind_regs_realloc fun rb1 hrb1 => ?_
    have hf1 : ReallocFrame rb0 rb1 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb1]; exact hf.sp_eq)
        (by rw [hrb1]; exact hf.x27_eq) (by rw [hrb1]; exact hf.x28_eq) (by rw [hrb1])
    have hx2_q1 : rb1.x2 = BitVec.ofNat 64 (newSc + 1) := by
      rw [hrb1, hsc_eq]; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    exact hjoin_258 rb1 hf1 hx2_q1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
      (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
  · -- `9 < q < 8191`:
    have hq_gt9 : 9 < q := by
      have hgt : ¬(BitVec.ofNat 64 newReq + 3#64 ≤ 159#64) := by simpa using hls
      have htn : ¬((BitVec.ofNat 64 newReq + 3#64).toNat ≤ 159) := fun h => hgt (BitVec.le_def.mpr h)
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : newReq + 3 < 2 ^ 64)] at htn; omega
    have ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hq_gt9 hq_hi
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = debIdx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD debIdx 0#8 = bDeb at hk_lo hk_hi hb3_lt
    generalize hk_eq : bDeb.toNat = k at hk_lo hk_hi hb3_lt
    generalize hbase_eq : (k - 1) * 4 = base at hb3_lt
    generalize hcur_raw : (if Pure.sizeClassUnits (base + 1) < q + 1 then base + 2 else base) = cur
    have hcur_lt : cur < 48 := by rw [← hcur_raw]; split <;> omega
    generalize hu1_eq : BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)) = u1
    generalize huCur_eq : BitVec.ofNat 16 (Pure.sizeClassUnits cur) = uCur
    have hu1_tn : u1.toNat = Pure.sizeClassUnits (base + 1) := by
      have := (Pure.sizeClassStride_bounds (show base + 1 < 48 by omega)).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← hu1_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits (base + 1) < 65536)]
    have huCur_tn : uCur.toNat = Pure.sizeClassUnits cur := by
      have := (Pure.sizeClassStride_bounds hcur_lt).2
      unfold Pure.sizeClassStride Pure.UNIT at this
      rw [← huCur_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits cur < 65536)]
    have hsc_eq : newSc = if uCur.toNat < q + 1 then cur + 1 else cur := by
      change Pure.sizeToClassFromQ q = _; unfold Pure.sizeToClassFromQ
      simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have hcur_eq : cur = if u1.toNat < q + 1 then base + 2 else base := by rw [← hcur_raw, hu1_tn]
    have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb := by
      rw [← hbDeb_eq]; exact Entails.trans hdeb (roData_debruijn5048_u8 hidx_lt)
    have hro1 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hu1_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 (by omega))
    have hro2 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← huCur_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hcur_lt)
    refine reaches_bind_regs_realloc fun rb_1e4 hrb_1e4 => ?_
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1e4 ∗
        ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb ∗ F)
      (Entails.trans (sepConj_mono_left _ hro0) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1e4 ∗
        ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ F)
      (Entails.trans (sepConj_mono_left _ hro1) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_1e4 ∗
        ptsToU8 (pl.atomAddr debruijn32_5048AtomId + BitVec.ofNat 64 debIdx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F)
      (Entails.trans (sepConj_mono_left _ hro2) (Entails.of_eq (by ac_rfl))) ?_)
    have hf_1e4 : ReallocFrame rb0 rb_1e4 :=
      ReallocFrame.of_simd_eq hf (by rw [hrb_1e4]; exact hf.sp_eq)
        (by rw [hrb_1e4]; exact hf.x27_eq) (by rw [hrb_1e4]; exact hf.x28_eq) (by rw [hrb_1e4])
    exact step_realloc_sizeToClass_large_1e4 hpl hcode hq_hi hidx_lt hidx_eq hk_eq hk_lo hk_hi
      hbase_eq.symm hcur_eq hf_1e4
      (by rw [hrb_1e4])
      fun rb' hf' hx2' hx3' hx4' hx5' hx6' hx19' hx20' hx21' hx22' hx23' hx24' =>
        hjoin_258 rb' hf' (by rw [hx2', ← hsc_eq])
          (by rw [hx3', hrb_1e4]) (by rw [hx4', hrb_1e4]) (by rw [hx5', hrb_1e4])
          (by rw [hx6', hrb_1e4]) (by rw [hx19', hrb_1e4]) (by rw [hx20', hrb_1e4])
          (by rw [hx21', hrb_1e4]) (by rw [hx22', hrb_1e4]) (by rw [hx23', hrb_1e4])
          (by rw [hx24', hrb_1e4])


/-- Steps `+0x2cc .. +0x320 -> +0x294`: updates the IB suffix/footer and `[ptr - 3]` header in place,
    advances ghost allocation table & `MallocngStateInv` via `Pure.inPlaceResize_inv`, and exits
    through `step_realloc_epilogue_294_gen`, parameterized by `vg : VaGranularity`. -/
theorem step_realloc_inplace_2cc_p_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hP_next : P (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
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
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
      (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := inv_groups_wf hinv g hg_mem
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 := Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hstr_lt : g.stride < 2 ^ 31 := hinv.stride_lt_2pow31 g hg_mem hsc48
  let maxReq := (g.stride - 4) - 16 * off
  let newRemSlack := maxReq - newReq
  have hfit_old := hsf.fit_stride
  have hfit_max_g : newReq ≤ (g.stride - 4) - 16 * off := hfit_max
  have hnewRem_eq : newRemSlack = (g.stride - 4) - (16 * off + newReq) := by
    dsimp only [newRemSlack, maxReq]; omega
  have hmax_lt : maxReq < 2 ^ 31 := by dsimp only [maxReq]; omega
  have hnewRem_lt : newRemSlack < 2 ^ 31 := by dsimp only [newRemSlack]; omega
  let slotEnd := g.slotEndAddr idx
  let pEndOld := ptr + BitVec.ofNat 64 oldReq
  let pEndNew := ptr + BitVec.ofNat 64 newReq
  have hva_lim_eq : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
  have hva_end : g.groupAddr.toNat + 12 + (g.lastIdx + 1) * g.stride + 1 ≤ USER_VA_LIMIT := by
    rw [← hva_lim_eq]; exact hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hcnt_pos : idx + 1 ≤ g.lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le : (idx + 1) * g.stride ≤ (g.lastIdx + 1) * g.stride := Nat.mul_le_mul_right _ hcnt_pos
  have hsucc_str : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hidx_mul_le : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
    rw [← hsucc_str]; exact hmul_le
  have hva_lim : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hslot_eq : g.slotAddr idx = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride) := rfl
  have hslotEnd_g : slotEnd = g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride) := rfl
  have hslotEnd_tn : slotEnd.toNat = g.groupAddr.toNat + 12 + (idx + 1) * g.stride := by
    rw [hslotEnd_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 12 + (idx + 1) * g.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (12 + (idx + 1) * g.stride) < 2 ^ 64)]; omega
  have hptr_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride + 16 * off) := by
    change ptr = st.groups[gPos].groupAddr + BitVec.ofNat 64 (16 + idx * st.groups[gPos].stride + 16 * off)
    rw [hptr]; dsimp only [Pure.GroupDesc.slotAddr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + 16 + idx * g.stride + 16 * off := by
    rw [hptr_g, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]; omega
  have hpEndOld_add : pEndOld + BitVec.ofNat 64 remSlack = slotEnd := by
    dsimp only [pEndOld]
    rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; dsimp only [remSlack]; omega
  have hpEndNew_eq_sub : slotEnd - BitVec.ofNat 64 newRemSlack = pEndNew := by
    have hadd : pEndNew + BitVec.ofNat 64 newRemSlack = slotEnd := by
      dsimp only [pEndNew]
      rw [hptr_g, hslotEnd_g, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    rw [← hadd, BitVec.add_sub_cancel]
  -- Collapse `activeSlotSuffixSep pEndOld slotEnd remSlack` and re-split into `(newReq - bs.length)` + `newRemSlack`:
  have hrem_collapse := activeSlotSuffixSep_to_uninit pEndOld slotEnd (by dsimp only [remSlack]; omega) hpEndOld_add
  have huninit_resplit :
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        ptsToUninit pEndOld remSlack) =
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
        ptsToUninit pEndNew newRemSlack) := by
    have ha1 : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (oldReq - bs.length) = pEndOld := by
      dsimp only [pEndOld]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (oldReq - bs.length) = oldReq by omega]
    have ha2 : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 (newReq - bs.length) = pEndNew := by
      dsimp only [pEndNew]; rw [BitVec.add_assoc, ← BitVec.ofNat_add, show bs.length + (newReq - bs.length) = newReq by omega]
    have hlen_eq : (oldReq - bs.length) + remSlack = (newReq - bs.length) + newRemSlack := by
      dsimp only [remSlack]; omega
    rw [← ha1, ← ptsToUninit_add (by dsimp only [remSlack]; omega), hlen_eq, ptsToUninit_add (by omega), ha2]
  -- Update ghost allocation table upfront via `ghostNatMap_update`:
  let st' := Pure.inPlaceResizeState st gPos idx allocId newReq off
  let newInfo : Pure.BlockInfo := {
    ptr := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
    reqSize := newReq
    groupId := g.groupId
    slotIdx := idx
    offUnits := off
    sc := g.sc
    mapPages := g.mapPages
  }
  have ⟨hinv', htbl', hma_len', hphys_sum'⟩ :=
    Pure.inPlaceResize_inv (newReq := newReq) hinv hgPos hidx hsl hsc48
      (by change newReq < 131052; omega) (by dsimp only [g] at *; omega)
  have hghost_upd :
      (ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ⊢
        |==> (ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) := by
    rw [htbl']; exact ghostNatMap_update (γ := γ) (Pure.encodeBlockInfo info) (Pure.encodeBlockInfo newInfo)
  let InvTail : SepProp :=
    reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    ptsToU8 (ptr - 4#64) .full 0#8 ∗
    ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) ∗
    activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
    groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
    sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
    sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
    physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)
  let RestInv : SepProp :=
    ghostNatMapAuth γ st'.allocTable ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗ InvTail
  -- Apply `|==>` update to prepare `ptsToU8 (ptr - 3#64)` + `ptsToUninit pEndNew newRemSlack`:
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      ptsToUninit pEndNew newRemSlack ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv) ?_ ?_
  · rw [ibHeaderBytes_split_b3]
    have hboth :
        ((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack) ⊢
        |==> ((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) :=
      Entails.trans (sepConj_mono hghost_upd hrem_collapse) (bupd_sepConj _ _)
    let FrameBupd : SepProp :=
      ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ InvTail
    have hpre_reord :
        (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗ ptsTo ptr .full bs ∗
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
          (ptsToU8 (ptr - 4#64) .full 0#8 ∗
            ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
            ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16))) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack ∗
          groupMetaOnlySep g ∗ groupHdrOnlySep g ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos) ∗
          physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra)) ⊢
        (((ghostNatMapAuth γ st.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) ∗
          activeSlotSuffixSep pEndOld slotEnd remSlack) ∗ FrameBupd) := by
      dsimp only [FrameBupd, InvTail]; sep_frame
    refine Entails.trans hpre_reord ?_
    refine Entails.trans (Entails.trans (sepConj_mono_left FrameBupd hboth) (bupd_frame_r _ FrameBupd)) (bupd_mono ?_)
    dsimp only [FrameBupd, RestInv]
    have hpost_reord :
        (((ghostNatMapAuth γ st'.allocTable ∗ ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo)) ∗
          ptsToUninit pEndOld remSlack) ∗
          ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗ InvTail) ⊢
        ((ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          ptsToUninit pEndOld remSlack) ∗
          (ctx ∗ regsOwn rb ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
            ghostNatMapAuth γ st'.allocTable ∗
            ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo newInfo) ∗ InvTail)) := by sep_frame
    refine Entails.trans hpost_reord ?_
    rw [huninit_resplit]; sep_frame
  · -- Shared join at `+0x2fc` via `step_realloc_inplace_commit_2fc_p_at`:
    have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
      have : 16 ≤ ptr.toNat := by omega
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]
      omega
    have hptr_va : ptr.toNat + newReq ≤ USER_VA_LIMIT := by omega
    have hjoin_2fc : ∀ rb2 : MachineRegs,
        ReallocFrame rb0 rb2 →
        BitVec.truncate 8 rb2.x4 = Pure.ibHdrByte idx newRemSlack →
        rb2.x19 = ptr →
        Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2fc#64)
          (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
            activeSlotSuffixSep pEndNew slotEnd newRemSlack ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv)
          (reallocGrowGenRetPost (MallocngHeapPAt vg P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
      intro rb2 hf2 hw4 hx19_2
      have hw4' : BitVec.truncate 8 rb2.x4 =
          Pure.ibHdrByte idx (((st.groups[gPos]'hgPos).stride - 4) - (16 * off + newReq)) := by
        rw [hw4, hnewRem_eq]
      refine Reaches.mono_pre
        (by dsimp only [RestInv, InvTail, pEndNew, slotEnd]; rw [hnewRem_eq]; exact Entails.rfl)
        (step_realloc_inplace_commit_2fc_p_at
          (vg := vg) (onExit := onExit) (P := P) (γ := γ) (slotsAvail := slotsAvail) (slotsExtra := slotsExtra)
          (retiredIds := retiredIds) (remSlack := remSlack) (bs := bs)
          hcode hsp0 hsp_bound hinv hcap hP_next hgPos hidx hsl hsc48
          hptr hptr_nz hptr_al hptr_va hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail
          hf2 hw4' hx19_2)
    -- Now step `+0x2cc .. +0x2fc` across `newRemSlack`:
    have hsub_w21 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) - BitVec.truncate 32 (BitVec.ofNat 64 newReq)) =
        BitVec.ofNat 64 newRemSlack := by
      apply BitVec.eq_of_toNat_eq
      have ht1 : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) = BitVec.ofNat 32 maxReq := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      have ht2 : BitVec.truncate 32 (BitVec.ofNat 64 newReq) = BitVec.ofNat 32 newReq := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      dsimp only [BitVec.zeroExtend]
      rw [ht1, ht2, BitVec.toNat_setWidth,
        BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp [Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32)]; omega))]
      simp [newRemSlack, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : maxReq - newReq < 2 ^ 64)]
    have hregs0 : regsOwn rb = regsOwn {
        rb with
        x3 := BitVec.ofNat 64 maxReq,
        x4 := BitVec.ofNat 64 idx, x5 := slotEnd, x19 := ptr, x21 := BitVec.ofNat 64 newReq } := by
      congr 1; rw [AtomSep.MachineRegs.eta_eq rb, hx3, hx4, hx5, hx19, hx21]
    rw [hregs0]; sym_step; rw [hsub_w21]
    sym_branch hbeq0
    · -- `newRemSlack = 0` (`b.eq 0x2fc` taken):
      have hnr0 : newRemSlack = 0 := by
        have hb : BitVec.truncate 32 (BitVec.ofNat 64 maxReq) = BitVec.truncate 32 (BitVec.ofNat 64 newReq) :=
          beq_iff_eq.mp (by simpa using hbeq0)
        have := congrArg BitVec.toNat hb
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : maxReq < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 32)] at this
        omega
      refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
      have hf2 : ReallocFrame rb0 rb2 :=
        ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
          (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
      have hsuf0 : ptsToUninit pEndNew newRemSlack = activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
        rw [hnr0]; unfold activeSlotSuffixSep; simp
      rw [hsuf0]
      exact hjoin_2fc rb2 hf2 (by rw [hrb2, hnr0]; exact ibHdrByte_zero_tr8 hidx_lt32) (by rw [hrb2])
    · -- `1 ≤ newRemSlack` (`b.eq 0x2fc` not taken):
      have hnr_pos : 1 ≤ newRemSlack := by
        exact Classical.byContradiction fun h0 => by
          have heq : maxReq = newReq := by omega
          have htrue : (BitVec.truncate 32 (BitVec.ofNat 64 maxReq) ==
              BitVec.truncate 32 (BitVec.ofNat 64 newReq)) = true := by simp [heq]
          rw [htrue] at hbeq0; exact Bool.noConfusion hbeq0
      have htr_nr : BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack) = BitVec.ofNat 32 newRemSlack := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      have haddr_strb : slotEnd +
          BitVec.signExtend 64 (BitVec.truncate 32 0#64 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) = pEndNew := by
        change slotEnd + ((0#32 - BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)).signExtend 64) = pEndNew
        rw [htr_nr, neg32_sxtw_add hnr_pos hnewRem_lt, hpEndNew_eq_sub]
      have hpEndNew_bnd1 : pEndNew.toNat + 1 ≤ 2 ^ 64 := by
        have : pEndNew.toNat = ptr.toNat + newReq := by
          dsimp only [pEndNew]
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : newReq < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : ptr.toNat + newReq < 2 ^ 64)]
        omega
      by_cases hnr4 : newRemSlack ≤ 4
      · -- `1 ≤ newRemSlack ≤ 4` (`0x2d4..0x2e0 -> 0x310..0x320 -> 0x2fc`):
        have hu_split : ptsToUninit pEndNew newRemSlack =
            (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) := by
          conv => lhs; rw [show newRemSlack = 1 + (newRemSlack - 1) by omega]
          rw [ptsToUninit_add (by omega)]
        rw [hu_split]
        sym_steps 2
        rw [← haddr_strb]; sym_step; rw [haddr_strb]
        sym_branch hble4
        · -- `b.le 0x310` taken:
          sym_steps 5
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hsuf_eq : (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 1)) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep
            simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), hnr4]
          have hw4_eq : BitVec.truncate 8 rb2.x4 = Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only
            rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_le4_tr8 hidx_lt32 hnr_pos hnr4
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          dsimp only [ptsToU8]; rw [← hsuf_eq]; sep_frame
        · -- `b.le 0x310` not taken — impossible since `newRemSlack ≤ 4`:
          exfalso
          have hstrue : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = true := by
            change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = true
            rw [htr_nr, BitVec.sle_eq_decide, decide_eq_true_iff]
            have : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
              rw [BitVec.toInt_eq_toNat_cond]
              simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32), show 2 * newRemSlack < 2 ^ 32 by omega]
            rw [this]; change (((newRemSlack : Nat) : Int) ≤ 4); omega
          rw [hstrue] at hble4; exact Bool.noConfusion hble4
      · -- `5 ≤ newRemSlack` (`0x2d4..0x2f8 -> 0x2fc`):
        have hnr5_ge : 5 ≤ newRemSlack := by omega
        have hmul_mod4 : ((idx + 1) * g.stride) % 4 = 0 := by
          rw [Nat.mul_mod, show g.stride % 4 = 0 by have := hsf.stride_mod16; omega, Nat.mul_zero]
        have hse_al4 : (slotEnd - 4#64).toNat % 4 = 0 := by
          have : 12 ≤ slotEnd.toNat := by omega
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)),
            BitVec.toNat_ofNat, hslotEnd_tn]
          omega
        have hse_bnd4 : (slotEnd - 4#64).toNat + 4 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]
          omega
        have hse_bnd5 : (slotEnd - 5#64).toNat + 1 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 5 ≤ slotEnd.toNat; omega)), BitVec.toNat_ofNat]
          omega
        have hnot_sle4 : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) (BitVec.truncate 32 4#64) = false := by
          change BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 newRemSlack)) 4#32 = false
          rw [htr_nr, BitVec.sle_eq_decide, decide_eq_false_iff_not]
          have : (BitVec.ofNat 32 newRemSlack).toInt = ((newRemSlack : Nat) : Int) := by
            rw [BitVec.toInt_eq_toNat_cond]
            simp [Nat.mod_eq_of_lt (by omega : newRemSlack < 2 ^ 32), show 2 * newRemSlack < 2 ^ 32 by omega]
          rw [this]; change ¬(((newRemSlack : Nat) : Int) ≤ 4); omega
        have hsplit5_join : ∀ v : BitVec 32,
            (ptsTo (slotEnd - 5#64) .full [0#8] ∗ ptsTo (slotEnd - 4#64) .full (leBytes32 v)) =
            ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 v) := by
          intro v
          have hsub4 : slotEnd - 4#64 = (slotEnd - 5#64) + BitVec.ofNat 64 ([0#8] : List (BitVec 8)).length := by
            dsimp only [List.length]; exact (sub5_add1_eq_sub4 slotEnd).symm
          rw [hsub4]; exact (ptsTo_append (by simp)).symm
        by_cases hnr_eq5 : newRemSlack = 5
        · -- `newRemSlack = 5` (`pEndNew = slotEnd - 5#64`):
          have hp5 : pEndNew = slotEnd - 5#64 := by rw [← hpEndNew_eq_sub, hnr_eq5]
          have hu5 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit pEndNew 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            conv => lhs; rw [hp5, hnr_eq5, show (5 : Nat) = 1 + 4 from rfl]
            rw [ptsToUninit_add (by decide)]
            change (ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit ((slotEnd - 5#64) + 1#64) 4) = _
            rw [sub5_add1_eq_sub4 slotEnd, ← hp5]
          rw [hu5]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb, hp5]
          sym_branch _hble4
          sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hw4_eq : BitVec.truncate 8 rb2.x4 = Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only
            rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          have hsuf_eq : ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 5)) =
              activeSlotSuffixSep pEndNew slotEnd 5 := by
            unfold activeSlotSuffixSep; simp
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          rw [htr_nr, hnr_eq5]
          have hreord5 :
              (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
                (ptsTo (slotEnd - 5#64) .full [0#8] ∗
                  ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 5))) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv) ⊢
              ((ptsTo (slotEnd - 5#64) .full [0#8] ∗
                  ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 5))) ∗
               (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv)) := by
            dsimp only [ptsToU8, ptsToU32]; sep_frame
          refine Entails.trans ?_ (Entails.trans hreord5 ?_)
          · dsimp only [ptsToU8, ptsToU32]; sep_frame
          · rw [hsplit5_join, hsuf_eq]; sep_frame
        · -- `6 ≤ newRemSlack`:
          have hnr6 : 6 ≤ newRemSlack := by omega
          have hu6 : ptsToUninit pEndNew newRemSlack =
              (ptsToUninit pEndNew 1 ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
               ptsToUninit (slotEnd - 5#64) 1 ∗ ptsToUninit (slotEnd - 4#64) 4) := by
            have heq_len : newRemSlack = 1 + ((newRemSlack - 6) + (1 + 4)) := by omega
            conv => lhs; rw [heq_len]
            rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by decide)]
            have ha_s5 : (pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6) = slotEnd - 5#64 := by
              rw [← hpEndNew_eq_sub]; exact sub_add1_add_sub6_eq_sub5 hnr6
            change (ptsToUninit pEndNew 1 ∗ (ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
              (ptsToUninit ((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) 1 ∗
               ptsToUninit (((pEndNew + 1#64) + BitVec.ofNat 64 (newRemSlack - 6)) + 1#64) 4))) = _
            rw [ha_s5, sub5_add1_eq_sub4 slotEnd]
          rw [hu6]; sym_steps 2; rw [← haddr_strb]; sym_step; rw [haddr_strb]
          sym_branch _hble4
          sym_steps 6
          refine reaches_bind_regs_realloc fun rb2 hrb2 => ?_
          have hf2 : ReallocFrame rb0 rb2 :=
            ReallocFrame.of_simd_eq hf (by rw [hrb2]; exact hf.sp_eq)
              (by rw [hrb2]; exact hf.x27_eq) (by rw [hrb2]; exact hf.x28_eq) (by rw [hrb2])
          have hw4_eq : BitVec.truncate 8 rb2.x4 = Pure.ibHdrByte idx newRemSlack := by
            rw [hrb2]; dsimp only
            rw [ibHdrByte_and1f_w32 hidx_lt32]
            exact ibHdrByte_ge5_tr8 hidx_lt32 hnr5_ge
          have hsuf_eq :
              (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 newRemSlack))) =
              activeSlotSuffixSep pEndNew slotEnd newRemSlack := by
            unfold activeSlotSuffixSep
            simp [beq_false_of_ne (by omega : newRemSlack ≠ 0), show ¬(newRemSlack ≤ 4) by omega,
              beq_false_of_ne hnr_eq5]
          refine Reaches.mono_pre ?_ (hjoin_2fc rb2 hf2 hw4_eq (by rw [hrb2]))
          rw [htr_nr]
          have hreord6 :
              (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
                (ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                  ptsTo (slotEnd - 5#64) .full [0#8] ∗
                  ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 newRemSlack))) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv) ⊢
              ((ptsTo pEndNew .full [0#8] ∗ ptsToUninit (pEndNew + 1#64) (newRemSlack - 6) ∗
                (ptsTo (slotEnd - 5#64) .full [0#8] ∗
                  ptsTo (slotEnd - 4#64) .full (leBytes32 (BitVec.ofNat 32 newRemSlack)))) ∗
               (ctx ∗ regsOwn rb2 ∗ ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
                ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗ RestInv)) := by
            dsimp only [ptsToU8, ptsToU32]; sep_frame
          refine Entails.trans ?_ (Entails.trans hreord6 ?_)
          · dsimp only [ptsToU8, ptsToU32]; sep_frame
          · rw [hsplit5_join, hsuf_eq]; sep_frame

theorem step_realloc_inplace_2cc_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ maxHeapPhysInit vg)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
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
        physMem (physAvail + physExtra) ∗ vaSlotsAt vg (slotsAvail + slotsExtra))
      (reallocGrowRetPostAt vg γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  unfold reallocGrowRetPostAt
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact step_realloc_inplace_2cc_p_at hcode hsp0 hsp_bound hinv hcap
    trivial hgPos hidx hsl hsc48 hptr hptr_nz hptr_al
    hlen_bs hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf hx3 hx4 hx5 hx19 hx21

theorem step_realloc_inplace_2cc_p {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {P : HeapStatePred} {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hP_next : P (Pure.inPlaceResizeState st gPos idx allocId newReq off)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (physAvail - (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq) + physExtra)
      (slotsAvail - Pure.reallocSlotsCost newReq)
      (slotsAvail - (slotsAvail - Pure.reallocSlotsCost newReq) + slotsExtra))
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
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
        physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra))
      (reallocGrowGenRetPost (MallocngHeapP P γ pl) γ rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, MallocngHeapPAt_gib64] using
    step_realloc_inplace_2cc_p_at (vg := .gib64) hcode hsp0 hsp_bound hinv hcap
      hP_next hgPos hidx hsl hsc48 hptr hptr_nz hptr_al
      hlen_bs hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf hx3 hx4 hx5 hx19 hx21

theorem step_realloc_inplace_2cc {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {γ : GName} {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState} {physAvail slotsAvail physExtra slotsExtra : Nat}
    {retiredIds : List Nat}
    {gPos idx allocId oldReq newReq off : Nat}
    {ptr : BitVec 64} {bs : List (BitVec 8)} {info : Pure.BlockInfo}
    (hcode : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 4960 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId oldReq off)
    (hsc48 : (st.groups[gPos]'hgPos).sc < 48)
    (hptr : ptr = (st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off))
    (hptr_nz : ptr ≠ 0#64) (hptr_al : ptr.toNat % 16 = 0)
    (hlen_bs : bs.length ≤ oldReq) (hle_grow : oldReq ≤ newReq)
    (hfit_max : newReq ≤ ((st.groups[gPos]'hgPos).stride - 4) - 16 * off)
    (hnew_thr : newReq ≤ 131051)
    (hnewReq_rb0 : rb0.x1.toNat = newReq)
    (hphys_avail : Pure.reallocPhysCost newReq ≤ physAvail)
    (hf : ReallocFrame rb0 rb)
    (hx3 : rb.x3 = BitVec.ofNat 64 (((st.groups[gPos]'hgPos).stride - 4) - 16 * off))
    (hx4 : rb.x4 = BitVec.ofNat 64 idx)
    (hx5 : rb.x5 = (st.groups[gPos]'hgPos).slotEndAddr idx)
    (hx19 : rb.x19 = ptr) (hx21 : rb.x21 = BitVec.ofNat 64 newReq) :
    let sp' := rb0.sp - 0x50#64
    let g := st.groups[gPos]'hgPos
    let remSlack := (g.stride - 4) - (16 * off + oldReq)
    let offset16 := idx * (g.stride / 16) + off
    Reaches onExit (pl.atomAddr libc_reallocAtom.id + 0x2cc#64)
      (ctx ∗ regsOwn rb ∗ reallocStackFullSep rb0 sp' ∗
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
        physMem (physAvail + physExtra) ∗ vaSlots (slotsAvail + slotsExtra))
      (reallocGrowRetPost γ pl rb0 ptr bs oldReq physAvail slotsAvail) := by
  intro sp' g remSlack offset16
  simpa only [groupSepAt_gib64, vaSlotsAt_gib64, reallocGrowRetPostAt_gib64] using
    step_realloc_inplace_2cc_at (vg := .gib64) hcode hsp0 hsp_bound hinv hcap
      hgPos hidx hsl hsc48 hptr hptr_nz hptr_al
      hlen_bs hle_grow hfit_max hnew_thr hnewReq_rb0 hphys_avail hf hx3 hx4 hx5 hx19 hx21

end VerifiedLibraries.Mallocng

end
