/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewNestedBase

/-!
# Nested Carving Mid-Stage Helpers & Steppers (`AllocSlotNewNestedMid`)

Provides spatial slot helpers (`slotSep_free_to_uninit`, `nestedSlot_reassemble`,
`activeHeadMetaAddr_insertNested`), the child-slot canary initialization loop
(`step_child_slot_canaries_8a0`, `step_8a4_to_4a4`), and post-`bl` parent lookup / stride
steppers (`step_parent_lookup_6ec_to_77c`, `step_parent_stride_77c_to_7b8`) for `alloc_slot`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Slot Spatial & `activeHeadMetaAddr` Helpers -/

theorem reaches_bind_regs_nested {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := h rb rfl

theorem sctab_u16_align {pl : LinkPlacement} {pSc : Nat} (hpSc : pSc < 48)
    (hsc_bnd : (pl.atomAddr malloc_size_classesAtom.id).toNat % Nat.max malloc_size_classesAtom.align 1 = 0 ∧
      (pl.atomAddr malloc_size_classesAtom.id).toNat + malloc_size_classesAtom.size ≤ 2 ^ 48) :
    (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 pSc <<< 1)).toNat % 2 = 0 ∧
    (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 pSc <<< 1)).toNat + 2 ≤ 2 ^ 64 := by
  have hlsl1 : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) :=
    (by decide : ∀ s : Fin 48, BitVec.ofNat 64 s.val <<< 1 = BitVec.ofNat 64 (2 * s.val)) ⟨pSc, hpSc⟩
  have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  rw [hlsl1, ← hmsc_id]
  have hal : Nat.max malloc_size_classesAtom.align 1 % 2 = 0 := by decide
  have hsz : malloc_size_classesAtom.size = 96 := by decide
  have hpow48 : 2 ^ 48 < 2 ^ 64 := by decide
  rw [hsz] at hsc_bnd
  have hal2 : (pl.atomAddr malloc_size_classesAtom.id).toNat % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans (Nat.dvd_iff_mod_eq_zero.mpr hal) (Nat.dvd_iff_mod_eq_zero.mpr hsc_bnd.1))
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2 * pSc < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_size_classesAtom.id).toNat + 2 * pSc < 2 ^ 64)]
  exact ⟨by omega, by omega⟩

theorem slotSep_free_to_uninit (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) ⊢
      |==> (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗ ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
            ptsToUninit (g.slotAddr idx - 2#64) 2 ∗ ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
      (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
    rw [show (3 : Nat) = 1 + 2 from rfl, ptsToUninit_add (by decide)]
    change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
    rw [hsub2]
  cases hdr3 with
  | none => unfold slotSep; dsimp only; rw [hu3, sepConj_assoc]; exact bupd_intro _
  | some p =>
    rcases p with ⟨b3, off16⟩; unfold slotSep; dsimp only
    have happ := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
    change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗ _) ⊢ _
    rw [happ, sepConj_assoc]
    change (ptsTo _ .full [0#8] ∗ ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full _ ∗ _) ⊢ _
    rw [hsub3]
    have hbu : ptsTo (g.slotAddr idx - 3#64) .full ([b3] ++ leBytes16 off16) ⊢
        |==> ptsToUninit (g.slotAddr idx - 3#64) 3 := by
      have hl : ([b3] ++ leBytes16 off16).length = 3 := by simp [leBytes16]
      rw [← hl]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hbu) (bupd_frame_r _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_); rw [hu3]; sep_perm

theorem nestedSlot_reassemble (g : Pure.GroupDesc) (gid idx : Nat) :
    let slot := g.slotAddr idx
    (ptsTo (slot - 4#64) .full [0#8] ∗
     ptsTo (slot - 3#64) .full [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ∗
     ptsTo (slot - 2#64) .full (leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16))))) =
    slotSep g (.nestedGroup gid (g.stride - 4) 0, idx) := by
  let slot := g.slotAddr idx
  have hsub3 : (slot - 4#64) + 1#64 = slot - 3#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have hsub2 : (slot - 3#64) + 1#64 = slot - 2#64 := by simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  unfold slotSep nestedSlotPrefixSep activeSlotSuffixSep
  simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.sub_self, beq_self_eq_true, ↓reduceIte, sepConj_emp]
  have ha1 := ptsTo_append (addr := slot - 4#64) (dq := .full) (bs1 := [0#8])
    (bs2 := [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16))))
    (by simp [leBytes16])
  have ha2 := ptsTo_append (addr := slot - 3#64) (dq := .full)
    (bs1 := [(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8])
    (bs2 := leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16)))) (by simp [leBytes16])
  change _ = ptsTo (slot - 4#64) .full
    ([0#8] ++ ([(BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 (idx * (g.stride / 16)))))
  rw [ha1]; change _ = ptsTo (slot - 4#64) .full [0#8] ∗ ptsTo ((slot - 4#64) + 1#64) .full _
  rw [hsub3, ha2]; change _ = _ ∗ (ptsTo (slot - 3#64) .full _ ∗ ptsTo ((slot - 3#64) + 1#64) .full _)
  rw [hsub2]

private theorem find_set_eq_some_of_some (gs : List Pure.GroupDesc) (pos : Nat) (g' g0 : Pure.GroupDesc)
    (hpos : pos < gs.length) (hgid : g'.groupId = (gs[pos]'hpos).groupId)
    (hma : g'.metaAddr = (gs[pos]'hpos).metaAddr) (id : Nat)
    (hf : gs.find? (fun x => x.groupId == id) = some g0) :
    ∃ g1, (gs.set pos g').find? (fun x => x.groupId == id) = some g1 ∧ g1.metaAddr = g0.metaAddr := by
  induction gs generalizing pos with
  | nil => simp at hf
  | cons hd tl ih =>
    cases pos with
    | zero =>
      simp only [List.getElem_cons_zero] at hgid hma
      simp only [List.set_cons_zero, List.find?_cons, hgid] at hf ⊢
      cases h : hd.groupId == id <;> rw [h] at hf
      · exact ⟨g0, hf, rfl⟩
      · injection hf with heq; subst heq; exact ⟨g', rfl, hma⟩
    | succ p' =>
      simp only [List.set_cons_succ, List.find?_cons] at hf ⊢
      cases h : hd.groupId == id <;> rw [h] at hf
      · exact ih p' (Nat.lt_of_succ_lt_succ hpos) hgid hma hf
      · injection hf with heq; subst heq; exact ⟨hd, rfl, rfl⟩

theorem activeHeadMetaAddr_insertNested {st : Pure.MallocngState} {pPos sc : Nat}
    {pg' childG : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hpPos : pPos < st.groups.length)
    (hsc : sc < 48) (hpg_id : pg'.groupId = (st.groups[pPos]'hpPos).groupId)
    (hpg_ma : pg'.metaAddr = (st.groups[pPos]'hpPos).metaAddr) (hc_id : childG.groupId = st.nextGroupId) :
    let st' := Pure.insertNestedGroupState st pPos pg' sc childG
    activeHeadMetaAddr st' sc = childG.metaAddr ∧
    (∀ i, i ≠ sc → activeHeadMetaAddr st' i = activeHeadMetaAddr st i) := by
  intro st'; obtain ⟨hlen_act, hrings_wf⟩ := inv_activeRings_wf hinv
  have hwf_all := inv_groups_wf hinv
  have hnone_new : (st.groups.set pPos pg').find? (fun g => g.groupId == childG.groupId) = none := by
    rw [List.find?_eq_none]; intro g hg; simp only [beq_iff_eq]
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk0 : k < st.groups.length := by simpa using hk
    by_cases hkeq : k = pPos
    · subst hkeq; simp only [List.getElem_set_self]
      have := (hwf_all (st.groups[k]'hk0) (List.getElem_mem hk0)).1; omega
    · rw [List.getElem_set_ne (Ne.symm hkeq)]
      have := (hwf_all (st.groups[k]'hk0) (List.getElem_mem hk0)).1; omega
  constructor
  · unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD sc [] = [childG.groupId] := by
      dsimp only [st', Pure.insertNestedGroupState]
      rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
    rw [hget]; dsimp only [List.head?, st', Pure.insertNestedGroupState]
    rw [List.find?_append, hnone_new]; simp
  · intro i hi_ne; unfold activeHeadMetaAddr
    have hget : st'.activeRings.getD i [] = st.activeRings.getD i [] := by
      dsimp only [st', Pure.insertNestedGroupState]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hi_ne)]
    rw [hget]
    by_cases hi48 : i < 48
    · have hi_lt : i < st.activeRings.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
      cases hhd : (st.activeRings[i]'hi_lt).head? with
      | none => rfl
      | some gid =>
        obtain ⟨g0, hg0_mem, hg0_id, _⟩ := (hrings_wf i hi_lt).2.1 gid (List.mem_of_head? hhd)
        have hf0 : st.groups.find? (fun g => g.groupId == gid) = some g0 := by
          rw [← hg0_id]; exact find_gid_eq_some (inv_groups_nodup hinv).1 hg0_mem
        obtain ⟨g1, hf1, hma1⟩ := find_set_eq_some_of_some st.groups pPos pg' g0 hpPos hpg_id hpg_ma gid hf0
        dsimp only [st', Pure.insertNestedGroupState]; rw [List.find?_append, hf0, hf1]; exact hma1
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

/-! ## 2. Child Slot Canary Loop (`0x8a0 .. 0x8bc -> 0x4a4`) -/

theorem step_child_slot_canaries_8a0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in : MachineRegs}
    {childG : Pure.GroupDesc} {cnt : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hcnt31 : cnt ≤ 31) (hstr_lo : 16 ≤ childG.stride)
    (hva : childG.groupAddr.toNat + 12 + cnt * childG.stride < USER_VA_LIMIT) :
    ∀ (rem i : Nat) (F : SepProp) (rb : MachineRegs),
      i + rem = cnt → CanaryLoopFrame rb0 rb_in rb →
      rb.x1 = childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride) →
      rb.x2 = BitVec.ofNat 64 i → rb.x3 = BitVec.ofNat 64 (cnt + 1) →
      rb.x24 = BitVec.ofNat 64 childG.stride →
      (∀ rb' : MachineRegs, CanaryLoopFrame rb0 rb_in rb' →
        rb'.x1 = childG.groupAddr + BitVec.ofNat 64 (12 + cnt * childG.stride) →
        rb'.x2 = BitVec.ofNat 64 cnt → rb'.x3 = BitVec.ofNat 64 (cnt + 1) →
        rb'.x24 = BitVec.ofNat 64 childG.stride →
        Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a0#64)
          (ctx ∗ regsOwn rb' ∗
            sepList (slotSep childG) ((List.replicate rem (Pure.SlotStatus.free none)).zipIdx i) ∗ F) post) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a0#64)
        (ctx ∗ regsOwn rb ∗
          ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride))
            (rem * childG.stride) ∗ F) post := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  intro rem; induction rem with
  | zero =>
    intro i F rb hsum hf hx1 hx2 hx3 hx24 hcont
    have hi_eq : i = cnt := by omega
    subst hi_eq; refine Reaches.mono_pre ?_ (hcont rb hf hx1 hx2 hx3 hx24)
    simp only [Nat.zero_mul, ptsToUninit_zero, List.replicate_zero, List.zipIdx_nil, sepList]; sep_frame
  | succ rem' ih =>
    intro i F rb hsum hf hx1 hx2 hx3 hx24 hcont
    let cur := childG.groupAddr + BitVec.ofNat 64 (12 + i * childG.stride)
    have hi_le : i * childG.stride ≤ cnt * childG.stride := Nat.mul_le_mul_right childG.stride (by omega)
    have hcur_1 : cur.toNat + 1 ≤ 2 ^ 64 := by
      dsimp only [cur]; rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 12 + i * childG.stride < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : childG.groupAddr.toNat + (12 + i * childG.stride) < 2 ^ 64)]; omega
    have hrem_64 : childG.stride + rem' * childG.stride ≤ 2 ^ 64 := by
      have : i * childG.stride + (rem' + 1) * childG.stride = cnt * childG.stride := by rw [← Nat.add_mul, hsum]
      rw [Nat.succ_mul] at this; omega
    have hsplit : ptsToUninit cur ((rem' + 1) * childG.stride) =
        (ptsToUninit cur 1 ∗ ptsToUninit (cur + 1#64) 3 ∗
          ptsToUninit (cur + 4#64) (childG.stride - 4) ∗
          ptsToUninit (childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride))
            (rem' * childG.stride)) := by
      rw [Nat.succ_mul, Nat.add_comm (rem' * childG.stride) childG.stride, ptsToUninit_add hrem_64]
      have hadj_next : cur + BitVec.ofNat 64 childG.stride =
          childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
        dsimp only [cur]; rw [bv64_add_ofNat_nb]; congr 2; rw [Nat.succ_mul]; omega
      rw [hadj_next]
      conv => lhs; arg 1; rw [show childG.stride = 1 + (3 + (childG.stride - 4)) by omega]
      rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
      change (ptsToUninit cur 1 ∗ (ptsToUninit (cur + 1#64) 3 ∗ _)) ∗ _ = _
      rw [bv64_add_ofNat_nb cur 1 3]; ac_rfl
    rw [hsplit]
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx2, hx3, hx24]
    sym_steps 4
    sym_branch hbr
    · refine reaches_bind_regs_nested fun rb1 hrb1 => ?_
      have hf1 : CanaryLoopFrame rb0 rb_in rb1 := by
        rw [hrb1]; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq,
          hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
          hf.x0_eq, hf.x19_eq, hf.x20_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x28_eq⟩
      have hx1_1 : rb1.x1 = childG.groupAddr + BitVec.ofNat 64 (12 + (i + 1) * childG.stride) := by
        rw [hrb1]; dsimp only [cur]; try rw [bv64_add_ofNat_nb]
        congr 2; rw [Nat.succ_mul]; omega
      have hx2_1 : rb1.x2 = BitVec.ofNat 64 (i + 1) := by
        rw [hrb1]; exact (by decide : ∀ k : Fin 32,
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val) + BitVec.truncate 32 1#64) =
          BitVec.ofNat 64 (k.val + 1)) ⟨i, by omega⟩
      refine Reaches.mono_pre ?_
        (ih (i + 1) (slotSep childG (.free none, i) ∗ F) rb1 (by omega) hf1 hx1_1 hx2_1
          (by rw [hrb1]) (by rw [hrb1]) fun rb' hf' hx1' hx2' hx3' hx24' => ?_)
      · have hslot := freeNone_slotSep_eq childG i
        dsimp only at hslot; dsimp only [cur]; rw [← hslot]; sep_frame
      · refine Reaches.mono_pre ?_ (hcont rb' hf' hx1' hx2' hx3' hx24')
        simp only [List.replicate_succ, List.zipIdx_cons, sepList]; sep_frame
    · exfalso
      have hnot : ¬(BitVec.truncate 32 (BitVec.ofNat 64 i) + BitVec.truncate 32 1#64 !=
          BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1))) = true := by simpa using hbr
      have htn := congrArg BitVec.toNat (Classical.byContradiction fun hne => hnot (bne_iff_ne.mpr hne))
      simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : i < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cnt + 1 < 2 ^ 32)] at htn
      omega

theorem step_8a4_to_4a4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb : MachineRegs} {cnt : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hcnt2 : 2 ≤ cnt) (hcnt31 : cnt ≤ 31)
    (hf : CanaryLoopFrame rb0 rb_in rb)
    (hx2 : rb.x2 = BitVec.ofNat 64 cnt) (hx3 : rb.x3 = BitVec.ofNat 64 (cnt + 1))
    (hx20 : rb_in.x20 = BitVec.ofNat 64 cnt)
    (hcont : ∀ rb' : MachineRegs, CanaryLoopFrame rb0 rb_in rb' →
      rb'.x1 = BitVec.ofNat 64 (cnt - 1) → rb'.x2 = BitVec.ofNat 64 (cnt - 1) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x4a4#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x8a4#64) (ctx ∗ regsOwn rb ∗ F) post := by
  have hx20_rb : rb.x20 = BitVec.ofNat 64 cnt := hf.x20_eq.trans hx20
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx2, hx3, hx20_rb]
  sym_steps 3
  sym_branch hbr
  · exfalso
    have hne : (BitVec.truncate 32 (BitVec.ofNat 64 cnt) + BitVec.truncate 32 1#64 !=
        BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1))) = true := by simpa using hbr
    have h0 : BitVec.truncate 32 (BitVec.ofNat 64 cnt) + BitVec.truncate 32 1#64 =
        BitVec.truncate 32 (BitVec.ofNat 64 (cnt + 1)) :=
      (by decide : ∀ c : Fin 32, BitVec.truncate 32 (BitVec.ofNat 64 c.val) + BitVec.truncate 32 1#64 =
        BitVec.truncate 32 (BitVec.ofNat 64 (c.val + 1))) ⟨cnt, by omega⟩
    rw [h0, bne_self_eq_false] at hne; exact Bool.noConfusion hne
  · sym_steps 3
    refine reaches_bind_regs_nested fun rb' hrb' => ?_
    have hf' : CanaryLoopFrame rb0 rb_in rb' := by
      rw [hrb']; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq,
        hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
        hf.x0_eq, hf.x19_eq, hx20.symm, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x28_eq⟩
    have hsub1 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 cnt) - BitVec.truncate 32 1#64) =
        BitVec.ofNat 64 (cnt - 1) := by
      refine (fun (c : Fin 32) (hc : c.val = cnt) => ?_) ⟨cnt, by omega⟩ rfl
      have hc2 : 2 ≤ c.val := by omega
      rw [← hc]; clear hc; revert c hc2; decide
    have hmov1 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.ofNat 64 (cnt - 1))) =
        BitVec.ofNat 64 (cnt - 1) :=
      (by decide : ∀ k : Fin 32, BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.ofNat 64 k.val)) =
        BitVec.ofNat 64 k.val) ⟨cnt - 1, by omega⟩
    exact hcont rb' hf' (by rw [hrb']; dsimp only; rw [hsub1, hmov1]) (by rw [hrb']; exact hsub1)

/-! ## 3. Post-`bl` Parent Lookup & `get_stride` (`0x6ec .. 0x7b8`) -/

structure Post7b8Frame (rb0 rb_in rb : MachineRegs) : Prop where
  simd : AllocSlotSimd rb0 rb
  x19_eq : rb.x19 = rb_in.x19
  x20_eq : rb.x20 = rb_in.x20
  x21_eq : rb.x21 = rb_in.x21
  x22_eq : rb.x22 = rb_in.x22
  x23_eq : rb.x23 = rb_in.x23
  x24_eq : rb.x24 = rb_in.x24
  x28_eq : rb.x28 = rb_in.x28

private def allocMetaLookupRestSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (sc physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtom.id
  mallocCtxHeadSep ctxAddr st ∗ mallocCtxMidSep ctxAddr st ∗
  mallocCtxActiveRestSep ctxAddr st sc ∗ mallocCtxUsageSep ctxAddr st ∗
  mallocCtxUnmapSep ctxAddr st ∗ mallocCtxBouncesSep ctxAddr st ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg ctxAddr st physBudget slotsBudget

attribute [irreducible] allocMetaLookupRestSep

private theorem allocMetaStateSep_eq_lookup {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    {sc : Nat} (hsc : sc < 48) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
        ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full (activeHeadMetaAddr st sc) ∗
        allocMetaLookupRestSep vg pl st sc physBudget slotsBudget) := by
  dsimp only
  rw [allocMetaStateSep_eq_slotFields (vg := vg) pl st physBudget slotsBudget,
    mallocCtxActiveSep_extract (pl.atomAddr malloc_contextAtom.id) st hsc]
  unfold allocMetaLookupRestSep; dsimp only; ac_rfl

theorem step_parent_lookup_6ec_to_77c {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb : MachineRegs}
    {st3 : Pure.MallocngState} {pg : Pure.GroupDesc} {pSc pIdx physB slotsB : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hf : NestedSizeToClassFrame rb0 rb_in rb)
    (hpSc : pSc ≤ 23) (hpIdx : pIdx < 32) (_hpg_sc : pg.sc = pSc) (hpg_last : pg.lastIdx < 32)
    (hpg_mp0 : pg.lastIdx = 0 → pg.mapPages = 0) (hpg_str : pg.stride = Pure.sizeClassStride pSc)
    (hhead : activeHeadMetaAddr st3 pSc = pg.metaAddr)
    (hm_al : pg.metaAddr.toNat % 8 = 0) (hm_lim : pg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hx0 : rb.x0 = BitVec.ofNat 64 pIdx) (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId))
    (hx25 : rb.x25 = BitVec.ofNat 64 pSc) (hx26 : rb.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId))
    (hcont : ∀ rb' : MachineRegs, NestedSizeToClassFrame rb0 rb_in rb' →
      rb'.x1 = BitVec.ofNat 64 pIdx → rb'.x2 = BitVec.zeroExtend 64 (BitVec.ofNat 32 st3.mmapCounter) →
      rb'.x3 = BitVec.ofNat 64 (pg.stride - 4) → rb'.x5 = BitVec.ofNat 64 (pg.stride - 4) →
      rb'.x7 = pg.metaAddr → rb'.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x77c#64)
        (ctx ∗ regsOwn rb' ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
          ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x6ec#64)
      (ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st3 physB slotsB ∗
        ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) post := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hmca_id : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  let sctabAddr := pl.atomAddr malloc_size_classesAtomId
  have hpSc48 : pSc < 48 := by omega
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _)
      (Entails.trans hsctab (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun hsc_bnd => ?_
  have hsct_al := sctab_u16_align hpSc48 hsc_bnd
  have hlsl1 : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) :=
    (by decide : ∀ s : Fin 48, BitVec.ofNat 64 s.val <<< 1 = BitVec.ofNat 64 (2 * s.val)) ⟨pSc, hpSc48⟩
  have hact_off : (BitVec.ofNat 64 pSc + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * pSc) :=
    (by decide : ∀ s : Fin 48, (BitVec.ofNat 64 s.val + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * s.val)) ⟨pSc, hpSc48⟩
  have hmc_al : (ctxAddr + 0x0c#64).toNat % 4 = 0 ∧ (ctxAddr + 0x0c#64).toNat + 4 ≤ 2 ^ 64 := by
    dsimp only [ctxAddr]; rw [← hmca_id, show (0x0c#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := hpl.ctx_bound; have ha := hpl.ctx_align
    rw [Nat.mod_eq_of_lt (by decide : 12 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : (pl.atomAddr malloc_contextAtom.id).toNat + 12 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hact_al : (ctxAddr + ((BitVec.ofNat 64 pSc + 0xa#64) <<< 3)).toNat % 8 = 0 ∧
      (ctxAddr + ((BitVec.ofNat 64 pSc + 0xa#64) <<< 3)).toNat + 8 ≤ 2 ^ 64 := by
    rw [hact_off]
    exact ⟨by dsimp only [ctxAddr]; rw [← hmca_id]; exact ctxAddr_off_align8 _ hpl.ctx_align hpl.ctx_bound (by omega) (by omega),
           by dsimp only [ctxAddr]; rw [← hmca_id]; exact ctxAddr_off_bound _ 8 hpl.ctx_bound (by omega)⟩
  have hm32_al : (pg.metaAddr + 32#64).toNat % 8 = 0 ∧ (pg.metaAddr + 32#64).toNat + 8 ≤ 2 ^ 64 ∧
      (pg.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pg.metaAddr.toNat + 32 < 2 ^ 64)]
    exact ⟨by omega, by omega, by omega⟩
  generalize huP_eq : BitVec.ofNat 16 (Pure.sizeClassUnits pSc) = uP
  generalize hfl_eq : Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages = flags
  have hroP : ctx ⊢ ptsToU16 (sctabAddr + BitVec.ofNat 64 (2 * pSc)) .discarded uP := by
    dsimp only [sctabAddr]; rw [← hmsc_id, ← huP_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 hpSc48)
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU16 (sctabAddr + BitVec.ofNat 64 (2 * pSc)) .discarded uP ∗
      allocMetaStateSepAt vg pl st3 physB slotsB ∗
      ptsToU64 (pg.metaAddr + 32#64) .full flags ∗ F)
    (Entails.trans (sepConj_mono_left _ hroP) (Entails.of_eq (by ac_rfl))) ?_)
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx22, hx25, hx26]
  sym_steps 1
  sym_branch htb
  · exfalso
    have hb31 : (BitVec.ofNat 64 pIdx).getLsbD 31 = true := by
      rw [BitVec.getLsbD_eq_getElem (by decide)]; simpa using htb
    rw [getLsbD_ofNat_false_of_lt (show pIdx < 2 ^ 31 by omega)] at hb31; exact Bool.noConfusion hb31
  · rw [allocMetaStateSep_eq_lookup (vg := vg) pl st3 hpSc48 physB slotsB, hmca_id, hhead,
      ptsToU64_eq_u8_rest (pg.metaAddr + 32#64) .full flags, ← hact_off, ← hlsl1]
    sym_steps 2; rw [add_pageOf_lo12Of]; sym_steps 2; rw [add_pageOf_lo12Of]
    rw [sbfmSxtw64_ofNat_lt2p31 (show pSc < 2 ^ 31 by omega)]
    sym_steps 8
    refine reaches_bind_regs_nested fun rb1 hrb1 => ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗
        allocMetaStateSepAt vg pl st3 physB slotsB ∗
        ptsToU64 (pg.metaAddr + 32#64) .full flags ∗ F)
      (by
        rw [hact_off, hlsl1, allocMetaStateSep_eq_lookup (vg := vg) pl st3 hpSc48 physB slotsB, hmca_id, hhead,
          ptsToU64_eq_u8_rest (pg.metaAddr + 32#64) .full flags]
        sep_frame) ?_
    subst hrb1
    have hstr_lt31 : pg.stride - 4 < 2 ^ 31 := by have := (Pure.sizeClassStride_bounds hpSc48).2; omega
    have hstr_calc32 :
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 uP <<< 4))) -
          BitVec.truncate 32 4#64) =
        BitVec.ofNat 32 (pg.stride - 4) := by
      rw [← huP_eq, hpg_str]
      exact (by decide : ∀ s : Fin 24,
        (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) <<< 4))) -
          BitVec.truncate 32 4#64) =
        BitVec.ofNat 32 (Pure.sizeClassStride s.val - 4)) ⟨pSc, by omega⟩
    have hstr_calc : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 uP <<< 4))) -
          BitVec.truncate 32 4#64) =
        BitVec.ofNat 64 (pg.stride - 4) := by
      rw [hstr_calc32, hpg_str]
      exact (by decide : ∀ s : Fin 24,
        BitVec.zeroExtend 64 (BitVec.ofNat 32 (Pure.sizeClassStride s.val - 4)) =
        BitVec.ofNat 64 (Pure.sizeClassStride s.val - 4)) ⟨pSc, by omega⟩
    have hstr_lsb31 : (BitVec.ofNat 32 (pg.stride - 4)).getLsbD 31 = false := by
      rw [hpg_str]
      exact (by decide : ∀ s : Fin 24,
        (BitVec.ofNat 32 (Pure.sizeClassStride s.val - 4)).getLsbD 31 = false) ⟨pSc, by omega⟩
    have hstr_sxtw :
        (BitVec.ofNat 64 (pg.stride - 4) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if (BitVec.ofNat 32 (pg.stride - 4)).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
        BitVec.ofNat 64 (pg.stride - 4) := by
      rw [hstr_lsb31, hpg_str]
      exact (by decide : ∀ s : Fin 24,
        (BitVec.ofNat 64 (Pure.sizeClassStride s.val - 4) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if false = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
        BitVec.ofNat 64 (Pure.sizeClassStride s.val - 4)) ⟨pSc, by omega⟩
    have hx1_pIdx : BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 pIdx)))) = BitVec.ofNat 64 pIdx :=
      (by decide : ∀ k : Fin 32, BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k.val)))) =
        BitVec.ofNat 64 k.val) ⟨pIdx, hpIdx⟩
    sym_branch hne_last
    · refine reaches_bind_regs_nested fun rb' hrb' => Reaches.mono_pre (by rw [hfl_eq]; sep_frame) (hcont rb'
        (by rw [hrb']; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq,
          hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
          hf.x19_eq, hf.x20_eq, hf.x21_eq, hx22.symm.trans hf.x22_eq, hf.x23_eq, hf.x24_eq,
          hx26.symm.trans hf.x26_eq, hf.x27_eq, hf.x28_eq⟩)
        (by rw [hrb']; exact hx1_pIdx) (by rw [hrb'])
        (by rw [hrb']; simp only [decide_true, ↓reduceIte]; rw [hstr_calc, hstr_calc32]; exact hstr_sxtw)
        (by rw [hrb']; simp only [decide_true, ↓reduceIte]; exact hstr_calc) (by rw [hrb']) (by rw [hrb']))
    · have hlast0 : pg.lastIdx = 0 := by
        have hnot : ¬((BitVec.zeroExtend 64 (BitVec.truncate 8 flags) &&& 0x1f#64) != 0#64) = true := by
          simpa using hne_last
        have heq := Classical.byContradiction fun hne => hnot (bne_iff_ne.mpr hne)
        rw [← hfl_eq, packMetaFlags_lo8_and1f hpg_last] at heq
        have htn := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt (by omega : pg.lastIdx < 2 ^ 64)] at htn; exact htn
      have hmp0 : pg.mapPages = 0 := hpg_mp0 hlast0
      sym_steps 2
      sym_branch heq_mp
      · refine reaches_bind_regs_nested fun rb' hrb' => Reaches.mono_pre (by rw [hfl_eq]; sep_frame) (hcont rb'
          (by rw [hrb']; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq,
            hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
            hf.x19_eq, hf.x20_eq, hf.x21_eq, hx22.symm.trans hf.x22_eq, hf.x23_eq, hf.x24_eq,
            hx26.symm.trans hf.x26_eq, hf.x27_eq, hf.x28_eq⟩)
          (by rw [hrb']; exact hx1_pIdx) (by rw [hrb'])
          (by rw [hrb']; simp only [decide_true, ↓reduceIte]; rw [hstr_calc, hstr_calc32]; exact hstr_sxtw)
          (by rw [hrb']; simp only [decide_true, ↓reduceIte]; exact hstr_calc) (by rw [hrb']) (by rw [hrb']))
      · exfalso
        have hne0 : ¬((flags &&& 0xfffffffffffff000#64) == 0#64) = true := by
          simpa using heq_mp
        rw [← hfl_eq, hmp0, packMetaFlags_and_hi52_zero] at hne0; exact hne0 rfl

theorem step_parent_stride_77c_to_7b8 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb : MachineRegs}
    {pg : Pure.GroupDesc} {pSc pIdx mc : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hf : NestedSizeToClassFrame rb0 rb_in rb)
    (hpSc : pSc ≤ 23) (hpIdx : pIdx < 32) (hpg_sc : pg.sc = pSc) (hpg_str : pg.stride = Pure.sizeClassStride pSc)
    (hm_al : pg.metaAddr.toNat % 8 = 0) (hm_lim : pg.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hx1 : rb.x1 = BitVec.ofNat 64 pIdx) (hx2 : rb.x2 = BitVec.zeroExtend 64 (BitVec.ofNat 32 mc))
    (hx3 : rb.x3 = BitVec.ofNat 64 (pg.stride - 4)) (hx5 : rb.x5 = BitVec.ofNat 64 (pg.stride - 4))
    (hx7 : rb.x7 = pg.metaAddr) (hx26 : rb.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId))
    (hcont : ∀ rb' : MachineRegs, Post7b8Frame rb0 rb_in rb' →
      rb'.x0 = pg.slotAddr pIdx → rb'.x1 = BitVec.ofNat 64 pIdx → rb'.x2 = BitVec.ofNat 64 (mc % 256) →
      rb'.x3 = 0#64 → rb'.x4 = pg.groupAddr + 16#64 → rb'.x5 = BitVec.ofNat 64 (pg.stride - 4) →
      rb'.x8 = pg.slotEndAddr pIdx → rb'.x9 = 0#64 →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x7b8#64)
        (ctx ∗ regsOwn rb' ∗ ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
          ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x77c#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
        ptsToU64 (pg.metaAddr + 32#64) .full (Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages) ∗ F) post := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
  have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  let sctabAddr := pl.atomAddr malloc_size_classesAtomId
  have hpSc48 : pSc < 48 := by omega
  refine Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _)
      (Entails.trans hsctab (roDataAtomLoaded_bounds malloc_size_classesAtom pl))) fun hsc_bnd => ?_
  have hsct_al := sctab_u16_align hpSc48 hsc_bnd
  have hlsl1 : BitVec.ofNat 64 pSc <<< 1 = BitVec.ofNat 64 (2 * pSc) :=
    (by decide : ∀ s : Fin 48, BitVec.ofNat 64 s.val <<< 1 = BitVec.ofNat 64 (2 * s.val)) ⟨pSc, hpSc48⟩
  have hm16_al : (pg.metaAddr + 16#64).toNat % 8 = 0 ∧ (pg.metaAddr + 16#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pg.metaAddr.toNat + 16 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hm32_al : (pg.metaAddr + 32#64).toNat % 2 = 0 ∧ (pg.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : pg.metaAddr.toNat + 32 < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  generalize huP_eq : BitVec.ofNat 16 (Pure.sizeClassUnits pSc) = uP
  generalize hfl_eq : Pure.packMetaFlags pg.lastIdx pg.freeable pg.sc pg.mapPages = flags
  have hroP : ctx ⊢ ptsToU16 (sctabAddr + BitVec.ofNat 64 (2 * pSc)) .discarded uP := by
    dsimp only [sctabAddr]; rw [← hmsc_id, ← huP_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 hpSc48)
  refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗
      ptsToU16 (sctabAddr + BitVec.ofNat 64 (2 * pSc)) .discarded uP ∗
      ptsToU64 (pg.metaAddr + 16#64) .full pg.groupAddr ∗
      ptsToU64 (pg.metaAddr + 32#64) .full flags ∗ F)
    (Entails.trans (sepConj_mono_left _ hroP) (Entails.of_eq (by ac_rfl))) ?_)
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  rw [ptsToU64_eq_u16_rest (pg.metaAddr + 32#64) .full flags, ← hlsl1]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx2, hx3, hx5, hx7, hx26]
  sym_steps 3
  rw [add_pageOf_lo12Of,
    show BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = (0x3f#64 : BitVec 64) from rfl,
    ← hfl_eq, packMetaFlags_lo16_ubfx6 (show pg.sc < 64 by omega), hfl_eq, hpg_sc]
  sym_steps 12
  have hstr_lo : 16 ≤ pg.stride := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).1
  have hstr_hi : pg.stride ≤ 131056 := by rw [hpg_str]; exact (Pure.sizeClassStride_bounds hpSc48).2
  have hubfiz : ((BitVec.zeroExtend 64 uP &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
      BitVec.ofNat 64 pg.stride := by
    rw [← huP_eq, hpg_str]
    exact (by decide : ∀ s : Fin 24,
      ((BitVec.zeroExtend 64 (BitVec.ofNat 16 (Pure.sizeClassUnits s.val)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
      BitVec.ofNat 64 (Pure.sizeClassStride s.val)) ⟨pSc, by omega⟩
  have hsub4_3 : BitVec.ofNat 64 pg.stride - BitVec.ofNat 64 (pg.stride - 4) - 4#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 < 2 ^ 64)]; omega
  have hsub4_8 : BitVec.ofNat 64 pg.stride - 4#64 = BitVec.ofNat 64 (pg.stride - 4) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, Nat.mod_eq_of_lt (by omega : pg.stride < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : pg.stride - 4 < 2 ^ 64)]; omega
  have hand_mc : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 mc) &&& 1095216660735#64)) =
      BitVec.ofNat 64 (mc % 256) := by
    have hw : ∀ w : BitVec 32,
        BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 w &&& 1095216660735#64)) =
          BitVec.zeroExtend 64 (w &&& 0xff#32) := fun w => by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
        hi, decide_true, Bool.true_and]
      by_cases h32 : i < 32
      · simp only [h32, decide_true, Bool.true_and]; congr 1
        exact (by decide : ∀ k : Fin 32, (1095216660735#64 : BitVec 64).getLsbD k.val =
          (0xff#32 : BitVec 32).getLsbD k.val) ⟨i, h32⟩
      · rw [decide_eq_false h32, BitVec.getLsbD_of_ge w i (by omega)]; rfl
    rw [hw]; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
    have h255 : (mc % 4294967296 &&& 255) = mc % 256 := by
      rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_mod_of_dvd mc (by decide : 256 ∣ 4294967296)
    change (mc % 4294967296 &&& 255) % 18446744073709551616 = (mc % 256) % 18446744073709551616
    rw [h255]
  have hmadd_sl : (pg.groupAddr + 16#64) + BitVec.ofNat 64 pIdx * BitVec.ofNat 64 pg.stride = pg.slotAddr pIdx := by
    unfold Pure.GroupDesc.slotAddr; change (pg.groupAddr + BitVec.ofNat 64 16) + _ = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have hsl_end : pg.slotAddr pIdx + BitVec.ofNat 64 (pg.stride - 4) = pg.slotEndAddr pIdx := by
    unfold Pure.GroupDesc.slotAddr Pure.GroupDesc.slotEndAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; rw [Nat.succ_mul]; omega
  refine reaches_bind_regs_nested fun rb' hrb' =>
    Reaches.mono_pre (by rw [hfl_eq, ptsToU64_eq_u16_rest (pg.metaAddr + 32#64) .full flags]; sep_frame) (hcont rb'
      (by rw [hrb']; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq,
        hf.simd.d11_eq, hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
        hf.x19_eq, hf.x20_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x28_eq⟩)
      (by rw [hrb']; dsimp only; rw [sbfmSxtw64_ofNat_lt2p31 (by omega), hubfiz]; exact hmadd_sl)
      (by rw [hrb']) (by rw [hrb']; exact hand_mc) (by rw [hrb']; dsimp only; rw [hubfiz]; exact hsub4_3)
      (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']; dsimp only; rw [sbfmSxtw64_ofNat_lt2p31 (by omega), hubfiz, hsub4_8, hmadd_sl, hsl_end])
      (by rw [hrb']; dsimp only; rw [hubfiz, hsub4_3]; rfl))

end VerifiedLibraries.Mallocng

end
