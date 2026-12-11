/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaSlow

/-!
# Anonymous `PROT_NONE` `mmap` & `brk` Merge Cut Points in `__malloc_alloc_meta` (`AllocMetaMmap`)

Verifies three mid-level slow-path cut points of `__malloc_alloc_meta`:
1. `allocMeta_mmap_fallback` (`0x144 .. 0x1a4` -> `0x29c` -> `0x224`),
2. `allocMeta_brk_disable` (`0x130 .. 0x140` -> `0x144`),
3. `allocMeta_brk_at_1fc` (`0x1fc .. 0x20c` -> `0x2a0`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Shift & Page-Alignment Arithmetic Helpers -/

theorem entails_drop_left (D P Q : SepProp) (h : P = (D ∗ Q)) : P ⊢ Q := by
  rw [h]
  exact sepConj_elim_right D Q

private theorem pow2_succ_ge (n : Nat) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

private theorem pow2_succ_ge_two_mul (n : Nat) : 2 * n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ]; omega
    omega

private theorem pow2_mono_le23 {sh : Nat} (h : sh ≤ 23) :
    2 ≤ 2 ^ (sh + 1) ∧ 2 ^ (sh + 1) ≤ 2 ^ 24 := by
  have h1 : 2 ≤ 2 ^ (sh + 1) := by
    have := pow2_succ_ge sh; omega
  have h2 : 2 ^ (sh + 1) ≤ 2 ^ 24 := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨h1, h2⟩

private theorem pageAlignUp_mul_4096 (k : Nat) :
    Arm64.pageAlignUp (4096 * k) = 4096 * k := by
  unfold Arm64.pageAlignUp
  change ((4096 * k + 4095) / 4096) * 4096 = 4096 * k
  omega

private theorem ubfm_lsr12_4096 :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then 1#64
     else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then 1#64
     else 1#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 52 - 1)) = 1#64 := rfl

private theorem shift_mmap_bv {sh : Nat} (hsh : sh ≤ 23) :
    let cnt := 2 ^ (sh + 1)
    let shBv := BitVec.ofNat 64 sh
    let cntBv := 2#64 <<< (shBv.toNat % 64)
    cntBv = BitVec.ofNat 64 cnt ∧
    0x1000#64 * cntBv = BitVec.ofNat 64 (4096 * cnt) ∧
    (0x1000#64 * cntBv).toNat = 4096 * cnt ∧
    cntBv - 1#64 = BitVec.ofNat 64 (cnt - 1) ∧
    shBv + 1#64 = BitVec.ofNat 64 (sh + 1) := by
  intro cnt shBv cntBv
  dsimp only [cnt, shBv, cntBv]
  match sh with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
    12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 => decide
  | _ + 24 => omega

private theorem mprotectMetaCount_slots_le_numSlots (vg : VaGranularity) (secret : BitVec 64)
    (areas : List Pure.MetaAreaDesc) :
    ∀ {acc : Nat}, 0 < acc →
      (sepList (metaAreaSep secret) areas ∗ vaSlotsAt vg acc) ⊢
        ⌜2 * Pure.mprotectMetaCount areas + acc ≤ vg.numSlots⌝ := by
  induction areas with
  | nil =>
    intro acc _hacc
    rw [sepList_nil, emp_sepConj, Pure.mprotectMetaCount_nil]
    simpa using vaSlotsAt_le_numSlots vg acc
  | cons hd tl ih =>
    intro acc hacc
    cases hfm : hd.fromMmap with
    | false =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]
      rw [sepList_cons, hmc]
      refine Entails.trans ?_ (ih hacc)
      sep_frame
    | true =>
      have hmc : Pure.mprotectMetaCount (hd :: tl) = 1 + Pure.mprotectMetaCount tl := by
        simp [Pure.mprotectMetaCount, hfm]; omega
      have hhd_va : metaAreaSep secret hd ⊢ vaSlotsAt (metaAreaVg hd.vgTag) 2 := by
        unfold metaAreaSep
        rw [hfm]; simp only [↓reduceIte]
        sep_frame
      rw [sepList_cons, sepConj_assoc, hmc]
      by_cases hvg : metaAreaVg hd.vgTag = vg
      · rw [hvg] at hhd_va
        have hcomb :
            (metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg acc) ⊢
              (sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg (2 + acc)) := by
          rw [vaSlotsAt_add vg 2 acc]
          refine Entails.trans (sepConj_mono_left _ hhd_va) ?_
          sep_perm
        refine Entails.trans hcomb (Entails.trans (ih (by omega)) ?_)
        exact pure_elim (fun h => pure_intro (by omega))
      · have hdisj :
            (metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl ∗ vaSlotsAt vg acc) ⊢
              (vaSlotsAt (metaAreaVg hd.vgTag) 2 ∗ vaSlotsAt vg acc) := by
          refine Entails.trans (sepConj_mono_left _ hhd_va) ?_
          sep_frame
        exact Entails.trans hdisj
          (Entails.trans (vaSlotsAt_disjoint (k1 := 2) hvg (by decide) hacc) (false_elim _))

private theorem metaAllocShift_slotBytes_bound_at {vg : VaGranularity} {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hav0 : st.availMetaAreas = 0)
    (hmguard : metaShiftGuardAt vg st 0)
    (hmprot_le : 2 * Pure.mprotectMetaCount st.metaAreas + 2 ≤ vg.numSlots) :
    st.metaAllocShift ≤ 23 ∧
    4096 * 2 ^ (st.metaAllocShift + 1) ≤ vg.slotBytes := by
  have hsh23 : st.metaAllocShift ≤ 23 := Pure.metaAllocShift_le_23_of_avail0 hinv hav0
  have hm_le_len := Pure.mprotectMetaCount_le_length st.metaAreas
  refine ⟨hsh23, ?_⟩
  cases vg with
  | gib64 =>
    obtain ⟨_, hcnt_le⟩ := pow2_mono_le23 hsh23
    have hsb : VaGranularity.gib64.slotBytes = 68719476736 := rfl
    have hpow24 : (2 : Nat) ^ 24 = 16777216 := by decide
    omega
  | gib2 =>
    have hsh18 : st.metaAllocShift ≤ 18 := by
      apply Classical.byContradiction
      intro hgt
      have hlb := hinv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hlb
      have hpow20 : 2 ^ 20 ≤ 2 ^ (st.metaAllocShift + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hnum20 : (2 : Nat) ^ 20 = 1048576 := by decide
      have hns2 : VaGranularity.gib2.numSlots = 131068 := rfl
      omega
    have hcnt_le19 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 19 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow19 : (2 : Nat) ^ 19 = 524288 := by decide
    have hsb2 : VaGranularity.gib2.slotBytes = 2147483648 := rfl
    omega
  | gib1 =>
    have hsh17 : st.metaAllocShift ≤ 17 := by
      apply Classical.byContradiction
      intro hgt
      have hlb := hinv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hlb
      have hpow19 : 2 ^ 19 ≤ 2 ^ (st.metaAllocShift + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hnum19 : (2 : Nat) ^ 19 = 524288 := by decide
      have hns1 : VaGranularity.gib1.numSlots = 262140 := rfl
      omega
    have hcnt_le18 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 18 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow18 : (2 : Nat) ^ 18 = 262144 := by decide
    have hsb1 : VaGranularity.gib1.slotBytes = 1073741824 := rfl
    omega
  | mib512 =>
    have hsh16 : st.metaAllocShift ≤ 16 := by
      apply Classical.byContradiction
      intro hgt
      have hlb := hinv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib512] at hmguard
      by_cases heq17 : st.metaAllocShift = 17
      · rw [heq17] at hlb
        have h18 : (2 : Nat) ^ 18 - 2 - 2 * 17 = 262108 := by decide
        omega
      · have hpow19 : 2 ^ 19 ≤ 2 ^ (st.metaAllocShift + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hnum19 : (2 : Nat) ^ 19 = 524288 := by decide
        omega
    have hcnt_le17 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 17 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow17 : (2 : Nat) ^ 17 = 131072 := by decide
    have hsb512 : VaGranularity.mib512.slotBytes = 536870912 := rfl
    omega
  | mib256 =>
    have hsh15 : st.metaAllocShift ≤ 15 := by
      apply Classical.byContradiction
      intro hgt
      have hlb := hinv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib256] at hmguard
      by_cases heq16 : st.metaAllocShift = 16
      · rw [heq16] at hlb
        have h17 : (2 : Nat) ^ 17 - 2 - 2 * 16 = 131038 := by decide
        omega
      · have hpow18 : 2 ^ 18 ≤ 2 ^ (st.metaAllocShift + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hnum18 : (2 : Nat) ^ 18 = 262144 := by decide
        omega
    have hcnt_le16 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 16 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow16 : (2 : Nat) ^ 16 = 65536 := by decide
    have hsb256 : VaGranularity.mib256.slotBytes = 268435456 := rfl
    omega
  | mib64 =>
    have hsh13 : st.metaAllocShift ≤ 13 := by
      apply Classical.byContradiction
      intro hgt
      have hlb := hinv.shift_area_lb (by omega)
      rw [hav0, Nat.add_zero] at hlb
      simp only [metaShiftGuardAt_mib64] at hmguard
      by_cases heq14 : st.metaAllocShift = 14
      · rw [heq14] at hlb
        have h15 : (2 : Nat) ^ 15 - 2 - 2 * 14 = 32738 := by decide
        omega
      · have hpow16 : 2 ^ 16 ≤ 2 ^ (st.metaAllocShift + 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hnum16 : (2 : Nat) ^ 16 = 65536 := by decide
        omega
    have hcnt_le14 : 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 14 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow14 : (2 : Nat) ^ 14 = 16384 := by decide
    have hsb64 : VaGranularity.mib64.slotBytes = 67108864 := rfl
    omega

/-! ## 2. Cut-Point G1 (`0x144 .. 0x1a4` -> `0x29c` -> `0x224`): Anonymous `PROT_NONE` `mmap` -/

/-- Steps `__malloc_alloc_meta+0x144 .. 0x1a4` -> `0x29c` -> `0x224`: allocates `2 << shift`
    `PROT_NONE` pages via `mmap`, drops page 0 as a guard page, updates `avail_meta_areas`,
    `meta_alloc_shift`, and `avail_meta_area_brk`, and chains into `allocMeta_mprotect_at_224`. -/
theorem allocMeta_mmap_fallback {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {deps : MallocngCoreDepsIfaceAt vg onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x144#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk (-1#64) ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  apply Reaches.assert_pure
    (φ := 2 * Pure.mprotectMetaCount st.metaAreas + slotsBudget ≤ vg.numSlots)
    (by
      refine Entails.trans ?_
        (mprotectMetaCount_slots_le_numSlots vg st.secret st.metaAreas (by omega))
      sep_frame)
  intro hmprot_slots
  have hmprot_le : 2 * Pure.mprotectMetaCount st.metaAreas + 2 ≤ vg.numSlots := by omega
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  obtain ⟨hsh23, hslot_bnd⟩ :=
    metaAllocShift_slotBytes_bound_at (vg := vg) hinv hav0 hmguard hmprot_le
  obtain ⟨hcnt_ge, hcnt_le⟩ := pow2_mono_le23 hsh23
  obtain ⟨hcnt_bv, _, hmul_nat, hsub_bv, hadd_sh⟩ := shift_mmap_bv hsh23
  have hbrk_ge : st.brkStart.toNat ≤ st.brkCur.toNat :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_le : st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsh_lb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas :=
    hinv.shift_area_lb
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_bnd64 : 64 ≤ sp'.toNat := by
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]
      rfl
    omega
  have h28_al : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 40 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h28_bnd16 : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 40 16 hpl.ctx_bound (by decide)
  have h30_al : (pl.atomAddr malloc_contextAtomId + 0x30#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 48 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h30_bnd : (pl.atomAddr malloc_contextAtomId + 0x30#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 48 8 hpl.ctx_bound (by decide)
  have h48_al : (pl.atomAddr malloc_contextAtomId + 0x48#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 72 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h48_bnd : (pl.atomAddr malloc_contextAtomId + 0x48#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 72 8 hpl.ctx_bound (by decide)
  have h28_split : ∀ a b : BitVec 64,
      ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full (leBytes64 a ++ leBytes64 b) =
        (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full a ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full b) := by
    intro a b
    have hl : (leBytes64 a).length = 8 := length_leBytes64 a
    have hl2 : (leBytes64 b).length = 8 := length_leBytes64 b
    have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x28#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by rw [hl, hl2]; decide)
    have hadd : (pl.atomAddr malloc_contextAtomId + 0x28#64) + BitVec.ofNat 64 (leBytes64 a).length =
        pl.atomAddr malloc_contextAtomId + 0x30#64 := by
      rw [hl, BitVec.add_assoc]; rfl
    rw [happ, hadd]; rfl
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  have hsubCtx :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx) := by
    unfold MallocngCoreCodeRodataCtx
    sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hsubCtx) ?_
  have hmmap1 : AbiCallOk onExit (pl.symAddr "__mmap") deps.Ctx (mmapAnonProtNoneSpecAt vg) := by
    rw [hpl.sym_mmap_alias]
    exact deps.mmap_anon_protNone_ok
  have hven1 := hpl.ven_am_mmap1
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  unfold allocMetaSlowCtxMutSep
  dsimp only [ctxAddr]
  rw [hmca, h28_split, hslots_split, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_steps 9
  let cnt := 2 ^ (st.metaAllocShift + 1)
  have hpow24 : (2 : Nat) ^ 24 = 16777216 := by decide
  have hx1_pos :
      0 < (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat := by
    rw [hmul_nat]; omega
  have hx1_pg_slot :
      Arm64.pageAlignUp
        (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat ≤
        vg.slotBytes := by
    rw [hmul_nat, pageAlignUp_mul_4096]
    exact hslot_bnd
  have hmmap_pre :
      True ∧
      0 < (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat ∧
      Arm64.pageAlignUp
        (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat ≤
        vg.slotBytes ∧
      BitVec.truncate 32 0#64 = 0#32 ∧
      (BitVec.truncate 32 34#64 = 34#32 ∨ BitVec.truncate 32 34#64 = 131106#32) ∧
      BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ 64 - 1)) = 4294967295#32 ∧
      True :=
    ⟨trivial, hx1_pos, hx1_pg_slot, rfl, Or.inl rfl, rfl, trivial⟩
  sym_call hmmap1
  apply Reaches.assert_pure
    (φ := MMAP_MIN_ADDR ≤ rb_ret.x0.toNat ∧
      rb_ret.x0.toNat % PAGE_SIZE = 0 ∧
      rb_ret.x0.toNat +
        Arm64.pageAlignUp
          (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat ≤
        USER_VA_LIMIT)
  · sep_frame
  · rintro ⟨hbase_min, hbase_pg, hbase_lim0⟩
    have hpg_len :
        Arm64.pageAlignUp
          (0x1000#64 * (2#64 <<< ((BitVec.ofNat 64 st.metaAllocShift).toNat % 64))).toNat =
          4096 * cnt := by
      rw [hmul_nat, pageAlignUp_mul_4096]
    rw [hpg_len] at hbase_lim0 ⊢
    have hs_ret : AllocMetaSimd25 rb0 rb_ret := by
      refine AllocMetaSimd25.of_call ?_ hcs
      exact ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    rw [hcnt_bv]
    let base := rb_ret.x0
    have hva_eq : USER_VA_LIMIT = 281474976710656 := rfl
    have hm_eq : MMAP_MIN_ADDR = 65536 := rfl
    have hcnt_ge' : 2 ≤ cnt := hcnt_ge
    have hcnt_le' : cnt ≤ 16777216 := by dsimp only [cnt]; omega
    sym_steps 1
    sym_branch hcmn
    · -- Impossible `MAP_FAILED` (`base + 1 == 0`) since `base + 4096 * cnt ≤ USER_VA_LIMIT < 2^64 - 1`:
      exfalso
      have hpow_va : (281474976710656 : Nat) + 1 < 2 ^ 64 := by decide
      have hlt : base.toNat + 1 < 2 ^ 64 := by dsimp only [base]; omega
      have hadd_nz : base + 1#64 ≠ 0#64 := by
        intro hz
        have hzn : (base + 1#64).toNat = 0 := by rw [hz]; rfl
        rw [BitVec.toNat_add] at hzn
        change (base.toNat + 1) % 2 ^ 64 = 0 at hzn
        rw [Nat.mod_eq_of_lt hlt] at hzn
        omega
      exact absurd (eq_of_beq hcmn) hadd_nz
    · -- Success path `0x178 .. 0x1a4` -> `0x29c` -> `0x224`:
      clear hcmn
      let p := base + 0x1000#64
      have hpow_va : (281474976710656 : Nat) + 4096 < 2 ^ 64 := by decide
      have hp_nat : p.toNat = base.toNat + 4096 := by
        dsimp only [p, base]
        rw [BitVec.toNat_add]
        change (rb_ret.x0.toNat + 4096) % 2 ^ 64 = rb_ret.x0.toNat + 4096
        exact Nat.mod_eq_of_lt (by omega)
      have hp_pg : p.toNat % 4096 = 0 := by
        have hb4096 : base.toNat % 4096 = 0 := hbase_pg
        rw [hp_nat]; omega
      have hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat := by
        have hm : Pure.PURE_MMAP_MIN_ADDR = 65536 := rfl
        dsimp only [base] at hp_nat
        omega
      have hp_lim : p.toNat + 4096 + 4096 * (cnt - 2) ≤ Pure.PURE_USER_VA_LIMIT := by
        have hu : Pure.PURE_USER_VA_LIMIT = 281474976710656 := rfl
        dsimp only [base] at hp_nat
        omega
      sym_steps 7
      have hand0 : (rb_ret.x0 + 0x1000#64) &&& 0xfff#64 = 0#64 := page_aligned_and_4095 hp_pg
      rw [hand0, ubfm_lsr12_4096]
      sym_steps 2
      have hcset0 :
          BitVec.zeroExtend 64
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := rfl
      rw [hcset0]
      have hmerge28 :
          (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full 0#64 ∗
            ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full
              (BitVec.ofNat 64 st.metaAllocShift)) =
            ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
              (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) :=
        (h28_split (BitVec.ofNat 64 0) _).symm
      sep_rw [hmerge28]
      sym_steps 3
      sym_branch hcbnz29c
      have hcnt_mul_eq : 4096 * cnt = 4096 + (4096 + 4096 * (cnt - 2)) := by omega
      have hprot_guard :
          protNoneRange base (4096 * cnt) =
            (protNoneRange base 4096 ∗ protNoneRange p (4096 + 4096 * (cnt - 2))) := by
        rw [hcnt_mul_eq]
        exact protNoneRange_add (by omega)
      have h22_val :
          (BitVec.ofNat 64 cnt - 1#64) * 1#64 = BitVec.ofNat 64 ((cnt - 2) + 1) := by
        have hcnt_eq : cnt - 1 = (cnt - 2) + 1 := by omega
        rw [← hcnt_bv, hsub_bv, BitVec.mul_one, hcnt_eq]
      have hsh1_val :
          BitVec.ofNat 64 st.metaAllocShift + 1#64 = BitVec.ofNat 64 (st.metaAllocShift + 1) :=
        hadd_sh
      have hsh_lb_new :
          0 < st.metaAllocShift + 1 →
            2 ^ ((st.metaAllocShift + 1) + 1) - 2 - 2 * (st.metaAllocShift + 1) ≤
              (Pure.mprotectMetaCount st.metaAreas + (if false then 1 else 0)) + (cnt - 2) := by
        intro _
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hpow_step : 2 ^ ((st.metaAllocShift + 1) + 1) = 2 ^ (st.metaAllocShift + 1) + cnt := by
          dsimp only [cnt]
          rw [Nat.pow_succ]; omega
        by_cases h0 : st.metaAllocShift = 0
        · dsimp only [cnt]
          rw [h0]
          omega
        · have hlb0 := hsh_lb (by omega)
          rw [hav0] at hlb0
          have hge2 := pow2_succ_ge_two_mul st.metaAllocShift
          dsimp only [cnt] at hpow_step ⊢
          omega
      let rb_224 :=
        { etaRegs rb_ret with sp := sp', x0 := 1#64,
                              x1 := BitVec.ofNat 64 (st.metaAllocShift + 1),
                              x2 := BitVec.ofNat 64 st.metaAllocShift,
                              x19 := (etaRegs rb).x19,
                              x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                              x21 := p,
                              x22 := BitVec.ofNat 64 ((cnt - 2) + 1),
                              x23 := pl.atomAddr malloc_contextAtomId,
                              x24 := 0x1000#64,
                              x25 := (etaRegs rb).x25, x26 := (etaRegs rb).x26,
                              x27 := (etaRegs rb).x27, x28 := (etaRegs rb).x28,
                              x29 := (etaRegs rb).x29,
                              pstate := logicalPState 0#64 }
      have hs25_224 : AllocMetaSimd25 rb0 rb_224 :=
        ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
          hs_ret.d8_eq, hs_ret.d9_eq, hs_ret.d10_eq, hs_ret.d11_eq,
          hs_ret.d12_eq, hs_ret.d13_eq, hs_ret.d14_eq, hs_ret.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_mprotect_at_224 (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (rb := rb_224)
          (p := p) (fromMmap := false) (oldAvailBrk := p)
          (newAvailAreas := cnt - 2) (newShift := st.metaAllocShift + 1)
          (newCtxBrk := -1#64) (newBrkCur := st.brkCur) (slotsBudget' := slotsBudget - 2)
          hpl hsp0 hsp_bound hs25_224 (by rw [hmca]) rfl rfl
          hinv hinit hring havc0 hp_pg hp_min hp_lim (by omega) hbrk_ge (by omega)
          (by decide) (fun hne => absurd rfl hne)
          hsh_lb_new hphys_ge (Nat.le_refl _) (by omega) hphys_cap)
      rw [h22_val, hsh1_val, hprot_guard]
      dsimp only [rb_224, etaRegs, sp', p, base, ctxAddr]
      simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]
      unfold allocMetaSlowCtxMutSep
      rw [hmca]
      refine entails_drop_left
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
          ⌜MMAP_MIN_ADDR ≤ rb_ret.x0.toNat ∧
            rb_ret.x0.toNat % PAGE_SIZE = 0 ∧
            rb_ret.x0.toNat + 4096 * cnt ≤ USER_VA_LIMIT⌝ ∗
          protNoneRange rb_ret.x0 4096 ∗
          anonRange rb_ret.x0 (4096 * cnt)) _ _ (by ac_rfl)

/-! ## 3. Cut-Point G2 (`0x130 .. 0x140` -> `0x144`): Disable `brk` & Fall Back to `mmap` -/

/-- Steps `__malloc_alloc_meta+0x130 .. 0x140` (`avail_meta_areas = 0`), storing `ctx.brk := -1`
    and falling through to `allocMeta_mmap_fallback` at `0x144`. -/
theorem allocMeta_brk_disable {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {deps : MallocngCoreDepsIfaceAt vg onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {oldCtxBrk : BitVec 64}
    {physBudget slotsBudget : Nat}
    (hpl : MallocngPlacement pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x130#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk oldCtxBrk ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have h28_al : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 40 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h28_bnd : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 40 8 hpl.ctx_bound (by decide)
  have h398_al : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 920 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h398_bnd : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 920 8 hpl.ctx_bound (by decide)
  have h28_split :
      ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) =
        (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full 0#64 ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full
            (BitVec.ofNat 64 st.metaAllocShift)) := by
    have hl : (leBytes64 (BitVec.ofNat 64 0)).length = 8 := length_leBytes64 _
    have hl2 : (leBytes64 (BitVec.ofNat 64 st.metaAllocShift)).length = 8 := length_leBytes64 _
    have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x28#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 0))
      (bs2 := leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) (by rw [hl, hl2]; decide)
    have hadd : (pl.atomAddr malloc_contextAtomId + 0x28#64) +
        BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 0)).length =
        pl.atomAddr malloc_contextAtomId + 0x30#64 := by
      rw [hl, BitVec.add_assoc]; rfl
    rw [happ, hadd]; rfl
  have hcode :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        CodeAtomLoaded malloc_alloc_metaAtom pl := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hcode) ?_
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  unfold allocMetaSlowCtxMutSep
  dsimp only [ctxAddr]
  rw [hmca, h28_split, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_steps 3
  sym_branch hcbnz
  have hm1 : BitVec.ofNat 64 (2 ^ 64 - 1) = (-1#64 : BitVec 64) := rfl
  rw [hm1]
  let rb2 := { etaRegs rb with sp := sp', x0 := pl.atomAddr malloc_contextAtomId,
                               x1 := 0#64, x2 := -1#64,
                               x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                               x24 := 0x1000#64 }
  have hs25_2 : AllocMetaSimd25 rb0 rb2 :=
    ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
      hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
      hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
  refine Reaches.mono_pre ?_
    (allocMeta_mmap_fallback (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
      (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (rb := rb2)
      hpl hsp0 hsp_bound hs25_2 (by rw [hmca]) rfl
      hinv hinit hring havc0 hav0 hphys_ge hslots_ge hphys_cap hmguard)
  dsimp only [rb2, etaRegs, sp', ctxAddr]
  unfold allocMetaSlowCtxMutSep
  have hbv0 : BitVec.ofNat 64 0 = 0#64 := rfl
  rw [hmca, h28_split, hbv0]
  exact Entails.trans (sepConj_elim_right _ _) (Entails.of_eq (by ac_rfl))

/-! ## 4. Cut-Point G3 (`0x1fc .. 0x20c` -> `0x2a0`): `SYS_brk` Success Merge -/

/-- Steps `__malloc_alloc_meta+0x1fc .. 0x20c` -> `0x2a0`: sets `avail_meta_areas = 1` and
    `ctx.brk = newBrkCur`, then chains into `allocMeta_link_new_area`. -/
theorem allocMeta_brk_at_1fc {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p oldCtxBrk newBrkCur : BitVec 64}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx21 : rb.x21 = p)
    (hx22 : rb.x22 = newBrkCur)
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hbrk_pg : newBrkCur.toNat % 4096 = 0)
    (hbrk_nz : newBrkCur ≠ 0#64)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x1fc#64)
      (ctx ∗ regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit p 4096 ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk oldCtxBrk ∗
        brkOwn st.brkStart newBrkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget' ∗
        vaSlotsAt vg slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hsh_le : st.metaAllocShift ≤ 24 := hinv.2.2.2.1
  have hsh_lb : 0 < st.metaAllocShift →
      2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift ≤
        Pure.mprotectMetaCount st.metaAreas + st.availMetaAreas :=
    hinv.shift_area_lb
  have h28_al : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 40 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h28_bnd : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 40 8 hpl.ctx_bound (by decide)
  have h398_al : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 920 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h398_bnd : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 920 8 hpl.ctx_bound (by decide)
  have h28_split : ∀ a b : BitVec 64,
      ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full (leBytes64 a ++ leBytes64 b) =
        (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full a ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full b) := by
    intro a b
    have hl : (leBytes64 a).length = 8 := length_leBytes64 a
    have hl2 : (leBytes64 b).length = 8 := length_leBytes64 b
    have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x28#64) (dq := .full)
      (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by rw [hl, hl2]; decide)
    have hadd : (pl.atomAddr malloc_contextAtomId + 0x28#64) + BitVec.ofNat 64 (leBytes64 a).length =
        pl.atomAddr malloc_contextAtomId + 0x30#64 := by
      rw [hl, BitVec.add_assoc]; rfl
    rw [happ, hadd]; rfl
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := p, x22 := newBrkCur, x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx21, ← hx22, ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  unfold allocMetaSlowCtxMutSep
  dsimp only [ctxAddr]
  rw [hmca, h28_split, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_steps 4
  let rb2 := { etaRegs rb with sp := sp', x0 := 1#64, x1 := pl.atomAddr malloc_contextAtomId,
                               x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                               x21 := p, x22 := newBrkCur, x24 := 0x1000#64 }
  have hs25_2 : AllocMetaSimd25 rb0 rb2 :=
    ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
      hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
      hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
  have hprot0 : emp = protNoneRange (p + 4096#64) (4096 * 0) := by simp
  have hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by
    have := maxHeapPhysInit_le_max vg
    omega
  refine Reaches.mono_pre ?_
    (allocMeta_link_new_area (vg := vg) (ctx := ctx) (rb := rb2)
      (p := p) (oldAvailBrk := st.availMetaAreaBrk) (fromMmap := false)
      (newAvailAreas := 0) (newShift := st.metaAllocShift)
      (newCtxBrk := newBrkCur) (newBrkCur := newBrkCur)
      (physBudget' := physBudget') (slotsBudget' := slotsBudget')
      hpl hcode hsp0 hsp_bound hs25_2 (by rw [hmca]) rfl
      hinv hinit hring havc0 hp_pg hp_min (by omega) hsh_le hbrk_ge hbrk_le hbrk_nz
      (fun _ => ⟨rfl, hbrk_pg⟩) hphys_new
      (fun hpos => by have := hsh_lb hpos; simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      hphys_eq hslots_lo hslots_hi hphys_cap')
  rw [ubfm_lsr12_4096]
  dsimp only [rb2, etaRegs, sp', ctxAddr]
  unfold allocMetaSlowCtxMutSep
  have hbv1 : BitVec.ofNat 64 (0 + 1) = 1#64 := rfl
  rw [hmca, h28_split, hbv1, ← hprot0]
  simp only [Bool.false_eq_true, ↓reduceIte, emp_sepConj]
  exact Entails.of_eq (by ac_rfl)

end VerifiedLibraries.Mallocng
end
