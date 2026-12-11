/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaInit
public import VerifiedLibraries.Mallocng.Proofs.AllocMetaGrow

/-!
# Top-Level Verification of `__malloc_alloc_meta` (`VerifiedLibraries.Mallocng.Proofs.AllocMeta`)

Combines:
- `AllocMetaFast` (`allocMetaSpec`, epilogue, `avail_meta` tail carve, `free_meta_head` ring pop),
- `AllocMetaInit` (`AT_RANDOM` `auxv` scan & `secret` initialization when `init_done == 0`),
- `AllocMetaSlow` / `AllocMetaMmap` / `AllocMetaGrow` (`mprotect` unsealing, `SYS_brk` + guard
  `mmap`, and anonymous `PROT_NONE` `mmap` fallback),

to prove `malloc_alloc_meta_atom_ok` and `@[fn_spec "__malloc_alloc_meta"] malloc_alloc_meta_sym_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Post-Init Dispatch at `0x1c` (`free_meta_head` / `avail_meta_count` / Slow Path) -/

private theorem stack80_split (sp' : BitVec 64) :
    ptsToUninit sp' 80 =
      (ptsToUninit sp' 16 ∗
        ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsToUninit (sp' + 0x20#64) 48) := by
  have h : (80 : Nat) = 16 + (16 + 48) := rfl
  rw [h, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗
    ptsToUninit (sp' + 0x10#64) 16 ∗
    ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 48) = _
  rw [a1]

/-- Steps `__malloc_alloc_meta+0x1c .. 0x24` (`init_done == 1`), dispatching to:
    - `allocMeta_pop_free` (`0x28`) if `freeMetaRing = m :: rest`,
    - `allocMeta_carve_avail` (`0x264`) if `freeMetaRing = []` and `0 < availMetaCount`,
    - `allocMeta_slow` (`0xe4`) if `freeMetaRing = []` and `availMetaCount = 0`. -/
theorem allocMeta_at_1c {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
    (hf : AllocMetaFrame rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x1c#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp'
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have h10_al : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 16 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h10_bnd : (pl.atomAddr malloc_contextAtomId + 0x10#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 16 8 hpl.ctx_bound (by decide)
  have h20_al : (pl.atomAddr malloc_contextAtomId + 0x20#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 32 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h20_bnd : (pl.atomAddr malloc_contextAtomId + 0x20#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 32 8 hpl.ctx_bound (by decide)
  have h18_split :
      ptsTo (pl.atomAddr malloc_contextAtomId + 0x18#64) .full
          (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) =
        (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x18#64) .full st.availMeta ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x20#64) .full
            (BitVec.ofNat 64 st.availMetaCount)) := by
    have hl : (leBytes64 st.availMeta).length = 8 := length_leBytes64 _
    have hl2 : (leBytes64 (BitVec.ofNat 64 st.availMetaCount)).length = 8 := length_leBytes64 _
    have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x18#64) (dq := .full)
      (bs1 := leBytes64 st.availMeta)
      (bs2 := leBytes64 (BitVec.ofNat 64 st.availMetaCount)) (by rw [hl, hl2]; decide)
    have hadd : (pl.atomAddr malloc_contextAtomId + 0x18#64) +
        BitVec.ofNat 64 (leBytes64 st.availMeta).length =
        pl.atomAddr malloc_contextAtomId + 0x20#64 := by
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
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) } := by
    dsimp only [etaRegs, sp']
    rw [← hf.sp_eq, ← hx20', ← AtomSep.SimdRegs.eta_eq rb.simd]
  unfold allocMetaStateSepAt
  rw [mallocCtxSep_eq_arrays, hmca, h18_split, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_step
  sym_branch hcbz19
  · -- `free_meta_head == 0` -> `0x25c`:
    have hring_nil : st.freeMetaRing = [] := by
      cases hr : st.freeMetaRing with
      | nil => rfl
      | cons m rest =>
        exfalso
        have hm_ne0 : m ≠ 0#64 :=
          (hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 m (by rw [hr]; simp)).1
        rw [hr] at hcbz19
        exact hm_ne0 (by revert hcbz19; simp [List.headD])
    sym_steps 1
    sym_branch hcbz_avc
    · -- `avail_meta_count == 0` -> `0xe4` (`allocMeta_slow`):
      let rb_e4 :=
        { etaRegs rb with sp := sp', x0 := 0#64, x1 := pl.atomAddr malloc_contextAtomId,
                          x19 := 0#64, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) }
      have hf_e4 : AllocMetaFrame rb0 rb_e4 :=
        ⟨rfl, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
          hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
          hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      have havc0_bv : BitVec.ofNat 64 st.availMetaCount = 0#64 := by
        revert hcbz_avc; simp
      have havc0 : st.availMetaCount = 0 := by
        have havc_le : st.availMetaCount ≤ 101 := hinv.2.2.1
        have hzn : (BitVec.ofNat 64 st.availMetaCount).toNat = 0 := by rw [havc0_bv]; rfl
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hzn; exact hzn
      refine Reaches.mono_pre ?_
        (allocMeta_slow (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (rb := rb_e4)
          hpl hsp0 hsp_bound hf_e4 (by rw [hmca]) (by rw [hmca])
          hinv hinit hring_nil havc0 hphys_ge hslots_ge hphys_cap hmguard)
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, h18_split, havc0_bv, hring_nil]
      dsimp only [rb_e4, etaRegs, sp', List.headD]
      exact Entails.trans (sepConj_elim_right _ _) (Entails.of_eq (by ac_rfl))
    · -- `0 < avail_meta_count` -> `0x264` (`allocMeta_carve_avail`):
      have havc_pos : 0 < st.availMetaCount := by
        cases hc : st.availMetaCount with
        | zero => rw [hc] at hcbz_avc; simp at hcbz_avc
        | succ k => omega
      let rb_264 :=
        { etaRegs rb with sp := sp', x0 := BitVec.ofNat 64 st.availMetaCount,
                          x1 := pl.atomAddr malloc_contextAtomId,
                          x19 := 0#64, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) }
      have hf_264 : AllocMetaFrame rb0 rb_264 :=
        ⟨rfl, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
          hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
          hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_carve_avail (vg := vg) (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl) (rb := rb_264)
          hpl Entails.rfl hsp0 hsp_bound hf_264 (by rw [hmca]) (by rw [hmca]) rfl
          hinv hinit hring_nil havc_pos hphys_cap)
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, h18_split, hring_nil]
      dsimp only [rb_264, etaRegs, sp', List.headD]
      exact Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _)))))
        (Entails.of_eq (by ac_rfl))
  · -- `free_meta_head != 0` -> `0x28` (`allocMeta_pop_free`):
    cases hr : st.freeMetaRing with
    | nil =>
      rw [hr] at hcbz19
      simp [List.headD] at hcbz19
    | cons m rest =>
      let rb_28 :=
        { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                          x19 := m, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) }
      have hf_28 : AllocMetaFrame rb0 rb_28 :=
        ⟨rfl, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq,
          hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
          hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_pop_free (vg := vg) (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl) (rb := rb_28)
          hpl Entails.rfl hsp0 hsp_bound hf_28 (by rw [hmca]) rfl
          hinv hinit hr hphys_cap)
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, h18_split, hr]
      dsimp only [rb_28, etaRegs, sp', List.headD]
      exact Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_elim_right _ _))))
        (Entails.of_eq (by ac_rfl))

/-! ## 2. Top-Level `AbiCallOk` & `@[fn_spec "__malloc_alloc_meta"]` -/

/-- Granularity-parameterized core (non-`mremap`, non-`realloc`) `AbiCallOk` proof for
    `malloc_alloc_metaAtom`. -/
theorem malloc_alloc_meta_core_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [allocMetaSpecAt]
  apply Reaches.dupl_pers
  have hpure :
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb0 ∗
        StackBelow rb0.sp 144 ∗
        ⌜Pure.MallocngStateInv st ∧
          16384 ≤ physBudget ∧
          4 ≤ slotsBudget ∧
          4096 * st.metaAreas.length +
            (st.groups.map Pure.GroupDesc.physBytes).sum +
            physBudget ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0⌝ ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
      ⌜Pure.MallocngStateInv st ∧
        16384 ≤ physBudget ∧
        4 ≤ slotsBudget ∧
        4096 * st.metaAreas.length +
          (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 0⌝ := by
    sep_frame
  apply Reaches.assert_pure hpure
  rintro ⟨hinv, hphys_ge, hslots_ge, hphys_cap, hmguard⟩
  rw [stackBelow_split_bottom (Nat.le_refl 144)]
  apply Reaches.assert_pure (φ := 144 ≤ rb0.sp.toNat)
  · sep_frame
  · intro hsp144
    rw [← stackBelow_split_bottom (Nat.le_refl 144)]
    sym_stack_alloc 0x50
    let sp' := rb0.sp - 0x50#64
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
    have hsp_lt : sp'.toNat + 80 ≤ 2 ^ 64 := by
      have hrb_lt := rb0.sp.isLt
      have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
        dsimp only [sp']
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]
        rfl
      omega
    have hsp_bnd16 : sp'.toNat + 16 ≤ 2 ^ 64 := by omega
    have hsp_lt16 : sp'.toNat + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (by omega) hsp_lt
    have h10_sp_al : (sp' + 0x10#64).toNat % 8 = 0 := by
      rw [BitVec.toNat_add]
      change (sp'.toNat + 16) % 2 ^ 64 % 8 = 0
      rw [Nat.mod_eq_of_lt hsp_lt16]
      omega
    have h10_sp_bnd : (sp' + 0x10#64).toNat + 16 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add]
      change (sp'.toNat + 16) % 2 ^ 64 + 16 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt hsp_lt16]
      have h32 : sp'.toNat + 32 ≤ sp'.toNat + 80 := by omega
      exact Nat.le_trans h32 hsp_lt
    have h08_ctx_al : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat % 4 = 0 := by
      have h8 : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat % 8 = 0 := by
        rw [← hmca]; exact ctxAddr_off_align8 8 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
      omega
    have h08_ctx_bnd : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat + 4 ≤ 2 ^ 64 := by
      have hb : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat + 8 ≤ 2 ^ 64 := by
        rw [← hmca]; exact ctxAddr_off_bound 8 8 hpl.ctx_bound (by decide)
      omega
    have hpre :
        (StackBelow (rb0.sp - 80#64) 64 ∗
          ptsToUninit (rb0.sp - 80#64) 80 ∗
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          regsOwn rb0 ∗
          ⌜Pure.MallocngStateInv st ∧
            16384 ≤ physBudget ∧
            4 ≤ slotsBudget ∧
            4096 * st.metaAreas.length +
              (st.groups.map Pure.GroupDesc.physBytes).sum +
              physBudget ≤ maxHeapPhysInit vg ∧
            metaShiftGuardAt vg st 0⌝ ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          regsOwn rb0 ∗
          ptsToUninit (rb0.sp - 80#64) 80 ∗
          StackBelow (rb0.sp - 80#64) (144 - 80) ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget) := by
      have hcode :
          MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
            CodeAtomLoaded malloc_alloc_metaAtom pl := by
        unfold MallocngCoreCodeRodataCtx; sep_frame
      refine Entails.trans
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hcode))) ?_
      sep_frame
    refine Reaches.mono_pre hpre ?_
    have hrb0 : rb0 = etaRegs rb0 := etaRegs_eq rb0
    rw [stack80_split (rb0.sp - 80#64)]
    conv =>
      arg 3
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, hrb0]
      dsimp only [etaRegs]
    sym_steps 5
    rw [add_pageOf_lo12Of]
    sym_step
    sym_branch hcbz_init
    · -- `init_done == 0` -> `0x5c` (`allocMeta_init_secret`):
      have hinit0 : st.initDone = 0 := by
        have hle1 : st.initDone ≤ 1 := hinv.1
        cases hi : st.initDone with
        | zero => rfl
        | succ k =>
          have hk0 : k = 0 := by omega
          subst hk0; rw [hi] at hcbz_init; simp at hcbz_init
      let rb_5c :=
        { etaRegs rb0 with sp := sp', x0 := 0#64,
                           x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                           x29 := sp' }
      have hf_5c : AllocMetaFrame rb0 rb_5c :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Reaches.mono_pre ?_
        (allocMeta_init_secret (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (rb := rb_5c)
          hpl hsp0 hsp144 hf_5c (by rw [hmca]) hinv hinit0
          (fun secFinal rb1 hf1 hx20_1 =>
            allocMeta_at_1c (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
              (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
              hpl hsp0 hsp144 hf1 hx20_1 (Pure.initSecret_inv hinv hinit0 secFinal)
              rfl hphys_ge hslots_ge hphys_cap
              (metaShiftGuardAt_mono hmguard (by simp [Pure.initSecret]))))
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, hinit0]
      dsimp only [rb_5c, etaRegs, sp']
      exact Entails.trans (sepConj_elim_right _ _) (Entails.of_eq (by ac_rfl))
    · -- `init_done != 0` -> `0x1c` (`allocMeta_at_1c`):
      have hinit1 : st.initDone = 1 := by
        have hle1 : st.initDone ≤ 1 := hinv.1
        cases hi : st.initDone with
        | zero => rw [hi] at hcbz_init; simp at hcbz_init
        | succ k => omega
      let rb_1c :=
        { etaRegs rb0 with sp := sp', x0 := 1#64,
                           x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                           x29 := sp' }
      have hf_1c : AllocMetaFrame rb0 rb_1c :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine Reaches.mono_pre ?_
        (allocMeta_at_1c (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (rb := rb_1c)
          hpl hsp0 hsp144 hf_1c (by rw [hmca]) hinv hinit1 hphys_ge hslots_ge hphys_cap hmguard)
      unfold allocMetaStateSepAt
      rw [mallocCtxSep_eq_arrays, hmca, hinit1]
      dsimp only [rb_1c, etaRegs, sp']
      exact Entails.trans (sepConj_elim_right _ _) (Entails.of_eq (by ac_rfl))

/-- Granularity-parameterized `AbiCallOk` proof for `malloc_alloc_metaAtom`. -/
theorem malloc_alloc_meta_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) :=
  AbiCallOk.mono_ctx
    (MallocngCodeRodataCtx_to_core pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (malloc_alloc_meta_core_atom_ok_at deps.toCore auxvPtr pairs randPtr rand16 secureByte
      st physBudget slotsBudget hpl)

theorem malloc_alloc_meta_core_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_core_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

theorem malloc_alloc_meta_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIfaceAt vg onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpecAt vg pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_atom_ok_at deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

/-- Top-level `AbiCallOk` proof for `malloc_alloc_metaAtom` (`__malloc_alloc_meta`, `760` B). -/
theorem malloc_alloc_meta_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.atomAddr malloc_alloc_metaAtom.id)
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpec pl st physBudget slotsBudget) := by
  simpa [allocMetaSpecAt_gib64] using
    malloc_alloc_meta_atom_ok_at (vg := .gib64) deps.toAtGib64 auxvPtr pairs randPtr rand16
      secureByte st physBudget slotsBudget hpl

/-- Symbol-level `@[fn_spec "__malloc_alloc_meta"]` theorem for `__malloc_alloc_meta`. -/
@[fn_spec "__malloc_alloc_meta"]
theorem malloc_alloc_meta_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (deps : MallocngDepsIface onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat)
    (hpl : MallocngPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_alloc_meta")
      (MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (allocMetaSpec pl st physBudget slotsBudget) := by
  rw [hpl.sym_alloc_meta]
  exact malloc_alloc_meta_atom_ok deps auxvPtr pairs randPtr rand16 secureByte
    st physBudget slotsBudget hpl

end VerifiedLibraries.Mallocng
end
