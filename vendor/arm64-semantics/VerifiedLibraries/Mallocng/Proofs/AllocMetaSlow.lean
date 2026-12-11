/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaFast

/-!
# Slow-Path `meta_area` Page Allocation in `__malloc_alloc_meta` (`Proofs.AllocMetaSlow`)

Verifies `__malloc_alloc_meta+0xe4 .. +0x2f4` (`avail_meta_count == 0` slow path) across modular
cut-point theorems (`≤ 35` instructions each):
1. `allocMeta_init_new_area_at_2c4` (`0x2c4 .. 0x2f4` -> `0x26c`): initializes a fresh `4096`-byte
   `meta_area` page `p` (`check = secret`, `nslots = 101`), extracts disjointness `p ≠ ma.base`
   against existing `metaAreas`, restores spilled `x21..x24`, and chains into `allocMeta_carve_tail`.
2. `allocMeta_link_new_area` (`0x2a0 .. 0x2c0` & `0x254 .. 0x258` -> `0x2c4`): updates
   `avail_meta_area_brk`, decrements `avail_meta_areas`, and links `p` onto `meta_area_head` /
   `meta_area_tail->next`.
3. `allocMeta_mprotect_at_224` & `allocMeta_mprotect_unseal` (`0x28c .. 0x29c` -> `0x224 .. 0x234`
   -> `0x2a0`): promotes the next `PROT_NONE` page to `ptsToUninit p 4096` via `mprotect`.
4. `allocMeta_mmap_fallback` (`0x144 .. 0x1a4` -> `0x29c`), `allocMeta_brk_disable` (`0x130 .. 0x140`
   -> `0x144`), and `allocMeta_slow` (`0xe4 .. 0x20c`): `SYS_brk` growth + guard page or anonymous
   `PROT_NONE` `mmap` reservation (`2 << meta_alloc_shift` pages).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Stack, Page-Slice, & Frame Helpers -/

theorem slow_sp_offsets {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbnd : 144 ≤ sp0.toNat) :
    let sp' := sp0 - 0x50#64
    sp'.toNat % 16 = 0 ∧
    (sp' + 0x20#64).toNat % 8 = 0 ∧
    (sp' + 0x20#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp' + 0x30#64).toNat % 8 = 0 ∧
    (sp' + 0x30#64).toNat + 16 ≤ 2 ^ 64 := by
  intro sp'
  have hsp0_lt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hsp'_eq : sp'.toNat = sp0.toNat - 80 := by
    dsimp only [sp']
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ sp0.toNat; omega))]
    rfl
  have h20 : (sp' + 0x20#64).toNat = sp'.toNat + 32 := by
    rw [BitVec.toNat_add]
    change (sp'.toNat + 32) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have h30 : (sp' + 0x30#64).toNat = sp'.toNat + 48 := by
    rw [BitVec.toNat_add]
    change (sp'.toNat + 48) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, by rw [h20]; omega, by rw [h20]; omega,
    by rw [h30]; omega, by rw [h30]; omega⟩

theorem slow_stack48_split (sp' : BitVec 64) :
    ptsToUninit (sp' + 0x20#64) 48 =
      (ptsToUninit (sp' + 0x20#64) 16 ∗
        ptsToUninit (sp' + 0x30#64) 16 ∗
        ptsToUninit (sp' + 0x40#64) 16) := by
  have h1 : (48 : Nat) = 16 + (16 + 16) := rfl
  rw [h1, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + 0x20#64) + BitVec.ofNat 64 16 = sp' + 0x30#64 := by
    rw [BitVec.add_assoc]; rfl
  have a2 : (sp' + 0x30#64) + BitVec.ofNat 64 16 = sp' + 0x40#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [a1, a2]

private theorem slow_stack48_restore (sp' : BitVec 64) (v21 v22 v23 v24 : BitVec 64) :
    (ptsTo (sp' + 0x20#64) .full (leBytes64 v21 ++ leBytes64 v22) ∗
      ptsTo (sp' + 0x30#64) .full (leBytes64 v23 ++ leBytes64 v24) ∗
      ptsToUninit (sp' + 0x40#64) 16) ⊢
      |==> ptsToUninit (sp' + 0x20#64) 48 := by
  rw [slow_stack48_split sp']
  have h20 : ptsTo (sp' + 0x20#64) .full (leBytes64 v21 ++ leBytes64 v22) ⊢
      |==> ptsToUninit (sp' + 0x20#64) 16 := by
    have hl : (leBytes64 v21 ++ leBytes64 v22).length = 16 := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have h30 : ptsTo (sp' + 0x30#64) .full (leBytes64 v23 ++ leBytes64 v24) ⊢
      |==> ptsToUninit (sp' + 0x30#64) 16 := by
    have hl : (leBytes64 v23 ++ leBytes64 v24).length = 16 := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono h20 (sepConj_mono_left _ h30)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_r _ _)) ?_
  exact bupd_sepConj _ _

private theorem page4096_split (p : BitVec 64) :
    ptsToUninit p 4096 =
      (ptsToUninit p 8 ∗
        ptsToUninit (p + 8#64) 8 ∗
        ptsToUninit (p + 16#64) 4 ∗
        ptsToUninit (p + 20#64) 4 ∗
        ptsToUninit (p + 24#64) 16 ∗
        ptsToUninit (p + 40#64) 24 ∗
        ptsToUninit (p + 64#64) 4000 ∗
        ptsToUninit (p + 4064#64) 32) := by
  have h : (4096 : Nat) = 8 + (8 + (4 + (4 + (16 + (24 + (4000 + 32)))))) := rfl
  rw [h,
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide), ptsToUninit_add (by decide),
    ptsToUninit_add (by decide)]
  have a1 : (p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have a2 : (p + 16#64) + BitVec.ofNat 64 4 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have a3 : (p + 20#64) + BitVec.ofNat 64 4 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have a4 : (p + 24#64) + BitVec.ofNat 64 16 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
  have a5 : (p + 40#64) + BitVec.ofNat 64 24 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have a6 : (p + 64#64) + BitVec.ofNat 64 4000 = p + 4064#64 := by rw [BitVec.add_assoc]; rfl
  change (ptsToUninit p 8 ∗
    ptsToUninit (p + 8#64) 8 ∗
    ptsToUninit ((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) 4 ∗
    ptsToUninit (((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) 4 ∗
    ptsToUninit ((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) 16 ∗
    ptsToUninit (((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) 24 ∗
    ptsToUninit ((((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 24) 4000 ∗
    ptsToUninit (((((((p + BitVec.ofNat 64 8) + BitVec.ofNat 64 8) + BitVec.ofNat 64 4) + BitVec.ofNat 64 4) + BitVec.ofNat 64 16) + BitVec.ofNat 64 24) + BitVec.ofNat 64 4000) 32) = _
  rw [a1, a2, a3, a4, a5, a6]

private theorem page_off_geom {p : BitVec 64} (off sz : Nat)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_lim : p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT)
    (hoff : off + sz ≤ 4096) :
    (p + BitVec.ofNat 64 off).toNat = p.toNat + off ∧
    (p + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  have _ := hp_pg
  have h1 : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : p.toNat + off < 2 ^ 64)]
  exact ⟨h1, by omega⟩

private theorem ptsToU64_disjoint_metaAreas {secret : BitVec 64} {p : BitVec 64}
    (areas : List Pure.MetaAreaDesc) :
    (ptsToU64 p .full secret ∗ sepList (metaAreaSep secret) areas) ⊢
      ⌜∀ ma ∈ areas, p ≠ ma.base⌝ := by
  induction areas with
  | nil =>
    exact Entails.trans (affine_elim _) (pure_intro (fun _ h => by cases h))
  | cons hd tl ih =>
    rw [sepList_cons]
    have hhead : (ptsToU64 p .full secret ∗ metaAreaSep secret hd) ⊢ ⌜p ≠ hd.base⌝ := by
      by_cases heq : p = hd.base
      · rw [heq]
        unfold metaAreaSep ptsToU64
        have hdisj :
            (ptsTo hd.base .full (leBytes64 secret) ∗ ptsTo hd.base .full (leBytes64 secret)) ⊢ ⌜False⌝ :=
          ptsTo_disjoint_full (by rw [length_leBytes64]; decide) (by rw [length_leBytes64]; decide)
        refine Entails.trans ?_ (Entails.trans hdisj (false_elim _))
        sep_frame
      · exact Entails.trans (affine_elim _) (pure_intro heq)
    -- Duplicate the pure inequality via `assert_pure` / persistence:
    have h1 : (ptsToU64 p .full secret ∗ metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ⊢
        ⌜p ≠ hd.base⌝ := by
      refine Entails.trans ?_ hhead
      sep_frame
    have h2 : (ptsToU64 p .full secret ∗ metaAreaSep secret hd ∗ sepList (metaAreaSep secret) tl) ⊢
        ⌜∀ ma ∈ tl, p ≠ ma.base⌝ := by
      refine Entails.trans ?_ ih
      sep_frame
    refine Entails.trans (sepAnd_intro h1 h2) ?_
    rw [← pers_pure (p ≠ hd.base), ← pers_pure (∀ ma ∈ tl, p ≠ ma.base), pers_and_eq_sepConj,
      pers_pure, pers_pure, pure_sepConj_pure]
    exact Entails.trans (pure_elim (fun ⟨hne, htl⟩ => pure_intro (by
      intro ma hma
      rcases List.mem_cons.mp hma with rfl | hmem
      · exact hne
      · exact htl ma hmem))) Entails.rfl

/-- Opaque bundle of `mallocCtxSep` + `ErrnoOwn` + `freeMetaRing` untouched during slow-path
    allocation (`0xe4 .. 0x2c4`). -/
@[irreducible] def allocMetaSlowFrameSep (ctxAddr : BitVec 64)
    (st : Pure.MallocngState) : SepProp :=
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  mallocCtxArraysSep ctxAddr st ∗
  ErrnoOwn ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx

/-- Opaque bundle of the 5 spilled stack slots (`sp' .. sp'+0x40`) untouched during slow-path
    page allocation (`0xe4 .. 0x2c4`). `StackBelow` stays outside for `sym_call`. -/
@[irreducible] def allocMetaSlowStackSep (sp' : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsToUninit (sp' + 0x40#64) 16

/-- Opaque bundle of the 6 `ctx` fields mutated or read during slow-path `meta_area` growth. -/
@[irreducible] def allocMetaSlowCtxMutSep (ctxAddr : BitVec 64)
    (secret : BitVec 64) (availAreas shift : Nat)
    (head tail availBrk ctxBrk : BitVec 64) : SepProp :=
  ptsToU64 ctxAddr .full secret ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 availAreas) ++ leBytes64 (BitVec.ofNat 64 shift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full head ∗
  ptsToU64 (ctxAddr + 0x40#64) .full tail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full availBrk ∗
  ptsToU64 (ctxAddr + 0x398#64) .full ctxBrk

theorem allocMetaStateSep_eq_slowFrame {vg : VaGranularity} (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) :
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret st.availMetaAreas st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
        brkOwn st.brkStart st.brkCur ∗
        protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget) := by
  intro ctxAddr
  unfold allocMetaStateSepAt allocMetaSlowFrameSep allocMetaSlowCtxMutSep
  rw [mallocCtxSep_eq_arrays]
  sep_perm

/-! ## 2. Cut-Points S1–S2 (`0x2a0 .. 0x2f4` & `0x224 .. 0x234`) -/

/-- Steps `__malloc_alloc_meta+0x2c4 .. 0x2f4` -> `0x26c`: initializes `p->check = secret` and
    `p->nslots = 101`, extracts `p ≠ ma.base` for all existing `metaAreas`, restores `x21..x24`,
    and chains into `allocMeta_carve_tail`. -/
theorem allocMeta_init_new_area_at_2c4 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64}
    {updatedOldAreas : List Pure.MetaAreaDesc}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx21 : rb.x21 = p)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 24)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg)
    (hareas_eq :
      let newMa : Pure.MetaAreaDesc :=
        { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }
      (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
        updatedOldAreas ++ [newMa])
    (hareas_bases : updatedOldAreas.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    let st' := Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x2c4#64)
      (ctx ∗ regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit p 4096 ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret newAvailAreas newShift
          st'.metaAreaHead st.metaAreaTail (p + 4096#64) newCtxBrk ∗
        brkOwn st.brkStart newBrkCur ∗
        protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
        sepList (metaAreaSep st.secret) updatedOldAreas ∗
        physMem physBudget' ∗
        (if fromMmap then vaSlotsAt vg 2 else emp) ∗
        vaSlotsAt vg slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr st'
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  rcases slow_sp_offsets hsp0 hsp_bound with ⟨hsp_al, h20_al, h20_bnd, h30_al, h30_bnd⟩
  have hctx_al : (pl.atomAddr malloc_contextAtomId).toNat % 8 = 0 := by
    rw [← hmca]; exact hpl.ctx_align
  have hctx_bnd : (pl.atomAddr malloc_contextAtomId).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]
    have := ctxAddr_off_bound 0 8 hpl.ctx_bound (by decide)
    simpa using this
  have h40_al : (pl.atomAddr malloc_contextAtomId + 0x40#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 64 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h40_bnd : (pl.atomAddr malloc_contextAtomId + 0x40#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 64 8 hpl.ctx_bound (by decide)
  have hp_al8 : p.toNat % 8 = 0 := by omega
  have hp_bnd8 : p.toNat + 8 ≤ 2 ^ 64 := by
    have : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    omega
  have hp16_geom := page_off_geom 16 4 hp_pg (by omega) (by decide)
  have hp16_al4 : (p + 0x10#64).toNat % 4 = 0 := by
    change (p + BitVec.ofNat 64 16).toNat % 4 = 0
    rw [hp16_geom.1]; omega
  have hp16_bnd4 : (p + 0x10#64).toNat + 4 ≤ 2 ^ 64 := hp16_geom.2
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := p } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx21, ← AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [ctxAddr]
  unfold allocMetaSlowStackSep allocMetaSlowCtxMutSep
  rw [hmca, page4096_split p, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_steps 5
  -- At `0x2dc`, `[p]` holds `ptsToU64 p .full st.secret`; extract `∀ ma ∈ updatedOldAreas, p ≠ ma.base`!
  apply Reaches.assert_pure (φ := ∀ ma ∈ updatedOldAreas, p ≠ ma.base)
  · refine Entails.trans ?_
      (ptsToU64_disjoint_metaAreas (secret := st.secret) (p := p) updatedOldAreas)
    change _ ⊢ ptsTo p .full (leBytes64 st.secret) ∗ _
    sep_frame
  · intro hfresh_upd
    have hp_fresh : ∀ ma ∈ st.metaAreas, p ≠ ma.base := by
      intro ma hma
      have hmem_base : ma.base ∈ st.metaAreas.map Pure.MetaAreaDesc.base :=
        List.mem_map_of_mem hma
      rw [← hareas_bases] at hmem_base
      rcases List.mem_map.mp hmem_base with ⟨ma', hma', hbase_eq⟩
      rw [← hbase_eq]
      exact hfresh_upd ma' hma'
    have hpost : AllocMetaPostPure st st' (p + 24#64) :=
      Pure.appendMetaArea_post (vgTag := vgToTag vg) hinv hinit hring hp_pg hp_min hp_lim hp_fresh
        hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf hphys_new hsh_lb_new
    sym_steps 7
    have h101_64 : BitVec.zeroExtend 64 (BitVec.truncate 32 101#64) = 101#64 := rfl
    have h101_32 : BitVec.truncate 32 101#64 = 101#32 := rfl
    rw [h101_64, h101_32]
    let rb_end := { etaRegs rb with sp := sp', x0 := 100#64,
                                    x1 := pl.atomAddr malloc_contextAtomId,
                                    x2 := p, x3 := 101#64,
                                    x19 := p + 0x18#64,
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := rb0.x21, x22 := rb0.x22,
                                    x23 := rb0.x23, x24 := rb0.x24 }
    have hf_end : AllocMetaFrame rb0 rb_end :=
      ⟨rfl, rfl, rfl, rfl, rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    let newMa : Pure.MetaAreaDesc :=
      { base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }
    have hnewMa_sep : metaAreaSep st.secret newMa =
        (ptsTo p .full (leBytes64 st.secret) ∗
          ptsToUninit (p + 8#64) 8 ∗
          ptsTo (p + 0x10#64) .full (leBytes32 0x65#32) ∗
          ptsToUninit (p + 20#64) 4 ∗
          ptsToUninit (p + 64#64) 4000 ∗
          ptsToUninit (p + 4064#64) 32 ∗
          (if fromMmap then vaSlotsAt vg 2 else emp)) := by
      unfold metaAreaSep ptsToU64 ptsToU32
      dsimp only [newMa, Pure.META_AREA_NSLOTS]
      rw [metaAreaVg_vgToTag]; rfl
    have hm16 : (p + 24#64) + 16#64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    have hm40 : st'.availMeta = (p + 24#64) + 40#64 := by
      rw [BitVec.add_assoc]; rfl
    have hlen_st' : st'.metaAreas.length = st.metaAreas.length + 1 := by
      rw [hareas_eq, List.length_append, List.length_singleton]
      have hlen_upd : updatedOldAreas.length = st.metaAreas.length := by
        have := congrArg List.length hareas_bases
        simpa using this
      rw [hlen_upd]
    have hphys_cap_st' : 4096 * st'.metaAreas.length +
        (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
      rw [hlen_st']; exact hphys_cap'
    let tailRest : SepProp :=
      ctx ∗ regsOwn rb_end ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit (p + 24#64) 16 ∗
        ptsToUninit ((p + 24#64) + 16#64) 24 ∗
        allocMetaSlowFrameSep (pl.atomAddr malloc_contextAtomId) st ∗
        allocMetaSlowCtxMutSep (pl.atomAddr malloc_contextAtomId) st'.secret
          st'.availMetaAreas st'.metaAllocShift st'.metaAreaHead st'.metaAreaTail
          st'.availMetaAreaBrk st'.ctxBrk ∗
        brkOwn st'.brkStart st'.brkCur ∗
        protNoneRange st'.availMetaAreaBrk (4096 * st'.availMetaAreas) ∗
        sepList (metaAreaSep st'.secret) st'.metaAreas ∗
        physMem physBudget' ∗
        vaSlotsAt vg slotsBudget'
    refine Reaches.mono_pre
      (P' := (ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
        ptsToUninit (sp' + 0x40#64) 16) ∗ tailRest) ?_ ?_
    · have hsep_app : sepList (metaAreaSep st'.secret) st'.metaAreas =
          (sepList (metaAreaSep st.secret) updatedOldAreas ∗ metaAreaSep st.secret newMa) := by
        change sepList (metaAreaSep st.secret) st'.metaAreas = _
        rw [hareas_eq, sepList_append, sepList_cons, sepList_nil, sepConj_emp]
      dsimp only [tailRest, rb_end, etaRegs]
      unfold allocMetaSlowCtxMutSep
      rw [hm16, hsep_app, hnewMa_sep]
      dsimp only [st', Pure.appendMetaAreaState]
      exact Entails.of_eq (by ac_rfl)
    · refine Reaches.bupd_left (Q := ptsToUninit (sp' + 0x20#64) 48 ∗ tailRest)
        (Entails.trans (sepConj_mono_left tailRest
          (slow_stack48_restore sp' rb0.x21 rb0.x22 rb0.x23 rb0.x24)) (bupd_frame_r _ _)) ?_
      have hstep_slow :
          AllocMetaStepOutcome false st st' physBudget slotsBudget physBudget' slotsBudget' :=
        Or.inr ⟨rfl, hlen_st', rfl, rfl, by omega, by omega, hslots_lo, hslots_hi, hring, havc0, hphys_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_carve_tail (vg := vg) (m := p + 0x18#64) (st' := st') (physBudget' := physBudget')
          (slotsBudget' := slotsBudget')
          (oldAvailMeta := st.availMeta) (oldAvailCount := BitVec.ofNat 64 st.availMetaCount)
          hpl hcode hsp0 hsp_bound hf_end (by rw [hmca]) rfl rfl hm40 hpost
          (by omega) (by omega) hslots_lo hslots_hi hphys_cap_st' hstep_slow)
      have harr_eq : mallocCtxArraysSep (pl.atomAddr malloc_contextAtomId) st =
          mallocCtxArraysSep (pl.atomAddr malloc_contextAtomId) st' :=
        mallocCtxArraysSep_congr _ rfl rfl rfl rfl rfl rfl
      dsimp only [tailRest, sp']
      unfold allocMetaSlowFrameSep allocMetaSlowCtxMutSep
      rw [hmca, harr_eq]
      dsimp only [st', Pure.appendMetaAreaState]
      exact Entails.of_eq (by ac_rfl)

/-- Steps `__malloc_alloc_meta+0x2a0 .. 0x2c0` & `0x254 .. 0x258` -> `0x2c4`, linking a fresh
    `4096`-byte `meta_area` page `p` (`rb.x21 = p`) onto `st.metaAreas`. -/
theorem allocMeta_link_new_area {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat}
    {p oldAvailBrk : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx21 : rb.x21 = p)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 24)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hphys_new : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_eq : 4096 + physBudget' = physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap' : 4096 * (st.metaAreas.length + 1) +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x2a0#64)
      (ctx ∗ regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        ptsToUninit p 4096 ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
          st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
        brkOwn st.brkStart newBrkCur ∗
        protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget' ∗
        (if fromMmap then vaSlotsAt vg 2 else emp) ∗
        vaSlotsAt vg slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have h28_al : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 40 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h28_bnd16 : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 16 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 40 16 hpl.ctx_bound (by decide)
  have h28_bnd8 : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 8 ≤ 2 ^ 64 := by omega
  have h38_al : (pl.atomAddr malloc_contextAtomId + 0x38#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 56 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h38_bnd : (pl.atomAddr malloc_contextAtomId + 0x38#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 56 8 hpl.ctx_bound (by decide)
  have h40_al : (pl.atomAddr malloc_contextAtomId + 0x40#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 64 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h40_bnd : (pl.atomAddr malloc_contextAtomId + 0x40#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 64 8 hpl.ctx_bound (by decide)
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
  have hsub1 : BitVec.ofNat 64 (newAvailAreas + 1) - 1#64 = BitVec.ofNat 64 newAvailAreas := by
    have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
    have h1 : (BitVec.ofNat 64 (newAvailAreas + 1)).toNat = newAvailAreas + 1 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h2 : (BitVec.ofNat 64 newAvailAreas).toNat = newAvailAreas := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    have h3 : (1#64 : BitVec 64).toNat = 1 := rfl
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h3, h1]; omega)), h1, h2, h3]
    omega
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := p } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx21, ← AtomSep.SimdRegs.eta_eq rb.simd]
  dsimp only [ctxAddr]
  unfold allocMetaSlowCtxMutSep
  rw [hmca, h28_split, hrb]
  sym_step
  rw [add_pageOf_lo12Of]
  sym_steps 6
  rw [hsub1]
  -- Extract the `metaAreas` / `metaAreaTail` invariants from `hinv`:
  have hinv_copy := hinv
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hemp_iff, hlast_wf, _, hma_geom, _⟩ := hinv_copy
  cases hgl : st.metaAreas.getLast? with
  | none =>
    have hemp : st.metaAreas = [] := List.getLast?_eq_none_iff.mp hgl
    have htail0 : st.metaAreaTail = 0#64 := hemp_iff.mp hemp
    rw [htail0]
    sym_branch hcbz
    sym_steps 2
    let rb2 := { etaRegs rb with sp := sp', x0 := pl.atomAddr malloc_contextAtomId,
                                 x1 := BitVec.ofNat 64 newAvailAreas, x2 := 0#64,
                                 x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                 x21 := p }
    have hs25_2 : AllocMetaSimd25 rb0 rb2 :=
      ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    have hareas_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
          [] ++ [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }] := by
      dsimp only [Pure.appendMetaAreaState]
      rw [hgl]; rfl
    have hhead_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreaHead = p := by
      dsimp only [Pure.appendMetaAreaState]
      rw [htail0]; rfl
    refine Reaches.mono_pre ?_
      (allocMeta_init_new_area_at_2c4 (vg := vg) (updatedOldAreas := [])
        hpl hcode hsp0 hsp_bound hs25_2 (by rw [hmca]) rfl
        hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf
        hphys_new hsh_lb_new hphys_eq hslots_lo hslots_hi hphys_cap'
        hareas_eq (by rw [hemp]))
    dsimp only [rb2, etaRegs]
    unfold allocMetaSlowCtxMutSep
    rw [hmca, hhead_eq, htail0, hemp, h28_split]
    sep_perm
  | some lastMa =>
    have hne_nil : st.metaAreas ≠ [] := by
      intro hc; rw [hc] at hgl; simp at hgl
    have htail_nz : st.metaAreaTail ≠ 0#64 := fun hc => hne_nil (hemp_iff.mpr hc)
    have hbeq_f : (st.metaAreaTail == 0#64) = false := beq_false_of_ne htail_nz
    rcases hlast_wf lastMa hgl with ⟨hbase_tail, hnext0⟩
    have hlen_pos : 0 < st.metaAreas.length := by
      cases hs : st.metaAreas with
      | nil => exact absurd hs hne_nil
      | cons _ _ => simp
    let idx := st.metaAreas.length - 1
    have hidx : idx < st.metaAreas.length := by dsimp [idx]; omega
    have hget_last : st.metaAreas[idx]'hidx = lastMa := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hidx] at hgl
      injection hgl
    have hmem_last : lastMa ∈ st.metaAreas := by
      rw [← hget_last]; exact List.getElem_mem hidx
    rcases hma_geom lastMa hmem_last with ⟨_, hl_pg, _, hl_lim, _⟩
    have hl8_geom := page_off_geom 8 8 hl_pg hl_lim (by decide)
    have hl8_al : (st.metaAreaTail + 8#64).toNat % 8 = 0 := by
      rw [← hbase_tail]; change (lastMa.base + BitVec.ofNat 64 8).toNat % 8 = 0
      rw [hl8_geom.1]; omega
    have hl8_bnd : (st.metaAreaTail + 8#64).toNat + 8 ≤ 2 ^ 64 := by
      rw [← hbase_tail]; exact hl8_geom.2
    have hp_nz : (p == 0#64) = false := by
      apply beq_false_of_ne
      intro hp0; rw [hp0] at hp_min; simp [Pure.PURE_MMAP_MIN_ADDR] at hp_min
    sym_branch hcbz
    rw [sepList_extract (metaAreaSep st.secret) st.metaAreas idx hidx, hget_last]
    have hma_open : metaAreaSep st.secret lastMa =
        (ptsToU64 lastMa.base .full st.secret ∗
          ptsToUninit (st.metaAreaTail + 8#64) 8 ∗
          ptsToU32 (lastMa.base + 16#64) .full 101#32 ∗
          ptsToUninit (lastMa.base + 20#64) 4 ∗
          ptsToUninit (lastMa.base + BitVec.ofNat 64 (24 + 40 * lastMa.carvedSlots))
            (40 * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
          ptsToUninit (lastMa.base + 4064#64) 32 ∗
          (if lastMa.fromMmap then vaSlotsAt (metaAreaVg lastMa.vgTag) 2 else emp)) := by
      unfold metaAreaSep
      rw [hnext0, hbase_tail]; rfl
    rw [hma_open]
    sym_step
    let lastMa' : Pure.MetaAreaDesc := { lastMa with next := p }
    have hma_close : metaAreaSep st.secret lastMa' =
        (ptsToU64 lastMa.base .full st.secret ∗
          ptsTo (st.metaAreaTail + 8#64) .full (leBytes64 p) ∗
          ptsToU32 (lastMa.base + 16#64) .full 101#32 ∗
          ptsToUninit (lastMa.base + 20#64) 4 ∗
          ptsToUninit (lastMa.base + BitVec.ofNat 64 (24 + 40 * lastMa.carvedSlots))
            (40 * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
          ptsToUninit (lastMa.base + 4064#64) 32 ∗
          (if lastMa.fromMmap then vaSlotsAt (metaAreaVg lastMa.vgTag) 2 else emp)) := by
      unfold metaAreaSep ptsToU64
      dsimp only [lastMa']
      rw [hp_nz, hbase_tail]; simp
    let updatedOld := st.metaAreas.take idx ++ [lastMa']
    have hlen_t : (st.metaAreas.take idx).length = idx := List.length_take_of_le (by omega)
    have hset_eq : st.metaAreas.set idx lastMa' = updatedOld := by
      apply List.ext_getElem
      · simp [updatedOld, hlen_t]
        omega
      · intro i h1 h2
        by_cases hi : i < idx
        · rw [List.getElem_set_ne (by omega),
            List.getElem_append_left (by rw [hlen_t]; exact hi),
            List.getElem_take]
        · have hi_eq : i = idx := by simp at h1; omega
          subst hi_eq
          rw [List.getElem_set_self]
          rw [List.getElem_append_right (by rw [hlen_t]; omega)]
          simp [hlen_t]
    have hset_sep := sepList_set (metaAreaSep st.secret) st.metaAreas idx hidx lastMa'
    rw [hset_eq] at hset_sep
    have hareas_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreas =
          updatedOld ++ [{ base := p, next := 0#64, carvedSlots := 1, fromMmap := fromMmap, vgTag := vgToTag vg }] := by
      dsimp only [Pure.appendMetaAreaState, updatedOld, idx, lastMa']
      rw [hgl]
      simp [List.append_assoc]
    have hbases_eq : updatedOld.map Pure.MetaAreaDesc.base = st.metaAreas.map Pure.MetaAreaDesc.base := by
      rw [← hset_eq]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map]
        by_cases hi : i = idx
        · subst hi
          rw [List.getElem_set_self, hget_last]
        · rw [List.getElem_set_ne (Ne.symm hi)]
    have hhead_eq :
        (Pure.appendMetaAreaState st p fromMmap newAvailAreas newShift newCtxBrk newBrkCur (vgToTag vg)).metaAreaHead =
          st.metaAreaHead := by
      dsimp only [Pure.appendMetaAreaState]
      rw [hbeq_f]; rfl
    let rb2 := { etaRegs rb with sp := sp', x0 := pl.atomAddr malloc_contextAtomId,
                                 x1 := BitVec.ofNat 64 newAvailAreas, x2 := st.metaAreaTail,
                                 x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                 x21 := p }
    have hs25_2 : AllocMetaSimd25 rb0 rb2 :=
      ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    refine Reaches.mono_pre
      (Entails.trans (Q :=
        ctx ∗ regsOwn rb2 ∗
          allocMetaSlowStackSep sp' rb0 ∗
          StackBelow sp' (144 - 80) ∗
          ptsToUninit p 4096 ∗
          allocMetaSlowFrameSep (pl.atomAddr malloc_contextAtomId) st ∗
          allocMetaSlowCtxMutSep (pl.atomAddr malloc_contextAtomId) st.secret
            newAvailAreas newShift st.metaAreaHead st.metaAreaTail (p + 4096#64) newCtxBrk ∗
          brkOwn st.brkStart newBrkCur ∗
          protNoneRange (p + 4096#64) (4096 * newAvailAreas) ∗
          (ptsToU64 lastMa.base .full st.secret ∗
            ptsTo (st.metaAreaTail + 8#64) .full (leBytes64 p) ∗
            ptsToU32 (lastMa.base + 16#64) .full 101#32 ∗
            ptsToUninit (lastMa.base + 20#64) 4 ∗
            ptsToUninit (lastMa.base + BitVec.ofNat 64 (24 + 40 * lastMa.carvedSlots))
              (40 * (Pure.META_AREA_NSLOTS - lastMa.carvedSlots)) ∗
            ptsToUninit (lastMa.base + 4064#64) 32 ∗
            (if lastMa.fromMmap then vaSlotsAt (metaAreaVg lastMa.vgTag) 2 else emp)) ∗
          sepList (metaAreaSep st.secret) (st.metaAreas.take idx ++ st.metaAreas.drop (idx + 1)) ∗
          physMem physBudget' ∗
          (if fromMmap then vaSlotsAt vg 2 else emp) ∗
          vaSlotsAt vg slotsBudget') ?_ ?_)
      (allocMeta_init_new_area_at_2c4 (vg := vg) (p := p) (updatedOldAreas := updatedOld)
        hpl hcode hsp0 hsp_bound hs25_2 (by rw [hmca]) rfl
        hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf
        hphys_new hsh_lb_new hphys_eq hslots_lo hslots_hi hphys_cap'
        hareas_eq hbases_eq)
    · dsimp only [rb2, etaRegs]
      unfold allocMetaSlowCtxMutSep
      rw [h28_split]
      exact Entails.of_eq (by ac_rfl)
    · dsimp only [sp']
      rw [hmca, hhead_eq, ← hma_close, ← hset_sep]
      exact Entails.of_eq (by ac_rfl)

/-! ## 3. Cut-Points S3 (`0x224 .. 0x234` & `0x28c .. 0x29c`): `mprotect` Unsealing -/

theorem page_aligned_and_4095 {p : BitVec 64} (hpg : p.toNat % 4096 = 0) :
    p &&& 4095#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change p.toNat &&& (2 ^ 12 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod p.toNat 12]
  exact hpg

/-- Steps `__malloc_alloc_meta+0x224 .. 0x234` -> `0x2a0`, calling `mprotect(p, 4096, 3)` to
    convert `protNoneRange p 4096 ∗ physMem 4096` into `ptsToUninit p 4096` (`rb_ret.x0 = 0#64`). -/
theorem allocMeta_mprotect_at_224 {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {deps : MallocngCoreDepsIfaceAt vg onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget slotsBudget' : Nat}
    {p oldAvailBrk : BitVec 64} {fromMmap : Bool}
    {newAvailAreas newShift : Nat} {newCtxBrk newBrkCur : BitVec 64}
    (hpl : MallocngPlacement pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hs25 : AllocMetaSimd25 rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx21 : rb.x21 = p)
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hp_pg : p.toNat % 4096 = 0)
    (hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat)
    (hp_lim : p.toNat + 4096 + 4096 * newAvailAreas ≤ Pure.PURE_USER_VA_LIMIT)
    (hsh_le : newShift ≤ 24)
    (hbrk_ge : st.brkStart.toNat ≤ newBrkCur.toNat)
    (hbrk_le : newBrkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1))
    (hctx_nz : newCtxBrk ≠ 0#64)
    (hctx_wf : newCtxBrk ≠ -1#64 → newCtxBrk = newBrkCur ∧ newCtxBrk.toNat % 4096 = 0)
    (hsh_lb_new : 0 < newShift →
      (2 ^ (newShift + 1) - 2 - 2 * newShift) ≤
        (Pure.mprotectMetaCount st.metaAreas + (if fromMmap then 1 else 0)) + newAvailAreas)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_lo : slotsBudget - 2 ≤ slotsBudget')
    (hslots_hi : slotsBudget' ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x224#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret (newAvailAreas + 1) newShift
          st.metaAreaHead st.metaAreaTail oldAvailBrk newCtxBrk ∗
        brkOwn st.brkStart newBrkCur ∗
        protNoneRange p (4096 + 4096 * newAvailAreas) ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        (if fromMmap then vaSlotsAt vg 2 else emp) ∗
        vaSlotsAt vg slotsBudget')
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_bnd48 : 48 ≤ sp'.toNat := by
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]
      rfl
    omega
  have hprot_split : protNoneRange p (4096 + 4096 * newAvailAreas) =
      (protNoneRange p 4096 ∗ protNoneRange (p + 4096#64) (4096 * newAvailAreas)) := by
    have hpow : Pure.PURE_USER_VA_LIMIT ≤ 2 ^ 64 := by decide
    exact protNoneRange_add (by omega)
  have hphys_split : physMem physBudget = (physMem 4096 ∗ physMem (physBudget - 4096)) := by
    have heq : physBudget = 4096 + (physBudget - 4096) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 4096 (physBudget - 4096)
  have hsubCtx :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64) := by
    unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx
    sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hsubCtx) ?_
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := p, x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx21, ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  have hp_pg_sz : p.toNat % PAGE_SIZE = 0 := hp_pg
  have hp_va : p.toNat + Arm64.pageAlignUp (0x1000#64 : BitVec 64).toNat ≤ USER_VA_LIMIT := by
    change p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT
    omega
  have hven := hpl.ven_am_mprotect
  rw [hprot_split, hphys_split, hrb]
  sym_steps 3
  sym_call (deps.mprotect_protNone_to_uninit_ok .discarded)
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64)
  · sep_frame
  · intro hret0
    have hs_ret : AllocMetaSimd25 rb0 rb_ret := by
      refine AllocMetaSimd25.of_call ?_ hcs
      exact ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    rw [hret0]
    sym_branch hcbz
    let rb_link := { etaRegs rb_ret with sp := sp', x0 := 0#64,
                                         x19 := (etaRegs rb).x19,
                                         x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                         x21 := p, x22 := (etaRegs rb).x22,
                                         x23 := (etaRegs rb).x23, x24 := 0x1000#64,
                                         x25 := (etaRegs rb).x25, x26 := (etaRegs rb).x26,
                                         x27 := (etaRegs rb).x27, x28 := (etaRegs rb).x28,
                                         x29 := (etaRegs rb).x29 }
    have hs_link : AllocMetaSimd25 rb0 rb_link :=
      ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs_ret.d8_eq, hs_ret.d9_eq, hs_ret.d10_eq, hs_ret.d11_eq,
        hs_ret.d12_eq, hs_ret.d13_eq, hs_ret.d14_eq, hs_ret.d15_eq⟩
    have hcode2 :
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
          CodeAtomLoaded malloc_alloc_metaAtom pl := by
      unfold MallocngCoreCodeRodataCtx; sep_frame
    have hphys_cap' : 4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - 4096) ≤
        maxHeapPhysInit vg := by omega
    have hphys_new : 4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT := by
      have := maxHeapPhysInit_le_max vg
      omega
    refine Reaches.mono_pre ?_
      (allocMeta_link_new_area (vg := vg) (fromMmap := fromMmap) (oldAvailBrk := oldAvailBrk)
        (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget')
        hpl hcode2 hsp0 hsp_bound hs_link (by rw [hmca]) rfl
        hinv hinit hring havc0 hp_pg hp_min hp_lim hsh_le hbrk_ge hbrk_le hctx_nz hctx_wf
        hphys_new hsh_lb_new (by omega) hslots_lo hslots_hi hphys_cap')
    have hpg_al : Arm64.pageAlignUp 4096 = 4096 := rfl
    dsimp only [rb_link, etaRegs, sp', ctxAddr]
    rw [hpg_al]
    sep_frame

/-- Steps `__malloc_alloc_meta+0x28c .. 0x29c` -> `0x224` when `0 < st.availMetaAreas`. -/
theorem allocMeta_mprotect_unseal {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtom.id)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav_pos : 0 < st.availMetaAreas)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x28c#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp'
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hinv_copy := hinv
  obtain ⟨_, _, _, hsh_le, _, _, _, _, _, _, hav_geom, _, _, hbrk_ge, hbrk_le,
    hctx0_imp, hctx_wf_imp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨hsh_lb, _, _, _⟩⟩ := hinv_copy
  rcases hav_geom hav_pos with ⟨hp_pg, hp_min, hp_lim0⟩
  have hctx_nz : st.ctxBrk ≠ 0#64 := by
    intro hc; have := (hctx0_imp hc).2.1; omega
  have hctx_wf : st.ctxBrk ≠ -1#64 → st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0 :=
    fun hne => hctx_wf_imp ⟨hctx_nz, hne⟩
  have h48_al : (pl.atomAddr malloc_contextAtomId + 0x48#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 72 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h48_bnd : (pl.atomAddr malloc_contextAtomId + 0x48#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 72 8 hpl.ctx_bound (by decide)
  have hcode :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        CodeAtomLoaded malloc_alloc_metaAtom pl := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hcode) ?_
  have hx1' : rb.x1 = pl.atomAddr malloc_contextAtomId := by rw [← hmca]; exact hx1
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx1', ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  rw [allocMetaStateSep_eq_slowFrame]
  unfold allocMetaSlowCtxMutSep
  rw [hmca, hrb]
  sym_steps 3
  have hand0 : st.availMetaAreaBrk &&& 0xfff#64 = 0#64 := page_aligned_and_4095 hp_pg
  rw [hand0]
  sym_step
  have hcset0 :
      BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = 1#64 := rfl
  rw [hcset0]
  sym_branch hcbnz
  have hav_eq : st.availMetaAreas = (st.availMetaAreas - 1) + 1 := by omega
  have hmul_eq : 4096 * st.availMetaAreas = 4096 + 4096 * (st.availMetaAreas - 1) := by omega
  let rb2 := { etaRegs rb with sp := sp', x0 := 1#64, x1 := pl.atomAddr malloc_contextAtomId,
                               x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                               x21 := st.availMetaAreaBrk, x24 := 0x1000#64,
                               pstate := logicalPState 0#64 }
  have hs25_2 : AllocMetaSimd25 rb0 rb2 :=
    ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
      hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
      hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  refine Reaches.mono_pre ?_
    (allocMeta_mprotect_at_224 (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
      (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
      (p := st.availMetaAreaBrk) (fromMmap := true)
      (oldAvailBrk := st.availMetaAreaBrk)
      (newAvailAreas := st.availMetaAreas - 1) (newShift := st.metaAllocShift)
      (newCtxBrk := st.ctxBrk) (newBrkCur := st.brkCur) (slotsBudget' := slotsBudget - 2)
      hpl hsp0 hsp_bound hs25_2 (by rw [hmca]) rfl rfl
      hinv hinit hring havc0 hp_pg hp_min (by omega) hsh_le hbrk_ge (by omega) hctx_nz hctx_wf
      (fun hpos => by have := hsh_lb hpos; simp only [↓reduceIte]; omega)
      hphys_ge (Nat.le_refl _) (by omega) hphys_cap)
  dsimp only [rb2, etaRegs, sp']
  simp only [↓reduceIte]
  unfold allocMetaSlowCtxMutSep
  rw [hmca, ← hav_eq, ← hmul_eq, hslots_split]
  sep_frame

end VerifiedLibraries.Mallocng
end
