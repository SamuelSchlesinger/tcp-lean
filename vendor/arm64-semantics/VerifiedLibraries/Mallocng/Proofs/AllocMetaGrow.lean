/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaMmap

/-!
# Slow-Path `SYS_brk` Growth & Dispatcher in `__malloc_alloc_meta` (`Proofs.AllocMetaGrow`)

Completes the slow-path verification of `__malloc_alloc_meta+0xe4 .. +0x1f8` (`avail_meta_count = 0`):
1. `allocMeta_brk_init` (`0x1a8 .. 0x1f8`): queries initial `brk`, aligns up to `4096`, grows `brk`
   by `8192` bytes, converts the lower `4096` bytes into a `PROT_NONE` guard page (`MAP_FIXED`),
   and falls into `0x1fc` (or `0x130` if `SYS_brk` fails).
2. `allocMeta_brk_extend` (`0x118 .. 0x12c`): extends `brk` by `4096` bytes and jumps to `0x1fc`
   (or falls through to `0x130` on `SYS_brk` failure).
3. `allocMeta_slow` (`0xe4 .. 0x114`): spills `x21..x24`, reads `__libc.page_size` (`4096`), and
   dispatches to `allocMeta_mprotect_unseal`, `allocMeta_mmap_fallback`, `allocMeta_brk_init`, or
   `allocMeta_brk_extend`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Atom-Level `SYS_brk` Steppers & Page-Alignment Helpers -/

private theorem am_align4 : Nat.max malloc_alloc_metaAtom.align 4 % 4 = 0 := by decide
set_option maxRecDepth 10000 in
private theorem am_bytes_len : malloc_alloc_metaAtom.bytes.length = 760 := rfl
private theorem am_1b0_align : 0x1b0 % 4 = 0 := by decide
private theorem am_1b0_bound : 0x1b0 + 4 ≤ malloc_alloc_metaAtom.bytes.length := by rw [am_bytes_len]; decide
private theorem am_1b0_none : ObjLink.relocSiteAt malloc_alloc_metaAtom.relocs 0x1b0 = none := by decide
private theorem am_1b0_word : Arm64.word32OfBytesLE malloc_alloc_metaAtom.bytes 0x1b0 = svc0InstrWord := by decide
private theorem am_1d0_align : 0x1d0 % 4 = 0 := by decide
private theorem am_1d0_bound : 0x1d0 + 4 ≤ malloc_alloc_metaAtom.bytes.length := by rw [am_bytes_len]; decide
private theorem am_1d0_none : ObjLink.relocSiteAt malloc_alloc_metaAtom.relocs 0x1d0 = none := by decide
set_option maxRecDepth 2000 in
private theorem am_1d0_word : Arm64.word32OfBytesLE malloc_alloc_metaAtom.bytes 0x1d0 = svc0InstrWord := by decide
private theorem am_124_align : 0x124 % 4 = 0 := by decide
private theorem am_124_bound : 0x124 + 4 ≤ malloc_alloc_metaAtom.bytes.length := by rw [am_bytes_len]; decide
private theorem am_124_none : ObjLink.relocSiteAt malloc_alloc_metaAtom.relocs 0x124 = none := by decide
private theorem am_124_word : Arm64.word32OfBytesLE malloc_alloc_metaAtom.bytes 0x124 = svc0InstrWord := by decide

private theorem step_atom_sys_brk_query {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : ObjLink.LinkPlacement}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true)
    (hcont : Reaches onExit ((pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1b0) + 4#64)
      (ctx ∗ regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗ R) post) :
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1b0)
      (ctx ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗ R) post := by
  have hw := Entails.trans hctx
    (codeAtomLoaded_word_noReloc (by decide) am_1b0_bound am_1b0_none am_align4)
  have hpure :
      (ctx ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗ R) ⊢
        ⌜(pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1b0).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode := Entails.trans hw (sepConj_elim_right _ _)
  rw [am_1b0_word] at hcode
  exact Reaches.assert_pure hpure fun halign =>
    Reaches.step_sys_brk_query_in_ctx hcode halign hnr hq hcont

private theorem step_atom_sys_brk {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : ObjLink.LinkPlacement} {off : Nat}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded malloc_alloc_metaAtom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ malloc_alloc_metaAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt malloc_alloc_metaAtom.relocs off = none)
    (hw0 : Arm64.word32OfBytesLE malloc_alloc_metaAtom.bytes off = svc0InstrWord)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow_slot : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ vg.slotBytes)
    (hcont_ok :
      let oldPage := Arm64.pageAlignUp curBrk.toNat
      let growBytes := Arm64.pageAlignUp rb.x0.toNat - oldPage
      Reaches onExit ((pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 off) + 4#64)
        (ctx ∗ regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
         ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
         anonRange (BitVec.ofNat 64 oldPage) growBytes ∗ R) post)
    (hcont_fail :
      let growBytes := Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat
      Reaches onExit ((pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 off) + 4#64)
        (ctx ∗ regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
         physMem growBytes ∗ vaSlotsAt vg 2 ∗ R) post) :
    let growBytes := Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt vg 2 ∗ R) post := by
  intro growBytes
  have hw := Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone am_align4)
  have hpure :
      (ctx ∗ regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt vg 2 ∗ R) ⊢
        ⌜(pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left ctx _) (Entails.trans hw (sepConj_elim_left _ _))
  have hcode := Entails.trans hw (sepConj_elim_right _ _)
  rw [hw0] at hcode
  exact Reaches.assert_pure hpure fun halign =>
    Reaches.step_sys_brk_at_in_ctx vg hcode halign hnr hne0 hge_start hnosh hgrow_slot hcont_ok hcont_fail

private theorem pageAlignUp_of_aligned {a : Nat} (ha : a % 4096 = 0) :
    Arm64.pageAlignUp a = a := by
  unfold Arm64.pageAlignUp
  change ((a + 4095) / 4096) * 4096 = a
  omega

private theorem pageAlignUp_add_aligned {a b : Nat} (ha : a % 4096 = 0) (hb : b % 4096 = 0) :
    Arm64.pageAlignUp (a + b) = a + b :=
  pageAlignUp_of_aligned (by omega)

private theorem ult_false_of_le {a b : BitVec 64} (hle : b.toNat ≤ a.toNat) :
    a.ult b = false := by
  unfold BitVec.ult
  exact decide_eq_false (by omega)

private theorem pull_brk_after_pts (C Regs M Brk Phys Slots Rest : SepProp) :
    (C ∗ Regs ∗ M ∗ Brk ∗ Phys ∗ Slots ∗ Rest) =
      (C ∗ Regs ∗ Brk ∗ Phys ∗ Slots ∗ M ∗ Rest) := by
  ac_rfl

/-! ## 2. Cut-Point G4 (`0x1a8 .. 0x1f8`): Initial `SYS_brk` + Guard Page `mmap` -/

/-- Steps `__malloc_alloc_meta+0x1a8 .. 0x1f8` (`ctx.brk == 0`), querying `brk(0)`, aligning up
    to `4096`, growing `brk` by `8192`, turning `[aligned, aligned + 4096)` into a `PROT_NONE`
    guard page via `mmap(MAP_FIXED)`, and entering `0x1fc` (or `0x130` on `SYS_brk` failure). -/
theorem allocMeta_brk_init {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
    (hctx0 : st.ctxBrk = 0#64)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x1a8#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk 0#64 ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hbrk_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_lim40 : st.brkStart.toNat + 2 ^ 40 ≤ Pure.PURE_USER_VA_LIMIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hareas_nil, hav0, hcur_eq_start⟩ :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hctx0
  have hpow40 : (12288 : Nat) ≤ 2 ^ 40 := by decide
  have hpow64 : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  obtain ⟨hal_bv, hal_pg, hal_ge, hal_le⟩ :=
    Pure.brk_alignUp4096_bv (x0 := st.brkStart) (by omega)
  let aligned := Arm64.pageAlignUp st.brkStart.toNat
  have hal_bv' : ((-st.brkStart) &&& 4095#64) + st.brkStart = BitVec.ofNat 64 aligned := hal_bv
  have hal_pg' : aligned % 4096 = 0 := hal_pg
  have hal_ge' : st.brkStart.toNat ≤ aligned := hal_ge
  have hal_le' : aligned ≤ st.brkStart.toNat + 4095 := hal_le
  let alBv := BitVec.ofNat 64 aligned
  let newBrk := alBv + 8192#64
  have hal_nat : alBv.toNat = aligned := by
    dsimp only [alBv]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hnew_nat : newBrk.toNat = aligned + 8192 := by
    dsimp only [newBrk]
    rw [BitVec.toNat_add, hal_nat]
    change (aligned + 8192) % 2 ^ 64 = aligned + 8192
    exact Nat.mod_eq_of_lt (by omega)
  have hnew_pg : Arm64.pageAlignUp newBrk.toNat = aligned + 8192 := by
    rw [hnew_nat]
    exact pageAlignUp_add_aligned hal_pg' (by decide)
  have h398_al : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 920 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h398_bnd : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 920 8 hpl.ctx_bound (by decide)
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub80_aligned16 hsp0 (by omega)
  have hsp_bnd64 : 64 ≤ sp'.toNat := by
    have hsp'_eq : sp'.toNat = rb0.sp.toNat - 80 := by
      dsimp only [sp']
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ rb0.sp.toNat; omega))]
      rfl
    omega
  have hsubCtx :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx) := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hsubCtx) ?_
  have hcode : (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx) ⊢
      CodeAtomLoaded malloc_alloc_metaAtom pl := sepConj_elim_left _ _
  have hx1' : rb.x1 = pl.atomAddr malloc_contextAtomId := by rw [← hmca]; exact hx1
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx1', ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  have hgrow_eq : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat = 8192 := by
    rw [hnew_pg]; change (aligned + 8192) - aligned = 8192; omega
  have hphys_split8192 :
      physMem physBudget =
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat) ∗
          physMem (physBudget - 8192)) := by
    rw [hgrow_eq]
    have heq : physBudget = 8192 + (physBudget - 8192) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 8192 (physBudget - 8192)
  have hslots_split2 : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  unfold allocMetaSlowCtxMutSep
  dsimp only [ctxAddr]
  rw [hcur_eq_start, hmca, hphys_split8192, hslots_split2, hrb]
  have hperm_init :
      ((CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx) ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                                  x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                  x24 := 0x1000#64 } ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep (pl.atomAddr malloc_contextAtomId) st ∗
        (ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
          ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x38#64) .full st.metaAreaHead ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x40#64) .full st.metaAreaTail ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x48#64) .full st.availMetaAreaBrk ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x398#64) .full 0#64) ∗
        brkOwn st.brkStart st.brkStart ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat) ∗
          physMem (physBudget - 8192)) ∗
        (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2))) =
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
        regsOwn { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                                  x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                  x24 := 0x1000#64 } ∗
        brkOwn st.brkStart st.brkStart ∗
        physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat) ∗
        vaSlotsAt vg 2 ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x398#64) .full 0#64 ∗
        deps.Ctx ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep (pl.atomAddr malloc_contextAtomId) st ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
        ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x38#64) .full st.metaAreaHead ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x40#64) .full st.metaAreaTail ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x48#64) .full st.availMetaAreaBrk ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem (physBudget - 8192) ∗
        vaSlotsAt vg (slotsBudget - 2)) := by
    ac_rfl
  have hnew_ne0 : newBrk ≠ 0#64 := by
    intro hz; have hzn : newBrk.toNat = 0 := by rw [hz]; rfl
    omega
  have hnew_ult : newBrk.ult st.brkStart = false :=
    ult_false_of_le (by omega)
  have hnosh_init : Arm64.pageAlignUp st.brkStart.toNat ≤ Arm64.pageAlignUp newBrk.toNat := by
    rw [hnew_pg]; change aligned ≤ aligned + 8192; omega
  have hgrow_slot_init :
      Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkStart.toNat ≤ vg.slotBytes := by
    rw [hgrow_eq]; cases vg <;> decide
  have hnew_ge_start : st.brkStart.toNat ≤ newBrk.toNat := by rw [hnew_nat]; omega
  have hnew_le_init :
      newBrk.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1) := by
    rw [hnew_nat, hareas_nil]; dsimp only [List.length]; omega
  have hnew_pg_mod : newBrk.toNat % 4096 = 0 := by rw [hnew_nat]; omega
  have hslots_hi_init : slotsBudget - 2 ≤ slotsBudget := Nat.sub_le _ _
  have hphys_cap_init :
      4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - 4096) ≤
        maxHeapPhysInit vg := by omega
  have hphys_ge4096 : 4096 ≤ physBudget := by omega
  have hslots_ge2 : 2 ≤ slotsBudget := by omega
  rw [hperm_init]
  sym_steps 2
  apply step_atom_sys_brk_query (pl := pl) Entails.rfl
  case hnr => rfl
  case hq => exact Or.inl rfl
  have hpc1b4 :
      (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1b0) + 4#64 =
        pl.atomAddr malloc_alloc_metaAtom.id + 0x1b4#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc1b4]
  sym_steps 7
  have hal_rw :
      ((0#64 - st.brkStart &&& 4095#64) + st.brkStart) = alBv := by
    have hneg : 0#64 - st.brkStart = -st.brkStart := BitVec.zero_sub _
    rw [hneg]; exact hal_bv'
  have hnew_rw : alBv + 8192#64 = newBrk := rfl
  rw [hal_rw, hnew_rw, pull_brk_after_pts]
  apply step_atom_sys_brk (vg := vg) (pl := pl) (off := 0x1d0) Entails.rfl
    am_1d0_align am_1d0_bound am_1d0_none am_1d0_word
  case hnr => rfl
  case hne0 => exact hnew_ne0
  case hge_start => exact hnew_ult
  case hnosh => exact hnosh_init
  case hgrow_slot => exact hgrow_slot_init
  · -- `SYS_brk` SUCCEEDED (`x0 = newBrk`):
    dsimp only
    rw [hgrow_eq]
    have hpc1d4 :
        (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1d0) + 4#64 =
          pl.atomAddr malloc_alloc_metaAtom.id + 0x1d4#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc1d4]
    sym_steps 1
    sym_branch hbne
    let p := alBv + 0x1000#64
    have hp_sub : newBrk - 0x1000#64 = p := by
      have hge4096 : 4096 ≤ newBrk.toNat := by omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4096 ≤ newBrk.toNat; exact hge4096)),
        hnew_nat]
      dsimp only [p]
      rw [BitVec.toNat_add, hal_nat]
      change aligned + 8192 - 4096 = (aligned + 4096) % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have huninit_split :
        ptsToUninit alBv 8192 = (ptsToUninit alBv 4096 ∗ ptsToUninit p 4096) := by
      have h8192 : (8192 : Nat) = 4096 + 4096 := rfl
      rw [h8192, ptsToUninit_add (by decide)]
    rw [huninit_split]
    sym_steps 7
    rw [hp_sub]
    have hmmap2 :
        AbiCallOk onExit (pl.symAddr "__mmap") deps.Ctx
          (mmapFixedProtNoneSpec (ptsToUninit alBv 4096) 4096) := by
      rw [hpl.sym_mmap_alias]; exact deps.mmap_fixed_protNone_ok (ptsToUninit alBv 4096) 4096
    have hven2 := hpl.ven_am_mmap2
    have hal_min : MMAP_MIN_ADDR ≤ alBv.toNat := by
      have hm : Pure.PURE_MMAP_MIN_ADDR = MMAP_MIN_ADDR := rfl; rw [← hm, hal_nat]; omega
    have hal_va : alBv.toNat + Arm64.pageAlignUp 4096 ≤ USER_VA_LIMIT := by
      have hu : Pure.PURE_USER_VA_LIMIT = USER_VA_LIMIT := rfl
      change alBv.toNat + 4096 ≤ USER_VA_LIMIT; rw [← hu, hal_nat]; omega
    have hal_pg_sz : alBv.toNat % PAGE_SIZE = 0 := by rw [hal_nat]; exact hal_pg'
    have hmmap2_pre :
        alBv.toNat % PAGE_SIZE = 0 ∧ MMAP_MIN_ADDR ≤ alBv.toNat ∧ True ∧
        alBv.toNat + Arm64.pageAlignUp 4096 ≤ USER_VA_LIMIT ∧
        BitVec.truncate 32 0#64 = 0#32 ∧ BitVec.truncate 32 50#64 = 50#32 ∧
        BitVec.truncate 32 (BitVec.ofNat 64 (2 ^ 64 - 1)) = 4294967295#32 ∧ True ∧
        MunmapRegion (ptsToUninit alBv 4096) alBv (Arm64.pageAlignUp 4096) 4096 :=
      ⟨hal_pg_sz, hal_min, trivial, hal_va, rfl, rfl, rfl, trivial,
        MunmapRegion.uninit alBv 4096 (by decide)⟩
    sym_call hmmap2
    have hs25_r : AllocMetaSimd25 rb0 rb_ret := by
      refine AllocMetaSimd25.of_call ?_ hcs
      exact ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    have hp_nat : p.toNat = aligned + 4096 := by
      dsimp only [p]; rw [BitVec.toNat_add, hal_nat]
      change (aligned + 4096) % 2 ^ 64 = aligned + 4096; exact Nat.mod_eq_of_lt (by omega)
    have hp_pg : p.toNat % 4096 = 0 := by rw [hp_nat]; omega
    have hp_min : Pure.PURE_MMAP_MIN_ADDR ≤ p.toNat := by rw [hp_nat]; omega
    have hp_lim : p.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT := by rw [hp_nat]; omega
    have hphys_refund :
        (physMem 4096 ∗ physMem (physBudget - 8192)) = physMem (physBudget - 4096) := by
      have heq : physBudget - 4096 = 4096 + (physBudget - 8192) := by omega
      rw [← physMem_add 4096 (physBudget - 8192), ← heq]
    let rb_post : MachineRegs :=
      { etaRegs rb_ret with
          x19 := (etaRegs rb).x19, x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
          x21 := p, x22 := newBrk, x23 := (etaRegs rb).x23, x24 := 0x1000#64,
          x25 := (etaRegs rb).x25, x26 := (etaRegs rb).x26, x27 := (etaRegs rb).x27,
          x28 := (etaRegs rb).x28, x29 := (etaRegs rb).x29, sp := sp' }
    have hs25_post : AllocMetaSimd25 rb0 rb_post :=
      ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25_r.d8_eq, hs25_r.d9_eq, hs25_r.d10_eq, hs25_r.d11_eq,
        hs25_r.d12_eq, hs25_r.d13_eq, hs25_r.d14_eq, hs25_r.d15_eq⟩
    refine Reaches.mono_pre ?_
      (allocMeta_brk_at_1fc (vg := vg)
        (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl) (rb := rb_post)
        (p := p) (oldCtxBrk := alBv) (newBrkCur := newBrk)
        (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget - 2)
        hpl Entails.rfl hsp0 hsp_bound hs25_post (by rw [hmca]) rfl rfl rfl
        hinv hinit hring havc0 hav0 hp_pg hp_min hp_lim
        hnew_ge_start hnew_le_init hnew_pg_mod
        hnew_ne0 (by omega) (Nat.le_refl _) hslots_hi_init
        hphys_cap_init)
    have hpg4096 : Arm64.pageAlignUp (0x1000#64 : BitVec 64).toNat = 4096 := rfl
    have hpg4096' : Arm64.pageAlignUp 4096 = 4096 := rfl
    try rw [hpg4096]
    try rw [hpg4096']
    unfold allocMetaSlowCtxMutSep
    dsimp only [rb_post, etaRegs, ctxAddr, sp']
    have hbv0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [hmca, hbv0, ← hphys_refund]
    refine entails_drop_left
      (deps.Ctx ∗ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        ⌜rb_ret.x0 = alBv⌝ ∗ protNoneRange alBv 4096 ∗ anonRange alBv 4096 ∗
        anonRange (BitVec.ofNat 64 (Arm64.pageAlignUp st.brkStart.toNat)) 8192) _ _ (by ac_rfl)
  · -- `SYS_brk` FAILED (`x0 = st.brkStart ≠ newBrk`): branches `b.ne 0x130`!
    dsimp only
    rw [hgrow_eq]
    have hpc1d4 :
        (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x1d0) + 4#64 =
          pl.atomAddr malloc_alloc_metaAtom.id + 0x1d4#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpc1d4]
    sym_steps 1
    sym_branch hbne
    · let rb_130 :=
        { etaRegs rb with sp := sp', x0 := st.brkStart,
                          x1 := pl.atomAddr malloc_contextAtomId,
                          x2 := 0#64 - st.brkStart, x8 := 214#64,
                          x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                          x22 := newBrk, x24 := 0x1000#64,
                          pstate := subPState newBrk st.brkStart }
      have hs25_130 : AllocMetaSimd25 rb0 rb_130 :=
        ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
          hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
          hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_brk_disable (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte) (oldCtxBrk := alBv)
          hpl hsp0 hsp_bound hs25_130 (by rw [hmca]) rfl
          hinv hinit hring havc0 hav0 hphys_ge4096 hslots_ge2 hphys_cap hmguard)
      have hphys_recomb : (physMem 8192 ∗ physMem (physBudget - 8192)) = physMem physBudget := by
        have heq : physBudget = 8192 + (physBudget - 8192) := by omega
        rw [← physMem_add 8192 (physBudget - 8192), ← heq]
      dsimp only [rb_130, etaRegs, sp', ctxAddr]
      unfold allocMetaSlowCtxMutSep
      rw [hcur_eq_start, hmca, ← hphys_recomb, hslots_split2, ← AtomSep.SimdRegs.eta_eq rb.simd]
      refine entails_drop_left (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx) _ _ (by ac_rfl)
    · exfalso
      have hne_start : newBrk ≠ st.brkStart := by
        intro heq; have hn : newBrk.toNat = st.brkStart.toNat := by rw [heq]
        omega
      have hbt : (newBrk == st.brkStart) = false := beq_false_of_ne hne_start
      rw [bne, hbt] at hbne; exact Bool.noConfusion hbne

/-! ## 3. Cut-Point G5 (`0x118 .. 0x12c`): `SYS_brk` 1-Page Extension -/

/-- Steps `__malloc_alloc_meta+0x118 .. 0x12c` (`ctx.brk = st.brkCur`, page-aligned), attempting
    `brk(st.brkCur + 4096)` and either jumping to `0x1fc` on success or falling through to `0x130`. -/
theorem allocMeta_brk_extend {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
    (hx21 : rb.x21 = st.ctxBrk)
    (hx24 : rb.x24 = 0x1000#64)
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hav0 : st.availMetaAreas = 0)
    (hctx_nz : st.ctxBrk ≠ 0#64)
    (hctx_ne1 : st.ctxBrk ≠ -1#64)
    (hphys_ge : 4096 ≤ physBudget)
    (hslots_ge : 2 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    let ctxAddr := pl.atomAddr malloc_contextAtom.id
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x118#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem physBudget ∗
        vaSlotsAt vg slotsBudget)
      (allocMetaRetPostAt vg pl rb0 st physBudget slotsBudget) := by
  intro sp' ctxAddr
  apply Reaches.dupl_pers
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hbrk_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_lim40 : st.brkStart.toNat + 2 ^ 40 ≤ Pure.PURE_USER_VA_LIMIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_ge : st.brkStart.toNat ≤ st.brkCur.toNat :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hbrk_le : st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hctx_eq_cur, hctx_pg⟩ :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hctx_nz, hctx_ne1⟩
  have hphys_inv : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum ≤ Pure.MAX_HEAP_PHYS_INIT :=
    hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcur_pg : st.brkCur.toNat % 4096 = 0 := hctx_eq_cur ▸ hctx_pg
  have hmax_lt40 : Pure.MAX_HEAP_PHYS_INIT + 16384 ≤ 2 ^ 40 := by decide
  have hpow64 : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
  have hcur_lim : st.brkCur.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT := by omega
  let newBrk := st.brkCur + 0x1000#64
  have hnew_nat : newBrk.toNat = st.brkCur.toNat + 4096 := by
    dsimp only [newBrk]
    rw [BitVec.toNat_add]
    change (st.brkCur.toNat + 4096) % 2 ^ 64 = st.brkCur.toNat + 4096
    exact Nat.mod_eq_of_lt (by omega)
  have hcur_align : Arm64.pageAlignUp st.brkCur.toNat = st.brkCur.toNat :=
    pageAlignUp_of_aligned hcur_pg
  have hnew_align : Arm64.pageAlignUp newBrk.toNat = st.brkCur.toNat + 4096 := by
    rw [hnew_nat]
    exact pageAlignUp_add_aligned hcur_pg (by decide)
  have hgrow_eq : Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat = 4096 := by
    rw [hnew_align, hcur_align]; omega
  have hcur_ofNat : BitVec.ofNat 64 (Arm64.pageAlignUp st.brkCur.toNat) = st.brkCur := by
    rw [hcur_align]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt st.brkCur.isLt]
  have hphys_split :
      physMem physBudget =
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat) ∗
          physMem (physBudget - 4096)) := by
    rw [hgrow_eq]
    have heq : physBudget = 4096 + (physBudget - 4096) := by omega
    conv => lhs; rw [heq]
    exact physMem_add 4096 (physBudget - 4096)
  have hslots_split : vaSlotsAt vg slotsBudget = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2)) := by
    have heq : slotsBudget = 2 + (slotsBudget - 2) := by omega
    conv => lhs; rw [heq]
    exact vaSlotsAt_add vg 2 (slotsBudget - 2)
  have hcode :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        CodeAtomLoaded malloc_alloc_metaAtom pl := by
    unfold MallocngCoreCodeRodataCtx; sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hcode) ?_
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hx21' : rb.x21 = st.brkCur := by rw [hx21, hctx_eq_cur]
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := st.brkCur, x24 := 0x1000#64 } := by
    dsimp only [etaRegs, sp']
    rw [← hs25.sp_eq, ← hx20', ← hx21', ← hx24, ← AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hphys_split, hslots_split, hrb]
  have hperm_ext :
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn { etaRegs rb with sp := sp',
                                  x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                  x21 := st.brkCur, x24 := 0x1000#64 } ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
        brkOwn st.brkStart st.brkCur ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        (physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat) ∗
          physMem (physBudget - 4096)) ∗
        (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget - 2))) =
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
        regsOwn { etaRegs rb with sp := sp',
                                  x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                  x21 := st.brkCur, x24 := 0x1000#64 } ∗
        brkOwn st.brkStart st.brkCur ∗
        physMem (Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat) ∗
        vaSlotsAt vg 2 ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        allocMetaSlowStackSep sp' rb0 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaSlowFrameSep ctxAddr st ∗
        allocMetaSlowCtxMutSep ctxAddr st.secret 0 st.metaAllocShift
          st.metaAreaHead st.metaAreaTail st.availMetaAreaBrk st.ctxBrk ∗
        sepList (metaAreaSep st.secret) st.metaAreas ∗
        physMem (physBudget - 4096) ∗
        vaSlotsAt vg (slotsBudget - 2)) := by
    ac_rfl
  rw [hperm_ext]
  have hnew_ne0 : newBrk ≠ 0#64 := by
    intro hz; have hzn : newBrk.toNat = 0 := by rw [hz]; rfl
    omega
  have hnew_ult : newBrk.ult st.brkStart = false := ult_false_of_le (by omega)
  have hnosh_ext : Arm64.pageAlignUp st.brkCur.toNat ≤ Arm64.pageAlignUp newBrk.toNat := by
    rw [hcur_align, hnew_align]; omega
  have hgrow_slot_ext :
      Arm64.pageAlignUp newBrk.toNat - Arm64.pageAlignUp st.brkCur.toNat ≤ vg.slotBytes := by
    rw [hgrow_eq]; cases vg <;> decide
  have hcur_min : Pure.PURE_MMAP_MIN_ADDR ≤ st.brkCur.toNat := Nat.le_trans hbrk_min hbrk_ge
  have hnew_ge_ext : st.brkStart.toNat ≤ newBrk.toNat := by rw [hnew_nat]; omega
  have hnew_le_ext :
      newBrk.toNat ≤ st.brkStart.toNat + 8192 + 4096 * (st.metaAreas.length + 1) := by
    rw [hnew_nat]; omega
  have hnew_pg_ext : newBrk.toNat % 4096 = 0 := by rw [hnew_nat]; omega
  have hslots_hi_ext : slotsBudget - 2 ≤ slotsBudget := Nat.sub_le _ _
  have hphys_cap_ext :
      4096 * (st.metaAreas.length + 1) +
        (st.groups.map Pure.GroupDesc.physBytes).sum + (physBudget - 4096) ≤
        maxHeapPhysInit vg := by omega
  have hphys_recomb : (physMem 4096 ∗ physMem (physBudget - 4096)) = physMem physBudget := by
    have heq : physBudget = 4096 + (physBudget - 4096) := by omega
    conv => rhs; rw [heq]
    exact (physMem_add 4096 (physBudget - 4096)).symm
  sym_steps 3
  apply step_atom_sys_brk (vg := vg) (pl := pl) (off := 0x124) Entails.rfl
    am_124_align am_124_bound am_124_none am_124_word
  · rfl
  · exact hnew_ne0
  · exact hnew_ult
  · exact hnosh_ext
  · exact hgrow_slot_ext
  · -- `SYS_brk` SUCCEEDED (`x0 = newBrk`): `0x128: cmp x22, x0; 0x12c: b.eq 0x1fc`!
    dsimp only
    rw [hcur_ofNat, hgrow_eq]
    have hpc128 :
        (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x124) + 4#64 =
          pl.atomAddr malloc_alloc_metaAtom.id + 0x128#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc128]
    sym_steps 1
    sym_branch hbeq
    let rb_1fc :=
      { etaRegs rb with sp := sp', x0 := newBrk, x8 := 214#64,
                        x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                        x21 := st.brkCur, x22 := newBrk, x24 := 0x1000#64,
                        pstate := subPState newBrk newBrk }
    have hs25_1fc : AllocMetaSimd25 rb0 rb_1fc :=
      ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
        hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
        hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
    refine Reaches.mono_pre ?_
      (allocMeta_brk_at_1fc (vg := vg)
        (ctx := CodeAtomLoaded malloc_alloc_metaAtom pl)
        (p := st.brkCur) (oldCtxBrk := st.ctxBrk) (newBrkCur := newBrk)
        (physBudget' := physBudget - 4096) (slotsBudget' := slotsBudget - 2)
        hpl Entails.rfl hsp0 hsp_bound hs25_1fc (by rw [hmca]) rfl rfl rfl
        hinv hinit hring havc0 hav0 hcur_pg hcur_min hcur_lim
        hnew_ge_ext hnew_le_ext hnew_pg_ext
        hnew_ne0 (by omega) (Nat.le_refl _) hslots_hi_ext
        hphys_cap_ext)
    dsimp only [rb_1fc, etaRegs, sp', newBrk, ctxAddr]
    rw [hmca, ← AtomSep.SimdRegs.eta_eq rb.simd]
    refine entails_drop_left
      (anonRange st.brkCur 4096 ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte) _ _ (by ac_rfl)
  · -- `SYS_brk` FAILED (`x0 = st.brkCur ≠ newBrk`): falls through to `0x130`!
    dsimp only
    rw [hgrow_eq]
    have hpc128 :
        (pl.atomAddr malloc_alloc_metaAtom.id + BitVec.ofNat 64 0x124) + 4#64 =
          pl.atomAddr malloc_alloc_metaAtom.id + 0x128#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpc128]
    sym_steps 1
    sym_branch hbeq
    · exfalso
      have hne_cur : newBrk ≠ st.brkCur := by
        intro heq; have hn : newBrk.toNat = st.brkCur.toNat := by rw [heq]
        omega
      exact absurd (eq_of_beq hbeq) hne_cur
    · let rb_130 :=
        { etaRegs rb with sp := sp', x0 := st.brkCur, x8 := 214#64,
                          x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                          x21 := st.brkCur, x22 := newBrk, x24 := 0x1000#64,
                          pstate := subPState newBrk st.brkCur }
      have hs25_130 : AllocMetaSimd25 rb0 rb_130 :=
        ⟨rfl, hs25.x25_eq, hs25.x26_eq, hs25.x27_eq, hs25.x28_eq,
          hs25.d8_eq, hs25.d9_eq, hs25.d10_eq, hs25.d11_eq,
          hs25.d12_eq, hs25.d13_eq, hs25.d14_eq, hs25.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_brk_disable (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
          (oldCtxBrk := st.ctxBrk)
          hpl hsp0 hsp_bound hs25_130 (by rw [hmca]) rfl
          hinv hinit hring havc0 hav0 hphys_ge hslots_ge hphys_cap hmguard)
      dsimp only [rb_130, etaRegs, sp', newBrk, ctxAddr]
      rw [hmca, ← hphys_recomb, hslots_split, ← AtomSep.SimdRegs.eta_eq rb.simd]
      refine entails_drop_left (CodeAtomLoaded malloc_alloc_metaAtom pl) _ _ (by ac_rfl)

/-! ## 4. Cut-Point G6 (`0xe4 .. 0x114`): Slow-Path Entry & Dispatcher -/

set_option maxHeartbeats 400000 in
/-- Steps `__malloc_alloc_meta+0xe4 .. 0x114` (`avail_meta_count == 0`): spills `x21..x24`,
    reads `__libc.page_size = 4096`, and dispatches across `avail_meta_areas != 0` (`0x28c`),
    `ctx.brk == -1` (`0x144`), `ctx.brk == 0` (`0x1a8`), or `ctx.brk > 0` (`0x118`). -/
theorem allocMeta_slow {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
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
    (hx1 : rb.x1 = pl.atomAddr malloc_contextAtom.id)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hinv : Pure.MallocngStateInv st)
    (hinit : st.initDone = 1)
    (hring : st.freeMetaRing = [])
    (havc0 : st.availMetaCount = 0)
    (hphys_ge : 16384 ≤ physBudget)
    (hslots_ge : 4 ≤ slotsBudget)
    (hphys_cap : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum + physBudget ≤ maxHeapPhysInit vg)
    (hmguard : metaShiftGuardAt vg st 0) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0xe4#64)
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
  rcases slow_sp_offsets hsp0 hsp_bound with
    ⟨hsp_al, h20_al, h20_bnd, h30_al, h30_bnd⟩
  have h28_al : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 40 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h28_bnd : (pl.atomAddr malloc_contextAtomId + 0x28#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 40 8 hpl.ctx_bound (by decide)
  have h398_al : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 920 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
  have h398_bnd : (pl.atomAddr malloc_contextAtomId + 0x398#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound 920 8 hpl.ctx_bound (by decide)
  have hlibc30_al : (pl.symAddr "__libc" + 0x30#64).toNat % 8 = 0 := by
    have hlt48 : (pl.symAddr "__libc").toNat + 48 < 2 ^ 64 := by
      have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
      have hb := hpl.libc_bound
      omega
    have hal := hpl.libc_align
    rw [BitVec.toNat_add]
    change ((pl.symAddr "__libc").toNat + 48) % 2 ^ 64 % 8 = 0
    rw [Nat.mod_eq_of_lt hlt48]
    omega
  have hlibc30_bnd : (pl.symAddr "__libc" + 0x30#64).toNat + 8 ≤ 2 ^ 64 := by
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hb := hpl.libc_bound
    rw [BitVec.toNat_add]
    change ((pl.symAddr "__libc").toNat + 48) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have h28_split :
      ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
          (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++
            leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) =
        (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
            (BitVec.ofNat 64 st.availMetaAreas) ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full
            (BitVec.ofNat 64 st.metaAllocShift)) := by
    have hl : (leBytes64 (BitVec.ofNat 64 st.availMetaAreas)).length = 8 := length_leBytes64 _
    have hl2 : (leBytes64 (BitVec.ofNat 64 st.metaAllocShift)).length = 8 := length_leBytes64 _
    have happ := ptsTo_append (addr := pl.atomAddr malloc_contextAtomId + 0x28#64) (dq := .full)
      (bs1 := leBytes64 (BitVec.ofNat 64 st.availMetaAreas))
      (bs2 := leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) (by rw [hl, hl2]; decide)
    have hadd : (pl.atomAddr malloc_contextAtomId + 0x28#64) +
        BitVec.ofNat 64 (leBytes64 (BitVec.ofNat 64 st.availMetaAreas)).length =
        pl.atomAddr malloc_contextAtomId + 0x30#64 := by
      rw [hl, BitVec.add_assoc]; rfl
    rw [happ, hadd]; rfl
  have hstack_split :
      ptsToUninit (sp' + 0x20#64) 48 =
        (ptsToUninit (sp' + 0x20#64) 16 ∗
          ptsToUninit (sp' + 0x30#64) 16 ∗
          ptsToUninit (sp' + 0x40#64) 16) := slow_stack48_split sp'
  have hsubCtx :
      MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64) := by
    unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx
    sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hsubCtx) ?_
  have hx1' : rb.x1 = pl.atomAddr malloc_contextAtomId := by rw [← hmca]; exact hx1
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp', x1 := pl.atomAddr malloc_contextAtomId,
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := rb0.x21, x22 := rb0.x22,
                                    x23 := rb0.x23, x24 := rb0.x24 } := by
    dsimp only [etaRegs, sp']
    rw [← hf.sp_eq, ← hx20', ← hx1', ← hf.x21_eq, ← hf.x22_eq, ← hf.x23_eq, ← hf.x24_eq,
      ← AtomSep.SimdRegs.eta_eq rb.simd]
  rw [hstack_split, allocMetaStateSep_eq_slowFrame]
  unfold allocMetaSlowCtxMutSep
  rw [hmca, h28_split, hrb]
  sym_steps 8
  sym_branch hcbnz_av
  · -- Branch `0 < st.availMetaAreas` -> `0x28c` (`allocMeta_mprotect_unseal`):
    have hav_pos : 0 < st.availMetaAreas := by
      cases h : st.availMetaAreas with
      | zero => rw [h] at hcbnz_av; simp at hcbnz_av
      | succ k => omega
    let rb_28c :=
      { etaRegs rb with sp := sp', x0 := 4096#64, x1 := pl.atomAddr malloc_contextAtomId,
                        x2 := BitVec.ofNat 64 st.availMetaAreas, x3 := 0x1000#64,
                        x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                        x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := 0x1000#64,
                        pstate := subPState 4096#64 0x1000#64 }
    have hs25_28c : AllocMetaSimd25 rb0 rb_28c :=
      ⟨rfl, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
        hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
    refine Reaches.mono_pre ?_
      (allocMeta_mprotect_unseal (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
        (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
        hpl hsp0 hsp_bound hs25_28c (by rw [hmca]) (by rw [hmca]) rfl
        hinv hinit hring havc0 hav_pos (by omega) (by omega) hphys_cap)
    have hcsel24 :
        (if decide True = true then (4096#64 : BitVec 64) else 4096#64) = 0x1000#64 := rfl
    rw [hcsel24]
    dsimp only [rb_28c, etaRegs, sp']
    rw [allocMetaStateSep_eq_slowFrame]
    unfold allocMetaSlowStackSep allocMetaSlowCtxMutSep
    rw [hmca, h28_split]
    refine entails_drop_left
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64) _ _ (by ac_rfl)
  · -- Fallthrough `st.availMetaAreas = 0`:
    have hav0 : st.availMetaAreas = 0 := by
      cases h : st.availMetaAreas with
      | zero => rfl
      | succ k =>
        exfalso
        obtain ⟨_, _, hlim_av⟩ := hinv.2.2.2.2.2.2.2.2.2.2.1 (by omega)
        have hpow : Pure.PURE_USER_VA_LIMIT < 2 ^ 64 := by decide
        have hnz : BitVec.ofNat 64 (k + 1) ≠ 0#64 := by
          intro hz
          have hzn : (BitVec.ofNat 64 (k + 1)).toNat = 0 := by rw [hz]; rfl
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hzn; omega
        rw [h] at hcbnz_av; exact hnz (by revert hcbnz_av; simp)
    have h28_split0 :
        ptsTo (pl.atomAddr malloc_contextAtomId + 0x28#64) .full
            (leBytes64 (BitVec.ofNat 64 0) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) =
          (ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x28#64) .full 0#64 ∗
            ptsToU64 (pl.atomAddr malloc_contextAtomId + 0x30#64) .full
              (BitVec.ofNat 64 st.metaAllocShift)) := by simpa [hav0] using h28_split
    have hcsel24 :
        (if decide True = true then (4096#64 : BitVec 64) else 4096#64) = 0x1000#64 := rfl
    rw [hcsel24]
    sym_steps 2
    sym_branch hcmn1
    · -- `st.ctxBrk == -1#64` -> `0x144` (`allocMeta_mmap_fallback`):
      have hctx_m1 : st.ctxBrk = -1#64 := by
        apply Classical.byContradiction
        intro hne
        have hadd_nz : st.ctxBrk + 1#64 ≠ 0#64 := by
          intro hz; apply hne; apply BitVec.eq_of_toNat_eq
          have hlt := st.ctxBrk.isLt
          have hzn : (st.ctxBrk + 1#64).toNat = 0 := by rw [hz]; rfl
          rw [BitVec.toNat_add] at hzn
          change (st.ctxBrk.toNat + 1) % 2 ^ 64 = 0 at hzn
          have hm1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
          omega
        have hbt : (st.ctxBrk + 1#64 == 0#64) = false := beq_false_of_ne hadd_nz
        simp [hbt] at hcmn1
      let rb_144 :=
        { etaRegs rb with sp := sp', x0 := 4096#64, x1 := pl.atomAddr malloc_contextAtomId,
                          x2 := 0#64, x3 := 0x1000#64,
                          x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                          x21 := -1#64, x22 := rb0.x22, x23 := rb0.x23, x24 := 0x1000#64,
                          pstate := addPState (-1#64) 1#64 }
      have hs25_144 : AllocMetaSimd25 rb0 rb_144 :=
        ⟨rfl, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
          hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      refine Reaches.mono_pre ?_
        (allocMeta_mmap_fallback (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
          (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
          hpl hsp0 hsp_bound hs25_144 (by rw [hmca]) rfl
          hinv hinit hring havc0 hav0 (by omega) (by omega) hphys_cap hmguard)
      rw [hav0, hctx_m1]
      dsimp only [rb_144, etaRegs, sp']
      unfold allocMetaSlowStackSep allocMetaSlowCtxMutSep
      rw [hmca, h28_split0]
      refine entails_drop_left
        (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
          protNoneRange st.availMetaAreaBrk (4096 * 0)) _ _ (by ac_rfl)
    · -- `st.ctxBrk ≠ -1#64`: `0x114: cbz x21, 0x1a8`
      have hctx_ne1 : st.ctxBrk ≠ -1#64 := by
        intro heq; rw [heq] at hcmn1; simp at hcmn1
      sym_branch hcbz21
      · -- `st.ctxBrk == 0#64` -> `0x1a8` (`allocMeta_brk_init`):
        have hctx0 : st.ctxBrk = 0#64 := by
          revert hcbz21; simp
        let rb_1a8 :=
          { etaRegs rb with sp := sp', x0 := 4096#64, x1 := pl.atomAddr malloc_contextAtomId,
                            x2 := 0#64, x3 := 0x1000#64,
                            x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                            x21 := 0#64, x22 := rb0.x22, x23 := rb0.x23, x24 := 0x1000#64,
                            pstate := addPState 0#64 1#64 }
        have hs25_1a8 : AllocMetaSimd25 rb0 rb_1a8 :=
          ⟨rfl, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
            hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        refine Reaches.mono_pre ?_
          (allocMeta_brk_init (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
            (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
            hpl hsp0 hsp_bound hs25_1a8 (by rw [hmca]) (by rw [hmca]) rfl
            hinv hinit hring havc0 hctx0 hphys_ge hslots_ge hphys_cap hmguard)
        rw [hav0, hctx0]
        dsimp only [rb_1a8, etaRegs, sp']
        unfold allocMetaSlowStackSep allocMetaSlowCtxMutSep
        rw [hmca, h28_split0]
        refine entails_drop_left
          (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            protNoneRange st.availMetaAreaBrk (4096 * 0)) _ _ (by ac_rfl)
      · -- `st.ctxBrk ≠ 0#64` and `st.ctxBrk ≠ -1#64` -> `0x118` (`allocMeta_brk_extend`):
        have hctx_nz : st.ctxBrk ≠ 0#64 := by
          intro heq; rw [heq] at hcbz21; simp at hcbz21
        let rb_118 :=
          { etaRegs rb with sp := sp', x0 := 4096#64, x1 := pl.atomAddr malloc_contextAtomId,
                            x2 := 0#64, x3 := 0x1000#64,
                            x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                            x21 := st.ctxBrk, x22 := rb0.x22, x23 := rb0.x23, x24 := 0x1000#64,
                            pstate := addPState st.ctxBrk 1#64 }
        have hs25_118 : AllocMetaSimd25 rb0 rb_118 :=
          ⟨rfl, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq,
            hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        refine Reaches.mono_pre ?_
          (allocMeta_brk_extend (vg := vg) (deps := deps) (auxvPtr := auxvPtr) (pairs := pairs)
            (randPtr := randPtr) (rand16 := rand16) (secureByte := secureByte)
            hpl hsp0 hsp_bound hs25_118 (by rw [hmca]) rfl rfl
            hinv hinit hring havc0 hav0 hctx_nz hctx_ne1 (by omega) (by omega) hphys_cap hmguard)
        rw [hav0]
        dsimp only [rb_118, etaRegs, sp']
        unfold allocMetaSlowStackSep allocMetaSlowCtxMutSep
        rw [hmca, h28_split0]
        refine entails_drop_left
          (CodeAtomLoaded malloc_alloc_metaAtom pl ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) .discarded 4096#64 ∗
            protNoneRange st.availMetaAreaBrk (4096 * 0)) _ _ (by ac_rfl)

end VerifiedLibraries.Mallocng
end
