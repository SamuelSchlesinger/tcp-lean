/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.AllocMetaFast
public import VerifiedLibraries.Mallocng.Proofs.Deps

/-!
# `AT_RANDOM` Secret Initialization in `__malloc_alloc_meta` (`Proofs.AllocMetaInit`)

Verifies `__malloc_alloc_meta+0x5c .. 0xd8`:
- Mixes stack address `&secret` (`sp' + 0x48`),
- Scans `[__libc + 8]` `auxv` for `AT_RANDOM = 25` (`0x19`),
- Copies the high 8 bytes of the 16-byte `AT_RANDOM` buffer into `secret` via `memcpy`,
- Stores `secret` and `init_done := 1` into `__malloc_context`, restores `x21, x22`, and
  jumps back to `__malloc_alloc_meta+0x1c` in state `Pure.initSecret st secFinal`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => simp [encodeAuxvPairs]
  | cons p rest ih =>
    rcases p with ⟨k, v⟩
    simp only [encodeAuxvPairs, List.length_append, length_leBytes64, List.length_cons, ih]
    omega

/-- Register invariant across `0x60 .. 0xd0` while `x21, x22` are spilled at `sp' + 0x20`
    and `x23 .. x28`, `d8 .. d15` remain untouched. -/
structure AllocMetaSaved23 (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x50#64
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem AllocMetaSaved23.of_frame {rb0 rb : MachineRegs} (hf : AllocMetaFrame rb0 rb) :
    AllocMetaSaved23 rb0 rb :=
  ⟨hf.sp_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
    hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩

theorem AllocMetaSaved23.of_call {rb0 rb rb' : MachineRegs}
    (hs : AllocMetaSaved23 rb0 rb) (hcal : CalleeSavedPreserved rb rb') :
    AllocMetaSaved23 rb0 rb' :=
  ⟨hcal.sp_eq.trans hs.sp_eq,
    hcal.x23_eq.trans hs.x23_eq, hcal.x24_eq.trans hs.x24_eq,
    hcal.x25_eq.trans hs.x25_eq, hcal.x26_eq.trans hs.x26_eq,
    hcal.x27_eq.trans hs.x27_eq, hcal.x28_eq.trans hs.x28_eq,
    hcal.d8_eq.trans hs.d8_eq, hcal.d9_eq.trans hs.d9_eq,
    hcal.d10_eq.trans hs.d10_eq, hcal.d11_eq.trans hs.d11_eq,
    hcal.d12_eq.trans hs.d12_eq, hcal.d13_eq.trans hs.d13_eq,
    hcal.d14_eq.trans hs.d14_eq, hcal.d15_eq.trans hs.d15_eq⟩

private theorem sp_frame_offsets {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbnd : 144 ≤ sp0.toNat) :
    let sp' := sp0 - 0x50#64
    sp'.toNat % 16 = 0 ∧
    (sp' + 0x20#64).toNat = sp'.toNat + 32 ∧
    (sp' + 0x20#64).toNat % 8 = 0 ∧
    (sp' + 0x20#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp' + 0x48#64).toNat = sp'.toNat + 72 ∧
    (sp' + 0x48#64).toNat % 8 = 0 ∧
    (sp' + 0x48#64).toNat + 8 ≤ 2 ^ 64 := by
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
  have h48 : (sp' + 0x48#64).toNat = sp'.toNat + 72 := by
    rw [BitVec.toNat_add]
    change (sp'.toNat + 72) % 2 ^ 64 = _
    exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by omega, h20, by rw [h20]; omega, by rw [h20]; omega,
    h48, by rw [h48]; omega, by rw [h48]; omega⟩

private theorem stack48_split (sp' : BitVec 64) :
    ptsToUninit (sp' + 0x20#64) 48 =
      (ptsToUninit (sp' + 0x20#64) 16 ∗
        ptsToUninit (sp' + 0x30#64) 24 ∗
        ptsToUninit (sp' + 0x48#64) 8) := by
  have h1 : (48 : Nat) = 16 + (24 + 8) := rfl
  rw [h1, ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + 0x20#64) + BitVec.ofNat 64 16 = sp' + 0x30#64 := by
    rw [BitVec.add_assoc]; rfl
  have a2 : (sp' + 0x30#64) + BitVec.ofNat 64 24 = sp' + 0x48#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [a1, a2]

private theorem stack48_uninit_restore (sp' : BitVec 64) (v21 v22 sec : BitVec 64) :
    (ptsTo (sp' + 0x20#64) .full (leBytes64 v21 ++ leBytes64 v22) ∗
      ptsToUninit (sp' + 0x30#64) 24 ∗
      ptsTo (sp' + 0x48#64) .full (leBytes64 sec)) ⊢
      |==> ptsToUninit (sp' + 0x20#64) 48 := by
  rw [stack48_split sp']
  have h16 : ptsTo (sp' + 0x20#64) .full (leBytes64 v21 ++ leBytes64 v22) ⊢
      |==> ptsToUninit (sp' + 0x20#64) 16 := by
    have hl : (leBytes64 v21 ++ leBytes64 v22).length = 16 := by
      rw [List.length_append, length_leBytes64, length_leBytes64]
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  have h8 : ptsTo (sp' + 0x48#64) .full (leBytes64 sec) ⊢
      |==> ptsToUninit (sp' + 0x48#64) 8 := by
    have hl : (leBytes64 sec).length = 8 := length_leBytes64 sec
    rw [← hl]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono h16 (sepConj_mono_right _ h8)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
  exact bupd_sepConj _ _

/-- Opaque bundle of `allocMetaStateSepAt` atoms untouched by `initSecret` (when `metaAreas = []`). -/
private def allocMetaInitFrameSep (vg : VaGranularity) (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) : SepProp :=
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  mallocCtxArraysSep ctxAddr st ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk ∗
  brkOwn st.brkStart st.brkCur ∗
  ErrnoOwn ∗
  protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
  sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
  physMem physBudget ∗
  vaSlotsAt vg slotsBudget

private theorem allocMetaStateSep_eq_initFrame (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (physBudget slotsBudget : Nat) (hma : st.metaAreas = []) :
    allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (pl.atomAddr malloc_contextAtomId) .full st.secret ∗
        ptsToU32 (pl.atomAddr malloc_contextAtomId + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
        allocMetaInitFrameSep vg pl st physBudget slotsBudget) := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  unfold allocMetaStateSepAt allocMetaInitFrameSep
  rw [mallocCtxSep_eq_arrays, hmca, hma]
  dsimp only [sepList]
  simp only [emp_sepConj]
  sep_perm

private theorem allocMetaInitFrameSep_initSecret (vg : VaGranularity) (pl : LinkPlacement)
    (st : Pure.MallocngState) (secVal : BitVec 64) (physBudget slotsBudget : Nat) :
    allocMetaInitFrameSep vg pl (Pure.initSecret st secVal) physBudget slotsBudget =
      allocMetaInitFrameSep vg pl st physBudget slotsBudget := by
  unfold allocMetaInitFrameSep
  dsimp only
  rw [mallocCtxArraysSep_congr _ (st := st) (st' := Pure.initSecret st secVal)
    rfl rfl rfl rfl rfl rfl]
  dsimp only [Pure.initSecret]

attribute [irreducible] allocMetaInitFrameSep

/-- Loop invariant at `__malloc_alloc_meta+0xac` over remaining `auxv` entries `rem`. -/
private theorem allocMeta_auxv_loop {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {deps : MallocngCoreDepsIfaceAt vg onExit pl}
    {R : SepProp}
    {auxvPtr randPtr : BitVec 64}
    {rem : List (BitVec 64 × BitVec 64)}
    {rand16 : List (BitVec 8)}
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    {off secVal : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hinv : Pure.MallocngStateInv st)
    (hinit0 : st.initDone = 0)
    (hnz : ∀ p ∈ rem, p.1 ≠ 0#64)
    (hrand : ∀ p ∈ rem, p.1 = 25#64 → p.2 = randPtr)
    (hoff_add : (auxvPtr + off).toNat = auxvPtr.toNat + off.toNat)
    (hauxv_bnd : (auxvPtr + off).toNat + (rem.length + 1) * 16 ≤ 2 ^ 64)
    (hrand_len : rand16.length = 16)
    (hrand_bnd : randPtr.toNat + 16 ≤ 2 ^ 64)
    (hs23 : AllocMetaSaved23 rb0 rb)
    (hx0 : rb.x0 = auxvPtr)
    (hx19 : rb.x19 = off)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx21 : rb.x21 = rb0.sp - 0x50#64 + 0x48#64)
    (hx22 : rb.x22 = pl.symAddr "__libc")
    (hcont : ∀ (secFinal : BitVec 64) (rb1 : MachineRegs),
      AllocMetaFrame rb0 rb1 →
      rb1.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      let sp' := rb0.sp - 0x50#64
      Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x1c#64)
        ((CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
            ptsTo randPtr .discarded rand16) ∗
          regsOwn rb1 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 48 ∗
          StackBelow sp' (144 - 80) ∗
          allocMetaStateSepAt vg pl (Pure.initSecret st secFinal) physBudget slotsBudget ∗
          R)
        post) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0xac#64)
      ((CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
          ptsTo (auxvPtr + off) .discarded (encodeAuxvPairs rem) ∗
          ptsTo randPtr .discarded rand16) ∗
        regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (sp' + 0x30#64) 24 ∗
        ptsTo (sp' + 0x48#64) .full (leBytes64 secVal) ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
        R)
      post := by
  intro sp'
  rcases sp_frame_offsets hsp0 hsp_bound with
    ⟨hsp_al, _, h20_al, h20_bnd, _, h48_al, h48_bnd⟩
  induction rem generalizing rb off secVal with
  | nil =>
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    have h0_al : (pl.atomAddr malloc_contextAtomId).toNat % 8 = 0 := by
      rw [← hmca]; exact hpl.ctx_align
    have h0_bnd : (pl.atomAddr malloc_contextAtomId).toNat + 8 ≤ 2 ^ 64 := by
      rw [← hmca]
      have := ctxAddr_off_bound 0 8 hpl.ctx_bound (by decide)
      simpa using this
    have h8_al : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat % 4 = 0 := by
      rw [← hmca]
      have h8 := ctxAddr_off_align8 8 hpl.ctx_align hpl.ctx_bound (by decide) (by decide)
      omega
    have h8_bnd : (pl.atomAddr malloc_contextAtomId + 0x08#64).toNat + 4 ≤ 2 ^ 64 := by
      rw [← hmca]; exact ctxAddr_off_bound 8 4 hpl.ctx_bound (by decide)
    have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
      rw [← hmca]; exact hx20
    have hma_nil : st.metaAreas = [] := (Pure.initSecret_fields hinv hinit0).2.2.2.2.1
    have hrb : rb = { etaRegs rb with sp := sp', x0 := auxvPtr, x19 := off,
                                      x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                      x21 := sp' + 0x48#64, x22 := pl.symAddr "__libc" } := by
      dsimp only [etaRegs, sp']
      rw [← hx21, ← hs23.sp_eq, ← hx0, ← hx19, ← hx20', ← hx22, ← AtomSep.SimdRegs.eta_eq rb.simd]
    dsimp only [encodeAuxvPairs]
    rw [allocMetaStateSep_eq_initFrame vg pl st physBudget slotsBudget hma_nil, hrb]
    sym_steps 2
    sym_branch hcbz
    sym_steps 3
    rw [add_pageOf_lo12Of]
    sym_steps 4
    have hframe_eq : allocMetaInitFrameSep vg pl (Pure.initSecret st secVal) physBudget slotsBudget =
        allocMetaInitFrameSep vg pl st physBudget slotsBudget :=
      allocMetaInitFrameSep_initSecret vg pl st secVal physBudget slotsBudget
    let rb1 := { etaRegs rb with sp := sp', x0 := pl.atomAddr malloc_contextAtomId,
                                 x1 := 1#64, x2 := secVal, x19 := off,
                                 x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                 x21 := rb0.x21, x22 := rb0.x22,
                                 pstate := subPState 0#64 0x19#64 }
    have hf1 : AllocMetaFrame rb0 rb1 :=
      ⟨rfl, rfl, rfl, hs23.x23_eq, hs23.x24_eq, hs23.x25_eq, hs23.x26_eq,
        hs23.x27_eq, hs23.x28_eq,
        hs23.d8_eq, hs23.d9_eq, hs23.d10_eq, hs23.d11_eq,
        hs23.d12_eq, hs23.d13_eq, hs23.d14_eq, hs23.d15_eq⟩
    let keepRest : SepProp :=
      (CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
          ptsTo randPtr .discarded rand16) ∗
        regsOwn rb1 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl (Pure.initSecret st secVal) physBudget slotsBudget ∗
        R
    refine Reaches.mono_pre
      (P' := (ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
        ptsToUninit (sp' + 0x30#64) 24 ∗
        ptsTo (sp' + 0x48#64) .full (leBytes64 secVal)) ∗ keepRest) ?_ ?_
    · have hma_nil' : (Pure.initSecret st secVal).metaAreas = [] := hma_nil
      dsimp only [keepRest, rb1, etaRegs]
      rw [allocMetaStateSep_eq_initFrame vg pl (Pure.initSecret st secVal) physBudget slotsBudget hma_nil',
        hframe_eq]
      dsimp only [Pure.initSecret]
      sep_frame
    · refine Reaches.bupd_left (Q := ptsToUninit (sp' + 0x20#64) 48 ∗ keepRest)
        (Entails.trans (sepConj_mono_left keepRest (stack48_uninit_restore sp' rb0.x21 rb0.x22 secVal))
          (bupd_frame_r _ _)) ?_
      refine Reaches.mono_pre ?_ (hcont secVal rb1 hf1 (by rw [hmca]))
      dsimp only [keepRest]
      sep_perm
  | cons hd rest ih =>
    rcases hd with ⟨k, v⟩
    have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
    have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
      rw [← hmca]; exact hx20
    have hk_nz : k ≠ 0#64 := hnz (k, v) (.head _)
    have hnz_rest : ∀ p ∈ rest, p.1 ≠ 0#64 := fun p hp => hnz p (.tail _ hp)
    have hrand_rest : ∀ p ∈ rest, p.1 = 25#64 → p.2 = randPtr :=
      fun p hp => hrand p (.tail _ hp)
    have hsplit : ptsTo (auxvPtr + off) .discarded (encodeAuxvPairs ((k, v) :: rest)) =
        (ptsTo (auxvPtr + off) .discarded (leBytes64 k ++ leBytes64 v) ∗
          ptsTo ((auxvPtr + off) + 16#64) .discarded (encodeAuxvPairs rest)) := by
      change ptsTo (auxvPtr + off) .discarded ((leBytes64 k ++ leBytes64 v) ++ encodeAuxvPairs rest) = _
      have hlen1 : (leBytes64 k ++ leBytes64 v).length = 16 := by
        rw [List.length_append, length_leBytes64, length_leBytes64]
      have hlen2 : (encodeAuxvPairs rest).length = (rest.length + 1) * 16 :=
        encodeAuxvPairs_length rest
      have happ := ptsTo_append (addr := auxvPtr + off) (dq := .discarded)
        (bs1 := leBytes64 k ++ leBytes64 v) (bs2 := encodeAuxvPairs rest)
        (by rw [hlen1, hlen2]; simp only [List.length_cons] at hauxv_bnd; omega)
      rw [hlen1] at happ
      exact happ
    have hoff16_add : (auxvPtr + (off + 16#64)).toNat = auxvPtr.toNat + (off + 16#64).toNat := by
      simp only [List.length_cons] at hauxv_bnd
      have hoff16 : (off + 16#64).toNat = off.toNat + 16 := by
        rw [BitVec.toNat_add]
        change (off.toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      have hcur16 : ((auxvPtr + off) + 16#64).toNat = (auxvPtr + off).toNat + 16 := by
        rw [BitVec.toNat_add]
        change ((auxvPtr + off).toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [← BitVec.add_assoc, hcur16, hoff_add, hoff16, Nat.add_assoc]
    have hauxv_bnd_rest : (auxvPtr + (off + 16#64)).toNat + (rest.length + 1) * 16 ≤ 2 ^ 64 := by
      simp only [List.length_cons] at hauxv_bnd
      have hcur16 : ((auxvPtr + off) + 16#64).toNat = (auxvPtr + off).toNat + 16 := by
        rw [BitVec.toNat_add]
        change ((auxvPtr + off).toNat + 16) % 2 ^ 64 = _
        exact Nat.mod_eq_of_lt (by omega)
      rw [← BitVec.add_assoc, hcur16]
      omega
    have hrb : rb = { etaRegs rb with sp := sp', x0 := auxvPtr, x19 := off,
                                      x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                      x21 := sp' + 0x48#64, x22 := pl.symAddr "__libc" } := by
      dsimp only [etaRegs, sp']
      rw [← hx21, ← hs23.sp_eq, ← hx0, ← hx19, ← hx20', ← hx22, ← AtomSep.SimdRegs.eta_eq rb.simd]
    rw [hsplit, BitVec.add_assoc auxvPtr off 16#64, hrb]
    sym_steps 2
    sym_branch hcbz
    · exfalso
      exact hk_nz (LawfulBEq.eq_of_beq hcbz)
    · sym_branch hne
      · -- `k != 25#64`: `0xa8: add x19, x19, #0x10` -> `0xac`
        sym_step
        let rb_next := { etaRegs rb with sp := sp', x0 := auxvPtr, x1 := k, x19 := off + 0x10#64,
                                         x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                         x21 := sp' + 0x48#64, x22 := pl.symAddr "__libc",
                                         pstate := subPState k 0x19#64 }
        have hs_next : AllocMetaSaved23 rb0 rb_next :=
          ⟨rfl, hs23.x23_eq, hs23.x24_eq, hs23.x25_eq, hs23.x26_eq,
            hs23.x27_eq, hs23.x28_eq,
            hs23.d8_eq, hs23.d9_eq, hs23.d10_eq, hs23.d11_eq,
            hs23.d12_eq, hs23.d13_eq, hs23.d14_eq, hs23.d15_eq⟩
        refine Reaches.mono_pre ?_
          (ih (secVal := secVal) hnz_rest hrand_rest hoff16_add hauxv_bnd_rest hs_next
            rfl rfl (by rw [hmca]) rfl rfl)
        dsimp only [rb_next, etaRegs]
        sep_frame
      · -- `k == 25#64`: `0xbc: b 0x8c` -> `memcpy(sp' + 0x48, randPtr + 8, 8)` -> `0xa8` -> `0xac`
        have hk25 : k = 25#64 := by
          cases hbeq : (k == 25#64)
          · exfalso
            have : (k != 25#64) = true := by simp [bne, hbeq]
            rw [this] at hne
            contradiction
          · exact LawfulBEq.eq_of_beq hbeq
        have hv_eq : v = randPtr := hrand (k, v) (.head _) hk25
        subst v
        have hrand_split : ptsTo randPtr .discarded rand16 =
            (ptsTo randPtr .discarded (rand16.take 8) ∗
              ptsTo (randPtr + 8#64) .discarded (rand16.drop 8)) := by
          have ht : (rand16.take 8).length = 8 := by simp [hrand_len]
          have hd : (rand16.drop 8).length = 8 := by simp [hrand_len]
          conv => lhs; rw [← List.take_append_drop 8 rand16]
          have happ := ptsTo_append (addr := randPtr) (dq := .discarded)
            (bs1 := rand16.take 8) (bs2 := rand16.drop 8) (by omega)
          rw [ht] at happ
          exact happ
        have hdrop_len : (rand16.drop 8).length = 8 := by simp [hrand_len]
        have hr8_bnd : (randPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
          rw [BitVec.toNat_add]
          change (randPtr.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hlibc8_bnd : (pl.symAddr "__libc" + 8#64).toNat + 8 ≤ 2 ^ 64 := by
          have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
          have hb := hpl.libc_bound
          rw [BitVec.toNat_add]
          change ((pl.symAddr "__libc").toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
          rw [Nat.mod_eq_of_lt (by omega)]
          omega
        have hven := hpl.ven_am_memcpy
        have h48_le : (sp' + 72#64).toNat ≤ 2 ^ 64 - 8 := by
          have hb : (sp' + 72#64).toNat + 8 ≤ 2 ^ 64 := h48_bnd
          omega
        have hr8_le : (randPtr + 8#64).toNat ≤ 2 ^ 64 - 8 := by omega
        rw [hrand_split]
        sym_steps 6
        sym_call (deps.memcpy_ok .discarded (leBytes64 secVal) (rand16.drop 8))
        have hsec_bytes : rand16.drop 8 = leBytes64 (word64OfBytesLE rand16 8) := by
          rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]
          have hd8 : (rand16.drop 8).length = 8 := hdrop_len
          exact (List.take_of_length_le (by omega)).symm
        have h48_sec : ptsTo (sp' + 72#64) .full (rand16.drop 8) =
            ptsTo (sp' + 72#64) .full (leBytes64 (word64OfBytesLE rand16 8)) := by
          rw [hsec_bytes]
        rw [h48_sec]
        sym_steps 2
        have hs_ret : AllocMetaSaved23 rb0 rb_ret := by
          refine AllocMetaSaved23.of_call ?_ hcs
          exact ⟨rfl, hs23.x23_eq, hs23.x24_eq, hs23.x25_eq, hs23.x26_eq,
            hs23.x27_eq, hs23.x28_eq,
            hs23.d8_eq, hs23.d9_eq, hs23.d10_eq, hs23.d11_eq,
            hs23.d12_eq, hs23.d13_eq, hs23.d14_eq, hs23.d15_eq⟩
        let rb_next := { etaRegs rb_ret with sp := sp', x0 := auxvPtr, x19 := off + 0x10#64,
                                             x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                             x21 := sp' + 0x48#64,
                                             x22 := pl.symAddr "__libc",
                                             x23 := rb.x23, x24 := rb.x24, x25 := rb.x25,
                                             x26 := rb.x26, x27 := rb.x27, x28 := rb.x28,
                                             x29 := rb.x29 }
        have hs_next : AllocMetaSaved23 rb0 rb_next :=
          ⟨rfl, hs23.x23_eq, hs23.x24_eq, hs23.x25_eq, hs23.x26_eq,
            hs23.x27_eq, hs23.x28_eq,
            hs_ret.d8_eq, hs_ret.d9_eq, hs_ret.d10_eq, hs_ret.d11_eq,
            hs_ret.d12_eq, hs_ret.d13_eq, hs_ret.d14_eq, hs_ret.d15_eq⟩
        refine Reaches.mono_pre ?_
          (ih (secVal := word64OfBytesLE rand16 8) hnz_rest hrand_rest hoff16_add hauxv_bnd_rest hs_next
            rfl rfl (by rw [hmca]) rfl rfl)
        dsimp only [rb_next, etaRegs]
        rw [hrand_split]
        sep_frame

/-- Steps `__malloc_alloc_meta+0x5c .. 0xd8` when `st.initDone = 0`, reaching `0x1c` in state
    `Pure.initSecret st secFinal` (`initDone = 1`). -/
theorem allocMeta_init_secret {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {deps : MallocngCoreDepsIfaceAt vg onExit pl}
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)}
    {secureByte : BitVec 8}
    {rb0 rb : MachineRegs}
    {st : Pure.MallocngState}
    {physBudget slotsBudget : Nat}
    {post : BitVec 64 → SepProp}
    (hpl : MallocngPlacement pl)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 144 ≤ rb0.sp.toNat)
    (hf : AllocMetaFrame rb0 rb)
    (hx20 : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hinv : Pure.MallocngStateInv st)
    (hinit0 : st.initDone = 0)
    (hcont : ∀ (secFinal : BitVec 64) (rb1 : MachineRegs),
      AllocMetaFrame rb0 rb1 →
      rb1.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      let sp' := rb0.sp - 0x50#64
      Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x1c#64)
        (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
          regsOwn rb1 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 0x20#64) 48 ∗
          StackBelow sp' (144 - 80) ∗
          allocMetaStateSepAt vg pl (Pure.initSecret st secFinal) physBudget slotsBudget)
        post) :
    let sp' := rb0.sp - 0x50#64
    Reaches onExit (pl.atomAddr malloc_alloc_metaAtom.id + 0x5c#64)
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget)
      post := by
  intro sp'
  -- Duplicate persistent `MallocngCoreCodeRodataCtx` so `hcont` receives it intact!
  apply Reaches.dupl_pers
  have hpure_auxv :
      (MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ∗
        regsOwn rb ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsToUninit (sp' + 0x20#64) 48 ∗
        StackBelow sp' (144 - 80) ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢
      ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
        (∀ p ∈ pairs, p.1 = 25#64 → p.2 = randPtr) ∧
        auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
        rand16.length = 16 ∧
        randPtr.toNat + 16 ≤ 2 ^ 64⌝ := by
    unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx
    sep_frame
  apply Reaches.assert_pure hpure_auxv
  rintro ⟨hnz, hrand, hauxv_bnd, hrand_len, hrand_bnd⟩
  rcases sp_frame_offsets hsp0 hsp_bound with
    ⟨hsp_al, _, h20_al, h20_bnd, _, h48_al, h48_bnd⟩
  have hlibc8_bnd : (pl.symAddr "__libc" + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hb := hpl.libc_bound
    rw [BitVec.toNat_add]
    change ((pl.symAddr "__libc").toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hx20' : rb.x20 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId) := by
    rw [← hmca]; exact hx20
  have hrb : rb = { etaRegs rb with sp := sp',
                                    x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                    x21 := rb0.x21, x22 := rb0.x22 } := by
    dsimp only [etaRegs, sp']
    rw [← hf.sp_eq, ← hx20', ← hf.x21_eq, ← hf.x22_eq, ← AtomSep.SimdRegs.eta_eq rb.simd]
  rw [stack48_split sp', hrb]
  -- Extract the persistent code + auxv atoms from the first copy of `MallocngCoreCodeRodataCtx`:
  let subCtx : SepProp :=
    CodeAtomLoaded malloc_alloc_metaAtom pl ∗ deps.Ctx ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) .discarded auxvPtr ∗
      ptsTo (auxvPtr + 0#64) .discarded (encodeAuxvPairs pairs) ∗
      ptsTo randPtr .discarded rand16
  have hsub : MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte ⊢ subCtx := by
    dsimp only [subCtx]
    rw [BitVec.add_zero]
    unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx LibcPostInitCtx
    sep_frame
  refine Reaches.mono_pre (sepConj_mono_left _ hsub) ?_
  dsimp only [subCtx]
  sym_steps 12
  let initMul := (sp' + 0x48#64) * 0x41c64e6d#64
  let rb_loop := { etaRegs rb with sp := sp', x0 := auxvPtr, x1 := initMul, x19 := 0#64,
                                   x20 := Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtomId),
                                   x21 := sp' + 0x48#64, x22 := pl.symAddr "__libc" }
  have hs_loop : AllocMetaSaved23 rb0 rb_loop :=
    ⟨rfl, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
      hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
  have hoff0_add : (auxvPtr + 0#64).toNat = auxvPtr.toNat + (0#64 : BitVec 64).toNat := by
    rw [BitVec.add_zero]; rfl
  have hauxv_bnd0 : (auxvPtr + 0#64).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 := by
    rw [BitVec.add_zero]; exact hauxv_bnd
  refine Reaches.mono_pre ?_
    (allocMeta_auxv_loop (deps := deps)
      (R := MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
      (rem := pairs) (rand16 := rand16)
      (st := st) (physBudget := physBudget) (slotsBudget := slotsBudget)
      (off := 0#64) (secVal := initMul)
      hpl hsp0 hsp_bound hinv hinit0 hnz hrand hoff0_add hauxv_bnd0 hrand_len hrand_bnd
      hs_loop rfl rfl (by rw [hmca]) rfl rfl
      (fun secFinal rb1 hf1 hx20_1 =>
        Reaches.mono_pre (by sep_frame) (hcont secFinal rb1 hf1 hx20_1)))
  dsimp only [rb_loop, etaRegs]
  sep_perm

end VerifiedLibraries.Mallocng
end
