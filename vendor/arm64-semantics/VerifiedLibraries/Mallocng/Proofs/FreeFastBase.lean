/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocSlackPure
public import VerifiedLibraries.Mallocng.Proofs.Deps
public import VerifiedLibraries.Mallocng.Proofs.Inv
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeQueue

/-!
# `__libc_free` Frame, Epilogue, `p = NULL`, & `get_meta` Base (`FreeFastBase`)

Base definitions, pure/bitfield helpers, `p = 0#64` fast exit (`+0x00 -> +0x358`), shared epilogue
(`+0x280 .. +0x28c`), and non-null prologue + `get_meta` header validation (`+0x00 .. +0x164`)
for `VerifiedLibraries/Mallocng` `free` / `__libc_free`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. 48-Byte Stack Frame (`FreeFrame`), Epilogue (`+0x280`), & `p == NULL` (`+0x00 -> +0x358`) -/

/-- Register preservation inside `libc_freeAtom`'s 48-byte (`0x30`) frame
    (`x19, x20, x21` and `x29, x30` are spilled to `[sp', sp' + 0x28)`). -/
structure FreeFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x30#64
  x22_eq : rb.x22 = rb0.x22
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

theorem FreeFrame.of_call {rb0 rb rb' : MachineRegs}
    (hf : FreeFrame rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    FreeFrame rb0 rb' :=
  ⟨hcs.sp_eq.trans hf.sp_eq,
   hcs.x22_eq.trans hf.x22_eq, hcs.x23_eq.trans hf.x23_eq, hcs.x24_eq.trans hf.x24_eq,
   hcs.x25_eq.trans hf.x25_eq, hcs.x26_eq.trans hf.x26_eq, hcs.x27_eq.trans hf.x27_eq,
   hcs.x28_eq.trans hf.x28_eq,
   hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq, hcs.d10_eq.trans hf.d10_eq,
   hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq, hcs.d13_eq.trans hf.d13_eq,
   hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩

theorem FreeFrame.of_simd_eq {rb0 rb rb' : MachineRegs}
    (hf : FreeFrame rb0 rb) (hsp : rb'.sp = rb0.sp - 0x30#64)
    (hx22 : rb'.x22 = rb.x22) (hx23 : rb'.x23 = rb.x23) (hx24 : rb'.x24 = rb.x24)
    (hx25 : rb'.x25 = rb.x25) (hx26 : rb'.x26 = rb.x26) (hx27 : rb'.x27 = rb.x27)
    (hx28 : rb'.x28 = rb.x28) (hsimd : rb'.simd = rb.simd) :
    FreeFrame rb0 rb' :=
  ⟨hsp,
   hx22.trans hf.x22_eq, hx23.trans hf.x23_eq, hx24.trans hf.x24_eq,
   hx25.trans hf.x25_eq, hx26.trans hf.x26_eq, hx27.trans hf.x27_eq,
   hx28.trans hf.x28_eq,
   by rw [hsimd]; exact hf.d8_eq, by rw [hsimd]; exact hf.d9_eq,
   by rw [hsimd]; exact hf.d10_eq, by rw [hsimd]; exact hf.d11_eq,
   by rw [hsimd]; exact hf.d12_eq, by rw [hsimd]; exact hf.d13_eq,
   by rw [hsimd]; exact hf.d14_eq, by rw [hsimd]; exact hf.d15_eq⟩

/-- Spilled 48-byte (`0x30`) local stack frame of `__libc_free` at `sp' = rb0.sp - 0x30#64`. -/
def freeStackLocalSep (rb0 : MachineRegs) (sp' : BitVec 64) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗
  ptsToUninit (sp' + 0x28#64) 8

/-- Full stack ownership inside `__libc_free`: 48-byte local frame + 1632-byte remaining stack. -/
def freeStackFullSep (rb0 : MachineRegs) (sp' : BitVec 64) : SepProp :=
  freeStackLocalSep rb0 sp' ∗ StackBelow sp' 1632

/-- Generic return postcondition of `__libc_free` (`stackNeed := 1680`) for arbitrary `heapOut`. -/
def freeHeapRetPost (rb0 : MachineRegs) (heapOut : SepProp) (retPc : BitVec 64) : SepProp :=
  ⌜retPc = rb0.x30⌝ ∗
  ∃ₛ rb' : MachineRegs,
    ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp 1680 ∗
    heapOut

/-- Return postcondition of `freeBudgetSpec` (`stackNeed := 1680`) over `MallocngHeapAt vg γ pl`. -/
def freeRetPostAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (refund physAvail slotsAvail : Nat) (retPc : BitVec 64) : SepProp :=
  freeHeapRetPost rb0
    ((freeBudgetSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680).post
      rb0 rb0)
    retPc

/-- Return postcondition of `freeBudgetSpec` (`stackNeed := 1680`) under `AbiCallOk.of_exact_stack`. -/
def freeRetPost (γ : GName) (pl : LinkPlacement) (rb0 : MachineRegs)
    (refund physAvail slotsAvail : Nat) (retPc : BitVec 64) : SepProp :=
  freeHeapRetPost rb0
    ((freeBudgetSpec (MallocngHeap γ pl) (MallocngBlock γ) refund physAvail slotsAvail 1680).post
      rb0 rb0)
    retPc

@[simp] theorem freeRetPostAt_gib64 : freeRetPostAt .gib64 = freeRetPost := by
  funext γ pl rb0 refund pa sa retPc
  unfold freeRetPostAt freeRetPost
  rw [MallocngHeapAt_gib64]

theorem reaches_bind_regs_free {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

theorem sp_sub48_aligned16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) (hsp48 : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 48 ≤ sp.toNat; omega))]
  change (sp.toNat - 48) % 16 = 0
  omega

theorem stack48_split_free (sp' : BitVec 64) :
    ptsToUninit sp' 48 =
      (ptsToUninit sp' 16 ∗ ptsToUninit (sp' + 0x10#64) 16 ∗
        ptsToUninit (sp' + 0x20#64) 8 ∗ ptsToUninit (sp' + 0x28#64) 8) := by
  have h0 : (48 : Nat) = 16 + (16 + (8 + 8)) := rfl
  rw [h0, ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide)]
  have a1 : (sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 = sp' + 0x20#64 := by
    rw [BitVec.add_assoc]; rfl
  have a2 : (sp' + 0x20#64) + BitVec.ofNat 64 8 = sp' + 0x28#64 := by
    rw [BitVec.add_assoc]; rfl
  change (ptsToUninit sp' 16 ∗ (ptsToUninit (sp' + 0x10#64) 16 ∗
    (ptsToUninit ((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) 8 ∗
      ptsToUninit (((sp' + BitVec.ofNat 64 16) + BitVec.ofNat 64 16) + BitVec.ofNat 64 8) 8))) = _
  rw [a1, a2]

/-- Shared epilogue `+0x280 .. +0x28c` (`ldp x19, x20, [sp, #0x10]; ldr x21, [sp, #0x20];
    ldp x29, x30, [sp], #0x30; ret`), collapsing the 48-byte frame back into `StackBelow rb0.sp 1680`. -/
theorem step_free_epilogue_280 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {heapOut : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 1680 ≤ rb0.sp.toNat)
    (hf : FreeFrame rb0 rb) :
    let sp' := rb0.sp - 0x30#64
    Reaches onExit (pl.atomAddr libc_freeAtom.id + 0x280#64)
      (ctx ∗ regsOwn rb ∗ freeStackFullSep rb0 sp' ∗ heapOut)
      (freeHeapRetPost rb0 heapOut) := by
  intro sp'
  have hsp48 : 48 ≤ rb0.sp.toNat := by omega
  have hsp'_al : sp'.toNat % 16 = 0 := sp_sub48_aligned16 hsp0 hsp48
  have hsp_back : sp' + 48#64 = rb0.sp := by dsimp only [sp']; bv_omega
  have hrb : rb = { rb with sp := sp' } := by
    rw [AtomSep.MachineRegs.eta_eq rb, hf.sp_eq]
  rcases hf with ⟨_, hx22, hx23, hx24, hx25, hx26, hx27, hx28,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hpre_eq :
      (ctx ∗ regsOwn rb ∗ freeStackFullSep rb0 sp' ∗ heapOut) =
        (ctx ∗ regsOwn rb ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToU64 (sp' + 0x20#64) .full rb0.x21 ∗
          ptsToUninit (sp' + 0x28#64) 8 ∗
          StackBelow sp' 1632 ∗ heapOut) := by
    unfold freeStackFullSep freeStackLocalSep; sep_perm
  rw [hpre_eq, hrb]
  sym_steps 4
  rw [hsp_back]
  dsimp only [sp']
  sym_stack_free
  unfold freeHeapRetPost
  sym_ret

/-- Fast exit `+0x00 -> +0x358` when `p = 0#64` for arbitrary `heapOut`. -/
theorem step_free_null_0 {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    {rb0 : MachineRegs} {heapOut : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_freeAtom pl)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hx0_null : rb0.x0 = 0#64) :
    Reaches onExit (pl.atomAddr libc_freeAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ heapOut)
      (freeHeapRetPost rb0 heapOut) := by
  have hregs0 : regsOwn rb0 = regsOwn { etaRegs rb0 with x0 := 0#64 } := by
    congr 1; rw [etaRegs_eq rb0]; dsimp only [etaRegs]; rw [hx0_null]
  rw [hregs0]; dsimp only [etaRegs]
  sym_steps 2
  unfold freeHeapRetPost
  sym_ret

/-! ## 2. Pure Preservation & Fast-Path Invariant Lemmas -/

theorem vacateSlotState_sc0_act {st : Pure.MallocngState} {gPos idx : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  unfold Pure.vacateSlotState
  cases hget : st.groups[gPos]? with
  | none => exact hsc0
  | some g0 =>
    dsimp only
    intro gx hgx hsc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases heq : i = gPos
    · subst heq
      rw [List.getElem?_eq_getElem hi_old] at hget; injection hget with hget; subst hget
      rw [List.getElem_set_self] at hsc ⊢; dsimp only at hsc ⊢
      exact hsc0 _ (List.getElem_mem hi_old) hsc
    · rw [List.getElem_set_ne (Ne.symm heq)] at hsc ⊢
      exact hsc0 _ (List.getElem_mem hi_old) hsc

theorem vacateSlotState_last0_sc {st : Pure.MallocngState} {gPos idx : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) := by
  unfold Pure.vacateSlotState
  cases hget : st.groups[gPos]? with
  | none => exact hlast0
  | some g0 =>
    dsimp only
    intro gx hgx hsc h0 hmp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases heq : i = gPos
    · subst heq
      rw [List.getElem?_eq_getElem hi_old] at hget; injection hget with hget; subst hget
      rw [List.getElem_set_self] at hsc h0 hmp ⊢; dsimp only at hsc h0 hmp ⊢
      exact hlast0 _ (List.getElem_mem hi_old) hsc h0 hmp
    · rw [List.getElem_set_ne (Ne.symm heq)] at hsc h0 hmp ⊢
      exact hlast0 _ (List.getElem_mem hi_old) hsc h0 hmp

theorem vacateSlotState_sc48_stride {st : Pure.MallocngState} {gPos idx : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.vacateSlotState st gPos idx hdr3).groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  unfold Pure.vacateSlotState
  cases hget : st.groups[gPos]? with
  | none => exact hstr
  | some g0 =>
    dsimp only
    intro gx hgx hsc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgx
    have hi_old : i < st.groups.length := by simpa using hi
    by_cases heq : i = gPos
    · subst heq
      rw [List.getElem?_eq_getElem hi_old] at hget; injection hget with hget; subst hget
      rw [List.getElem_set_self] at hsc ⊢; dsimp only at hsc
      change st.groups[i].stride < 2 ^ 31
      exact hstr _ (List.getElem_mem hi_old) hsc
    · rw [List.getElem_set_ne (Ne.symm heq)] at hsc ⊢
      exact hstr _ (List.getElem_mem hi_old) hsc

private theorem getElem_of_list_eq {α : Type} {l1 l2 : List α} (h : l1 = l2)
    {i : Nat} {h1 : i < l1.length} {h2 : i < l2.length} :
    l1[i]'h1 = l2[i]'h2 := by
  subst h; rfl

private theorem getElem_of_both_eq {α : Type} {l1 l2 : List α} (hl : l1 = l2)
    {i1 i2 : Nat} (hi : i1 = i2) {h1 : i1 < l1.length} {h2 : i2 < l2.length} :
    l1[i1]'h1 = l2[i2]'h2 := by
  subst hl; subst hi; rfl

/-- Extract `(∀ g ∈ st.groups, GroupWf st g)` and `(∀ ma ∈ st.metaAreas, ...)` and non-ring clause
    cleanly from `MallocngStateInv st`. -/
theorem mallocngStateInv_group_props {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) :
    (∀ g ∈ st.groups, Pure.GroupWf st g) ∧
    (∀ ma ∈ st.metaAreas,
      ma.base ≠ 0#64 ∧ ma.base.toNat % 4096 = 0 ∧
      Pure.PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
      ma.base.toNat + 4096 ≤ Pure.PURE_USER_VA_LIMIT ∧
      ma.carvedSlots ≤ Pure.META_AREA_NSLOTS) ∧
    (∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32)) := by
  unfold Pure.MallocngStateInv at hinv
  rcases hinv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hma, _, _, _, _, _, hgw, _, _, ⟨_, hnotin⟩, _, _⟩
  exact ⟨hgw, hma, hnotin⟩

/-- When `g.freedMask ≠ 0#32` on a vacated `.userAlloc` group `g = st.groups[gPos]`, `g` is a
    slotted `sc < 48` group already present in `st.activeRings[g.sc]` with `freePhysRefund req = 0`. -/
theorem vacated_fastpath_in_ring {st : Pure.MallocngState} {gPos idx allocId req off : Nat}
    {hdr3 : BitVec 8 × BitVec 16}
    (hinv : Pure.MallocngStateInv st)
    (hgPos : gPos < st.groups.length)
    (hidx : idx < (st.groups[gPos]'hgPos).slots.length)
    (hsl : (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off)
    (hvac : Pure.VacatedSlotState (Pure.vacateSlotState st gPos idx hdr3) gPos idx)
    (hfm_nz : (st.groups[gPos]'hgPos).freedMask ≠ 0#32) :
    let st1 := Pure.vacateSlotState st gPos idx hdr3
    let g1 := st1.groups[gPos]'hvac.1
    (g1.sc < 48 ∧
      Pure.sizeClassStride g1.sc ≤ g1.stride ∧
      ∀ hsc : g1.sc < st1.activeRings.length, g1.groupId ∈ st1.activeRings[g1.sc]'hsc) ∧
    Pure.freePhysRefund req = 0 := by
  intro st1 g1
  obtain ⟨hgw_all, _, hnotin_all⟩ := mallocngStateInv_group_props hinv
  let g := st.groups[gPos]'hgPos
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hgw : Pure.GroupWf st g := hgw_all g hg_mem
  have hfacts := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hgrps : st1.groups = st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  have hg1_eq : g1 = { g with slots := g.slots.set idx (.free (some hdr3)) } := by
    have hlen : gPos < (st.groups.set gPos { g with slots := g.slots.set idx (.free (some hdr3)) }).length := by
      simpa using hgPos
    change st1.groups[gPos]'hvac.1 = _
    rw [getElem_of_list_eq hgrps (h1 := hvac.1) (h2 := hlen), List.getElem_set_self]
  have hg1_sc : g1.sc = g.sc := by rw [hg1_eq]
  have hg1_gid : g1.groupId = g.groupId := by rw [hg1_eq]
  have hg1_stride : g1.stride = g.stride := by rw [hg1_eq]; rfl
  have hsc48 : g.sc < 48 := by
    rcases hfacts.sc_cases with h48 | h63
    · exact h48
    · exfalso
      have hlast0 : g.lastIdx = 0 := (hgw.2.2.2.2.2.2.2.2.2.1 h63).1
      have hfm_lt : g.freedMask.toNat < 2 ^ (g.lastIdx + 1) :=
        hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hlast0] at hfm_lt
      have hidx0 : idx = 0 := by have := hfacts.idx_le_act; have := hfacts.act_le_last; omega
      have hb0 : g.freedMask.getLsbD 0 = false := by simpa [hidx0] using hfacts.freed_false
      apply hfm_nz
      apply BitVec.eq_of_toNat_eq
      change g.freedMask.toNat = 0
      have hmod : g.freedMask.toNat % 2 = 0 := by
        simpa [BitVec.getLsbD] using hb0
      omega
  have hstride_ge : Pure.sizeClassStride g.sc ≤ g.stride :=
    hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hsc48 (Or.inr hfm_nz)
  have hin_ring : ∀ hsc : g.sc < st.activeRings.length, g.groupId ∈ st.activeRings[g.sc]'hsc := by
    intro hsc
    exact Classical.byContradiction fun hnot => by
      have hnot_all : ∀ hsc' : g.sc < st.activeRings.length, g.groupId ∉ st.activeRings[g.sc]'hsc' :=
        fun _ => hnot
      have hnotin_inv := hnotin_all g hg_mem (Or.inr hnot_all)
      exact hfm_nz (hnotin_inv.2.2 hsc48).2
  have hreq_lt : req < Pure.MMAP_THRESHOLD := by
    exact Classical.byContradiction fun hge => by
      have hge' : Pure.MMAP_THRESHOLD ≤ req := by omega
      have hw_slot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      rw [hsl] at hw_slot
      have h63 : g.sc = Pure.MMAP_SC := hw_slot.2.2.2.2.1 hge'
      change g.sc = 63 at h63
      omega
  have href0 : Pure.freePhysRefund req = 0 := by
    unfold Pure.freePhysRefund; simp [hreq_lt]
  have har_eq : st1.activeRings = st.activeRings := by
    dsimp only [st1, Pure.vacateSlotState]; rw [List.getElem?_eq_getElem hgPos]
  refine ⟨⟨by rw [hg1_sc]; exact hsc48, by rw [hg1_sc, hg1_stride]; exact hstride_ge, ?_⟩, href0⟩
  intro hsc1
  have hsc0 : g.sc < st.activeRings.length := by rw [← hg1_sc, ← har_eq]; exact hsc1
  have hring_eq : st1.activeRings[g1.sc]'hsc1 = st.activeRings[g.sc]'hsc0 :=
    getElem_of_both_eq har_eq hg1_sc
  rw [hring_eq, hg1_gid]
  exact hin_ring hsc0

/-! ## 3. `packMetaFlags`, Page-Mask, & IB-Header / Suffix Helpers -/

theorem free_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := [v.extractLsb' 0 8])
    (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

theorem free_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq) (bs1 := leBytes16 (v.extractLsb' 0 16))
    (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem pow2_mono_f (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem getLsbD_ofNat_false_f {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem free_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 8)) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi5 : i < 5
  · have hi8 : i < 8 := by omega
    have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi8, hi, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono_f 5 i (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono_f 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem free_packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hmp : mapPages < 2 ^ 52) :
    (Pure.packMetaFlags lastIdx freeable sc mapPages) &&& 0xfffffffffffff000#64 =
      BitVec.ofNat 64 (mapPages * 4096) := by
  have hsh : (BitVec.ofNat 64 mapPages <<< 12) = BitVec.ofNat 64 (mapPages * 4096) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : mapPages < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : mapPages * 4096 < 2 ^ 64)]; omega
  rw [← hsh]; unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp only [hmask, hi12, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_f 5 i (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono_f 12 i (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono_f 6 (i - 6) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

theorem free_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
    (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      ((Pure.packMetaFlags lastIdx freeable sc mapPages).extractLsb' 0 16)) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli : (BitVec.ofNat 64 (lastIdx % 32)).getLsbD (6 + i) = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_f 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono_f 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono_f 6 i (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono_f 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

theorem free_packMetaFlags_lo16_and_fc0 {lastIdx mapPages : Nat} {freeable : Bool} :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 ((Pure.packMetaFlags lastIdx freeable 63 mapPages).extractLsb' 0 16)) &&&
        0xfc0#32) = 0xfc0#64 := by
  unfold Pure.packMetaFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
    BitVec.getLsbD_extractLsb', Nat.zero_add]
  by_cases hi12 : i < 12
  · by_cases hi6 : i < 6
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = false := by revert hi6; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false := by revert hi6; decide +revert
      simp only [hi, show i < 32 by omega, hm, hm64, decide_true, Bool.true_and, Bool.and_false]
    · have hm : (0xfc0#32 : BitVec 32).getLsbD i = true := by revert hi6 hi12; decide +revert
      have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = true := by revert hi6 hi12; decide +revert
      have h63 : (BitVec.ofNat 64 (63 % 64)).getLsbD (i - 6) = true := by revert hi6 hi12; decide +revert
      simp only [hi, show i < 32 by omega, show i < 16 by omega, show ¬(i < 6) by omega, hi12,
        hm, hm64, h63, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true, Bool.or_true, Bool.true_or]
  · have hm64 : (0xfc0#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_f 12 i (by omega)))
    by_cases hi32 : i < 32
    · have hm32 : (0xfc0#32 : BitVec 32).getLsbD i = false :=
        getLsbD_ofNat_false_f (Nat.lt_of_lt_of_le (by decide : 0xfc0 < 2 ^ 12) (pow2_mono_f 12 i (by omega)))
      simp only [hi, hi32, hm32, hm64, decide_true, Bool.true_and, Bool.and_false]
    · simp only [hi, hi32, hm64, decide_true, decide_false, Bool.true_and, Bool.false_and]

theorem free_and_page_mask (v : BitVec 64) :
    v &&& 0xfffffffffffff000#64 = BitVec.ofNat 64 ((v.toNat / 4096) * 4096) := by
  have hsh : v &&& 0xfffffffffffff000#64 = (v >>> 12) <<< 12 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases hi12 : i < 12
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
      simp only [hm, hi12, decide_true, Bool.and_false, Bool.not_true, Bool.false_and]
    · have hm : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = true := by revert hi12 hi; decide +revert
      simp only [hm, hi12, hi, show 12 + (i - 12) = i by omega,
        decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.and_true]
  rw [hsh]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem free_page_and_of_lt4096 {base : BitVec 64} {d : Nat}
    (hal : base.toNat % 4096 = 0) (_hbnd : base.toNat + 4096 ≤ 2 ^ 64) (hd : d < 4096) :
    (base + BitVec.ofNat 64 d) &&& 0xfffffffffffff000#64 = base := by
  rw [free_and_page_mask]; apply BitVec.eq_of_toNat_eq
  have hadd : (base + BitVec.ofNat 64 d).toNat = base.toNat + d := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : d < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + d < 2 ^ 64)]
  rw [hadd, show (base.toNat + d) / 4096 * 4096 = base.toNat by omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt base.isLt]

theorem free_sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [htr, hse]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

theorem ibHdrByte_toNat_eq_free {idx remSlack : Nat} (hidx : idx < 32) :
    (Pure.ibHdrByte idx remSlack).toNat = idx + 32 * Pure.ibHdrTag5 remSlack := by
  have htag : Pure.ibHdrTag5 remSlack < 8 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  unfold Pure.ibHdrByte
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      (BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5))).toNat = i.val + 32 * j.val := by decide
  exact hfin ⟨idx, hidx⟩ ⟨Pure.ibHdrTag5 remSlack, htag⟩

theorem ibHdrByte_and1f_free {idx remSlack : Nat} (hidx : idx < 32) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) &&& 0x1f#32) =
      BitVec.ofNat 64 idx := by
  apply BitVec.eq_of_toNat_eq
  have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx
  have htag_le : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and,
    BitVec.toNat_ofNat, htn, Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  change ((idx + 32 * Pure.ibHdrTag5 remSlack) &&& (2 ^ 5 - 1)) % 2 ^ 64 = idx
  rw [Nat.and_two_pow_sub_one_eq_mod, show (idx + 32 * Pure.ibHdrTag5 remSlack) % 32 = idx by omega,
    Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]

theorem ibHdrByte_ubfx5_3_free {idx remSlack : Nat} (hidx : idx < 32) :
    ((BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack)) >>> 5) &&&
      BitVec.ofNat 64 (Nat.shiftLeft 1 3 - 1) =
      BitVec.ofNat 64 (Pure.ibHdrTag5 remSlack) := by
  have htn := ibHdrByte_toNat_eq_free (remSlack := remSlack) hidx
  have htag_le : Pure.ibHdrTag5 remSlack ≤ 5 := by
    unfold Pure.ibHdrTag5; split <;> (try split) <;> omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.zeroExtend, BitVec.toNat_setWidth,
    htn, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : idx + 32 * Pure.ibHdrTag5 remSlack < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : Pure.ibHdrTag5 remSlack < 2 ^ 64)]
  change (((idx + 32 * Pure.ibHdrTag5 remSlack) / 32) &&& 7) = Pure.ibHdrTag5 remSlack
  rw [show (idx + 32 * Pure.ibHdrTag5 remSlack) / 32 = Pure.ibHdrTag5 remSlack by omega,
    Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.mod_eq_of_lt (by omega)]

theorem ibHeaderBytes_split_free (ptr : BitVec 64) (idx remSlack offset16 : Nat) :
    ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) =
      (ptsToU8 (ptr - 4#64) .full 0#8 ∗
       ptsToU8 (ptr - 3#64) .full (Pure.ibHdrByte idx remSlack) ∗
       ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16)) := by
  unfold Pure.ibHeaderBytes ptsToU8 ptsToU16
  have h1 : [0#8, Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16) =
      [0#8] ++ ([Pure.ibHdrByte idx remSlack] ++ leBytes16 (BitVec.ofNat 16 offset16)) := rfl
  rw [h1, ptsTo_append (by simp), ptsTo_append (by simp)]
  have a1 : (ptr - 4#64) + BitVec.ofNat 64 [0#8].length = ptr - 3#64 := by dsimp; bv_omega
  have a2 : (ptr - 3#64) + BitVec.ofNat 64 [Pure.ibHdrByte idx remSlack].length = ptr - 2#64 := by
    dsimp; bv_omega
  rw [a1, a2]

end VerifiedLibraries.Mallocng
end
