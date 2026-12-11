/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Realloc

/-!
# Verification of `__malloc_allzerop` & Extended Placement (`VerifiedLibraries.Mallocng.Proofs.Allzerop`)

Provides:
1. Additive link-placement hypotheses `MallocngExtPlacement pl` (all fields defaulting to
   `:= by decide`) and persistent code context `MallocngExtCodeCtx pl` covering `__malloc_allzerop`,
   `calloc`, `aligned_alloc`, and `posix_memalign` without modifying `MallocngPlacement` or
   `MallocngCodeCtx`.
2. Pure characterization `allzeropGroupResult g` and `slottedOpenIdStepAt_allzerop_zero` showing
   that `malloc(req)` for `1 ≤ req ≤ CALLOC_ALLZEROP_ZERO_MAX` (`10,908`, `sc ≤ 33`) always lands
   in a slotted group whose stride satisfies `allzeropGroupResult g = 0#64`.
3. Verification of both the weak stub `mallocng_calloc_malloc_allzeropAtom` (`mov w0, #0; ret`)
   and the strong `malloc_allzeropAtom` (`0x00 .. 0x168`), plus `@[fn_spec "__malloc_allzerop"]`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Additive Placement & Persistent Code Context for Extended Allocator Entrypoints -/

/-- Additive link-placement hypotheses for `__malloc_allzerop`, `calloc`, `aligned_alloc`, and
    `posix_memalign`. Keeping these separate from `MallocngPlacement` preserves compatibility for
    linked binaries that garbage-collect `calloc` / `aligned_alloc` / `posix_memalign`. -/
structure MallocngExtPlacement (pl : LinkPlacement) : Prop where
  sym_allzerop : pl.symAddr "__malloc_allzerop" = pl.atomAddr malloc_allzeropAtom.id := by decide
  ndef_allzerop : pl.undefWeak "__malloc_allzerop" = false := by decide
  sym_calloc : pl.symAddr "calloc" = pl.atomAddr callocAtom.id := by decide
  sym_aligned_alloc : pl.symAddr "aligned_alloc" = pl.atomAddr aligned_allocAtom.id := by decide
  sym_posix_memalign : pl.symAddr "posix_memalign" = pl.atomAddr posix_memalignAtom.id := by decide
  ven_calloc_malloc : pl.veneerAt callocAtom.id 0x20 = none := by decide
  ven_calloc_memset1 : pl.veneerAt callocAtom.id 0x58 = none := by decide
  ven_calloc_errno : pl.veneerAt callocAtom.id 0x98 = none := by decide
  ven_calloc_allzerop : pl.veneerAt callocAtom.id 0xac = none := by decide
  ven_calloc_memset2 : pl.veneerAt callocAtom.id 0xdc = none := by decide
  ven_aa_malloc : pl.veneerAt aligned_allocAtom.id 0x60 = none := by decide
  ven_aa_errno1 : pl.veneerAt aligned_allocAtom.id 0x90 = none := by decide
  ven_aa_errno2 : pl.veneerAt aligned_allocAtom.id 0xac = none := by decide
  ven_pm_aa : pl.veneerAt posix_memalignAtom.id 0x24 = none := by decide
  ven_pm_errno : pl.veneerAt posix_memalignAtom.id 0x44 = none := by decide

/-- Persistent code-atom context for `__malloc_allzerop`, `calloc`, `aligned_alloc`, and
    `posix_memalign`. -/
def MallocngExtCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded malloc_allzeropAtom pl ∗
  CodeAtomLoaded callocAtom pl ∗
  CodeAtomLoaded aligned_allocAtom pl ∗
  CodeAtomLoaded posix_memalignAtom pl

instance instSepPersistentMallocngExtCodeCtx (pl : LinkPlacement) :
    SepPersistent (MallocngExtCodeCtx pl) := by
  unfold MallocngExtCodeCtx
  infer_instance

/-! ## 2. Pure `__malloc_allzerop` Group Result & `CALLOC_ALLZEROP_ZERO_MAX` Bound -/

/-- Exact maximum request size (`sizeClassStride 33 - 4 = 682 * 16 - 4 = 10,908`) for which strong
    `__malloc_allzerop` is guaranteed to return `0#64` on a block freshly returned by `malloc(req)`
    (covering both the `1 .. 4095` fast path and `4096 .. 10,908` multi-page `mal0_clear` loop). -/
def CALLOC_ALLZEROP_ZERO_MAX : Nat := 10908

/-- Exact `0#64` / `1#64` return value computed by `malloc_allzeropAtom` for a live block in `g`. -/
def allzeropGroupResult (g : Pure.GroupDesc) : BitVec 64 :=
  if g.sc = Pure.MMAP_SC ∨
      (g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc) then
    1#64
  else
    0#64

theorem allzeropGroupResult_zero_or_one (g : Pure.GroupDesc) :
    allzeropGroupResult g = 0#64 ∨ allzeropGroupResult g = 1#64 := by
  unfold allzeropGroupResult; split <;> simp

/-- For any slotted group (`g.sc < 48`), `allzeropGroupResult g` is `1#64` iff
    `isTrimmedSingleMmapGroup g = true` and `0#64` otherwise. -/
theorem allzeropGroupResult_eq_of_sc_lt48 {g : Pure.GroupDesc} (hsc48 : g.sc < 48) :
    allzeropGroupResult g = if isTrimmedSingleMmapGroup g then 1#64 else 0#64 := by
  unfold allzeropGroupResult isTrimmedSingleMmapGroup
  have hne63 : g.sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
  by_cases h : g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc
  · simp [hne63, hsc48, h]
  · simp [hne63, hsc48, h]

/-- Every group in `MallocngStateInv` with `g.sc < 28` has `allzeropGroupResult g = 0#64`. -/
theorem allzeropGroupResult_eq_zero_of_sc_lt28 {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hg : g ∈ st.groups) (hsc28 : g.sc < 28) :
    allzeropGroupResult g = 0#64 := by
  unfold allzeropGroupResult
  refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
  rcases hcond with h63 | ⟨hl0, hmp, hlt⟩
  · rw [h63] at hsc28; exact absurd hsc28 (by decide)
  · rcases hinv.single_mmap_sc_ge28 g hg (by omega) hl0 hmp with hge28 | ⟨hsc27, hmp1⟩
    · omega
    · rw [hsc27, hmp1] at hlt
      exact absurd hlt (by decide)

private theorem sizeToClass_le27_of_le4076 (req : Nat) (hle : req ≤ 4076) :
    Pure.sizeToClass req ≤ 27 := by
  have hfin : ∀ a : Fin 8, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 254 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 27 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 254 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem sizeToClass_le31_of_le8172 (req : Nat) (hle : req ≤ 8172) :
    Pure.sizeToClass req ≤ 31 := by
  have hfin : ∀ a : Fin 16, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 510 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 31 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 510 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem sizeToClass_le33_of_le10908 (req : Nat) (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX) :
    Pure.sizeToClass req ≤ 33 := by
  unfold CALLOC_ALLZEROP_ZERO_MAX at hle
  have hfin : ∀ a : Fin 22, ∀ b : Fin 32,
      a.val * 32 + b.val ≤ 681 → Pure.sizeToClassFromQ (a.val * 32 + b.val) ≤ 33 := by decide
  let q := (req + 3) / 16
  have hq : q ≤ 681 := by dsimp only [q]; omega
  have heq : (q / 32) * 32 + q % 32 = q := by omega
  simpa only [Pure.sizeToClass, heq] using hfin ⟨q / 32, by omega⟩ ⟨q % 32, by omega⟩ (by dsimp only; omega)

private theorem slottedChoice_bounds_10908 {req sc : Nat}
    (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX) (hch : SlottedSizeClassChoice req sc) :
    sc ≤ 33 ∧ (28 ≤ sc → 4077 ≤ req) ∧ (32 ≤ sc → 8173 ≤ req) := by
  have h33 := sizeToClass_le33_of_le10908 req hle
  rcases hch with rfl | ⟨hlt32, _, _, rfl⟩
  · refine ⟨h33, fun h28 => ?_, fun h32 => ?_⟩
    · exact Classical.byContradiction fun h => by
        have := sizeToClass_le27_of_le4076 req (by omega); omega
    · exact Classical.byContradiction fun h => by
        have := sizeToClass_le31_of_le8172 req (by omega); omega
  · refine ⟨by omega, fun h28 => ?_, fun _ => by omega⟩
    exact Classical.byContradiction fun h => by
      have := sizeToClass_le27_of_le4076 req (by omega); omega

private theorem no_userAlloc_ge_nextAllocId {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) {g : Pure.GroupDesc} (hg : g ∈ st.groups)
    {idx aid req off : Nat} (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc aid req off) :
    aid < st.nextAllocId := by
  have hgw := inv_groups_wf hinv g hg
  have hslot := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
  rw [hsl] at hslot
  exact hslot.2.1

/-- For `1 ≤ req ≤ CALLOC_ALLZEROP_ZERO_MAX` (`10,908`), any `SlottedOpenIdStepAt` commits `allocId`
    into a group `g` with `allzeropGroupResult g = 0#64`. -/
theorem slottedOpenIdStepAt_allzerop_zero {vg : VaGranularity}
    {req physBudget slotsBudget allocId physRem slotsRem : Nat}
    {st st'' : Pure.MallocngState}
    (hle : req ≤ CALLOC_ALLZEROP_ZERO_MAX)
    (hstep : SlottedOpenIdStepAt vg false req physBudget slotsBudget st st'' allocId physRem slotsRem)
    {gPos idx off : Nat} (hgPos : gPos < st''.groups.length)
    (hidx : idx < (st''.groups[gPos]'hgPos).slots.length)
    (hsl : (st''.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off) :
    allzeropGroupResult (st''.groups[gPos]'hgPos) = 0#64 := by
  obtain ⟨_, _, _, _, _, _, sc, gPos0, st', hgPos0, off0,
    haid, hsc48, hchoice, hok, _, _, _, hst''⟩ := hstep
  dsimp only at hst''
  subst hst''
  obtain ⟨hsc33, hge28_req, hge32_req⟩ := slottedChoice_bounds_10908 hle hchoice
  let g0 := st'.groups[gPos0]'hgPos0
  let g0' : Pure.GroupDesc :=
    { g0 with availMask := Pure.popLowestBit32 g0.availMask
              slots := g0.slots.set (Pure.ctz32Pure g0.availMask) (.userAlloc st'.nextAllocId req off0) }
  have hgPos' : gPos < st'.groups.length := by
    simpa [Pure.commitUserAllocState] using hgPos
  rcases hok with ⟨hinv', hgPos_ok, hsc_eq, hav_ne, _⟩ |
      ⟨st₁, metaAddr, groupAddr, mapPages, hdr3, htrim, hst', hgPos0_eq⟩
  · -- Case 1: standard `MallocngStateInv st'` with `g0.availMask ≠ 0#32`:
    have hg_eq : gPos = gPos0 := Classical.byContradiction fun hne => by
      have hg_unch : (Pure.commitUserAllocState st' gPos0 g0').groups[gPos]'hgPos =
          st'.groups[gPos]'hgPos' := by
        dsimp only [Pure.commitUserAllocState]
        exact List.getElem_set_ne (Ne.symm hne) hgPos
      have hsl' : (st'.groups[gPos]'hgPos').slots[idx]'(hg_unch ▸ hidx) = .userAlloc allocId req off := by
        change (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots[idx] = _ at hsl
        simpa [hg_unch] using hsl
      have hlt := no_userAlloc_ge_nextAllocId hinv' (List.getElem_mem hgPos') _ hsl'
      omega
    subst hg_eq
    have hg''_eq : (Pure.commitUserAllocState st' gPos g0').groups[gPos]'hgPos = g0' := by
      simp [Pure.commitUserAllocState]
    rw [hg''_eq]
    have hgw0 := inv_groups_wf hinv' g0 (List.getElem_mem hgPos0)
    have hstr_ge : Pure.sizeClassStride g0.sc ≤ g0.stride :=
      hgw0.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hsc_eq ▸ hsc48) (Or.inl hav_ne)
    unfold allzeropGroupResult
    dsimp only [g0']
    refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
    rcases hcond with h63 | ⟨hl0, hmp, hlt⟩
    · unfold Pure.MMAP_SC at h63; rw [hsc_eq] at h63; omega
    · have hstr_mp : g0.stride = g0.mapPages * 4096 - 16 := by
        unfold Pure.GroupDesc.stride Pure.groupStride; simp [hl0, hmp]
      omega
  · -- Case 2: trimmed single-slot `mmap` (`28 ≤ sc ≤ 33`):
    rcases htrim with ⟨hsc28, _, hinv₁, _, _, _, _, _, _, _, _, _, _, hmp_pos, hfit_trim, _, _⟩
    have hg_eq : gPos = gPos0 := Classical.byContradiction fun hne => by
      have hg_unch : (Pure.commitUserAllocState st' gPos0 g0').groups[gPos]'hgPos =
          st'.groups[gPos]'hgPos' := by
        dsimp only [Pure.commitUserAllocState]
        exact List.getElem_set_ne (Ne.symm hne) hgPos
      have hlt_len1 : gPos < st₁.groups.length := by
        have hlen' : st'.groups.length = st₁.groups.length + 1 := by
          rw [hst']; simp [Pure.insertRootMmapGroupState]
        omega
      have hg1_eq : st'.groups[gPos]'hgPos' = st₁.groups[gPos]'hlt_len1 := by
        simp [hst', Pure.insertRootMmapGroupState, List.getElem_append_left hlt_len1]
      have hsl1 : (st₁.groups[gPos]'hlt_len1).slots[idx]'(by
          change idx < (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots.length at hidx
          rwa [← hg1_eq, ← hg_unch]) = .userAlloc allocId req off := by
        change (Pure.commitUserAllocState st' gPos0 g0').groups[gPos].slots[idx] = _ at hsl
        simpa [hg_unch, hg1_eq] using hsl
      have haid1 : st'.nextAllocId = st₁.nextAllocId := by
        rw [hst']; rfl
      have hlt := no_userAlloc_ge_nextAllocId hinv₁ (List.getElem_mem hlt_len1) _ hsl1
      omega
    subst hg_eq
    have hg0_eq : g0 = Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3 := by
      dsimp only [g0]
      subst hgPos0_eq
      simp [hst', Pure.insertRootMmapGroupState]
    have hg''_eq : (Pure.commitUserAllocState st' gPos g0').groups[gPos]'hgPos = g0' := by
      simp [Pure.commitUserAllocState]
    rw [hg''_eq]
    have hfit_mp : req + 20 ≤ mapPages * 4096 := by
      unfold Pure.groupStride at hfit_trim
      simp [hmp_pos] at hfit_trim
      omega
    unfold allzeropGroupResult
    simp only [g0', hg0_eq, Pure.mkRootMmapGroup]
    refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
    rcases hcond with h63 | ⟨_, _, hlt⟩
    · unfold Pure.MMAP_SC at h63; omega
    · by_cases h32 : 32 ≤ sc
      · have hreq8173 := hge32_req h32
        have hmp3 : 3 ≤ mapPages := by omega
        have hstr_le : Pure.sizeClassStride sc ≤ 10912 :=
          (by decide : ∀ s : Fin 34, Pure.sizeClassStride s.val ≤ 10912) ⟨sc, by omega⟩
        omega
      · have hreq4077 := hge28_req hsc28
        have hmp2 : 2 ≤ mapPages := by omega
        have hstr_le : Pure.sizeClassStride sc ≤ 8176 :=
          (by decide : ∀ s : Fin 32, Pure.sizeClassStride s.val ≤ 8176) ⟨sc, by omega⟩
        omega

/-! ## 3. `__malloc_allzerop` Specifications & Weak Stub Proof -/

/-- Open-state `AbiSpec` for `__malloc_allzerop(ptr)` (`stackNeed := 0`) exposing `allzeropGroupResult`. -/
def mallocAllzeropOpenSpecAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ Pure.MallocngStateInv st⌝ ∗
    MallocngBlockWithId γ allocId ptr req ∗
    mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  post := fun _ rb' =>
    ∃ₛ (gPos : Nat) (hgPos : gPos < st.groups.length)
       (idx : Nat) (hidx : idx < (st.groups[gPos]'hgPos).slots.length) (off : Nat),
      ⌜(st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off ∧
        rb'.x0 = allzeropGroupResult (st.groups[gPos]'hgPos)⌝ ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget

#derive_abi_frames mallocAllzeropOpenSpecAt

/-- Closed `AbiSpec` for `__malloc_allzerop(ptr)` returning `0#64 ∨ 1#64` over any live block. -/
def mallocAllzeropSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64 ∨ rb'.x0 = 1#64⌝ ∗ block ptr req ∗ heap physAvail slotsAvail

#derive_abi_frames mallocAllzeropSpec

/-- Closed `AbiSpec` for `__malloc_allzerop(ptr)` deterministically returning `0#64`. -/
def mallocAllzeropZeroSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr⌝ ∗ block ptr req ∗ heap physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ block ptr req ∗ heap physAvail slotsAvail

#derive_abi_frames mallocAllzeropZeroSpec

private def CalleeSavedWithLr (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved rb0 rb ∧ rb.x30 = rb0.x30

private theorem cs_of_caller_regs {rb0 rb : MachineRegs}
    (hx19 : rb.x19 = rb0.x19) (hx20 : rb.x20 = rb0.x20)
    (hx21 : rb.x21 = rb0.x21) (hx22 : rb.x22 = rb0.x22)
    (hx23 : rb.x23 = rb0.x23) (hx24 : rb.x24 = rb0.x24)
    (hx25 : rb.x25 = rb0.x25) (hx26 : rb.x26 = rb0.x26)
    (hx27 : rb.x27 = rb0.x27) (hx28 : rb.x28 = rb0.x28)
    (hx29 : rb.x29 = rb0.x29) (hx30 : rb.x30 = rb0.x30)
    (hsp : rb.sp = rb0.sp) (hsimd : rb.simd = rb0.simd) :
    CalleeSavedWithLr rb0 rb :=
  ⟨⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
    by rw [hsimd], by rw [hsimd], by rw [hsimd], by rw [hsimd],
    by rw [hsimd], by rw [hsimd], by rw [hsimd], by rw [hsimd]⟩, hx30⟩

private theorem cs_of_prev {rb0 rb1 rb2 : MachineRegs}
    (hprev : CalleeSavedWithLr rb0 rb1)
    (hx19 : rb2.x19 = rb1.x19) (hx20 : rb2.x20 = rb1.x20)
    (hx21 : rb2.x21 = rb1.x21) (hx22 : rb2.x22 = rb1.x22)
    (hx23 : rb2.x23 = rb1.x23) (hx24 : rb2.x24 = rb1.x24)
    (hx25 : rb2.x25 = rb1.x25) (hx26 : rb2.x26 = rb1.x26)
    (hx27 : rb2.x27 = rb1.x27) (hx28 : rb2.x28 = rb1.x28)
    (hx29 : rb2.x29 = rb1.x29) (hx30 : rb2.x30 = rb1.x30)
    (hsp : rb2.sp = rb1.sp) (hsimd : rb2.simd = rb1.simd) :
    CalleeSavedWithLr rb0 rb2 := by
  rcases hprev with ⟨⟨p19, p20, p21, p22, p23, p24, p25, p26, p27, p28, p29, psp,
    pd8, pd9, pd10, pd11, pd12, pd13, pd14, pd15⟩, p30⟩
  exact ⟨⟨hx19.trans p19, hx20.trans p20, hx21.trans p21, hx22.trans p22,
    hx23.trans p23, hx24.trans p24, hx25.trans p25, hx26.trans p26,
    hx27.trans p27, hx28.trans p28, hx29.trans p29, hsp.trans psp,
    by rw [hsimd]; exact pd8, by rw [hsimd]; exact pd9,
    by rw [hsimd]; exact pd10, by rw [hsimd]; exact pd11,
    by rw [hsimd]; exact pd12, by rw [hsimd]; exact pd13,
    by rw [hsimd]; exact pd14, by rw [hsimd]; exact pd15⟩, hx30.trans p30⟩

/-- Weak `allzerop` stub (`mallocng_calloc_malloc_allzeropAtom`: `0x00: mov w0, #0; 0x04: ret`)
    unconditionally returns `0#64` for every `(ptr, req)`. -/
theorem mallocng_calloc_malloc_allzerop_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) :
    AbiCallOk onExit (pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id) ctx
      (mallocAllzeropZeroSpec heap block ptr req physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp0
  dsimp only [mallocAllzeropZeroSpec]
  refine Reaches.assert_pure (φ := rb0.x0 = ptr) (by sep_frame) fun _ => ?_
  rw [show pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id =
    pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id + BitVec.ofNat 64 0 by simp]
  sym_steps 2
  refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
  let rb' : MachineRegs := { rb0 with x0 := 0#64, simd := { rb0.simd with v0 := rb0.simd.v0 } }
  have hcs : CalleeSavedPreserved rb0 rb' :=
    (cs_of_caller_regs (rb0 := rb0) (rb := rb')
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).1
  refine Entails.trans ?_
    (pure_sepConj_intro_left rfl (sepExists_intro _ rb'))
  refine pure_sepConj_intro_left hcs ?_
  have hz : (0#64 : BitVec 64) = 0#64 := rfl
  exact Entails.trans (by dsimp only [rb']; sep_frame)
    (sepConj_mono_right _ (sepConj_mono_right _ (pure_sepConj_intro_left hz Entails.rfl)))

/-- Symbol-level weak `allzerop` stub contract when `__malloc_allzerop` resolves to
    `mallocng_calloc_malloc_allzeropAtom`. -/
theorem mallocng_calloc_malloc_allzerop_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "__malloc_allzerop" = pl.atomAddr mallocng_calloc_malloc_allzeropAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_calloc_malloc_allzeropAtom pl) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropZeroSpec heap block ptr req physAvail slotsAvail) := by
  rw [hsym]
  exact mallocng_calloc_malloc_allzerop_atom_ok heap block ptr req physAvail slotsAvail hcode

/-! ## 4. Strong `malloc_allzeropAtom` Proof (`0x00 .. 0x168`) -/

private theorem and_0xf_zero_allzerop {v : BitVec 64} (h : v.toNat % 16 = 0) :
    v &&& 0xf#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0xf#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 4 = 16 from rfl, h]; rfl

set_option maxHeartbeats 600000 in
/-- Open-state `AbiCallOk` for strong `malloc_allzeropAtom` (`0x00 .. 0x168`). -/
theorem malloc_allzerop_open_atom_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.atomAddr malloc_allzeropAtom.id) ctx
      (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget) := by
  apply AbiCallOk.of_exact_stack; intro rb0 _hsp0
  dsimp only [mallocAllzeropOpenSpecAt]
  conv => lhs; simp only [MallocngBlockWithId, sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left; intro info
  apply Reaches.assert_pure
    (φ := (rb0.x0 = ptr ∧ Pure.MallocngStateInv st) ∧
      (ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧
        info.ptr = ptr ∧ info.reqSize = req))
    (by sep_frame)
  rintro ⟨⟨hx0, hinv⟩, ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩⟩
  conv => lhs; unfold mmapOpenHeapSepAt
  apply Reaches.assert_pure (φ := st.allocTable allocId = some (Pure.encodeBlockInfo info))
    (transR_ent (Entails.trans (sepConj_elim_left _ _) ghostNatMap_lookup)
      (pullR_ent (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl)))
  intro htbl
  have hreq_lt : info.reqSize < 2 ^ 64 := by
    have : ptr.toNat ≠ 0 := fun h => hptr_nz (BitVec.eq_of_toNat_eq h)
    rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw_raw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  let g := st.groups[gPos]'hgPos
  have hgw : Pure.GroupWf st g := hgw_raw
  have hsl : g.slots[idx]'hidx = .userAlloc allocId req off := by
    dsimp only [g]; rwa [hinfo_req] at hsl_raw
  have hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) := by
    dsimp only [g]; rwa [hinfo_ptr] at hptr_raw
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  let flags := Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages
  have hg_mem : g ∈ st.groups := List.getElem_mem hgPos
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl
  have hidx_lt32 : idx < 32 :=
    Nat.lt_of_le_of_lt (Nat.le_trans hsf.idx_le_act hsf.act_le_last) hsf.last_lt32
  have hoff16_le : offset16 ≤ 65535 := hsf.offset16_le
  have hva_val : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_end := hsf.va_end_le
  have hg_al16 : g.groupAddr.toNat % 16 = 0 := hgw.2.2.2.2.1
  have hg_nz : g.groupAddr ≠ 0#64 := hgw.2.2.2.1
  have hg_ge16 : 16 ≤ g.groupAddr.toNat := by
    have : g.groupAddr.toNat ≠ 0 := fun h => hg_nz (BitVec.eq_of_toNat_eq h); omega
  have hg_al8 : g.groupAddr.toNat % 8 = 0 := by omega
  have hg_bnd8 : g.groupAddr.toNat + 8 ≤ 2 ^ 64 := by omega
  obtain ⟨ma, hma_mem, k, hk_lt, hmeta_eq⟩ := hgw.2.2.1
  obtain ⟨maIdx, hmaIdx, hma_get⟩ := List.mem_iff_getElem.mp hma_mem
  have ⟨_, hma_al, _, hma_va, hma_cs⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ma hma_mem
  have hk_le100 : k < 101 := Nat.lt_of_lt_of_le hk_lt hma_cs
  have hmeta_off_al : ∀ d : Nat, d % 8 = 0 → d ≤ 32 →
      (g.metaAddr + BitVec.ofNat 64 d).toNat % 8 = 0 ∧
      (g.metaAddr + BitVec.ofNat 64 d).toNat + 8 ≤ 2 ^ 64 := by
    intro d hd8 hd32
    have hm_eq : g.metaAddr + BitVec.ofNat 64 d = ma.base + BitVec.ofNat 64 (24 + d + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 24 + d + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (24 + d + 40 * k) < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have ⟨hm16_al, hm16_bnd⟩ := hmeta_off_al 16 (by decide) (by decide)
  have ⟨hm32_al, hm32_bnd⟩ := hmeta_off_al 32 (by decide) (by decide)
  have hm32_al2 : (g.metaAddr + 32#64).toNat % 2 = 0 := by omega
  have hm32_bnd2 : (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by omega
  have hm32_bnd1 : (g.metaAddr + 32#64).toNat + 1 ≤ 2 ^ 64 := by omega
  have hm24_al : (g.metaAddr + 24#64).toNat % 4 = 0 ∧ (g.metaAddr + 24#64).toNat + 4 ≤ 2 ^ 64 := by
    have ⟨h1, h2⟩ := hmeta_off_al 24 (by decide) (by decide); exact ⟨by omega, by omega⟩
  have hm28_al : (g.metaAddr + 28#64).toNat % 4 = 0 ∧ (g.metaAddr + 28#64).toNat + 4 ≤ 2 ^ 64 := by
    have hm_eq : g.metaAddr + 28#64 = ma.base + BitVec.ofNat 64 (52 + 40 * k) := by
      dsimp only [g]; rw [hmeta_eq, BitVec.add_assoc]; congr 1; rw [← BitVec.ofNat_add]; congr 1; omega
    rw [hm_eq, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 52 + 40 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ma.base.toNat + (52 + 40 * k) < 2 ^ 64)]
    exact ⟨by omega, by omega⟩
  have hma_al8 : ma.base.toNat % 8 = 0 ∧ ma.base.toNat + 8 ≤ 2 ^ 64 := ⟨by omega, by omega⟩
  have hctx_al8 : (pl.atomAddr malloc_contextAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr malloc_contextAtom.id).toNat + 8 ≤ 2 ^ 64 := by
    have h1 := hpl.ctx_align; have h2 := hpl.ctx_bound; have : USER_VA_LIMIT < 2 ^ 64 := by decide
    exact ⟨h1, by omega⟩
  have hptr_tn : ptr.toNat = g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) := by
    have hcnt : idx + 1 ≤ g.lastIdx + 1 := by
      have := hsf.idx_le_act; have := hsf.act_le_last; omega
    have hmul : idx * g.stride + g.stride ≤ (g.lastIdx + 1) * g.stride := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hcnt
    have hfit := hsf.fit_stride
    dsimp only [g] at hptr ⊢
    rw [hptr]; unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 16 + idx * g.stride + 16 * off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : g.groupAddr.toNat + (16 + idx * g.stride + 16 * off) < 2 ^ 64)]
  have hp4_bnd : (ptr - 4#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 4 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp3_bnd : (ptr - 3#64).toNat + 1 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 3 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_bnd : (ptr - 2#64).toNat + 2 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)), BitVec.toNat_ofNat]; omega
  have hp2_al2 : (ptr - 2#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ ptr.toNat; omega)),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2 < 2 ^ 64)]; omega
  -- Spatial decomposition of `sepList (groupSepAt vg) st.groups` & `allocMetaStateSepAt` (read-only):
  have hpEnd : g.slotAddr idx + BitVec.ofNat 64 (16 * off + req) = ptr + BitVec.ofNat 64 req := by
    rw [hptr, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hslot_eq : slotSep g (g.slots[idx]'hidx, idx) =
      (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
       activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
       activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack) := by
    dsimp only [g] at hsl ⊢
    rw [hsl]; unfold slotSep; dsimp only [remSlack, offset16]
    have hexp := activeSlotPrefixSep_expose_ibHdr (g.slotAddr idx) idx
      ((g.stride - 4) - (16 * off + req)) (idx * (g.stride / 16)) off
    dsimp only at hexp; rw [← hptr] at hexp; rw [hexp, hpEnd, sepConj_assoc]
  have hhdr_split : ∃ HdrRest : SepProp,
      groupHdrOnlySep g = (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) := ⟨_, rfl⟩
  obtain ⟨HdrRest, hhdr_eq⟩ := hhdr_split
  have hctx_split : ∃ CtxRest : SepProp,
      mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st =
        (ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗ CtxRest) := ⟨_, rfl⟩
  obtain ⟨CtxRest, hctx_eq⟩ := hctx_split
  have hma_split : ∃ MaRest : SepProp,
      metaAreaSep st.secret ma = (ptsToU64 ma.base .full st.secret ∗ MaRest) := ⟨_, rfl⟩
  obtain ⟨MaRest, hma_eq⟩ := hma_split
  -- Helper to finish from `0x138: ret` once `rb.x0 = allzeropGroupResult g`:
  let AllzeropTail : SepProp :=
    StackBelow rb0.sp 0 ∗
      ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
      ptsToU64 g.metaAddr .full g.prevMeta ∗
      ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
      HdrRest ∗ CtxRest ∗ MaRest ∗
      brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
      protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
      sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx) ∗
      sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
      physMem physBudget ∗ vaSlotsAt vg slotsBudget ∗
      ghostNatMapAuth γ st.allocTable ∗
      sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
      activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
      sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
      sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)
  let AllzeropPost : BitVec 64 → SepProp :=
    fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
      ∃ₛ (gPos' : Nat) (hgPos' : gPos' < st.groups.length)
         (idx' : Nat) (hidx' : idx' < (st.groups[gPos']'hgPos').slots.length) (off' : Nat),
        ⌜(st.groups[gPos']'hgPos').slots[idx']'hidx' = .userAlloc allocId req off' ∧
          rb'.x0 = allzeropGroupResult (st.groups[gPos']'hgPos')⌝ ∗
        MallocngBlockWithId γ allocId ptr req ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget
  have reaches_to_pc : ∀ (pc2 : BitVec 64) {pc1 : BitVec 64} {P : SepProp} {Q : BitVec 64 → SepProp},
      pc1 = pc2 → Reaches onExit pc2 P Q → Reaches onExit pc1 P Q := by
    intro pc2 pc1 P Q h hr; subst h; exact hr
  let finishRet : ∀ rb_ret : MachineRegs,
      rb_ret.x0 = allzeropGroupResult g →
      CalleeSavedWithLr rb0 rb_ret →
      Reaches onExit (pl.atomAddr malloc_allzeropAtom.id + 0x138#64)
        (ctx ∗ regsOwn rb_ret ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          ptsToU64 g.groupAddr .full g.metaAddr ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
          ptsToU64 ma.base .full st.secret ∗
          AllzeropTail)
        AllzeropPost := by
    intro rb_ret hx0_ret hcs_ret
    sym_step -- `0x138: ret`
    rw [hcs_ret.2]
    refine Reaches.mono_pre ?_ (Reaches.refl_post _ _ _)
    dsimp only [AllzeropPost, AllzeropTail]
    have hblk_intro : ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ⊢
        MallocngBlockWithId γ allocId ptr req := by
      unfold MallocngBlockWithId
      refine Entails.trans ?_ (sepExists_intro _ info)
      exact pure_sepConj_intro_left ⟨hptr_nz, hptr_al, hptr_64, hinfo_ptr, hinfo_req⟩ Entails.rfl
    have hma_reasm : (ptsToU64 ma.base .full st.secret ∗ MaRest ∗
        sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx)) =
        sepList (metaAreaSep st.secret) st.metaAreas := by
      rw [← sepConj_assoc, ← hma_eq, ← hma_get]
      exact (sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx).symm
    have hgrp_reasm :
        (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          (ptsToU64 g.metaAddr .full g.prevMeta ∗
            ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
            ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
            ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
            ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
            ptsToU64 (g.metaAddr + 32#64) .full flags) ∗
          (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) =
        sepList (groupSepAt vg) st.groups := by
      change (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          groupMetaOnlySep g ∗
          (ptsToU64 g.groupAddr .full g.metaAddr ∗ HdrRest) ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) = _
      rw [← hhdr_eq, sepList_extract (groupSepAt vg) st.groups gPos hgPos,
        groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
      ac_rfl
    let rb_out : MachineRegs :=
      { rb_ret with x30 := rb0.x30, simd := { rb_ret.simd with v0 := rb_ret.simd.v0 } }
    have hcs_out : CalleeSavedPreserved rb0 rb_out := by
      rcases hcs_ret.1 with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
      exact ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, hsp,
        hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    refine Entails.trans ?_
      (pure_sepConj_intro_left rfl (sepExists_intro _ rb_out))
    refine pure_sepConj_intro_left hcs_out ?_
    have hframe_pre :
        (ctx ∗ regsOwn rb_out ∗
          ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          ptsToU64 g.groupAddr .full g.metaAddr ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
          ptsToU64 ma.base .full st.secret ∗
          StackBelow rb0.sp 0 ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info) ∗
          ptsToU64 g.metaAddr .full g.prevMeta ∗
          ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
          HdrRest ∗ CtxRest ∗ MaRest ∗
          brkOwn st.brkStart st.brkCur ∗ ErrnoOwn ∗
          protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
          sepList (metaAreaSep st.secret) (Pure.eraseAt st.metaAreas maIdx) ∗
          sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
          physMem physBudget ∗ vaSlotsAt vg slotsBudget ∗
          ghostNatMapAuth γ st.allocTable ∗
          sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          activeSlotOuterPrefixSep (g.slotAddr idx) off ∗
          activeSlotSuffixSep (ptr + BitVec.ofNat 64 req) (g.slotEndAddr idx) remSlack ∗
          sepList (slotSep g) (Pure.eraseAt g.slots.zipIdx idx) ∗ groupTailSepAt vg g ∗
          sepList (groupSepAt vg) (Pure.eraseAt st.groups gPos)) ⊢
        (regsOwn rb_out ∗ StackBelow rb0.sp 0 ∗
          (MallocngBlockWithId γ allocId ptr req ∗
            mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget)) := by
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      rw [hctx_eq, ← hma_reasm, ← hgrp_reasm]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hblk_intro)))
      sep_frame
    refine Entails.trans hframe_pre (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepExists_intro _ gPos)
    refine Entails.trans ?_ (sepExists_intro _ hgPos)
    refine Entails.trans ?_ (sepExists_intro _ idx)
    refine Entails.trans ?_ (sepExists_intro _ hidx)
    refine Entails.trans ?_ (sepExists_intro _ off)
    exact pure_sepConj_intro_left ⟨hsl, hx0_ret⟩ Entails.rfl
  -- Unpack spatial state to match `finishRet`'s layout (keeping `AllzeropPost` folded on RHS):
  change Reaches onExit (pl.atomAddr malloc_allzeropAtom.id) _ AllzeropPost
  conv =>
    lhs
    rw [sepList_extract (groupSepAt vg) st.groups gPos hgPos,
      groupSepAt_extract_slot (vg := vg) g idx hidx, hslot_eq]
    unfold allocMetaStateSepAt groupMetaOnlySep
    rw [hhdr_eq, hctx_eq, sepList_extract (metaAreaSep st.secret) st.metaAreas maIdx hmaIdx,
      hma_get, hma_eq]
  rw [show pl.atomAddr malloc_allzeropAtom.id =
    pl.atomAddr malloc_allzeropAtom.id + BitVec.ofNat 64 0 by simp]
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn rb0 ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ AllzeropTail)
    (by dsimp only [AllzeropTail]; sep_frame) ?_
  -- Step `0x00 .. 0x64` (`p & 15 == 0`, IB header, `g = p - 16*(off+1)`, `meta->mem == g`):
  have hregs0 : regsOwn rb0 = regsOwn { rb0 with x0 := ptr } := by
    apply congrArg regsOwn; rw [AtomSep.MachineRegs.eta_eq rb0, hx0]
  rw [hregs0, ibHeaderBytes_split_b3 ptr idx remSlack offset16]
  have hp2_u16 : ptsTo (ptr - 2#64) .full (leBytes16 (BitVec.ofNat 16 offset16)) =
      ptsToU16 (ptr - 2#64) .full (BitVec.ofNat 16 offset16) := rfl
  rw [hp2_u16]
  sym_steps 2 -- `0x00: ands x4, x0, #0xf; 0x04: b.ne 0x58`
  rw [and_0xf_zero_allzerop hptr_al]
  sym_branch _hbne_al
  sym_steps 5 -- `0x08..0x18: ldurb w3, ldurb w1, ldurh w2, and w1, cbz w3`
  sym_branch hcbz_b0
  have hw1_idx : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (Pure.ibHdrByte idx remSlack) &&& 133143986207#64)) =
      BitVec.ofNat 64 idx := by
    rw [ibHdrByte_and1f_w32 hidx_lt32]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
  have hw2_off : BitVec.zeroExtend 64 (BitVec.ofNat 16 offset16) = BitVec.ofNat 64 offset16 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (by omega : offset16 < 65536)]
  rw [hw1_idx, hw2_off]
  have hsxtw_off : ((BitVec.ofNat 64 (16 * offset16)).truncate 32).signExtend 64 =
      BitVec.ofNat 64 (16 * offset16) := by
    have htr : (BitVec.ofNat 64 (16 * offset16)).truncate 32 = BitVec.ofNat 32 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 (16 * offset16)).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
  have hlsl_off : BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)) =
      BitVec.ofNat 64 (16 * offset16) := by
    have hsh : BitVec.ofNat 64 offset16 <<< 4 = BitVec.ofNat 64 (16 * offset16) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 16 * offset16 < 2 ^ 64)]
    rw [hsh]; exact hsxtw_off
  have hptr_grp : ptr + (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = g.groupAddr := by
    have hmul16 : 16 * offset16 = idx * g.stride + 16 * off := hsf.offset16_mul16
    have hp_g : ptr = g.groupAddr + BitVec.ofNat 64 (16 + 16 * offset16) := by
      dsimp only [g] at hptr hmul16 ⊢
      rw [hptr]; unfold Pure.GroupDesc.slotAddr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc 16, ← hmul16]
    rw [hp_g]; bv_omega
  generalize hdx : (0xfffffffffffffff0#64 - BitVec.ofNat 64 (16 * offset16)) = dx at hptr_grp
  have hpts_grp : ptsToU64 g.groupAddr .full g.metaAddr = ptsToU64 (ptr + dx) .full g.metaAddr := by
    rw [hptr_grp]
  sym_steps 4 -- `0x38..0x44`
  refine reaches_bind_regs_realloc fun rb_48 hrb_48 => ?_
  have hx3_48 : rb_48.x3 = dx := by
    rw [hrb_48, ← hdx]
    change 0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4)))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hx4_48 : rb_48.x4 = g.groupAddr := by
    rw [hrb_48, ← hptr_grp, ← hdx]
    change ptr + (0xfffffffffffffff0#64 -
      BitVec.signExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 offset16 <<< 4))))) = _
    rw [truncate32_zeroExtend64, hlsl_off]
  have hx0_48 : rb_48.x0 = ptr := by rw [hrb_48]
  have hx1_48 : rb_48.x1 = BitVec.ofNat 64 idx := by rw [hrb_48]
  have hx2_48 : rb_48.x2 = BitVec.ofNat 64 offset16 := by rw [hrb_48]
  have hregs_48 : regsOwn rb_48 = regsOwn {
      rb_48 with x0 := ptr, x1 := BitVec.ofNat 64 idx,
                 x2 := BitVec.ofNat 64 offset16, x3 := dx, x4 := g.groupAddr } := by
    apply congrArg regsOwn
    rw [AtomSep.MachineRegs.eta_eq rb_48, hx0_48, hx1_48, hx2_48, hx3_48, hx4_48]
  rw [hregs_48, hpts_grp]
  rw [← hptr_grp] at hg_al8 hg_bnd8
  sym_step -- `0x48: ldr x0, [x0, x3]`
  rw [← hpts_grp]
  sym_steps 3 -- `0x4c: ldr x3, [x0, #0x10]; 0x50: cmp x4, x3; 0x54: b.eq 0x64`
  -- Step `0x64 .. 0xb0` (`meta` checks + `secret` + `sc`):
  have hlast_lt32 : g.lastIdx < 32 := hsf.last_lt32
  have hidx_le_last : idx ≤ g.lastIdx := Nat.le_trans hsf.idx_le_act hsf.act_le_last
  rw [realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags,
    sepConj_assoc (ptsToU8 _ _ _) (ptsTo _ _ _)]
  sym_step -- `0x64: ldrb w5, [x0, #0x20]`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ AllzeropTail)
    (by
      rw [ibHeaderBytes_split_b3 ptr idx remSlack offset16, hp2_u16,
        realloc_ptsToU64_eq_u8_rest (g.metaAddr + 32#64) .full flags]
      sep_frame) ?_
  have hw3_last : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8) &&& 133143986207#64)) =
      BitVec.ofNat 64 g.lastIdx := by
    have h1f := realloc_packMetaFlags_lo8_and1f (freeable := g.freeable)
      (sc := g.sc) (mapPages := g.mapPages) hlast_lt32
    have h31 : (31#32 : BitVec 32) = BitVec.truncate 32 0x1f#64 := rfl
    rw [truncate32_and]
    change BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 8)) &&& 31#32) = _
    rw [h31, ← truncate32_and, h1f]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.zeroExtend, BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)]
  sym_step -- `0x68: and w3, w5, #0x1f`
  rw [hw3_last]
  sym_steps 2 -- `0x6c: cmp w1, w3; 0x70: b.gt 0x58`
  sym_branch hbgt_last
  · exfalso
    have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 g.lastIdx))
        (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = true := by simpa using hbgt_last
    rw [slt32_ofNat_false_of_le (by omega) (by omega) hidx_le_last] at hslt
    exact Bool.false_ne_true hslt
  have htr_idx : (BitVec.truncate 32 (BitVec.ofNat 64 idx)).toNat % 32 = idx % 32 := by
    simp [BitVec.truncate, Nat.mod_eq_of_lt (show idx < 2 ^ 32 by omega)]
  sym_steps 3 -- `0x74..0x7c` (`availMask`)
  sym_branch htbnz_av
  · exfalso
    have hbit : g.availMask.getLsbD (idx % 32) = true := by
      rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero] at htbnz_av; exact htbnz_av
    rw [Nat.mod_eq_of_lt hidx_lt32, hsf.avail_false] at hbit
    exact Bool.false_ne_true hbit
  sym_steps 3 -- `0x80..0x88` (`freedMask`)
  sym_branch htbnz_fr
  · exfalso
    have hbit : g.freedMask.getLsbD (idx % 32) = true := by
      rw [htr_idx, BitVec.getLsbD_ushiftRight, Nat.add_zero] at htbnz_fr; exact htbnz_fr
    rw [Nat.mod_eq_of_lt hidx_lt32, hsf.freed_false] at hbit
    exact Bool.false_ne_true hbit
  have hpage_ma : g.metaAddr &&& 0xfffffffffffff000#64 = ma.base := by
    dsimp only [g]; rw [hmeta_eq]
    exact realloc_page_and_of_lt4096 hma_al (by omega) (by omega)
  sym_step -- `0x8c: and x3, x0, #0xfffffffffffff000`
  rw [hpage_ma]
  sym_steps 2 -- `0x90: adrp x4; 0x94: ldr x4, [x4, #lo12]`
  sym_steps 3 -- `0x98: ldr x3, [x3]; 0x9c: cmp x3, x4; 0xa0: b.ne 0x58`
  have hsc_lt64 : g.sc < 64 := by
    rcases hsf.sc_cases with h | h
    · omega
    · change g.sc = 63 at h; omega
  have hubfx_sc :
      ((BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) >>> 6) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) = BitVec.ofNat 64 g.sc :=
    realloc_packMetaFlags_lo16_ubfx6 hsc_lt64
  rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags,
    sepConj_assoc (ptsToU16 _ _ _) (ptsTo _ _ _)]
  sym_step -- `0xa4: ldrh w3, [x0, #0x20]`
  refine Reaches.mono_pre
    (P' := ctx ∗ regsOwn _ ∗
      ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
      ptsToU64 g.groupAddr .full g.metaAddr ∗
      ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
      ptsToU64 (g.metaAddr + 32#64) .full flags ∗
      ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
      ptsToU64 ma.base .full st.secret ∗ AllzeropTail)
    (by
      rw [realloc_ptsToU64_eq_u16_rest (g.metaAddr + 32#64) .full flags]
      sep_frame) ?_
  sym_steps 3 -- `0xa8: ubfx x4, x3, #6, #6; 0xac: cmp w4, #0x2f; 0xb0: b.hi 0x11c`
  rw [hubfx_sc]
  have hmp_lt52 : g.mapPages < 2 ^ 52 := by
    by_cases hmp : 0 < g.mapPages
    · have := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp).2.2.2.2; omega
    · omega
  have hsxtw_w2 : ((BitVec.ofNat 64 offset16).truncate 32).signExtend 64 = BitVec.ofNat 64 offset16 := by
    have htr : (BitVec.ofNat 64 offset16).truncate 32 = BitVec.ofNat 32 offset16 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [htr]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 offset16).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32)]; omega
    simp [hmsb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)]
  sym_branch hbhi_sc
  · -- `b.hi 0x11c` TAKEN (`g.sc = 63` -> `allzeropGroupResult g = 1#64`):
    have hsc63 : g.sc = Pure.MMAP_SC := by
      rcases hsf.sc_cases with h | h
      · exfalso
        have hlt : 0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc) := by simpa using hbhi_sc
        rw [BitVec.lt_def] at hlt
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)] at hlt
        omega
      · exact h
    have hw3_fc0 : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16) &&& 17317308141504#64)) =
        0xfc0#64 := by
      rw [truncate32_and]
      change BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (flags.extractLsb' 0 16)) &&& 0xfc0#32) = 0xfc0#64
      dsimp only [flags]; rw [hsc63]; dsimp only [Pure.MMAP_SC]
      exact realloc_packMetaFlags_lo16_and_fc0
    have hmp_pos : 0 < g.mapPages := (hgw.2.2.2.2.2.2.2.2.2.1 hsc63).2.1
    have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
    have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
    have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
        BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
      apply BitVec.eq_of_toNat_eq
      have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
      rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
    have hubfm_mp :
        (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then BitVec.ofNat 64 (g.mapPages * 4096) >>> 4
         else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
           (BitVec.ofNat 64 (g.mapPages * 4096)).sshiftRight 4
         else BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
        BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 := rfl
    sym_step -- `0x11c: and w3, w3, #0xfc0`
    rw [hw3_fc0]
    sym_steps 5 -- `0x120: cmp, 0x124: b.ne, 0x128: ldr x0, 0x12c: tst, 0x130: b.ne 0x154`
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
    sym_branch hbne_mp63
    · -- `0x154 .. 0x168`: `mapPages > 0` offset check -> `0x134: mov w0, #1; 0x138: ret`
      sym_steps 5 -- `0x154..0x164`
      rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hubfm_mp, hlsr_mp, hsxtw_w2]
      sym_branch hbhs_mp63
      · sym_step -- `0x134: mov w0, #1`
        refine reaches_bind_regs_realloc fun rb_r hrb_r => ?_
        have hres_eq : allzeropGroupResult g = 1#64 := by
          unfold allzeropGroupResult
          exact ite_eq_left_iff.mpr fun h => absurd (Or.inl hsc63) h
        refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0x138#64)
          (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
        refine Reaches.mono_pre ?_
          (finishRet rb_r (by rw [hrb_r, hres_eq]; rfl)
            (cs_of_caller_regs
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])
              (by rw [hrb_r, hrb_48]) (by rw [hrb_r, hrb_48])))
        sep_frame
      · exfalso
        have hnle : ¬(BitVec.ofNat 64 offset16 ≤ BitVec.ofNat 64 (g.mapPages * 256 - 1)) := by
          simpa using hbhs_mp63
        apply hnle
        rw [BitVec.le_def]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
        omega
    · exfalso
      have hz : BitVec.ofNat 64 (g.mapPages * 4096) = 0#64 := by simpa using hbne_mp63
      have htn := congrArg BitVec.toNat hz
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
      omega
  · -- `b.hi 0x11c` NOT taken (`g.sc < 48`), step `0xb4 .. 0x118` (+ `0x13c .. 0x150` when `0 < mapPages`):
    have hsc48 : g.sc < 48 := by
      rcases hsf.sc_cases with h | h
      · exact h
      · exfalso; change g.sc = 63 at h
        have hnlt : ¬(0x2f#32 < BitVec.truncate 32 (BitVec.ofNat 64 g.sc)) := by simpa using hbhi_sc
        rw [h] at hnlt; exact hnlt (by decide)
    have ⟨hu_lo, hu_hi⟩ := hsf.sc48_offset_bounds (hinv.single_mmap_sc_ge28 g hg_mem) hsc48
    let u := Pure.sizeClassUnits g.sc
    have hu_lt16 : u < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc48).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    have hro_u : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
        .discarded (BitVec.ofNat 16 u) :=
      Entails.trans hsc_ro (roData_sizeClass_u16 hsc48)
    refine reaches_bind_regs_realloc fun rb_b4 hrb_b4 => ?_
    refine Reaches.dupl_pers (Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb_b4 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
          .discarded (BitVec.ofNat 16 u) ∗
        (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
          ptsToU64 g.groupAddr .full g.metaAddr ∗
          ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
          ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
          ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
          ptsToU64 (g.metaAddr + 32#64) .full flags ∗
          ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
          ptsToU64 ma.base .full st.secret ∗ AllzeropTail))
      (Entails.trans (sepConj_mono_left _ hro_u) (by sep_frame)) ?_)
    have hiu1_lt : (idx + 1) * u < 2 ^ 21 := by
      calc (idx + 1) * u ≤ 32 * 65535 := Nat.mul_le_mul (by omega) (by omega)
        _ < 2 ^ 21 := by decide
    have hiu_le : idx * u ≤ (idx + 1) * u := Nat.mul_le_mul_right u (by omega)
    have hu_ze : BitVec.zeroExtend 64 (BitVec.ofNat 16 u) = BitVec.ofNat 64 u := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend, Nat.mod_eq_of_lt hu_lt16]
    have hsxtw_sc :
        (BitVec.ofNat 64 g.sc &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if (BitVec.ofNat 64 g.sc).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 g.sc := by
      have hbit : (BitVec.ofNat 64 g.sc).getLsbD 31 = false := by
        rw [BitVec.getLsbD_ofNat]
        simp [Nat.testBit, Nat.shiftRight_eq_div_pow, show g.sc / 2 ^ 31 = 0 by omega]
      rw [hbit]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have hm : Nat.shiftLeft 1 32 - 1 = 2 ^ 32 - 1 := rfl
      rw [hm, Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 32)]
    have hx4_b4 : rb_b4.x4 = BitVec.ofNat 64 g.sc := by rw [hrb_b4]
    have hx1_b4 : rb_b4.x1 = BitVec.ofNat 64 idx := by rw [hrb_b4]
    have hx2_b4 : rb_b4.x2 = BitVec.ofNat 64 offset16 := by rw [hrb_b4]
    have hx0_b4 : rb_b4.x0 = g.metaAddr := by rw [hrb_b4]
    have hx5_b4 : rb_b4.x5 = BitVec.zeroExtend 64 (flags.extractLsb' 0 8) := by rw [hrb_b4]
    have hregs_b4 : regsOwn rb_b4 = regsOwn {
        rb_b4 with x0 := g.metaAddr, x1 := BitVec.ofNat 64 idx,
                   x2 := BitVec.ofNat 64 offset16, x4 := BitVec.ofNat 64 g.sc,
                   x5 := BitVec.zeroExtend 64 (flags.extractLsb' 0 8) } := by
      apply congrArg regsOwn
      rw [AtomSep.MachineRegs.eta_eq rb_b4, hx0_b4, hx1_b4, hx2_b4, hx4_b4, hx5_b4]
    rw [hregs_b4, ← realloc_sxtw32_lsl1_ofNat hsc48]
    sym_steps 2 -- `0xb4: adrp x3; 0xb8: add x7, x3, #lo12`
    rw [add_pageOf_lo12Of]
    sym_steps 2 -- `0xbc: sxtw x6, w4; 0xc0: ldrh w4, [x7, w4, sxtw #1]`
    rw [realloc_sxtw32_lsl1_ofNat hsc48, hu_ze]
    have hmul_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 0#64 +
          BitVec.truncate 32 (BitVec.ofNat 64 idx) * BitVec.truncate 32 (BitVec.ofNat 64 u)) =
        BitVec.ofNat 64 (idx * u) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_mul,
        Nat.mod_eq_of_lt (by omega : idx < 2 ^ 32), Nat.mod_eq_of_lt (by omega : u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 64)]
    sym_step -- `0xc4: mul w1, w1, w4`
    rw [hmul_iu]
    sym_steps 2 -- `0xc8: cmp w2, w1; 0xcc: b.lt 0x58`
    sym_branch hblt_u
    · exfalso
      have hslt : BitVec.slt (BitVec.truncate 32 (BitVec.ofNat 64 offset16))
          (BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) = true := by simpa using hblt_u
      rw [slt32_ofNat_false_of_le (Nat.lt_of_le_of_lt hiu_le (Nat.lt_trans hiu1_lt (by decide)))
        (by omega) hu_lo] at hslt
      exact Bool.false_ne_true hslt
    have hadd_iu : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 u) + BitVec.truncate 32 (BitVec.ofNat 64 (idx * u))) =
        BitVec.ofNat 64 ((idx + 1) * u) := by
      have heq_n : u + idx * u = (idx + 1) * u := by rw [Nat.succ_mul, Nat.add_comm]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_add, heq_n,
        Nat.mod_eq_of_lt (by omega : u < 2 ^ 32), Nat.mod_eq_of_lt (by omega : idx * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : (idx + 1) * u < 2 ^ 64)]
    sym_step -- `0xd0: add w1, w4, w1`
    rw [hadd_iu]
    sym_steps 2 -- `0xd4: cmp w2, w1; 0xd8: b.ge 0x58`
    sym_branch hbge_u
    · exfalso
      have hsle : BitVec.sle (BitVec.truncate 32 (BitVec.ofNat 64 ((idx + 1) * u)))
          (BitVec.truncate 32 (BitVec.ofNat 64 offset16)) = true := by simpa using hbge_u
      rw [sle32_ofNat_false_of_lt (by omega) (Nat.lt_trans hiu1_lt (by decide)) hu_hi] at hsle
      exact Bool.false_ne_true hsle
    -- Shared continuation from `0xe8` (`x1 = flags`, `x3 = pageOf size_classes`, `x5 = flags_lo8`, `x6 = sc`):
    have hstep_e8 : ∀ rb_e8 : MachineRegs,
        rb_e8.x1 = flags →
        rb_e8.x3 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) →
        rb_e8.x5 = BitVec.zeroExtend 64 (flags.extractLsb' 0 8) →
        rb_e8.x6 = BitVec.ofNat 64 g.sc →
        CalleeSavedWithLr rb0 rb_e8 →
        Reaches onExit (pl.atomAddr malloc_allzeropAtom.id + 0xe8#64)
          (ctx ∗ regsOwn rb_e8 ∗
            ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * g.sc))
              .discarded (BitVec.ofNat 16 u) ∗
            (ptsTo (ptr - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16) ∗
              ptsToU64 g.groupAddr .full g.metaAddr ∗
              ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
              ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
              ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
              ptsToU64 (g.metaAddr + 32#64) .full flags ∗
              ptsToU64 (pl.atomAddr malloc_contextAtom.id) .full st.secret ∗
              ptsToU64 ma.base .full st.secret ∗ AllzeropTail))
          AllzeropPost := by
      intro rb_e8 hx1_e8 hx3_e8 hx5_e8 hx6_e8 hcs_e8
      have hregs_e8 : regsOwn rb_e8 = regsOwn {
          rb_e8 with x1 := flags,
                     x3 := Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId),
                     x5 := BitVec.zeroExtend 64 (flags.extractLsb' 0 8),
                     x6 := BitVec.ofNat 64 g.sc } := by
        apply congrArg regsOwn
        rw [AtomSep.MachineRegs.eta_eq rb_e8, hx1_e8, hx3_e8, hx5_e8, hx6_e8]
      have hlsl1_sc : (BitVec.ofNat 64 g.sc <<< 1) = BitVec.ofNat 64 (2 * g.sc) := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm _ 2,
          Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * g.sc < 2 ^ 64)]
      have hubfiz_str :
          ((BitVec.zeroExtend 64 (BitVec.ofNat 16 u) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)) <<< 4) =
            BitVec.ofNat 64 (Pure.sizeClassStride g.sc) := by
        rw [hu_ze]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        have hmask16 : Nat.shiftLeft 1 16 - 1 = 2 ^ 16 - 1 := rfl
        rw [hmask16, Nat.mod_eq_of_lt (by decide : 2 ^ 16 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : u < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hu_lt16, Nat.shiftLeft_eq]
        unfold Pure.sizeClassStride Pure.UNIT
        rw [Nat.mod_eq_of_lt (by omega : u * 16 < 2 ^ 64)]
      rw [hregs_e8, ← hlsl1_sc]
      sym_step -- `0xe8: add x3, x3, #lo12`
      rw [add_pageOf_lo12Of]
      sym_steps 5 -- `0xec: tst x5, #0x1f; 0xf0: mov w0, #0; 0xf4: ldrh w2; 0xf8: ubfiz x2; 0xfc: b.ne 0x138`
      rw [hlsl1_sc, realloc_packMetaFlags_lo8_and1f hlast_lt32, hubfiz_str]
      -- Drop the duplicated `.discarded` `ptsToU16` once before all branches:
      have hdrop_u16 : ∀ {pc : BitVec 64} {R1 R2 : SepProp} {Q : BitVec 64 → SepProp}
          {addr : BitVec 64} {v : BitVec 16},
          Reaches onExit pc (ctx ∗ R1 ∗ R2) Q →
          Reaches onExit pc (ctx ∗ R1 ∗ ptsToU16 addr .discarded v ∗ R2) Q := fun h =>
        Reaches.mono_pre
          (sepConj_mono_right ctx (sepConj_mono_right _ (sepConj_elim_right _ _))) h
      refine hdrop_u16 ?_
      sym_branch hbne_last0
      · -- `g.lastIdx ≠ 0` -> returns `0#64`!
        have hlast_nz : g.lastIdx ≠ 0 := by
          have hnz : BitVec.ofNat 64 g.lastIdx ≠ 0#64 := by simpa using hbne_last0
          exact fun h0 => by rw [h0] at hnz; exact hnz rfl
        have hres0 : allzeropGroupResult g = 0#64 := by
          unfold allzeropGroupResult
          refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
          rcases hcond with h63 | ⟨hl0, _⟩
          · rw [h63] at hsc48; exact absurd hsc48 (by decide)
          · exact hlast_nz hl0
        refine reaches_bind_regs_realloc fun rb_r hrb_r => ?_
        refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0x138#64)
          (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
        refine Reaches.mono_pre ?_
          (finishRet rb_r (by rw [hrb_r, hres0]; rfl)
            (cs_of_prev hcs_e8
              (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
              (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
              (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
              (by rw [hrb_r]) (by rw [hrb_r])))
        sep_frame
      · -- `g.lastIdx = 0`:
        have hlast0 : g.lastIdx = 0 := by
          have hz : BitVec.ofNat 64 g.lastIdx = 0#64 := by simpa using hbne_last0
          have htn := congrArg BitVec.toNat hz
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.lastIdx < 2 ^ 64)] at htn
          exact htn
        sym_steps 2 -- `0x100: tst x1, #0xfffffffffffff000; 0x104: b.eq 0x138`
        rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
        sym_branch hbeq_mp0
        · -- `g.mapPages = 0` -> returns `0#64`!
          have hmp0 : g.mapPages = 0 := by
            have hz : BitVec.ofNat 64 (g.mapPages * 4096) = 0#64 := by simpa using hbeq_mp0
            have htn := congrArg BitVec.toNat hz
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)] at htn
            omega
          have hres0 : allzeropGroupResult g = 0#64 := by
            unfold allzeropGroupResult
            refine ite_eq_right_iff.mpr fun hcond => False.elim ?_
            rcases hcond with h63 | ⟨_, hmp, _⟩
            · rw [h63] at hsc48; exact absurd hsc48 (by decide)
            · omega
          refine reaches_bind_regs_realloc fun rb_r hrb_r => ?_
          refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0x138#64)
            (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
          refine Reaches.mono_pre ?_
            (finishRet rb_r (by rw [hrb_r, hres0]; rfl)
              (cs_of_prev hcs_e8
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r])))
          sep_frame
        · -- `0 < g.mapPages`: `0x108 .. 0x118` computes `cset w0, lo` (`g.mapPages * 4096 - 16 < sizeClassStride g.sc`)!
          have hmp_pos : 0 < g.mapPages := by
            have hnz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by simpa using hbeq_mp0
            exact Classical.byContradiction fun h0 => by
              have : g.mapPages = 0 := by omega
              rw [this] at hnz; exact hnz rfl
          have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
          have hsub16_mp : BitVec.ofNat 64 (g.mapPages * 4096) - 16#64 =
              BitVec.ofNat 64 (g.mapPages * 4096 - 16) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64)]; omega))]
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64)]
          sym_steps 5 -- `0x108: and, 0x10c: sub, 0x110: cmp, 0x114: cset w0, lo, 0x118: b 0x138`
          rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hsub16_mp]
          refine reaches_bind_regs_realloc fun rb_r hrb_r => ?_
          have hstr_bnd := (Pure.sizeClassStride_bounds hsc48).2
          have hx0_cset : rb_r.x0 = allzeropGroupResult g := by
            rw [hrb_r]
            unfold allzeropGroupResult
            have hnot63 : g.sc ≠ Pure.MMAP_SC := by unfold Pure.MMAP_SC; omega
            have hle_iff :
                (BitVec.ofNat 64 (Pure.sizeClassStride g.sc) ≤
                  BitVec.ofNat 64 (g.mapPages * 4096 - 16)) ↔
                (Pure.sizeClassStride g.sc ≤ g.mapPages * 4096 - 16) := by
              rw [BitVec.le_def]
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 - 16 < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : Pure.sizeClassStride g.sc < 2 ^ 64)]
            by_cases hlt : g.mapPages * 4096 - 16 < Pure.sizeClassStride g.sc
            · have hdec : decide (BitVec.ofNat 64 (Pure.sizeClassStride g.sc) ≤
                  BitVec.ofNat 64 (g.mapPages * 4096 - 16)) = false :=
                decide_eq_false_iff_not.mpr fun h => by have := hle_iff.mp h; omega
              rw [hdec]
              have hite_lhs :
                  (if false = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                   else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) = 1#64 := rfl
              rw [hite_lhs, ite_eq_left_iff.mpr fun h => absurd (Or.inr ⟨hlast0, hmp_pos, hlt⟩) h]
              rfl
            · have hdec : decide (BitVec.ofNat 64 (Pure.sizeClassStride g.sc) ≤
                  BitVec.ofNat 64 (g.mapPages * 4096 - 16)) = true :=
                decide_eq_true_iff.mpr (hle_iff.mpr (by omega))
              rw [hdec]
              have hite_lhs :
                  (if true = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
                   else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) = 0#64 := rfl
              rw [hite_lhs, ite_eq_right_iff.mpr fun hcond => by
                rcases hcond with h63 | ⟨_, _, h⟩; exact absurd h63 hnot63; exact absurd h hlt]
              rfl
          refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0x138#64)
            (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
          refine Reaches.mono_pre ?_
            (finishRet rb_r hx0_cset
              (cs_of_prev hcs_e8
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r]) (by rw [hrb_r])
                (by rw [hrb_r]) (by rw [hrb_r])))
          sep_frame
    -- Step `0xdc: ldr x1, [x0, #0x20]; 0xe0: tst x1, #0xfffffffffffff000; 0xe4: b.ne 0x13c`:
    sym_steps 3
    rw [realloc_packMetaFlags_and_hi52 hmp_lt52]
    sym_branch hbne_mp
    · -- `0 < g.mapPages` -> `0x13c .. 0x150` -> `b 0xe8`!
      have hmp_pos : 0 < g.mapPages := by
        have hnz : BitVec.ofNat 64 (g.mapPages * 4096) ≠ 0#64 := by simpa using hbne_mp
        exact Classical.byContradiction fun h0 => by
          have : g.mapPages = 0 := by omega
          rw [this] at hnz; exact hnz rfl
      have hmp_va := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.2
      have hoff_mp : offset16 ≤ g.mapPages * 256 - 1 := hsf.mp_offset_bound hmp_pos
      have hlsr_mp : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) - 1#64 =
          BitVec.ofNat 64 (g.mapPages * 256 - 1) := by
        apply BitVec.eq_of_toNat_eq
        have h1 : (BitVec.ofNat 64 (g.mapPages * 4096) >>> 4) = BitVec.ofNat 64 (g.mapPages * 256) := by
          apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
            Nat.mod_eq_of_lt (by omega : g.mapPages * 4096 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega
        rw [h1, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64)]; omega))]
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64)]
      have hubfm_mp :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then BitVec.ofNat 64 (g.mapPages * 4096) >>> 4
           else if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
             (BitVec.ofNat 64 (g.mapPages * 4096)).sshiftRight 4
           else BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 60 - 1)) =
          BitVec.ofNat 64 (g.mapPages * 4096) >>> 4 := rfl
      sym_steps 5 -- `0x13c..0x14c`
      rw [realloc_packMetaFlags_and_hi52 hmp_lt52, hubfm_mp, hlsr_mp, hsxtw_w2]
      sym_branch hblo_mp
      · exfalso
        have hlt : BitVec.ofNat 64 (g.mapPages * 256 - 1) < BitVec.ofNat 64 offset16 := by
          simpa using hblo_mp
        rw [BitVec.lt_def] at hlt
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.mapPages * 256 - 1 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : offset16 < 2 ^ 64)] at hlt
        omega
      sym_step -- `0x150: b 0xe8`
      refine reaches_bind_regs_realloc fun rb_e8 hrb_e8 => ?_
      refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0xe8#64)
        (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
      refine Reaches.mono_pre ?_
        (hstep_e8 rb_e8 (by rw [hrb_e8]) (by rw [hrb_e8]) (by rw [hrb_e8])
          (by rw [hrb_e8]; exact hsxtw_sc)
          (cs_of_caller_regs
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])))
      sep_frame
    · -- `g.mapPages = 0` -> falls straight through to `0xe8`!
      refine reaches_bind_regs_realloc fun rb_e8 hrb_e8 => ?_
      refine reaches_to_pc (pl.atomAddr malloc_allzeropAtom.id + 0xe8#64)
        (by dsimp only [malloc_allzeropAtom]; try bv_omega) ?_
      refine Reaches.mono_pre ?_
        (hstep_e8 rb_e8 (by rw [hrb_e8]) (by rw [hrb_e8]) (by rw [hrb_e8])
          (by rw [hrb_e8]; exact hsxtw_sc)
          (cs_of_caller_regs
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])
            (by rw [hrb_e8, hrb_b4, hrb_48]) (by rw [hrb_e8, hrb_b4, hrb_48])))
      sep_frame

/-! ## 5. Symbol-Level & Closed `MallocngHeapPAt` / `@[fn_spec]` Contracts -/

/-- Symbol-level open-state `AbiCallOk` for `__malloc_allzerop(ptr)` (`malloc_allzeropAtom`). -/
theorem malloc_allzerop_open_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (allocId : Nat) (ptr : BitVec 64) (req physBudget slotsBudget : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropOpenSpecAt vg γ pl st retiredIds allocId ptr req physBudget slotsBudget) := by
  rw [hplExt.sym_allzerop]
  exact malloc_allzerop_open_atom_ok_at hpl hcode hsc_ro st retiredIds allocId ptr req physBudget slotsBudget

/-- Closed `MallocngHeapPAt vg` contract for `__malloc_allzerop(ptr)` returning `0#64 ∨ 1#64`
    for any live block `MallocngBlock γ ptr req`. -/
theorem malloc_allzerop_p_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeapPAt vg P γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocAllzeropSpec]
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜rb0.x0 = ptr⌝ ∗ MallocngBlock γ ptr req ∗ MallocngHeapPAt vg P γ pl physAvail slotsAvail)) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 0 ∗
        (⌜rb0.x0 = ptr⌝ ∗ (∃ₛ allocId, MallocngBlockWithId γ allocId ptr req) ∗
          MallocngHeapPAt vg P γ pl physAvail slotsAvail))
      by rw [MallocngBlock_eq_exists_withId]; exact Entails.rfl) ?_
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun allocId => ?_
  conv => arg 3; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := rb0.x0 = ptr ∧ Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hx0, hinv, hcap, hP⟩ => ?_
  have hopen := malloc_allzerop_open_sym_ok_at (vg := vg) (onExit := onExit) (γ := γ) hpl hplExt hcode hsc_ro
    st retiredIds allocId ptr req (physAvail + pe) (slotsAvail + se) rb0 0 hsp0 (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
  · dsimp only [mallocAllzeropOpenSpecAt]
    unfold mmapOpenHeapSepAt allocMetaStateSepAt
    have hp : rb0.x0 = ptr ∧ Pure.MallocngStateInv st := ⟨hx0, hinv⟩
    sep_frame
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocAllzeropOpenSpecAt]
    refine sepExists_elim fun gPos => sepExists_elim fun hgPos =>
      sepExists_elim fun idx => sepExists_elim fun _ => sepExists_elim fun _ => ?_
    refine Entails.trans ?_ (sepConj_mono_right _
      (sepConj_mono (MallocngBlockWithId_to_block (allocId := allocId))
        (mmapOpenHeapSepAt_to_heapPAt (retiredIds := retiredIds) hinv hcap hP)))
    refine pure_sepConj_elim_left fun ⟨_, hx0'⟩ => ?_
    rw [hx0']
    exact pure_sepConj_intro_left (allzeropGroupResult_zero_or_one _) Entails.rfl

/-- Granularity-parameterized `MallocngHeapAt vg` contract for `__malloc_allzerop(ptr)`. -/
theorem malloc_allzerop_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeapAt vg γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  rw [← MallocngHeapPAt_true_fn_eq vg γ pl]
  exact malloc_allzerop_p_sym_ok_at hpl hplExt hcode hsc_ro ptr req physAvail slotsAvail

/-- `.gib64` `@[fn_spec "__malloc_allzerop"]` contract for `malloc_allzeropAtom`. -/
@[fn_spec "__malloc_allzerop"]
theorem malloc_allzerop_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (hplExt : MallocngExtPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded malloc_allzeropAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (ptr : BitVec 64) (req physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctx
      (mallocAllzeropSpec (MallocngHeap γ pl) (MallocngBlock γ) ptr req physAvail slotsAvail) := by
  simpa only [MallocngHeapAt_gib64] using
    malloc_allzerop_sym_ok_at (vg := .gib64) hpl hplExt hcode hsc_ro ptr req physAvail slotsAvail

end VerifiedLibraries.Mallocng

end
