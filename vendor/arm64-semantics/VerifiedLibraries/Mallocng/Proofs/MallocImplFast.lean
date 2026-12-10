/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotDequeue
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotRingBase
public import VerifiedLibraries.Mallocng.Proofs.Pure.GroupInsertPure
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotNewPure

/-!
# Slotted Path Helpers & `size_to_class` (`MallocImplFast`)

Consolidation invariants (`hsc0_act`, `hlast0_sc`, `hsc48_stride`), `MallocImplFrame`, `packMetaFlags`
bitfield lemmas, `groupSep` enframe decomposition, `get_stride` (`0x32c .. 0x344`), and FVar-abstracted
`size_to_class` (`0x03c .. 0x0c4`) for `__libc_malloc_impl`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariants (`hsc0_act`, `hlast0_sc`), Frame & `packMetaFlags` Helpers -/

theorem commitUserAllocState_sc0_act {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hact_eq : g'.activeIdx = (st.groups[gPos]'hgPos).activeIdx)
    (hlast_eq : g'.lastIdx = (st.groups[gPos]'hgPos).lastIdx)
    (hsc0 : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups, g.sc = 0 → g.activeIdx = g.lastIdx := by
  intro grp hmem h0; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hsc0 grp hin h0
  · rw [hact_eq, hlast_eq]; exact hsc0 _ (List.getElem_mem hgPos) (hsc_eq ▸ h0)

theorem commitUserAllocState_last0_sc {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hlast_eq : g'.lastIdx = (st.groups[gPos]'hgPos).lastIdx)
    (hmp_eq : g'.mapPages = (st.groups[gPos]'hgPos).mapPages)
    (hlast0 : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  intro grp hmem h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hlast0 grp hin h48 hl0 hmp
  · rw [hsc_eq] at h48 ⊢; exact hlast0 _ (List.getElem_mem hgPos) h48 (hlast_eq ▸ hl0) (hmp_eq ▸ hmp)

theorem commitTrimmedRootUserAlloc_sc0_act {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hsc0 : ∀ g ∈ st₁.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only; intro grp hmem h0; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hsc0 grp hin1 h0
    · simp only [List.mem_singleton] at hnew; subst hnew; rfl
  · rfl

theorem commitTrimmedRootUserAlloc_last0_sc {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hsc28 : 28 ≤ sc)
    (hlast0 : ∀ g ∈ st₁.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only; intro grp hmem h48 hl0 hmp; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hlast0 grp hin1 h48 hl0 hmp
    · simp only [List.mem_singleton] at hnew; subst hnew; exact hsc28
  · exact hsc28

theorem commitUserAllocState_sc48_stride {st : Pure.MallocngState} {gPos : Nat} {g' : Pure.GroupDesc}
    (hgPos : gPos < st.groups.length) (hsc_eq : g'.sc = (st.groups[gPos]'hgPos).sc)
    (hstr_eq : g'.stride = (st.groups[gPos]'hgPos).stride)
    (hstr : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    ∀ g ∈ (Pure.commitUserAllocState st gPos g').groups, g.sc < 48 → g.stride < 2 ^ 31 := by
  intro grp hmem h48; rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · exact hstr grp hin h48
  · rw [hstr_eq]; exact hstr _ (List.getElem_mem hgPos) (hsc_eq ▸ h48)

theorem commitTrimmedRootUserAlloc_sc48_stride {st₁ : Pure.MallocngState}
    {metaAddr groupAddr : BitVec 64} {sc mapPages req off : Nat} {hdr3 : Option (BitVec 8 × BitVec 16)}
    (hmp_lt : mapPages * 4096 < 2 ^ 31)
    (hstr : ∀ g ∈ st₁.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let newG := Pure.mkRootMmapGroup st₁ metaAddr groupAddr sc 0 0 mapPages hdr3
    let st' := Pure.insertRootMmapGroupState st₁ sc newG
    let sls' := newG.slots.set (Pure.ctz32Pure newG.availMask) (.userAlloc st'.nextAllocId req off)
    let g' := { newG with availMask := Pure.popLowestBit32 newG.availMask, slots := sls' }
    ∀ g ∈ (Pure.commitUserAllocState st' st₁.groups.length g').groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only; intro grp hmem h48
  have hnew_str : (Pure.groupStride sc 0 mapPages) < 2 ^ 31 := by
    unfold Pure.groupStride; split
    · split
      · omega
      · rename_i hlt48 _; have := (Pure.sizeClassStride_bounds hlt48).2; omega
    · omega
  rcases List.mem_or_eq_of_mem_set hmem with hin | rfl
  · rw [Pure.insertRootMmapGroupState] at hin; rcases List.mem_append.mp hin with hin1 | hnew
    · exact hstr grp hin1 h48
    · simp only [List.mem_singleton] at hnew; subst hnew; exact hnew_str
  · exact hnew_str

/-- Callee-saved register preservation invariant across `__libc_malloc_impl` (`sp' = rb0.sp - 0x50#64`). -/
structure MallocImplFrame (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 0x50#64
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

theorem MallocImplFrame.of_call {rb0 rb rb' : MachineRegs}
    (hf : MallocImplFrame rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    MallocImplFrame rb0 rb' :=
  ⟨hcs.sp_eq.trans hf.sp_eq, hcs.x26_eq.trans hf.x26_eq, hcs.x27_eq.trans hf.x27_eq,
    hcs.x28_eq.trans hf.x28_eq, hcs.d8_eq.trans hf.d8_eq, hcs.d9_eq.trans hf.d9_eq,
    hcs.d10_eq.trans hf.d10_eq, hcs.d11_eq.trans hf.d11_eq, hcs.d12_eq.trans hf.d12_eq,
    hcs.d13_eq.trans hf.d13_eq, hcs.d14_eq.trans hf.d14_eq, hcs.d15_eq.trans hf.d15_eq⟩

def mallocImplStackSep (rb0 : MachineRegs) (sp' : BitVec 64) (stackNeed : Nat) : SepProp :=
  ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
  ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
  ptsTo (sp' + 0x30#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
  ptsToU64 (sp' + 0x40#64) .full rb0.x25 ∗
  ptsToUninit (sp' + 0x48#64) 8 ∗
  StackBelow sp' (stackNeed - 80)

theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

theorem mi_ptsToU64_eq_u8_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU8 addr dq (v.extractLsb' 0 8) ∗ ptsTo (addr + 1#64) dq ((leBytes64 v).drop 1)) := by
  have heq : leBytes64 v = [v.extractLsb' 0 8] ++ (leBytes64 v).drop 1 := rfl
  have happ := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := [v.extractLsb' 0 8]) (bs2 := (leBytes64 v).drop 1) (by simp)
  dsimp only [ptsToU64, ptsToU8]; rw [heq, happ]; rfl

theorem mi_ptsToU64_eq_u16_rest (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 addr dq v =
      (ptsToU16 addr dq (v.extractLsb' 0 16) ∗ ptsTo (addr + 2#64) dq ((leBytes64 v).drop 2)) := by
  have hb0 : (v.extractLsb' 0 16).extractLsb' 0 8 = v.extractLsb' 0 8 := by ext i hi; simp
  have hb1 : (v.extractLsb' 0 16).extractLsb' 8 8 = v.extractLsb' 8 8 := by ext i hi; simp
  have heq : leBytes64 v = leBytes16 (v.extractLsb' 0 16) ++ (leBytes64 v).drop 2 := by
    dsimp only [leBytes64, leBytes16, List.drop]; rw [hb0, hb1]; rfl
  have happ := ptsTo_append (addr := addr) (dq := dq)
    (bs1 := leBytes16 (v.extractLsb' 0 16)) (bs2 := (leBytes64 v).drop 2) (by simp [leBytes16])
  dsimp only [ptsToU64, ptsToU16]; rw [heq, happ]; rfl

private theorem pow2_mono (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem getLsbD_ofNat_false_of_lt {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem mi_packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool}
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
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono 5 i (by omega)))
    have hli : (BitVec.ofNat 64 lastIdx).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem packMetaFlags_and_hi52 {lastIdx sc mapPages : Nat} {freeable : Bool}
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
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono 5 i (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono 12 i (by omega)))
    have hsc6 : (BitVec.ofNat 64 (sc % 64)).getLsbD (i - 6) = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono 6 (i - 6) (by omega)))
    simp only [hmask, hi12, hli, hfr, hsc6, show ¬(i < 6) by omega, decide_false, Bool.not_false,
      Bool.true_and, Bool.and_true, Bool.false_or]

theorem mi_packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool}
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
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono 6 i (by omega)))
    have hsc_hi : (BitVec.ofNat 64 sc).getLsbD i = false :=
      getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

private theorem zipIdx_set_aux {α : Type} (xs : List α) (i k : Nat) (hi : i < xs.length) (v : α) :
    (xs.set i v).zipIdx k = (xs.zipIdx k).set i (v, k + i) := by
  induction xs generalizing i k with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.set_cons_succ, List.zipIdx_cons, ih j (k + 1) (Nat.lt_of_succ_lt_succ hi)]
      rw [show k + 1 + j = k + (j + 1) by omega]

theorem slotSep_with_slots (g : Pure.GroupDesc) (s : List Pure.SlotStatus) :
    slotSep { g with slots := s } = slotSep g := by
  funext ⟨sl, _⟩; cases sl <;> rfl

def groupSepEnframeRestAt (vg : VaGranularity) (g : Pure.GroupDesc) (idx : Nat) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

theorem groupSepAt_eq_enframe (vg : VaGranularity) (g : Pure.GroupDesc) {idx : Nat}
    (hidx : idx < g.slots.length) :
    groupSepAt vg g =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        slotSep g (g.slots[idx]'hidx, idx) ∗ groupSepEnframeRestAt vg g idx) := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hget : g.slots.zipIdx[idx]'hzlen = (g.slots[idx]'hidx, idx) := by simp
  unfold groupSepAt groupSepEnframeRestAt; dsimp only
  rw [sepList_extract (slotSep g) g.slots.zipIdx idx hzlen, hget]; sep_perm

theorem groupSepAt_set_slot (vg : VaGranularity) (g : Pure.GroupDesc) {idx : Nat}
    (hidx : idx < g.slots.length) (sl' : Pure.SlotStatus) :
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      slotSep g (sl', idx) ∗ groupSepEnframeRestAt vg g idx) =
    groupSepAt vg { g with slots := g.slots.set idx sl' } := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hzset : (g.slots.set idx sl').zipIdx = g.slots.zipIdx.set idx (sl', idx) := by
    simpa using zipIdx_set_aux g.slots idx 0 hidx sl'
  have hss :
      sepList (slotSep { g with slots := g.slots.set idx sl' }) ((g.slots.set idx sl').zipIdx) =
        (slotSep g (sl', idx) ∗
          sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1))) := by
    rw [slotSep_with_slots, hzset, ← sepList_set (slotSep g) g.slots.zipIdx idx hzlen (sl', idx)]
  unfold groupSepAt groupSepEnframeRestAt; dsimp only [Pure.GroupDesc.stride] at hss ⊢; rw [hss]; sep_perm

def groupSepEnframeRest (g : Pure.GroupDesc) (idx : Nat) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗ ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1)) ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaToken g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

@[simp] theorem groupSepEnframeRestAt_gib64 : groupSepEnframeRestAt .gib64 = groupSepEnframeRest := by
  funext g idx; unfold groupSepEnframeRestAt groupSepEnframeRest; simp [vmaTokenAt_gib64]

theorem groupSep_eq_enframe (g : Pure.GroupDesc) {idx : Nat} (hidx : idx < g.slots.length) :
    groupSep g =
      (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
        ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
        slotSep g (g.slots[idx]'hidx, idx) ∗ groupSepEnframeRest g idx) := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hget : g.slots.zipIdx[idx]'hzlen = (g.slots[idx]'hidx, idx) := by simp
  unfold groupSep groupSepEnframeRest; dsimp only
  rw [sepList_extract (slotSep g) g.slots.zipIdx idx hzlen, hget]; sep_perm

theorem groupSep_set_slot (g : Pure.GroupDesc) {idx : Nat} (hidx : idx < g.slots.length)
    (sl' : Pure.SlotStatus) :
    (ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
      ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
      slotSep g (sl', idx) ∗ groupSepEnframeRest g idx) =
    groupSep { g with slots := g.slots.set idx sl' } := by
  have hzlen : idx < g.slots.zipIdx.length := by simp [hidx]
  have hzset : (g.slots.set idx sl').zipIdx = g.slots.zipIdx.set idx (sl', idx) := by
    simpa using zipIdx_set_aux g.slots idx 0 hidx sl'
  have hss :
      sepList (slotSep { g with slots := g.slots.set idx sl' }) ((g.slots.set idx sl').zipIdx) =
        (slotSep g (sl', idx) ∗
          sepList (slotSep g) (g.slots.zipIdx.take idx ++ g.slots.zipIdx.drop (idx + 1))) := by
    rw [slotSep_with_slots, hzset, ← sepList_set (slotSep g) g.slots.zipIdx idx hzlen (sl', idx)]
  unfold groupSep groupSepEnframeRest; dsimp only [Pure.GroupDesc.stride] at hss ⊢; rw [hss]; sep_perm

theorem slotSep_free_bupd_uninit (g : Pure.GroupDesc) (idx : Nat)
    (hdr3 : Option (BitVec 8 × BitVec 16)) :
    slotSep g (.free hdr3, idx) ⊢
      |==> (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
            ptsToUninit (g.slotAddr idx - 3#64) 1 ∗
            ptsToUninit (g.slotAddr idx - 2#64) 2 ∗
            ptsToUninit (g.slotAddr idx) (g.stride - 4)) := by
  have hsub3 : (g.slotAddr idx - 4#64) + 1#64 = g.slotAddr idx - 3#64 := by bv_omega
  have hsub2 : (g.slotAddr idx - 3#64) + 1#64 = g.slotAddr idx - 2#64 := by bv_omega
  have hu3 : ptsToUninit (g.slotAddr idx - 3#64) 3 =
      (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit (g.slotAddr idx - 2#64) 2) := by
    rw [ptsToUninit_add (by decide : 1 + 2 ≤ 2 ^ 64)]
    change (ptsToUninit (g.slotAddr idx - 3#64) 1 ∗ ptsToUninit ((g.slotAddr idx - 3#64) + 1#64) 2) = _
    rw [hsub2]
  cases hdr3 with
  | none => unfold slotSep; dsimp only; rw [hu3, sepConj_assoc]; exact bupd_intro _
  | some p =>
    rcases p with ⟨b3, off16⟩; unfold slotSep; dsimp only
    have happ := ptsTo_append (addr := g.slotAddr idx - 4#64) (dq := .full)
      (bs1 := [0#8]) (bs2 := [b3] ++ leBytes16 off16) (by simp [leBytes16])
    change (ptsTo (g.slotAddr idx - 4#64) .full ([0#8] ++ ([b3] ++ leBytes16 off16)) ∗
      ptsToUninit (g.slotAddr idx) (g.stride - 4)) ⊢ _
    rw [happ, sepConj_assoc]
    change (ptsTo (g.slotAddr idx - 4#64) .full [0#8] ∗
      ptsTo ((g.slotAddr idx - 4#64) + 1#64) .full ([b3] ++ leBytes16 off16) ∗
      ptsToUninit (g.slotAddr idx) (g.stride - 4)) ⊢ _
    rw [hsub3]
    have hbu : ptsTo (g.slotAddr idx - 3#64) .full ([b3] ++ leBytes16 off16) ⊢
        |==> ptsToUninit (g.slotAddr idx - 3#64) 3 := by
      have hl : ([b3] ++ leBytes16 off16).length = 3 := by simp [leBytes16]
      rw [← hl]; exact ptsTo_uninit_of_full _ _
    refine Entails.trans (sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hbu) (bupd_frame_r _ _))) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_); rw [hu3]; sep_perm

/-! ## 2. Shared `0x19c .. 0x454` Tail (`__unlock`, `get_stride`, `enframe`, Epilogue) -/

theorem sp_sub80_al16 {sp0 : BitVec 64}
    (h16 : sp0.toNat % 16 = 0) (hbnd : 80 ≤ sp0.toNat) :
    (sp0 - 0x50#64).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 80 ≤ sp0.toNat; omega))]
  change (sp0.toNat - 80) % 16 = 0; omega

theorem step_stride_32c_to_344 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {g : Pure.GroupDesc}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hx22 : rb.x22 = g.metaAddr)
    (_hm_al : g.metaAddr.toNat % 8 = 0)
    (_hm_bnd : g.metaAddr.toNat + 40 ≤ USER_VA_LIMIT)
    (hsc : g.sc < 48)
    (hstride : g.stride = Pure.sizeClassStride g.sc)
    (hcont : ∀ rb' : MachineRegs,
      rb'.sp = rb.sp → rb'.x19 = rb.x19 → rb'.x20 = rb.x20 → rb'.x21 = rb.x21 →
      rb'.x22 = g.metaAddr → rb'.x23 = rb.x23 → rb'.x24 = rb.x24 → rb'.x25 = rb.x25 →
      rb'.x26 = rb.x26 → rb'.x27 = rb.x27 → rb'.x28 = rb.x28 → rb'.x29 = rb.x29 →
      rb'.x30 = rb.x30 → rb'.simd = rb.simd →
      rb'.x4 = BitVec.ofNat 64 g.stride →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x344#64)
        (ctx ∗ regsOwn rb' ∗
          ptsToU64 (g.metaAddr + 32#64) .full
            (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
        post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x32c#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU64 (g.metaAddr + 32#64) .full
          (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗ F)
      post := by
  apply Reaches.dupl_pers
  have hlsl1 : (BitVec.ofNat 64 g.sc <<< 1) = BitVec.ofNat 64 (2 * g.sc) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : g.sc < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 2 * g.sc < 2 ^ 64)]; omega
  have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
  have hro : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + (BitVec.ofNat 64 g.sc <<< 1))
      .discarded (BitVec.ofNat 16 (Pure.sizeClassUnits g.sc)) := by
    rw [← hmsc_id, hlsl1]
    exact Entails.trans hsc_ro (roData_sizeClass_u16 (pl := pl) hsc)
  refine Reaches.mono_pre (sepConj_mono_left _ hro) ?_
  generalize hu16 : BitVec.ofNat 16 (Pure.sizeClassUnits g.sc) = u16Val
  have hm32_bnd : (g.metaAddr + 32#64).toNat + 2 ≤ 2 ^ 64 := by
    have : USER_VA_LIMIT < 2 ^ 64 := by decide
    have := _hm_bnd
    bv_omega
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx22]
  rw [mi_ptsToU64_eq_u16_rest (g.metaAddr + 32#64)]
  sym_steps 4
  have hx1_eq :
      ((BitVec.zeroExtend 64
        ((Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages).extractLsb' 0 16)) >>> 6) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 6 - 1) =
      BitVec.ofNat 64 g.sc :=
    mi_packMetaFlags_lo16_ubfx6 (by omega)
  rw [hx1_eq]
  sym_steps 2
  rw [← sepConj_assoc (ptsToU16 (g.metaAddr + 32#64) _ _), ← mi_ptsToU64_eq_u16_rest]
  refine reaches_bind_regs fun rb' hrb' => ?_
  have hx4 : rb'.x4 = BitVec.ofNat 64 g.stride := by
    rw [hrb', hstride, ← hu16]
    dsimp only [Pure.sizeClassStride, Pure.UNIT]
    have hu_lt : Pure.sizeClassUnits g.sc < 65536 := by
      have := (Pure.sizeClassStride_bounds hsc).2
      unfold Pure.sizeClassStride Pure.UNIT at this; omega
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt hu_lt,
      Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits g.sc < 2 ^ 64)]; omega
  refine Reaches.mono_pre ?_
    (hcont rb' (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
      (by rw [hrb']) (by rw [hrb']) hx4)
  sep_frame

/-! ## 3. Slotted `size_to_class` (`0x03c .. 0x0c4`, FVar-Abstracted `.rodata` Loads) -/

def sbfmSxtw64 (v : BitVec 64) : BitVec 64 :=
  v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
    (if v.getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)

theorem mi_sbfmSxtw64_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    sbfmSxtw64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n := by
  unfold sbfmSxtw64; rw [getLsbD_ofNat_false_of_lt hn]
  simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; change (n % 2 ^ 64 &&& 4294967295) = n % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem sbfmSxtw64_ofNat_lt48 {n : Nat} (hn : n < 48) :
    sbfmSxtw64 (BitVec.ofNat 64 n) = BitVec.ofNat 64 n :=
  mi_sbfmSxtw64_ofNat_lt2p31 (by omega)

private theorem sxtw32_lsl1_ofNat {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [htr, hse]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

private theorem sw32_64 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by ext i hi; simp
private theorem sw32_or (a b : BitVec 64) :
    BitVec.setWidth 32 (a ||| b) = BitVec.setWidth 32 a ||| BitVec.setWidth 32 b := by ext i hi; simp
private theorem sw32_and (a b : BitVec 64) :
    BitVec.setWidth 32 (a &&& b) = BitVec.setWidth 32 a &&& BitVec.setWidth 32 b := by ext i hi; simp
private theorem sw32_not (a : BitVec 64) :
    BitVec.setWidth 32 (~~~a) = ~~~BitVec.setWidth 32 a := by ext i hi; simp
private theorem debruijn_const32_eq :
    BitVec.setWidth 32
      (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64) &&& 0xffffffff0000ffff#64 |||
        124452864#64) = 0x076be629#32 := by
  have htr_a : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64)) = 58921#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have htr_m : BitVec.setWidth 32 0xffffffff0000ffff#64 = 65535#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  have htr_b : BitVec.setWidth 32 124452864#64 = 124452864#32 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [sw32_or, sw32_and, htr_a, htr_m, htr_b]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true,
    Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  exact (by decide : ∀ k : Fin 32,
    ((decide (58921 / 2 ^ k.val % 2 = 1) && decide (65535 / 2 ^ k.val % 2 = 1)) ||
      decide (124452864 / 2 ^ k.val % 2 = 1)) =
    decide (0x076be629 / 2 ^ k.val % 2 = 1)) ⟨i, hi⟩
private theorem sw32_shr64 (x : BitVec 32) (s : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x >>> s) = x >>> s := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]
private theorem sw32_shl64 (x : BitVec 32) (s : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x <<< s) = x <<< s := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]

/-- FVar-abstracted stepper for the `9 < q < 8191` branch `0x04c .. 0x0c4` of `size_to_class`. -/
private theorem step_sizeToClass_large_4c {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs}
    {req q idx k base cur : Nat} {bDeb : BitVec 8} {u1 uCur : BitVec 16}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hq_hi : q < 8191)
    (_hidx_lt : idx < 32)
    (hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx)
    (hk_eq : bDeb.toNat = k) (hk_lo : 3 ≤ k) (hk_hi : k ≤ 12)
    (hbase : base = (k - 1) * 4)
    (hcur : cur = if u1.toNat < q + 1 then base + 2 else base)
    (hf : MallocImplFrame rb0 rb)
    (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx19 : rb.x19 = BitVec.ofNat 64 q)
    (hcont : ∀ rb' : MachineRegs,
      MallocImplFrame rb0 rb' → rb'.x20 = BitVec.ofNat 64 req →
      rb'.x19 = BitVec.ofNat 64 (if uCur.toNat < q + 1 then cur + 1 else cur) →
      rb'.x21 = BitVec.ofNat 64 (if uCur.toNat < q + 1 then cur + 1 else cur) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x4c#64)
      (ctx ∗ regsOwn rb ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
          BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId +
          BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F)
      post := by
  let uNeed := q + 1
  have hb3_lt : base + 3 < 48 := by omega
  have hcur_lt : cur < 48 := by rw [hcur]; split <;> omega
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx20, hx19]
  sym_steps 16
  refine reaches_bind_regs fun rb1 hrb1 => ?_
  have hf1 : MallocImplFrame rb0 rb1 := by
    rw [hrb1]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
      hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
  have hx20_1 : rb1.x20 = BitVec.ofNat 64 req := by rw [hrb1]
  have hx1_1 : rb1.x1 = BitVec.ofNat 64 uNeed := by
    rw [hrb1]; apply BitVec.eq_of_toNat_eq
    simp [uNeed, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  have hx2_1 : rb1.x2 = pl.atomAddr malloc_size_classesAtomId := by rw [hrb1]
  have hx3_1 : rb1.x3 = pl.atomAddr debruijn32_4681AtomId := by
    rw [hrb1]; dsimp only; exact add_pageOf_lo12Of _
  have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hze32 : ∀ u : BitVec 32, BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat := by
    intro u; have := u.isLt; apply BitVec.eq_of_toNat_eq; simp
  have hx0_idx : BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x0) = BitVec.ofNat 64 idx := by
    have hw1 : BitVec.setWidth 32 (BitVec.ofNat 64 q + 1#64) = BitVec.ofNat 32 (q + 1) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    have hc0 : BitVec.setWidth 32 0#64 = 0#32 := rfl
    have hc1 : BitVec.setWidth 32 1#64 = 1#32 := rfl
    rw [hrb1, ← hidx_eq]
    dsimp only [Pure.sizeClassDebruijnIdx, Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear,
      BitVec.truncate, BitVec.zeroExtend]
    simp only [hubfm, ↓reduceIte, debruijn_const32_eq, hw1, hc0, hc1]
    simp only [BitVec.zero_add, sw32_64, sw32_or, sw32_and, sw32_not, sw32_shr64]
    exact hze32 _
  rw [← hx0_idx]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx3_1, hx2_1, hx1_1, hx20_1]
  sym_steps 5
  refine reaches_bind_regs fun rb2 hrb2 => ?_
  have hf2 : MallocImplFrame rb0 rb2 := by
    rw [hrb2]; exact ⟨hf1.sp_eq, hf1.x26_eq, hf1.x27_eq, hf1.x28_eq,
      hf1.d8_eq, hf1.d9_eq, hf1.d10_eq, hf1.d11_eq, hf1.d12_eq, hf1.d13_eq, hf1.d14_eq, hf1.d15_eq⟩
  have hx20_2 : rb2.x20 = BitVec.ofNat 64 req := by rw [hrb2]
  have hx1_2 : rb2.x1 = BitVec.ofNat 64 uNeed := by rw [hrb2]
  have hx2_2 : rb2.x2 = pl.atomAddr malloc_size_classesAtomId := by rw [hrb2]
  have hb8_32 : (BitVec.setWidth 32 bDeb).toNat = k := by
    simp [hk_eq, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hbase_19 : rb2.x19 = BitVec.ofNat 64 base := by
    rw [hrb2, hbase]; dsimp only [BitVec.truncate, BitVec.zeroExtend]
    simp only [decide_true, ↓reduceIte, sw32_64, sw32_shl64]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  have hx3_b1 : rb2.x3 = BitVec.ofNat 64 (base + 1) := by
    rw [hrb2, hbase]; dsimp only [BitVec.truncate, BitVec.zeroExtend]
    simp only [decide_true, ↓reduceIte, sw32_64, sw32_shl64]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  have hx0_b2 : rb2.x0 = BitVec.ofNat 64 (base + 2) := by
    rw [hrb2, hbase]; dsimp only [BitVec.truncate, BitVec.zeroExtend]
    simp only [decide_true, ↓reduceIte, sw32_64, sw32_shl64]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  rw [← sxtw32_lsl1_ofNat (show base + 1 < 48 by omega)]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb2, hx3_b1, hx0_b2, hbase_19, hx2_2, hx1_2, hx20_2]
  sym_steps 4
  refine reaches_bind_regs fun rb3 hrb3 => ?_
  have hf3 : MallocImplFrame rb0 rb3 := by
    rw [hrb3]; exact ⟨hf2.sp_eq, hf2.x26_eq, hf2.x27_eq, hf2.x28_eq,
      hf2.d8_eq, hf2.d9_eq, hf2.d10_eq, hf2.d11_eq, hf2.d12_eq, hf2.d13_eq, hf2.d14_eq, hf2.d15_eq⟩
  have hx20_3 : rb3.x20 = BitVec.ofNat 64 req := by rw [hrb3]
  have hx1_3 : rb3.x1 = BitVec.ofNat 64 uNeed := by rw [hrb3]
  have hx2_3 : rb3.x2 = pl.atomAddr malloc_size_classesAtomId := by rw [hrb3]
  have hhi_eq : (u1.zeroExtend 64 < BitVec.ofNat 64 uNeed) ↔ u1.toNat < uNeed := by
    rw [BitVec.lt_def]
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans u1.isLt (by decide : 2 ^ 16 < 2 ^ 64)),
      Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
  have hx19_cur : rb3.x19 = BitVec.ofNat 64 cur := by
    rw [hrb3, hcur]
    by_cases hc : u1.toNat < q + 1
    · simp only [hc, decide_eq_true (hhi_eq.mpr hc), ↓reduceIte]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 64)]
    · simp only [hc, decide_eq_false (fun h => hc (hhi_eq.mp h)), Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  have hx21_cur : rb3.x21 = BitVec.ofNat 64 cur := by
    have : rb3.x21 = sbfmSxtw64 rb3.x19 := by subst hrb3; rfl
    rw [this, hx19_cur, sbfmSxtw64_ofNat_lt48 hcur_lt]
  rw [← sxtw32_lsl1_ofNat hcur_lt]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb3, hx19_cur, hx21_cur, hx2_3, hx1_3, hx20_3]
  sym_steps 2
  have hls_cur : (BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64) ↔ uNeed ≤ uCur.toNat := by
    rw [BitVec.le_def]
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans uCur.isLt (by decide : 2 ^ 16 < 2 ^ 64)),
      Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
  sym_branch hle_c
  · have hle_u : uNeed ≤ uCur.toNat := hls_cur.mp (by simpa using hle_c)
    have hout : (if uCur.toNat < q + 1 then cur + 1 else cur) = cur := by
      simp [show ¬(uCur.toNat < q + 1) by omega]
    refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (by sep_frame) (hcont rb'
      (by rw [hrb']; exact ⟨hf3.sp_eq, hf3.x26_eq, hf3.x27_eq, hf3.x28_eq,
        hf3.d8_eq, hf3.d9_eq, hf3.d10_eq, hf3.d11_eq, hf3.d12_eq, hf3.d13_eq, hf3.d14_eq, hf3.d15_eq⟩)
      (by rw [hrb']) (by rw [hrb', hout]) (by rw [hrb', hout]))
  · have hlt_u : uCur.toNat < q + 1 := by
      have hnl : ¬(BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64) := by simpa using hle_c
      exact Classical.byContradiction fun hge => hnl (hls_cur.mpr (by omega))
    have hout : (if uCur.toNat < q + 1 then cur + 1 else cur) = cur + 1 := by simp [hlt_u]
    have hc1_lt : cur + 1 < 48 := by rw [hcur]; split <;> omega
    sym_steps 2
    refine reaches_bind_regs fun rb' hrb' => ?_
    have hx19_c1 : rb'.x19 = BitVec.ofNat 64 (cur + 1) := by
      rw [hrb']; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 64)]
    have hx21_c1 : rb'.x21 = BitVec.ofNat 64 (cur + 1) := by
      have : rb'.x21 = sbfmSxtw64 rb'.x19 := by subst hrb'; rfl
      rw [this, hx19_c1, sbfmSxtw64_ofNat_lt48 hc1_lt]
    refine Reaches.mono_pre (by sep_frame) (hcont rb'
      (by rw [hrb']; exact ⟨hf3.sp_eq, hf3.x26_eq, hf3.x27_eq, hf3.x28_eq,
        hf3.d8_eq, hf3.d9_eq, hf3.d10_eq, hf3.d11_eq, hf3.d12_eq, hf3.d13_eq, hf3.d14_eq, hf3.d15_eq⟩)
      (by rw [hrb']) (by rw [hx19_c1, hout]) (by rw [hx21_c1, hout]))

theorem step_sizeToClass_3c_to_c4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {req : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (_hreq_lo : 1 ≤ req) (hreq_hi : req < Pure.MMAP_THRESHOLD)
    (hf : MallocImplFrame rb0 rb) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hcont : ∀ rb' : MachineRegs,
      MallocImplFrame rb0 rb' → rb'.x20 = BitVec.ofNat 64 req →
      rb'.x19 = BitVec.ofNat 64 (Pure.sizeToClass req) →
      rb'.x21 = BitVec.ofNat 64 (Pure.sizeToClass req) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
        (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x3c#64)
      (ctx ∗ regsOwn rb ∗ F) post := by
  have hth : Pure.MMAP_THRESHOLD = 131052 := rfl
  let q := (req + 3) / 16
  have hq_hi : q < 8191 := by omega
  have hlsr_q : (BitVec.ofNat 64 req + 3#64) >>> 4 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx20]
  sym_steps 4
  sym_branch hls
  · have hq_le9 : q ≤ 9 := by
      have htn := BitVec.le_def.mp (show BitVec.ofNat 64 req + 3#64 ≤ 159#64 by simpa using hls)
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64)] at htn; omega
    have hsc_eq : Pure.sizeToClass req = q := by
      unfold Pure.sizeToClass Pure.sizeToClassFromQ; simp [q, hq_le9]
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    rw [hlsr_q]; sym_step
    refine reaches_bind_regs fun rb' hrb' => ?_
    have hx19_q : rb'.x19 = BitVec.ofNat 64 q := by rw [hrb']; simp only [hubfm, ↓reduceIte]
    have hx21_q : rb'.x21 = BitVec.ofNat 64 q := by
      have : rb'.x21 = sbfmSxtw64 rb'.x19 := by subst hrb'; rfl
      rw [this, hx19_q, sbfmSxtw64_ofNat_lt48 (by omega)]
    refine Reaches.mono_pre (by sep_frame) (hcont rb'
      (by rw [hrb']; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
      (by rw [hrb']) (by rw [hx19_q, hsc_eq]) (by rw [hx21_q, hsc_eq]))
  · have hq_gt9 : 9 < q := by
      have hgt : ¬(BitVec.ofNat 64 req + 3#64 ≤ 159#64) := by simpa using hls
      have htn : ¬((BitVec.ofNat 64 req + 3#64).toNat ≤ 159) := fun h => hgt (BitVec.le_def.mpr h)
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : req < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : req + 3 < 2 ^ 64)] at htn; omega
    have ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hq_gt9 hq_hi
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD idx 0#8 = bDeb at hk_lo hk_hi hb3_lt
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
    have hsc_eq : Pure.sizeToClass req = if uCur.toNat < q + 1 then cur + 1 else cur := by
      change Pure.sizeToClassFromQ q = _; unfold Pure.sizeToClassFromQ
      simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have hcur_eq : cur = if u1.toNat < q + 1 then base + 2 else base := by rw [← hcur_raw, hu1_tn]
    have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb := by
      rw [← hbDeb_eq]; exact Entails.trans hdeb (roData_debruijn4681_u8 hidx_lt)
    have hro1 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hu1_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 (by omega))
    have hro2 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← huCur_eq]; exact Entails.trans hsc_ro (roData_sizeClass_u16 hcur_lt)
    have hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
    rw [hlsr_q]
    refine reaches_bind_regs fun rb_4c hrb_4c => ?_
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_4c ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗ F)
      (Entails.trans (sepConj_mono_left _ hro0) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_4c ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ F)
      (Entails.trans (sepConj_mono_left _ hro1) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb_4c ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F)
      (Entails.trans (sepConj_mono_left _ hro2) (Entails.of_eq (by ac_rfl))) ?_)
    exact step_sizeToClass_large_4c hcode hq_hi hidx_lt hidx_eq hk_eq hk_lo hk_hi hbase_eq.symm hcur_eq
      (by rw [hrb_4c]; exact ⟨hf.sp_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩)
      (by rw [hrb_4c]) (by rw [hrb_4c]; simp only [hubfm, ↓reduceIte])
      fun rb' hf' hx20' hx19' hx21' =>
        hcont rb' hf' hx20' (by rw [hx19', ← hsc_eq]) (by rw [hx21', ← hsc_eq])

end VerifiedLibraries.Mallocng
end
