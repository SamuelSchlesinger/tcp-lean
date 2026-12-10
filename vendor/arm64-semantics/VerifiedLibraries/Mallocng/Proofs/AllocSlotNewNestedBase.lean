/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
public import VerifiedLibraries.Mallocng.Proofs.NontrivialFreeSlotSep

/-!
# Nested Group Helpers, `size_to_class` Stepper, & Bitfield Lemmas (`AllocSlotNewNestedBase`)

Provides:
1. Standalone preservation theorems for the consolidation invariants (`hsc0_act`, `hlast0_sc`,
   `hsc48_stride`) across `Pure.insertNestedGroupState`.
2. `AllocSlotMetaMono` and `allocSlotSpecMono`, together with spatial disjointness lemmas
   recovering `CarvedMetaOk st3 m` across a recursive `bl alloc_slot` call.
3. Bitfield extraction (`packMetaFlags`), free-slot uninit splitting, nested-slot header
   reassembly, `activeHeadMetaAddr_insertNested`, and `step_nested_sizeToClass_664_to_6e4`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Consolidation Invariants, `AllocSlotMetaMono`, & `CarvedMetaOk` Preservation -/

private theorem mem_set_cases {α : Type} {xs : List α} {i : Nat} {v x : α}
    (h : x ∈ xs.set i v) : x = v ∨ x ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h
      exact h.elim Or.inl (fun hm => Or.inr (List.mem_cons_of_mem a hm))
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at h
      rcases h with rfl | hm
      · exact Or.inr (List.Mem.head rest)
      · exact (ih hm).elim Or.inl (fun hms => Or.inr (List.mem_cons_of_mem a hms))

/-- `insertNestedGroupState` preserves `g.sc = 0 → g.activeIdx = g.lastIdx`. -/
theorem insertNestedGroupState_sc0_act {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc = 0 → g.activeIdx = g.lastIdx := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h0
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h0
    · exact h g hin h0
  · simp only [List.mem_singleton] at hnew; subst hnew; rfl

/-- `insertNestedGroupState` preserves `g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc`. -/
theorem insertNestedGroupState_last0_sc {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages → 28 ≤ g.sc := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h48 hl0 hmp
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h48 hl0 hmp
    · exact h g hin h48 hl0 hmp
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.mkNestedChildGroup] at hmp; omega

/-- `insertNestedGroupState` preserves `g.sc < 48 → g.stride < 2 ^ 31`. -/
theorem insertNestedGroupState_sc48_stride {st : Pure.MallocngState}
    {pPos pOff sc lastIdx parentReq : Nat} {childMeta : BitVec 64}
    (hpPos : pPos < st.groups.length)
    (h : ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31) :
    let pg := st.groups[pPos]'hpPos
    let pIdx := Pure.ctz32Pure pg.availMask
    let pg' := { pg with
      availMask := Pure.popLowestBit32 pg.availMask
      slots := pg.slots.set pIdx (Pure.SlotStatus.nestedGroup st.nextGroupId parentReq pOff) }
    let childG := Pure.mkNestedChildGroup st pg pIdx pOff childMeta sc lastIdx parentReq
    ∀ g ∈ (Pure.insertNestedGroupState st pPos pg' sc childG).groups,
      g.sc < 48 → g.stride < 2 ^ 31 := by
  dsimp only [Pure.insertNestedGroupState]; intro g hmem h48
  rcases List.mem_append.mp hmem with hset | hnew
  · rcases mem_set_cases hset with rfl | hin
    · exact h (st.groups[pPos]'hpPos) (List.getElem_mem hpPos) h48
    · exact h g hin h48
  · simp only [List.mem_singleton] at hnew; subst hnew
    dsimp only [Pure.GroupDesc.stride, Pure.mkNestedChildGroup] at h48 ⊢
    rw [Pure.groupStride_multi_slot h48 (Or.inr rfl)]
    have := (Pure.sizeClassStride_bounds h48).2; omega

/-- Monotonicity of `metaAreas` across `alloc_slot`: existing meta-areas keep their `base` and
    never shrink `carvedSlots`. -/
abbrev AllocSlotMetaMono (st st' : Pure.MallocngState) : Prop :=
  Pure.AllocSlotMetaMono st st'

theorem AllocSlotMetaMono.refl (st : Pure.MallocngState) : AllocSlotMetaMono st st :=
  Pure.AllocSlotMetaMono.refl st

theorem AllocSlotMetaMono.trans {st1 st2 st3 : Pure.MallocngState}
    (h12 : AllocSlotMetaMono st1 st2) (h23 : AllocSlotMetaMono st2 st3) :
    AllocSlotMetaMono st1 st3 :=
  Pure.AllocSlotMetaMono.trans h12 h23

theorem insertNestedGroupState_metaMono (st : Pure.MallocngState) (pPos : Nat)
    (pg' : Pure.GroupDesc) (sc : Nat) (childG : Pure.GroupDesc) :
    AllocSlotMetaMono st (Pure.insertNestedGroupState st pPos pg' sc childG) :=
  fun ma hma => ⟨ma, hma, rfl, Nat.le_refl _⟩

/-- Alias for `allocSlotSpecAt` (which now carries `Pure.AllocSlotMetaMono st st'` directly in `.post`). -/
abbrev allocSlotSpecMonoAt (vg : VaGranularity) (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec :=
  allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall

abbrev allocSlotSpecMono (pl : LinkPlacement) (sc req : Nat) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (fastSmall : Bool := false) : AbiSpec :=
  allocSlotSpecMonoAt .gib64 pl sc req st physBudget slotsBudget fastSmall

#derive_abi_frames allocSlotSpecMonoAt as allocSlotSpecMono

theorem abiCallOk_allocSlotSpec_of_mono {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {pl : LinkPlacement} {sc req : Nat}
    {st : Pure.MallocngState} {physBudget slotsBudget : Nat}
    (hok : AbiCallOk onExit entry ctx
      (allocSlotSpecMonoAt vg pl sc req st physBudget slotsBudget fastSmall)) :
    AbiCallOk onExit entry ctx (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall) :=
  hok

theorem inv_initDone_eq_one_of_groups_pos {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hpos : 0 < st.groups.length) : st.initDone = 1 := by
  have hle1 := hinv.1; have h0 := hinv.2.2.2.2.2.2.2.2.1
  by_cases hz : st.initDone = 0
  · rw [(h0 hz).2.2.2.2.2.1] at hpos; simp at hpos
  · omega

theorem carved_not_in_freeMetaRing_sep {vg : VaGranularity} (pl : LinkPlacement) (st : Pure.MallocngState)
    (physBudget slotsBudget : Nat) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget) ⊢ ⌜m ∉ st.freeMetaRing⌝ := by
  by_cases hmem : m ∈ st.freeMetaRing
  · obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    have hi_z : i < st.freeMetaRing.zipIdx.length := by rw [List.length_zipIdx]; exact hi
    have hget_z : st.freeMetaRing.zipIdx[i]'hi_z = (m, i) := by simp [List.getElem_zipIdx, hget]
    unfold allocMetaStateSepAt
    rw [sepList_extract (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx i hi_z, hget_z]
    unfold freeMetaNodeSep ptsToU64; dsimp only
    refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗
        ptsTo m .full (leBytes64 (Pure.ringPrev st.freeMetaRing i))) (by sep_frame) ?_
    exact Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (false_elim _)
  · exact pure_intro hmem

private theorem sepList_groupSep_not_mem_metaAddr {vg : VaGranularity} (gs : List Pure.GroupDesc) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ sepList (groupSepAt vg) gs) ⊢ ⌜m ∉ gs.map Pure.GroupDesc.metaAddr⌝ := by
  by_cases hmem : m ∈ gs.map Pure.GroupDesc.metaAddr
  · obtain ⟨g, hg_mem, hg_ma⟩ := List.mem_map.mp hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hg_mem
    rw [sepList_extract (groupSepAt vg) gs i hi, hget]; unfold groupSepAt ptsToU64; dsimp only; rw [hg_ma]
    refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
      (by sep_frame) (Entails.trans (ptsTo_disjoint_full (by simp) (by simp)) (false_elim _))
  · exact pure_intro hmem

theorem carved_not_in_groupsPost_sep {vg : VaGranularity} (st : Pure.MallocngState) (pPos : Nat) (m v : BitVec 64) :
    (ptsToU64 m .full v ∗ allocSlotGroupsPostSepAt vg st pPos) ⊢ ⌜m ∉ st.groups.map Pure.GroupDesc.metaAddr⌝ := by
  unfold allocSlotGroupsPostSepAt
  cases hget : st.groups[pPos]? with
  | none => simpa [hget] using sepList_groupSep_not_mem_metaAddr (vg := vg) st.groups m v
  | some g =>
    dsimp only
    by_cases hmem : m ∈ st.groups.map Pure.GroupDesc.metaAddr
    · obtain ⟨g0, hg0_mem, hg0_ma⟩ := List.mem_map.mp hmem
      obtain ⟨i, hi, hi_get⟩ := List.getElem_of_mem hg0_mem
      have hpPos : pPos < st.groups.length := Classical.byContradiction fun hge => by
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
        cases hget
      have hgp : st.groups[pPos]'hpPos = g := by
        rw [List.getElem?_eq_getElem hpPos] at hget
        exact Option.some.inj hget
      by_cases hip : i = pPos
      · subst hip
        have hg_ma : g.metaAddr = m := by rw [← hgp, hi_get, hg0_ma]
        have hdisj : (ptsToU64 m .full v ∗ groupSepPoppedForSlotAt vg g) ⊢ ⌜False⌝ := by
          unfold groupSepPoppedForSlotAt groupSepPoppedAt groupSepAt ptsToU64
          split
          · dsimp only; rw [hg_ma]
            refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
              (by sep_frame) (ptsTo_disjoint_full (by simp) (by simp))
          · dsimp only; rw [hg_ma]
            refine Entails.trans (Q := ptsTo m .full (leBytes64 v) ∗ ptsTo m .full (leBytes64 g.prevMeta))
              (by sep_frame) (ptsTo_disjoint_full (by simp) (by simp))
        exact Entails.trans (Q := ptsToU64 m .full v ∗ groupSepPoppedForSlotAt vg g)
          (by sep_frame) (Entails.trans hdisj (false_elim _))
      · have hg0_rest : g0 ∈ st.groups.take pPos ++ st.groups.drop (pPos + 1) := by
          rw [List.mem_append]
          by_cases hlt : i < pPos
          · left
            have : i < (st.groups.take pPos).length := by simp [List.length_take]; omega
            rw [← hi_get, ← List.getElem_take (h := this)]
            exact List.getElem_mem this
          · right
            have : i - (pPos + 1) < (st.groups.drop (pPos + 1)).length := by simp [List.length_drop]; omega
            have hidx : pPos + 1 + (i - (pPos + 1)) = i := by omega
            have hget_d : (st.groups.drop (pPos + 1))[i - (pPos + 1)]'this = g0 := by
              rw [List.getElem_drop]; simpa [hidx] using hi_get
            rw [← hget_d]
            exact List.getElem_mem this
        have hmem_rest : m ∈ (st.groups.take pPos ++ st.groups.drop (pPos + 1)).map Pure.GroupDesc.metaAddr :=
          List.mem_map.mpr ⟨g0, hg0_rest, hg0_ma⟩
        have hnot := sepList_groupSep_not_mem_metaAddr (vg := vg)
          (st.groups.take pPos ++ st.groups.drop (pPos + 1)) m v
        rw [sepList_append] at hnot
        refine Entails.trans (Q := ptsToU64 m .full v ∗
            (sepList (groupSepAt vg) (st.groups.take pPos) ∗ sepList (groupSepAt vg) (st.groups.drop (pPos + 1))))
          (by sep_frame) (Entails.trans hnot (pure_elim fun h => False.elim (h hmem_rest)))
    · exact pure_intro hmem

theorem CarvedMetaOk.of_metaMono {st2 st3 : Pure.MallocngState} {m : BitVec 64}
    (hcm : CarvedMetaOk st2 m) (hmono : AllocSlotMetaMono st2 st3)
    (hinv3 : Pure.MallocngStateInv st3) (hpos : 0 < st3.groups.length)
    (hnf : m ∉ st3.freeMetaRing) (hfr : m ∉ st3.groups.map Pure.GroupDesc.metaAddr) :
    CarvedMetaOk st3 m := by
  obtain ⟨ma, hma, k, hk, hm_eq⟩ := hcm.carved
  obtain ⟨ma', hma', hbase, hcarved_le⟩ := hmono ma hma
  exact ⟨inv_initDone_eq_one_of_groups_pos hinv3 hpos, hcm.nz, hcm.align8, hcm.min_addr,
    hcm.va_bound, ⟨ma', hma', k, Nat.lt_of_lt_of_le hk hcarved_le, by rw [hbase]; exact hm_eq⟩, hnf, hfr⟩

/-! ## 2. Bitfield, Free/Nested Slot Spatial, & `activeHeadMetaAddr` Helpers -/

private theorem pow2_mono_nb (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

theorem getLsbD_ofNat_false_of_lt {w x i : Nat} (hx : x < 2 ^ i) :
    (BitVec.ofNat w x).getLsbD i = false := by
  rw [BitVec.getLsbD_ofNat]
  by_cases hi : i < w
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_lt_two_pow hx]
  · simp [hi]

theorem sbfmSxtw64_ofNat_lt2p31 {n : Nat} (hn : n < 2 ^ 31) :
    (BitVec.ofNat 64 n &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.ofNat 64 n).getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 n := by
  rw [getLsbD_ofNat_false_of_lt hn]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zero_and, BitVec.or_zero]
  apply BitVec.eq_of_toNat_eq; change (n % 2 ^ 64 &&& 4294967295) = n % 2 ^ 64
  rw [Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]

theorem packMetaFlags_lo8_and1f {lastIdx sc mapPages : Nat} {freeable : Bool} (hlast : lastIdx < 32) :
    (BitVec.zeroExtend 64
      (BitVec.truncate 8 (Pure.packMetaFlags lastIdx freeable sc mapPages))) &&& 0x1f#64 =
      BitVec.ofNat 64 lastIdx := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hlast]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth,
    hi, decide_true, Bool.true_and]
  by_cases hi5 : i < 5
  · have h31 : (0x1f#64 : BitVec 64).getLsbD i = true := by revert hi5; decide +revert
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable <;> (revert hi5; decide +revert)
    simp only [hi, show i < 8 by omega, h31, hfr, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      show i < 6 by omega, show i < 12 by omega, decide_true, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.and_true, Bool.or_false]
  · have h31 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (by decide : 31 < 2 ^ 5) (pow2_mono_nb 5 i (by omega)))
    have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx < 2 ^ 5 by omega) (pow2_mono_nb 5 i (by omega)))
    simp only [h31, hli, Bool.and_false]

theorem packMetaFlags_and_hi52_zero {lastIdx sc : Nat} {freeable : Bool} :
    (Pure.packMetaFlags lastIdx freeable sc 0) &&& 0xfffffffffffff000#64 = 0#64 := by
  unfold Pure.packMetaFlags; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases hi12 : i < 12
  · have hmask : (0xfffffffffffff000#64 : BitVec 64).getLsbD i = false := by revert hi12; decide +revert
    simp [hmask]
  · have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_nb 5 i (by omega)))
    have hsc6 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show sc % 64 < 2 ^ 6 by omega) (pow2_mono_nb 6 (i - 6) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD i = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 12) (pow2_mono_nb 12 i (by omega)))
    simp [hi12, show ¬(i < 6) by omega, hli, hfr, hsc6]

theorem packMetaFlags_lo16_ubfx6 {lastIdx sc mapPages : Nat} {freeable : Bool} (hsc : sc < 64) :
    ((BitVec.zeroExtend 64
      (BitVec.truncate 16 (Pure.packMetaFlags lastIdx freeable sc mapPages))) >>> 6) &&& 0x3f#64 =
      BitVec.ofNat 64 sc := by
  unfold Pure.packMetaFlags; rw [Nat.mod_eq_of_lt hsc]; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_setWidth]
  by_cases hi6 : i < 6
  · have h63 : (0x3f#64 : BitVec 64).getLsbD i = true := by revert hi6; decide +revert
    have hli := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show lastIdx % 32 < 2 ^ 5 by omega) (pow2_mono_nb 5 (6 + i) (by omega)))
    have hfr : (if freeable then (0x20#64 : BitVec 64) else 0#64).getLsbD (6 + i) = false := by
      cases freeable; · simp
      · simp only [↓reduceIte]; exact getLsbD_ofNat_false_of_lt (Nat.lt_of_lt_of_le (by decide : 32 < 2 ^ 6) (pow2_mono_nb 6 (6 + i) (by omega)))
    simp only [show 6 + i < 64 by omega, show 6 + i < 16 by omega, h63, hli, hfr, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, show ¬(6 + i < 6) by omega, show 6 + i < 12 by omega, show 6 + i - 6 = i by omega,
      decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
      Bool.and_true, Bool.false_or, Bool.or_false]
  · have h63 := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (by decide : 63 < 2 ^ 6) (pow2_mono_nb 6 i (by omega)))
    have hsc_hi := getLsbD_ofNat_false_of_lt (w := 64) (Nat.lt_of_lt_of_le (show sc < 2 ^ 6 by omega) (pow2_mono_nb 6 i (by omega)))
    simp only [h63, hsc_hi, Bool.and_false]

/-! ## 3. Nested `size_to_class(prod + 12)` Stepper (`0x664 .. 0x6e4`) & Canary Frame -/

structure NestedSizeToClassFrame (rb0 rb_in rb : MachineRegs) : Prop where
  simd : AllocSlotSimd rb0 rb
  x19_eq : rb.x19 = rb_in.x19
  x20_eq : rb.x20 = rb_in.x20
  x21_eq : rb.x21 = rb_in.x21
  x22_eq : rb.x22 = rb_in.x22
  x23_eq : rb.x23 = rb_in.x23
  x24_eq : rb.x24 = rb_in.x24
  x26_eq : rb.x26 = rb_in.x26
  x27_eq : rb.x27 = rb_in.x27
  x28_eq : rb.x28 = rb_in.x28

private theorem reaches_bind_regs_nb {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post := h rb rfl

private theorem sw32_64_nb (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by ext i hi; simp
private theorem sw32_or_nb (a b : BitVec 64) : BitVec.setWidth 32 (a ||| b) = BitVec.setWidth 32 a ||| BitVec.setWidth 32 b := by ext i hi; simp
private theorem sw32_and_nb (a b : BitVec 64) : BitVec.setWidth 32 (a &&& b) = BitVec.setWidth 32 a &&& BitVec.setWidth 32 b := by ext i hi; simp
private theorem sw32_not_nb (a : BitVec 64) : BitVec.setWidth 32 (~~~a) = ~~~BitVec.setWidth 32 a := by ext i hi; simp
private theorem sw32_shr64_nb (x : BitVec 32) (s : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x >>> s) = x >>> s := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 32 < 2 ^ 64)),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt)]

private theorem debruijn_const32_eq_nb :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64) &&& 0xffffffff0000ffff#64 ||| 124452864#64) =
      0x076be629#32 := by
  have htr_a : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 58921#64)) = 58921#32 := by apply BitVec.eq_of_toNat_eq; simp
  have htr_m : BitVec.setWidth 32 0xffffffff0000ffff#64 = 65535#32 := by apply BitVec.eq_of_toNat_eq; simp
  have htr_b : BitVec.setWidth 32 124452864#64 = 124452864#32 := by apply BitVec.eq_of_toNat_eq; simp
  rw [sw32_or_nb, sw32_and_nb, htr_a, htr_m, htr_b]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_eq_decide_div_mod_eq]
  exact (by decide : ∀ k : Fin 32,
    ((decide (58921 / 2 ^ k.val % 2 = 1) && decide (65535 / 2 ^ k.val % 2 = 1)) || decide (124452864 / 2 ^ k.val % 2 = 1)) =
    decide (0x076be629 / 2 ^ k.val % 2 = 1)) ⟨i, hi⟩

private theorem sxtw32_lsl1_ofNat_nb {n : Nat} (hn : n < 48) :
    ((BitVec.ofNat 64 n).truncate 32).signExtend 64 <<< 1 = BitVec.ofNat 64 (2 * n) := by
  have htr : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
  have hse : (BitVec.ofNat 32 n).signExtend 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
    have hmsb : (BitVec.ofNat 32 n).msb = false := by
      rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp [Nat.mod_eq_of_lt (by omega : n < 2 ^ 32)]; omega
    simp [hmsb, Nat.mod_eq_of_lt (by omega : n < 2 ^ 32), Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  rw [htr, hse]; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : 2 * n < 2 ^ 64)]; omega

private theorem smear_orr_shr16_id {u : Nat} (hu : u ≤ 128) :
    let sm := Pure.sizeClassBitSmear (BitVec.ofNat 32 u)
    (sm ||| (sm >>> 16)) = sm := by
  refine (fun (uf : Fin 129) (heq : uf.val = u) => ?_) ⟨u, by omega⟩ rfl
  rw [← heq]; clear heq; revert uf; decide

private theorem step_nested_sizeToClass_674 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb : MachineRegs}
    {preq q idx : Nat} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hq_hi : q ≤ 127)
    (hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx)
    (hf : NestedSizeToClassFrame rb0 rb_in rb)
    (hx1 : rb.x1 = BitVec.ofNat 64 preq) (hx25 : rb.x25 = BitVec.ofNat 64 q)
    (hx26 : rb.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId))
    (hcont : ∀ rb1 : MachineRegs, NestedSizeToClassFrame rb0 rb_in rb1 →
      rb1.x1 = BitVec.ofNat 64 preq → rb1.x0 = BitVec.ofNat 64 (q + 1) →
      rb1.x3 = pl.atomAddr malloc_size_classesAtomId →
      rb1.x4 = pl.atomAddr debruijn32_4681AtomId →
      rb1.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId) →
      BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x2) = BitVec.ofNat 64 idx →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x6b4#64) (ctx ∗ regsOwn rb1 ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x674#64) (ctx ∗ regsOwn rb ∗ F) post := by
  let w1 : BitVec 32 := BitVec.ofNat 32 (q + 1)
  let s0 : BitVec 32 := (w1 >>> 2) ||| (w1 >>> 1)
  let s2 : BitVec 32 := s0 ||| (s0 >>> 2)
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx25, hx26]
  sym_steps 9
  refine reaches_bind_regs_nb fun rba hrba => ?_
  have hfa : NestedSizeToClassFrame rb0 rb_in rba := by
    rw [hrba]; exact ⟨⟨hf.simd.sp_eq, hf.simd.d8_eq, hf.simd.d9_eq, hf.simd.d10_eq, hf.simd.d11_eq,
      hf.simd.d12_eq, hf.simd.d13_eq, hf.simd.d14_eq, hf.simd.d15_eq⟩,
      hf.x19_eq, hf.x20_eq, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hx26.symm.trans hf.x26_eq, hf.x27_eq, hf.x28_eq⟩
  have hx1_a : rba.x1 = BitVec.ofNat 64 preq := by rw [hrba]
  have hx0_a : rba.x0 = BitVec.ofNat 64 (q + 1) := by
    rw [hrba]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
  have hx3_a : rba.x3 = pl.atomAddr malloc_size_classesAtomId := by rw [hrba]; exact add_pageOf_lo12Of _
  have hx4_a : rba.x4 = pl.atomAddr debruijn32_4681AtomId := by rw [hrba]; exact add_pageOf_lo12Of _
  have hx2_a : rba.x2 = BitVec.zeroExtend 64 s2 := by
    have hw1 : BitVec.setWidth 32 (BitVec.ofNat 64 q + 1#64) = w1 := by
      apply BitVec.eq_of_toNat_eq; simp [w1, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : q < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q + 1 < 2 ^ 64)]
    rw [hrba]; dsimp only [s2, s0, BitVec.truncate, BitVec.zeroExtend]
    simp only [hw1, sw32_64_nb, sw32_or_nb, sw32_shr64_nb]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rba, hx4_a, hx3_a, hx2_a, hx1_a, hx0_a]
  sym_steps 7
  refine reaches_bind_regs_nb fun rb1 hrb1 => ?_
  have hf1 : NestedSizeToClassFrame rb0 rb_in rb1 := by
    rw [hrb1]; exact ⟨⟨hfa.simd.sp_eq, hfa.simd.d8_eq, hfa.simd.d9_eq, hfa.simd.d10_eq, hfa.simd.d11_eq,
      hfa.simd.d12_eq, hfa.simd.d13_eq, hfa.simd.d14_eq, hfa.simd.d15_eq⟩,
      hfa.x19_eq, hfa.x20_eq, hfa.x21_eq, hfa.x22_eq, hfa.x23_eq, hfa.x24_eq, hfa.x26_eq, hfa.x27_eq, hfa.x28_eq⟩
  have hx2_idx : BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x2) = BitVec.ofNat 64 idx := by
    have hts : BitVec.setWidth 32 rba.x5 = 0x076be629#32 := by rw [hrba]; exact debruijn_const32_eq_nb
    have hsm16 := smear_orr_shr16_id (u := q + 1) (by omega)
    rw [hrb1, ← hidx_eq]
    dsimp only [Pure.sizeClassDebruijnIdx, Pure.sizeClassBitSmearP2, Pure.sizeClassBitSmear,
      w1, s0, s2, BitVec.truncate, BitVec.zeroExtend] at hsm16 hts ⊢
    simp only [hts, show BitVec.setWidth 32 0#64 = 0#32 from rfl, show BitVec.setWidth 32 1#64 = 1#32 from rfl,
      BitVec.zero_add, sw32_64_nb, sw32_or_nb, sw32_and_nb, sw32_not_nb, sw32_shr64_nb, hsm16]
    have hze32 : ∀ u : BitVec 32, BitVec.setWidth 64 u = BitVec.ofNat 64 u.toNat := fun u => by
      have := u.isLt; apply BitVec.eq_of_toNat_eq; simp
    exact hze32 _
  exact hcont rb1 hf1 (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1, hrba]) hx2_idx

private theorem step_nested_sizeToClass_6b4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb_in rb1 : MachineRegs}
    {preq q k base cur : Nat} {bDeb : BitVec 8} {u1 uCur : BitVec 16} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl) (hq_hi : q ≤ 127)
    (hk_eq : bDeb.toNat = k) (hk_lo : 3 ≤ k) (hk_hi : k ≤ 12) (hbase : base = (k - 1) * 4)
    (hcur : cur = if u1.toNat < q + 1 then base + 2 else base)
    (hf1 : NestedSizeToClassFrame rb0 rb_in rb1)
    (hx1_1 : rb1.x1 = BitVec.ofNat 64 preq) (hx0_1 : rb1.x0 = BitVec.ofNat 64 (q + 1))
    (hx3_1 : rb1.x3 = pl.atomAddr malloc_size_classesAtomId)
    (hx4_1 : rb1.x4 = pl.atomAddr debruijn32_4681AtomId)
    (hx26_1 : rb1.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtomId))
    (hcont : ∀ rb' : MachineRegs, NestedSizeToClassFrame rb0 rb_in rb' →
      rb'.x1 = BitVec.ofNat 64 preq →
      rb'.x25 = BitVec.ofNat 64 (if uCur.toNat < q + 1 then cur + 1 else cur) →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x6e4#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x6b4#64)
      (ctx ∗ regsOwn rb1 ∗
        ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.zeroExtend 64 (BitVec.truncate 32 rb1.x2)) .discarded bDeb ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗
        ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) post := by
  let uNeed := q + 1
  have hcur_lt : cur < 48 := by rw [hcur]; split <;> omega
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx26_1, hx4_1, hx3_1, hx1_1, hx0_1]
  sym_steps 6
  refine reaches_bind_regs_nb fun rb2 hrb2 => ?_
  have hf2 : NestedSizeToClassFrame rb0 rb_in rb2 := by
    rw [hrb2]; exact ⟨⟨hf1.simd.sp_eq, hf1.simd.d8_eq, hf1.simd.d9_eq, hf1.simd.d10_eq, hf1.simd.d11_eq,
      hf1.simd.d12_eq, hf1.simd.d13_eq, hf1.simd.d14_eq, hf1.simd.d15_eq⟩,
      hf1.x19_eq, hf1.x20_eq, hf1.x21_eq, hf1.x22_eq, hf1.x23_eq, hf1.x24_eq, hx26_1.symm.trans hf1.x26_eq, hf1.x27_eq, hf1.x28_eq⟩
  have hb8_32 : (BitVec.setWidth 32 bDeb).toNat = k := by simp [hk_eq, Nat.mod_eq_of_lt (by omega : k < 2 ^ 32)]
  have hx25_base : rb2.x25 = BitVec.ofNat 64 base := by
    rw [hrb2, hbase]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  have hx5_b1 : rb2.x5 = BitVec.ofNat 64 (base + 1) := by
    rw [hrb2, hbase]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  have hx4_b2 : rb2.x4 = BitVec.ofNat 64 (base + 2) := by
    rw [hrb2, hbase]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_sub, hb8_32]; omega
  rw [← sxtw32_lsl1_ofNat_nb (show base + 1 < 48 by omega)]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb2, hx5_b1, hx4_b2, hx25_base,
    show rb2.x3 = pl.atomAddr malloc_size_classesAtomId by rw [hrb2],
    show rb2.x2 = pl.atomAddr malloc_size_classesAtomId by rw [hrb2],
    show rb2.x1 = BitVec.ofNat 64 preq by rw [hrb2], show rb2.x0 = BitVec.ofNat 64 uNeed by rw [hrb2]]
  sym_steps 3
  refine reaches_bind_regs_nb fun rb3 hrb3 => ?_
  have hf3 : NestedSizeToClassFrame rb0 rb_in rb3 := by
    rw [hrb3]; exact ⟨⟨hf2.simd.sp_eq, hf2.simd.d8_eq, hf2.simd.d9_eq, hf2.simd.d10_eq, hf2.simd.d11_eq,
      hf2.simd.d12_eq, hf2.simd.d13_eq, hf2.simd.d14_eq, hf2.simd.d15_eq⟩,
      hf2.x19_eq, hf2.x20_eq, hf2.x21_eq, hf2.x22_eq, hf2.x23_eq, hf2.x24_eq, hf2.x26_eq, hf2.x27_eq, hf2.x28_eq⟩
  have hhi_eq : (u1.zeroExtend 64 < BitVec.ofNat 64 uNeed) ↔ u1.toNat < uNeed := by
    rw [BitVec.lt_def]
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans u1.isLt (by decide : 2 ^ 16 < 2 ^ 64)), Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
  have hx25_cur : rb3.x25 = BitVec.ofNat 64 cur := by
    rw [hrb3, hcur]; by_cases hc : u1.toNat < q + 1
    · simp only [hc, decide_eq_true (hhi_eq.mpr hc), ↓reduceIte]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base + 2 < 2 ^ 64)]
    · simp only [hc, decide_eq_false (fun h => hc (hhi_eq.mp h)), Bool.false_eq_true, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : base < 2 ^ 32), Nat.mod_eq_of_lt (by omega : base < 2 ^ 64)]
  rw [← sxtw32_lsl1_ofNat_nb hcur_lt]
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb3, hx25_cur,
    show rb3.x2 = pl.atomAddr malloc_size_classesAtomId by rw [hrb3],
    show rb3.x1 = BitVec.ofNat 64 preq by rw [hrb3], show rb3.x0 = BitVec.ofNat 64 uNeed by rw [hrb3]]
  sym_steps 3
  refine reaches_bind_regs_nb fun rb4 hrb4 => ?_
  have hf4 : NestedSizeToClassFrame rb0 rb_in rb4 := by
    rw [hrb4]; exact ⟨⟨hf3.simd.sp_eq, hf3.simd.d8_eq, hf3.simd.d9_eq, hf3.simd.d10_eq, hf3.simd.d11_eq,
      hf3.simd.d12_eq, hf3.simd.d13_eq, hf3.simd.d14_eq, hf3.simd.d15_eq⟩,
      hf3.x19_eq, hf3.x20_eq, hf3.x21_eq, hf3.x22_eq, hf3.x23_eq, hf3.x24_eq, hf3.x26_eq, hf3.x27_eq, hf3.x28_eq⟩
  have hls_cur : (BitVec.ofNat 64 uNeed ≤ uCur.zeroExtend 64) ↔ uNeed ≤ uCur.toNat := by
    rw [BitVec.le_def]
    simp [BitVec.zeroExtend, Nat.mod_eq_of_lt (Nat.lt_trans uCur.isLt (by decide : 2 ^ 16 < 2 ^ 64)), Nat.mod_eq_of_lt (by omega : uNeed < 2 ^ 64)]
  have hx25_out : rb4.x25 = BitVec.ofNat 64 (if uCur.toNat < q + 1 then cur + 1 else cur) := by
    rw [hrb4]; by_cases hc : uCur.toNat < q + 1
    · simp only [hc, decide_eq_false (fun h => Nat.not_le_of_lt hc (hls_cur.mp h)), Bool.false_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cur + 1 < 2 ^ 64)]
    · simp only [hc, decide_eq_true (hls_cur.mpr (by omega)), ↓reduceIte]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : cur < 2 ^ 32), Nat.mod_eq_of_lt (by omega : cur < 2 ^ 64)]
  exact Reaches.mono_pre (by sep_frame) (hcont rb4 hf4 (by rw [hrb4]) hx25_out)

/-- Steps `alloc_slot+0x664 .. 0x6e4`, computing `x1 = prod + 12` (`preq`) and
    `x25 = Pure.sizeToClass (prod + 12)` (`pSc`). -/
theorem step_nested_sizeToClass_664_to_6e4 {onExit : ProcessOutcome → Prop}
    {ctx F : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {rb0 rb : MachineRegs} {sc cnt : Nat}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl)
    (hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl)
    (hsctab : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl)
    (hsimd : AllocSlotSimd rb0 rb) (_hsc : sc < 48) (_hcnt2 : 2 ≤ cnt) (_hcnt31 : cnt ≤ 31)
    (hfit : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hx0 : rb.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc))
    (hx26 : rb.x26 = Arm64.Obj.pageOf (pl.atomAddr malloc_size_classesAtom.id))
    (hcont : ∀ rb' : MachineRegs,
      let preq := cnt * Pure.sizeClassStride sc + 12
      let pSc := Pure.sizeToClass preq
      NestedSizeToClassFrame rb0 rb rb' → rb'.x1 = BitVec.ofNat 64 preq → rb'.x25 = BitVec.ofNat 64 pSc →
      Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x6e4#64) (ctx ∗ regsOwn rb' ∗ F) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x664#64) (ctx ∗ regsOwn rb ∗ F) post := by
  let prod := cnt * Pure.sizeClassStride sc
  let q := cnt * Pure.sizeClassUnits sc
  let preq := prod + 12
  have hprod_eq : prod = 16 * q := by dsimp only [prod, q, Pure.sizeClassStride, Pure.UNIT]; ac_rfl
  have hq_hi : q ≤ 127 := by omega
  have hpreq_q : (preq + 3) / 16 = q := by omega
  have hpSc_eq : Pure.sizeToClass preq = Pure.sizeToClassFromQ q := by unfold Pure.sizeToClass; rw [hpreq_q]
  have hlsr_q : BitVec.ofNat 64 prod >>> 4 = BitVec.ofNat 64 q := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64), Nat.mod_eq_of_lt (by omega : q < 2 ^ 64)]; omega
  have hadd_preq : BitVec.ofNat 64 prod + 12#64 = BitVec.ofNat 64 preq := by
    apply BitVec.eq_of_toNat_eq
    simp [preq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64), Nat.mod_eq_of_lt (by omega : prod + 12 < 2 ^ 64)]
  have _hubfm : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0]
  sym_steps 3
  have hls_iff : (BitVec.ofNat 64 prod ≤ 0x90#64) ↔ q ≤ 9 := by
    rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : prod < 2 ^ 64)]; omega
  sym_branch hbr
  · have hq9 : q ≤ 9 := hls_iff.mp (by simpa using hbr)
    have hsc_q : Pure.sizeToClass preq = q := by rw [hpSc_eq]; unfold Pure.sizeToClassFromQ; simp [hq9]
    refine reaches_bind_regs_nb fun rb1 hrb1 => ?_
    have hf1 : NestedSizeToClassFrame rb0 rb rb1 := by
      rw [hrb1]; exact ⟨⟨hsimd.sp_eq, hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
        hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact hcont rb1 hf1 (by rw [hrb1]; exact hadd_preq) (by rw [hrb1, hsc_q]; exact hlsr_q)
  · have hq_gt9 : 9 < q := Classical.byContradiction fun hle =>
      (by simpa using hbr : ¬(BitVec.ofNat 64 prod ≤ 0x90#64)) (hls_iff.mpr (by omega))
    obtain ⟨hidx_lt, hk_lo, hk_hi, hb3_lt, _, _⟩ := Pure.sizeToClassFromQ_large_bounds hq_gt9 (by omega)
    generalize hidx_eq : Pure.sizeClassDebruijnIdx (BitVec.ofNat 32 (q + 1)) = idx at hidx_lt hk_lo hk_hi hb3_lt
    generalize hbDeb_eq : Pure.debruijn32Bytes.getD idx 0#8 = bDeb at hk_lo hk_hi hb3_lt
    generalize hk_eq : bDeb.toNat = k at hk_lo hk_hi hb3_lt
    generalize hbase_eq : (k - 1) * 4 = base at hb3_lt
    generalize hcur_raw : (if Pure.sizeClassUnits (base + 1) < q + 1 then base + 2 else base) = cur
    have hcur_lt48 : cur < 48 := by rw [← hcur_raw]; split <;> omega
    generalize hu1_eq : BitVec.ofNat 16 (Pure.sizeClassUnits (base + 1)) = u1
    generalize huCur_eq : BitVec.ofNat 16 (Pure.sizeClassUnits cur) = uCur
    have hu1_tn : u1.toNat = Pure.sizeClassUnits (base + 1) := by
      have := Pure.sizeClassUnits_le (show base + 1 < 48 by omega)
      rw [← hu1_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits (base + 1) < 65536)]
    have huCur_tn : uCur.toNat = Pure.sizeClassUnits cur := by
      have := Pure.sizeClassUnits_le hcur_lt48
      rw [← huCur_eq]; simp [Nat.mod_eq_of_lt (by omega : Pure.sizeClassUnits cur < 65536)]
    have hsc_eq : Pure.sizeToClass preq = if uCur.toNat < q + 1 then cur + 1 else cur := by
      rw [hpSc_eq]; unfold Pure.sizeToClassFromQ; simp only [show ¬(q ≤ 9) by omega, ↓reduceIte]
      rw [hidx_eq, hbDeb_eq, hk_eq, hbase_eq, hcur_raw, huCur_tn]
    have hdeb_id : debruijn32_4681Atom.id = debruijn32_4681AtomId := rfl
    have hmsc_id : malloc_size_classesAtom.id = malloc_size_classesAtomId := rfl
    have hro0 : ctx ⊢ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb := by
      rw [← hdeb_id, ← hbDeb_eq]; exact Entails.trans hdeb (roData_debruijn4681_u8 hidx_lt)
    have hro1 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 := by
      rw [← hmsc_id, ← hu1_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 (by omega))
    have hro2 : ctx ⊢ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur := by
      rw [← hmsc_id, ← huCur_eq]; exact Entails.trans hsctab (roData_sizeClass_u16 hcur_lt48)
    refine reaches_bind_regs_nb fun rb1 hrb1 => ?_
    have hf1 : NestedSizeToClassFrame rb0 rb rb1 := by
      rw [hrb1]; exact ⟨⟨hsimd.sp_eq, hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq, hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗ F) (Entails.trans (sepConj_mono_left _ hro0) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ F) (Entails.trans (sepConj_mono_left _ hro1) (Entails.of_eq (by ac_rfl))) ?_)
    refine Reaches.dupl_pers (Reaches.mono_pre (P' := ctx ∗ regsOwn rb1 ∗ ptsToU8 (pl.atomAddr debruijn32_4681AtomId + BitVec.ofNat 64 idx) .discarded bDeb ∗ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * (base + 1))) .discarded u1 ∗ ptsToU16 (pl.atomAddr malloc_size_classesAtomId + BitVec.ofNat 64 (2 * cur)) .discarded uCur ∗ F) (Entails.trans (sepConj_mono_left _ hro2) (Entails.of_eq (by ac_rfl))) ?_)
    exact step_nested_sizeToClass_674 hcode hq_hi hidx_eq hf1
      (by rw [hrb1]; exact hadd_preq) (by rw [hrb1]; exact hlsr_q) (by rw [hrb1, ← hmsc_id]; exact hx26)
      fun rb2 hf2 hx1_2 hx0_2 hx3_2 hx4_2 hx26_2 hx2_idx => by
        rw [← hx2_idx]
        exact step_nested_sizeToClass_6b4 hcode hq_hi hk_eq hk_lo hk_hi hbase_eq.symm
          (by rw [← hcur_raw, hu1_tn]) hf2 hx1_2 hx0_2 hx3_2 hx4_2 hx26_2
          fun rb' hf' hx1' hx25' => hcont rb' hf' hx1' (by rw [hx25', ← hsc_eq])

structure CanaryLoopFrame (rb0 rb_in rb : MachineRegs) : Prop where
  simd : AllocSlotSimd rb0 rb
  x0_eq : rb.x0 = rb_in.x0
  x19_eq : rb.x19 = rb_in.x19
  x20_eq : rb.x20 = rb_in.x20
  x21_eq : rb.x21 = rb_in.x21
  x22_eq : rb.x22 = rb_in.x22
  x23_eq : rb.x23 = rb_in.x23
  x28_eq : rb.x28 = rb_in.x28

theorem bv64_add_ofNat_nb (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem freeNone_slotSep_eq (g : Pure.GroupDesc) (i : Nat) :
    let cur := g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride)
    (ptsTo cur .full [0#8] ∗ ptsToUninit (cur + 1#64) 3 ∗
      ptsToUninit (cur + 4#64) (g.stride - 4)) = slotSep g (.free none, i) := by
  dsimp only [slotSep, Pure.GroupDesc.slotAddr]
  have h1 : (g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride)) - 4#64 =
      g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) := by
    rw [show 16 + i * g.stride = (12 + i * g.stride) + 4 by omega, ← bv64_add_ofNat_nb]
    change (g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + 4#64) - 4#64 = _; rw [BitVec.add_sub_cancel]
  have h2 : (g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride)) - 3#64 =
      (g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride)) + 1#64 := by
    rw [← h1]; simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have h3 : g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + 4#64 =
      g.groupAddr + BitVec.ofNat 64 (16 + i * g.stride) := by
    change g.groupAddr + BitVec.ofNat 64 (12 + i * g.stride) + BitVec.ofNat 64 4 = _
    rw [bv64_add_ofNat_nb]; congr 2; omega
  rw [h1, h2, h3]

/-! ## 4. Empty-Ring Entry Relation & `fastSmall` Parent Precondition -/

/-- State relation between `alloc_slot` entry `st0` and empty-ring cut-point `st1` (`0x280`). -/
def AllocSlotEmptyRingRel (st0 st1 : Pure.MallocngState) : Prop :=
  AllocSlotPreActRel st0 st1 ∧
  st1.usageByClass = st0.usageByClass ∧
  ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
    (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
    (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask

theorem AllocSlotEmptyRingRel_refl (st : Pure.MallocngState) :
    AllocSlotEmptyRingRel st st :=
  ⟨AllocSlotPreActRel_refl st, rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩

private theorem dequeueGroupMap_same_core (gid0 : Nat) (restAddrs : List (BitVec 64))
    (rest : List Nat) (g : Pure.GroupDesc) :
    let g' := Pure.dequeueGroupMap gid0 restAddrs rest g
    g'.groupId = g.groupId ∧ g'.sc = g.sc ∧ g'.lastIdx = g.lastIdx ∧
    g'.mapPages = g.mapPages ∧ g'.stride = g.stride ∧ g'.slots = g.slots ∧
    g'.availMask = g.availMask ∧ g'.freedMask = g.freedMask := by
  unfold Pure.dequeueGroupMap
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · cases rest.idxOf? g.groupId <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AllocSlotEmptyRingRel_dequeueEmptyHead {st0 : Pure.MallocngState}
    {sc g0Pos : Nat} {rest0 : List Nat}
    (hinv0 : Pure.MallocngStateInv st0) (hsc : sc < 48)
    (hg0Pos : g0Pos < st0.groups.length)
    (hring0 : st0.activeRings[sc]? = some ((st0.groups[g0Pos]'hg0Pos).groupId :: rest0))
    (hav0 : (st0.groups[g0Pos]'hg0Pos).availMask = 0#32)
    (hfm0 : (st0.groups[g0Pos]'hg0Pos).freedMask = 0#32) :
    AllocSlotEmptyRingRel st0
      (Pure.dequeueEmptyHeadState st0 sc (st0.groups[g0Pos]'hg0Pos).groupId rest0) := by
  have hg0_empty : ∀ g ∈ st0.groups,
      g.groupId = (st0.groups[g0Pos]'hg0Pos).groupId → g.availMask = 0#32 ∧ g.freedMask = 0#32 := by
    intro g hg hgid
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
    have hj_eq : j = g0Pos :=
      Pure.nodup_map_getElem_eq (inv_groups_nodup hinv0).1 hj hg0Pos hgid
    subst hj_eq; exact ⟨hav0, hfm0⟩
  refine ⟨⟨fun k hp =>
      (Pure.PoolStructInvWithInFlight_dequeueEmptyHead hinv0 hp hsc hring0 hg0_empty).1,
      by simp [Pure.dequeueEmptyHeadState], ?_, rfl, rfl, rfl⟩, rfl, ?_⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨e1, e2, e3, e4, e5, e6, _, _⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e1, e2, e3, e4, e5, e6⟩
  · intro i h1 h0
    simp only [Pure.dequeueEmptyHeadState, List.getElem_map]
    obtain ⟨_, _, _, _, _, _, e7, e8⟩ := dequeueGroupMap_same_core _ _ _ (st0.groups[i]'h0)
    exact ⟨e7, e8⟩

theorem allocSlot_nested_parent_mode_pre {fastSmall : Bool}
    {sc req cnt physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    (hsc : sc < 48) (hcnt2 : 2 ≤ cnt) (_hcnt31 : cnt ≤ 31)
    (hfit2048 : cnt * Pure.sizeClassStride sc + 16 ≤ 2048)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hinv0 : Pure.MallocngStateInv st0) (hinv2 : Pure.MallocngStateInv st2)
    (hrel1 : AllocSlotEmptyRingRel st0 st1)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2)
    (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget) :
    let preq := cnt * Pure.sizeClassStride sc + 12
    let pSc := Pure.sizeToClass preq
    (sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ sc < pSc ∧ pSc ≤ 23) ∧
    (fastSmall = true →
      Pure.isSwissSmallChainSc sc = true ∧
      Pure.isSwissSmallChainSc pSc = true ∧
      Pure.sizeClassStride pSc + 16 ≤ Arm64.pageAlignUp (preq + 20)) ∧
    (if fastSmall then AllocSlotFastSmallPre pSc preq st2 physBudget2 slotsBudget2
      else Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧ Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2) := by
  intro preq pSc
  obtain ⟨hsc19, hsc_ne16, hsc_ne18, _, _, hsc_lt_p, hpSc23, hsw_step⟩ :=
    nested_branch_sc_bounds hsc hrcnt hfit2048
  change sc < pSc at hsc_lt_p
  change pSc ≤ 23 at hpSc23
  change Pure.isSwissSmallChainSc sc = true → Pure.isSwissSmallChainSc pSc = true at hsw_step
  obtain ⟨_, _, hdepth_lt⟩ := Pure.allocSlotMaxDepth_rec hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
  change Pure.allocSlotMaxDepth pSc < Pure.allocSlotMaxDepth sc at hdepth_lt
  have hpg_eq : Arm64.pageAlignUp (preq + 20) = 4096 := by
    unfold Arm64.pageAlignUp Arm64.PAGE_SIZE; dsimp only [preq]; omega
  have hp_str_le : Pure.sizeClassStride pSc + 16 ≤ 4096 :=
    (by decide : ∀ s : Fin 24, Pure.sizeClassStride s.val + 16 ≤ 4096) ⟨pSc, by omega⟩
  refine ⟨⟨hsc19, hsc_ne16, hsc_ne18, hsc_lt_p, hpSc23⟩, ?_⟩
  cases fastSmall
  · change Pure.allocSlotPhysNeed sc req ≤ physBudget ∧
      Pure.allocSlotSlotsNeed sc ≤ slotsBudget at hmode_pre
    obtain ⟨hphys_rec, hslots_rec⟩ :=
      Pure.allocSlotPhysNeed_rec (req := req) hsc hcnt2 (by omega : cnt ≤ 32) hfit2048
    change Pure.allocSlotPhysNeed pSc preq + 4096 ≤ Pure.allocSlotPhysNeed sc req at hphys_rec
    change Pure.allocSlotSlotsNeed pSc + 2 ≤ Pure.allocSlotSlotsNeed sc at hslots_rec
    refine ⟨Bool.noConfusion, ?_⟩
    change Pure.allocSlotPhysNeed pSc preq ≤ physBudget2 ∧ Pure.allocSlotSlotsNeed pSc ≤ slotsBudget2
    exact ⟨by omega, by omega⟩
  · simp only [↓reduceIte, AllocSlotFastSmallPre] at hmode_pre ⊢
    rcases hmode_pre with ⟨h0_usg, h0_meta, h39 | ⟨hsw_or_32, _, hsb2⟩ | ⟨gPos0, hg0, rest0, hring0_ne, hmask0_ne⟩⟩
    · omega
    · rcases hsw_or_32 with ⟨hsw_sc, hpb_imp⟩ | ⟨h32_36, _⟩
      · rcases hstep2 with ⟨_, hfm2_len, hpb2_eq, hsb2_eq⟩ | ⟨hf, _⟩
        · have hall0_sc : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
            intro g0 hg0 hg0_sc
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = sc := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_sc]
            obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at hav2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hfm2
            exact ⟨hav2, hfm2⟩
          have hpb8k : 8192 ≤ physBudget := by
            have h := hpb_imp hall0_sc
            simp only [show sc ≤ 23 by omega, ↓reduceIte] at h
            exact h
          refine ⟨fun _ => ⟨hsw_sc, hsw_step hsw_sc, by omega⟩, ?_, ?_, ?_⟩
          · intro c hc hall2
            rw [ham2.2.2.2.2.1, hrel1.2.1]
            refine h0_usg c hc fun g0 hg0 hg0_c => ?_
            obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
            have hi1 : i < st1.groups.length := hrel1.1.2.1.symm ▸ hi0
            have hi2 : i < st2.groups.length := ham2.2.2.1.symm ▸ hi1
            have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [ham2.2.2.1]
            have hc2 : (st2.groups[i]'hi2).sc = c := by rw [h21, (hrel1.1.2.2.1 i hi1 hi0).2.1, hg0_c]
            obtain ⟨ha2, hf2⟩ := hall2 _ (List.getElem_mem hi2) hc2
            rw [h21, (hrel1.2.2 i hi1 hi0).1] at ha2; rw [h21, (hrel1.2.2 i hi1 hi0).2] at hf2
            exact ⟨ha2, hf2⟩
          · have h1_meta := hrel1.1.2.2.2.2.1; omega
          · exact Or.inr (Or.inl ⟨Or.inl ⟨hsw_step hsw_sc, fun _ => by simp only [hpSc23, ↓reduceIte]; omega⟩,
              by omega, by omega⟩)
        · nomatch hf
      · omega
    · have hg0_sc : (st0.groups[gPos0]'hg0).sc = sc :=
        group_sc_of_mem_activeRing hinv0 hg0 hring0_ne (List.Mem.head _)
      have hg1 : gPos0 < st1.groups.length := hrel1.1.2.1.symm ▸ hg0
      have hg2 : gPos0 < st2.groups.length := ham2.2.2.1.symm ▸ hg1
      have hg2_eq1 : st2.groups[gPos0]'hg2 = st1.groups[gPos0]'hg1 := by simp [ham2.2.2.1]
      have hg2_sc : (st2.groups[gPos0]'hg2).sc = sc := by
        rw [hg2_eq1, (hrel1.1.2.2.1 gPos0 hg1 hg0).2.1, hg0_sc]
      obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hg2) hg2_sc
      rw [hg2_eq1, (hrel1.2.2 gPos0 hg1 hg0).1] at hav2
      rw [hg2_eq1, (hrel1.2.2 gPos0 hg1 hg0).2] at hfm2
      rw [hav2, hfm2] at hmask0_ne; simp at hmask0_ne

end VerifiedLibraries.Mallocng

end
