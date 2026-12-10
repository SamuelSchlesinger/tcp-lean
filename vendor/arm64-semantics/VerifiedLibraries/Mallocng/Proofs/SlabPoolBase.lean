/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Free
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolTransitions
public import VerifiedLibraries.Mallocng.Proofs.Pure.SlabPoolLiveTransitions
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure

/-!
# Separation-Logic `.gib2` Slab Pool & Live Pool Predicates (`SlabPoolBase`)

Defines the `SlabPoolBounds`-parametric separation-logic heap and block ownership predicates over
`.gib2` `VerifiedLibraries.Mallocng`:
1. `SlabBlockKind`, `SlabPoolBudget`, `CompactSlabPoolBudget`, `SlabPoolBoundsOk`, and custom
   allocator `AbiSpec` combinators (`mallocCustomSpec`, `freeCustomSpec`, `reallocCustomSpec`,
   `slabCallocCustomSpec`),
2. `SlabPoolBlock γ ptr req` (`1 ≤ req ≤ Pure.MAX_MALLOC_REQ` + `MallocngBlock γ ptr req`) and
   `SlabGib2IfacePred` (single-slot `.gib2` `≤ 2 GiB` handoff predicate),
3. `SlabPoolCore` / `SlabPool` & `SlabBlock` (8-counter `.perm` / `.struct` / `.temp` pool with
   `γTemp` ghost table),
4. `CompactSlabPoolCore` / `CompactSlabPool` (baseline-absorbing 5-counter pool),
5. `LiveSlabPoolCore` / `LiveSlabPool` (zero-`γTemp` `(liveBytes, liveBlocks)` pool whose block
   token is `SlabPoolBlock γ`),
6. VA-limit, live-slot `allocId` uniqueness, open-pool `malloc` / `bupd` helpers, and `.bss`
   initial ghost allocation.

Zero `RustStd` imports.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Budget Aliases, `CompactSlabPoolBudget`, `SlabPoolBoundsOk`, & Custom Specs -/

/-- Allocation lifetime role in an amortized `.gib2` `SlabPool` (`.perm`, `.struct`, `.temp`). -/
abbrev SlabBlockKind := Pure.PureBlockKind

/-- Detailed 8-counter amortized slab-pool budget. -/
abbrev SlabPoolBudget := Pure.PurePoolBudget

/-- Compact 5-counter pool budget tracking cumulative `.perm` / `.struct` counts, live `sc = 63`
    `mmap` capacity/count, and live `.temp` block count. -/
structure CompactSlabPoolBudget where
  permCount      : Nat
  structCount    : Nat
  mmapPhysCapSum : Nat
  mmapCount      : Nat
  tempUsed       : Nat
  deriving DecidableEq, Repr

namespace CompactSlabPoolBudget

@[expose] def init : CompactSlabPoolBudget :=
  { permCount := 0, structCount := 0, mmapPhysCapSum := 0, mmapCount := 0, tempUsed := 0 }

@[expose] def recordPerm (b : CompactSlabPoolBudget) (req : Nat) : CompactSlabPoolBudget :=
  { b with
    permCount := b.permCount + 1
    mmapPhysCapSum := b.mmapPhysCapSum + Pure.pureMmapPhysCap req
    mmapCount := b.mmapCount + Pure.pureMmapCountCost req }

@[expose] def recordStruct (b : CompactSlabPoolBudget) (req : Nat) : CompactSlabPoolBudget :=
  { b with
    structCount := b.structCount + 1
    mmapPhysCapSum := b.mmapPhysCapSum + Pure.pureMmapPhysCap req
    mmapCount := b.mmapCount + Pure.pureMmapCountCost req }

@[expose] def recordTemp (b : CompactSlabPoolBudget) (req : Nat) : CompactSlabPoolBudget :=
  { b with
    mmapPhysCapSum := b.mmapPhysCapSum + Pure.pureMmapPhysCap req
    mmapCount := b.mmapCount + Pure.pureMmapCountCost req
    tempUsed := b.tempUsed + 1 }

@[expose] def recordFree (b : CompactSlabPoolBudget) (k : SlabBlockKind) (req : Nat) :
    CompactSlabPoolBudget :=
  { b with
    mmapPhysCapSum := b.mmapPhysCapSum - Pure.pureMmapPhysCap req
    mmapCount := b.mmapCount - Pure.pureMmapCountCost req
    tempUsed := b.tempUsed - (if k == .temp then 1 else 0) }

@[expose] def recordAlloc (b : CompactSlabPoolBudget) (k : SlabBlockKind) (req : Nat) :
    CompactSlabPoolBudget :=
  match k with
  | .perm => b.recordPerm req
  | .struct => b.recordStruct req
  | .temp => b.recordTemp req

@[simp] theorem recordTemp_free_cancel (b : CompactSlabPoolBudget) (req : Nat) :
    (b.recordTemp req).recordFree .temp req = b := by
  cases b
  simp only [recordTemp, recordFree, beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]

end CompactSlabPoolBudget

/-- Minimum `SlabPoolBounds` supply sufficient for both `.gib2` allocation regimes
    (`req ≤ 256 MiB` / `200 MiB`) and a `64 MiB` / `64`-slot post-phase handoff. -/
@[expose] def SlabPoolBoundsOk (cfg : Pure.SlabPoolBounds) : Prop :=
  1304000000 ≤ cfg.physInit ∧ 109000 ≤ cfg.slotsInit

theorem default_slabPoolBoundsOk : SlabPoolBoundsOk Pure.DEFAULT_SLAB_BOUNDS := by
  unfold SlabPoolBoundsOk Pure.DEFAULT_SLAB_BOUNDS; decide

theorem groupsSubPreserved_to_pure {gs' gs : List Pure.GroupDesc}
    (h : GroupsSubPreserved gs' gs) :
    Pure.PureGroupsSubPreserved gs' gs := by
  intro g' hg'
  obtain ⟨g, hg, h1, h2, h3, h4, h5, h6, h7, _⟩ := h g' hg'
  exact ⟨g, hg, h1, h2, h3, h4, h5, h7, h6⟩

theorem pureMaxSlottedWeight_le_mul (req : Nat) :
    Pure.pureMaxSlottedWeight req ≤ 524271 * Pure.pureSlottedCountCost req := by
  by_cases hc : req = 0 ∨ Pure.MMAP_THRESHOLD ≤ req
  · have hn : ¬ (1 ≤ req ∧ req < Pure.MMAP_THRESHOLD) := by omega
    unfold Pure.pureMaxSlottedWeight Pure.pureSlottedCountCost
    simp [hc, hn]
  · have hy : 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD := by omega
    unfold Pure.pureSlottedCountCost
    simp only [hy, and_self, ↓reduceIte, Nat.mul_one]
    exact Pure.pureMaxSlottedWeight_le_bound req

theorem pureMaxSlottedStride_le_mul (req : Nat) :
    Pure.pureMaxSlottedStride req ≤ 131056 * Pure.pureSlottedCountCost req := by
  by_cases hc : req = 0 ∨ Pure.MMAP_THRESHOLD ≤ req
  · have hn : ¬ (1 ≤ req ∧ req < Pure.MMAP_THRESHOLD) := by omega
    unfold Pure.pureMaxSlottedStride Pure.pureSlottedCountCost
    simp [hc, hn]
  · have hy : 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD := by omega
    unfold Pure.pureSlottedCountCost
    simp only [hy, and_self, ↓reduceIte, Nat.mul_one]
    exact Pure.pureMaxSlottedStride_le_bound req

private theorem reallocCost_le_of_le (req lim : Nat) (hreq : req ≤ lim) (hlim : 1081344 ≤ lim) :
    Pure.mallocPhysCost req ≤ Pure.reallocPhysCost req ∧
    Pure.mallocSlotsCost req ≤ Pure.reallocSlotsCost req ∧
    Pure.reallocPhysCost req ≤ Arm64.Process.pageAlignUp (lim + 20) + 16384 ∧
    Pure.reallocSlotsCost req ≤ 36 := by
  have hpg_mono : Arm64.Process.pageAlignUp (req + 20) ≤ Arm64.Process.pageAlignUp (lim + 20) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpg_ge : req + 20 ≤ Arm64.Process.pageAlignUp (req + 20) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hpg_lim : lim + 20 ≤ Arm64.Process.pageAlignUp (lim + 20) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  unfold Pure.reallocPhysCost Pure.reallocSlotsCost Pure.mallocPhysCost Pure.mallocSlotsCost
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · simp only [hlt, ↓reduceIte]
    have hmin_le : Nat.min 1081344 (131072 + 48 * req) ≤ 1081344 := Nat.min_le_left _ _
    exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [hlt, ↓reduceIte]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- Parametric pre-call `.gib2` headroom for any `cfg : Pure.SlabPoolBounds` satisfying
    `SlabPoolBoundsOk cfg`. -/
theorem slabPoolStateInv_pre_call_headroom_of_cfg {cfg : Pure.SlabPoolBounds}
    {b : SlabPoolBudget} {tempTable : Nat → Option (List (BitVec 8))}
    {st : Pure.MallocngState} {pa pe sa se : Nat}
    (hcfg : SlabPoolBoundsOk cfg)
    (h : Pure.SlabPoolStateInv cfg b tempTable st pa pe sa se) :
    (∀ req,
      ((req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120) ∨
       (req ≤ Pure.SLAB_REGIME2_MAX_REQ ∧ b.mmapPhysCapSum ≤ 570000000 ∧ b.mmapCount ≤ 240)) →
        req ≤ 2 ^ 30 ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
        Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES ∧
        Pure.mallocPhysCost req ≤ Pure.reallocPhysCost req ∧
        Pure.mallocSlotsCost req ≤ Pure.reallocSlotsCost req ∧
        Pure.reallocPhysCost req ≤ pa + pe ∧ Pure.reallocSlotsCost req ≤ sa + se) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < Pure.GIB2_SLOT_BYTES) := by
  obtain ⟨hp_part, hs_part⟩ := Pure.heapUsed_partition_of_inv h.state_inv
  have hs_part' : Pure.heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * Pure.slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length := hs_part
  have ⟨hsl_phys, hsl_map, _⟩ := h.slabBounds
  have ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  obtain ⟨hcfg_p, hcfg_s⟩ := hcfg
  refine ⟨fun req hreg => ?_, fun hav0 => Pure.metaAllocShift_le_17_of_avail0 h.state_inv
    (by unfold Pure.DEFAULT_SLAB_PHYS_BUDGET; omega) hav0⟩
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  rcases hreg with ⟨hr, hc, hcnt⟩ | ⟨hr, hc, hcnt⟩
  · have hr256 : req ≤ 268435456 := by unfold Pure.SLAB_REGIME1_MAX_REQ at hr; exact hr
    have hslot : Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES := by
      unfold Pure.mmapAllocPageBytes Pure.GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
    obtain ⟨m1, m2, hrc_p, hrc_s⟩ := reallocCost_le_of_le req 268435456 hr256 (by decide)
    have hpg : Arm64.Process.pageAlignUp (268435456 + 20) = 268439552 := by decide
    rw [hpg] at hrc_p
    exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩
  · have hr200 : req ≤ 209715200 := by unfold Pure.SLAB_REGIME2_MAX_REQ at hr; exact hr
    have hslot : Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES := by
      unfold Pure.mmapAllocPageBytes Pure.GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
    obtain ⟨m1, m2, hrc_p, hrc_s⟩ := reallocCost_le_of_le req 209715200 hr200 (by decide)
    have hpg : Arm64.Process.pageAlignUp (209715200 + 20) = 209719296 := by decide
    rw [hpg] at hrc_p
    exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩

/-- Parametric pre-call `.gib2` headroom for `LiveSlabPoolStateInv cfg` under `SlabPoolBoundsOk cfg`. -/
theorem liveSlabPoolStateInv_pre_call_headroom_of_cfg {cfg : Pure.SlabPoolBounds}
    {bb bk lb lk : Nat} {st : Pure.MallocngState} {pa pe sa se : Nat}
    (hcfg : SlabPoolBoundsOk cfg)
    (h : Pure.LiveSlabPoolStateInv cfg bb bk lb lk st pa pe sa se) :
    (∀ req, req ≤ Pure.SLAB_REGIME2_MAX_REQ →
      req ≤ 2 ^ 30 ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES ∧
      Pure.mallocPhysCost req ≤ Pure.reallocPhysCost req ∧
      Pure.mallocSlotsCost req ≤ Pure.reallocSlotsCost req ∧
      Pure.reallocPhysCost req ≤ pa + pe ∧ Pure.reallocSlotsCost req ≤ sa + se) ∧
    (st.availMetaAreas = 0 →
      st.metaAllocShift ≤ 17 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) ≤ 2 ^ 30 ∧
      4096 * 2 ^ (st.metaAllocShift + 1) < Pure.GIB2_SLOT_BYTES) := by
  obtain ⟨hp_part, hs_part⟩ := Pure.heapUsed_partition_of_inv h.state_inv
  have hs_part' : Pure.heapSlotsUsed st = 2 * st.metaAreas.length +
      2 * Pure.slottedMappedGroupCount st +
      2 * (st.groups.filter (fun g => g.sc == Pure.MMAP_SC)).length := hs_part
  have ⟨hsl_phys, hsl_map, _⟩ := h.slabBounds
  have ⟨hm_phys, hm_cnt⟩ := h.mmap63_bounds
  have hma := h.meta_areas_le
  have hpc := h.phys_conserved
  have hsc := h.slots_conserved
  obtain ⟨hcfg_p, hcfg_s⟩ := hcfg
  refine ⟨fun req hr => ?_, fun hav0 => Pure.metaAllocShift_le_17_of_avail0 h.state_inv
    (by unfold Pure.DEFAULT_SLAB_PHYS_BUDGET; omega) hav0⟩
  have hr200 : req ≤ 209715200 := by unfold Pure.SLAB_REGIME2_MAX_REQ at hr; exact hr
  have hmax : Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hslot : Pure.mmapAllocPageBytes req 4080 ≤ Pure.GIB2_SLOT_BYTES := by
    unfold Pure.mmapAllocPageBytes Pure.GIB2_SLOT_BYTES Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
  obtain ⟨m1, m2, hrc_p, hrc_s⟩ := reallocCost_le_of_le req 209715200 hr200 (by decide)
  have hpg : Arm64.Process.pageAlignUp (209715200 + 20) = 209719296 := by decide
  rw [hpg] at hrc_p
  exact ⟨by omega, by omega, hslot, m1, m2, by omega, by omega⟩

/-- Custom AAPCS64 `malloc(req)` contract parameterized by arbitrary `heapPre` and `heapPost`. -/
@[expose] def mallocCustomSpec (stackNeed : Nat)
    (heapPre : Nat → SepProp) (heapPost : Nat → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => heapPre rb.x0.toNat
  post := fun rb rb' => heapPost rb.x0.toNat rb'.x0

#derive_abi_frames mallocCustomSpec

/-- Custom AAPCS64 `free(ptr)` contract parameterized by arbitrary `heapPre` and `heapPost`. -/
@[expose] def freeCustomSpec (stackNeed : Nat)
    (heapPre : BitVec 64 → SepProp) (heapPost : BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => heapPre rb.x0
  post := fun rb _ => heapPost rb.x0

#derive_abi_frames freeCustomSpec

/-- Custom AAPCS64 `realloc(ptr, newReq)` contract parameterized by arbitrary `heapPre` and `heapPost`. -/
@[expose] def reallocCustomSpec (stackNeed : Nat)
    (heapPre : BitVec 64 → Nat → SepProp)
    (heapPost : BitVec 64 → Nat → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => heapPre rb.x0 rb.x1.toNat
  post := fun rb rb' => heapPost rb.x0 rb.x1.toNat rb'.x0

#derive_abi_frames reallocCustomSpec

/-- Custom AAPCS64 `calloc(nmemb, sz)` contract parameterized by arbitrary `heapPre` and `heapPost`. -/
@[expose] def slabCallocCustomSpec (stackNeed : Nat)
    (heapPre : Nat → Nat → SepProp)
    (heapPost : Nat → Nat → BitVec 64 → SepProp) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => heapPre rb.x0.toNat rb.x1.toNat
  post := fun rb rb' => heapPost rb.x0.toNat rb.x1.toNat rb'.x0

#derive_abi_frames slabCallocCustomSpec

/-- Canonical block token shared across `mkSlabPoolMallocngIface` and `LiveSlabPool`. -/
@[expose] def SlabPoolBlock (γ : GName) (ptr : BitVec 64) (req : Nat) : SepProp :=
  ⌜1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗ MallocngBlock γ ptr req

theorem slabPoolBlock_nonnull_bounds (γ : GName) (ptr : BitVec 64) (req : Nat) :
    SlabPoolBlock γ ptr req ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      SlabPoolBlock γ ptr req := by
  unfold SlabPoolBlock MallocngBlock
  refine pure_sepConj_elim_left fun ⟨h1, hmax⟩ => ?_
  refine sepExists_elim fun allocId => sepExists_elim fun info => ?_
  refine pure_sepConj_elim_left fun ⟨hnz, hal, h64, hp, hr⟩ => ?_
  refine pure_sepConj_intro_left ⟨hnz, hal, h1, hmax, h64⟩ ?_
  refine pure_sepConj_intro_left ⟨h1, hmax⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ allocId)
  refine Entails.trans ?_ (sepExists_intro _ info)
  exact pure_sepConj_intro_left ⟨hnz, hal, h64, hp, hr⟩ Entails.rfl

/-- Single-slot `.gib2` total physical ceiling (`≤ 2 GiB = VaGranularity.gib2.slotBytes`),
    definitionally identical (`rfl`) to `Gib2IfacePred` in `VerifiedLibraries.Mallocng`. -/
@[expose] def SlabGib2IfacePred : HeapStatePred :=
  fun st pa pe _ _ =>
    4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pa + pe ≤
      VaGranularity.gib2.slotBytes

theorem slabGib2IfacePred_shiftMono : SlabGib2IfacePred.ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp _ h => by dsimp only [SlabGib2IfacePred] at h ⊢; omega

/-! ## 2. `SlabPoolStatePred`, `SlabPoolCore`, `SlabPool`, & `SlabBlock` -/

@[expose] def SlabPoolStatePred (cfg : Pure.SlabPoolBounds) (b : SlabPoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) : HeapStatePred :=
  fun st physAvail physExtra slotsAvail slotsExtra =>
    Pure.SlabPoolStateInv cfg b tempTable st
      physAvail physExtra slotsAvail slotsExtra

/-- @[inv_witness SlabPoolStatePred reachable]
    Initial `.bss` `MallocngState.empty` satisfies `SlabPoolStatePred cfg PurePoolBudget.init`. -/
theorem SlabPoolStatePred_init (cfg : Pure.SlabPoolBounds) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physAvail + physExtra)
    (hslots : cfg.slotsInit ≤ slotsAvail + slotsExtra) :
    SlabPoolStatePred cfg Pure.PurePoolBudget.init (fun _ => none) (.empty brk0)
      physAvail physExtra slotsAvail slotsExtra :=
  Pure.SlabPoolStateInv_init cfg hmin hlim hphys hslots

theorem SlabPoolStatePred_shiftMono (cfg : Pure.SlabPoolBounds) (b : SlabPoolBudget)
    (tempTable : Nat → Option (List (BitVec 8))) :
    (SlabPoolStatePred cfg b tempTable).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp hs h =>
    Pure.SlabPoolStateInv.shiftMono cfg b tempTable _ _ _ _ _ _ _ hp hs h

@[expose] def SlabPoolCore (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) : SepProp :=
  ∃ₛ tempTable : Nat → Option (List (BitVec 8)),
    ghostNatMapAuth γTemp tempTable ∗
    MallocngHeapCorePAt .gib2 (SlabPoolStatePred cfg b tempTable) γ pl 0 0

@[expose] def SlabPool (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) : SepProp :=
  ErrnoOwn ∗ SlabPoolCore cfg γ γTemp pl b

@[simp] theorem SlabPool_eq_errno_sep (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPool cfg γ γTemp pl b = (ErrnoOwn ∗ SlabPoolCore cfg γ γTemp pl b) := rfl

theorem SlabPool_eq_exists_heap (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPool cfg γ γTemp pl b =
      ∃ₛ tempTable : Nat → Option (List (BitVec 8)),
        ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg b tempTable) γ pl 0 0 := by
  unfold SlabPool SlabPoolCore
  rw [sepExists_sepConj_right]
  refine sepExists_congr fun tempTable => ?_
  rw [MallocngHeapPAt_eq_errno_sep]
  sep_perm

@[expose] def SlabBlock (γ γTemp : GName) (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) :
    SepProp :=
  ⌜req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
  match k with
  | .perm | .struct => MallocngBlock γ ptr req
  | .temp =>
      ∃ₛ allocId : Nat,
        MallocngBlockWithId γ allocId ptr req ∗
        ghostNatMapFrag γTemp allocId .full [1#8]

@[simp] theorem SlabBlock_perm (γ γTemp : GName) (ptr : BitVec 64) (req : Nat) :
    SlabBlock γ γTemp .perm ptr req =
      (⌜req ≤ Pure.MAX_MALLOC_REQ⌝ ∗ MallocngBlock γ ptr req) := rfl

@[simp] theorem SlabBlock_struct (γ γTemp : GName) (ptr : BitVec 64) (req : Nat) :
    SlabBlock γ γTemp .struct ptr req =
      (⌜req ≤ Pure.MAX_MALLOC_REQ⌝ ∗ MallocngBlock γ ptr req) := rfl

@[simp] theorem SlabBlock_temp (γ γTemp : GName) (ptr : BitVec 64) (req : Nat) :
    SlabBlock γ γTemp .temp ptr req =
      (⌜req ≤ Pure.MAX_MALLOC_REQ⌝ ∗
        ∃ₛ allocId : Nat,
          MallocngBlockWithId γ allocId ptr req ∗
          ghostNatMapFrag γTemp allocId .full [1#8]) := rfl

theorem slabBlock_nonnull_bounds (γ γTemp : GName) (k : SlabBlockKind)
    (ptr : BitVec 64) (req : Nat) :
    SlabBlock γ γTemp k ptr req ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
        req ≤ Pure.MAX_MALLOC_REQ ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
      SlabBlock γ γTemp k ptr req := by
  unfold SlabBlock
  refine pure_sepConj_elim_left fun hreq => ?_
  cases k with
  | perm | struct =>
    dsimp only []
    unfold MallocngBlock
    refine sepExists_elim fun allocId => sepExists_elim fun info => ?_
    refine pure_sepConj_elim_left fun ⟨hnz, hal, h64, hp, hr⟩ => ?_
    refine pure_sepConj_intro_left ⟨hnz, hal, hreq, h64⟩ ?_
    refine pure_sepConj_intro_left hreq ?_
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    refine Entails.trans ?_ (sepExists_intro _ info)
    exact pure_sepConj_intro_left ⟨hnz, hal, h64, hp, hr⟩ Entails.rfl
  | temp =>
    dsimp only []
    refine sepExists_elim fun allocId => ?_
    unfold MallocngBlockWithId
    rw [sepExists_sepConj_left]
    refine sepExists_elim fun info => ?_
    rw [sepConj_assoc]
    refine pure_sepConj_elim_left fun ⟨hnz, hal, h64, hp, hr⟩ => ?_
    refine pure_sepConj_intro_left ⟨hnz, hal, hreq, h64⟩ ?_
    refine pure_sepConj_intro_left hreq ?_
    refine Entails.trans ?_ (sepExists_intro _ allocId)
    rw [sepExists_sepConj_left]
    refine Entails.trans ?_ (sepExists_intro _ info)
    rw [sepConj_assoc]
    exact pure_sepConj_intro_left ⟨hnz, hal, h64, hp, hr⟩ Entails.rfl

theorem slabBlock_to_m_block (γ γTemp : GName) (k : SlabBlockKind) (ptr : BitVec 64) (req : Nat) :
    SlabBlock γ γTemp k ptr req ⊢ MallocngBlock γ ptr req := by
  unfold SlabBlock
  refine pure_sepConj_elim_left fun _ => ?_
  cases k with
  | perm | struct => exact Entails.rfl
  | temp =>
    dsimp only []
    refine sepExists_elim fun allocId => ?_
    exact Entails.trans (sepConj_elim_left _ _) MallocngBlockWithId_to_block

theorem slabBlock_to_slabPoolBlock {γ γTemp : GName} {k : SlabBlockKind}
    {ptr : BitVec 64} {req : Nat} (h1 : 1 ≤ req) :
    SlabBlock γ γTemp k ptr req ⊢ SlabPoolBlock γ ptr req := by
  unfold SlabPoolBlock
  refine Entails.trans (slabBlock_nonnull_bounds γ γTemp k ptr req) ?_
  exact pure_sepConj_elim_left fun ⟨_, _, hmax, _⟩ =>
    pure_sepConj_intro_left ⟨h1, hmax⟩ (slabBlock_to_m_block γ γTemp k ptr req)

/-- Parametric handoff from `SlabPoolCore cfg` to single-slot `.gib2` `SlabGib2IfacePred`
    (definitionally `Gib2IfacePred`), framing away excess physical headroom so total heap +
    available physical memory fits inside `VaGranularity.gib2.slotBytes` (`2 GiB`). -/
theorem slabPoolCore_to_m_heapCoreP_of_cfg {cfg : Pure.SlabPoolBounds}
    (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget) (physNeed slotsNeed : Nat)
    (hphys_fit : 1204011200 + physNeed ≤ cfg.physInit)
    (hphys_slot : 1204011200 + physNeed ≤ VaGranularity.gib2.slotBytes)
    (hslots_fit : 108890 + slotsNeed ≤ cfg.slotsInit) :
    SlabPoolCore cfg γ γTemp pl b ⊢
      MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physNeed slotsNeed := by
  unfold SlabPoolCore
  refine sepExists_elim fun tempTable => ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, _hcap, hP⟩ => ?_
  obtain ⟨_, _, pe2, se2, hpe_eq, hse_eq⟩ := hP.final_rebudget_of_cfg hphys_fit hslots_fit
  obtain ⟨hp_part, _⟩ := Pure.heapUsed_partition_of_inv hP.state_inv
  have ⟨hsl_phys, _, _⟩ := hP.slabBounds
  have ⟨hm_phys, _⟩ := hP.mmap63_bounds
  have ⟨_, _, _, hb_cap, _⟩ := hP.budget_bounds
  have hma := hP.meta_areas_le
  unfold Pure.heapPhysUsed at hp_part
  have hsb : VaGranularity.gib2.slotBytes = 2147483648 := rfl
  have hmax : maxHeapPhysInit .gib2 = 120 * 2 ^ 30 := rfl
  have hcap0 :
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physNeed + 0 ≤ maxHeapPhysInit .gib2 := by omega
  have hP_out : SlabGib2IfacePred st physNeed 0 slotsNeed se2 := by
    dsimp only [SlabGib2IfacePred]; omega
  rw [Nat.zero_add] at hpe_eq hse_eq
  simp only [Nat.zero_add]
  rw [← hpe_eq, ← hse_eq, physMem_add]
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, hcap0, hP_out⟩ ?_
  rw [Nat.add_zero]
  sep_frame

/-- Standard `64 MiB` / `64`-slot handoff from `SlabPoolCore cfg` to `SlabGib2IfacePred`
    (definitionally `Gib2IfacePred`). -/
theorem slabPoolCore_to_m_heapCoreP_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPoolCore cfg γ γTemp pl b ⊢
      MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl (64 * 2 ^ 20) 64 := by
  obtain ⟨hp, hs⟩ := hcfg
  exact slabPoolCore_to_m_heapCoreP_of_cfg γ γTemp pl b (64 * 2 ^ 20) 64
    (by omega) (by decide) (by omega)

/-- Standard `64 MiB` / `64`-slot handoff from `SlabPoolCore cfg` to unpredicated
    `MallocngHeapCoreAt .gib2`. -/
theorem slabPoolCore_to_m_heapCore_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget) :
    SlabPoolCore cfg γ γTemp pl b ⊢ MallocngHeapCoreAt .gib2 γ pl (64 * 2 ^ 20) 64 :=
  Entails.trans (slabPoolCore_to_m_heapCoreP_final hcfg γ γTemp pl b)
    MallocngHeapCorePAt_to_core

/-! ## 3. `CompactSlabPool` (Baseline-Absorbing 5-Counter Pool) -/

@[expose] def CompactSlabBudgetWitness (baseStruct baseMmapPhys baseMmapCount : Nat)
    (cb : CompactSlabPoolBudget) (b : SlabPoolBudget) : Prop :=
  baseStruct ≤ 42 ∧
  baseMmapPhys ≤ 260000000 ∧
  baseMmapCount ≤ 106 ∧
  b.permSlottedCount ≤ cb.permCount ∧
  b.permSlottedStride ≤ 131056 * cb.permCount ∧
  b.permSlottedWeight ≤ 524271 * cb.permCount ∧
  b.structSlottedCount ≤ baseStruct + cb.structCount ∧
  b.structSlottedWeight ≤ 524271 * (baseStruct + cb.structCount) ∧
  b.mmapPhysCapSum ≤ baseMmapPhys + cb.mmapPhysCapSum ∧
  b.mmapCount ≤ baseMmapCount + cb.mmapCount ∧
  b.tempUsed = cb.tempUsed

@[expose] def CompactSlabPoolCore (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (cb : CompactSlabPoolBudget) : SepProp :=
  ∃ₛ (baseStruct baseMmapPhys baseMmapCount : Nat) (b : SlabPoolBudget),
    ⌜CompactSlabBudgetWitness baseStruct baseMmapPhys baseMmapCount cb b⌝ ∗
    SlabPoolCore cfg γ γTemp pl b

@[expose] def CompactSlabPool (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (cb : CompactSlabPoolBudget) : SepProp :=
  ErrnoOwn ∗ CompactSlabPoolCore cfg γ γTemp pl cb

theorem CompactSlabPool_eq_exists (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (cb : CompactSlabPoolBudget) :
    CompactSlabPool cfg γ γTemp pl cb =
      ∃ₛ (baseStruct baseMmapPhys baseMmapCount : Nat) (b : SlabPoolBudget),
        ⌜CompactSlabBudgetWitness baseStruct baseMmapPhys baseMmapCount cb b⌝ ∗
        SlabPool cfg γ γTemp pl b := by
  unfold CompactSlabPool CompactSlabPoolCore SlabPool
  simp only [sepExists_sepConj_right]
  refine sepExists_congr fun _ => sepExists_congr fun _ =>
    sepExists_congr fun _ => sepExists_congr fun _ => ?_
  sep_perm

theorem compactSlabPoolCore_to_m_heapCoreP_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ γTemp : GName) (pl : LinkPlacement) (cb : CompactSlabPoolBudget) :
    CompactSlabPoolCore cfg γ γTemp pl cb ⊢
      MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl (64 * 2 ^ 20) 64 := by
  unfold CompactSlabPoolCore
  refine sepExists_elim fun _ => sepExists_elim fun _ =>
    sepExists_elim fun _ => sepExists_elim fun b => ?_
  exact Entails.trans (sepConj_elim_right _ _)
    (slabPoolCore_to_m_heapCoreP_final hcfg γ γTemp pl b)

theorem compactSlabPoolCore_to_m_heapCore_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ γTemp : GName) (pl : LinkPlacement) (cb : CompactSlabPoolBudget) :
    CompactSlabPoolCore cfg γ γTemp pl cb ⊢ MallocngHeapCoreAt .gib2 γ pl (64 * 2 ^ 20) 64 :=
  Entails.trans (compactSlabPoolCore_to_m_heapCoreP_final hcfg γ γTemp pl cb)
    MallocngHeapCorePAt_to_core

/-! ## 4. `LiveSlabPool` (Zero-`γTemp` `(liveBytes, liveBlocks)` Pool) -/

/-- Peak live bytes (`128 MiB`) supported by `LiveSlabPool` (`s.1 + newReq ≤ 256 MiB ≤ 280 MB`
    during `realloc`). -/
@[expose] def LIVE_SLAB_POOL_MAX_BYTES : Nat := 128 * (2 ^ 20)

/-- Peak live blocks (`32`) supported by `LiveSlabPool` (`s.2 + 1 ≤ 33 ≤ 34` during `realloc`). -/
@[expose] def LIVE_SLAB_POOL_MAX_BLOCKS : Nat := 32

@[expose] def LiveSlabPoolStatePred (cfg : Pure.SlabPoolBounds)
    (baseBytes baseBlocks liveBytes liveBlocks : Nat) : HeapStatePred :=
  fun st physAvail physExtra slotsAvail slotsExtra =>
    Pure.LiveSlabPoolStateInv cfg baseBytes baseBlocks liveBytes liveBlocks
      st physAvail physExtra slotsAvail slotsExtra

/-- @[inv_witness LiveSlabPoolStatePred reachable]
    Initial `.bss` `MallocngState.empty` satisfies `LiveSlabPoolStatePred cfg 0 0 0 0`. -/
theorem LiveSlabPoolStatePred_init (cfg : Pure.SlabPoolBounds) {brk0 : BitVec 64}
    {physAvail physExtra slotsAvail slotsExtra : Nat}
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : cfg.physInit ≤ physAvail + physExtra)
    (hslots : cfg.slotsInit ≤ slotsAvail + slotsExtra) :
    LiveSlabPoolStatePred cfg 0 0 0 0 (.empty brk0) physAvail physExtra slotsAvail slotsExtra :=
  Pure.LiveSlabPoolStateInv_init cfg hmin hlim hphys hslots

theorem LiveSlabPoolStatePred_shiftMono (cfg : Pure.SlabPoolBounds) (bb bk lb lk : Nat) :
    (LiveSlabPoolStatePred cfg bb bk lb lk).ShiftMono :=
  HeapStatePred.ShiftMono.mk fun hp hs h =>
    Pure.LiveSlabPoolStateInv.shiftMono cfg bb bk lb lk _ _ _ _ _ _ _ hp hs h

@[expose] def LiveSlabPoolCore (cfg : Pure.SlabPoolBounds) (γ : GName)
    (pl : LinkPlacement) (s : Nat × Nat) : SepProp :=
  ∃ₛ (baseBytes baseBlocks : Nat),
    ⌜baseBytes ≤ 280000000 ∧ baseBlocks ≤ 106 ∧
      s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
    MallocngHeapCorePAt .gib2 (LiveSlabPoolStatePred cfg baseBytes baseBlocks s.1 s.2) γ pl 0 0

@[expose] def LiveSlabPool (cfg : Pure.SlabPoolBounds) (γ : GName)
    (pl : LinkPlacement) (s : Nat × Nat) : SepProp :=
  ErrnoOwn ∗ LiveSlabPoolCore cfg γ pl s

@[simp] theorem LiveSlabPool_eq_errno_sep (cfg : Pure.SlabPoolBounds) (γ : GName)
    (pl : LinkPlacement) (s : Nat × Nat) :
    LiveSlabPool cfg γ pl s = (ErrnoOwn ∗ LiveSlabPoolCore cfg γ pl s) := rfl

theorem LiveSlabPool_eq_exists_heap (cfg : Pure.SlabPoolBounds) (γ : GName)
    (pl : LinkPlacement) (s : Nat × Nat) :
    LiveSlabPool cfg γ pl s =
      ∃ₛ (baseBytes baseBlocks : Nat),
        ⌜baseBytes ≤ 280000000 ∧ baseBlocks ≤ 106 ∧
          s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
        MallocngHeapPAt .gib2 (LiveSlabPoolStatePred cfg baseBytes baseBlocks s.1 s.2) γ pl 0 0 := by
  unfold LiveSlabPool LiveSlabPoolCore
  simp only [sepExists_sepConj_right]
  refine sepExists_congr fun _ => sepExists_congr fun _ => ?_
  rw [MallocngHeapPAt_eq_errno_sep]
  sep_perm

theorem liveSlabPoolCore_of_slabPoolCore {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {b : SlabPoolBudget}
    (htemp0 : b.tempUsed = 0)
    (hperm0 : b.permSlottedCount = 0 ∧ b.permSlottedWeight = 0)
    (hcnt_le : b.structSlottedCount + b.mmapCount ≤ 106)
    (hcap_le : b.mmapPhysCapSum ≤ 260000000) :
    SlabPoolCore cfg γ γTemp pl b ⊢ LiveSlabPoolCore cfg γ pl (0, 0) := by
  unfold SlabPoolCore LiveSlabPoolCore
  refine sepExists_elim fun tempTable => ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap, hP⟩ => ?_
  have hL : LiveSlabPoolStatePred cfg 280000000 (b.structSlottedCount + b.mmapCount) 0 0
      st 0 pe 0 se :=
    Pure.SlabPoolStateInv.toLiveSlabPoolStateInv hP htemp0 hperm0 hcnt_le hcap_le
  refine Entails.trans ?_ (sepExists_intro _ 280000000)
  refine Entails.trans ?_ (sepExists_intro _ (b.structSlottedCount + b.mmapCount))
  refine pure_sepConj_intro_left ⟨Nat.le_refl _, hcnt_le, Nat.zero_le _, Nat.zero_le _⟩ ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hL⟩ Entails.rfl

theorem liveSlabPool_of_slabPool {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {b : SlabPoolBudget}
    (htemp0 : b.tempUsed = 0)
    (hperm0 : b.permSlottedCount = 0 ∧ b.permSlottedWeight = 0)
    (hcnt_le : b.structSlottedCount + b.mmapCount ≤ 106)
    (hcap_le : b.mmapPhysCapSum ≤ 260000000) :
    SlabPool cfg γ γTemp pl b ⊢ LiveSlabPool cfg γ pl (0, 0) :=
  sepConj_mono_right ErrnoOwn (liveSlabPoolCore_of_slabPoolCore htemp0 hperm0 hcnt_le hcap_le)

theorem liveSlabPoolCore_to_m_heapCoreP_of_cfg {cfg : Pure.SlabPoolBounds}
    (γ : GName) (pl : LinkPlacement) (s : Nat × Nat) (physNeed slotsNeed : Nat)
    (hphys_fit : 1094011200 + physNeed ≤ cfg.physInit)
    (hphys_slot : 1094011200 + physNeed ≤ VaGranularity.gib2.slotBytes)
    (hslots_fit : 108680 + slotsNeed ≤ cfg.slotsInit) :
    LiveSlabPoolCore cfg γ pl s ⊢
      MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physNeed slotsNeed := by
  unfold LiveSlabPoolCore
  refine sepExists_elim fun _ => sepExists_elim fun _ => ?_
  refine Entails.trans (sepConj_elim_right _ _) ?_
  unfold MallocngHeapCorePAt
  refine sepExists_elim fun st => sepExists_elim fun pe =>
    sepExists_elim fun se => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, _hcap, hP⟩ => ?_
  obtain ⟨_, _, pe2, se2, hpe_eq, hse_eq⟩ := hP.final_rebudget_of_cfg hphys_fit hslots_fit
  obtain ⟨hp_part, _⟩ := Pure.heapUsed_partition_of_inv hP.state_inv
  have ⟨hsl_phys, _, _⟩ := hP.slabBounds
  have ⟨hm_phys, _⟩ := hP.mmap63_bounds
  have hma := hP.meta_areas_le
  unfold Pure.heapPhysUsed at hp_part
  have hsb : VaGranularity.gib2.slotBytes = 2147483648 := rfl
  have hmax : maxHeapPhysInit .gib2 = 120 * 2 ^ 30 := rfl
  have hcap0 :
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physNeed + 0 ≤ maxHeapPhysInit .gib2 := by omega
  have hP_out : SlabGib2IfacePred st physNeed 0 slotsNeed se2 := by
    dsimp only [SlabGib2IfacePred]; omega
  rw [Nat.zero_add] at hpe_eq hse_eq
  simp only [Nat.zero_add]
  rw [← hpe_eq, ← hse_eq, physMem_add]
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ se2)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  refine pure_sepConj_intro_left ⟨hinv, hcap0, hP_out⟩ ?_
  rw [Nat.add_zero]
  sep_frame

theorem liveSlabPoolCore_to_m_heapCoreP_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ : GName) (pl : LinkPlacement) (s : Nat × Nat) :
    LiveSlabPoolCore cfg γ pl s ⊢
      MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl (64 * 2 ^ 20) 64 := by
  obtain ⟨hp, hs⟩ := hcfg
  exact liveSlabPoolCore_to_m_heapCoreP_of_cfg γ pl s (64 * 2 ^ 20) 64
    (by omega) (by decide) (by omega)

theorem liveSlabPoolCore_to_m_heapCore_final {cfg : Pure.SlabPoolBounds}
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide))
    (γ : GName) (pl : LinkPlacement) (s : Nat × Nat) :
    LiveSlabPoolCore cfg γ pl s ⊢ MallocngHeapCoreAt .gib2 γ pl (64 * 2 ^ 20) 64 :=
  Entails.trans (liveSlabPoolCore_to_m_heapCoreP_final hcfg γ pl s)
    MallocngHeapCorePAt_to_core

/-! ## 5. VA-Limit & Live-Slot Uniqueness Helpers -/

private theorem vaLimit_of_allocTable_lookup {st : Pure.MallocngState}
    {allocId req : Nat} {ptr : BitVec 64} {info : Pure.BlockInfo}
    (hinv : Pure.MallocngStateInv st)
    (hptr_nz : ptr ≠ 0#64) (hptr_64 : ptr.toNat + req ≤ 2 ^ 64)
    (hinfo_ptr : info.ptr = ptr) (hinfo_req : info.reqSize = req)
    (htbl : st.allocTable allocId = some (Pure.encodeBlockInfo info)) :
    ∃ (gPos idx off : Nat) (hgPos : gPos < st.groups.length)
      (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
      (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off ∧
      ptr.toNat + req ≤ USER_VA_LIMIT := by
  have hptr_pos : 0 < ptr.toNat :=
    Nat.pos_of_ne_zero (fun h => hptr_nz (BitVec.eq_of_toNat_eq h))
  have hreq_lt : info.reqSize < 2 ^ 64 := by rw [hinfo_req]; omega
  obtain ⟨gPos, idx, hgPos, hidx, off, _, hsl_raw, hptr_raw, hgw⟩ :=
    Pure.lookupUserAlloc hinv hreq_lt htbl
  rw [hinfo_req] at hsl_raw
  rw [hinfo_ptr] at hptr_raw
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx hsl_raw
  have hidx_le_last : idx + 1 ≤ (st.groups[gPos]'hgPos).lastIdx + 1 := by
    have := hsf.idx_le_act; have := hsf.act_le_last; omega
  have hmul_le :
      (idx + 1) * (st.groups[gPos]'hgPos).stride ≤
        ((st.groups[gPos]'hgPos).lastIdx + 1) * (st.groups[gPos]'hgPos).stride :=
    Nat.mul_le_mul_right (st.groups[gPos]'hgPos).stride hidx_le_last
  have hmul_split :
      (idx + 1) * (st.groups[gPos]'hgPos).stride =
        idx * (st.groups[gPos]'hgPos).stride + (st.groups[gPos]'hgPos).stride :=
    Nat.succ_mul idx (st.groups[gPos]'hgPos).stride
  have hfit := hsf.fit_stride
  have hva_end := hsf.va_end_le
  have hpure_va : Pure.PURE_USER_VA_LIMIT = 2 ^ 48 := rfl
  have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hslot_nat :
      ((st.groups[gPos]'hgPos).slotAddr idx + BitVec.ofNat 64 (16 * off)).toNat =
        (st.groups[gPos]'hgPos).groupAddr.toNat +
          (16 + idx * (st.groups[gPos]'hgPos).stride + 16 * off) := by
    unfold Pure.GroupDesc.slotAddr
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  exact ⟨gPos, idx, off, hgPos, hidx, hsl_raw, by rw [hptr_raw, hslot_nat]; omega⟩

theorem mallocngBlock_heapCorePAt_lookup {vg : VaGranularity} {P : HeapStatePred}
    {γ : GName} {pl : LinkPlacement} {ptr : BitVec 64} {req pa sa : Nat} :
    (MallocngBlock γ ptr req ∗ MallocngHeapCorePAt vg P γ pl pa sa) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT ∧
        ∃ (st : Pure.MallocngState) (pe se gPos idx allocId off : Nat)
          (hgPos : gPos < st.groups.length)
          (hidx : idx < (st.groups[gPos]'hgPos).slots.length),
          P st pa pe sa se ∧
          (st.groups[gPos]'hgPos).slots[idx]'hidx = .userAlloc allocId req off⌝ := by
  unfold MallocngBlock MallocngHeapCorePAt
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun allocId => ?_
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun info => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun st => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun pe => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun se => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun retiredIds => ?_
  refine Entails.trans
    (show _ ⊢
      ⌜ptr ≠ 0#64 ∧ ptr.toNat + req ≤ 2 ^ 64 ∧ info.ptr = ptr ∧ info.reqSize = req ∧
          Pure.MallocngStateInv st ∧ P st pa pe sa se⌝ ∗
        (ghostNatMapAuth γ st.allocTable ∗
          ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)) by
      sep_cancel
      exact ⟨‹_ ∧ _ ∧ _ ∧ _ ∧ _›.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.1, ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.1,
        ‹_ ∧ _ ∧ _ ∧ _ ∧ _›.2.2.2.2, ‹_ ∧ _ ∧ _›.1, ‹_ ∧ _ ∧ _›.2.2⟩)
    (pure_sepConj_elim_left ?_)
  rintro ⟨hptr_nz, hptr_64, hinfo_ptr, hinfo_req, hinv, hP⟩
  refine Entails.trans ghostNatMap_lookup
    (Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun htbl => ?_))
  obtain ⟨gPos, idx, off, hgPos, hidx, hsl, hva⟩ :=
    vaLimit_of_allocTable_lookup hinv hptr_nz hptr_64 hinfo_ptr hinfo_req htbl
  exact pure_intro ⟨hva, st, pe, se, gPos, idx, allocId, off, hgPos, hidx, hP, hsl⟩

theorem mallocngBlock_heapCoreAt_gib2_vaLimit {γ : GName} {pl : LinkPlacement}
    {ptr : BitVec 64} {req pa sa : Nat} :
    (MallocngBlock γ ptr req ∗ MallocngHeapCoreAt .gib2 γ pl pa sa) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝ := by
  rw [← MallocngHeapCorePAt_true_eq]
  exact Entails.trans mallocngBlock_heapCorePAt_lookup
    (pure_elim fun ⟨hva, _⟩ => pure_intro hva)

theorem mallocngBlock_slabPoolCore_live_bounds {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {ptr : BitVec 64} {req : Nat} {b : SlabPoolBudget} :
    (MallocngBlock γ ptr req ∗ SlabPoolCore cfg γ γTemp pl b) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT ∧
        Pure.pureMmapPhysCap req ≤ b.mmapPhysCapSum ∧
        Pure.pureMmapCountCost req ≤ b.mmapCount⌝ := by
  unfold SlabPoolCore
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun tempTable => ?_
  have hdrop :
      (MallocngBlock γ ptr req ∗
        (ghostNatMapAuth γTemp tempTable ∗
          MallocngHeapCorePAt .gib2 (SlabPoolStatePred cfg b tempTable) γ pl 0 0)) ⊢
      (MallocngBlock γ ptr req ∗
        MallocngHeapCorePAt .gib2 (SlabPoolStatePred cfg b tempTable) γ pl 0 0) := by
    sep_cancel
  refine Entails.trans hdrop (Entails.trans mallocngBlock_heapCorePAt_lookup ?_)
  refine pure_elim fun ⟨hva, st, pe, se, gPos, idx, allocId, off, hgPos, hidx, hP, hsl⟩ => ?_
  obtain ⟨hcap, hcnt⟩ := Pure.SlabPoolStateInv_live_block_mmap_le hP hgPos hidx hsl
  exact pure_intro ⟨hva, hcap, hcnt⟩

theorem mallocngBlock_liveSlabPoolCore_vaLimit {cfg : Pure.SlabPoolBounds}
    {γ : GName} {pl : LinkPlacement} {ptr : BitVec 64} {req : Nat} {s : Nat × Nat} :
    (MallocngBlock γ ptr req ∗ LiveSlabPoolCore cfg γ pl s) ⊢
      ⌜ptr.toNat + req ≤ USER_VA_LIMIT⌝ := by
  unfold LiveSlabPoolCore
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bb => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun bk => ?_
  have hdrop :
      (MallocngBlock γ ptr req ∗
        (⌜bb ≤ 280000000 ∧ bk ≤ 106 ∧
          s.1 ≤ LIVE_SLAB_POOL_MAX_BYTES ∧ s.2 ≤ LIVE_SLAB_POOL_MAX_BLOCKS⌝ ∗
          MallocngHeapCorePAt .gib2 (LiveSlabPoolStatePred cfg bb bk s.1 s.2) γ pl 0 0)) ⊢
      (MallocngBlock γ ptr req ∗
        MallocngHeapCorePAt .gib2 (LiveSlabPoolStatePred cfg bb bk s.1 s.2) γ pl 0 0) := by
    sep_cancel
  exact Entails.trans hdrop
    (Entails.trans mallocngBlock_heapCorePAt_lookup (pure_elim fun ⟨hva, _⟩ => pure_intro hva))

private theorem sepList_getElem_entails {α : Type} (f : α → SepProp) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    sepList f xs ⊢ f (xs[i]'hi) := by
  rw [sepList_extract f xs i hi]
  exact sepConj_elim_left _ _

private theorem sepList_two_disjoint {α : Type} (f : α → SepProp) :
    ∀ (xs : List α) (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i ≠ j → sepList f xs ⊢ f (xs[i]'hi) ∗ f (xs[j]'hj)
  | [], _, _, hi, _, _ => False.elim (Nat.not_lt_zero _ hi)
  | _ :: _, 0, 0, _, _, hne => absurd rfl hne
  | x :: xs, 0, j + 1, _, hj, _ =>
      sepConj_mono_right (f x)
        (sepList_getElem_entails f xs j (Nat.lt_of_succ_lt_succ hj))
  | _ :: xs, i + 1, 0, hi, _, _ =>
      Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (sepConj_mono (sepList_getElem_entails f xs i (Nat.lt_of_succ_lt_succ hi)) Entails.rfl)
  | _ :: xs, i + 1, j + 1, hi, hj, hne =>
      Entails.trans (sepConj_elim_right _ _)
        (sepList_two_disjoint f xs i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (fun h => hne (congrArg Nat.succ h)))

private theorem slotSep_userAlloc_ibHeader (g : Pure.GroupDesc)
    (idx allocId req off : Nat) (ptr : BitVec 64)
    (hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    ∃ bs : List (BitVec 8), 0 < bs.length ∧
      (slotSep g (.userAlloc allocId req off, idx) ⊢ ptsTo (ptr - 4#64) .full bs) := by
  let remSlack := (g.stride - 4) - (16 * off + req)
  let offset16 := idx * (g.stride / 16) + off
  refine ⟨Pure.ibHeaderBytes idx remSlack offset16, by simp, ?_⟩
  unfold slotSep activeSlotPrefixSep
  dsimp only [remSlack, offset16]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  cases hoff : (off == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte, ← hptr]
    exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  · have hoff0 : off = 0 := beq_iff_eq.mp hoff
    subst hoff0
    have hptr0 : ptr = g.slotAddr idx := by simpa using hptr
    subst hptr0
    simp
    exact Entails.rfl

private theorem groupSepAt_slots_entails (vg : VaGranularity) (g : Pure.GroupDesc) :
    groupSepAt vg g ⊢ sepList (slotSep g) g.slots.zipIdx := by
  unfold groupSepAt
  dsimp only []
  sep_frame

private theorem groupSepAt_userAlloc_ibHeader (vg : VaGranularity) (g : Pure.GroupDesc)
    (idx allocId req off : Nat) (hidx : idx < g.slots.length)
    (hsl : g.slots[idx]'hidx = .userAlloc allocId req off) (ptr : BitVec 64)
    (hptr : ptr = g.slotAddr idx + BitVec.ofNat 64 (16 * off)) :
    ∃ bs : List (BitVec 8), 0 < bs.length ∧
      (groupSepAt vg g ⊢ ptsTo (ptr - 4#64) .full bs) := by
  obtain ⟨bs, hlen, hbs⟩ := slotSep_userAlloc_ibHeader g idx allocId req off ptr hptr
  refine ⟨bs, hlen, Entails.trans (groupSepAt_slots_entails vg g) ?_⟩
  have hzip : idx < g.slots.zipIdx.length := by simp [hidx]
  have helem : g.slots.zipIdx[idx]'hzip = (.userAlloc allocId req off, idx) := by
    simp [hsl]
  exact Entails.trans (sepList_getElem_entails (slotSep g) g.slots.zipIdx idx hzip)
    (helem ▸ hbs)

/-- Any two `.userAlloc` slot witnesses in `st.groups` resolving to the same `ptr` must share
    the same `(gPos, idx)` and `allocId`, by `ptsTo_disjoint_full` on `ptr - 4#64`. -/
theorem userAlloc_allocId_eq_of_groupsSep {vg : VaGranularity} {st : Pure.MallocngState}
    {ptr : BitVec 64} {gPos₁ idx₁ allocId₁ req₁ off₁ gPos₂ idx₂ allocId₂ req₂ off₂ : Nat}
    (hg₁ : gPos₁ < st.groups.length)
    (hi₁ : idx₁ < (st.groups[gPos₁]'hg₁).slots.length)
    (hsl₁ : (st.groups[gPos₁]'hg₁).slots[idx₁]'hi₁ = .userAlloc allocId₁ req₁ off₁)
    (hp₁ : ptr = (st.groups[gPos₁]'hg₁).slotAddr idx₁ + BitVec.ofNat 64 (16 * off₁))
    (hg₂ : gPos₂ < st.groups.length)
    (hi₂ : idx₂ < (st.groups[gPos₂]'hg₂).slots.length)
    (hsl₂ : (st.groups[gPos₂]'hg₂).slots[idx₂]'hi₂ = .userAlloc allocId₂ req₂ off₂)
    (hp₂ : ptr = (st.groups[gPos₂]'hg₂).slotAddr idx₂ + BitVec.ofNat 64 (16 * off₂)) :
    sepList (groupSepAt vg) st.groups ⊢ ⌜allocId₁ = allocId₂⌝ := by
  by_cases hge : gPos₁ = gPos₂
  · subst hge
    by_cases hie : idx₁ = idx₂
    · subst hie
      have heq : Pure.SlotStatus.userAlloc allocId₁ req₁ off₁ =
          .userAlloc allocId₂ req₂ off₂ := hsl₁.symm.trans hsl₂
      injection heq with haid _ _
      exact pure_intro haid
    · let g := st.groups[gPos₁]'hg₁
      have hz₁ : idx₁ < g.slots.zipIdx.length := by simp [g, hi₁]
      have hz₂ : idx₂ < g.slots.zipIdx.length := by simp [g, hi₂]
      have he₁ : g.slots.zipIdx[idx₁]'hz₁ = (.userAlloc allocId₁ req₁ off₁, idx₁) := by
        simp [g, hsl₁]
      have he₂ : g.slots.zipIdx[idx₂]'hz₂ = (.userAlloc allocId₂ req₂ off₂, idx₂) := by
        simp [g, hsl₂]
      obtain ⟨bs₁, hl₁, hb₁⟩ := slotSep_userAlloc_ibHeader g idx₁ allocId₁ req₁ off₁ ptr hp₁
      obtain ⟨bs₂, hl₂, hb₂⟩ := slotSep_userAlloc_ibHeader g idx₂ allocId₂ req₂ off₂ ptr hp₂
      refine Entails.trans (sepList_getElem_entails (groupSepAt vg) st.groups gPos₁ hg₁) ?_
      refine Entails.trans (groupSepAt_slots_entails vg g) ?_
      refine Entails.trans (sepList_two_disjoint (slotSep g) g.slots.zipIdx idx₁ idx₂ hz₁ hz₂ hie) ?_
      refine Entails.trans (sepConj_mono (he₁ ▸ hb₁) (he₂ ▸ hb₂)) ?_
      exact Entails.trans (ptsTo_disjoint_full hl₁ hl₂) (false_elim _)
  · obtain ⟨bs₁, hl₁, hb₁⟩ :=
      groupSepAt_userAlloc_ibHeader vg (st.groups[gPos₁]'hg₁) idx₁ allocId₁ req₁ off₁ hi₁ hsl₁ ptr hp₁
    obtain ⟨bs₂, hl₂, hb₂⟩ :=
      groupSepAt_userAlloc_ibHeader vg (st.groups[gPos₂]'hg₂) idx₂ allocId₂ req₂ off₂ hi₂ hsl₂ ptr hp₂
    refine Entails.trans (sepList_two_disjoint (groupSepAt vg) st.groups gPos₁ gPos₂ hg₁ hg₂ hge) ?_
    refine Entails.trans (sepConj_mono hb₁ hb₂) ?_
    exact Entails.trans (ptsTo_disjoint_full hl₁ hl₂) (false_elim _)

/-! ## 6. Shared `bupd`, `mallocReqStep`, & `.bss` Initialization Helpers -/

theorem slab_reaches_abi_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {cap : Nat} {Q : MachineRegs → SepProp}
    (h : Reaches onExit entry P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ (|==> Q rb'))) :
    Reaches onExit entry P
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp cap ∗ Q rb') := by
  refine Reaches.bupd_post (Reaches.mono_post (fun _ => ?_) h)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans (sepExists_mono fun _ => ?_) (bupd_sepExists _))
  exact Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l _ _)))
    (Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) (bupd_frame_l _ _))

theorem slab_entails_pure_forall {α : Sort _} {P : SepProp} {β : α → Prop}
    (h : ∀ x : α, P ⊢ ⌜β x⌝) : P ⊢ ⌜∀ x : α, β x⌝ := by
  by_cases hex : ∃ x : α, ¬ β x
  · obtain ⟨x, hnx⟩ := hex
    exact Entails.trans (assert_pure_left (h x))
      (pure_sepConj_elim_left fun hx => False.elim (hnx hx))
  · exact pure_intro fun x => Classical.byContradiction fun hnx => hex ⟨x, hnx⟩

theorem finish_slabPool_malloc_post {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement}
    {b : SlabPoolBudget} {k : SlabBlockKind} {tempTable : Nat → Option (List (BitVec 8))}
    {st stOut : Pure.MallocngState} {retiredIds : List Nat}
    {ptr : BitVec 64} {req allocId pe se physRem slotsRem : Nat}
    (hP : Pure.SlabPoolStateInv cfg b tempTable st 0 pe 0 se)
    (hreq_hi : req ≤ Pure.MAX_MALLOC_REQ)
    (haid_ge : st.nextAllocId ≤ allocId)
    (hinvOut : Pure.MallocngStateInv stOut)
    (hcapOut : 4096 * stOut.metaAreas.length +
      (stOut.groups.map Pure.GroupDesc.physBytes).sum + physRem ≤ maxHeapPhysInit .gib2)
    (hPOut : Pure.SlabPoolStateInv cfg
      (b.recordAlloc k req)
      (Pure.tempTableAlloc tempTable k allocId)
      stOut 0 physRem 0 slotsRem) :
    ((ptsToUninit ptr req ∗
      MallocngBlockWithId γ allocId ptr req ∗
      mmapOpenHeapSepAt .gib2 γ pl stOut retiredIds physRem slotsRem) ∗
      ghostNatMapAuth γTemp tempTable) ⊢
      |==> (ptsToUninit ptr req ∗
        SlabBlock γ γTemp k ptr req ∗
        SlabPool cfg γ γTemp pl (b.recordAlloc k req)) := by
  let tOut := Pure.tempTableAlloc tempTable k allocId
  have hheap : mmapOpenHeapSepAt .gib2 γ pl stOut retiredIds physRem slotsRem ⊢
      MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc k req) tOut) γ pl 0 0 := by
    have hp0 : 0 + physRem = physRem := Nat.zero_add _
    have hs0 : 0 + slotsRem = slotsRem := Nat.zero_add _
    rw [← hp0, ← hs0]
    exact mmapOpenHeapSepAt_to_heapPAt hinvOut (by omega) hPOut
  cases k with
  | perm =>
    have ht_eq : tOut = tempTable := rfl
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _
        (sepConj_mono MallocngBlockWithId_to_block hheap)) Entails.rfl) ?_
    have hblk : MallocngBlock γ ptr req ⊢ SlabBlock γ γTemp .perm ptr req :=
      pure_sepConj_intro_left hreq_hi Entails.rfl
    refine Entails.trans (sepConj_mono (sepConj_mono_right _ (sepConj_mono hblk Entails.rfl)) Entails.rfl) ?_
    rw [ht_eq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit ptr req ∗ SlabBlock γ γTemp .perm ptr req ∗
      (ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .perm req) tempTable) γ pl 0 0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .perm req) t) γ pl 0 0) tempTable))
  | struct =>
    have ht_eq : tOut = tempTable := rfl
    refine Entails.trans ?_ (bupd_intro _)
    rw [SlabPool_eq_exists_heap]
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _
        (sepConj_mono MallocngBlockWithId_to_block hheap)) Entails.rfl) ?_
    have hblk : MallocngBlock γ ptr req ⊢ SlabBlock γ γTemp .struct ptr req :=
      pure_sepConj_intro_left hreq_hi Entails.rfl
    refine Entails.trans (sepConj_mono (sepConj_mono_right _ (sepConj_mono hblk Entails.rfl)) Entails.rfl) ?_
    rw [ht_eq]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit ptr req ∗ SlabBlock γ γTemp .struct ptr req ∗
      (ghostNatMapAuth γTemp tempTable ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .struct req) tempTable) γ pl 0 0)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .struct req) t) γ pl 0 0) tempTable))
  | temp =>
    have hfresh : tempTable allocId = none := hP.tempTable_none_of_ge_nextAllocId haid_ge
    refine Entails.trans
      (sepConj_mono (sepConj_mono_right _ (sepConj_mono_right _ hheap))
        (ghostNatMap_insert [1#8] hfresh)) ?_
    refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
    have ht_eq : (fun k' => if k' = allocId then some [1#8] else tempTable k') = tOut := rfl
    rw [ht_eq, SlabPool_eq_exists_heap]
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit ptr req ∗
      (MallocngBlockWithId γ allocId ptr req ∗ ghostNatMapFrag γTemp allocId .full [1#8]) ∗
      (ghostNatMapAuth γTemp tOut ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .temp req) tOut) γ pl 0 0)) ?_
    refine sepConj_mono_right _ (sepConj_mono ?_
      (sepExists_intro (fun t => ghostNatMapAuth γTemp t ∗
        MallocngHeapPAt .gib2 (SlabPoolStatePred cfg (b.recordAlloc .temp req) t) γ pl 0 0) tOut))
    unfold SlabBlock
    dsimp only []
    exact pure_sepConj_intro_left hreq_hi
      (sepExists_intro (fun aid =>
        MallocngBlockWithId γ aid ptr req ∗ ghostNatMapFrag γTemp aid .full [1#8]) allocId)

theorem libc_malloc_impl_req_id_pq_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (req physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (allocId pe se physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 →
      P st physAvail pe slotsAvail se →
      SlottedOpenIdStepAt .gib2 false req (physAvail + pe) (slotsAvail + se) st st'' allocId physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ Pure.MAX_MALLOC_REQ →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt .gib2 false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hreq_slot : req ≤ maxMmapSlotReqAt .gib2) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocReqStepSpec (MallocngHeapPAt .gib2 P γ pl) (MallocngHeapPAt .gib2 Q γ pl)
        (MallocngBlock γ) req physAvail slotsAvail 4880) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocReqStepSpec, mallocNonOomSpec]
  refine Reaches.assert_pure
    (φ := rb0.x0.toNat = req ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧ Pure.mallocSlotsCost req ≤ slotsAvail)
    (by sep_frame) fun ⟨hx0_eq, hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit .gib2 ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_id_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx
      st retiredIds (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      rw [hx0_eq]
      have hp_in : 1 ≤ req ∧ req < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
          Pure.mallocPhysCost req ≤ physAvail + pe ∧
          Pure.mallocSlotsCost req ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 25 :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenIdSpecAt]
      rw [hx0_eq]
      refine sepExists_elim fun allocId => sepExists_elim fun st'' =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv'', hcap'', _, _, _, _, sc, _, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc req hlt
      let pa' := physAvail - Pure.mallocPhysCost req
      let sa' := slotsAvail - Pure.mallocSlotsCost req
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ'' := hslot st st'' allocId pe se physRem slotsRem hreq1 hlt hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt .gib2 γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt .gib2 Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono MallocngBlockWithId_to_block hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_open_ok_at (vg := .gib2) (γ := γ) hpl deps hctx st retiredIds
      (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpecAt, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      rw [hx0_eq]
      have hp_in : Pure.MMAP_THRESHOLD ≤ req ∧ req ≤ maxMmapSlotReqAt .gib2 ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost req ≤ physAvail + pe ∧
          Pure.mallocSlotsCost req ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit .gib2 ∧
          metaShiftGuardAt .gib2 st 0 :=
        ⟨hge, hreq_slot, hinv, by omega, by omega, by omega, trivial⟩
      sep_frame
    · intro _
      refine sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpecAt]
      rw [hx0_eq]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv', hcap', _, _, _, _, _, _, _, _, _, _, _, _, hout⟩ := hstep
      have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost req = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hrem_le : physAvail - Pure.mallocPhysCost req ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost req ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost req
      let sa' := slotsAvail - Pure.mallocSlotsCost req
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ' := hmmap st st' newG pe se physRem slotsRem hge hreq_hi hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt .gib2 γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt .gib2 Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Allocate ghost maps `γ` and `γTemp` from `.bss` `MallocngGlobalsInit pl`, `brkOwn brk0 brk0`,
    `physMem physInit`, and `vaSlotsAt .gib2 slotsInit`, establishing
    `SlabPoolCore cfg γ γTemp pl Pure.PurePoolBudget.init`. -/
theorem slabPoolCore_init (cfg : Pure.SlabPoolBounds) (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ (γ γTemp : GName), SlabPoolCore cfg γ γTemp pl Pure.PurePoolBudget.init := by
  have hctx_bss :
      BssDataAtomInit malloc_contextAtom pl =
        ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) := rfl
  have hlock_bss :
      BssDataAtomInit malloc_lockAtom pl =
        ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 := rfl
  have hrep_bss :
      BssDataAtomInit malloc_replacedAtom pl =
        ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 := rfl
  have hcore :
      (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt .gib2 slotsInit) ⊢
        |==> ∃ₛ γ : GName,
          MallocngHeapCorePAt .gib2
            (SlabPoolStatePred cfg Pure.PurePoolBudget.init (fun _ => none)) γ pl 0 0 := by
    unfold MallocngGlobalsInit
    rw [hctx_bss, hlock_bss, hrep_bss]
    simp only [sepConj_assoc]
    refine Entails.trans
      (MallocngHeapCorePAt_init .gib2
        (P := SlabPoolStatePred cfg Pure.PurePoolBudget.init (fun _ => none))
        pl brk0 physInit slotsInit hmin hbrk hphys_hi
        (SlabPoolStatePred_init cfg hmin hbrk (by omega) (by omega)))
      (bupd_mono (sepExists_mono fun γ =>
        MallocngHeapCorePAt_mono (SlabPoolStatePred_shiftMono cfg _ _) (Nat.zero_le _) (Nat.zero_le _)))
  refine Entails.trans
    (by sep_frame :
      (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt .gib2 slotsInit) ⊢
      emp ∗ (MallocngGlobalsInit pl ∗ brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt .gib2 slotsInit))
    ?_
  refine Entails.trans
    (Entails.trans (sepConj_mono ghostNatMap_alloc_empty hcore) (bupd_sepConj _ _))
    (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_elim fun γTemp => ?_
  rw [sepExists_sepConj_right]
  refine sepExists_elim fun γ => ?_
  refine Entails.trans ?_ (sepExists_intro _ γ)
  refine Entails.trans ?_ (sepExists_intro _ γTemp)
  exact sepExists_intro
    (fun t => ghostNatMapAuth γTemp t ∗
      MallocngHeapCorePAt .gib2 (SlabPoolStatePred cfg Pure.PurePoolBudget.init t) γ pl 0 0)
    (fun _ => none)

theorem slabPool_init (cfg : Pure.SlabPoolBounds) (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗
      MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ (γ γTemp : GName), SlabPool cfg γ γTemp pl Pure.PurePoolBudget.init := by
  refine Entails.trans
    (Entails.trans
      (sepConj_mono Entails.rfl
        (slabPoolCore_init cfg pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo))
      (bupd_frame_l _ _))
    (bupd_mono ?_)
  rw [sepExists_sepConj_right]
  refine sepExists_mono fun γ => ?_
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun γTemp => Entails.rfl

/-- Allocate ghost map `γ` from `.bss` `MallocngGlobalsInit pl` directly into
    `LiveSlabPoolCore cfg γ pl (0, 0)`. -/
theorem liveSlabPoolCore_init (cfg : Pure.SlabPoolBounds) (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsInit) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ γ : GName, LiveSlabPoolCore cfg γ pl (0, 0) := by
  refine Entails.trans
    (slabPoolCore_init cfg pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo)
    (bupd_mono (sepExists_mono fun γ => sepExists_elim fun _γTemp =>
      liveSlabPoolCore_of_slabPoolCore rfl ⟨rfl, rfl⟩ (by decide) (by decide)))

theorem liveSlabPool_init (cfg : Pure.SlabPoolBounds) (pl : LinkPlacement)
    (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physInit)
    (hphys_hi : physInit ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsInit) :
    (ErrnoOwn ∗
      MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt .gib2 slotsInit) ⊢
      |==> ∃ₛ γ : GName, LiveSlabPool cfg γ pl (0, 0) := by
  refine Entails.trans
    (Entails.trans
      (sepConj_mono Entails.rfl
        (liveSlabPoolCore_init cfg pl brk0 physInit slotsInit hmin hbrk hphys_lo hphys_hi hslots_lo))
      (bupd_frame_l _ _))
    (bupd_mono ?_)
  rw [sepExists_sepConj_right]
  exact sepExists_mono fun _ => Entails.rfl

end VerifiedLibraries.Mallocng

end
