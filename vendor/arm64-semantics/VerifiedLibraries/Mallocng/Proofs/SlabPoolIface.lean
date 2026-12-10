/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolAlloc
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolRealloc
public import VerifiedLibraries.Mallocng.Proofs.SlabPoolLive
import VerifiedLibraries.Mallocng.Proofs.ReallocBase
import VerifiedLibraries.Mallocng.Proofs.Pure.ReallocPure

/-!
# Two-Phase `.gib2` `MallocngIface` Adapter & Pool Entry/Exit Bridges (`SlabPoolIface`)

Wraps `.gib2` `SlabPool cfg` (Phase 1: pre-phase setup, up to `260 MB` and `1,344` `vaSlots`) and
`MallocngHeapPAt .gib2 SlabGib2IfacePred` (Phase 2: post-phase teardown, up to `64 MiB` and `64`
`vaSlots`, definitionally identical to `Gib2IfacePred`) into a genuine `MallocngIface onExit pl`
(`mkSlabPoolMallocngIface`) satisfying `HasBlockVaLimit`, with zero-copy entry/exit bridges to
`SlabPool`, `CompactSlabPool`, and `LiveSlabPool`.

Zero `RustStd` imports.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Phase-1 Pre-Phase Budget Invariant & Conservation Lemmas -/

/-- Phase-1 linear budget invariant over `SlabPoolBudget` prior to entering an amortized pool phase
    (`physAvail ≤ 260,000,000` B, `slotsAvail ≤ 1,344` `.gib2` `vaSlots`). -/
@[expose] def PrePhaseBudgetInv (b : SlabPoolBudget) (physAvail slotsAvail : Nat) : Prop :=
  physAvail ≤ 260000000 ∧
  slotsAvail ≤ 1344 ∧
  b.permSlottedCount = 0 ∧
  b.permSlottedStride = 0 ∧
  b.permSlottedWeight = 0 ∧
  b.tempUsed = 0 ∧
  32 * b.structSlottedCount + 12 * b.mmapCount + slotsAvail ≤ 1344 ∧
  b.structSlottedWeight ≤ 524271 * b.structSlottedCount ∧
  b.mmapPhysCapSum + physAvail ≤ 260000000

theorem PrePhaseBudgetInv_init {physInit slotsInit : Nat}
    (hp : physInit ≤ 260000000) (hs : slotsInit ≤ 1344) :
    PrePhaseBudgetInv Pure.PurePoolBudget.init physInit slotsInit := by
  unfold PrePhaseBudgetInv Pure.PurePoolBudget.init; dsimp only []
  exact ⟨hp, hs, rfl, rfl, rfl, rfl, by omega, by omega, by omega⟩

theorem PrePhaseBudgetInv_mono {b : SlabPoolBudget} {phys phys' slots slots' : Nat}
    (hp : phys' ≤ phys) (hs : slots' ≤ slots) (h : PrePhaseBudgetInv b phys slots) :
    PrePhaseBudgetInv b phys' slots' := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact ⟨by omega, by omega, h3, h4, h5, h6, by omega, h8, by omega⟩

theorem PrePhaseBudgetInv_to_phase_65 {b : SlabPoolBudget} {physAvail slotsAvail : Nat}
    (h65 : 65 ≤ slotsAvail) (h : PrePhaseBudgetInv b physAvail slotsAvail) :
    (b.permSlottedCount = 0 ∧ b.permSlottedStride = 0 ∧ b.permSlottedWeight = 0) ∧
    (b.structSlottedCount ≤ 42 ∧ b.structSlottedWeight ≤ 524271 * b.structSlottedCount ∧
      b.mmapPhysCapSum ≤ 260000000 ∧ b.mmapCount ≤ 106 ∧
      b.structSlottedCount + b.mmapCount ≤ 106) ∧
    b.tempUsed = 0 := by
  rcases h with ⟨_, _, hp1, hp2, hp3, ht, hs, hw, hm⟩
  exact ⟨⟨hp1, hp2, hp3⟩, ⟨by omega, hw, by omega, by omega, by omega⟩, ht⟩

theorem PrePhaseBudgetInv_malloc {b : SlabPoolBudget} {req physAvail slotsAvail : Nat}
    (h : PrePhaseBudgetInv b physAvail slotsAvail)
    (h1 : 1 ≤ req) (hmax : req ≤ Pure.MAX_MALLOC_REQ)
    (hp : Pure.mallocPhysCost req ≤ physAvail)
    (hs : Pure.mallocSlotsCost req ≤ slotsAvail) :
    SlabAllocReqOk b .struct req ∧
    PrePhaseBudgetInv (b.recordStructAlloc req)
      (physAvail - Pure.mallocPhysCost req)
      (slotsAvail - Pure.mallocSlotsCost req) := by
  have _ := hmax
  rcases h with ⟨hp_hi, hs_hi, hp1, hp2, hp3, ht, hslots, hwt, hmmap⟩
  have hm : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hwt_req := pureMaxSlottedWeight_le_mul req
  by_cases hlt : req < Pure.MMAP_THRESHOLD
  · have hcs : Pure.mallocSlotsCost req = 32 := by
      unfold Pure.mallocSlotsCost; simp [hlt]
    have hsc1 : Pure.pureSlottedCountCost req = 1 := by unfold Pure.pureSlottedCountCost; simp [h1, hlt]
    have hmc0 : Pure.pureMmapCountCost req = 0 := by unfold Pure.pureMmapCountCost; simp [Nat.not_le.mpr hlt]
    have hmp0 : Pure.pureMmapPhysCap req = 0 := by unfold Pure.pureMmapPhysCap; simp [Nat.not_le.mpr hlt]
    rw [hsc1] at hwt_req
    have hstr' : (b.recordStructAlloc req).StructValid := by
      unfold Pure.PurePoolBudget.StructValid Pure.PurePoolBudget.recordStructAlloc
      dsimp only []; rw [hsc1]; omega
    have hreg : req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120 := by
      unfold Pure.SLAB_REGIME1_MAX_REQ; rw [hm] at hlt; exact ⟨by omega, by omega, by omega⟩
    refine ⟨⟨h1, fun hb => by
      rw [Pure.PurePoolBudget.recordAlloc_struct]
      exact Pure.PurePoolBudget.BudgetBounds_recordStructAlloc hb hstr' (Or.inl hreg),
      Or.inl hreg⟩, ?_⟩
    unfold PrePhaseBudgetInv Pure.PurePoolBudget.recordStructAlloc; dsimp only []
    rw [hcs] at hs ⊢; rw [hsc1, hmc0, hmp0]
    exact ⟨by omega, by omega, hp1, hp2, hp3, ht, by omega, by omega, by omega⟩
  · have hge : Pure.MMAP_THRESHOLD ≤ req := Nat.le_of_not_lt hlt
    have hcs : Pure.mallocSlotsCost req = 12 := by
      unfold Pure.mallocSlotsCost; simp [Nat.not_lt.mpr hge]
    have hcp : Pure.mallocPhysCost req = Arm64.Process.pageAlignUp (req + 20) + 16384 := by
      unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
    have hsc0 : Pure.pureSlottedCountCost req = 0 := by unfold Pure.pureSlottedCountCost; simp [hlt]
    have hmw0 : Pure.pureMaxSlottedWeight req = 0 := by rw [hsc0] at hwt_req; omega
    have hmc1 : Pure.pureMmapCountCost req = 1 := by unfold Pure.pureMmapCountCost; simp [hge]
    have hmp : Pure.pureMmapPhysCap req = Arm64.Process.pageAlignUp (req + 20) + 4096 := by
      unfold Pure.pureMmapPhysCap; simp [hge]
    have hpg_ge : req ≤ Arm64.Process.pageAlignUp (req + 20) := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hstr' : (b.recordStructAlloc req).StructValid := by
      unfold Pure.PurePoolBudget.StructValid Pure.PurePoolBudget.recordStructAlloc
      dsimp only []; rw [hsc0, hmw0]; omega
    have hreg : req ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120 := by
      unfold Pure.SLAB_REGIME1_MAX_REQ; rw [hcp] at hp; rw [hcs] at hs
      exact ⟨by omega, by omega, by omega⟩
    refine ⟨⟨h1, fun hb => by
      rw [Pure.PurePoolBudget.recordAlloc_struct]
      exact Pure.PurePoolBudget.BudgetBounds_recordStructAlloc hb hstr' (Or.inl hreg),
      Or.inl hreg⟩, ?_⟩
    unfold PrePhaseBudgetInv Pure.PurePoolBudget.recordStructAlloc; dsimp only []
    rw [hcp] at hp ⊢; rw [hcs] at hs ⊢; rw [hsc0, hmw0, hmc1, hmp]
    exact ⟨by omega, by omega, hp1, hp2, hp3, ht, by omega, by omega, by omega⟩

theorem PrePhaseBudgetInv_realloc {b : SlabPoolBudget} {p ptr : BitVec 64} {bs : List (BitVec 8)}
    {oldReq newReq physAvail slotsAvail : Nat}
    (h : PrePhaseBudgetInv b physAvail slotsAvail)
    (hp_eq : p = ptr) (hnz : ptr ≠ 0#64) (hbs : bs.length ≤ oldReq)
    (hold1 : 1 ≤ oldReq) (hle : oldReq ≤ newReq)
    (hnew1 : 1 ≤ newReq) (hmax : newReq ≤ Pure.MAX_MALLOC_REQ)
    (hp : Pure.reallocPhysCost newReq ≤ physAvail)
    (hs : Pure.reallocSlotsCost newReq ≤ slotsAvail) :
    SlabReallocGrowStructReqOk b ptr bs oldReq p newReq ∧
    PrePhaseBudgetInv (b.recordStructRealloc oldReq newReq)
      (physAvail - Pure.reallocPhysCost newReq + Pure.freePhysRefund oldReq)
      (slotsAvail - Pure.reallocSlotsCost newReq) := by
  have _ := hmax
  rcases h with ⟨hp_hi, hs_hi, hp1, hp2, hp3, ht, hslots, hwt, hmmap⟩
  have hm : Pure.MMAP_THRESHOLD = 131052 := rfl
  have hwt_new := pureMaxSlottedWeight_le_mul newReq
  by_cases hlt : newReq < Pure.MMAP_THRESHOLD
  · have hold_lt : oldReq < Pure.MMAP_THRESHOLD := Nat.lt_of_le_of_lt hle hlt
    have hcs : Pure.reallocSlotsCost newReq = 36 := by
      unfold Pure.reallocSlotsCost Pure.mallocSlotsCost; simp [hlt]
    have href0 : Pure.freePhysRefund oldReq = 0 := by
      unfold Pure.freePhysRefund; simp [hold_lt]
    have hsc1 : Pure.pureSlottedCountCost newReq = 1 := by
      unfold Pure.pureSlottedCountCost; simp [hnew1, hlt]
    have hmc_new : Pure.pureMmapCountCost newReq = 0 := by
      unfold Pure.pureMmapCountCost; simp [Nat.not_le.mpr hlt]
    have hmc_old : Pure.pureMmapCountCost oldReq = 0 := by
      unfold Pure.pureMmapCountCost; simp [Nat.not_le.mpr hold_lt]
    have hmp_new : Pure.pureMmapPhysCap newReq = 0 := by
      unfold Pure.pureMmapPhysCap; simp [Nat.not_le.mpr hlt]
    have hmp_old : Pure.pureMmapPhysCap oldReq = 0 := by
      unfold Pure.pureMmapPhysCap; simp [Nat.not_le.mpr hold_lt]
    rw [hsc1] at hwt_new
    have hstr' : (b.recordStructRealloc oldReq newReq).StructValid := by
      unfold Pure.PurePoolBudget.StructValid Pure.PurePoolBudget.recordStructRealloc
      dsimp only []; rw [hsc1]; omega
    have hreg : newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120 := by
      unfold Pure.SLAB_REGIME1_MAX_REQ; rw [hm] at hlt; exact ⟨by omega, by omega, by omega⟩
    refine ⟨⟨hp_eq, hnz, hbs, hold1, hle, hstr', Or.inl hreg⟩, ?_⟩
    unfold PrePhaseBudgetInv Pure.PurePoolBudget.recordStructRealloc; dsimp only []
    rw [hcs] at hs ⊢; rw [hsc1, hmc_new, hmc_old, hmp_new, hmp_old, href0]
    exact ⟨by omega, by omega, hp1, hp2, hp3, ht, by omega, by omega, by omega⟩
  · have hge : Pure.MMAP_THRESHOLD ≤ newReq := Nat.le_of_not_lt hlt
    have hcs : Pure.reallocSlotsCost newReq = 16 := by
      unfold Pure.reallocSlotsCost Pure.mallocSlotsCost; simp [Nat.not_lt.mpr hge]
    have hcp : Pure.reallocPhysCost newReq = Arm64.Process.pageAlignUp (newReq + 20) + 16384 := by
      unfold Pure.reallocPhysCost Pure.mallocPhysCost
      simp only [Nat.not_lt.mpr hge, ↓reduceIte]
    have hsc0 : Pure.pureSlottedCountCost newReq = 0 := by unfold Pure.pureSlottedCountCost; simp [hlt]
    have hmw0 : Pure.pureMaxSlottedWeight newReq = 0 := by rw [hsc0] at hwt_new; omega
    have hmc_new : Pure.pureMmapCountCost newReq = 1 := by unfold Pure.pureMmapCountCost; simp [hge]
    have hmp_new : Pure.pureMmapPhysCap newReq = Arm64.Process.pageAlignUp (newReq + 20) + 4096 := by
      unfold Pure.pureMmapPhysCap; simp [hge]
    have hpg_ge : newReq ≤ Arm64.Process.pageAlignUp (newReq + 20) := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hpg_mono : Arm64.Process.pageAlignUp (oldReq + 20) ≤ Arm64.Process.pageAlignUp (newReq + 20) := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    have hstr' : (b.recordStructRealloc oldReq newReq).StructValid := by
      unfold Pure.PurePoolBudget.StructValid Pure.PurePoolBudget.recordStructRealloc
      dsimp only []; rw [hsc0, hmw0]; omega
    have hreg : newReq ≤ Pure.SLAB_REGIME1_MAX_REQ ∧ b.mmapPhysCapSum ≤ 280000000 ∧ b.mmapCount ≤ 120 := by
      unfold Pure.SLAB_REGIME1_MAX_REQ; rw [hcp] at hp; rw [hcs] at hs
      exact ⟨by omega, by omega, by omega⟩
    refine ⟨⟨hp_eq, hnz, hbs, hold1, hle, hstr', Or.inl hreg⟩, ?_⟩
    unfold PrePhaseBudgetInv Pure.PurePoolBudget.recordStructRealloc; dsimp only []
    rw [hcp] at hp ⊢; rw [hcs] at hs ⊢
    by_cases hold_ge : Pure.MMAP_THRESHOLD ≤ oldReq
    · have href : Pure.freePhysRefund oldReq = Arm64.Process.pageAlignUp (oldReq + 20) := by
        unfold Pure.freePhysRefund; simp only [Nat.not_lt.mpr hold_ge, ↓reduceIte]
      have hmc_old : Pure.pureMmapCountCost oldReq = 1 := by unfold Pure.pureMmapCountCost; simp [hold_ge]
      have hmp_old : Pure.pureMmapPhysCap oldReq = Arm64.Process.pageAlignUp (oldReq + 20) + 4096 := by
        unfold Pure.pureMmapPhysCap; simp [hold_ge]
      rw [hsc0, hmw0, hmc_new, hmc_old, hmp_new, hmp_old, href]
      exact ⟨by omega, by omega, hp1, hp2, hp3, ht, by omega, by omega, by omega⟩
    · have hold_lt : oldReq < Pure.MMAP_THRESHOLD := Nat.lt_of_not_ge hold_ge
      have href0 : Pure.freePhysRefund oldReq = 0 := by
        unfold Pure.freePhysRefund; simp [hold_lt]
      have hmc_old : Pure.pureMmapCountCost oldReq = 0 := by unfold Pure.pureMmapCountCost; simp [hold_ge]
      have hmp_old : Pure.pureMmapPhysCap oldReq = 0 := by unfold Pure.pureMmapPhysCap; simp [hold_ge]
      rw [hsc0, hmw0, hmc_new, hmc_old, hmp_new, hmp_old, href0]
      exact ⟨by omega, by omega, hp1, hp2, hp3, ht, by omega, by omega, by omega⟩

theorem PrePhaseBudgetInv_free {b : SlabPoolBudget} {req physAvail slotsAvail : Nat}
    (h : PrePhaseBudgetInv b physAvail slotsAvail)
    (hcap_le : Pure.pureMmapPhysCap req ≤ b.mmapPhysCapSum)
    (hcnt_le : Pure.pureMmapCountCost req ≤ b.mmapCount) :
    PrePhaseBudgetInv (b.recordFree .struct req)
      (physAvail + Pure.freePhysRefund req) slotsAvail := by
  have _ := hcnt_le
  rcases h with ⟨hp_hi, hs_hi, hp1, hp2, hp3, ht, hslots, hwt, hmmap⟩
  unfold PrePhaseBudgetInv Pure.PurePoolBudget.recordFree
  have htmp0 : (Pure.PureBlockKind.struct == Pure.PureBlockKind.temp) = false := rfl
  dsimp only []; rw [htmp0]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
  by_cases hge : Pure.MMAP_THRESHOLD ≤ req
  · have href : Pure.freePhysRefund req = Arm64.Process.pageAlignUp (req + 20) := by
      unfold Pure.freePhysRefund; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
    have hmp : Pure.pureMmapPhysCap req = Arm64.Process.pageAlignUp (req + 20) + 4096 := by
      unfold Pure.pureMmapPhysCap; simp [hge]
    have hmc : Pure.pureMmapCountCost req = 1 := by unfold Pure.pureMmapCountCost; simp [hge]
    rw [hmp] at hcap_le ⊢; rw [href, hmc]
    exact ⟨by omega, hs_hi, hp1, hp2, hp3, ht, by omega, hwt, by omega⟩
  · have hlt : req < Pure.MMAP_THRESHOLD := Nat.lt_of_not_ge hge
    have href0 : Pure.freePhysRefund req = 0 := by
      unfold Pure.freePhysRefund; simp [hlt]
    have hmp0 : Pure.pureMmapPhysCap req = 0 := by unfold Pure.pureMmapPhysCap; simp [hge]
    have hmc0 : Pure.pureMmapCountCost req = 0 := by unfold Pure.pureMmapCountCost; simp [hge]
    rw [href0, hmp0, hmc0]
    exact ⟨by omega, hs_hi, hp1, hp2, hp3, ht, by omega, hwt, by omega⟩

/-! ## 2. Private Phase-2 `SlabGib2IfacePred` Preservation Helpers -/

private theorem slab_map_set_physBytes_eq (gs : List Pure.GroupDesc) {i : Nat} (hi : i < gs.length)
    (g' : Pure.GroupDesc) (hmp : g'.mapPages = (gs[i]'hi).mapPages) :
    (gs.set i g').map Pure.GroupDesc.physBytes = gs.map Pure.GroupDesc.physBytes := by
  rw [List.map_set]
  have hpb : g'.physBytes = (gs[i]'hi).physBytes := by
    dsimp only [Pure.GroupDesc.physBytes]; rw [hmp]
  have hget : (gs.map Pure.GroupDesc.physBytes)[i]'(by simp [hi]) = (gs[i]'hi).physBytes := by simp
  rw [hpb, ← hget, List.set_getElem_self]

private theorem slab_map_set_physBytes_sum (gs : List Pure.GroupDesc) :
    ∀ {i : Nat} (hi : i < gs.length) (g' : Pure.GroupDesc),
      ((gs.set i g').map Pure.GroupDesc.physBytes).sum + (gs[i]'hi).physBytes =
        (gs.map Pure.GroupDesc.physBytes).sum + g'.physBytes ∧
      (gs[i]'hi).physBytes ≤ (gs.map Pure.GroupDesc.physBytes).sum
  | 0, hi, g' => by
    cases gs with
    | nil => nomatch hi
    | cons hd tl => simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_zero]; omega
  | i + 1, hi, g' => by
    cases gs with
    | nil => nomatch hi
    | cons hd tl =>
      have hi' : i < tl.length := Nat.lt_of_succ_lt_succ hi
      obtain ⟨ih1, ih2⟩ := slab_map_set_physBytes_sum tl hi' g'
      simp only [List.set, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      omega

private theorem slabGib2_slotted {pa sa : Nat} {st st'' : Pure.MallocngState}
    {pe se req physRem slotsRem : Nat}
    (h1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hpc : Pure.mallocPhysCost req ≤ pa)
    (hP : SlabGib2IfacePred st pa pe sa se)
    (hstep : SlottedOpenStepAt .gib2 false req (pa + pe) (sa + se) st st'' physRem slotsRem) :
    SlabGib2IfacePred st'' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨_, _, _, _, sc, gPos, st', hgPos, off, hsc48, hchoice, _, hextra, _, _, hst''⟩ := hstep
  have ⟨hpb_rem, _, _, htr⟩ := hextra.2.2.2.2.2.2
  have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost h1 hlt hsc48 hchoice.to_or
  have hcons := htr.1
  unfold Pure.heapPhysUsed at hcons
  have hma'' : st''.metaAreas = st'.metaAreas := by rw [hst'']; rfl
  have hpb'' : st''.groups.map Pure.GroupDesc.physBytes = st'.groups.map Pure.GroupDesc.physBytes := by
    rw [hst'']; dsimp only [Pure.commitUserAllocState]
    exact slab_map_set_physBytes_eq st'.groups hgPos _ rfl
  dsimp only [SlabGib2IfacePred] at hP ⊢
  rw [hma'', hpb'']; omega

private theorem slabGib2_mmap_arith_fast {m gsum pa pe pg cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa) :
    4096 * m + (gsum + pg) + (pa - (pg + 16384)) + ((pa + pe - pg) - (pa - (pg + 16384))) ≤ cap := by
  omega

private theorem slabGib2_mmap_arith_slow {m gsum pa pe pg physRem cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap) (hpc : pg + 16384 ≤ pa)
    (hhi : physRem ≤ pa + pe - pg - 4096) :
    4096 * (m + 1) + (gsum + pg) + (pa - (pg + 16384)) + (physRem - (pa - (pg + 16384))) ≤ cap := by
  omega

set_option maxRecDepth 10000 in
private theorem slabGib2_mmap {pa sa : Nat} {st st' : Pure.MallocngState}
    {newG : Pure.GroupDesc} {pe se req physRem slotsRem : Nat}
    (hge : Pure.MMAP_THRESHOLD ≤ req) (hpc : Pure.mallocPhysCost req ≤ pa)
    (hP : SlabGib2IfacePred st pa pe sa se)
    (hstep : Mmap63OpenStepAt .gib2 false req (pa + pe) (sa + se) st st' newG physRem slotsRem) :
    SlabGib2IfacePred st' (pa - Pure.mallocPhysCost req) (physRem - (pa - Pure.mallocPhysCost req))
      (sa - Pure.mallocSlotsCost req) (slotsRem - (sa - Pure.mallocSlotsCost req)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hpb_g, _, hgrps, _, _, hout⟩ := hstep
  have hlt : ¬ req < Pure.MMAP_THRESHOLD := Nat.not_lt.mpr hge
  have hpg_eq : Arm64.Process.pageAlignUp (req + 20) = Arm64.pageAlignUp (req + 20) := rfl
  have hcost_p : Pure.mallocPhysCost req = Arm64.pageAlignUp (req + 20) + 16384 := by
    unfold Pure.mallocPhysCost; simp only [hlt, ↓reduceIte]; exact congrArg (· + 16384) hpg_eq
  have hsum' : (st'.groups.map Pure.GroupDesc.physBytes).sum =
      (st.groups.map Pure.GroupDesc.physBytes).sum + Arm64.pageAlignUp (req + 20) := by
    rw [hgrps, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hpb_g]
  dsimp only [SlabGib2IfacePred] at hP ⊢
  rw [hsum', hcost_p]
  rw [hcost_p] at hpc
  rcases hout with ⟨_, hma, _, rfl, _⟩ | ⟨_, _, _, hma, _, _, _, hpb_hi, _, _⟩
  · rw [hma]; exact slabGib2_mmap_arith_fast hP hpc
  · rw [hma]; exact slabGib2_mmap_arith_slow hP hpc hpb_hi

private theorem slabGib2_free {r pa sa : Nat} {st st2 : Pure.MallocngState}
    {pe se gPos idx allocId off unmapPages : Nat}
    (hP : SlabGib2IfacePred st pa pe sa se)
    (hpost : FreeBlockOpenPost st gPos idx allocId r off st2 unmapPages) :
    SlabGib2IfacePred st2 (pa + Pure.freePhysRefund r)
      (pe + (unmapPages * 4096 - Pure.freePhysRefund r))
      sa (se + (if 0 < unmapPages then 2 else 0)) := by
  have := hpost.meta_next.1; have := hpost.phys_sum; have := hpost.mmap_and_refund.2
  dsimp only [SlabGib2IfacePred] at hP ⊢; omega

private theorem slabGib2_inplace (oldReq pa sa : Nat) :
    ReallocInplaceStepAt .gib2 SlabGib2IfacePred SlabGib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos idx off hgPos _ _ _ hP _ _ hle _ _ hpc _
  dsimp only [SlabGib2IfacePred] at hP ⊢
  have href_le : Pure.freePhysRefund oldReq ≤ Pure.reallocPhysCost newReq :=
    Pure.freePhysRefund_le_mallocPhysCost hle
  let g' : Pure.GroupDesc :=
    { (st.groups[gPos]'hgPos) with
      slots := (st.groups[gPos]'hgPos).slots.set idx (.userAlloc allocId newReq off) }
  have hst' : Pure.inPlaceResizeState st gPos idx allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold Pure.inPlaceResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  have hpb := slab_map_set_physBytes_eq st.groups hgPos g' rfl
  dsimp only; rw [hpb]
  omega

private theorem slabGib2_mremap_arith {m gsum gsum_new oldPages newPages pa pe cap : Nat}
    (hP : 4096 * m + gsum + pa + pe ≤ cap)
    (hset : gsum_new + oldPages * 4096 = gsum + newPages * 4096)
    (hmp : oldPages ≤ newPages)
    (hnp : newPages * 4096 ≤ pa) :
    4096 * m + gsum_new + (pa - (newPages * 4096 - oldPages * 4096)) + pe ≤ cap := by
  omega

set_option maxRecDepth 10000 in
private theorem slabGib2_mremap (oldReq pa sa : Nat) :
    ReallocMremapStepAt .gib2 SlabGib2IfacePred SlabGib2IfacePred oldReq pa sa := by
  intro st pe se allocId newReq gPos off hgPos hidx0 newBase newPages hinv _ hP hsl0 _ hmp hnp _ hthr _ hpc _ _ _ _
  dsimp only [SlabGib2IfacePred] at hP ⊢
  have hgw := Pure.inv_group_wf hinv (st.groups[gPos]'hgPos) (List.getElem_mem hgPos)
  have hsf := Pure.reallocSlotFacts_of_userAlloc hgw hidx0 hsl0
  have hoff_le : off ≤ 255 := hsf.off_le255
  have hnp_le_pa : newPages * 4096 ≤ pa := by
    have hlt : ¬ newReq < Pure.MMAP_THRESHOLD := Nat.not_lt.mpr hthr
    have hpc' : Arm64.Process.pageAlignUp (newReq + 20) + 16384 ≤ pa := by
      unfold Pure.reallocPhysCost Pure.mallocPhysCost at hpc
      simpa only [hlt, ↓reduceIte] using hpc
    have hnp_ub : newPages * 4096 ≤ newReq + 20 + 16 * off + 4095 := by
      rw [hnp]; unfold Pure.mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      exact Nat.le_trans (Nat.div_mul_le_self _ 4096) (by omega)
    have hpg_lb : newReq + 20 ≤ Arm64.Process.pageAlignUp (newReq + 20) := by
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
    omega
  let g' : Pure.GroupDesc :=
    Pure.mremapResizeGroup (st.groups[gPos]'hgPos) newBase newPages allocId newReq off
  have hst' : Pure.mremapResizeState st gPos newBase newPages allocId newReq off =
      { st with groups := st.groups.set gPos g' } := by
    unfold Pure.mremapResizeState; rw [List.getElem?_eq_getElem hgPos]
  rw [hst']
  obtain ⟨hsum_set, _⟩ := slab_map_set_physBytes_sum st.groups hgPos g'
  have hpb_old : (st.groups[gPos]'hgPos).physBytes = (st.groups[gPos]'hgPos).mapPages * 4096 := rfl
  have hpb_new : g'.physBytes = newPages * 4096 := rfl
  rw [hpb_old, hpb_new] at hsum_set
  dsimp only
  exact slabGib2_mremap_arith hP hsum_set hmp hnp_le_pa

private theorem slab_elim_pure_4th {A B C D Q : SepProp} {φ : Prop}
    (h : φ → (A ∗ B ∗ C ∗ D ⊢ Q)) : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) ⊢ Q := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ D)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D)) := by sep_perm
  rw [heq]; exact pure_sepConj_elim_left h

private theorem slabGib2_libc_malloc_impl_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl) (MallocngBlock γ) pa sa 4880) :=
  libc_malloc_impl_pq_fullrange_sym_ok_at (vg := .gib2)
    (P := SlabGib2IfacePred) (Q := SlabGib2IfacePred) (γ := γ) hpl deps hctx pa sa
    (fun _ _ _ _ _ _ _ h1 hlt hpc _ _ _ hP hstep => slabGib2_slotted h1 hlt hpc hP hstep)
    (fun _ _ _ _ _ _ _ _ hge _ hpc _ _ _ hP hstep => slabGib2_mmap hge hpc hP hstep)
    (fun _ _ _ _ _ _ hP => by dsimp only [SlabGib2IfacePred] at hP; omega)

private theorem slabGib2_libc_realloc_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl)
        (MallocngBlock γ) ptr bs oldReq pa sa 4960) := by
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeb_ro : ctx ⊢ RODataAtomLoaded debruijn32_5048Atom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  refine AbiCallOk.conseq
    (spec := reallocGrowSlotStepSpecAt .gib2
      (MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl)
      (MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl)
      (MallocngBlock γ) ptr bs oldReq pa sa 4960)
    (Nat.le_refl _) ?_ (fun _ _ => Entails.rfl)
    (libc_realloc_grow_slot_pqr_sym_ok_at (vg := .gib2)
      (P := SlabGib2IfacePred) (Q := SlabGib2IfacePred) (R := SlabGib2IfacePred) (γ := γ)
      hpl deps slabGib2IfacePred_shiftMono hcode_lr hsc_ro hdeb_ro hdeps_ctx
      (fun pa' sa' => slabGib2_libc_malloc_impl_ok hpl deps hctx pa' sa')
      (fun p r pa' sa' => libc_free_block_pq_sym_ok_at hpl deps hcode_lf hcode_nf hsc_ro hnl0
        hdeps_ctx p r pa' sa'
        (fun _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => slabGib2_free hP hpost))
      ptr bs oldReq pa sa
      (slabGib2_inplace oldReq pa sa)
      (slabGib2_mremap oldReq pa sa))
  intro rb; dsimp only [reallocGrowSpec, reallocGrowSlotStepSpecAt]
  refine pure_sepConj_elim_left fun ⟨h0, hne, hl, hg, h1, hmax, hp, hs⟩ => ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (mallocngHeapPAt_with_slot_bound .gib2 SlabGib2IfacePred γ pl pa sa
      (fun _ _ _ _ _ hP => by dsimp only [SlabGib2IfacePred] at hP; omega))))) ?_
  refine slab_elim_pure_4th fun hpa_slot => ?_
  exact pure_sepConj_intro_left
    ⟨h0, hne, hl, hg, h1, hmax, mmapAllocPageBytes_le_gib2_of_reallocPhysCost hp hpa_slot, hp, hs⟩
    Entails.rfl

private theorem slab_iface_realloc_wrap_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} {spec : AbiSpec}
    (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded reallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx spec) :
    AbiCallOk onExit (pl.symAddr "realloc") ctx spec := by
  rw [hpl.sym_realloc]
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr reallocAtom.id = pl.atomAddr reallocAtom.id + BitVec.ofNat 64 0 := by
    simp
  have htgt : pl.callTarget reallocAtom.id 0 (.sym "__libc_realloc" false) =
      pl.symAddr "__libc_realloc" := by
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hpl.ven_realloc]; rfl
  have hrel : relocSiteAt reallocAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "__libc_realloc" false, addend := 0 } := by
    decide
  rw [hpc]
  refine step_atom_tail_jump26 hcode_wrap hrel (by decide) (by decide) (by rfl)
    (by decide) (by decide) hsp (Nat.le_refl _) ?_
  rw [htgt]
  exact hok

/-! ## 3. Two-Phase Spatial Predicates (`SlabPoolWrapHeapCore`, `SlabPoolWrapHeap`) & Entry/Exit Bridges -/

/-- Two-phase `ErrnoOwn`-free heap ownership:
    - Phase 1: `PrePhaseBudgetInv b physAvail slotsAvail ∗ SlabPoolCore cfg γ γTemp pl b`,
    - Phase 2: `slotsAvail ≤ 64 ∗ MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail`. -/
@[expose] def SlabPoolWrapHeapCore (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  (∃ₛ b : SlabPoolBudget,
    ⌜PrePhaseBudgetInv b physAvail slotsAvail⌝ ∗ SlabPoolCore cfg γ γTemp pl b) ∨ₛ
  (⌜slotsAvail ≤ 64⌝ ∗ MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail)

/-- Full two-phase heap ownership (`ErrnoOwn ∗ SlabPoolWrapHeapCore`). -/
@[expose] def SlabPoolWrapHeap (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  ErrnoOwn ∗ SlabPoolWrapHeapCore cfg γ γTemp pl physAvail slotsAvail

theorem SlabPoolWrapHeap_eq_or (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    SlabPoolWrapHeap cfg γ γTemp pl physAvail slotsAvail =
      ((∃ₛ b : SlabPoolBudget,
          ⌜PrePhaseBudgetInv b physAvail slotsAvail⌝ ∗ SlabPool cfg γ γTemp pl b) ∨ₛ
       (⌜slotsAvail ≤ 64⌝ ∗
          MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail)) := by
  unfold SlabPoolWrapHeap SlabPoolWrapHeapCore SlabPool
  rw [sepOr_sepConj_right, sepExists_sepConj_right]
  congr 1
  · exact sepExists_congr fun _ => by sep_perm
  · rw [MallocngHeapPAt_eq_errno_sep .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail]
    sep_perm

theorem SlabPoolWrapHeapCore_mono (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) {phys phys' slots slots' : Nat}
    (hp : phys' ≤ phys) (hs : slots' ≤ slots) :
    SlabPoolWrapHeapCore cfg γ γTemp pl phys slots ⊢
      SlabPoolWrapHeapCore cfg γ γTemp pl phys' slots' := by
  unfold SlabPoolWrapHeapCore
  refine sepOr_elim ?_ ?_
  · refine Entails.trans (sepExists_mono fun _ => ?_) (sepOr_intro_left _ _)
    exact pure_sepConj_elim_left fun hinv =>
      pure_sepConj_intro_left (PrePhaseBudgetInv_mono hp hs hinv) Entails.rfl
  · refine Entails.trans ?_ (sepOr_intro_right _ _)
    exact pure_sepConj_elim_left fun hsl =>
      pure_sepConj_intro_left (Nat.le_trans hs hsl)
        (MallocngHeapCorePAt_mono slabGib2IfacePred_shiftMono hp hs)

theorem SlabPoolWrapHeap_mono (cfg : Pure.SlabPoolBounds) (γ γTemp : GName)
    (pl : LinkPlacement) {phys phys' slots slots' : Nat}
    (hp : phys' ≤ phys) (hs : slots' ≤ slots) :
    SlabPoolWrapHeap cfg γ γTemp pl phys slots ⊢
      SlabPoolWrapHeap cfg γ γTemp pl phys' slots' :=
  sepConj_mono_right ErrnoOwn (SlabPoolWrapHeapCore_mono cfg γ γTemp pl hp hs)

/-- Enter `SlabPool cfg` from Phase-1 `SlabPoolWrapHeap` whenever `65 ≤ slotsAvail`
    (eliminating Phase 2 by contradiction). -/
theorem slabPoolWrapHeap_enter_slabPool {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {physAvail slotsAvail : Nat}
    (h65 : 65 ≤ slotsAvail) :
    SlabPoolWrapHeap cfg γ γTemp pl physAvail slotsAvail ⊢
      ∃ₛ b : SlabPoolBudget,
        ⌜PrePhaseBudgetInv b physAvail slotsAvail⌝ ∗ SlabPool cfg γ γTemp pl b := by
  rw [SlabPoolWrapHeap_eq_or]
  refine sepOr_elim Entails.rfl ?_
  exact pure_sepConj_elim_left fun hsl64 => False.elim (by omega)

/-- Exit `SlabPool cfg` (at any `b`) into Phase-2 `SlabPoolWrapHeap` with `64 MiB` and `64` `vaSlots`. -/
theorem slabPool_exit_slabPoolWrapHeap {cfg : Pure.SlabPoolBounds}
    (γ γTemp : GName) (pl : LinkPlacement) (b : SlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    SlabPool cfg γ γTemp pl b ⊢ SlabPoolWrapHeap cfg γ γTemp pl (64 * 2 ^ 20) 64 := by
  unfold SlabPool SlabPoolWrapHeap SlabPoolWrapHeapCore
  refine sepConj_mono_right ErrnoOwn ?_
  refine Entails.trans (slabPoolCore_to_m_heapCoreP_final hcfg γ γTemp pl b) ?_
  exact Entails.trans (pure_sepConj_intro_left (Nat.le_refl 64) Entails.rfl)
    (sepOr_intro_right _ _)

/-- Enter `CompactSlabPool cfg` at `CompactSlabPoolBudget.init` from Phase-1 `SlabPoolWrapHeap`
    whenever `65 ≤ slotsAvail`. -/
theorem slabPoolWrapHeap_enter_compactSlabPool {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {physAvail slotsAvail : Nat}
    (h65 : 65 ≤ slotsAvail) :
    SlabPoolWrapHeap cfg γ γTemp pl physAvail slotsAvail ⊢
      CompactSlabPool cfg γ γTemp pl CompactSlabPoolBudget.init := by
  rw [SlabPoolWrapHeap_eq_or, CompactSlabPool_eq_exists]
  refine sepOr_elim ?_ ?_
  · refine sepExists_elim fun b => pure_sepConj_elim_left fun hinv => ?_
    obtain ⟨⟨hp1, hp2, hp3⟩, ⟨hsc42, hsw, hmp260, hmc106, _⟩, ht0⟩ :=
      PrePhaseBudgetInv_to_phase_65 h65 hinv
    have hw : CompactSlabBudgetWitness b.structSlottedCount b.mmapPhysCapSum b.mmapCount
        CompactSlabPoolBudget.init b := by
      unfold CompactSlabBudgetWitness CompactSlabPoolBudget.init; dsimp only []
      exact ⟨hsc42, hmp260, hmc106, by omega, by omega, by omega, by omega, by omega,
        by omega, by omega, ht0⟩
    refine Entails.trans ?_ (sepExists_intro _ b.structSlottedCount)
    refine Entails.trans ?_ (sepExists_intro _ b.mmapPhysCapSum)
    refine Entails.trans ?_ (sepExists_intro _ b.mmapCount)
    refine Entails.trans ?_ (sepExists_intro _ b)
    exact pure_sepConj_intro_left hw Entails.rfl
  · exact pure_sepConj_elim_left fun hsl64 => False.elim (by omega)

/-- Exit `CompactSlabPool cfg` (at any `cb`) into Phase-2 `SlabPoolWrapHeap` with `64 MiB` and `64` `vaSlots`. -/
theorem compactSlabPool_exit_slabPoolWrapHeap {cfg : Pure.SlabPoolBounds}
    (γ γTemp : GName) (pl : LinkPlacement) (cb : CompactSlabPoolBudget)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    CompactSlabPool cfg γ γTemp pl cb ⊢ SlabPoolWrapHeap cfg γ γTemp pl (64 * 2 ^ 20) 64 := by
  unfold CompactSlabPool SlabPoolWrapHeap SlabPoolWrapHeapCore
  refine sepConj_mono_right ErrnoOwn ?_
  refine Entails.trans (compactSlabPoolCore_to_m_heapCoreP_final hcfg γ γTemp pl cb) ?_
  exact Entails.trans (pure_sepConj_intro_left (Nat.le_refl 64) Entails.rfl)
    (sepOr_intro_right _ _)

/-- Enter `LiveSlabPool cfg` at `(0, 0)` from Phase-1 `SlabPoolWrapHeap` whenever `65 ≤ slotsAvail`. -/
theorem slabPoolWrapHeap_enter_liveSlabPool {cfg : Pure.SlabPoolBounds}
    {γ γTemp : GName} {pl : LinkPlacement} {physAvail slotsAvail : Nat}
    (h65 : 65 ≤ slotsAvail) :
    SlabPoolWrapHeap cfg γ γTemp pl physAvail slotsAvail ⊢ LiveSlabPool cfg γ pl (0, 0) := by
  unfold SlabPoolWrapHeap SlabPoolWrapHeapCore LiveSlabPool
  refine sepConj_mono_right ErrnoOwn (sepOr_elim ?_ ?_)
  · refine sepExists_elim fun b => pure_sepConj_elim_left fun hinv => ?_
    obtain ⟨⟨hp1, _, hp3⟩, ⟨_, _, hmp260, _, hcnt106⟩, ht0⟩ :=
      PrePhaseBudgetInv_to_phase_65 h65 hinv
    exact liveSlabPoolCore_of_slabPoolCore ht0 ⟨hp1, hp3⟩ hcnt106 hmp260
  · exact pure_sepConj_elim_left fun hsl64 => False.elim (by omega)

/-- Exit `LiveSlabPool cfg` (at any `s`) into Phase-2 `SlabPoolWrapHeap` with `64 MiB` and `64` `vaSlots`. -/
theorem liveSlabPool_exit_slabPoolWrapHeap {cfg : Pure.SlabPoolBounds}
    (γ γTemp : GName) (pl : LinkPlacement) (s : Nat × Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    LiveSlabPool cfg γ pl s ⊢ SlabPoolWrapHeap cfg γ γTemp pl (64 * 2 ^ 20) 64 := by
  unfold LiveSlabPool SlabPoolWrapHeap SlabPoolWrapHeapCore
  refine sepConj_mono_right ErrnoOwn ?_
  refine Entails.trans (liveSlabPoolCore_to_m_heapCoreP_final hcfg γ pl s) ?_
  exact Entails.trans (pure_sepConj_intro_left (Nat.le_refl 64) Entails.rfl)
    (sepOr_intro_right _ _)

/-! ## 4. `MallocngIface` Operations Over `SlabPoolWrapHeap` -/

theorem libc_malloc_slabPoolWrap_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte)
    (physAvail slotsAvail : Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpec (SlabPoolWrapHeap cfg γ γTemp pl) (SlabPoolBlock γ)
        physAvail slotsAvail 4880) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocNonOomSpec]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail ∧
      Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨h1, hmax, hp, hs⟩ => ?_
  rw [SlabPoolWrapHeap_eq_or]
  conv => arg 3; simp only [sepOr_sepConj_right, sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · conv => arg 3; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    refine Reaches.exists_left fun b => ?_
    refine Reaches.assert_pure (φ := PrePhaseBudgetInv b physAvail slotsAvail) (by sep_frame)
      fun hinv => ?_
    obtain ⟨hok, hinv'⟩ := PrePhaseBudgetInv_malloc hinv h1 hmax hp hs
    have hstep := libc_malloc_slabPool_kind_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
      hpl deps hctx .struct b hcfg rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre (by dsimp only [mallocCustomSpec]; have hp_in := hok; sep_frame)
      (Reaches.mono_post ?_ hstep)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocCustomSpec, SlabPoolBlock]
    rw [Pure.PurePoolBudget.recordAlloc_struct, SlabBlock_struct, SlabPoolWrapHeap_eq_or]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_))
    · exact pure_sepConj_elim_left fun hr => pure_sepConj_intro_left ⟨h1, hr⟩ Entails.rfl
    · refine Entails.trans ?_ (sepOr_intro_left _ _)
      exact Entails.trans (pure_sepConj_intro_left hinv' Entails.rfl)
        (sepExists_intro
          (fun b' =>
            ⌜PrePhaseBudgetInv b' (physAvail - Pure.mallocPhysCost rb0.x0.toNat)
              (slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat)⌝ ∗
            SlabPool cfg γ γTemp pl b')
          (b.recordStructAlloc rb0.x0.toNat))
  · refine Reaches.assert_pure (φ := slotsAvail ≤ 64) (by sep_frame) fun hsl64 => ?_
    have hm_ok := slabGib2_libc_malloc_impl_ok (γ := γ) hpl deps hctx physAvail slotsAvail
    have hstep := hm_ok rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre (by
      dsimp only [mallocNonOomSpec]
      have hp_in := And.intro h1 (And.intro hmax (And.intro hp hs)); sep_frame)
      (Reaches.mono_post ?_ hstep)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [mallocNonOomSpec, SlabPoolBlock]
    rw [SlabPoolWrapHeap_eq_or]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_))
    · exact pure_sepConj_intro_left ⟨h1, hmax⟩ Entails.rfl
    · exact Entails.trans (pure_sepConj_intro_left (by omega) Entails.rfl) (sepOr_intro_right _ _)

theorem libc_realloc_slabPoolWrap_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (oldReq physAvail slotsAvail : Nat)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocGrowSpec (SlabPoolWrapHeap cfg γ γTemp pl) (SlabPoolBlock γ) ptr bs oldReq
        physAvail slotsAvail 4960) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [reallocGrowSpec, SlabPoolBlock]
  refine Reaches.assert_pure
    (φ := (rb0.x0 = ptr ∧ ptr ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb0.x1.toNat ∧
      1 ≤ rb0.x1.toNat ∧ rb0.x1.toNat ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.reallocPhysCost rb0.x1.toNat ≤ physAvail ∧
      Pure.reallocSlotsCost rb0.x1.toNat ≤ slotsAvail) ∧
      (1 ≤ oldReq ∧ oldReq ≤ Pure.MAX_MALLOC_REQ))
    (by sep_frame) fun ⟨⟨hx0, hnz, hbs, hle, hnew1, hmax, hp, hs⟩, hold1, hold_max⟩ => ?_
  rw [SlabPoolWrapHeap_eq_or]
  conv => arg 3; simp only [sepOr_sepConj_right, sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · conv => arg 3; simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    refine Reaches.exists_left fun b => ?_
    refine Reaches.assert_pure (φ := PrePhaseBudgetInv b physAvail slotsAvail) (by sep_frame)
      fun hinv => ?_
    obtain ⟨hok, hinv'⟩ := PrePhaseBudgetInv_realloc hinv hx0 hnz hbs hold1 hle hnew1 hmax hp hs
    have hstep := libc_realloc_slabPool_grow_struct_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
      hpl deps hctx ptr bs oldReq b hcfg rb0 4960 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre (by
      dsimp only [reallocCustomSpec]; rw [SlabBlock_struct]
      have hp_blk := hold_max; have hp_in := hok; sep_frame)
      (Reaches.mono_post ?_ hstep)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocCustomSpec, SlabPoolBlock]
    rw [SlabBlock_struct, SlabPoolWrapHeap_eq_or]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_)))
    · exact pure_sepConj_elim_left fun hr => pure_sepConj_intro_left ⟨hnew1, hr⟩ Entails.rfl
    · refine Entails.trans ?_ (sepOr_intro_left _ _)
      exact Entails.trans (pure_sepConj_intro_left hinv' Entails.rfl)
        (sepExists_intro
          (fun b' =>
            ⌜PrePhaseBudgetInv b'
              (physAvail - Pure.reallocPhysCost rb0.x1.toNat + Pure.freePhysRefund oldReq)
              (slotsAvail - Pure.reallocSlotsCost rb0.x1.toNat)⌝ ∗
            SlabPool cfg γ γTemp pl b')
          (b.recordStructRealloc oldReq rb0.x1.toNat))
  · refine Reaches.assert_pure (φ := slotsAvail ≤ 64) (by sep_frame) fun hsl64 => ?_
    have hr_ok := slabGib2_libc_realloc_ok (γ := γ) hpl deps hctx ptr bs oldReq physAvail slotsAvail
    have hstep := hr_ok rb0 4960 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre (by
      dsimp only [reallocGrowSpec]
      have hp_in := And.intro hx0 (And.intro hnz (And.intro hbs (And.intro hle
        (And.intro hnew1 (And.intro hmax (And.intro hp hs)))))); sep_frame)
      (Reaches.mono_post ?_ hstep)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [reallocGrowSpec, SlabPoolBlock]
    rw [SlabPoolWrapHeap_eq_or]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono ?_ ?_)))
    · exact pure_sepConj_intro_left ⟨hnew1, hmax⟩ Entails.rfl
    · exact Entails.trans (pure_sepConj_intro_left (by omega) Entails.rfl) (sepOr_intro_right _ _)

theorem libc_free_slabPoolWrap_sym_ok {cfg : Pure.SlabPoolBounds}
    {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ γTemp : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCodeRodataCtx pl (MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps).Ctx
      auxvPtr pairs randPtr rand16 secureByte)
    (refund physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "__libc_free") ctx
      (freeBudgetSpec (SlabPoolWrapHeap cfg γ γTemp pl) (SlabPoolBlock γ)
        refund physAvail slotsAvail 1680) := by
  let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  have hcode_lf : ctx ⊢ CodeAtomLoaded libc_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hcode_nf : ctx ⊢ CodeAtomLoaded nontrivial_freeAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans hctx (by unfold MallocngCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [freeBudgetSpec]
  let argOr : SepProp :=
    (⌜rb0.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
    (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
      ptsToUninit rb0.x0 req ∗ SlabPoolBlock γ rb0.x0 req)
  refine Reaches.mono_pre
    (P' := SlabPoolWrapHeap cfg γ γTemp pl physAvail slotsAvail ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗ argOr))
    (by dsimp only [argOr]; sep_perm) ?_
  rw [SlabPoolWrapHeap_eq_or, sepOr_sepConj_left]
  refine Reaches.or_left ?_ ?_
  · rw [sepExists_sepConj_left]
    refine Reaches.exists_left fun b => ?_
    refine Reaches.mono_pre
      (P' := argOr ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          ⌜PrePhaseBudgetInv b physAvail slotsAvail⌝ ∗ SlabPool cfg γ γTemp pl b))
      (by sep_perm) ?_
    dsimp only [argOr]; rw [sepOr_sepConj_left]
    refine Reaches.or_left ?_ ?_
    · refine Reaches.assert_pure
        (φ := PrePhaseBudgetInv b physAvail slotsAvail ∧ (rb0.x0 = 0#64 ∧ refund = 0))
        (by sep_frame) fun ⟨hinv, hx0_z, href0⟩ => ?_
      subst href0
      rw [SlabPool_eq_exists_heap]
      conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine Reaches.exists_left fun tempTable => ?_
      have hnull := libc_free_null_p_sym_ok_at (vg := .gib2) (onExit := onExit)
        (P := SlabPoolStatePred cfg b tempTable) (γ := γ) hpl hcode_lf 0 0
      have hstep := AbiCallOk.frame (ghostNatMapAuth γTemp tempTable) hnull rb0 1680 hsp0 (Nat.le_refl _)
      refine Reaches.mono_pre (by
        dsimp only [AbiSpec.frame, freeNullBudgetSpec]; have hp_in := hx0_z; sep_frame)
        (Reaches.mono_post ?_ hstep)
      intro _
      refine sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [AbiSpec.frame, freeNullBudgetSpec]
      rw [Nat.add_zero, SlabPoolWrapHeap_eq_or]
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine Entails.trans ?_
        (sepExists_intro
          (fun b' => ⌜PrePhaseBudgetInv b' physAvail slotsAvail⌝ ∗ SlabPool cfg γ γTemp pl b') b)
      rw [SlabPool_eq_exists_heap]
      refine pure_sepConj_intro_left hinv ?_
      exact Entails.trans (Entails.of_eq (sepConj_comm _ _))
        (sepExists_intro
          (fun t => ghostNatMapAuth γTemp t ∗
            MallocngHeapPAt .gib2 (SlabPoolStatePred cfg b t) γ pl 0 0) tempTable)
    · rw [sepExists_sepConj_left]
      refine Reaches.exists_left fun req => ?_
      dsimp only [SlabPoolBlock]
      refine Reaches.assert_pure
        (φ := PrePhaseBudgetInv b physAvail slotsAvail ∧
          (rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req) ∧
          (1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ))
        (by sep_frame) fun ⟨hinv, ⟨hnz, href⟩, hreq1, hreq_max⟩ => ?_
      subst href
      refine Reaches.assert_pure
        (φ := Pure.pureMmapPhysCap req ≤ b.mmapPhysCapSum ∧
          Pure.pureMmapCountCost req ≤ b.mmapCount)
        (by
          unfold SlabPool
          refine Entails.trans
            (show _ ⊢ MallocngBlock γ rb0.x0 req ∗ SlabPoolCore cfg γ γTemp pl b by sep_frame) ?_
          exact Entails.trans mallocngBlock_slabPoolCore_live_bounds
            (pure_elim fun ⟨_, hcap, hcnt⟩ => pure_intro ⟨hcap, hcnt⟩))
        fun ⟨hcap_le, hcnt_le⟩ => ?_
      have hinv' := PrePhaseBudgetInv_free hinv hcap_le hcnt_le
      have hstep := libc_free_slabPool_nonTemp_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp)
        hpl deps hctx (k := .struct) (Or.inr rfl) rb0.x0 req b rb0 1680 hsp0 (Nat.le_refl _)
      refine Reaches.mono_pre (by
        dsimp only [freeCustomSpec]; rw [SlabBlock_struct]
        have hp_in : rb0.x0 = rb0.x0 ∧ 1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ := ⟨rfl, hreq1, hreq_max⟩
        have hp_blk := hreq_max; sep_frame)
        (Reaches.mono_post ?_ hstep)
      intro _
      refine sepConj_mono_right _ (sepExists_mono fun _ =>
        sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [freeCustomSpec]; rw [SlabPoolWrapHeap_eq_or]
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      exact Entails.trans (pure_sepConj_intro_left hinv' Entails.rfl)
        (sepExists_intro
          (fun b' =>
            ⌜PrePhaseBudgetInv b' (physAvail + Pure.freePhysRefund req) slotsAvail⌝ ∗
            SlabPool cfg γ γTemp pl b')
          (b.recordFree .struct req))
  · refine Reaches.assert_pure (φ := slotsAvail ≤ 64) (by sep_frame) fun hsl64 => ?_
    have hf_ok := libc_free_p_sym_ok_at (vg := .gib2) (P := SlabGib2IfacePred) (γ := γ)
      hpl deps hcode_lf hcode_nf hsc_ro hnl0 hdeps_ctx refund physAvail slotsAvail
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hP _ _ hpost => slabGib2_free hP hpost)
    have hstep := hf_ok rb0 1680 hsp0 (Nat.le_refl _)
    have harg_mono : argOr ⊢
        ((⌜rb0.x0 = 0#64 ∧ refund = 0⌝) ∨ₛ
         (∃ₛ req, ⌜rb0.x0 ≠ 0#64 ∧ refund = Pure.freePhysRefund req⌝ ∗
           ptsToUninit rb0.x0 req ∗ MallocngBlock γ rb0.x0 req)) := by
      dsimp only [argOr, SlabPoolBlock]
      refine sepOr_elim (sepOr_intro_left _ _) (Entails.trans ?_ (sepOr_intro_right _ _))
      exact sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _ (sepConj_elim_right _ _))
    refine Reaches.mono_pre (by
      dsimp only [freeBudgetSpec]
      refine Entails.trans
        (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 1680 ∗
          MallocngHeapPAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail ∗ argOr by sep_frame) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ harg_mono))))
      (Reaches.mono_post ?_ hstep)
    intro _
    refine sepConj_mono_right _ (sepExists_mono fun _ =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    dsimp only [freeBudgetSpec]; rw [SlabPoolWrapHeap_eq_or]
    exact Entails.trans (pure_sepConj_intro_left hsl64 Entails.rfl) (sepOr_intro_right _ _)

/-! ## 5. `mkSlabPoolMallocngIface`, `HasBlockVaLimit`, & `.bss` Initialization -/

/-- Turnkey two-phase `.gib2` `MallocngIface onExit pl` backed by `SlabPoolWrapHeap cfg`,
    defaulting `cfg` to `Pure.DEFAULT_SLAB_BOUNDS`. -/
def mkSlabPoolMallocngIface {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl)
    (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ γTemp : GName)
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    MallocngIface onExit pl :=
  let deps := MallocngDepsIfaceAt.ofMuslAllocDeps muslDeps
  let ctx := MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte
  have hctx : ctx ⊢ MallocngCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte := Entails.rfl
  have hcode_mwrap : ctx ⊢ CodeAtomLoaded mallocAtom pl := sepConj_elim_left _ _
  have hcode_rwrap : ctx ⊢ CodeAtomLoaded reallocAtom pl := by dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_lr : ctx ⊢ CodeAtomLoaded libc_reallocAtom pl := by dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hcode_fwrap : ctx ⊢ CodeAtomLoaded freeAtom pl := by dsimp only [ctx]; unfold MallocngCodeRodataCtx; sep_frame
  have hlm := libc_malloc_slabPoolWrap_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp) hpl_m muslDeps hctx (hcfg := hcfg)
  have hlrn : ∀ pa sa, AbiCallOk onExit (pl.symAddr "__libc_realloc") ctx
      (reallocNullNonOomSpec (SlabPoolWrapHeap cfg γ γTemp pl) (SlabPoolBlock γ) pa sa 4960) :=
    fun pa sa => by
      rw [hpl_m.sym_libc_realloc]
      exact libc_realloc_null_atom_ok (SlabPoolWrapHeap cfg γ γTemp pl) (SlabPoolBlock γ) pa sa
        hpl_m hcode_lr (hlm pa sa)
  have hlr := libc_realloc_slabPoolWrap_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp) hpl_m muslDeps hctx (hcfg := hcfg)
  have hlf := libc_free_slabPoolWrap_sym_ok (cfg := cfg) (γ := γ) (γTemp := γTemp) hpl_m muslDeps hctx
  { Ctx := ctx
    Heap := SlabPoolWrapHeap cfg γ γTemp pl
    HeapCore := SlabPoolWrapHeapCore cfg γ γTemp pl
    Block := SlabPoolBlock γ
    heap_eq_errno_sep := fun _ _ => rfl
    Heap_mono := fun hp hs => SlabPoolWrapHeap_mono cfg γ γTemp pl hp hs
    HeapCore_mono := fun hp hs => SlabPoolWrapHeapCore_mono cfg γ γTemp pl hp hs
    mallocStackNeed := 4880
    reallocStackNeed := 4960
    freeStackNeed := 1680
    mallocStackNeed_le := by decide
    reallocStackNeed_le := by decide
    freeStackNeed_le := by decide
    malloc_ok := fun pa sa => malloc_wrap_sym_ok hpl_m hcode_mwrap (hlm pa sa)
    libc_malloc_impl_ok := hlm
    realloc_null_ok := fun pa sa => slab_iface_realloc_wrap_sym_ok hpl_m hcode_rwrap (hlrn pa sa)
    libc_realloc_null_ok := hlrn
    realloc_ok := fun ptr bs oldReq pa sa =>
      slab_iface_realloc_wrap_sym_ok hpl_m hcode_rwrap (hlr ptr bs oldReq pa sa)
    libc_realloc_ok := hlr
    free_ok := fun refund pa sa => free_wrap_sym_ok hpl_m hcode_fwrap (hlf refund pa sa)
    libc_free_ok := hlf }

section SlabPoolWrapSimp

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  (hpl_m : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
  (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
  (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
  (γ γTemp : GName) (cfg : Pure.SlabPoolBounds) (hcfg : SlabPoolBoundsOk cfg)

@[simp] theorem mkSlabPoolMallocngIface_Ctx :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).Ctx =
      MallocngCodeRodataCtx pl muslDeps.Ctx auxvPtr pairs randPtr rand16 secureByte := by rfl

@[simp] theorem mkSlabPoolMallocngIface_Heap :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).Heap =
      SlabPoolWrapHeap cfg γ γTemp pl := by rfl

@[simp] theorem mkSlabPoolMallocngIface_HeapCore :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).HeapCore =
      SlabPoolWrapHeapCore cfg γ γTemp pl := by rfl

@[simp] theorem mkSlabPoolMallocngIface_Block :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).Block =
      SlabPoolBlock γ := by rfl

@[simp] theorem mkSlabPoolMallocngIface_mallocStackNeed :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).mallocStackNeed =
      4880 := by rfl

@[simp] theorem mkSlabPoolMallocngIface_reallocStackNeed :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).reallocStackNeed =
      4960 := by rfl

@[simp] theorem mkSlabPoolMallocngIface_freeStackNeed :
    (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte γ γTemp cfg hcfg).freeStackNeed =
      1680 := by rfl

end SlabPoolWrapSimp

theorem mkSlabPoolMallocngIface_ctx_of_loaded {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ γTemp : GName)
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    (MallocngLoadedAtoms pl ∗
      MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
      muslDeps.Ctx) ⊢
      (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte
        γ γTemp cfg hcfg).Ctx := by
  rw [mkSlabPoolMallocngIface_Ctx]
  unfold MallocngLoadedAtoms MallocngCodeRodataCtx
  sep_perm

theorem slabPoolMallocngIface_hasBlockVaLimit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl_m : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8)) (secureByte : BitVec 8)
    (γ γTemp : GName)
    (cfg : Pure.SlabPoolBounds := Pure.DEFAULT_SLAB_BOUNDS)
    (hcfg : SlabPoolBoundsOk cfg := by first | exact default_slabPoolBoundsOk | (unfold SlabPoolBoundsOk; decide)) :
    HasBlockVaLimit
      (mkSlabPoolMallocngIface hpl_m muslDeps auxvPtr pairs randPtr rand16 secureByte
        γ γTemp cfg hcfg) := by
  intro ptr req physAvail slotsAvail _hnz
  rw [mkSlabPoolMallocngIface_Block, mkSlabPoolMallocngIface_Heap]
  dsimp only [SlabPoolBlock, SlabPoolWrapHeap, SlabPoolWrapHeapCore]
  refine Entails.trans
    (by sep_perm : _ ⊢
      ((∃ₛ b : SlabPoolBudget,
          ⌜PrePhaseBudgetInv b physAvail slotsAvail⌝ ∗ SlabPoolCore cfg γ γTemp pl b) ∨ₛ
       (⌜slotsAvail ≤ 64⌝ ∗
          MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail)) ∗
      (MallocngBlock γ ptr req ∗
        (⌜1 ≤ req ∧ req ≤ Pure.MAX_MALLOC_REQ⌝ ∗ ErrnoOwn))) ?_
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · rw [sepExists_sepConj_left]
    refine sepExists_elim fun b => ?_
    refine Entails.trans
      (show _ ⊢ MallocngBlock γ ptr req ∗ SlabPoolCore cfg γ γTemp pl b by sep_frame) ?_
    exact Entails.trans mallocngBlock_slabPoolCore_live_bounds
      (pure_elim fun ⟨hva, _, _⟩ => pure_intro hva)
  · refine Entails.trans
      (show _ ⊢ MallocngBlock γ ptr req ∗
          MallocngHeapCorePAt .gib2 SlabGib2IfacePred γ pl physAvail slotsAvail by sep_frame) ?_
    exact Entails.trans mallocngBlock_heapCorePAt_lookup
      (pure_elim fun ⟨hva, _⟩ => pure_intro hva)

/-- Allocate ghost maps `γ` and `γTemp` from `.bss` `MallocngGlobalsInit pl`, establishing
    Phase-1 `SlabPoolWrapHeapCore cfg γ γTemp pl physInit slotsInit`. -/
theorem slabPoolWrap_init_heapCore (cfg : Pure.SlabPoolBounds) (pl : LinkPlacement)
    (brk0 : BitVec 64) (physAlloc slotsAlloc physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys_lo : cfg.physInit ≤ physAlloc)
    (hphys_hi : physInit ≤ 260000000)
    (hphys_alloc_hi : physAlloc ≤ maxHeapPhysInit .gib2)
    (hslots_lo : cfg.slotsInit ≤ slotsAlloc)
    (hslots_hi : slotsInit ≤ 1344) :
    (MallocngGlobalsInit pl ∗
      brkOwn brk0 brk0 ∗
      physMem physAlloc ∗
      vaSlotsAt .gib2 slotsAlloc) ⊢
      |==> ∃ₛ (γ γTemp : GName), SlabPoolWrapHeapCore cfg γ γTemp pl physInit slotsInit := by
  refine Entails.trans
    (slabPoolCore_init cfg pl brk0 physAlloc slotsAlloc hmin hbrk hphys_lo hphys_alloc_hi hslots_lo)
    (bupd_mono ?_)
  refine sepExists_mono fun γ => sepExists_mono fun γTemp => ?_
  unfold SlabPoolWrapHeapCore
  refine Entails.trans ?_ (sepOr_intro_left _ _)
  exact Entails.trans (pure_sepConj_intro_left (PrePhaseBudgetInv_init hphys_hi hslots_hi) Entails.rfl)
    (sepExists_intro
      (fun b => ⌜PrePhaseBudgetInv b physInit slotsInit⌝ ∗ SlabPoolCore cfg γ γTemp pl b)
      Pure.PurePoolBudget.init)

end VerifiedLibraries.Mallocng

end
