/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.TablePoolInv

/-!
# Exact Open-Pool Conservation & Guarded `alloc_slot` Trace (`VerifiedLibraries.Mallocng.Proofs.Pure.OpenPoolPure`)

Pure open-pool resource projections (`heapPhysUsed`, `mappedGroupCount`, `heapSlotsUsed`,
`slottedRootPhysUsed`, `mmap63PhysUsed`, `usageAtSc`, `nestedSlotsAtSc`), exact `alloc_slot`
slot-count and machine-guard override predicates (`exactSmallCntIdx`, `exactAllocSlotCnt`,
`isGuardedCntOverride`, `GuardedCntOverride`), and the complete inductive step trace
`AllocSlotStepTrace` / `AllocSlotOpenTrace` threaded through `AllocSlotStdPost`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Exact `small_cnt_tab` & Machine-Guarded Root `mmap` Override Predicates -/

/-- Exact column index `j ∈ {0, 1, 2}` selected by `alloc_slot+0x2bc..0x2f0` for `sc ≤ 8`:
    - `j = 0` (`b0`, largest count) when `4 * b0 ≤ inUse`,
    - `j = 1` (`b1`, middle count) when `4 * b1 ≤ inUse < 4 * b0`,
    - `j = 2` (`b2`, smallest count) when `inUse < 4 * b1`. -/
def exactSmallCntIdx (sc inUse : Nat) : Nat :=
  let b0 := (smallCntTabBytes.getD (3 * sc) 0#8).toNat
  let b1 := (smallCntTabBytes.getD (3 * sc + 1) 0#8).toNat
  if 4 * b0 ≤ inUse then 0 else if 4 * b1 ≤ inUse then 1 else 2

theorem exactSmallCntIdx_lt_3 (sc inUse : Nat) : exactSmallCntIdx sc inUse < 3 := by
  unfold exactSmallCntIdx
  dsimp only
  split
  · decide
  · split <;> decide

/-- Exact post-bump slot count `cnt` computed at `alloc_slot+0x358` across all `sc < 48`. -/
def exactAllocSlotCnt (sc inUse : Nat) : Nat :=
  if sc ≤ 8 then
    (smallCntTabBytes.getD (3 * sc + exactSmallCntIdx sc inUse) 0#8).toNat
  else
    allocSlotCnt sc inUse

theorem exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 {sc inUse : Nat} (h9 : 9 ≤ sc) :
    exactAllocSlotCnt sc inUse = allocSlotCnt sc inUse := by
  unfold exactAllocSlotCnt
  have hn8 : ¬ sc ≤ 8 := by omega
  simp [hn8]

private theorem exactSmall_root_fin (s : Fin 9) (j : Fin 3) :
    let cnt := (smallCntTabBytes.getD (3 * s.val + j.val) 0#8).toNat
    2048 < cnt * sizeClassStride s.val + 16 →
    (s.val = 7 ∧ j.val = 0 ∧ cnt = 31) ∨ (s.val = 8 ∧ j.val = 0 ∧ cnt = 28) := by
  revert s j; decide

/-- For `sc ≤ 8`, `exactAllocSlotCnt sc inUse` exceeds the `2048`-byte nesting cap ONLY at
    `(sc = 7, 124 ≤ inUse, cnt = 31)` or `(sc = 8, 112 ≤ inUse, cnt = 28)`. -/
theorem exactAllocSlotCnt_small_root_cases {sc inUse : Nat} (hsc8 : sc ≤ 8)
    (hgt : 2048 < exactAllocSlotCnt sc inUse * sizeClassStride sc + 16) :
    (sc = 7 ∧ 124 ≤ inUse ∧ exactAllocSlotCnt sc inUse = 31) ∨
    (sc = 8 ∧ 112 ≤ inUse ∧ exactAllocSlotCnt sc inUse = 28) := by
  unfold exactAllocSlotCnt at hgt ⊢
  simp only [hsc8, ↓reduceIte] at hgt ⊢
  have hj3 : exactSmallCntIdx sc inUse < 3 := exactSmallCntIdx_lt_3 sc inUse
  have hfin := exactSmall_root_fin ⟨sc, by omega⟩ ⟨exactSmallCntIdx sc inUse, hj3⟩ hgt
  rcases hfin with ⟨hs7, hj0, hcnt⟩ | ⟨hs8, hj0, hcnt⟩
  · subst hs7
    have hin : 124 ≤ inUse := by
      dsimp only at hj0
      unfold exactSmallCntIdx at hj0
      have hb0 : (smallCntTabBytes.getD (3 * 7) 0#8).toNat = 31 := rfl
      rw [hb0] at hj0; dsimp only at hj0
      split at hj0
      · omega
      · split at hj0 <;> omega
    exact Or.inl ⟨rfl, hin, hcnt⟩
  · subst hs8
    have hin : 112 ≤ inUse := by
      dsimp only at hj0
      unfold exactSmallCntIdx at hj0
      have hb0 : (smallCntTabBytes.getD (3 * 8) 0#8).toNat = 28 := rfl
      rw [hb0] at hj0; dsimp only at hj0
      split at hj0
      · omega
      · split at hj0 <;> omega
    exact Or.inr ⟨rfl, hin, hcnt⟩

/-- Exact machine-guarded reduced-count overrides in `alloc_slot+0x570..0x5c4`:
    - `sc % 4 = 1 → c = 2` only when `32768 < cnt * stride`,
    - `sc % 4 = 2 → c = 3` only when `16384 < cnt * stride`,
    - `sc % 4 = 0 → c = 3` only when `32768 < cnt * stride`,
    - `sc % 4 = 0 → c = 5` only when `8192 < cnt * stride`. -/
def isGuardedCntOverride (sc cnt c : Nat) : Bool :=
  (c == cnt) ||
  (sc % 4 == 1 && decide (32768 < cnt * sizeClassStride sc) && c == 2) ||
  (sc % 4 == 2 && decide (16384 < cnt * sizeClassStride sc) && c == 3) ||
  (sc % 4 == 0 && decide (32768 < cnt * sizeClassStride sc) && c == 3) ||
  (sc % 4 == 0 && decide (8192 < cnt * sizeClassStride sc) && c == 5)

/-- Propositional form of `isGuardedCntOverride` matching `alloc_slot+0x570..0x5c4` branch guards. -/
def GuardedCntOverride (sc cnt c : Nat) : Prop :=
  c = cnt ∨
  (sc % 4 = 1 ∧ 32768 < cnt * sizeClassStride sc ∧ c = 2) ∨
  (sc % 4 = 2 ∧ 16384 < cnt * sizeClassStride sc ∧ c = 3) ∨
  (sc % 4 = 0 ∧ ((32768 < cnt * sizeClassStride sc ∧ c = 3) ∨
                  (8192 < cnt * sizeClassStride sc ∧ c = 5)))

theorem GuardedCntOverride.untyped {sc cnt c : Nat} (h : GuardedCntOverride sc cnt c) :
    c = cnt ∨ (sc % 4 = 1 ∧ c = 2) ∨ (sc % 4 = 2 ∧ c = 3) ∨ (sc % 4 = 0 ∧ (c = 3 ∨ c = 5)) := by
  rcases h with rfl | ⟨h1, _, rfl⟩ | ⟨h2, _, rfl⟩ | ⟨h0, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, Or.inl rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h0, Or.inr rfl⟩))

theorem GuardedCntOverride.to_isGuarded {sc cnt c : Nat} (h : GuardedCntOverride sc cnt c) :
    isGuardedCntOverride sc cnt c = true := by
  unfold isGuardedCntOverride
  rcases h with rfl | ⟨h1, hg, rfl⟩ | ⟨h2, hg, rfl⟩ | ⟨h0, ⟨hg, rfl⟩ | ⟨hg, rfl⟩⟩
  · simp
  · simp [h1, hg]
  · simp [h2, hg]
  · simp [h0, hg]
  · simp [h0, hg]

theorem isGuardedCntOverride_iff {sc cnt c : Nat} :
    isGuardedCntOverride sc cnt c = true ↔ GuardedCntOverride sc cnt c := by
  constructor
  · intro h
    unfold isGuardedCntOverride at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (((rfl | ⟨⟨h1, hg⟩, rfl⟩) | ⟨⟨h2, hg⟩, rfl⟩) | ⟨⟨h0, hg⟩, rfl⟩) | ⟨⟨h0, hg⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, hg, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, hg, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, Or.inl ⟨hg, rfl⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0, Or.inr ⟨hg, rfl⟩⟩))
  · exact GuardedCntOverride.to_isGuarded

/-! ## 2. Open-Pool Physical & VMA Resource Projections -/

/-- Exact physical memory (bytes) currently mapped inside `st` (`4096 * metaAreas.length` plus
    `physBytes` of all `mmap`-backed slotted and `sc = 63` groups). -/
def heapPhysUsed (st : MallocngState) : Nat :=
  4096 * st.metaAreas.length + (st.groups.map GroupDesc.physBytes).sum

/-- Number of `mmap`-backed groups (`0 < g.mapPages`) currently in `st.groups`. -/
def mappedGroupCount (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (0 < g.mapPages))).length

/-- Exact VMA slot count (`2` per `meta_area` + `2` per `mmap`-backed group) held by `st`. -/
def heapSlotsUsed (st : MallocngState) : Nat :=
  2 * st.metaAreas.length + 2 * mappedGroupCount st

/-- Total `physBytes` of slotted root `mmap` groups (`g.sc < 48`). -/
def slottedRootPhysUsed (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum

/-- Number of mapped slotted root groups (`g.sc < 48` and `0 < g.mapPages`). -/
def slottedMappedGroupCount (st : MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length

/-- Total `physBytes` of individual `sc = 63` `mmap` groups. -/
def mmap63PhysUsed (st : MallocngState) : Nat :=
  ((st.groups.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum

/-- Per-class total slot capacity `∑_{g.sc = sc} (g.lastIdx + 1)`. -/
def usageAtSc (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum

/-- Per-class nested slot capacity `∑_{g.sc = sc, g.mapPages = 0} (g.lastIdx + 1)`. -/
def nestedSlotsAtSc (st : MallocngState) (sc : Nat) : Nat :=
  ((st.groups.filter (fun g => (g.sc == sc) && (g.mapPages == 0))).map (fun g => g.lastIdx + 1)).sum

@[simp] theorem heapUsed_empty (brkInit : BitVec 64) :
    heapPhysUsed (.empty brkInit) = 0 ∧
    mappedGroupCount (.empty brkInit) = 0 ∧
    heapSlotsUsed (.empty brkInit) = 0 := by
  simp [heapPhysUsed, mappedGroupCount, heapSlotsUsed, MallocngState.empty]

theorem nestedSlotsAtSc_le_usageAtSc (st : MallocngState) (sc : Nat) :
    nestedSlotsAtSc st sc ≤ usageAtSc st sc := by
  unfold nestedSlotsAtSc usageAtSc
  induction st.groups with
  | nil => simp
  | cons g tl ih =>
    by_cases hs : (g.sc == sc) = true
    · by_cases hm : (g.mapPages == 0) = true
      · simp [hs, hm]; omega
      · have hmf : (g.mapPages == 0) = false := Bool.eq_false_iff.mpr hm
        simp [hs, hmf]; omega
    · have hsf : (g.sc == sc) = false := Bool.eq_false_iff.mpr hs
      simp [hsf, ih]

/-- Effective 64-bit usage word `x2` compared against `4 * cnt` at `alloc_slot+0x404`:
    `usage_by_class[sc] + usage_by_class[sc + 1]` when `sc < 32 ∧ sc % 2 = 0`, else
    `usage_by_class[sc]`. -/
def rootCntOverrideUsageBv (st : MallocngState) (sc : Nat) : BitVec 64 :=
  if sc < 32 ∧ sc % 2 = 0 then
    st.usageByClass.getD sc 0#64 + st.usageByClass.getD (sc + 1) 0#64
  else
    st.usageByClass.getD sc 0#64

private theorem nodup_len_le_of_sub {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    obtain ⟨hx_not, hnd_xs⟩ := List.nodup_cons.mp hnd
    obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (hsub x List.mem_cons_self)
    have hsub' : ∀ z ∈ xs, z ∈ l1 ++ l2 := fun z hz => by
      have hm := hsub z (List.mem_cons_of_mem x hz)
      simp only [List.mem_append, List.mem_cons] at hm ⊢
      rcases hm with h1 | rfl | h2
      · exact Or.inl h1
      · exact False.elim (hx_not hz)
      · exact Or.inr h2
    have ih := nodup_len_le_of_sub hnd_xs hsub'
    simp only [List.length_cons, List.length_append] at ih ⊢
    omega

private theorem usageAtSc_lt_pow40_of_inv {st : MallocngState}
    (hinv : MallocngStateInv st) (sc : Nat) :
    usageAtSc st sc < 2 ^ 40 := by
  have hma_wf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hgma_nd := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg_wf := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hphys := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let allSlots : List (BitVec 64) :=
    st.metaAreas.flatMap fun ma =>
      (List.range META_AREA_NSLOTS).map fun k => ma.base + BitVec.ofNat 64 (24 + 40 * k)
  have hall_len : allSlots.length = 101 * st.metaAreas.length := by
    dsimp only [allSlots]
    induction st.metaAreas with
    | nil => rfl
    | cons ma rest ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        List.length_cons, ih]
      have : META_AREA_NSLOTS = 101 := rfl
      omega
  have hsub : ∀ m ∈ st.groups.map GroupDesc.metaAddr, m ∈ allSlots := by
    intro m hm
    obtain ⟨g, hg_mem, rfl⟩ := List.mem_map.mp hm
    obtain ⟨_, _, ⟨ma, hma_mem, k, hk_lt, hm_eq⟩, _⟩ := hg_wf g hg_mem
    have hk101 : k < META_AREA_NSLOTS := Nat.lt_of_lt_of_le hk_lt (hma_wf ma hma_mem).2.2.2.2
    exact List.mem_flatMap.mpr ⟨ma, hma_mem,
      List.mem_map.mpr ⟨k, List.mem_range.mpr hk101, hm_eq.symm⟩⟩
  have hgrp_le : st.groups.length ≤ 101 * st.metaAreas.length := by
    have hle := nodup_len_le_of_sub hgma_nd hsub
    simpa [hall_len] using hle
  have hsum_le : usageAtSc st sc ≤ 32 * st.groups.length := by
    unfold usageAtSc
    have h1 : ∀ gs : List GroupDesc,
        (∀ g ∈ gs, g.lastIdx < 32) →
        ((gs.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum ≤ 32 * gs.length := by
      intro gs
      induction gs with
      | nil => intros; simp
      | cons g rest ih =>
        intro hall
        have hg32 : g.lastIdx < 32 := hall g List.mem_cons_self
        have hih := ih (fun x hx => hall x (List.mem_cons_of_mem g hx))
        cases hsc_eq : (g.sc == sc) <;>
          simp only [List.filter_cons, hsc_eq, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, List.length_cons] <;> omega
    exact h1 st.groups (fun g hg => (hg_wf g hg).2.2.2.2.2.1)
  have hmax : MAX_HEAP_PHYS_INIT = 120 * (2 ^ 30) := rfl
  have hpow : 32 * (101 * ((120 * (2 ^ 30)) / 4096)) < 2 ^ 40 := by decide
  omega

/-- Under `MallocngStateInv st` and `PoolStructInvWithInFlight st k`, adding `usage_by_class[sc + 1]`
    when `sc < 32 ∧ sc % 2 = 0` cannot wrap modulo `2 ^ 64`, so `usage_by_class[sc] ≤ x2`. -/
theorem rootCntOverrideUsageBv_ge_usage {st : MallocngState} {sc k : Nat}
    (hinv : MallocngStateInv st) (hp : PoolStructInvWithInFlight st k) (hsc : sc < 48) :
    (st.usageByClass.getD sc 0#64).toNat ≤ (rootCntOverrideUsageBv st sc).toNat := by
  unfold rootCntOverrideUsageBv
  split
  · next hev =>
    have hsc1 : sc + 1 < 48 := by omega
    have hu0 : (st.usageByClass.getD sc 0#64).toNat = usageAtSc st sc := hp.usage_sum sc hsc
    have hu1 : (st.usageByClass.getD (sc + 1) 0#64).toNat = usageAtSc st (sc + 1) :=
      hp.usage_sum (sc + 1) hsc1
    have hb0 := usageAtSc_lt_pow40_of_inv hinv sc
    have hb1 := usageAtSc_lt_pow40_of_inv hinv (sc + 1)
    have hpow : 2 ^ 40 + 2 ^ 40 < 2 ^ 64 := by decide
    rw [BitVec.toNat_add, hu0, hu1, Nat.mod_eq_of_lt (by omega)]
    omega
  · exact Nat.le_refl _

private theorem med_no_nest_fin (s : Fin 48) (k : Fin 6) :
    9 ≤ s.val →
    let c0 := (medCntTabBytes.getD (s.val % 4) 0#8).toNat
    128 ≤ 4 * c0 →
    (k.val = 0 →
      let base := medHalve2Pure (sizeClassStride s.val) 5 c0
      let cnt := if base == 1 && decide (sizeClassStride s.val + 16 ≤ 2048) then 2 else base
      2048 < cnt * sizeClassStride s.val + 16) := by
  revert s k; decide

theorem med_no_nest_of_inUse_ge_128 {sc inUse : Nat}
    (hsc9 : 9 ≤ sc) (hsc48 : sc < 48) (hin128 : 128 ≤ inUse) :
    2048 < exactAllocSlotCnt sc inUse * sizeClassStride sc + 16 := by
  rw [exactAllocSlotCnt_eq_allocSlotCnt_of_ge9 hsc9]
  unfold allocSlotCnt allocSlotBaseCnt
  have hn8 : ¬ sc ≤ 8 := by omega
  simp only [hn8, ↓reduceIte]
  have hc0_eq : medHalve1Pure inUse 5 (medCntTabBytes.getD (sc % 4) 0#8).toNat =
      (medCntTabBytes.getD (sc % 4) 0#8).toNat := by
    have hc0_le : (medCntTabBytes.getD (sc % 4) 0#8).toNat ≤ 32 :=
      (by decide : ∀ r : Fin 4, (medCntTabBytes.getD r.val 0#8).toNat ≤ 32) ⟨sc % 4, by omega⟩
    unfold medHalve1Pure
    split
    · rfl
    · split
      · omega
      · rfl
  rw [hc0_eq]
  have hfin := (by decide : ∀ s : Fin 48, 9 ≤ s.val →
    let c0 := (medCntTabBytes.getD (s.val % 4) 0#8).toNat
    let base := medHalve2Pure (sizeClassStride s.val) 5 c0
    let cnt := if base == 1 && decide (sizeClassStride s.val + 16 ≤ 2048) then 2 else base
    2048 < cnt * sizeClassStride s.val + 16) ⟨sc, hsc48⟩ hsc9
  exact hfin

/-! ## 3. Index-Wise Group Correspondence & Complete `AllocSlotStepTrace` -/

/-- Index-wise group correspondence preserving `(groupId, sc, lastIdx, mapPages, stride, slots)`
    across ring rotation, empty-head dequeue, and slot activation. -/
def GroupsSlotRel (gs0 gs1 : List GroupDesc) : Prop :=
  gs1.length = gs0.length ∧
  ∀ (i : Nat) (h1 : i < gs1.length) (h0 : i < gs0.length),
    let g1 := gs1[i]'h1
    let g0 := gs0[i]'h0
    g1.groupId = g0.groupId ∧ g1.sc = g0.sc ∧ g1.lastIdx = g0.lastIdx ∧
    g1.mapPages = g0.mapPages ∧ g1.stride = g0.stride ∧ g1.slots = g0.slots

theorem GroupsSlotRel.refl (gs : List GroupDesc) : GroupsSlotRel gs gs :=
  ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem GroupsSlotRel.trans {gs0 gs1 gs2 : List GroupDesc}
    (h01 : GroupsSlotRel gs0 gs1) (h12 : GroupsSlotRel gs1 gs2) :
    GroupsSlotRel gs0 gs2 := by
  refine ⟨h12.1.trans h01.1, fun i h2 h0 => ?_⟩
  have h1 : i < gs1.length := h01.1.symm ▸ h0
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h12.2 i h2 h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h01.2 i h1 h0
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6⟩

theorem GroupsSlotRel.filter_map_eq {α : Type} {gs0 gs1 : List GroupDesc}
    (h : GroupsSlotRel gs0 gs1) (p : GroupDesc → Bool) (f : GroupDesc → α)
    (hp : ∀ g1 g0 : GroupDesc, g1.groupId = g0.groupId → g1.sc = g0.sc →
      g1.lastIdx = g0.lastIdx → g1.mapPages = g0.mapPages → g1.stride = g0.stride →
      g1.slots = g0.slots → p g1 = p g0 ∧ f g1 = f g0) :
    (gs1.filter p).map f = (gs0.filter p).map f := by
  rcases h with ⟨hlen, hpt⟩
  induction gs1 generalizing gs0 with
  | nil =>
    cases gs0 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons g1 tl1 ih =>
    cases gs0 with
    | nil => simp at hlen
    | cons g0 tl0 =>
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := hpt 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at e1 e2 e3 e4 e5 e6
      obtain ⟨hpeq, hfeq⟩ := hp g1 g0 e1 e2 e3 e4 e5 e6
      have htail := ih (Nat.succ.inj hlen) fun i hi1 hi0 =>
        hpt (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi0)
      dsimp only [List.filter]
      rw [hpeq]
      cases p g0 <;> simp [hfeq, htail]

theorem GroupsSlotRel.filter_len_eq {gs0 gs1 : List GroupDesc}
    (h : GroupsSlotRel gs0 gs1) (p : GroupDesc → Bool)
    (hp : ∀ g1 g0 : GroupDesc, g1.groupId = g0.groupId → g1.sc = g0.sc →
      g1.lastIdx = g0.lastIdx → g1.mapPages = g0.mapPages → g1.stride = g0.stride →
      g1.slots = g0.slots → p g1 = p g0) :
    (gs1.filter p).length = (gs0.filter p).length := by
  have hm := h.filter_map_eq p (fun _ => ()) (fun g1 g0 e1 e2 e3 e4 e5 e6 => ⟨hp g1 g0 e1 e2 e3 e4 e5 e6, rfl⟩)
  simpa using congrArg List.length hm

/-- One `__malloc_alloc_meta` supply transition (`fast` pop/carve vs `slow` new `meta_area`). -/
def MetaSupplyStep (st0 st2 : MallocngState) : Prop :=
  (st2.metaAreas.length = st0.metaAreas.length ∧
    st2.freeMetaRing.length + st2.availMetaCount + 1 = st0.freeMetaRing.length + st0.availMetaCount) ∨
  (st0.freeMetaRing = [] ∧ st0.availMetaCount = 0 ∧
    st2.metaAreas.length = st0.metaAreas.length + 1 ∧
    st2.freeMetaRing = [] ∧ st2.availMetaCount = 100)

/-- Complete inductive step trace of `alloc_slot(sc, req)` from `st` to `st'`:
    - `reuse`: reuses/activates an existing group with zero new groups and zero `meta_area` growth,
    - `rootMmap`: allocates one new root `mmap` group at `sc` (`2048 < cnt * stride + 16`),
    - `nested`: carves one nested child group at `sc` (`cnt * stride + 16 ≤ 2048`) inside a parent
      slot obtained from a recursive `alloc_slot(pSc, preq)` call (`sc < pSc ≤ 23`). -/
inductive AllocSlotStepTrace : Nat → Nat → MallocngState → MallocngState → Prop where
  | reuse {sc req : Nat} {st st' : MallocngState}
      (hgrps : GroupsSlotRel st.groups st'.groups)
      (hma : st'.metaAreas.length = st.metaAreas.length)
      (hcnt : st'.freeMetaRing.length + st'.availMetaCount =
        st.freeMetaRing.length + st.availMetaCount) :
      AllocSlotStepTrace sc req st st'
  | rootMmap {sc req cnt' pgLen : Nat} {st st' : MallocngState}
      {prevGroups : List GroupDesc} {newG : GroupDesc}
      (hsc : 7 ≤ sc ∧ sc < 48)
      (hreq_sc : req + 4 ≤ sizeClassStride sc)
      (hcnt' : 1 ≤ cnt' ∧ cnt' ≤ 32)
      (hmp : 0 < newG.mapPages ∧ newG.physBytes = pgLen)
      (hng : newG.sc = sc ∧ newG.lastIdx = cnt' - 1 ∧
        newG.slots = List.replicate cnt' (.free none))
      (hprev : GroupsSlotRel st.groups prevGroups)
      (hgrps' : st'.groups = prevGroups ++ [newG])
      (hmeta : MetaSupplyStep st st' ∧
        (∀ k, PoolStructInvWithInFlight st k →
          cnt' = exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat ∨
          (st.usageByClass.getD sc 0#64).toNat <
            4 * exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat ∨
          (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
            (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))))
      (hfull : ∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32)
      (hgt2048 : 2048 < exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat *
        sizeClassStride sc + 16)
      (hchoice :
        (isGuardedCntOverride sc (exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat) cnt' = true ∧
          pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride sc + 16)) ∨
        (cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
          (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)))) :
      AllocSlotStepTrace sc req st st'
  | nested {sc req cnt pSc preq pPos pIdx : Nat}
      {st st2 st3 st' : MallocngState} {pHdr3 : Option (BitVec 8 × BitVec 16)}
      {pg' childG : GroupDesc}
      (hsc_bounds : sc ≤ 19 ∧ sc ≠ 16 ∧ sc ≠ 18 ∧ sc < pSc ∧ pSc ≤ 23)
      (hcnt_bds : 2 ≤ cnt ∧ cnt ≤ 31)
      (hcnt_eq : cnt = exactAllocSlotCnt sc (st.usageByClass.getD sc 0#64).toNat)
      (hfit2048 : cnt * sizeClassStride sc + 16 ≤ 2048)
      (hpreq : preq = cnt * sizeClassStride sc + 12 ∧ pSc = sizeToClass preq)
      (hfull_sc : ∀ g0 ∈ st.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32)
      (hrel2 : GroupsSlotRel st.groups st2.groups ∧ st2.usageByClass = st.usageByClass ∧
        (∀ (i : Nat) (h2 : i < st2.groups.length) (h0 : i < st.groups.length),
          (st2.groups[i]'h2).availMask = (st.groups[i]'h0).availMask ∧
          (st2.groups[i]'h2).freedMask = (st.groups[i]'h0).freedMask) ∧
        MetaSupplyStep st st2)
      (hp2 : ∀ k, PoolStructInvWithInFlight st k → PoolStructInvWithInFlight st2 (k + 1))
      (hrec : AllocSlotStepTrace pSc preq st2 st3)
      (hp3 : ∀ k, PoolStructInvWithInFlight st2 k → PoolStructInvExceptAt st3 pPos k)
      (hcommit : ∃ (hpPos : pPos < st3.groups.length),
        let pg := st3.groups[pPos]'hpPos
        pg.sc = pSc ∧ pIdx < pg.slots.length ∧ pg.slots[pIdx]? = some (.free pHdr3) ∧
        pg'.groupId = pg.groupId ∧ pg'.sc = pg.sc ∧ pg'.lastIdx = pg.lastIdx ∧
        pg'.mapPages = pg.mapPages ∧ pg'.stride = pg.stride ∧
        pg'.slots = pg.slots.set pIdx (.nestedGroup st3.nextGroupId (pg.stride - 4) 0) ∧
        childG.sc = sc ∧ childG.mapPages = 0 ∧ childG.lastIdx = cnt - 1 ∧
        childG.slots = List.replicate cnt (.free none) ∧
        st'.groups = (st3.groups.set pPos pg') ++ [childG] ∧
        st'.metaAreas.length = st3.metaAreas.length ∧
        st'.freeMetaRing.length + st'.availMetaCount =
          st3.freeMetaRing.length + st3.availMetaCount) :
      AllocSlotStepTrace sc req st st'

theorem AllocSlotStepTrace.of_post_eq {sc req : Nat} {st st' st'' : MallocngState}
    (htr : AllocSlotStepTrace sc req st st')
    (hgrps : st''.groups = st'.groups)
    (hma : st''.metaAreas.length = st'.metaAreas.length)
    (hfmr : st''.freeMetaRing = st'.freeMetaRing)
    (havc : st''.availMetaCount = st'.availMetaCount) :
    AllocSlotStepTrace sc req st st'' := by
  cases htr with
  | reuse hg hm hc =>
    exact .reuse (hgrps ▸ hg) (hma.trans hm) (by rw [hfmr, havc]; exact hc)
  | rootMmap hsc hreq_sc hc' hmp hng hprev hg' hmeta hfull hgt hch =>
    refine .rootMmap hsc hreq_sc hc' hmp hng hprev (hgrps.trans hg') ⟨?_, hmeta.2⟩ hfull hgt hch
    rcases hmeta.1 with ⟨hm1, hm2⟩ | ⟨hf0, ha0, hm1, hf', ha'⟩
    · exact Or.inl ⟨hma.trans hm1, by rw [hfmr, havc]; exact hm2⟩
    · exact Or.inr ⟨hf0, ha0, hma.trans hm1, hfmr.trans hf', havc.trans ha'⟩
  | nested hsc_b hcb hceq hfit hpreq hfull hrel2 hp2 hrec hp3 hcom =>
    obtain ⟨hpPos, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hcom
    refine .nested hsc_b hcb hceq hfit hpreq hfull hrel2 hp2 hrec hp3
      ⟨hpPos, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13,
        hgrps.trans c14, hma.trans c15, by rw [hfmr, havc]; exact c16⟩

/-- Open-pool resource conservation + step trace carried inside `AllocSlotStdPost`. -/
def AllocSlotOpenTrace (sc req : Nat) (st st' : MallocngState)
    (physBudget slotsBudget physBudget' slotsBudget' : Nat) : Prop :=
  heapPhysUsed st' + physBudget' = heapPhysUsed st + physBudget ∧
  heapSlotsUsed st + slotsBudget ≤ heapSlotsUsed st' + slotsBudget' ∧
  AllocSlotStepTrace sc req st st'

theorem AllocSlotOpenTrace_refl (sc req : Nat) (st : MallocngState)
    (physBudget slotsBudget : Nat) :
    AllocSlotOpenTrace sc req st st physBudget slotsBudget physBudget slotsBudget :=
  ⟨rfl, Nat.le_refl _, .reuse (.refl _) rfl rfl⟩

theorem AllocSlotOpenTrace_set_bounces {sc req : Nat} {st st' : MallocngState}
    {physBudget slotsBudget physBudget' slotsBudget' : Nat} (b' : List (BitVec 8))
    (h : AllocSlotOpenTrace sc req st st' physBudget slotsBudget physBudget' slotsBudget') :
    AllocSlotOpenTrace sc req st { st' with bounces := b' }
      physBudget slotsBudget physBudget' slotsBudget' :=
  ⟨h.1, h.2.1, h.2.2.of_post_eq rfl rfl rfl rfl⟩

theorem AllocSlotOpenTrace_of_no_mmap (sc req : Nat) {st st' : MallocngState}
    {physBudget slotsBudget : Nat}
    (hgrps : GroupsSlotRel st.groups st'.groups)
    (hma : st'.metaAreas.length = st.metaAreas.length)
    (hcnt : st'.freeMetaRing.length + st'.availMetaCount =
      st.freeMetaRing.length + st.availMetaCount) :
    AllocSlotOpenTrace sc req st st' physBudget slotsBudget physBudget slotsBudget := by
  have hphys_eq : (st'.groups.map GroupDesc.physBytes).sum =
      (st.groups.map GroupDesc.physBytes).sum := by
    have hf_id : ∀ gs : List GroupDesc, gs.filter (fun _ => true) = gs := fun gs => by
      induction gs with
      | nil => rfl
      | cons _ _ ih => simp [ih]
    have hm := hgrps.filter_map_eq (fun _ => true) GroupDesc.physBytes
      (fun g1 g0 _ _ _ e4 _ _ => ⟨rfl, by unfold GroupDesc.physBytes; rw [e4]⟩)
    rw [hf_id, hf_id] at hm
    exact congrArg List.sum hm
  have hmc_eq : mappedGroupCount st' = mappedGroupCount st :=
    hgrps.filter_len_eq (fun g => decide (0 < g.mapPages))
      (fun _ _ _ _ _ e4 _ _ => by rw [e4])
  refine ⟨?_, ?_, .reuse hgrps hma hcnt⟩
  · unfold heapPhysUsed; rw [hma, hphys_eq]
  · unfold heapSlotsUsed; rw [hma, hmc_eq]; exact Nat.le_refl _

/-! ## 4. Derived Conservation & Structural Theorems from `AllocSlotStepTrace` -/

private theorem filter_set_eq_of_pred {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (p : α → Bool) (f : α → Nat)
    (hp : p v = p (xs[i]'hi)) (hf : f v = f (xs[i]'hi)) :
    ((xs.set i v).filter p).map f = (xs.filter p).map f := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at hp hf
      dsimp only [List.set, List.filter]
      rw [hp]; cases p x <;> simp [hf]
    | succ j =>
      have hj : j < tl.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ] at hp hf
      dsimp only [List.set, List.filter]
      cases p x <;> simp [ih hj hp hf]

theorem AllocSlotStepTrace.groups_len_le {sc req : Nat} {st st' : MallocngState}
    (htr : AllocSlotStepTrace sc req st st') :
    st.groups.length ≤ st'.groups.length := by
  induction htr with
  | reuse hg _ _ => have := hg.1; omega
  | rootMmap _ _ _ _ _ hprev hg' _ _ _ _ =>
    rw [hg', List.length_append, hprev.1]; simp
  | nested _ _ _ _ _ _ hrel2 _ _ _ hcom ih =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hg', _, _⟩ := hcom
    have h2 := hrel2.1.1
    rw [hg', List.length_append, List.length_set]; simp; omega

/-- Derived conservation and structural invariants across any `AllocSlotStepTrace sc req st st'`:
    1. `heapSlotsUsed st' ≤ heapSlotsUsed st + allocSlotSlotsNeed sc`,
    2. `mmap63PhysUsed` and `sc == MMAP_SC` group count are unchanged,
    3. Lower classes `c < sc` keep identical `usageAtSc` and `nestedSlotsAtSc`,
    4. Sufficient `freeMetaRing + availMetaCount` (`≥ allocSlotMaxDepth sc + 1`) prevents any
       `meta_area` growth,
    5. Under `PoolStructInvWithInFlight st k`, either `metaAreas.length` is unchanged or it grows
       by `+1` with `101 * st.metaAreas.length ≤ st'.groups.length + k`,
    6. Under `PoolStructInvWithInFlight st k`, `med_nested_slots_le` (`≤ 159` for `9 ≤ c ≤ 19`)
       is preserved,
    7. Root `mmap` trichotomy: either `0` new `< 48` mapped groups (`slottedRootPhysUsed` and
       `slottedMappedGroupCount` unchanged) or `1` new root `mmap` group at `rSc` (`sc ≤ rSc < 48`)
       with full pre-existing `rSc` groups and `isGuardedCntOverride` (or single-slot `req`-sized
       `mmap` at `rSc = sc ≥ 28`). -/
theorem AllocSlotStepTrace.derived {sc req : Nat} {st st' : MallocngState}
    (hsc48 : sc < 48)
    (htr : AllocSlotStepTrace sc req st st') :
    heapSlotsUsed st' ≤ heapSlotsUsed st + allocSlotSlotsNeed sc ∧
    mmap63PhysUsed st' = mmap63PhysUsed st ∧
    (st'.groups.filter (fun g => g.sc == MMAP_SC)).length =
      (st.groups.filter (fun g => g.sc == MMAP_SC)).length ∧
    (∀ c < sc, usageAtSc st' c = usageAtSc st c ∧ nestedSlotsAtSc st' c = nestedSlotsAtSc st c) ∧
    (allocSlotMaxDepth sc + 1 ≤ st.freeMetaRing.length + st.availMetaCount →
      st'.metaAreas.length = st.metaAreas.length ∧
      st.freeMetaRing.length + st.availMetaCount ≤
        st'.freeMetaRing.length + st'.availMetaCount + allocSlotMaxDepth sc + 1) ∧
    (∀ k, PoolStructInvWithInFlight st k →
      st'.metaAreas.length = st.metaAreas.length ∨
      (st'.metaAreas.length = st.metaAreas.length + 1 ∧
        101 * st.metaAreas.length ≤ st'.groups.length + k)) ∧
    (∀ k, PoolStructInvWithInFlight st k →
      (∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st c ≤ 159) →
      (∀ c, 9 ≤ c → c ≤ 19 → nestedSlotsAtSc st' c ≤ 159)) ∧
    ((slottedMappedGroupCount st' = slottedMappedGroupCount st ∧
        slottedRootPhysUsed st' = slottedRootPhysUsed st) ∨
      ∃ (rSc cnt' pgLen : Nat),
        sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
        1 ≤ cnt' ∧ cnt' ≤ 32 ∧
        slottedMappedGroupCount st' = slottedMappedGroupCount st + 1 ∧
        slottedRootPhysUsed st' = slottedRootPhysUsed st + pgLen ∧
        (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
        let cnt := exactAllocSlotCnt rSc (st.usageByClass.getD rSc 0#64).toNat
        2048 < cnt * sizeClassStride rSc + 16 ∧
        ((isGuardedCntOverride rSc cnt cnt' = true ∧
            pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride rSc + 16)) ∨
          (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
            (pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  induction htr with
  | @reuse sc req st st' hgrps hma hcnt =>
    have hmc : mappedGroupCount st' = mappedGroupCount st :=
      hgrps.filter_len_eq _ (fun _ _ _ _ _ e4 _ _ => by rw [e4])
    have hm63p : mmap63PhysUsed st' = mmap63PhysUsed st :=
      congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    have hm63c : (st'.groups.filter (fun g => g.sc == MMAP_SC)).length =
        (st.groups.filter (fun g => g.sc == MMAP_SC)).length :=
      hgrps.filter_len_eq _ (fun _ _ _ e2 _ _ _ _ => by rw [e2])
    have hlow : ∀ c, usageAtSc st' c = usageAtSc st c ∧ nestedSlotsAtSc st' c = nestedSlotsAtSc st c :=
      fun c => ⟨congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩)),
        congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 e3 e4 _ _ => ⟨by rw [e2, e4], by rw [e3]⟩))⟩
    have hslmc : slottedMappedGroupCount st' = slottedMappedGroupCount st :=
      hgrps.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
    have hslp : slottedRootPhysUsed st' = slottedRootPhysUsed st :=
      congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    refine ⟨?_, hm63p, hm63c, fun c _ => hlow c, ?_, fun _ _ => Or.inl hma,
      fun _ _ hmed c hc9 hc19 => by rw [(hlow c).2]; exact hmed c hc9 hc19,
      Or.inl ⟨hslmc, hslp⟩⟩
    · unfold heapSlotsUsed; rw [hma, hmc]; exact Nat.le_add_right _ _
    · intro _; exact ⟨hma, by omega⟩
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG hsc hreq_sc hcnt' hmp hng hprev hgrps' hmeta hfull hgt hchoice =>
    have hma_le : st'.metaAreas.length ≤ st.metaAreas.length + 1 := by
      rcases hmeta.1 with ⟨hm, _⟩ | ⟨_, _, hm, _, _⟩ <;> omega
    have hmc_prev : (prevGroups.filter (fun g => decide (0 < g.mapPages))).length = mappedGroupCount st :=
      hprev.filter_len_eq _ (fun _ _ _ _ _ e4 _ _ => by rw [e4])
    have hm63p_prev : ((prevGroups.filter (fun g => g.sc == MMAP_SC)).map GroupDesc.physBytes).sum =
        mmap63PhysUsed st :=
      congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    have hm63c_prev : (prevGroups.filter (fun g => g.sc == MMAP_SC)).length =
        (st.groups.filter (fun g => g.sc == MMAP_SC)).length :=
      hprev.filter_len_eq _ (fun _ _ _ e2 _ _ _ _ => by rw [e2])
    have hne63 : (newG.sc == MMAP_SC) = false := by
      rw [hng.1]; unfold MMAP_SC; exact beq_false_of_ne (by omega)
    have hlt48_ng : decide (newG.sc < 48) = true := by rw [hng.1]; exact decide_eq_true hsc.2
    have hmp_ng : decide (0 < newG.mapPages) = true := decide_eq_true hmp.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold heapSlotsUsed allocSlotSlotsNeed
      unfold mappedGroupCount at hmc_prev ⊢
      rw [hgrps', List.filter_append, List.length_append, hmc_prev]
      simp only [List.filter_cons, hmp_ng, ↓reduceIte, List.filter_nil, List.length_cons, List.length_nil]
      omega
    · unfold mmap63PhysUsed at hm63p_prev ⊢
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hm63p_prev]
      simp [hne63]
    · rw [hgrps', List.filter_append, List.length_append, hm63c_prev]
      simp [hne63]
    · intro c hc
      have hne_c : (newG.sc == c) = false := by rw [hng.1]; exact beq_false_of_ne (by omega)
      have hu_prev : ((prevGroups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st c :=
        congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩))
      have hn_prev : ((prevGroups.filter (fun g => (g.sc == c) && (g.mapPages == 0))).map (fun g => g.lastIdx + 1)).sum =
          nestedSlotsAtSc st c :=
        congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 e3 e4 _ _ => ⟨by rw [e2, e4], by rw [e3]⟩))
      refine ⟨?_, ?_⟩
      · unfold usageAtSc at hu_prev ⊢
        rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_prev]; simp [hne_c]
      · unfold nestedSlotsAtSc at hn_prev ⊢
        rw [hgrps', List.filter_append, List.map_append, List.sum_append, hn_prev]; simp [hne_c]
    · intro hsup
      rcases hmeta.1 with ⟨hma, hcnt⟩ | ⟨hf0, ha0, _⟩
      · exact ⟨hma, by omega⟩
      · rw [hf0, ha0] at hsup; simp at hsup
    · intro k hp
      rcases hmeta.1 with ⟨hma, _⟩ | ⟨hf0, ha0, hma, _, _⟩
      · exact Or.inl hma
      · right
        have hms := hp.meta_supply
        rw [hf0, ha0] at hms; simp only [List.length_nil] at hms
        have hlen : st'.groups.length = st.groups.length + 1 := by
          rw [hgrps', List.length_append, hprev.1]; simp
        exact ⟨hma, by omega⟩
    · intro _ _ hmed c hc9 hc19
      have hn_prev : ((prevGroups.filter (fun g => (g.sc == c) && (g.mapPages == 0))).map (fun g => g.lastIdx + 1)).sum =
          nestedSlotsAtSc st c :=
        congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 e3 e4 _ _ => ⟨by rw [e2, e4], by rw [e3]⟩))
      have hmp_ne0 : (newG.mapPages == 0) = false := beq_false_of_ne (by omega)
      unfold nestedSlotsAtSc at hn_prev ⊢
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hn_prev]
      have hm := hmed c hc9 hc19; unfold nestedSlotsAtSc at hm
      simp [hmp_ne0, hm]
    · right
      have hslmc_prev : (prevGroups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length =
          slottedMappedGroupCount st :=
        hprev.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
      have hslp_prev : ((prevGroups.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum =
          slottedRootPhysUsed st :=
        congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
          ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
      refine ⟨sc, cnt', pgLen, Nat.le_refl sc, hsc.1, hsc.2, fun h => by omega,
        hcnt'.1, hcnt'.2, ?_, ?_, hfull, hgt, ?_⟩
      · unfold slottedMappedGroupCount at hslmc_prev ⊢
        rw [hgrps', List.filter_append, List.length_append, hslmc_prev]
        simp [hlt48_ng, hmp_ng]
      · unfold slottedRootPhysUsed at hslp_prev ⊢
        rw [hgrps', List.filter_append, List.map_append, List.sum_append, hslp_prev]
        simp [hlt48_ng, hmp.2]
      · rcases hchoice with hg | ⟨hc1, hpg_eq, hsub⟩
        · exact Or.inl hg
        · right
          have h28 : 28 ≤ sc := by
            have hge4096 : 4096 ≤ Arm64.Process.pageAlignUp (req + 20) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            have hle_sc : Arm64.Process.pageAlignUp (req + 20) ≤
                Arm64.Process.pageAlignUp (sizeClassStride sc + 16) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            have hstr_gt : 4080 < sizeClassStride sc := by
              rcases hsub with hlt | ⟨_, h16k⟩
              · rw [hpg_eq] at hlt; omega
              · rw [hpg_eq] at h16k
                have h16_le : 16384 ≤ Arm64.Process.pageAlignUp (sizeClassStride sc + 16) :=
                  Nat.le_trans h16k hle_sc
                unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at h16_le
                omega
            exact Classical.byContradiction fun hn28 => by
              have hle27 : sizeClassStride sc ≤ 4080 :=
                (by decide : ∀ s : Fin 28, sizeClassStride s.val ≤ 4080) ⟨sc, by omega⟩
              omega
          exact ⟨rfl, h28, hc1, hpg_eq, hsub⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds hcnt_eq hfit2048 hpreq hfull_sc hrel2 hp2 hrec hp3 hcommit ih =>
    obtain ⟨hsc19, hsc_ne16, hsc_ne18, hsc_lt_p, hpSc23⟩ := hsc_bounds
    obtain ⟨hg2, husg2, hmasks2, hmeta2⟩ := hrel2
    obtain ⟨hpPos, hpg_sc, hpIdx_lt, hpSlot, hpg_gid, hpg_sc', hpg_li, hpg_mp, hpg_str,
      hpg_slots, hch_sc, hch_mp, hch_li, hch_slots, hgrps', hma', hcnt'⟩ := hcommit
    have hpSc48 : pSc < 48 := by omega
    obtain ⟨ih_slots, ih_m63p, ih_m63c, ih_low, ih_sup, ih_ma, ih_med, ih_root⟩ := ih hpSc48
    obtain ⟨_, _, hdepth_lt⟩ := allocSlotMaxDepth_rec hsc48 hcnt_bds.1 (by omega) (by omega)
    have hdepth_p : allocSlotMaxDepth pSc < allocSlotMaxDepth sc := by
      rw [hpreq.2, hpreq.1]; exact hdepth_lt
    have hslots_need_rec : allocSlotSlotsNeed pSc + 2 ≤ allocSlotSlotsNeed sc := by
      unfold allocSlotSlotsNeed; omega
    have hmc3' : mappedGroupCount st' = mappedGroupCount st3 := by
      unfold mappedGroupCount
      rw [hgrps', List.filter_append, List.length_append]
      have hset := congrArg List.length (filter_set_eq_of_pred st3.groups hpPos pg'
        (fun g => decide (0 < g.mapPages)) (fun _ => 0) (by rw [hpg_mp]) rfl)
      simp only [List.length_map] at hset
      simp [hset, hch_mp]
    have hmc20 : mappedGroupCount st2 = mappedGroupCount st :=
      hg2.filter_len_eq _ (fun _ _ _ _ _ e4 _ _ => by rw [e4])
    have hne63_ch : (childG.sc == MMAP_SC) = false := by
      rw [hch_sc]; unfold MMAP_SC; exact beq_false_of_ne (by omega)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hma2_le : st2.metaAreas.length ≤ st.metaAreas.length + 1 := by
        rcases hmeta2 with ⟨hm, _⟩ | ⟨_, _, hm, _, _⟩ <;> omega
      have hs' : heapSlotsUsed st' = heapSlotsUsed st3 := by
        unfold heapSlotsUsed; rw [hma', hmc3']
      have hs2 : heapSlotsUsed st2 ≤ heapSlotsUsed st + 2 := by
        unfold heapSlotsUsed; rw [hmc20]; omega
      omega
    · have h3' : mmap63PhysUsed st' = mmap63PhysUsed st3 := by
        unfold mmap63PhysUsed
        rw [hgrps', List.filter_append, List.map_append, List.sum_append]
        have hset := congrArg List.sum (filter_set_eq_of_pred st3.groups hpPos pg'
          (fun g => g.sc == MMAP_SC) GroupDesc.physBytes
          (by rw [hpg_sc']) (by unfold GroupDesc.physBytes; rw [hpg_mp]))
        simp [hset, hne63_ch]
      have hm20 : mmap63PhysUsed st2 = mmap63PhysUsed st :=
        congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
          ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
      exact h3'.trans (ih_m63p.trans hm20)
    · rw [hgrps', List.filter_append, List.length_append]
      have hset := congrArg List.length (filter_set_eq_of_pred st3.groups hpPos pg'
        (fun g => g.sc == MMAP_SC) (fun _ => 0) (by rw [hpg_sc']) rfl)
      simp only [List.length_map] at hset
      have hm20 : (st2.groups.filter (fun g => g.sc == MMAP_SC)).length =
          (st.groups.filter (fun g => g.sc == MMAP_SC)).length :=
        hg2.filter_len_eq _ (fun _ _ _ e2 _ _ _ _ => by rw [e2])
      simp [hset, hne63_ch, ih_m63c.trans hm20]
    · intro c hc
      have hc_p : c < pSc := by omega
      have hne_c : (childG.sc == c) = false := by rw [hch_sc]; exact beq_false_of_ne (by omega)
      have hu20 : usageAtSc st2 c = usageAtSc st c :=
        congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩))
      have hn20 : nestedSlotsAtSc st2 c = nestedSlotsAtSc st c :=
        congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 e3 e4 _ _ => ⟨by rw [e2, e4], by rw [e3]⟩))
      refine ⟨?_, ?_⟩
      · have h3' : usageAtSc st' c = usageAtSc st3 c := by
          unfold usageAtSc
          rw [hgrps', List.filter_append, List.map_append, List.sum_append,
            filter_set_eq_of_pred st3.groups hpPos pg' (·.sc == c) (fun g => g.lastIdx + 1)
              (by rw [hpg_sc']) (by rw [hpg_li])]
          simp [hne_c]
        exact h3'.trans ((ih_low c hc_p).1.trans hu20)
      · have h3' : nestedSlotsAtSc st' c = nestedSlotsAtSc st3 c := by
          unfold nestedSlotsAtSc
          rw [hgrps', List.filter_append, List.map_append, List.sum_append,
            filter_set_eq_of_pred st3.groups hpPos pg' (fun g => (g.sc == c) && (g.mapPages == 0))
              (fun g => g.lastIdx + 1) (by rw [hpg_sc', hpg_mp]) (by rw [hpg_li])]
          simp [hne_c]
        exact h3'.trans ((ih_low c hc_p).2.trans hn20)
    · intro hsup
      rcases hmeta2 with ⟨hma2, hcnt2⟩ | ⟨hf0, ha0, _⟩
      · obtain ⟨hma3, hcnt3⟩ := ih_sup (by omega)
        exact ⟨hma'.trans (hma3.trans hma2), by omega⟩
      · rw [hf0, ha0] at hsup; simp at hsup
    · intro k hp_st
      have hlen' : st'.groups.length = st3.groups.length + 1 := by
        rw [hgrps', List.length_append, List.length_set]; simp
      rcases hmeta2 with ⟨hma2, _⟩ | ⟨hf0, ha0, hma2, hf2, ha2⟩
      · rcases ih_ma (k + 1) (hp2 k hp_st) with hma3 | ⟨hma3, hms3⟩
        · exact Or.inl (hma'.trans (hma3.trans hma2))
        · exact Or.inr ⟨hma'.trans (hma3.trans (congrArg (· + 1) hma2)), by rw [← hma2]; omega⟩
      · have hd6 : allocSlotMaxDepth pSc ≤ 6 := allocSlotMaxDepth_le_6 pSc
        have hsup2 : allocSlotMaxDepth pSc + 1 ≤ st2.freeMetaRing.length + st2.availMetaCount := by
          rw [hf2, ha2]; simp; omega
        obtain ⟨hma3, _⟩ := ih_sup hsup2
        right
        have hms0 := hp_st.meta_supply
        rw [hf0, ha0] at hms0; simp only [List.length_nil] at hms0
        have hlen3_ge : st.groups.length ≤ st3.groups.length := by
          have h23 := hrec.groups_len_le
          have h02 := hg2.1
          omega
        exact ⟨hma'.trans (hma3.trans hma2), by omega⟩
    · intro k hp_st hmed c hc9 hc19
      have hn20 : ∀ d, nestedSlotsAtSc st2 d = nestedSlotsAtSc st d := fun d =>
        congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 e3 e4 _ _ => ⟨by rw [e2, e4], by rw [e3]⟩))
      have hmed2 : ∀ d, 9 ≤ d → d ≤ 19 → nestedSlotsAtSc st2 d ≤ 159 := fun d hd9 hd19 => by
        rw [hn20 d]; exact hmed d hd9 hd19
      have hmed3 := ih_med (k + 1) (hp2 k hp_st) hmed2
      unfold nestedSlotsAtSc
      rw [hgrps', List.filter_append, List.map_append, List.sum_append,
        filter_set_eq_of_pred st3.groups hpPos pg' (fun g => (g.sc == c) && (g.mapPages == 0))
          (fun g => g.lastIdx + 1) (by rw [hpg_sc', hpg_mp]) (by rw [hpg_li])]
      by_cases hcs : sc = c
      · subst hcs
        have h30 : nestedSlotsAtSc st3 sc = nestedSlotsAtSc st sc :=
          (ih_low sc hsc_lt_p).2.trans (hn20 sc)
        have husg_eq : (st.usageByClass.getD sc 0#64).toNat = usageAtSc st sc :=
          hp_st.usage_sum sc hsc48
        have hin_lt : usageAtSc st sc < 128 :=
          Classical.byContradiction fun hge => by
            have hgt := med_no_nest_of_inUse_ge_128 (inUse := usageAtSc st sc) hc9 hsc48 (by omega)
            rw [← husg_eq, ← hcnt_eq] at hgt
            omega
        have hn_le := nestedSlotsAtSc_le_usageAtSc st sc
        have hb_ch : ((childG.sc == sc) && (childG.mapPages == 0)) = true := by
          simp [hch_sc, hch_mp]
        simp only [List.filter_cons, hb_ch, ↓reduceIte, List.filter_nil,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        change nestedSlotsAtSc st3 sc + (childG.lastIdx + 1 + 0) ≤ 159
        rw [h30, hch_li]
        omega
      · have hb_ch : ((childG.sc == c) && (childG.mapPages == 0)) = false := by
          rw [hch_sc]; simp [beq_false_of_ne hcs]
        simp only [List.filter_cons, hb_ch, Bool.false_eq_true, ↓reduceIte,
          List.filter_nil, List.map_nil, List.sum_nil, Nat.add_zero]
        exact hmed3 c hc9 hc19
    · have hslmc_3' : slottedMappedGroupCount st' = slottedMappedGroupCount st3 := by
        unfold slottedMappedGroupCount
        rw [hgrps', List.filter_append, List.length_append]
        have hset := congrArg List.length (filter_set_eq_of_pred st3.groups hpPos pg'
          (fun g => decide (g.sc < 48) && decide (0 < g.mapPages)) (fun _ => 0)
          (by rw [hpg_sc', hpg_mp]) rfl)
        simp only [List.length_map] at hset
        simp [hset, hch_mp]
      have hslp_3' : slottedRootPhysUsed st' = slottedRootPhysUsed st3 := by
        unfold slottedRootPhysUsed
        rw [hgrps', List.filter_append, List.map_append, List.sum_append,
          filter_set_eq_of_pred st3.groups hpPos pg' (fun g => decide (g.sc < 48))
            GroupDesc.physBytes (by rw [hpg_sc']) (by unfold GroupDesc.physBytes; rw [hpg_mp])]
        have hch_pb : childG.physBytes = 0 := by unfold GroupDesc.physBytes; rw [hch_mp]
        have hlt_ch : decide (childG.sc < 48) = true := by rw [hch_sc]; exact decide_eq_true hsc48
        simp [hlt_ch, hch_pb]
      have hslmc_20 : slottedMappedGroupCount st2 = slottedMappedGroupCount st :=
        hg2.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
      have hslp_20 : slottedRootPhysUsed st2 = slottedRootPhysUsed st :=
        congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
          ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
      rcases ih_root with ⟨hmc3, hsp3⟩ |
        ⟨rSc, cnt', pgLen, hp_le_r, hr7, hr48, hp_lt_r, hc1', hc32', hmc3, hsp3, hfull2, hgt2, hch2⟩
      · exact Or.inl ⟨hslmc_3'.trans (hmc3.trans hslmc_20), hslp_3'.trans (hsp3.trans hslp_20)⟩
      · right
        have hr23 : rSc ≤ 23 := by
          by_cases hp_eq : pSc = rSc
          · omega
          · exact hp_lt_r (by omega)
        have hfull0 : ∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
          intro g0 hg0 hsc0
          obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
          have hi2 : i < st2.groups.length := hg2.1.symm ▸ hi0
          have hsc2 : (st2.groups[i]'hi2).sc = rSc := (hg2.2 i hi2 hi0).2.1.trans hsc0
          obtain ⟨ha2, hf2⟩ := hfull2 _ (List.getElem_mem hi2) hsc2
          obtain ⟨hma, hmf⟩ := hmasks2 i hi2 hi0
          exact ⟨hma ▸ ha2, hmf ▸ hf2⟩
        rw [husg2] at hgt2 hch2
        refine ⟨rSc, cnt', pgLen, by omega, hr7, hr48, fun _ => hr23, hc1', hc32',
          by omega, by omega, hfull0, hgt2, ?_⟩
        rcases hch2 with hg | ⟨rfl, h28, _⟩
        · exact Or.inl hg
        · omega

private theorem single_slot_root_imp_ge28 {sc req pgLen : Nat}
    (hsc48 : sc < 48) (hreq_sc : req + 4 ≤ sizeClassStride sc)
    (hpg_eq : pgLen = Arm64.Process.pageAlignUp (req + 20))
    (hsub : pgLen < sizeClassStride sc + 16 ∨ (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen)) :
    28 ≤ sc := by
  have hle_sc : Arm64.Process.pageAlignUp (req + 20) ≤
      Arm64.Process.pageAlignUp (sizeClassStride sc + 16) := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
  have hstr_gt : 4080 < sizeClassStride sc := by
    rcases hsub with hlt | ⟨_, h16k⟩
    · rw [hpg_eq] at hlt
      have hge4096 : 4096 ≤ Arm64.Process.pageAlignUp (req + 20) := by
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
      omega
    · rw [hpg_eq] at h16k
      have h16_le : 16384 ≤ Arm64.Process.pageAlignUp (sizeClassStride sc + 16) :=
        Nat.le_trans h16k hle_sc
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize at h16_le
      omega
  exact Classical.byContradiction fun hn28 => by
    have hle27 : sizeClassStride sc ≤ 4080 :=
      (by decide : ∀ s : Fin 28, sizeClassStride s.val ≤ 4080) ⟨sc, by omega⟩
    omega

/-- Strengthened root-`mmap` trichotomy across `AllocSlotStepTrace sc req st st'` under
    `PoolStructInvWithInFlight st k`: proves `usageAtSc` monotonicity across all size classes,
    exact `usageAtSc st' rSc = usageAtSc st rSc + cnt'` growth at the newly mapped class `rSc`,
    preservation of `usageAtSc` at all non-nested classes `20 ≤ c ≠ rSc`, and the hardware
    `0x400..0x408` override guard `cnt' = cnt ∨ inUse < 4 * cnt` on multi-slot root `mmap`s. -/
theorem AllocSlotStepTrace.derived_rootCntGuard {sc req k : Nat} {st st' : MallocngState}
    (hsc48 : sc < 48)
    (hp : PoolStructInvWithInFlight st k)
    (htr : AllocSlotStepTrace sc req st st') :
    (∀ c, usageAtSc st c ≤ usageAtSc st' c) ∧
    ((slottedMappedGroupCount st' = slottedMappedGroupCount st ∧
        slottedRootPhysUsed st' = slottedRootPhysUsed st ∧
        ∀ c, 20 ≤ c → usageAtSc st' c = usageAtSc st c) ∨
      ∃ (rSc cnt' pgLen : Nat),
        sc ≤ rSc ∧ 7 ≤ rSc ∧ rSc < 48 ∧ (sc < rSc → rSc ≤ 23) ∧
        1 ≤ cnt' ∧ cnt' ≤ 32 ∧
        slottedMappedGroupCount st' = slottedMappedGroupCount st + 1 ∧
        slottedRootPhysUsed st' = slottedRootPhysUsed st + pgLen ∧
        usageAtSc st' rSc = usageAtSc st rSc + cnt' ∧
        (∀ c, 20 ≤ c → c ≠ rSc → usageAtSc st' c = usageAtSc st c) ∧
        (∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32) ∧
        let inUse := (st.usageByClass.getD rSc 0#64).toNat
        let cnt := exactAllocSlotCnt rSc inUse
        inUse = usageAtSc st rSc ∧
        2048 < cnt * sizeClassStride rSc + 16 ∧
        ((isGuardedCntOverride rSc cnt cnt' = true ∧
            (cnt' = cnt ∨ inUse < 4 * cnt) ∧
            pgLen = Arm64.Process.pageAlignUp (cnt' * sizeClassStride rSc + 16)) ∨
          (rSc = sc ∧ 28 ≤ sc ∧ cnt' = 1 ∧ pgLen = Arm64.Process.pageAlignUp (req + 20) ∧
            (pgLen < sizeClassStride sc + 16 ∨
              (sizeClassStride sc + 16 ≤ pgLen ∧ 16384 ≤ pgLen))))) := by
  revert k hp
  induction htr with
  | @reuse sc req st st' hgrps _ _ =>
    intro _ _
    have hu : ∀ c, usageAtSc st' c = usageAtSc st c := fun c =>
      congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩))
    have hslmc : slottedMappedGroupCount st' = slottedMappedGroupCount st :=
      hgrps.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
    have hslp : slottedRootPhysUsed st' = slottedRootPhysUsed st :=
      congrArg List.sum (hgrps.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    exact ⟨fun c => by rw [hu c]; exact Nat.le_refl _, Or.inl ⟨hslmc, hslp, fun c _ => hu c⟩⟩
  | @rootMmap sc req cnt' pgLen st st' prevGroups newG hsc hreq_sc hcnt' hmp hng hprev hgrps' hmeta hfull hgt hchoice =>
    intro k hp
    have hu_prev : ∀ c, ((prevGroups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st c :=
      fun c => congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩))
    have hu_sc : usageAtSc st' sc = usageAtSc st sc + cnt' := by
      have hb : (newG.sc == sc) = true := by rw [hng.1]; exact beq_self_eq_true sc
      change ((st'.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st sc + cnt'
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_prev sc]
      simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hng.2.1]
      exact congrArg (usageAtSc st sc + ·) (by have := hcnt'.1; omega)
    have hu_ne : ∀ c, c ≠ sc → usageAtSc st' c = usageAtSc st c := fun c hne => by
      have hb : (newG.sc == c) = false := by rw [hng.1]; exact beq_false_of_ne (Ne.symm hne)
      change ((st'.groups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st c
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hu_prev c]
      simp [hb]
    have hlt48_ng : decide (newG.sc < 48) = true := by rw [hng.1]; exact decide_eq_true hsc.2
    have hmp_ng : decide (0 < newG.mapPages) = true := decide_eq_true hmp.1
    have hslmc_prev : (prevGroups.filter (fun g => decide (g.sc < 48) && decide (0 < g.mapPages))).length =
        slottedMappedGroupCount st :=
      hprev.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
    have hslp_prev : ((prevGroups.filter (fun g => decide (g.sc < 48))).map GroupDesc.physBytes).sum =
        slottedRootPhysUsed st :=
      congrArg List.sum (hprev.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    refine ⟨fun c => by by_cases h : c = sc; · subst h; rw [hu_sc]; exact Nat.le_add_right _ _
                        · rw [hu_ne c h]; exact Nat.le_refl _,
      Or.inr ⟨sc, cnt', pgLen, Nat.le_refl sc, hsc.1, hsc.2, fun h => by omega,
        hcnt'.1, hcnt'.2, ?_, ?_, hu_sc, fun c _ hne => hu_ne c hne,
        hfull, hp.usage_sum sc hsc.2, hgt, ?_⟩⟩
    · unfold slottedMappedGroupCount at hslmc_prev ⊢
      rw [hgrps', List.filter_append, List.length_append, hslmc_prev]
      simp [hlt48_ng, hmp_ng]
    · unfold slottedRootPhysUsed at hslp_prev ⊢
      rw [hgrps', List.filter_append, List.map_append, List.sum_append, hslp_prev]
      simp [hlt48_ng, hmp.2]
    · rcases hchoice with ⟨hig, hpg⟩ | ⟨hc1, hpg_eq, hsub⟩
      · rcases hmeta.2 k hp with hc_eq | hlt | ⟨hc1, hpg_eq, hsub⟩
        · exact Or.inl ⟨hig, Or.inl hc_eq, hpg⟩
        · exact Or.inl ⟨hig, Or.inr hlt, hpg⟩
        · exact Or.inr ⟨rfl, single_slot_root_imp_ge28 hsc.2 hreq_sc hpg_eq hsub, hc1, hpg_eq, hsub⟩
      · exact Or.inr ⟨rfl, single_slot_root_imp_ge28 hsc.2 hreq_sc hpg_eq hsub, hc1, hpg_eq, hsub⟩
  | @nested sc req cnt pSc preq pPos pIdx st st2 st3 st' pHdr3 pg' childG
      hsc_bounds hcnt_bds _ _ _ _ hrel2 hp2 _ _ hcommit ih =>
    intro k hp
    obtain ⟨hsc19, _, _, hsc_lt_p, hpSc23⟩ := hsc_bounds
    obtain ⟨hg2, husg2, hmasks2, _⟩ := hrel2
    obtain ⟨hpPos, _, _, _, _, hpg_sc', hpg_li, hpg_mp, _,
      _, hch_sc, hch_mp, hch_li, _, hgrps', _, _⟩ := hcommit
    have hpSc48 : pSc < 48 := by omega
    have hcnt_sub1 : cnt - 1 + 1 + 0 = cnt :=
      (Nat.add_zero _).trans (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hcnt_bds.1))
    obtain ⟨ih_mono, ih_root⟩ := ih hpSc48 (hp2 k hp)
    have hu20 : ∀ c, usageAtSc st2 c = usageAtSc st c := fun c =>
      congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 e3 _ _ _ => ⟨by rw [e2], by rw [e3]⟩))
    have hu3'_sc : usageAtSc st' sc = usageAtSc st3 sc + cnt := by
      have hb : (childG.sc == sc) = true := by rw [hch_sc]; exact beq_self_eq_true sc
      change ((st'.groups.filter (·.sc == sc)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st3 sc + cnt
      rw [hgrps', List.filter_append, List.map_append, List.sum_append,
        filter_set_eq_of_pred st3.groups hpPos pg' (·.sc == sc) (fun g => g.lastIdx + 1)
          (by rw [hpg_sc']) (by rw [hpg_li])]
      simp only [List.filter_cons, hb, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, hch_li, hcnt_sub1]
      rfl
    have hu3'_ne : ∀ c, c ≠ sc → usageAtSc st' c = usageAtSc st3 c := fun c hne => by
      have hb : (childG.sc == c) = false := by rw [hch_sc]; exact beq_false_of_ne (Ne.symm hne)
      change ((st'.groups.filter (·.sc == c)).map (fun g => g.lastIdx + 1)).sum = usageAtSc st3 c
      rw [hgrps', List.filter_append, List.map_append, List.sum_append,
        filter_set_eq_of_pred st3.groups hpPos pg' (·.sc == c) (fun g => g.lastIdx + 1)
          (by rw [hpg_sc']) (by rw [hpg_li])]
      simp [hb]; rfl
    have hmono_all : ∀ c, usageAtSc st c ≤ usageAtSc st' c := fun c => by
      have h23 := ih_mono c
      rw [hu20 c] at h23
      by_cases h : c = sc
      · subst h; rw [hu3'_sc]; exact Nat.le_trans h23 (Nat.le_add_right _ _)
      · rw [hu3'_ne c h]; exact h23
    have hslmc_3' : slottedMappedGroupCount st' = slottedMappedGroupCount st3 := by
      unfold slottedMappedGroupCount
      rw [hgrps', List.filter_append, List.length_append]
      have hset := congrArg List.length (filter_set_eq_of_pred st3.groups hpPos pg'
        (fun g => decide (g.sc < 48) && decide (0 < g.mapPages)) (fun _ => 0)
        (by rw [hpg_sc', hpg_mp]) rfl)
      simp only [List.length_map] at hset
      simp [hset, hch_mp]
    have hslp_3' : slottedRootPhysUsed st' = slottedRootPhysUsed st3 := by
      unfold slottedRootPhysUsed
      rw [hgrps', List.filter_append, List.map_append, List.sum_append,
        filter_set_eq_of_pred st3.groups hpPos pg' (fun g => decide (g.sc < 48))
          GroupDesc.physBytes (by rw [hpg_sc']) (by unfold GroupDesc.physBytes; rw [hpg_mp])]
      have hch_pb : childG.physBytes = 0 := by unfold GroupDesc.physBytes; rw [hch_mp]
      have hlt_ch : decide (childG.sc < 48) = true := by rw [hch_sc]; exact decide_eq_true hsc48
      simp [hlt_ch, hch_pb]
    have hslmc_20 : slottedMappedGroupCount st2 = slottedMappedGroupCount st :=
      hg2.filter_len_eq _ (fun _ _ _ e2 _ e4 _ _ => by rw [e2, e4])
    have hslp_20 : slottedRootPhysUsed st2 = slottedRootPhysUsed st :=
      congrArg List.sum (hg2.filter_map_eq _ _ (fun _ _ _ e2 _ e4 _ _ =>
        ⟨by rw [e2], by unfold GroupDesc.physBytes; rw [e4]⟩))
    refine ⟨hmono_all, ?_⟩
    rcases ih_root with ⟨hmc3, hsp3, hu20_3⟩ |
      ⟨rSc, cnt', pgLen, hp_le_r, hr7, hr48, hp_lt_r, hc1', hc32', hmc3, hsp3, hur3, hu20_3,
        hfull2, hinUse2, hgt2, hch2⟩
    · exact Or.inl ⟨hslmc_3'.trans (hmc3.trans hslmc_20), hslp_3'.trans (hsp3.trans hslp_20),
        fun c hc20 => (hu3'_ne c (by omega)).trans ((hu20_3 c hc20).trans (hu20 c))⟩
    · right
      have hr23 : rSc ≤ 23 := by
        by_cases hp_eq : pSc = rSc
        · omega
        · exact hp_lt_r (by omega)
      have hfull0 : ∀ g0 ∈ st.groups, g0.sc = rSc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
        intro g0 hg0 hsc0
        obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
        have hi2 : i < st2.groups.length := hg2.1.symm ▸ hi0
        have hsc2 : (st2.groups[i]'hi2).sc = rSc := (hg2.2 i hi2 hi0).2.1.trans hsc0
        obtain ⟨ha2, hf2⟩ := hfull2 _ (List.getElem_mem hi2) hsc2
        obtain ⟨hma, hmf⟩ := hmasks2 i hi2 hi0
        exact ⟨hma ▸ ha2, hmf ▸ hf2⟩
      rw [husg2, hu20 rSc] at hinUse2
      rw [husg2] at hgt2 hch2
      refine ⟨rSc, cnt', pgLen, by omega, hr7, hr48, fun _ => hr23, hc1', hc32',
        by omega, by omega,
        (hu3'_ne rSc (by omega)).trans (hur3.trans (congrArg (· + cnt') (hu20 rSc))),
        fun c hc20 hne => (hu3'_ne c (by omega)).trans ((hu20_3 c hc20 hne).trans (hu20 c)),
        hfull0, hinUse2, hgt2, ?_⟩
      rcases hch2 with hg | ⟨rfl, h28, _⟩
      · exact Or.inl hg
      · omega

end VerifiedLibraries.Mallocng.Pure

end
