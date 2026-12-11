/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.HeapP
public import VerifiedLibraries.Mallocng.Proofs.Malloc
public import VerifiedLibraries.Mallocng.Proofs.Realloc
public import VerifiedLibraries.Mallocng.Proofs.Free

/-!
# `SwissTable` Pool & Staged-Startup Predicates & Preservation (`TablePoolBase`)

Allocator-level pure predicates and `MallocngHeapP` step theorems backing `TablePool.lean`
(with zero `RustStd` dependencies):
1. `reqSwissSurplus`, `swissSurplus`, `isPoolGid`, `isPoolSmall`, `PoolSmallGroupWf`,
   `poolSmallClassCap`, `smallSpent`, and `mappedGroupCount`, together with `groupId`-`Nodup`
   subset-sum and exact-conservation lemmas (`smallSpent ≤ 344,064 + swissSurplus`).
2. Generic `MallocngHeapP` `P → Q` step theorems for `__libc_malloc_impl`, `malloc`,
   `__libc_free`, and `free`.
3. Pure preservation theorems for `InitHeapPred`, `BorrowPred`, `ModePred`, and `PoolPred`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `SwissTable` Surplus, Pool Small-Group Predicates, & List Sum Helpers -/

/-- Per-slot physical-budget surplus held by a live `.userAlloc _ req _` in group `g`. -/
def reqSwissSurplus (g : Pure.GroupDesc) (req : Nat) : Nat :=
  if g.sc < 48 then
    if req == 69640 then
      if g.sc = 44 ∧ g.lastIdx = 0 ∧ g.physBytes = 73728 ∧ g.stride < Pure.sizeClassStride 44
      then 524288 - 73728 else 524288
    else if req == 34824 then
      if g.sc = 40 ∧ g.lastIdx = 0 ∧ g.physBytes = 36864 ∧ g.stride < Pure.sizeClassStride 40
      then 262144 - 36864 else 262144
    else if req == 17416 || (g.sc == 36 && decide (req < Pure.MMAP_THRESHOLD)) then 131072
    else if req == 8712 || (g.sc == 32 && decide (8000 ≤ req)) then 65536
    else 0
  else 0

/-- Group-shape-independent upper bound on `reqSwissSurplus g req` when `g.sc = sc`. -/
def maxReqSwissSurplus (sc req : Nat) : Nat :=
  if sc < 48 then
    if req == 69640 then 524288
    else if req == 34824 then 262144
    else if req == 17416 || (sc == 36 && decide (req < Pure.MMAP_THRESHOLD)) then 131072
    else if req == 8712 || (sc == 32 && decide (8000 ≤ req)) then 65536
    else 0
  else 0

theorem reqSwissSurplus_le_max (g : Pure.GroupDesc) (req : Nat) :
    reqSwissSurplus g req ≤ maxReqSwissSurplus g.sc req := by
  unfold reqSwissSurplus maxReqSwissSurplus
  split
  · split
    · split <;> omega
    · split
      · split <;> omega
      · exact Nat.le_refl _
  · exact Nat.le_refl _

theorem reqSwissSurplus_congr {g1 g2 : Pure.GroupDesc} {req : Nat}
    (hsc : g1.sc = g2.sc) (hli : g1.lastIdx = g2.lastIdx)
    (hmp : g1.mapPages = g2.mapPages) (hstr : g1.stride = g2.stride) :
    reqSwissSurplus g1 req = reqSwissSurplus g2 req := by
  have hpb : g1.physBytes = g2.physBytes := by simp [Pure.GroupDesc.physBytes, hmp]
  unfold reqSwissSurplus
  simp only [hsc, hli, hpb, hstr]

/-- Per-`SlotStatus` surplus inside group `g`. -/
def slotSwissSurplus (g : Pure.GroupDesc) (sl : Pure.SlotStatus) : Nat :=
  match sl with
  | .userAlloc _ r _ => reqSwissSurplus g r
  | _ => 0

/-- Total `SwissTable` surplus across all live `.userAlloc` slots of `g`. -/
def groupSwissSurplus (g : Pure.GroupDesc) : Nat :=
  (g.slots.map (slotSwissSurplus g)).sum

theorem groupSwissSurplus_eq_reqs (g : Pure.GroupDesc) :
    groupSwissSurplus g = ((groupUserAllocReqs g).map (reqSwissSurplus g)).sum := by
  unfold groupSwissSurplus groupUserAllocReqs
  generalize g.slots = sls
  induction sls with
  | nil => rfl
  | cons sl rest ih =>
    cases sl <;> simp [slotSwissSurplus, ih]

theorem groupSwissSurplus_congr {g1 g2 : Pure.GroupDesc}
    (hsc : g1.sc = g2.sc) (hli : g1.lastIdx = g2.lastIdx)
    (hmp : g1.mapPages = g2.mapPages) (hstr : g1.stride = g2.stride)
    (hreqs : groupUserAllocReqs g1 = groupUserAllocReqs g2) :
    groupSwissSurplus g1 = groupSwissSurplus g2 := by
  rw [groupSwissSurplus_eq_reqs, groupSwissSurplus_eq_reqs, hreqs]
  congr 1
  exact List.map_congr_left fun r _ => reqSwissSurplus_congr hsc hli hmp hstr

/-- Total `SwissTable` surplus across `st.groups`. -/
def swissSurplus (st : Pure.MallocngState) : Nat :=
  (st.groups.map groupSwissSurplus).sum

/-- Whether `gid` belongs to the `PoolCore` group-ID ranges `[gidLo, bStart) ∪ [max gidLo bEnd, ∞)`. -/
def isPoolGid (gidLo bStart bEnd gid : Nat) : Bool :=
  decide (gidLo ≤ gid ∧ (gid < bStart ∨ bEnd ≤ gid))

/-- Whether `g` is a root `mmap` group (`0 < g.mapPages`) in `sc ≤ 36` inside `PoolCore` ranges. -/
def isPoolSmall (gidLo bStart bEnd : Nat) (g : Pure.GroupDesc) : Bool :=
  decide (0 < g.mapPages ∧ g.sc ≤ 36) && isPoolGid gidLo bStart bEnd g.groupId

/-- Structural shape of every `isPoolSmall` group created by `PoolCore` (`fastSmall = true`). -/
def PoolSmallGroupWf (g : Pure.GroupDesc) : Prop :=
  Pure.isSwissRetainedRootSc g.sc = true ∧
  g.physBytes ≤ Pure.maxSmallRootPhys g.sc ∧
  (g.sc < 32 →
    1 ≤ g.lastIdx ∧
    (g.sc % 4 = 0 ∨ g.sc % 4 = 2 → 2 ≤ g.lastIdx)) ∧
  (g.sc = 36 → 2 ≤ g.lastIdx ∨ g.physBytes ≤ 65536)

/-- Maximum number of `isPoolSmall` groups in class `r < 32` at pool tier `tier ∈ {0, 1, 2}`. -/
def poolTierMaxGroups (tier r : Nat) : Nat :=
  if tier == 0 then
    if r == 16 || r == 20 || r == 21 || r == 23 || r == 24 || r == 25 || r == 28 || r == 29 then 1
    else 0
  else if tier == 1 then
    if r == 16 || r == 20 || r == 21 || r == 23 || r == 24 || r == 25 || r == 28 || r == 29 then 2
    else 0
  else
    if r == 16 || r == 20 || r == 24 || r == 28 then 2
    else if r == 21 || r == 23 || r == 25 || r == 29 then 3
    else 0

/-- Per-class physical-byte cap on `isPoolSmall` groups for `r < 32` at `tier ∈ {0, 1, 2}`. -/
def poolTierLt32Cap (tier r : Nat) : Nat :=
  poolTierMaxGroups tier r * Pure.maxSmallRootPhys r

/-- Total `isPoolSmall` physical-byte cap (`< 32` classes plus `65,536 + 131,072` all-free `{32, 36}`). -/
def poolTierCapTotal (tier : Nat) : Nat :=
  (if tier == 0 then 94208 else if tier == 1 then 188416 else 221184) + 196608

/-- Pool physical-byte reserve held in `physExtra + smallSpent` at `tier ∈ {0, 1, 2}`. -/
def poolTierReserve (tier : Nat) : Nat :=
  344064 + 86016 * tier

theorem sum_poolTierLt32Cap_eq :
    ((List.range 32).map (poolTierLt32Cap 0)).sum = 94208 ∧
    ((List.range 32).map (poolTierLt32Cap 1)).sum = 188416 ∧
    ∀ tier, 2 ≤ tier → ((List.range 32).map (poolTierLt32Cap tier)).sum = 221184 := by
  refine ⟨by decide, by decide, fun tier ht => ?_⟩
  have heq : (List.range 32).map (poolTierLt32Cap tier) = (List.range 32).map (poolTierLt32Cap 2) := by
    refine List.map_congr_left fun r _ => ?_
    unfold poolTierLt32Cap poolTierMaxGroups
    have h0 : (tier == 0) = false := beq_false_of_ne (by omega)
    have h1 : (tier == 1) = false := beq_false_of_ne (by omega)
    simp [h0, h1]
  rw [heq]; decide

theorem poolTierCapTotal_le_reserve {tier : Nat} (ht : tier ≤ 2) :
    poolTierCapTotal tier + 28672 ≤ poolTierReserve tier := by
  unfold poolTierCapTotal poolTierReserve
  rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl <;> decide

/-- Physical bytes currently mapped in `isPoolSmall` groups. -/
def smallSpent (gidLo bStart bEnd : Nat) (st : Pure.MallocngState) : Nat :=
  ((st.groups.filter (isPoolSmall gidLo bStart bEnd)).map Pure.GroupDesc.physBytes).sum

/-- Number of root `mmap` groups (`0 < g.mapPages`) in `st.groups`. -/
def mappedGroupCount (st : Pure.MallocngState) : Nat :=
  (st.groups.filter (fun g => decide (0 < g.mapPages))).length

/-! ### Pure `sizeToClass` & `mallocPhysCost` Surplus Margin Lemmas -/

set_option maxRecDepth 200000 in
private theorem sizeToClassFromQ_lt23_of_lt102 :
    ∀ q : Fin 102, Pure.sizeToClassFromQ q.val < 23 := by
  decide

set_option maxRecDepth 200000 in
private theorem sizeToClassFromQ_lt32_of_lt511 :
    ∀ q : Fin 511, Pure.sizeToClassFromQ q.val < 32 := by
  decide

set_option maxRecDepth 200000 in
private theorem sizeToClassFromQ_lt36_of_lt1023 :
    ∀ q : Fin 1023, Pure.sizeToClassFromQ q.val < 36 := by
  decide

set_option maxRecDepth 200000 in
private theorem sizeToClassFromQ_lt38_of_lt1364 :
    ∀ q : Fin 1364, Pure.sizeToClassFromQ q.val < 38 := by
  decide

private theorem sizeToClassFromQ_ge_thresholds (q : Nat) :
    (23 ≤ Pure.sizeToClassFromQ q → 102 ≤ q) ∧
    (32 ≤ Pure.sizeToClassFromQ q → 511 ≤ q) ∧
    (36 ≤ Pure.sizeToClassFromQ q → 1023 ≤ q) ∧
    (38 ≤ Pure.sizeToClassFromQ q → 1364 ≤ q) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hlt : q < 102
    · exact absurd h (Nat.not_le_of_lt (sizeToClassFromQ_lt23_of_lt102 ⟨q, hlt⟩))
    · omega
  · by_cases hlt : q < 511
    · exact absurd h (Nat.not_le_of_lt (sizeToClassFromQ_lt32_of_lt511 ⟨q, hlt⟩))
    · omega
  · by_cases hlt : q < 1023
    · exact absurd h (Nat.not_le_of_lt (sizeToClassFromQ_lt36_of_lt1023 ⟨q, hlt⟩))
    · omega
  · by_cases hlt : q < 1364
    · exact absurd h (Nat.not_le_of_lt (sizeToClassFromQ_lt38_of_lt1364 ⟨q, hlt⟩))
    · omega

theorem sc_ge32_req_ge_8000 {req sc : Nat} (h32 : 32 ≤ sc) (hch : SlottedSizeClassChoice req sc) :
    8000 ≤ req := by
  have hstc32 : 32 ≤ Pure.sizeToClass req := by
    rcases hch with rfl | ⟨hlt32, _⟩ <;> omega
  have hq : 511 ≤ (req + 3) / 16 :=
    (sizeToClassFromQ_ge_thresholds ((req + 3) / 16)).2.1 hstc32
  omega

private theorem smallUsagePhysCap_le23_le :
    ∀ s : Fin 24, 4096 * (Pure.allocSlotMaxDepth s.val + 1) + 16384 ≤ 45056 := by
  decide

private theorem smallUsagePhysCap_lt36_le :
    ∀ s : Fin 36,
      (if s.val ≤ 23 then 4096 * (Pure.allocSlotMaxDepth s.val + 1) + 16384
       else 4096 + Pure.maxSmallRootPhys s.val) ≤ 69632 := by
  decide

private theorem smallUsagePhysCap_36_37_le :
    4096 + Pure.maxSmallRootPhys 36 = 135168 ∧
    4096 + Pure.maxSmallRootPhys 37 ≤ 167936 := by
  decide

set_option maxRecDepth 200000 in
theorem smallUsagePhysCap_add_surplus_le_mallocPhysCost {req sc : Nat}
    (_hreq1 : 1 ≤ req) (hlt : req < Pure.MMAP_THRESHOLD)
    (hsc48 : sc < 48) (hch : SlottedSizeClassChoice req sc) :
    smallUsagePhysCap sc req + maxReqSwissSurplus sc req + 86016 ≤ Pure.mallocPhysCost req := by
  have ⟨hq23, _, hq36, hq38⟩ := sizeToClassFromQ_ge_thresholds ((req + 3) / 16)
  have hstc_eq : Pure.sizeToClass req = Pure.sizeToClassFromQ ((req + 3) / 16) := rfl
  have hcap_le : smallUsagePhysCap sc req ≤
      (if sc ≤ 23 then 4096 * (Pure.allocSlotMaxDepth sc + 1) + 16384
       else 4096 + Pure.maxSmallRootPhys sc) := by
    unfold smallUsagePhysCap
    split
    · exact Nat.le_refl _
    · split
      · have hstr_le : Pure.sizeClassStride sc + 16 ≤ Pure.maxSmallRootPhys sc := by
          unfold Pure.maxSmallRootPhys Arm64.Process.pageAlignUp Arm64.Obj.pageSize
          have : ¬ sc < 7 := by omega
          have : ¬ sc ≤ 8 := by omega
          have : ¬ sc ≤ 23 := by omega
          simp only [‹¬ sc < 7›, ‹¬ sc ≤ 8›, ‹¬ sc ≤ 23›, ↓reduceIte]
          split
          · omega
          · split
            · omega
            · split <;> omega
        omega
      · exact Nat.le_refl _
  unfold Pure.mallocPhysCost maxReqSwissSurplus
  simp only [hlt, hsc48, ↓reduceIte]
  unfold Nat.min
  by_cases hr69 : req = 69640
  · subst hr69
    have h44 : Pure.sizeToClass 69640 = 44 := by decide
    have hsc44 : sc = 44 :=
      hch.elim (fun h => h.trans h44) (fun ⟨h32, _⟩ => by rw [h44] at h32; omega)
    subst hsc44; have hc44 : smallUsagePhysCap 44 69640 = 77824 := by decide
    rw [hc44]; simp
  · by_cases hr34 : req = 34824
    · subst hr34
      have h40 : Pure.sizeToClass 34824 = 40 := by decide
      have hsc40 : sc = 40 :=
        hch.elim (fun h => h.trans h40) (fun ⟨h32, _⟩ => by rw [h40] at h32; omega)
      subst hsc40; have hc40 : smallUsagePhysCap 40 34824 = 40960 := by decide
      have : (34824 == 69640) = false := by decide
      rw [hc40, this]; simp
    · by_cases hr17 : req = 17416
      · subst hr17
        have h36 : Pure.sizeToClass 17416 = 36 := by decide
        have hsc36 : sc = 36 :=
          hch.elim (fun h => h.trans h36) (fun ⟨h32, _⟩ => by rw [h36] at h32; omega)
        subst hsc36; have hc36 : smallUsagePhysCap 36 17416 = 135168 := by decide
        have h1 : (17416 == 69640) = false := by decide
        have h2 : (17416 == 34824) = false := by decide
        rw [hc36, h1, h2]; simp
      · by_cases hr87 : req = 8712
        · subst hr87
          have h32 : Pure.sizeToClass 8712 = 32 := by decide
          have hsc32 : sc = 32 :=
            hch.elim (fun h => h.trans h32) (fun ⟨h32', _⟩ => by rw [h32] at h32'; omega)
          subst hsc32; have hc32 : smallUsagePhysCap 32 8712 = 69632 := by decide
          have h1 : (8712 == 69640) = false := by decide
          have h2 : (8712 == 34824) = false := by decide
          have h3 : (8712 == 17416) = false := by decide
          rw [hc32, h1, h2, h3]; simp
        · rw [beq_false_of_ne hr69, beq_false_of_ne hr34, beq_false_of_ne hr17, beq_false_of_ne hr87]
          simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte]
          by_cases hle23 : sc ≤ 23
          · have hc23 : smallUsagePhysCap sc req ≤ 45056 := by
              have hb := smallUsagePhysCap_le23_le ⟨sc, by omega⟩
              dsimp only at hb
              simp only [hle23, ↓reduceIte] at hcap_le; omega
            have h1 : (sc == 36) = false := beq_false_of_ne (by omega)
            have h2 : (sc == 32) = false := beq_false_of_ne (by omega)
            rw [h1, h2]; simp; omega
          · by_cases hlt36 : sc < 36
            · have hstc23 : 23 ≤ Pure.sizeToClass req := by
                rcases hch with rfl | ⟨_, _, _, rfl⟩ <;> omega
              have hq_ge : 102 ≤ (req + 3) / 16 := hq23 (by rw [← hstc_eq]; exact hstc23)
              have hc36 : smallUsagePhysCap sc req ≤ 69632 :=
                Nat.le_trans hcap_le (smallUsagePhysCap_lt36_le ⟨sc, hlt36⟩)
              have h1 : (sc == 36) = false := beq_false_of_ne (by omega)
              rw [h1]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              split
              · rename_i h8; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h8; omega
              · omega
            · by_cases hsc36 : sc = 36
              · subst hsc36
                have hstc36 : Pure.sizeToClass req = 36 :=
                  hch.elim (fun h => h.symm) (fun ⟨h32, _⟩ => by omega)
                have hq_ge : 1023 ≤ (req + 3) / 16 := hq36 (by rw [← hstc_eq, hstc36]; omega)
                have hc : smallUsagePhysCap 36 req ≤ 135168 := by
                  have := smallUsagePhysCap_36_37_le.1; simp at hcap_le; omega
                simp; omega
              · by_cases hsc37 : sc = 37
                · subst hsc37
                  have hstc37 : Pure.sizeToClass req = 37 :=
                    hch.elim (fun h => h.symm) (fun ⟨h32, _⟩ => by omega)
                  have hq_ge : 1023 ≤ (req + 3) / 16 := hq36 (by rw [← hstc_eq, hstc37]; omega)
                  have hc : smallUsagePhysCap 37 req ≤ 167936 := by
                    have := smallUsagePhysCap_36_37_le.2; simp at hcap_le; omega
                  have h1 : (37 == 36) = false := by decide
                  have h2 : (37 == 32) = false := by decide
                  rw [h1, h2]; simp; omega
                · have hstc38 : 38 ≤ Pure.sizeToClass req := by
                    rcases hch with rfl | ⟨h32, _⟩ <;> omega
                  have hq_ge : 1364 ≤ (req + 3) / 16 := hq38 (by rw [← hstc_eq]; exact hstc38)
                  have hmax := Pure.maxSmallRootPhys_le_921600 hsc48
                  have hc : smallUsagePhysCap sc req ≤ 925696 := by
                    simp only [hle23, ↓reduceIte] at hcap_le; omega
                  have h1 : (sc == 36) = false := beq_false_of_ne (by omega)
                  have h2 : (sc == 32) = false := beq_false_of_ne (by omega)
                  rw [h1, h2]; simp; omega

theorem reqSwissSurplus_inPlace_le {g : Pure.GroupDesc} {oldReq newReq : Nat}
    (_h1 : 1 ≤ newReq) (_hle : oldReq ≤ newReq) (hlt : newReq < Pure.MMAP_THRESHOLD) :
    reqSwissSurplus g newReq ≤ reqSwissSurplus g oldReq + Pure.mallocPhysCost newReq := by
  have h1 : reqSwissSurplus g newReq ≤ maxReqSwissSurplus g.sc newReq :=
    reqSwissSurplus_le_max g newReq
  have h2 : maxReqSwissSurplus g.sc newReq ≤ Pure.mallocPhysCost newReq := by
    unfold maxReqSwissSurplus Pure.mallocPhysCost
    simp only [hlt, ↓reduceIte]
    unfold Nat.min
    split
    · split
      · rename_i heq; rw [beq_iff_eq.mp heq]; decide
      · split
        · rename_i heq; rw [beq_iff_eq.mp heq]; decide
        · split
          · omega
          · split <;> omega
    · omega
  omega

/-! ### `groupId`-`Nodup` List Sum & Subset-Sum Lemmas -/

theorem sum_map_set_eq {α : Type} (xs : List α) {i : Nat} (hi : i < xs.length)
    (v : α) (f : α → Nat) :
    ((xs.set i v).map f).sum + f (xs[i]'hi) = (xs.map f).sum + f v := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x tl ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero]
      omega
    | succ j =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih (Nat.lt_of_succ_lt_succ hi)
      omega

theorem sum_filter_partition {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    (xs.map f).sum = ((xs.filter p).map f).sum + ((xs.filter (fun x => !p x)).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
    cases p x <;> simp <;> omega

theorem sum_le_of_pointwise {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have htl := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem nodup_erase_first_sum {α : Type} {k : α → Nat} (f : α → Nat) :
    ∀ {ys : List α} {a : α}, a ∈ ys →
      ∃ ys' : List α,
        (ys.map f).sum = f a + (ys'.map f).sum ∧
        (∀ z ∈ ys, k z ≠ k a → z ∈ ys') := by
  intro ys a ha
  induction ys with
  | nil => nomatch ha
  | cons y tl ih =>
    rw [List.mem_cons] at ha
    rcases ha with rfl | htl
    · exact ⟨tl, rfl, fun z hz hne => by
        rw [List.mem_cons] at hz
        exact hz.resolve_left (fun heq => hne (heq ▸ rfl))⟩
    · obtain ⟨tl', hsum, hmem⟩ := ih htl
      refine ⟨y :: tl', ?_, fun z hz hne => ?_⟩
      · simp only [List.map_cons, List.sum_cons, hsum]; omega
      · rw [List.mem_cons] at hz ⊢
        exact hz.imp id (fun h => hmem z h hne)

/-- Generic subset-sum inequality on `k`-`Nodup` lists: if every element `x ∈ xs` with `f x > 0`
    matches some `y ∈ ys` with `k x = k y` and `f x ≤ g y`, then `(xs.map f).sum ≤ (ys.map g).sum`. -/
theorem nodup_map_sum_le {α β : Type} (k1 : α → Nat) (k2 : β → Nat)
    (f : α → Nat) (g : β → Nat) {xs : List α} {ys : List β}
    (hnd : (xs.map k1).Nodup)
    (hmatch : ∀ x ∈ xs, 0 < f x → ∃ y ∈ ys, k1 x = k2 y ∧ f x ≤ g y) :
    (xs.map f).sum ≤ (ys.map g).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hfx : 0 < f x
    · obtain ⟨y, hy, hkxy, hfg⟩ := hmatch x (List.mem_cons_self ..) hfx
      obtain ⟨ys', hsum_y, hmem_y⟩ := nodup_erase_first_sum (k := k2) g hy
      have htl_le : (tl.map f).sum ≤ (ys'.map g).sum := by
        refine ih hnd.2 fun z hz hfz => ?_
        obtain ⟨w, hw, hzw, hfg_z⟩ := hmatch z (List.mem_cons_of_mem x hz) hfz
        have hne : k2 w ≠ k2 y := fun heq =>
          hnd.1 (by rw [hkxy, ← heq, ← hzw]; exact List.mem_map_of_mem hz)
        exact ⟨w, hmem_y w hw hne, hzw, hfg_z⟩
      rw [hsum_y]; omega
    · have h0 : f x = 0 := by omega
      rw [h0, Nat.zero_add]
      exact ih hnd.2 fun z hz hfz => hmatch z (List.mem_cons_of_mem x hz) hfz

theorem nodup_filter_length_le {α β : Type} (k1 : α → Nat) (k2 : β → Nat)
    (p1 : α → Bool) (p2 : β → Bool) {xs : List α} {ys : List β}
    (hnd : (xs.map k1).Nodup)
    (hmatch : ∀ x ∈ xs, p1 x = true → ∃ y ∈ ys, k1 x = k2 y ∧ p2 y = true) :
    (xs.filter p1).length ≤ (ys.filter p2).length := by
  have hl : ∀ {γ} (zs : List γ) (p : γ → Bool),
      (zs.filter p).length = (zs.map (fun z => if p z then 1 else 0)).sum := by
    intro γ zs p
    induction zs with
    | nil => rfl
    | cons z tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases p z <;> simp [ih] <;> omega
  rw [hl xs p1, hl ys p2]
  refine nodup_map_sum_le k1 k2 _ _ hnd fun x hx hpos => ?_
  split at hpos
  · rename_i hpx
    obtain ⟨y, hy, hk, hpy⟩ := hmatch x hx hpx
    exact ⟨y, hy, hk, by simp [hpx, hpy]⟩
  · omega

theorem nodup_filter_sum_le {gs' gs : List Pure.GroupDesc}
    (p' p : Pure.GroupDesc → Bool) (f' f : Pure.GroupDesc → Nat)
    (hnd : (gs'.map Pure.GroupDesc.groupId).Nodup)
    (hmatch : ∀ g' ∈ gs', p' g' = true → 0 < f' g' →
      ∃ g ∈ gs, g'.groupId = g.groupId ∧ p g = true ∧ f' g' ≤ f g) :
    ((gs'.filter p').map f').sum ≤ ((gs.filter p).map f).sum := by
  have hf : ∀ (xs : List Pure.GroupDesc) (q : Pure.GroupDesc → Bool) (h : Pure.GroupDesc → Nat),
      ((xs.filter q).map h).sum = (xs.map (fun x => if q x then h x else 0)).sum := by
    intro xs q h
    induction xs with
    | nil => rfl
    | cons x tl ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases q x <;> simp [ih]
  rw [hf gs' p' f', hf gs p f]
  refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _ hnd fun g' hg' hpos => ?_
  split at hpos
  · rename_i hp'
    obtain ⟨g, hg, hid, hp, hle⟩ := hmatch g' hg' hp' hpos
    exact ⟨g, hg, hid, by simp [hp', hp]; exact hle⟩
  · omega

theorem inv_groupId_nodup {st : Pure.MallocngState} (hinv : Pure.MallocngStateInv st) :
    (st.groups.map Pure.GroupDesc.groupId).Nodup :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem nodup_groupId_filter {gs : List Pure.GroupDesc} (q : Pure.GroupDesc → Bool)
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) :
    ((gs.filter q).map Pure.GroupDesc.groupId).Nodup := by
  induction gs with
  | nil => simp
  | cons x tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => hnd.1 (by
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact he ▸ List.mem_map_of_mem (List.mem_filter.mp hy).1), ih hnd.2⟩
    · exact ih hnd.2

/-! ## 2. `CommonStructWf`, `smallSpent` Pool Bounds, & Empty-Slot Class Tightening -/

/-- Structural heap invariant shared by `InitHeapPred`, `PoolPred`, and `BorrowPred`:
    `PoolStructInv` plus request lower bounds on `32 ≤ sc` (`≥ 8000`) and `sc = MMAP_SC` (`≥ MMAP_THRESHOLD`). -/
def CommonStructWf (st : Pure.MallocngState) : Prop :=
  Pure.PoolStructInv st ∧
  (∀ g ∈ st.groups, 32 ≤ g.sc → ∀ r0 ∈ groupUserAllocReqs g, 8000 ≤ r0) ∧
  (∀ g ∈ st.groups, g.sc = Pure.MMAP_SC → ∀ r0 ∈ groupUserAllocReqs g, Pure.MMAP_THRESHOLD ≤ r0)

theorem mem_groupUserAllocReqs_of_slot {g : Pure.GroupDesc} {aid r0 off : Nat}
    (hsl : Pure.SlotStatus.userAlloc aid r0 off ∈ g.slots) :
    r0 ∈ groupUserAllocReqs g := by
  unfold groupUserAllocReqs
  exact List.mem_filterMap.mpr ⟨.userAlloc aid r0 off, hsl, rfl⟩

theorem commonStructWf_empty (brk0 : BitVec 64) : CommonStructWf (Pure.MallocngState.empty brk0) := by
  refine ⟨Pure.PoolStructInv_empty brk0, ?_, ?_⟩
  · intro _ hg; nomatch hg
  · intro _ hg; nomatch hg

theorem sum_disjoint_classes (N : Nat) (gs : List Pure.GroupDesc) (f : Pure.GroupDesc → Nat)
    (hscN : ∀ g ∈ gs, g.sc < N) :
    (gs.map f).sum = ((List.range N).map (fun r => ((gs.filter (·.sc == r)).map f).sum)).sum := by
  induction gs with
  | nil =>
    have hz : ∀ n, ((List.range n).map (fun _ : Nat => 0)).sum = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ m ihm => simp [List.range_succ, ihm]
    simpa using (hz N).symm
  | cons g tl ih =>
    have hgN : g.sc < N := hscN g (List.mem_cons_self ..)
    have htl := ih (fun x hx => hscN x (List.mem_cons_of_mem g hx))
    simp only [List.map_cons, List.sum_cons, htl]
    have hsplit : ∀ n : Nat, g.sc < n →
        ((List.range n).map (fun r => (((g :: tl).filter (·.sc == r)).map f).sum)).sum =
          f g + ((List.range n).map (fun r => ((tl.filter (·.sc == r)).map f).sum)).sum := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        by_cases heq : g.sc = m
        · subst heq
          have hnot : ∀ r ∈ List.range g.sc, ((g :: tl).filter (·.sc == r)) = tl.filter (·.sc == r) := by
            intro r hr
            have hne : (g.sc == r) = false := beq_false_of_ne (by have := List.mem_range.mp hr; omega)
            simp [hne]
          have hcong : (List.range g.sc).map (fun r => (((g :: tl).filter (·.sc == r)).map f).sum) =
              (List.range g.sc).map (fun r => ((tl.filter (·.sc == r)).map f).sum) :=
            List.map_congr_left fun r hr => by rw [hnot r hr]
          rw [hcong]; simp; omega
        · rw [ihm (by omega)]
          simp [beq_false_of_ne heq]; omega
    exact (hsplit N hgN).symm

private theorem fullSlotMask32_ne_zero :
    ∀ li : Fin 32, (0#32 == Pure.fullSlotMask32 li.val) = false := by
  decide

private theorem isAllFree_false_of_masks_zero {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hg : g ∈ st.groups)
    (hav0 : g.availMask = 0#32) (hfm0 : g.freedMask = 0#32) :
    g.isAllFree = false := by
  have hli32 : g.lastIdx < 32 := (inv_groups_wf hinv g hg).2.2.2.2.2.1
  unfold Pure.GroupDesc.isAllFree
  rw [hav0, hfm0, show (0#32 ||| 0#32) = 0#32 from rfl]
  exact fullSlotMask32_ne_zero ⟨g.lastIdx, hli32⟩

private theorem nonFreeCount_eq_slots_of_masks_zero {st : Pure.MallocngState} {g : Pure.GroupDesc}
    (hinv : Pure.MallocngStateInv st) (hg : g ∈ st.groups)
    (hav0 : g.availMask = 0#32) (hfm0 : g.freedMask = 0#32) :
    g.nonFreeCount = g.lastIdx + 1 := by
  have hgw := inv_groups_wf hinv g hg
  have hsl_len : g.slots.length = g.lastIdx + 1 := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1 : ∀ sl ∈ g.slots, Pure.slotNonFreeCount sl = 1 := by
    intro sl hsl_mem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
    have hbit_iff := Pure.GroupWf.slot_free_iff_mask_bit hgw hidx
    have hfalse : (g.freedMask ||| g.availMask).getLsbD idx = false := by rw [hav0, hfm0]; simp
    cases hsl : g.slots[idx]'hidx with
    | free _ => rw [hsl] at hbit_iff; have ht := hbit_iff.mpr trivial; rw [hfalse] at ht; nomatch ht
    | userAlloc _ _ _ => rfl
    | nestedGroup _ _ _ => rfl
  unfold Pure.GroupDesc.nonFreeCount
  rw [← hsl_len]
  generalize g.slots = sls at h1
  induction sls with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, h1 x (List.mem_cons_self ..),
      ih (fun y hy => h1 y (List.mem_cons_of_mem x hy)), List.length_cons]
    omega

theorem usage_lt_eight_of_masks_zero {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hsl5 : Pure.slottedUserAllocCount st ≤ 5)
    {c : Nat} (hc : c < 48)
    (hall0 : ∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    (st.usageByClass.getD c 0#64).toNat < 8 := by
  rw [hp.usage_sum c hc]
  have heq : (st.groups.filter (·.sc == c)).map (fun g => g.lastIdx + 1) =
      (st.groups.filter (·.sc == c)).map Pure.GroupDesc.nonFreeCount := by
    refine List.map_congr_left fun g hg_f => ?_
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_sc := beq_iff_eq.mp (List.mem_filter.mp hg_f).2
    obtain ⟨hav, hfm⟩ := hall0 g hg_mem hg_sc
    exact (nonFreeCount_eq_slots_of_masks_zero hinv hg_mem hav hfm).symm
  have hsum := Pure.nonFreeCount_sum_le hinv hp hc
  rw [heq]
  omega

theorem slots_after_le_of_masks_zero {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    {r : Nat} (hr : r < 48) (gidLo : Nat)
    (hall0 : ∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    ((st.groups.filter (fun g => (g.sc == r) && decide (gidLo ≤ g.groupId))).map
      (fun g => g.lastIdx + 1)).sum ≤ Pure.slottedUserAllocCountAfter st gidLo := by
  have heq :
      (st.groups.filter (fun g => (g.sc == r) && decide (gidLo ≤ g.groupId))).map (fun g => g.lastIdx + 1) =
      (st.groups.filter (fun g => (g.sc == r) && decide (gidLo ≤ g.groupId))).map Pure.GroupDesc.nonFreeCount := by
    refine List.map_congr_left fun g hg_f => ?_
    have hg_mem := (List.mem_filter.mp hg_f).1
    have hg_cond := (List.mem_filter.mp hg_f).2
    rw [Bool.and_eq_true, beq_iff_eq] at hg_cond
    obtain ⟨hav, hfm⟩ := hall0 g hg_mem hg_cond.1
    exact (nonFreeCount_eq_slots_of_masks_zero hinv hg_mem hav hfm).symm
  rw [heq]
  exact Pure.nonFreeCount_sum_after_le hinv hp hr gidLo

theorem mem_le_sum {xs : List Nat} {v : Nat} (hv : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => nomatch hv
  | cons x tl ih =>
    rw [List.mem_cons] at hv
    simp only [List.sum_cons]
    rcases hv with rfl | h
    · omega
    · have := ih h
      omega

theorem sum_physBytes_le_len_mul_cap {gs : List Pure.GroupDesc} {cap : Nat}
    (hall : ∀ x ∈ gs, x.physBytes ≤ cap) :
    (gs.map Pure.GroupDesc.physBytes).sum ≤ gs.length * cap := by
  induction gs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
    have hx := hall x (List.mem_cons_self ..)
    have htl := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
    omega

theorem poolSmall_slots_len_bound {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    {k cap r : Nat} (hr : r < 48)
    (hall0 : ∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32)
    (p : Pure.GroupDesc → Bool)
    (hp_imp : ∀ g ∈ st.groups, p g = true →
      g.sc = r ∧ k ≤ g.lastIdx + 1 ∧ g.physBytes ≤ cap) :
    k * (st.groups.filter p).length ≤ Pure.slottedUserAllocCount st ∧
    (((st.groups.filter p).map Pure.GroupDesc.physBytes).sum ≤ (st.groups.filter p).length * cap) := by
  have hsum := slots_after_le_of_masks_zero hinv hp hr 0 hall0
  rw [Pure.slottedUserAllocCountAfter_zero] at hsum
  let gs := st.groups.filter p
  have h1 : k * gs.length ≤ (gs.map (fun g => g.lastIdx + 1)).sum := by
    have haux : ∀ xs : List Pure.GroupDesc, (∀ x ∈ xs, k ≤ x.lastIdx + 1) →
        k * xs.length ≤ (xs.map (fun x => x.lastIdx + 1)).sum := by
      intro xs hall; induction xs with
      | nil => simp
      | cons x tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ]
        have hx := hall x (List.mem_cons_self ..)
        have htl := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
        omega
    exact haux gs fun x hx => (hp_imp x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2).2.1
  have h2 : (gs.map (fun g => g.lastIdx + 1)).sum ≤
      ((st.groups.filter (fun x => (x.sc == r) && decide (0 ≤ x.groupId))).map
        (fun x => x.lastIdx + 1)).sum := by
    refine nodup_filter_sum_le p (fun x => (x.sc == r) && decide (0 ≤ x.groupId))
      (fun x => x.lastIdx + 1) (fun x => x.lastIdx + 1)
      (inv_groupId_nodup hinv) fun g hg hpg _ => ?_
    obtain ⟨hsc, _⟩ := hp_imp g hg hpg
    exact ⟨g, hg, rfl, by simp [hsc], Nat.le_refl _⟩
  dsimp only [gs] at h1 h2
  exact ⟨by omega, sum_physBytes_le_len_mul_cap fun x hx =>
    (hp_imp x (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2).2.2⟩

/-- Per-class `isPoolSmall` group-count invariant for `r < 32` at `tier ∈ {0, 1, 2}`. -/
def PoolTierCountsOk (tier gidLo bStart bEnd : Nat) (st : Pure.MallocngState) : Prop :=
  ∀ r < 32,
    (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length ≤
      poolTierMaxGroups tier r

/-- Maximum `slottedUserAllocCount st` prior to `malloc_table_ok` (`lt ≤ 1`) at `tier ∈ {0, 1, 2}`. -/
def poolTierPreTableSlottedMax (tier : Nat) : Nat :=
  if tier == 0 then 1 else if tier == 1 then 3 else 4

theorem poolSmall_lt32_tight_of_masks_zero {st : Pure.MallocngState}
    {tier gidLo bStart bEnd r : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (htier : tier ≤ 2) (hr32 : r < 32) (hret : Pure.isSwissRetainedRootSc r = true)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hsl : Pure.slottedUserAllocCount st ≤ poolTierPreTableSlottedMax tier)
    (hall0 : ∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) :
    (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length + 1 ≤
      poolTierMaxGroups tier r ∧
    ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).map
      Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤ poolTierLt32Cap tier r := by
  have hcases : (r = 16 ∨ r = 20 ∨ r = 24 ∨ r = 28) ∨ (r = 21 ∨ r = 23 ∨ r = 25 ∨ r = 29) := by
    have hf : ∀ s : Fin 32, Pure.isSwissRetainedRootSc s.val = true →
        (s.val = 16 ∨ s.val = 20 ∨ s.val = 24 ∨ s.val = 28) ∨
        (s.val = 21 ∨ s.val = 23 ∨ s.val = 25 ∨ s.val = 29) := by decide
    exact hf ⟨r, hr32⟩ hret
  rcases hcases with heven | hodd
  · obtain ⟨hlen3, hpb_le⟩ := poolSmall_slots_len_bound (k := 3) (cap := Pure.maxSmallRootPhys r)
      hinv hp (by omega) hall0 (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      fun g hg hpg => by
        rw [Bool.and_eq_true, beq_iff_eq] at hpg
        obtain ⟨_, hpb, hlt, _⟩ := hwf g hg hpg.1
        have hmod : g.sc % 4 = 0 := by rw [hpg.2]; rcases heven with rfl | rfl | rfl | rfl <;> rfl
        have h2 := (hlt (hpg.2 ▸ hr32)).2 (Or.inl hmod)
        exact ⟨hpg.2, by omega, hpg.2 ▸ hpb⟩
    have hmax : poolTierMaxGroups tier r = (if tier == 0 then 1 else 2) := by
      rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl <;>
        rcases heven with rfl | rfl | rfl | rfl <;> decide
    have hlen_lt : (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length + 1 ≤
        poolTierMaxGroups tier r := by
      rw [hmax]
      unfold poolTierPreTableSlottedMax at hsl
      rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl
      · change Pure.slottedUserAllocCount st ≤ 1 at hsl
        change _ + 1 ≤ 1; omega
      · change Pure.slottedUserAllocCount st ≤ 3 at hsl
        change _ + 1 ≤ 2; omega
      · change Pure.slottedUserAllocCount st ≤ 4 at hsl
        change _ + 1 ≤ 2; omega
    refine ⟨hlen_lt, ?_⟩
    unfold poolTierLt32Cap
    have hmul := Nat.mul_le_mul_right (Pure.maxSmallRootPhys r) hlen_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  · obtain ⟨hlen2, hpb_le⟩ := poolSmall_slots_len_bound (k := 2) (cap := Pure.maxSmallRootPhys r)
      hinv hp (by omega) hall0 (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))
      fun g hg hpg => by
        rw [Bool.and_eq_true, beq_iff_eq] at hpg
        obtain ⟨_, hpb, hlt, _⟩ := hwf g hg hpg.1
        have h1 := (hlt (hpg.2 ▸ hr32)).1
        exact ⟨hpg.2, by omega, hpg.2 ▸ hpb⟩
    have hmax : poolTierMaxGroups tier r = (if tier == 0 then 1 else if tier == 1 then 2 else 3) := by
      rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl <;>
        rcases hodd with rfl | rfl | rfl | rfl <;> decide
    have hlen_lt : (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).length + 1 ≤
        poolTierMaxGroups tier r := by
      rw [hmax]
      unfold poolTierPreTableSlottedMax at hsl
      rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl
      · change Pure.slottedUserAllocCount st ≤ 1 at hsl
        change _ + 1 ≤ 1; omega
      · change Pure.slottedUserAllocCount st ≤ 2 + 1 at hsl
        change _ + 1 ≤ 2; omega
      · change Pure.slottedUserAllocCount st ≤ 4 at hsl
        change _ + 1 ≤ 3; omega
    refine ⟨hlen_lt, ?_⟩
    unfold poolTierLt32Cap
    have hmul := Nat.mul_le_mul_right (Pure.maxSmallRootPhys r) hlen_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega

private theorem allFree_class_sum_le {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (c cap : Nat) (p : Pure.GroupDesc → Bool)
    (hp_imp : ∀ g ∈ st.groups, p g = true → g.sc = c ∧ g.physBytes ≤ cap) :
    (((st.groups.filter p).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum ≤ cap ∧
    ((∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (((st.groups.filter p).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum = 0) := by
  let af := (st.groups.filter p).filter Pure.GroupDesc.isAllFree
  have hnd : (af.map Pure.GroupDesc.groupId).Nodup :=
    nodup_groupId_filter _ (nodup_groupId_filter _ (inv_groupId_nodup hinv))
  refine ⟨?_, fun hall0 => ?_⟩
  · change (af.map Pure.GroupDesc.physBytes).sum ≤ cap
    cases hl : af with
    | nil => simp
    | cons a rest =>
      have ha_in : a ∈ af := by rw [hl]; exact List.mem_cons_self ..
      have ha1 := (List.mem_filter.mp ha_in).1
      have ha_mem := (List.mem_filter.mp ha1).1
      obtain ⟨ha_sc, ha_pb⟩ := hp_imp a ha_mem (List.mem_filter.mp ha1).2
      cases rest with
      | nil => simpa using ha_pb
      | cons b _ =>
        exfalso
        have hb_in : b ∈ af := by rw [hl]; exact List.mem_cons_of_mem a (List.mem_cons_self ..)
        have hb1 := (List.mem_filter.mp hb_in).1
        have hb_mem := (List.mem_filter.mp hb1).1
        obtain ⟨hb_sc, _⟩ := hp_imp b hb_mem (List.mem_filter.mp hb1).2
        have hid_eq := (hp.all_free_ring a ha_mem (List.mem_filter.mp ha_in).2).2.2.2.2.2
          b hb_mem (List.mem_filter.mp hb_in).2 (hb_sc.trans ha_sc.symm)
        rw [hl, List.map_cons, List.map_cons, List.nodup_cons] at hnd
        exact hnd.1 (hid_eq ▸ List.mem_cons_self ..)
  · change (af.map Pure.GroupDesc.physBytes).sum = 0
    cases hl : af with
    | nil => rfl
    | cons a _ =>
      exfalso
      have ha_in : a ∈ af := by rw [hl]; exact List.mem_cons_self ..
      have ha1 := (List.mem_filter.mp ha_in).1
      have ha_mem := (List.mem_filter.mp ha1).1
      obtain ⟨ha_sc, _⟩ := hp_imp a ha_mem (List.mem_filter.mp ha1).2
      obtain ⟨hav, hfm⟩ := hall0 a ha_mem ha_sc
      have hfalse := isAllFree_false_of_masks_zero hinv ha_mem hav hfm
      rw [(List.mem_filter.mp ha_in).2] at hfalse
      nomatch hfalse

private theorem med_nonAllFree_sum_le_surplus {st : Pure.MallocngState}
    {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g) :
    (((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && !decide (g.sc < 32))).filter
      (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum ≤ swissSurplus st := by
  let naf := (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && !decide (g.sc < 32))).filter
    (fun g => !g.isAllFree)
  have h1 : (naf.map Pure.GroupDesc.physBytes).sum ≤ (naf.map groupSwissSurplus).sum := by
    refine sum_le_of_pointwise fun g hg => ?_
    have hg1 := (List.mem_filter.mp hg).1
    have hg_naf : g.isAllFree = false := by simpa using (List.mem_filter.mp hg).2
    have hg_mem := (List.mem_filter.mp hg1).1
    have hgc := (List.mem_filter.mp hg1).2
    rw [Bool.and_eq_true] at hgc
    have hg_ps := hgc.1
    have hg_ge32 : 32 ≤ g.sc := by simpa using hgc.2
    obtain ⟨hret, hg_pb, _, hg_36⟩ := hwf g hg_mem hg_ps
    have hsc_or : g.sc = 32 ∨ g.sc = 36 := by
      have hg_le36 : g.sc ≤ 36 := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hg_ps; exact hg_ps.1.2
      have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
          s.val = 32 ∨ s.val = 36 := by decide
      exact hf ⟨g.sc, by omega⟩ hg_ge32 hret
    have hgw := inv_groups_wf hinv g hg_mem
    obtain ⟨sl, hsl_mem, hsl_nf⟩ := (Pure.GroupDesc.isAllFree_eq_false_iff hgw).mp hg_naf
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
    have hsl_wf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    cases hslot : g.slots[idx]'hidx with
    | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
    | nestedGroup _ _ _ =>
      exfalso; rw [hslot] at hsl_wf
      obtain ⟨_, _, _, _, cg, hcg_mem, _, _, _, hcg_par, _⟩ := hsl_wf
      have := (hcw.1.nested_gid_lt cg hcg_mem g hg_mem idx hcg_par).2; omega
    | userAlloc aid r0 off =>
      rw [hslot] at hsl_wf
      have hmp_pos : 0 < g.mapPages := by
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hg_ps; exact hg_ps.1.1
      have hstr_fit := (hgw.2.2.2.2.2.2.2.2.2.2.2.1 hmp_pos).2.2.2.1
      have hr0_fit : 16 * off + r0 + 4 ≤ g.stride := hsl_wf.2.2.2.1
      have hmem_sur : slotSwissSurplus g (g.slots[idx]'hidx) ≤ groupSwissSurplus g := by
        unfold groupSwissSurplus; exact mem_le_sum (List.mem_map_of_mem (List.getElem_mem hidx))
      rw [hslot, slotSwissSurplus] at hmem_sur
      rcases hsc_or with h32 | h36
      · have hr0_8000 : 8000 ≤ r0 := hcw.2.1 g hg_mem (by omega) r0
          (mem_groupUserAllocReqs_of_slot (hslot ▸ List.getElem_mem hidx))
        have hpb32 : g.physBytes ≤ 65536 := by
          rw [h32] at hg_pb; exact Nat.le_trans hg_pb (by decide)
        have hsur_ge : 65536 ≤ reqSwissSurplus g r0 := by
          unfold reqSwissSurplus
          have hlt48 : g.sc < 48 := by omega
          simp only [hlt48, ↓reduceIte]
          split
          · split <;> omega
          · split
            · split <;> omega
            · split
              · omega
              · have hcond : (r0 == 8712 || (g.sc == 32 && decide (8000 ≤ r0))) = true := by
                  simp [h32, hr0_8000]
                simp [hcond]
        omega
      · have hpb36 : g.physBytes ≤ 131072 := by
          rw [h36] at hg_pb; exact Nat.le_trans hg_pb (by decide)
        have hr0_lt : r0 < Pure.MMAP_THRESHOLD := by
          dsimp only [Pure.GroupDesc.physBytes] at hpb36 hg_36
          dsimp only [Pure.MMAP_THRESHOLD]
          rcases hg_36 h36 with hli2 | hpb65 <;>
            (have : (1 + 0) * g.stride ≤ (g.lastIdx + 1) * g.stride :=
               Nat.mul_le_mul_right _ (by omega)
             try (have : 3 * g.stride ≤ (g.lastIdx + 1) * g.stride :=
                    Nat.mul_le_mul_right _ (by omega))
             omega)
        have hsur_ge : 131072 ≤ reqSwissSurplus g r0 := by
          unfold reqSwissSurplus
          have hlt48 : g.sc < 48 := by omega
          simp only [hlt48, ↓reduceIte]
          split
          · split <;> omega
          · split
            · split <;> omega
            · have hcond : (r0 == 17416 || (g.sc == 36 && decide (r0 < Pure.MMAP_THRESHOLD))) = true := by
                simp [h36, hr0_lt]
              simp [hcond]
        omega
  have h2 : (naf.map groupSwissSurplus).sum ≤ swissSurplus st := by
    unfold swissSurplus
    refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _
      (nodup_groupId_filter _ (nodup_groupId_filter _ (inv_groupId_nodup hinv))) fun g hg _ => ?_
    exact ⟨g, (List.mem_filter.mp (List.mem_filter.mp hg).1).1, rfl, Nat.le_refl _⟩
  exact Nat.le_trans h1 h2
/-- Key global pool-overhead theorem across all 3 tiers (`tier ≤ 2`):
    `smallSpent ≤ poolTierCapTotal tier + swissSurplus`, and when class `r ≤ 36`
    (`isSwissRetainedRootSc r = true`) has `0` free/freed slots (`hall0`) and
    `slottedUserAllocCount st ≤ poolTierPreTableSlottedMax tier`, at least `maxSmallRootPhys r`
    of `poolTierCapTotal tier` is unused. -/
theorem smallSpent_le_tierCap_add_surplus {st : Pure.MallocngState}
    {tier gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (htier : tier ≤ 2)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolTierCountsOk tier gidLo bStart bEnd st) :
    smallSpent gidLo bStart bEnd st ≤ poolTierCapTotal tier + swissSurplus st ∧
    (∀ r ≤ 36, Pure.isSwissRetainedRootSc r = true →
      Pure.slottedUserAllocCount st ≤ poolTierPreTableSlottedMax tier →
      (∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      smallSpent gidLo bStart bEnd st + Pure.maxSmallRootPhys r ≤
        poolTierCapTotal tier + swissSurplus st) := by
  let ps := st.groups.filter (isPoolSmall gidLo bStart bEnd)
  have hpart32 := sum_filter_partition ps (fun g => decide (g.sc < 32)) Pure.GroupDesc.physBytes
  let ps_lt32 := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && decide (g.sc < 32))
  let ps_med := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && !decide (g.sc < 32))
  have hps_lt32 : ps.filter (fun g => decide (g.sc < 32)) = ps_lt32 := by
    dsimp only [ps, ps_lt32]; rw [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have hps_med : ps.filter (fun g => !decide (g.sc < 32)) = ps_med := by
    dsimp only [ps, ps_med]; rw [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have hmed_af_split := sum_filter_partition ps_med Pure.GroupDesc.isAllFree Pure.GroupDesc.physBytes
  let af_med := ps_med.filter Pure.GroupDesc.isAllFree
  have haf_part32 := sum_filter_partition af_med (·.sc == 32) Pure.GroupDesc.physBytes
  let p32 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 32)
  let p36 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 36)
  have haf32_eq : af_med.filter (·.sc == 32) = (st.groups.filter p32).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p32]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g <;> cases g.isAllFree <;> by_cases h : g.sc = 32 <;> simp [h]
  have haf36_eq : af_med.filter (fun g => !(g.sc == 32)) =
      (st.groups.filter p36).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p36]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g hg => ?_
    cases hps : isPoolSmall gidLo bStart bEnd g
    · simp
    · cases haf : g.isAllFree
      · simp
      · obtain ⟨hret, _⟩ := hwf g hg hps
        have hle36 : g.sc ≤ 36 := by
          simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps; exact hps.1.2
        by_cases hlt : g.sc < 32
        · simp [hlt]; intro h36; omega
        · have hge32 : 32 ≤ g.sc := Nat.le_of_not_lt hlt
          have h32_36 : g.sc = 32 ∨ g.sc = 36 := by
            have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
                s.val = 32 ∨ s.val = 36 := by decide
            exact hf ⟨g.sc, Nat.lt_succ_of_le hle36⟩ hge32 hret
          rcases h32_36 with h32 | h36
          · simp [h32]
          · simp [h36]
  have hb32 := allFree_class_sum_le hinv hcw.1 32 65536 p32 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    have hpb := (hwf g hg hpg.1).2.1; rw [hpg.2] at hpb
    exact ⟨hpg.2, Nat.le_trans hpb (by decide)⟩
  have hb36 := allFree_class_sum_le hinv hcw.1 36 131072 p36 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    have hpb := (hwf g hg hpg.1).2.1; rw [hpg.2] at hpb
    exact ⟨hpg.2, Nat.le_trans hpb (by decide)⟩
  have hnaf_le : ((ps_med.filter (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum ≤
      swissSurplus st := med_nonAllFree_sum_le_surplus hinv hcw hwf
  have hlt32_sc : ∀ g ∈ ps_lt32, g.sc < 32 := fun g hg => by
    have hc := (List.mem_filter.mp hg).2; simp at hc; exact hc.2
  have hlt32_class_eq : ∀ r < 32,
      ps_lt32.filter (·.sc == r) = st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) := by
    intro r hr; dsimp only [ps_lt32]; rw [List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g
    · simp
    · by_cases heq : g.sc = r
      · subst heq; simp [hr]
      · simp [beq_false_of_ne heq]
  have hlt32_sum_eq :
      (ps_lt32.map Pure.GroupDesc.physBytes).sum =
      ((List.range 32).map (fun r =>
        ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).map
          Pure.GroupDesc.physBytes).sum)).sum := by
    rw [sum_disjoint_classes 32 ps_lt32 Pure.GroupDesc.physBytes hlt32_sc]
    exact congrArg List.sum (List.map_congr_left fun r hr => by rw [hlt32_class_eq r (List.mem_range.mp hr)])
  have hcap_lt32 : ∀ r < 32,
      ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).map
        Pure.GroupDesc.physBytes).sum ≤ poolTierLt32Cap tier r := fun r hr => by
    have h1 := sum_physBytes_le_len_mul_cap (cap := Pure.maxSmallRootPhys r)
      (gs := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)))
      fun g hg => by
        have hg_mem := (List.mem_filter.mp hg).1
        have hgc := (List.mem_filter.mp hg).2; rw [Bool.and_eq_true, beq_iff_eq] at hgc
        exact hgc.2 ▸ (hwf g hg_mem hgc.1).2.1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (hcnt_ok r hr))
  have htier_sum : ((List.range 32).map (poolTierLt32Cap tier)).sum =
      (if tier == 0 then 94208 else if tier == 1 then 188416 else 221184) := by
    obtain ⟨s0, s1, s2⟩ := sum_poolTierLt32Cap_eq
    rcases (by omega : tier = 0 ∨ tier = 1 ∨ tier = 2) with rfl | rfl | rfl
    · exact s0
    · exact s1
    · exact s2 2 (Nat.le_refl 2)
  have hlt32_le : (ps_lt32.map Pure.GroupDesc.physBytes).sum ≤
      (if tier == 0 then 94208 else if tier == 1 then 188416 else 221184) := by
    rw [hlt32_sum_eq, ← htier_sum]
    exact sum_le_of_pointwise fun r hr => hcap_lt32 r (List.mem_range.mp hr)
  have hsp_eq : smallSpent gidLo bStart bEnd st =
      (ps_lt32.map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p32).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p36).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      ((ps_med.filter (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum := by
    unfold smallSpent
    change (ps.map Pure.GroupDesc.physBytes).sum = _
    rw [hpart32, hps_lt32, hps_med, hmed_af_split]
    change _ + ((af_med.map Pure.GroupDesc.physBytes).sum + _) = _
    rw [haf_part32, haf32_eq, haf36_eq]; omega
  unfold poolTierCapTotal
  refine ⟨by have := hb32.1; have := hb36.1; omega, fun r hr36 hret hsl hall0 => ?_⟩
  by_cases hr32 : r < 32
  · have htight := (poolSmall_lt32_tight_of_masks_zero hinv hcw.1 htier hr32 hret hwf hsl hall0).2
    have hsum_tight :
        (ps_lt32.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤
        (if tier == 0 then 94208 else if tier == 1 then 188416 else 221184) := by
      rw [hlt32_sum_eq, ← htier_sum]
      have hsplit_r : ∀ n : Nat, r < n → n ≤ 32 →
          ((List.range n).map (fun k =>
            ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == k))).map
              Pure.GroupDesc.physBytes).sum)).sum + Pure.maxSmallRootPhys r ≤
          ((List.range n).map (poolTierLt32Cap tier)).sum := by
        intro n; induction n with
        | zero => intro hn _; omega
        | succ m ihm =>
          intro hn hn32
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
            List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          by_cases heq : r = m
          · subst heq
            have hpref := sum_le_of_pointwise (xs := List.range r) fun k hk =>
              hcap_lt32 k (Nat.lt_trans (List.mem_range.mp hk) hr32)
            omega
          · have h1 := ihm (by omega) (by omega)
            have h2 := hcap_lt32 m (by omega)
            omega
      exact hsplit_r 32 hr32 (Nat.le_refl 32)
    have := hb32.1; have := hb36.1; omega
  · have hr_or : r = 32 ∨ r = 36 := by
      have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
          s.val = 32 ∨ s.val = 36 := by decide
      exact hf ⟨r, Nat.lt_succ_of_le hr36⟩ (Nat.le_of_not_lt hr32) hret
    rcases hr_or with rfl | rfl
    · have hz32 := hb32.2 hall0
      have hm32 : Pure.maxSmallRootPhys 32 = 65536 := by decide
      have := hb36.1; omega
    · have hz36 := hb36.2 hall0
      have hm36 : Pure.maxSmallRootPhys 36 = 131072 := by decide
      have := hb32.1; omega

/-! ## 3. Exact `e ∈ {0, 1, 2, 3}` Non-Pool Allocation Reserve (`poolReserve`) -/

/-- Pool physical-byte reserve indexed by external non-pool allocation count `e ∈ {0, 1, 2, 3}`:
    `344,064` B (`e = 0`), `356,352` B (`e = 1`), `372,736` B (`e = 2`), `389,120` B (`e = 3`). -/
def poolReserve (e : Nat) : Nat :=
  if e == 0 then 344064 else 344064 + 12288 + 16384 * (e - 1)

/-- Uniform `isPoolSmall` per-class group-count invariant (`PoolTierCountsOk 2`). -/
abbrev PoolCountsOk (gidLo bStart bEnd : Nat) (st : Pure.MallocngState) : Prop :=
  PoolTierCountsOk 2 gidLo bStart bEnd st

private theorem userAllocCount_pos_of_ge24_not_allFree {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    {g : Pure.GroupDesc} (hg : g ∈ st.groups) (h24 : 24 ≤ g.sc) (hnot : g.isAllFree = false) :
    1 ≤ g.userAllocCount := by
  have hgw := inv_groups_wf hinv g hg
  have hnf := Pure.nonFreeCount_pos_of_not_allFree hgw hnot
  have h0 : g.nestedSlotCount = 0 := by
    have hall0 : ∀ sl ∈ g.slots, Pure.slotNestedCount sl = 0 := fun sl hsl => by
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl
      have hsl_wf := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      cases hslot : g.slots[idx]'hidx with
      | free _ => rfl
      | userAlloc _ _ _ => rfl
      | nestedGroup _ _ _ =>
        exfalso; rw [hslot] at hsl_wf
        obtain ⟨_, _, _, _, cg, hcg_mem, _, _, _, hcg_par, _⟩ := hsl_wf
        have := (hp.nested_gid_lt cg hcg_mem g hg idx hcg_par).2; omega
    unfold Pure.GroupDesc.nestedSlotCount
    generalize g.slots = sls at hall0
    induction sls with
    | nil => rfl
    | cons x rest ih =>
      simp [hall0 x (List.mem_cons_self ..), ih (fun y hy => hall0 y (List.mem_cons_of_mem x hy))]
  have heq := Pure.GroupDesc.nonFreeCount_eq_add g
  omega

private theorem ge24_small_class_bound {st : Pure.MallocngState} {gidLo bStart bEnd c cap : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (h24 : 24 ≤ c) (hcap16 : cap ≤ 16384)
    (hwf_c : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → g.sc = c → g.physBytes ≤ cap) :
    let gs_c := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == c))
    let u_c := ((st.groups.filter (·.sc == c)).map Pure.GroupDesc.userAllocCount).sum
    (gs_c.map Pure.GroupDesc.physBytes).sum ≤ cap + 16384 * u_c ∧
    ((∀ g ∈ st.groups, g.sc = c → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (gs_c.map Pure.GroupDesc.physBytes).sum + cap ≤ cap + 16384 * u_c) := by
  intro gs_c u_c
  have hpart := sum_filter_partition gs_c Pure.GroupDesc.isAllFree Pure.GroupDesc.physBytes
  have haf := allFree_class_sum_le hinv hp c cap
    (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == c))
    fun g hg hpg => by
      rw [Bool.and_eq_true, beq_iff_eq] at hpg
      exact ⟨hpg.2, hwf_c g hg hpg.1 hpg.2⟩
  have hnaf : (((gs_c.filter (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum) ≤
      16384 * u_c := by
    have hmul : 16384 * u_c =
        ((st.groups.filter (·.sc == c)).map (fun g => 16384 * g.userAllocCount)).sum := by
      dsimp only [u_c]
      generalize st.groups.filter (·.sc == c) = xs
      induction xs with
      | nil => simp
      | cons x tl ih => simp [List.map_cons, List.sum_cons, Nat.mul_add, ih]
    rw [hmul]
    refine nodup_map_sum_le Pure.GroupDesc.groupId Pure.GroupDesc.groupId _ _
      (nodup_groupId_filter _ (nodup_groupId_filter _ (inv_groupId_nodup hinv))) fun g hg _ => ?_
    have hg1 := (List.mem_filter.mp hg).1
    have hg_not : g.isAllFree = false := by simpa using (List.mem_filter.mp hg).2
    have hg_mem := (List.mem_filter.mp hg1).1
    have hpg := (List.mem_filter.mp hg1).2
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    have hu1 := userAllocCount_pos_of_ge24_not_allFree hinv hp hg_mem (hpg.2 ▸ h24) hg_not
    have hpb := hwf_c g hg_mem hpg.1 hpg.2
    exact ⟨g, List.mem_filter.mpr ⟨hg_mem, beq_iff_eq.mpr hpg.2⟩, rfl, by omega⟩
  dsimp only [gs_c, u_c] at hpart hnaf ⊢
  refine ⟨by have := haf.1; omega, fun hall0 => by have := haf.2 hall0; omega⟩

private theorem class28_small_bound {st : Pure.MallocngState} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolCountsOk gidLo bStart bEnd st)
    (hsl4 : Pure.slottedUserAllocCount st ≤ 4) :
    let gs28 := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 28))
    let u28 := ((st.groups.filter (·.sc == 28)).map Pure.GroupDesc.userAllocCount).sum
    (gs28.map Pure.GroupDesc.physBytes).sum ≤
      32768 + 16384 * u28 + (if 1 ≤ u28 then 16384 else 0) ∧
    ((∀ g ∈ st.groups, g.sc = 28 → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (gs28.map Pure.GroupDesc.physBytes).sum + 32768 ≤
        32768 + 16384 * u28 + (if 1 ≤ u28 then 16384 else 0)) := by
  intro gs28 u28
  have hcap28 : Pure.maxSmallRootPhys 28 = 32768 := by decide
  have hp28 : ∀ g ∈ st.groups, (isPoolSmall gidLo bStart bEnd g && (g.sc == 28)) = true →
      g.sc = 28 ∧ g.physBytes ≤ 32768 := fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    exact ⟨hpg.2, hcap28 ▸ (hpg.2 ▸ (hwf g hg hpg.1).2.1)⟩
  by_cases hu0 : u28 = 0
  · have hall_af : gs28 = gs28.filter Pure.GroupDesc.isAllFree := by
      refine (List.filter_eq_self.mpr fun g hg => ?_).symm
      cases haf : g.isAllFree
      · exfalso
        have hg_mem := (List.mem_filter.mp hg).1
        have hpg := (List.mem_filter.mp hg).2; rw [Bool.and_eq_true, beq_iff_eq] at hpg
        have hu1 := userAllocCount_pos_of_ge24_not_allFree hinv hp hg_mem (by omega) haf
        have hle : g.userAllocCount ≤ u28 :=
          mem_le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨hg_mem, beq_iff_eq.mpr hpg.2⟩))
        omega
      · rfl
    have haf := allFree_class_sum_le hinv hp 28 32768
      (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 28)) hp28
    refine ⟨by rw [hall_af, hu0]; dsimp only [gs28]; simpa using haf.1, fun hall0 => ?_⟩
    have hz := haf.2 hall0
    change (gs28.filter Pure.GroupDesc.isAllFree |>.map Pure.GroupDesc.physBytes).sum = 0 at hz
    rw [hall_af, hz, hu0]; simp
  · have hu1 : 1 ≤ u28 := by omega
    have hlen2 : gs28.length ≤ 2 := by simpa [PoolTierCountsOk, poolTierMaxGroups] using hcnt_ok 28 (by decide)
    have hsum65 : (gs28.map Pure.GroupDesc.physBytes).sum ≤ 65536 := by
      have h1 := sum_physBytes_le_len_mul_cap (cap := 32768) (gs := gs28) fun g hg =>
        (hp28 g (List.mem_filter.mp hg).1 (List.mem_filter.mp hg).2).2
      omega
    refine ⟨by simp [hu1]; omega, fun hall0 => ?_⟩
    have ht := (poolSmall_lt32_tight_of_masks_zero (tier := 2) hinv hp (by decide) (by decide)
      (by decide) hwf (by simpa [poolTierPreTableSlottedMax] using hsl4) hall0).2
    have hcap_t : poolTierLt32Cap 2 28 = 65536 := by decide
    rw [hcap28, hcap_t] at ht
    simp only [hu1, ↓reduceIte]
    change (gs28.map Pure.GroupDesc.physBytes).sum + 32768 ≤ _ at ht ⊢
    omega

private theorem find_beq_of_nodup_gid {gs : List Pure.GroupDesc} {x : Pure.GroupDesc}
    (hnd : (gs.map Pure.GroupDesc.groupId).Nodup) (hx : x ∈ gs) :
    gs.find? (fun y => y.groupId == x.groupId) = some x := by
  induction gs with
  | nil => nomatch hx
  | cons a rest ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp
    · have hne : (a.groupId == x.groupId) = false :=
        beq_false_of_ne fun h => hnd.1 (h ▸ List.mem_map_of_mem hmem)
      simp [hne, ih hnd.2 hmem]

private def rootGidOf (st : Pure.MallocngState) : Nat → Pure.GroupDesc → Option Nat
  | 0, g => if 0 < g.mapPages then some g.groupId else none
  | fuel + 1, g =>
      if 0 < g.mapPages then some g.groupId
      else match g.parentSlot with
        | none => none
        | some (pid, _) =>
            match st.groups.find? (fun x => x.groupId == pid) with
            | none => none
            | some pg => rootGidOf st fuel pg

private theorem rootGidOf_fuel_irrel {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st) :
    ∀ (d : Nat) {g : Pure.GroupDesc}, g ∈ st.groups → g.sc < 48 → 48 - g.sc ≤ d →
      ∀ {f1 f2 : Nat}, 48 - g.sc ≤ f1 → 48 - g.sc ≤ f2 →
        rootGidOf st f1 g = rootGidOf st f2 g := by
  intro d
  induction d with
  | zero => intro g _ h48 hd; omega
  | succ m ih =>
    intro g hg h48 hd f1 f2 hf1 hf2
    by_cases hle_m : 48 - g.sc ≤ m
    · exact ih hg h48 hle_m hf1 hf2
    · cases f1 with
      | zero => omega
      | succ k1 =>
        cases f2 with
        | zero => omega
        | succ k2 =>
          dsimp only [rootGidOf]
          split
          · rfl
          · cases hpar : g.parentSlot with
            | none => rfl
            | some pair =>
              obtain ⟨pid, pidx⟩ := pair
              obtain ⟨pg, hpg_mem, rfl, hpidx, preq, off, hpg_sl⟩ :=
                hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g hg pid pidx hpar
              have hfind := find_beq_of_nodup_gid (inv_groupId_nodup hinv) hpg_mem
              dsimp only; rw [hfind]
              have hpg_sc23 := (hp.nested_gid_lt g hg pg hpg_mem pidx hpar).2
              have hpg_wf := (inv_groups_wf hinv pg hpg_mem).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 pidx hpidx
              rw [hpg_sl] at hpg_wf
              obtain ⟨_, _, _, _, cg, hcg_mem, hcg_id, hcg_lt, _⟩ := hpg_wf
              have hcg_eq : cg = g :=
                Option.some.inj ((find_beq_of_nodup_gid (inv_groupId_nodup hinv) hcg_mem).symm.trans
                  (hcg_id ▸ find_beq_of_nodup_gid (inv_groupId_nodup hinv) hg))
              subst hcg_eq
              exact ih hpg_mem (by omega) (by omega) (by omega) (by omega)

private theorem exists_live_descendant_with_root {st : Pure.MallocngState}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    {g : Pure.GroupDesc} (hg : g ∈ st.groups) (hsc : g.sc < 48) (hnot : g.isAllFree = false) :
    ∃ u ∈ st.groups, u.sc ≤ g.sc ∧ 1 ≤ u.userAllocCount ∧
      rootGidOf st 48 u = rootGidOf st 48 g := by
  suffices hrec : ∀ (n : Nat) (x : Pure.GroupDesc), x ∈ st.groups → x.sc ≤ n → x.sc < 48 →
      x.isAllFree = false →
      ∃ u ∈ st.groups, u.sc ≤ x.sc ∧ 1 ≤ u.userAllocCount ∧
        rootGidOf st 48 u = rootGidOf st 48 x from
    hrec g.sc g hg (Nat.le_refl _) hsc hnot
  intro n; induction n with
  | zero =>
    intro x hx hx0 _ hxnot
    have hxw := inv_groups_wf hinv x hx
    obtain ⟨sl, hsl_mem, hsl_nf⟩ := (Pure.GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
    have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
    cases hslot : x.slots[idx]'hidx with
    | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
    | userAlloc _ _ _ =>
      refine ⟨x, hx, Nat.le_refl _, ?_, rfl⟩
      unfold Pure.GroupDesc.userAllocCount
      exact Nat.le_trans (by simp [hslot, Pure.slotUserAllocCount])
        (mem_le_sum (List.mem_map_of_mem (List.getElem_mem hidx)))
    | nestedGroup _ _ _ =>
      rw [hslot] at hsl_wf; obtain ⟨_, _, _, _, cg, _, _, hcg_lt, _⟩ := hsl_wf; omega
  | succ m ih =>
    intro x hx hxm hx48 hxnot
    by_cases hle_m : x.sc ≤ m
    · exact ih x hx hle_m hx48 hxnot
    · have hxw := inv_groups_wf hinv x hx
      obtain ⟨sl, hsl_mem, hsl_nf⟩ := (Pure.GroupDesc.isAllFree_eq_false_iff hxw).mp hxnot
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hsl_mem
      have hsl_wf := hxw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hidx
      cases hslot : x.slots[idx]'hidx with
      | free _ => rw [hslot] at hsl_nf; nomatch hsl_nf
      | userAlloc _ _ _ =>
        refine ⟨x, hx, Nat.le_refl _, ?_, rfl⟩
        unfold Pure.GroupDesc.userAllocCount
        exact Nat.le_trans (by simp [hslot, Pure.slotUserAllocCount])
          (mem_le_sum (List.mem_map_of_mem (List.getElem_mem hidx)))
      | nestedGroup _ _ _ =>
        rw [hslot] at hsl_wf
        obtain ⟨_, _, _, _, cg, hcg_mem, _, hcg_lt, hcg_mp0, hcg_par, _⟩ := hsl_wf
        obtain ⟨u, hu_mem, hu_sc, hu_ua, hu_root⟩ :=
          ih cg hcg_mem (by omega) (by omega) (Pure.nested_group_not_allFree hp hcg_mem hcg_mp0)
        have hstep : rootGidOf st 48 cg = rootGidOf st 48 x := by
          change (if 0 < cg.mapPages then some cg.groupId
            else match cg.parentSlot with
              | none => none
              | some (pid, _) =>
                  match st.groups.find? (fun y => y.groupId == pid) with
                  | none => none
                  | some pg => rootGidOf st 47 pg) = rootGidOf st 48 x
          rw [hcg_mp0, hcg_par]; simp only [Nat.lt_irrefl, ↓reduceIte]
          rw [find_beq_of_nodup_gid (inv_groupId_nodup hinv) hx]
          exact rootGidOf_fuel_irrel hinv hp (48 - x.sc) hx hx48 (Nat.le_refl _) (by omega) (by omega)
        exact ⟨u, hu_mem, by omega, hu_ua, hu_root.trans hstep⟩

private theorem lt24_small_bound {st : Pure.MallocngState} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolCountsOk gidLo bStart bEnd st)
    (hsl4 : Pure.slottedUserAllocCount st ≤ 4) :
    let ps24 := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && decide (g.sc < 24))
    let ulo := ((st.groups.filter (fun g => decide (g.sc < 24))).map Pure.GroupDesc.userAllocCount).sum
    (ps24.map Pure.GroupDesc.physBytes).sum ≤
      (if ulo == 0 then 20480 else if ulo == 1 then 28672 else 49152) ∧
    (∀ r < 24, Pure.isSwissRetainedRootSc r = true →
      (∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (ps24.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤
        (if ulo ≤ 1 then 28672 else 49152)) := by
  intro ps24 ulo
  have hsc24 : ∀ g ∈ ps24, g.sc < 24 := fun g hg => by
    have hc := (List.mem_filter.mp hg).2; simp at hc; exact hc.2
  have hcl_eq : ∀ r < 24,
      ps24.filter (·.sc == r) = st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) := by
    intro r hr; dsimp only [ps24]; rw [List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g
    · simp
    · by_cases heq : g.sc = r
      · subst heq; simp [hr]
      · simp [beq_false_of_ne heq]
  have hsum24 : (ps24.map Pure.GroupDesc.physBytes).sum =
      ((List.range 24).map (fun r =>
        ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).map
          Pure.GroupDesc.physBytes).sum)).sum := by
    rw [sum_disjoint_classes 24 ps24 Pure.GroupDesc.physBytes hsc24]
    exact congrArg List.sum (List.map_congr_left fun r hr => by rw [hcl_eq r (List.mem_range.mp hr)])
  have hcap24 : ∀ r < 24,
      ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).map
        Pure.GroupDesc.physBytes).sum ≤ poolTierLt32Cap 2 r := fun r hr => by
    have h1 := sum_physBytes_le_len_mul_cap (cap := Pure.maxSmallRootPhys r)
      (gs := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)))
      fun g hg => by
        have hg_mem := (List.mem_filter.mp hg).1
        have hgc := (List.mem_filter.mp hg).2; rw [Bool.and_eq_true, beq_iff_eq] at hgc
        exact hgc.2 ▸ (hwf g hg_mem hgc.1).2.1
    exact Nat.le_trans h1 (Nat.mul_le_mul_right _ (hcnt_ok r (by omega)))
  have hsum_tier2 : ((List.range 24).map (poolTierLt32Cap 2)).sum = 49152 := by decide
  have hle49 : (ps24.map Pure.GroupDesc.physBytes).sum ≤ 49152 := by
    rw [hsum24, ← hsum_tier2]
    exact sum_le_of_pointwise fun r hr => hcap24 r (List.mem_range.mp hr)
  by_cases hulo1 : ulo ≤ 1
  · let af24 := ps24.filter Pure.GroupDesc.isAllFree
    let naf24 := ps24.filter (fun g => !g.isAllFree)
    have hpart_af := sum_filter_partition ps24 Pure.GroupDesc.isAllFree Pure.GroupDesc.physBytes
    change (ps24.map Pure.GroupDesc.physBytes).sum =
      (af24.map Pure.GroupDesc.physBytes).sum + (naf24.map Pure.GroupDesc.physBytes).sum at hpart_af
    have haf_cl_eq : ∀ r < 24,
        af24.filter (·.sc == r) =
          (st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).filter
            Pure.GroupDesc.isAllFree := by
      intro r hr; dsimp only [af24, ps24]
      rw [List.filter_filter, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun g _ => ?_
      cases isPoolSmall gidLo bStart bEnd g <;> cases g.isAllFree <;>
        by_cases h : g.sc = r <;> simp [h, hr]
    have haf_sum : (af24.map Pure.GroupDesc.physBytes).sum =
        ((List.range 24).map (fun r =>
          (((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).filter
            Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum)).sum := by
      rw [sum_disjoint_classes 24 af24 Pure.GroupDesc.physBytes
        (fun g hg => hsc24 g (List.mem_filter.mp hg).1)]
      exact congrArg List.sum (List.map_congr_left fun r hr => by rw [haf_cl_eq r (List.mem_range.mp hr)])
    have haf_cap : ∀ r < 24,
        (((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).filter
          Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum ≤ poolTierLt32Cap 0 r ∧
        (Pure.isSwissRetainedRootSc r = true →
          (∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
          (((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r))).filter
            Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤
            poolTierLt32Cap 0 r) := by
      intro r hr24
      by_cases hret_r : Pure.isSwissRetainedRootSc r = true
      · have hc0 : poolTierLt32Cap 0 r = Pure.maxSmallRootPhys r :=
          (by decide : ∀ s : Fin 24, Pure.isSwissRetainedRootSc s.val = true →
            poolTierLt32Cap 0 s.val = Pure.maxSmallRootPhys s.val) ⟨r, hr24⟩ hret_r
        have haf := allFree_class_sum_le hinv hp r (Pure.maxSmallRootPhys r)
          (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) fun g hg hpg => by
            rw [Bool.and_eq_true, beq_iff_eq] at hpg
            exact ⟨hpg.2, hpg.2 ▸ (hwf g hg hpg.1).2.1⟩
        refine ⟨hc0 ▸ haf.1, fun _ hall0 => ?_⟩
        rw [haf.2 hall0, hc0]; omega
      · have hnil : st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == r)) = [] := by
          refine List.filter_eq_nil_iff.mpr fun g hg => ?_
          rw [Bool.not_eq_true]; cases hps : isPoolSmall gidLo bStart bEnd g
          · simp
          · simp only [Bool.true_and, beq_eq_false_iff_ne]
            intro heq; exact hret_r (heq ▸ (hwf g hg hps).1)
        rw [hnil]; refine ⟨by simp, fun h => absurd h hret_r⟩
    have hcap0_sum : ((List.range 24).map (poolTierLt32Cap 0)).sum = 20480 := by decide
    have haf_le20 : (af24.map Pure.GroupDesc.physBytes).sum ≤ 20480 := by
      rw [haf_sum, ← hcap0_sum]
      exact sum_le_of_pointwise fun r hr => (haf_cap r (List.mem_range.mp hr)).1
    have hnaf_bound : (naf24.map Pure.GroupDesc.physBytes).sum ≤ (if ulo == 0 then 0 else 8192) := by
      have hnaf_root : ∀ g ∈ naf24,
          ∃ u ∈ st.groups, u.sc < 24 ∧ 1 ≤ u.userAllocCount ∧ rootGidOf st 48 u = some g.groupId := by
        intro g hg
        have hg_ps := (List.mem_filter.mp hg).1
        have hg_naf : g.isAllFree = false := by simpa using (List.mem_filter.mp hg).2
        have hg_mem := (List.mem_filter.mp hg_ps).1
        have hps_cond := (List.mem_filter.mp hg_ps).2
        simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps_cond
        have hg_mp : 0 < g.mapPages := hps_cond.1.1.1
        have hg_24 : g.sc < 24 := hps_cond.2
        obtain ⟨u, hu_mem, hu_sc, hu_ua, hu_rt⟩ :=
          exists_live_descendant_with_root hinv hp hg_mem (by omega) hg_naf
        have hrt_g : rootGidOf st 48 g = some g.groupId := by simp [rootGidOf, hg_mp]
        exact ⟨u, hu_mem, by omega, hu_ua, hu_rt.trans hrt_g⟩
      by_cases hulo0 : ulo = 0
      · have hnil : naf24 = [] := List.eq_nil_iff_forall_not_mem.mpr fun g hg => by
          obtain ⟨u, hu_mem, hu_24, hu_ua, _⟩ := hnaf_root g hg
          have hle : u.userAllocCount ≤ ulo :=
            mem_le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨hu_mem, decide_eq_true hu_24⟩))
          omega
        simp [hnil, hulo0]
      · have hlen1 : naf24.length ≤ 1 := by
          cases hns : naf24 with
          | nil => simp
          | cons g1 rest =>
            cases rest with
            | nil => simp
            | cons g2 tail =>
              exfalso
              have hnd_naf : (naf24.map Pure.GroupDesc.groupId).Nodup :=
                nodup_groupId_filter _ (nodup_groupId_filter _ (inv_groupId_nodup hinv))
              rw [hns, List.map_cons, List.map_cons, List.nodup_cons] at hnd_naf
              have hg1_ne_g2 : g1.groupId ≠ g2.groupId :=
                fun heq => hnd_naf.1 (heq ▸ List.mem_cons_self ..)
              obtain ⟨u1, hu1_m, hu1_24, hu1_ua, hu1_rt⟩ :=
                hnaf_root g1 (hns ▸ List.mem_cons_self ..)
              obtain ⟨u2, hu2_m, hu2_24, hu2_ua, hu2_rt⟩ :=
                hnaf_root g2 (hns ▸ List.mem_cons_of_mem g1 (List.mem_cons_self ..))
              by_cases hu_id : u1.groupId = u2.groupId
              · have hu_eq : u1 = u2 :=
                  Option.some.inj ((find_beq_of_nodup_gid (inv_groupId_nodup hinv) hu1_m).symm.trans
                    (hu_id ▸ find_beq_of_nodup_gid (inv_groupId_nodup hinv) hu2_m))
                subst hu_eq
                exact hg1_ne_g2 (Option.some.inj (hu1_rt.symm.trans hu2_rt))
              · have hu1_f : u1 ∈ st.groups.filter (fun g => decide (g.sc < 24)) :=
                  List.mem_filter.mpr ⟨hu1_m, decide_eq_true hu1_24⟩
                have hu2_f : u2 ∈ st.groups.filter (fun g => decide (g.sc < 24)) :=
                  List.mem_filter.mpr ⟨hu2_m, decide_eq_true hu2_24⟩
                obtain ⟨ys', hys_sum, hys_mem⟩ :=
                  nodup_erase_first_sum (k := Pure.GroupDesc.groupId) Pure.GroupDesc.userAllocCount hu1_f
                have hu2_ys : u2.userAllocCount ≤ (ys'.map Pure.GroupDesc.userAllocCount).sum :=
                  mem_le_sum (List.mem_map_of_mem (hys_mem u2 hu2_f (Ne.symm hu_id)))
                dsimp only [ulo] at hulo1
                omega
        have hpb8 : ∀ g ∈ naf24, g.physBytes ≤ 8192 := fun g hg => by
          have hg_ps := (List.mem_filter.mp hg).1
          have hg_mem := (List.mem_filter.mp hg_ps).1
          have hps_cond := (List.mem_filter.mp hg_ps).2
          have hps_sm : isPoolSmall gidLo bStart bEnd g = true := (Bool.and_eq_true _ _).mp hps_cond |>.1
          have hg24 : g.sc < 24 := decide_eq_true_iff.mp ((Bool.and_eq_true _ _).mp hps_cond |>.2)
          exact Nat.le_trans (hwf g hg_mem hps_sm).2.1
            ((by decide : ∀ s : Fin 24, Pure.maxSmallRootPhys s.val ≤ 8192) ⟨g.sc, hg24⟩)
        have hsum8 := Nat.le_trans (sum_physBytes_le_len_mul_cap hpb8) (Nat.mul_le_mul_right 8192 hlen1)
        simp [beq_false_of_ne hulo0]; omega
    refine ⟨?_, fun r hr24 hret hall0 => ?_⟩
    · by_cases h0 : ulo = 0
      · simp [h0] at hnaf_bound ⊢; omega
      · have h1 : ulo = 1 := by omega
        simp [h1] at hnaf_bound ⊢; omega
    · simp only [hulo1, ↓reduceIte]
      have haf_r_le : (af24.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤ 20480 := by
        rw [haf_sum, ← hcap0_sum]
        have hsp : ∀ n : Nat, r < n → n ≤ 24 →
            ((List.range n).map (fun k =>
              (((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == k))).filter
                Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum)).sum +
              Pure.maxSmallRootPhys r ≤
            ((List.range n).map (poolTierLt32Cap 0)).sum := by
          intro n; induction n with
          | zero => intro hn _; omega
          | succ m ihm =>
            intro hn hn24
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
            by_cases heq : r = m
            · subst heq
              have hpref := sum_le_of_pointwise (xs := List.range r) fun k hk =>
                (haf_cap k (Nat.lt_trans (List.mem_range.mp hk) hr24)).1
              have htight := (haf_cap r hr24).2 hret hall0
              omega
            · have h1 := ihm (by omega) (by omega)
              have h2 := (haf_cap m (by omega)).1
              omega
        exact hsp 24 hr24 (Nat.le_refl 24)
      have hnaf8 : (naf24.map Pure.GroupDesc.physBytes).sum ≤ 8192 := by
        split at hnaf_bound <;> omega
      omega
  · have hne0 : (ulo == 0) = false := beq_false_of_ne (by omega)
    have hne1 : (ulo == 1) = false := beq_false_of_ne (by omega)
    refine ⟨by simp [hne0, hne1, hle49], fun r hr24 hret hall0 => ?_⟩
    simp only [hulo1, ↓reduceIte]
    have htight := (poolSmall_lt32_tight_of_masks_zero (tier := 2) hinv hp (by decide) (by omega)
      hret hwf (by simpa [poolTierPreTableSlottedMax] using hsl4) hall0).2
    rw [hsum24, ← hsum_tier2]
    have hsplit : ∀ n : Nat, r < n → n ≤ 24 →
        ((List.range n).map (fun k =>
          ((st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == k))).map
            Pure.GroupDesc.physBytes).sum)).sum + Pure.maxSmallRootPhys r ≤
        ((List.range n).map (poolTierLt32Cap 2)).sum := by
      intro n; induction n with
      | zero => intro hn _; omega
      | succ m ihm =>
        intro hn hn24
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        by_cases heq : r = m
        · subst heq
          have hpref := sum_le_of_pointwise (xs := List.range r) fun k hk =>
            hcap24 k (Nat.lt_trans (List.mem_range.mp hk) hr24)
          omega
        · have h1 := ihm (by omega) (by omega)
          have h2 := hcap24 m (by omega)
          omega
    exact hsplit 24 hr24 (Nat.le_refl 24)

private theorem mid24_32_small_bound {st : Pure.MallocngState} {gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hp : Pure.PoolStructInv st)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolCountsOk gidLo bStart bEnd st)
    (hsl4 : Pure.slottedUserAllocCount st ≤ 4) :
    let psMid := st.groups.filter (fun g =>
      isPoolSmall gidLo bStart bEnd g && decide (24 ≤ g.sc ∧ g.sc < 32))
    let uhi := ((st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))).map
      Pure.GroupDesc.userAllocCount).sum
    (psMid.map Pure.GroupDesc.physBytes).sum ≤
      73728 + 16384 * uhi + (if 1 ≤ uhi then 16384 else 0) ∧
    (∀ r, 24 ≤ r → r < 32 → Pure.isSwissRetainedRootSc r = true →
      (∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      (psMid.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r ≤
        73728 + 16384 * uhi + (if 1 ≤ uhi then 16384 else 0)) := by
  intro psMid uhi
  let gs (c : Nat) := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == c))
  let uc (c : Nat) := ((st.groups.filter (·.sc == c)).map Pure.GroupDesc.userAllocCount).sum
  have hmid_cases : ∀ g ∈ psMid, g.sc = 24 ∨ g.sc = 25 ∨ g.sc = 28 ∨ g.sc = 29 := fun g hg => by
    have hg_mem := (List.mem_filter.mp hg).1
    have hgc := (List.mem_filter.mp hg).2; rw [Bool.and_eq_true, decide_eq_true_eq] at hgc
    have hret := (hwf g hg_mem hgc.1).1
    have hf : ∀ s : Fin 32, 24 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
        s.val = 24 ∨ s.val = 25 ∨ s.val = 28 ∨ s.val = 29 := by decide
    exact hf ⟨g.sc, hgc.2.2⟩ hgc.2.1 hret
  have hsum_mid : (psMid.map Pure.GroupDesc.physBytes).sum =
      ((gs 24).map Pure.GroupDesc.physBytes).sum +
      ((gs 25).map Pure.GroupDesc.physBytes).sum +
      ((gs 28).map Pure.GroupDesc.physBytes).sum +
      ((gs 29).map Pure.GroupDesc.physBytes).sum := by
    have hp1 := sum_filter_partition psMid (·.sc == 24) Pure.GroupDesc.physBytes
    let r1 := psMid.filter (fun g => !(g.sc == 24))
    have hp2 := sum_filter_partition r1 (·.sc == 25) Pure.GroupDesc.physBytes
    let r2 := r1.filter (fun g => !(g.sc == 25))
    have hp3 := sum_filter_partition r2 (·.sc == 28) Pure.GroupDesc.physBytes
    have he24 : psMid.filter (·.sc == 24) = gs 24 := by
      dsimp only [psMid, gs]; rw [List.filter_filter]
      refine List.filter_congr fun g _ => ?_
      cases isPoolSmall gidLo bStart bEnd g <;> by_cases h : g.sc = 24 <;> simp [h]
    have he25 : r1.filter (·.sc == 25) = gs 25 := by
      dsimp only [r1, psMid, gs]; rw [List.filter_filter, List.filter_filter]
      refine List.filter_congr fun g _ => ?_
      cases isPoolSmall gidLo bStart bEnd g
      · simp
      · by_cases h : g.sc = 25
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    have he28 : r2.filter (·.sc == 28) = gs 28 := by
      dsimp only [r2, r1, psMid, gs]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun g _ => ?_
      cases isPoolSmall gidLo bStart bEnd g
      · simp
      · by_cases h : g.sc = 28
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    have he29 : r2.filter (fun g => !(g.sc == 28)) = gs 29 := by
      dsimp only [r2, r1, psMid, gs]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
      refine List.filter_congr fun g hg => ?_
      cases hps : isPoolSmall gidLo bStart bEnd g
      · simp
      · by_cases hmid : 24 ≤ g.sc ∧ g.sc < 32
        · have hc := hmid_cases g (List.mem_filter.mpr ⟨hg, by simp [hps, hmid]⟩)
          rcases hc with h | h | h | h <;> simp [h]
        · have hne29 : g.sc ≠ 29 := by omega
          simp [hmid, beq_false_of_ne hne29]
    dsimp only [r1, r2] at hp2 hp3 he25 he28 he29
    rw [hp1, hp2, hp3, he24, he25, he28, he29]; omega
  have hu_le : uc 24 + uc 25 + uc 28 + uc 29 ≤ uhi := by
    let hiGs := st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))
    have q1 := sum_filter_partition hiGs (·.sc == 24) Pure.GroupDesc.userAllocCount
    let s1 := hiGs.filter (fun g => !(g.sc == 24))
    have q2 := sum_filter_partition s1 (·.sc == 25) Pure.GroupDesc.userAllocCount
    let s2 := s1.filter (fun g => !(g.sc == 25))
    have q3 := sum_filter_partition s2 (·.sc == 28) Pure.GroupDesc.userAllocCount
    let s3 := s2.filter (fun g => !(g.sc == 28))
    have q4 := sum_filter_partition s3 (·.sc == 29) Pure.GroupDesc.userAllocCount
    have f24 : hiGs.filter (·.sc == 24) = st.groups.filter (·.sc == 24) := by
      dsimp only [hiGs]; rw [List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h : g.sc = 24
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    have f25 : s1.filter (·.sc == 25) = st.groups.filter (·.sc == 25) := by
      dsimp only [s1, hiGs]; rw [List.filter_filter, List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h : g.sc = 25
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    have f28 : s2.filter (·.sc == 28) = st.groups.filter (·.sc == 28) := by
      dsimp only [s2, s1, hiGs]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h : g.sc = 28
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    have f29 : s3.filter (·.sc == 29) = st.groups.filter (·.sc == 29) := by
      dsimp only [s3, s2, s1, hiGs]
      rw [List.filter_filter, List.filter_filter, List.filter_filter, List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h : g.sc = 29
        · rw [h]; simp
        · simp [beq_false_of_ne h]
    dsimp only [uhi, uc, hiGs, s1, s2, s3] at q1 q2 q3 q4 f24 f25 f28 f29 ⊢
    rw [f24] at q1; rw [f25] at q2; rw [f28] at q3; rw [f29] at q4
    omega
  have b24 := ge24_small_class_bound (c := 24) (cap := 16384) hinv hp (by decide) (by decide)
    fun g hg hps hsc => by have h := hsc ▸ (hwf g hg hps).2.1; exact Nat.le_trans h (by decide)
  have b25 := ge24_small_class_bound (c := 25) (cap := 8192) hinv hp (by decide) (by decide)
    fun g hg hps hsc => by have h := hsc ▸ (hwf g hg hps).2.1; exact Nat.le_trans h (by decide)
  have b28 := class28_small_bound hinv hp hwf hcnt_ok hsl4
  have b29 := ge24_small_class_bound (c := 29) (cap := 16384) hinv hp (by decide) (by decide)
    fun g hg hps hsc => by have h := hsc ▸ (hwf g hg hps).2.1; exact Nat.le_trans h (by decide)
  dsimp only [gs, uc] at hsum_mid hu_le b24 b25 b28 b29 ⊢
  have h28_if : (if 1 ≤ ((st.groups.filter (·.sc == 28)).map Pure.GroupDesc.userAllocCount).sum then 16384 else 0) ≤
      (if 1 ≤ uhi then 16384 else 0) := by
    split <;> split <;> omega
  refine ⟨by rw [hsum_mid]; have := b24.1; have := b25.1; have := b28.1; have := b29.1; omega,
    fun r hr24 hr32 hret hall0 => ?_⟩
  have hrc : r = 24 ∨ r = 25 ∨ r = 28 ∨ r = 29 := by
    have hf : ∀ s : Fin 32, 24 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
        s.val = 24 ∨ s.val = 25 ∨ s.val = 28 ∨ s.val = 29 := by decide
    exact hf ⟨r, hr32⟩ hr24 hret
  rw [hsum_mid]
  rcases hrc with rfl | rfl | rfl | rfl
  · have ht := b24.2 hall0; have hm : Pure.maxSmallRootPhys 24 = 16384 := by decide
    have := b25.1; have := b28.1; have := b29.1; omega
  · have ht := b25.2 hall0; have hm : Pure.maxSmallRootPhys 25 = 8192 := by decide
    have := b24.1; have := b28.1; have := b29.1; omega
  · have ht := b28.2 hall0; have hm : Pure.maxSmallRootPhys 28 = 32768 := by decide
    have := b24.1; have := b25.1; have := b29.1; omega
  · have ht := b29.2 hall0; have hm : Pure.maxSmallRootPhys 29 = 16384 := by decide
    have := b24.1; have := b25.1; have := b28.1; omega

set_option maxRecDepth 200000 in
/-- Tight `e ∈ {0, 1, 2, 3}` pool-overhead theorem: whenever `slottedUserAllocCount st ≤ e + 1`,
    `smallSpent + 8192 ≤ poolReserve e + swissSurplus`, and when class `r ≤ 36`
    (`isSwissRetainedRootSc r = true`) has zero free/freed slots (`hall0`),
    `smallSpent + maxSmallRootPhys r + 8192 ≤ poolReserve e + swissSurplus` as well. -/
theorem smallSpent_le_poolReserve_add_surplus {st : Pure.MallocngState}
    {e gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (he3 : e ≤ 3)
    (hsl : Pure.slottedUserAllocCount st ≤ e + 1)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolCountsOk gidLo bStart bEnd st) :
    smallSpent gidLo bStart bEnd st + 8192 ≤ poolReserve e + swissSurplus st ∧
    (∀ r ≤ 36, Pure.isSwissRetainedRootSc r = true →
      (∀ g ∈ st.groups, g.sc = r → g.availMask = 0#32 ∧ g.freedMask = 0#32) →
      smallSpent gidLo bStart bEnd st + Pure.maxSmallRootPhys r + 8192 ≤
        poolReserve e + swissSurplus st) := by
  have hsl4 : Pure.slottedUserAllocCount st ≤ 4 := by omega
  let ps := st.groups.filter (isPoolSmall gidLo bStart bEnd)
  have hpart32 := sum_filter_partition ps (fun g => decide (g.sc < 32)) Pure.GroupDesc.physBytes
  let ps_lt32 := ps.filter (fun g => decide (g.sc < 32))
  let ps_med := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && !decide (g.sc < 32))
  have hps_med : ps.filter (fun g => !decide (g.sc < 32)) = ps_med := by
    dsimp only [ps, ps_med]; rw [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have hpart24 := sum_filter_partition ps_lt32 (fun g => decide (g.sc < 24)) Pure.GroupDesc.physBytes
  let ps24 := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && decide (g.sc < 24))
  let psMid := st.groups.filter (fun g =>
    isPoolSmall gidLo bStart bEnd g && decide (24 ≤ g.sc ∧ g.sc < 32))
  have hps24_eq : ps_lt32.filter (fun g => decide (g.sc < 24)) = ps24 := by
    dsimp only [ps_lt32, ps, ps24]; rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g <;> by_cases h24 : g.sc < 24 <;>
      by_cases h32 : g.sc < 32 <;> simp [h24, h32] <;> omega
  have hpsMid_eq : ps_lt32.filter (fun g => !decide (g.sc < 24)) = psMid := by
    dsimp only [ps_lt32, ps, psMid]; rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g
    · simp
    · by_cases h24 : g.sc < 24 <;> by_cases h32 : g.sc < 32 <;> simp [h24, h32] <;> omega
  have hmed_af_split := sum_filter_partition ps_med Pure.GroupDesc.isAllFree Pure.GroupDesc.physBytes
  let af_med := ps_med.filter Pure.GroupDesc.isAllFree
  have haf_part32 := sum_filter_partition af_med (·.sc == 32) Pure.GroupDesc.physBytes
  let p32 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 32)
  let p36 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 36)
  have haf32_eq : af_med.filter (·.sc == 32) = (st.groups.filter p32).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p32]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g <;> cases g.isAllFree <;> by_cases h : g.sc = 32 <;> simp [h]
  have haf36_eq : af_med.filter (fun g => !(g.sc == 32)) =
      (st.groups.filter p36).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p36]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g hg => ?_
    cases hps : isPoolSmall gidLo bStart bEnd g
    · simp
    · cases haf : g.isAllFree
      · simp
      · obtain ⟨hret, _⟩ := hwf g hg hps
        have hle36 : g.sc ≤ 36 := by
          simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps; exact hps.1.2
        by_cases hlt : g.sc < 32
        · simp [hlt]; intro h36; omega
        · have h32_36 : g.sc = 32 ∨ g.sc = 36 := by
            have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
                s.val = 32 ∨ s.val = 36 := by decide
            exact hf ⟨g.sc, Nat.lt_succ_of_le hle36⟩ (Nat.le_of_not_lt hlt) hret
          rcases h32_36 with h32 | h36
          · simp [h32]
          · simp [h36]
  have hb32 := allFree_class_sum_le hinv hcw.1 32 65536 p32 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    exact ⟨hpg.2, Nat.le_trans (hpg.2 ▸ (hwf g hg hpg.1).2.1) (by decide)⟩
  have hb36 := allFree_class_sum_le hinv hcw.1 36 131072 p36 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    exact ⟨hpg.2, Nat.le_trans (hpg.2 ▸ (hwf g hg hpg.1).2.1) (by decide)⟩
  have hnaf_le := med_nonAllFree_sum_le_surplus hinv hcw hwf
  let ulo := ((st.groups.filter (fun g => decide (g.sc < 24))).map Pure.GroupDesc.userAllocCount).sum
  let uhi := ((st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))).map
    Pure.GroupDesc.userAllocCount).sum
  have hu_sum : ulo + uhi = Pure.slottedUserAllocCount st := by
    unfold Pure.slottedUserAllocCount
    have hp := sum_filter_partition (st.groups.filter (fun g => decide (g.sc < 48)))
      (fun g => decide (g.sc < 24)) Pure.GroupDesc.userAllocCount
    have e1 : (st.groups.filter (fun g => decide (g.sc < 48))).filter (fun g => decide (g.sc < 24)) =
        st.groups.filter (fun g => decide (g.sc < 24)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun g _ => by by_cases h : g.sc < 24 <;> simp [h] <;> omega
    have e2 : (st.groups.filter (fun g => decide (g.sc < 48))).filter (fun g => !decide (g.sc < 24)) =
        st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h24 : g.sc < 24 <;> by_cases h48 : g.sc < 48 <;> simp [h24, h48] <;> omega
    dsimp only [ulo, uhi]; rw [hp, e1, e2]
  have blt24 := lt24_small_bound hinv hcw.1 hwf hcnt_ok hsl4
  have bmid := mid24_32_small_bound hinv hcw.1 hwf hcnt_ok hsl4
  dsimp only at blt24 bmid
  change (ps24.map Pure.GroupDesc.physBytes).sum ≤
    (if ulo == 0 then 20480 else if ulo == 1 then 28672 else 49152) ∧ _ at blt24
  change (psMid.map Pure.GroupDesc.physBytes).sum ≤
    73728 + 16384 * uhi + (if 1 ≤ uhi then 16384 else 0) ∧ _ at bmid
  have hsp_eq : smallSpent gidLo bStart bEnd st =
      (ps24.map Pure.GroupDesc.physBytes).sum +
      (psMid.map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p32).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p36).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      ((ps_med.filter (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum := by
    unfold smallSpent; change (ps.map Pure.GroupDesc.physBytes).sum = _
    rw [hpart32, hps_med, hpart24, hps24_eq, hpsMid_eq, hmed_af_split]
    change _ + ((af_med.map Pure.GroupDesc.physBytes).sum + _) = _
    rw [haf_part32, haf32_eq, haf36_eq]; omega
  dsimp only [ps_med] at hsp_eq
  have hres_val : poolReserve e = (if e == 0 then 344064 else 344064 + 12288 + 16384 * (e - 1)) := rfl
  have hlt24_le : (ps24.map Pure.GroupDesc.physBytes).sum ≤ (if ulo ≤ 1 then 28672 else 49152) := by
    have h := blt24.1
    by_cases h0 : ulo = 0
    · simp [h0] at h ⊢; omega
    · by_cases h1 : ulo = 1
      · simp [h1] at h ⊢; omega
      · have hgt : ¬ ulo ≤ 1 := by omega
        simp [beq_false_of_ne h0, beq_false_of_ne h1, hgt] at h ⊢; omega
  have harith : ∀ a b : Nat,
      a ≤ (if ulo ≤ 1 then 28672 else 49152) →
      b ≤ 73728 + 16384 * uhi + (if 1 ≤ uhi then 16384 else 0) →
      a + b + 196608 + 8192 ≤ poolReserve e := by
    intro a b ha hb; rw [hres_val]
    by_cases hu1 : ulo ≤ 1 <;> by_cases hh1 : 1 ≤ uhi <;>
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;>
      simp [hu1, hh1] at ha hb ⊢ <;> omega
  refine ⟨?_, fun r hr36 hret hall0 => ?_⟩
  · have h0 := harith ((ps24.map Pure.GroupDesc.physBytes).sum)
      ((psMid.map Pure.GroupDesc.physBytes).sum) hlt24_le bmid.1
    have := hb32.1; have := hb36.1; omega
  · by_cases hr24 : r < 24
    · have h0 := harith ((ps24.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r)
        ((psMid.map Pure.GroupDesc.physBytes).sum) (blt24.2 r hr24 hret hall0) bmid.1
      have := hb32.1; have := hb36.1; omega
    · by_cases hr32 : r < 32
      · have h0 := harith ((ps24.map Pure.GroupDesc.physBytes).sum)
          ((psMid.map Pure.GroupDesc.physBytes).sum + Pure.maxSmallRootPhys r)
          hlt24_le (bmid.2 r (Nat.le_of_not_lt hr24) hr32 hret hall0)
        have := hb32.1; have := hb36.1; omega
      · have hr_or : r = 32 ∨ r = 36 := by
          have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
              s.val = 32 ∨ s.val = 36 := by decide
          exact hf ⟨r, Nat.lt_succ_of_le hr36⟩ (Nat.le_of_not_lt hr32) hret
        have h0 := harith ((ps24.map Pure.GroupDesc.physBytes).sum)
          ((psMid.map Pure.GroupDesc.physBytes).sum) hlt24_le bmid.1
        rcases hr_or with rfl | rfl
        · have hz32 := hb32.2 hall0; have hm32 : Pure.maxSmallRootPhys 32 = 65536 := by decide
          have := hb36.1; omega
        · have hz36 := hb36.2 hall0; have hm36 : Pure.maxSmallRootPhys 36 = 131072 := by decide
          have := hb32.1; omega

set_option maxRecDepth 200000 in
/-- Tight `e ∈ {0, 1, 2}` pool-overhead bound at `lt = 2` (`slottedUserAllocCount st ≤ e + 2`):
    `smallSpent gidLo bStart bEnd st ≤ poolReserve e + swissSurplus st`, enabling
    `borrow_stdout_heapCore` to carve `180,224` B (`mallocPhysCost 1024`) even when two
    `SwissTable` allocations are simultaneously live. -/
theorem smallSpent_le_poolReserve_of_le_add_two {st : Pure.MallocngState}
    {e gidLo bStart bEnd : Nat}
    (hinv : Pure.MallocngStateInv st) (hcw : CommonStructWf st)
    (he2 : e ≤ 2)
    (hsl : Pure.slottedUserAllocCount st ≤ e + 2)
    (hwf : ∀ g ∈ st.groups, isPoolSmall gidLo bStart bEnd g = true → PoolSmallGroupWf g)
    (hcnt_ok : PoolCountsOk gidLo bStart bEnd st) :
    smallSpent gidLo bStart bEnd st ≤ poolReserve e + swissSurplus st := by
  have hsl4 : Pure.slottedUserAllocCount st ≤ 4 := by omega
  let ps := st.groups.filter (isPoolSmall gidLo bStart bEnd)
  have hpart32 := sum_filter_partition ps (fun g => decide (g.sc < 32)) Pure.GroupDesc.physBytes
  let ps_lt32 := ps.filter (fun g => decide (g.sc < 32))
  let ps_med := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && !decide (g.sc < 32))
  have hps_med : ps.filter (fun g => !decide (g.sc < 32)) = ps_med := by
    dsimp only [ps, ps_med]; rw [List.filter_filter]
    exact List.filter_congr fun _ _ => Bool.and_comm _ _
  have hpart24 := sum_filter_partition ps_lt32 (fun g => decide (g.sc < 24)) Pure.GroupDesc.physBytes
  let ps24 := st.groups.filter (fun g => isPoolSmall gidLo bStart bEnd g && decide (g.sc < 24))
  let psMid := st.groups.filter (fun g =>
    isPoolSmall gidLo bStart bEnd g && decide (24 ≤ g.sc ∧ g.sc < 32))
  have hps24_eq : ps_lt32.filter (fun g => decide (g.sc < 24)) = ps24 := by
    dsimp only [ps_lt32, ps, ps24]; rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g <;> by_cases h24 : g.sc < 24 <;>
      by_cases h32 : g.sc < 32 <;> simp [h24, h32] <;> omega
  have hpsMid_eq : ps_lt32.filter (fun g => !decide (g.sc < 24)) = psMid := by
    dsimp only [ps_lt32, ps, psMid]; rw [List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g
    · simp
    · by_cases h24 : g.sc < 24 <;> by_cases h32 : g.sc < 32 <;> simp [h24, h32] <;> omega
  have hmed_af_split := sum_filter_partition ps_med Pure.GroupDesc.isAllFree Pure.GroupDesc.physBytes
  let af_med := ps_med.filter Pure.GroupDesc.isAllFree
  have haf_part32 := sum_filter_partition af_med (·.sc == 32) Pure.GroupDesc.physBytes
  let p32 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 32)
  let p36 : Pure.GroupDesc → Bool := fun g => isPoolSmall gidLo bStart bEnd g && (g.sc == 36)
  have haf32_eq : af_med.filter (·.sc == 32) = (st.groups.filter p32).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p32]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g _ => ?_
    cases isPoolSmall gidLo bStart bEnd g <;> cases g.isAllFree <;> by_cases h : g.sc = 32 <;> simp [h]
  have haf36_eq : af_med.filter (fun g => !(g.sc == 32)) =
      (st.groups.filter p36).filter Pure.GroupDesc.isAllFree := by
    dsimp only [af_med, ps_med, p36]; rw [List.filter_filter, List.filter_filter, List.filter_filter]
    refine List.filter_congr fun g hg => ?_
    cases hps : isPoolSmall gidLo bStart bEnd g
    · simp
    · cases haf : g.isAllFree
      · simp
      · obtain ⟨hret, _⟩ := hwf g hg hps
        have hle36 : g.sc ≤ 36 := by
          simp only [isPoolSmall, Bool.and_eq_true, decide_eq_true_eq] at hps; exact hps.1.2
        by_cases hlt : g.sc < 32
        · simp [hlt]; intro h36; omega
        · have h32_36 : g.sc = 32 ∨ g.sc = 36 := by
            have hf : ∀ s : Fin 37, 32 ≤ s.val → Pure.isSwissRetainedRootSc s.val = true →
                s.val = 32 ∨ s.val = 36 := by decide
            exact hf ⟨g.sc, Nat.lt_succ_of_le hle36⟩ (Nat.le_of_not_lt hlt) hret
          rcases h32_36 with h32 | h36 <;> simp [*]
  have hb32 := (allFree_class_sum_le hinv hcw.1 32 65536 p32 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    exact ⟨hpg.2, Nat.le_trans (hpg.2 ▸ (hwf g hg hpg.1).2.1) (by decide)⟩).1
  have hb36 := (allFree_class_sum_le hinv hcw.1 36 131072 p36 fun g hg hpg => by
    rw [Bool.and_eq_true, beq_iff_eq] at hpg
    exact ⟨hpg.2, Nat.le_trans (hpg.2 ▸ (hwf g hg hpg.1).2.1) (by decide)⟩).1
  have hnaf_le := med_nonAllFree_sum_le_surplus hinv hcw hwf
  let ulo := ((st.groups.filter (fun g => decide (g.sc < 24))).map Pure.GroupDesc.userAllocCount).sum
  let uhi := ((st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48))).map
    Pure.GroupDesc.userAllocCount).sum
  have hu_sum : ulo + uhi = Pure.slottedUserAllocCount st := by
    unfold Pure.slottedUserAllocCount
    have hp := sum_filter_partition (st.groups.filter (fun g => decide (g.sc < 48)))
      (fun g => decide (g.sc < 24)) Pure.GroupDesc.userAllocCount
    have e1 : (st.groups.filter (fun g => decide (g.sc < 48))).filter (fun g => decide (g.sc < 24)) =
        st.groups.filter (fun g => decide (g.sc < 24)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun g _ => by by_cases h : g.sc < 24 <;> simp [h] <;> omega
    have e2 : (st.groups.filter (fun g => decide (g.sc < 48))).filter (fun g => !decide (g.sc < 24)) =
        st.groups.filter (fun g => decide (24 ≤ g.sc ∧ g.sc < 48)) := by
      rw [List.filter_filter]
      exact List.filter_congr fun g _ => by
        by_cases h24 : g.sc < 24 <;> by_cases h48 : g.sc < 48 <;> simp [h24, h48] <;> omega
    dsimp only [ulo, uhi]; rw [hp, e1, e2]
  have blt24 := (lt24_small_bound hinv hcw.1 hwf hcnt_ok hsl4).1
  have bmid := (mid24_32_small_bound hinv hcw.1 hwf hcnt_ok hsl4).1
  change (ps24.map Pure.GroupDesc.physBytes).sum ≤
    (if ulo == 0 then 20480 else if ulo == 1 then 28672 else 49152) at blt24
  change (psMid.map Pure.GroupDesc.physBytes).sum ≤
    73728 + 16384 * uhi + (if 1 ≤ uhi then 16384 else 0) at bmid
  have hsp_eq : smallSpent gidLo bStart bEnd st =
      (ps24.map Pure.GroupDesc.physBytes).sum +
      (psMid.map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p32).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      (((st.groups.filter p36).filter Pure.GroupDesc.isAllFree).map Pure.GroupDesc.physBytes).sum +
      ((ps_med.filter (fun g => !g.isAllFree)).map Pure.GroupDesc.physBytes).sum := by
    unfold smallSpent; change (ps.map Pure.GroupDesc.physBytes).sum = _
    rw [hpart32, hps_med, hpart24, hps24_eq, hpsMid_eq, hmed_af_split]
    change _ + ((af_med.map Pure.GroupDesc.physBytes).sum + _) = _
    rw [haf_part32, haf32_eq, haf36_eq]; omega
  dsimp only [ps_med] at hsp_eq
  have hres_val : poolReserve e = (if e == 0 then 344064 else 344064 + 12288 + 16384 * (e - 1)) := rfl
  rw [hres_val]
  by_cases hu0 : ulo = 0
  · simp [hu0] at blt24; by_cases hh1 : 1 ≤ uhi <;>
      rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
      simp [hh1] at bmid ⊢ <;> omega
  · by_cases hu1 : ulo = 1
    · simp [hu1] at blt24; by_cases hh1 : 1 ≤ uhi <;>
        rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
        simp [hh1] at bmid ⊢ <;> omega
    · simp [beq_false_of_ne hu0, beq_false_of_ne hu1] at blt24; by_cases hh1 : 1 ≤ uhi <;>
        rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2) with rfl | rfl | rfl <;>
        simp [hh1] at bmid ⊢ <;> omega

end VerifiedLibraries.Mallocng

end
