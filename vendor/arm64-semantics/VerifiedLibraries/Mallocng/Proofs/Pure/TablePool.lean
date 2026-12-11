/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Pure.AllocSlotMask

/-!
# Pure `SwissTable` Pool Definitions & Small-Usage Bounds (`VerifiedLibraries.Mallocng.Proofs.Pure.TablePool`)

Pure `SwissTable` allocation request predicates (`tableAllocBytes`, `IsSwissTableReq`), steady-state
pool overhead (`HASHBROWN_POOL_OVERHEAD = 524,288` B), per-table net budget cost (`tableAllocCost`),
and small-usage root `mmap` group size bounds (`inUse < 8`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. `SwissTable` Allocation Sizes & Net Pool Cost -/

/-- Exact `RawTableInner` byte size for `buckets = 2^k` (`k ≥ 2`) with `elem_size = 16`, `align = 8`:
    `16 * buckets + buckets + 8 = 17 * buckets + 8`. -/
def tableAllocBytes (buckets : Nat) : Nat :=
  17 * buckets + 8

/-- Valid `SwissTable` allocation request sizes (`buckets = 2^k` for `2 ≤ k ≤ 30`, from `76` B up to
    `18,253,611,016` B `< 20 GiB = MAX_MALLOC_REQ`). -/
def IsSwissTableReq (req : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ req = tableAllocBytes (2 ^ k)

/-- Decidable boolean test equivalent to `IsSwissTableReq req`. -/
def isSwissTableReqBool (req : Nat) : Bool :=
  (List.range 29).any (fun i => req == tableAllocBytes (2 ^ (i + 2)))

theorem isSwissTableReqBool_iff {req : Nat} :
    isSwissTableReqBool req = true ↔ IsSwissTableReq req := by
  unfold isSwissTableReqBool IsSwissTableReq
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 2, by omega, by omega, rfl⟩
  · rintro ⟨k, hk2, hk30, rfl⟩
    exact ⟨k - 2, by omega, by rw [show k - 2 + 2 = k by omega]⟩

/-- Fixed one-time physical-memory pool overhead (`512 KiB = 524,288` B) covering small-table slab
    groups (`k = 2..8`), retained `active[32]` / `active[36]` medium groups, `meta_area` pages, and
    the `OnceLock<Stdout>` initialization borrow (`mallocPhysCost 1024 = 180,224` B). -/
def HASHBROWN_POOL_OVERHEAD : Nat := 524288

/-- Per-table net physical-memory cost charged against `Pool.netBudget` while a `SwissTable`
    backing block of `req` bytes is live (and refunded in full on `free`). -/
def tableAllocCost (req : Nat) : Nat :=
  if req < 8000 then 0
  else if req = 8712 then 65536
  else if req = 17416 then 131072
  else if req = 34824 then 262144
  else if req = 69640 then 524288
  else ((req + 20 + 4095) / 4096) * 4096

theorem tableAllocCost_of_ge_mmap {req : Nat} (hge : MMAP_THRESHOLD ≤ req) :
    tableAllocCost req = Arm64.Process.pageAlignUp (req + 20) := by
  have hm : MMAP_THRESHOLD = 131052 := rfl
  unfold tableAllocCost Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  simp only [show ¬ req < 8000 by omega, show req ≠ 8712 by omega, show req ≠ 17416 by omega,
    show req ≠ 34824 by omega, show req ≠ 69640 by omega, ↓reduceIte]

theorem isSwissTableReq_bounds {req : Nat} (h : IsSwissTableReq req) :
    76 ≤ req ∧ req ≤ MAX_MALLOC_REQ := by
  rcases h with ⟨k, hk2, hk30, rfl⟩
  unfold tableAllocBytes MAX_MALLOC_REQ
  have hlo : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk2
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk30
  omega

/-- Exhaustive enumeration of `IsSwissTableReq req` below `MMAP_THRESHOLD` (`k = 2..12`). -/
theorem isSwissTableReq_lt_mmap_cases {req : Nat}
    (h : IsSwissTableReq req) (hlt : req < MMAP_THRESHOLD) :
    req = 76 ∨ req = 144 ∨ req = 280 ∨ req = 552 ∨ req = 1096 ∨ req = 2184 ∨ req = 4360 ∨
    req = 8712 ∨ req = 17416 ∨ req = 34824 ∨ req = 69640 := by
  rcases h with ⟨k, hk2, hk30, rfl⟩
  by_cases hk12 : k ≤ 12
  · have hfin : ∀ j : Fin 11,
        let r := tableAllocBytes (2 ^ (j.val + 2))
        r = 76 ∨ r = 144 ∨ r = 280 ∨ r = 552 ∨ r = 1096 ∨ r = 2184 ∨ r = 4360 ∨
        r = 8712 ∨ r = 17416 ∨ r = 34824 ∨ r = 69640 := by decide
    have hj := hfin ⟨k - 2, by omega⟩
    dsimp only at hj
    rwa [show k - 2 + 2 = k by omega] at hj
  · exfalso
    have h13 : 2 ^ 13 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    unfold tableAllocBytes MMAP_THRESHOLD at hlt
    omega

/-! ## 2. Small-Usage Root `mmap` Group Bounds (`inUse < 8`) -/

/-- Maximum root `mmap` group byte size (`pgLen = mapPages * 4096`) allocated by `alloc_slot(sc, req)`
    when `usage_by_class[sc] < 8` (`cnt ≤ 7` for `9 ≤ sc < 48`, `cnt ≤ 31` for `7 ≤ sc ≤ 8`). -/
def maxSmallRootPhys (sc : Nat) : Nat :=
  if sc < 7 then 0
  else if sc ≤ 8 then 8192
  else if sc % 4 == 0 then Arm64.Process.pageAlignUp (7 * sizeClassStride sc + 16)
  else if sc % 4 == 1 then Arm64.Process.pageAlignUp (3 * sizeClassStride sc + 16)
  else if sc % 4 == 2 then Arm64.Process.pageAlignUp (5 * sizeClassStride sc + 16)
  else if sc ≤ 23 then 4096
  else Arm64.Process.pageAlignUp (sizeClassStride sc + 16)

theorem maxSmallRootPhys_swiss_med :
    maxSmallRootPhys 32 = 65536 ∧
    maxSmallRootPhys 36 = 131072 ∧
    maxSmallRootPhys 40 = 262144 ∧
    maxSmallRootPhys 44 = 524288 := by
  decide

/-- The 10 slotted root `mmap` size classes (`sc < 39`) reachable by `SwissTable` allocations
    (`k = 2..10`) under `inUse < 8` (including nested parent chain `15 → 19 → 23` and `+1`
    neighbor bumps in `__libc_malloc_impl` for `sc0 < 32`). -/
def isSwissRetainedRootSc (sc : Nat) : Bool :=
  sc == 16 || sc == 20 || sc == 21 || sc == 23 || sc == 24 ||
  sc == 25 || sc == 28 || sc == 29 || sc == 32 || sc == 36

theorem sum_swissRetainedRootSc :
    (((List.range 39).filter isSwissRetainedRootSc).map maxSmallRootPhys).sum ≤ 319488 := by
  decide

theorem maxSmallRootPhys_le_36864_of_lt32 {sc : Nat} (hsc : sc < 32) :
    maxSmallRootPhys sc ≤ 36864 :=
  (by decide : ∀ s : Fin 32, maxSmallRootPhys s.val ≤ 36864) ⟨sc, hsc⟩

theorem maxSmallRootPhys_le_921600 {sc : Nat} (hsc : sc < 48) :
    maxSmallRootPhys sc ≤ 921600 :=
  (by decide : ∀ s : Fin 48, maxSmallRootPhys s.val ≤ 921600) ⟨sc, hsc⟩

/-- Under `inUse < 8`, nested `alloc_slot` from any small `SwissTable` class in
    `[4, 5, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29]` only ever visits classes in
    `[4, 5, 9, 12, 13, 15, 16, 17, 19, 20, 21, 23, 24, 25, 28, 29]`, whose root `mmap` classes
    (`2048 < cnt * stride + 16`) all satisfy `isSwissRetainedRootSc sc = true`! -/
def isSwissSmallChainSc (sc : Nat) : Bool :=
  sc == 4 || sc == 5 || sc == 9 || sc == 12 || sc == 13 || sc == 15 ||
  sc == 16 || sc == 17 || sc == 19 || sc == 20 || sc == 21 || sc == 23 ||
  sc == 24 || sc == 25 || sc == 28 || sc == 29

/-- Size classes (`sc0` and optional `+1` bump for even `sc0 < 32`, `sc0 ≠ 6`) chosen by
    `__libc_malloc_impl` for slotted `SwissTable` requests (`req < MMAP_THRESHOLD`). -/
theorem swissSlotted_sizeClass_props {req sc : Nat}
    (hswiss : IsSwissTableReq req) (hlt : req < MMAP_THRESHOLD)
    (hsc_choice : sc = sizeToClass req ∨ (sizeToClass req < 32 ∧ sizeToClass req % 2 = 0 ∧
      sizeToClass req ≠ 6 ∧ sc = sizeToClass req + 1)) :
    (req < 8000 ∧ isSwissSmallChainSc sc = true) ∨
    (req = 8712 ∧ sc = 32 ∧ tableAllocCost req = 65536) ∨
    (req = 17416 ∧ sc = 36 ∧ tableAllocCost req = 131072) ∨
    (req = 34824 ∧ sc = 40 ∧ tableAllocCost req = 262144) ∨
    (req = 69640 ∧ sc = 44 ∧ tableAllocCost req = 524288) := by
  have hcases := isSwissTableReq_lt_mmap_cases hswiss hlt
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨_, heven, _, _⟩
    · left; decide
    · exfalso; revert heven; decide
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨_, _, _, rfl⟩ <;> left <;> decide
  · rcases hsc_choice with rfl | ⟨h32, _, _, _⟩
    · right; left; decide
    · exfalso; revert h32; decide
  · rcases hsc_choice with rfl | ⟨h32, _, _, _⟩
    · right; right; left; decide
    · exfalso; revert h32; decide
  · rcases hsc_choice with rfl | ⟨h32, _, _, _⟩
    · right; right; right; left; decide
    · exfalso; revert h32; decide
  · rcases hsc_choice with rfl | ⟨h32, _, _, _⟩
    · right; right; right; right; decide
    · exfalso; revert h32; decide

/-- Sharp `alloc_slot(sc, req)` physical-memory reserve when `∀ k < 48, usage_by_class[k] < 8`
    AND `freeMetaRing ≠ [] ∨ 0 < availMetaCount` (`0` new `meta_area` pages needed!). -/
def allocSlotFastMetaSmallNeed (sc : Nat) : Nat :=
  if sc < 28 then 20480
  else Nat.max 16384 (maxSmallRootPhys sc)

theorem allocSlotFastMetaSmallNeed_swiss {sc req : Nat}
    (hswiss : IsSwissTableReq req) (hlt : req < MMAP_THRESHOLD)
    (hsc_choice : sc = sizeToClass req ∨ (sizeToClass req < 32 ∧ sizeToClass req % 2 = 0 ∧
      sizeToClass req ≠ 6 ∧ sc = sizeToClass req + 1)) :
    (req < 8000 ∧ isSwissSmallChainSc sc = true ∧
      (isSwissRetainedRootSc sc = false → allocSlotFastMetaSmallNeed sc ≤ 20480) ∧
      (isSwissRetainedRootSc sc = true → allocSlotFastMetaSmallNeed sc ≤ maxSmallRootPhys sc + 16384)) ∨
    (8000 ≤ req ∧ allocSlotFastMetaSmallNeed sc = tableAllocCost req + 0 ∧ sc < 48) := by
  have hp := swissSlotted_sizeClass_props hswiss hlt hsc_choice
  rcases hp with ⟨hlt8, hchain⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
  · left
    have hlt48 : sc < 48 := Classical.byContradiction fun hge => by
      have : isSwissSmallChainSc sc = false := by
        unfold isSwissSmallChainSc
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
        omega
      rw [this] at hchain; nomatch hchain
    have hfin : ∀ s : Fin 48, isSwissSmallChainSc s.val = true →
        (isSwissRetainedRootSc s.val = false → allocSlotFastMetaSmallNeed s.val ≤ 20480) ∧
        (isSwissRetainedRootSc s.val = true → allocSlotFastMetaSmallNeed s.val ≤ maxSmallRootPhys s.val + 16384) := by
      decide
    exact ⟨hlt8, hchain, (hfin ⟨sc, hlt48⟩ hchain).1, (hfin ⟨sc, hlt48⟩ hchain).2⟩
  all_goals right; decide

end VerifiedLibraries.Mallocng.Pure

end
