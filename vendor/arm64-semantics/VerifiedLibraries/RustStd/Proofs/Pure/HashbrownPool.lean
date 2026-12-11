/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure
public import VerifiedLibraries.RustStd.Proofs.Pure.StdinPure

/-!
# Pure `Hashbrown` `SwissTable` Pool & Tightened `Stdin` Budget Math (`VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool`)

Pure `SwissTable` backing-allocation sizing (`tableAllocBytes`, `IsSwissTableReq`, `tableAllocCost`),
pool overhead constants (`HASHBROWN_MAX_STDIN`, `HASHBROWN_POOL_OVERHEAD`, `hashbrownNetBudget`),
and the tightened 6-branch non-OOM `Stdin::read_to_end` physical-memory budget theorem
`stdin_probe_and_loop_hashbrown_budget`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.*.Proofs.Pure.*` (`pure-import-boundary`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. `Hashbrown` `Stdin` & `SwissTable` Pool Constants -/

/-- Maximum supported `stdin` byte length (`10 GiB`), matching `MAX_STDIN_LEN` and
    `HashbrownCliMaxStdin`. -/
def HASHBROWN_MAX_STDIN : Nat := 10 * 2 ^ 30

@[simp] theorem hashbrown_max_stdin_eq : HASHBROWN_MAX_STDIN = MAX_STDIN_LEN := rfl

/-- Allocation byte size `17 * buckets + 8` (`16 * buckets` bucket bytes + `buckets + 8` control
    bytes) for an allocated `RawTable<(u64, u64)>` with `buckets = 2^k ≥ 4`. -/
def tableAllocBytes (buckets : Nat) : Nat :=
  17 * buckets + 8

/-- Valid `SwissTable` backing-allocation byte size (`17 * 2^k + 8` for `2 ≤ k ≤ 30`, ranging from
    `76` B up to `18,253,611,016` B `< 20 GiB = MAX_MALLOC_REQ`). -/
def IsSwissTableReq (req : Nat) : Prop :=
  ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ req = tableAllocBytes (2 ^ k)

/-- Fixed physical-memory pool overhead (`524,288` B = `512 KiB`: `180,224` B reserved for lazy
    `Stdout` `LineWriter` initialization + `262,144` B covering all 7 `sc < 32` `SwissTable`
    size classes `{3, 8, 12, 16, 20, 24, 28}` even at max `cnt ≤ 31` + `81,920` B `meta_area`
    page reserve) carved once after `Stdin::read_to_end`. -/
def HASHBROWN_POOL_OVERHEAD : Nat := 524288

/-- Tightened `Stdin::read_to_end` physical-memory budget:
    piecewise-monotone step bound on `mallocPhysCost cap0 + growLoopPhysNeed 32 cap0 L` across
    `L ≤ 4095`, `L ≤ 16383`, `L ≤ 32767`, `L ≤ 65535`, `L < 131052`, and `L ≥ 131052`. -/
def hashbrownStdinPhysBound (L : Nat) : Nat :=
  if L ≤ 4095 then 1960000
  else if L ≤ 16383 then 3950000
  else if L ≤ 32767 then 5030000
  else if L ≤ 65535 then 6110000
  else if L < 131052 then 6390000
  else 6480000 + 3 * L

/-- Dynamic physical-memory cost charged to `HashbrownTableAlloc.Pool` for a live `SwissTable`
    backing allocation of byte size `req = 17 * 2^k + 8` (`2 ≤ k ≤ 30`):
    - `k = 2..8` (`req < 8,000`, `sc ∈ {3, 8, 12, 16, 20, 24, 28} < 32`): `0` B (covered once by
      the permanent `sc < 32` `bounces` pool inside `HASHBROWN_POOL_OVERHEAD`),
    - `k = 9..12` (`req ∈ {8712, 17416, 34824, 69640}`, `sc ∈ {32, 36, 40, 44} ≥ 32`): `cnt = 7`
      root `mmap` group size (`64 KiB`, `128 KiB`, `256 KiB`, `512 KiB`), immediately `munmap`ped
      by `nontrivial_free` on `free` since `sc ≥ 32` has no `bounces` retention (or `0` B when
      sharing `Stdin`'s single live group in `sc`),
    - `k = 13..30` (`req ≥ 131,052`, `sc = 63`): `pageAlignUp (req + 20)`, immediately `munmap`ped
      on `free`. -/
def tableAllocCost (req : Nat) : Nat :=
  if req < 8000 then 0
  else if req = 8712 then 65536
  else if req = 17416 then 131072
  else if req = 34824 then 262144
  else if req = 69640 then 524288
  else ((req + 20 + 4095) / 4096) * 4096

/-- Net physical-memory budget available inside `HashbrownTableAlloc.Pool` for live `SwissTable`
    backing allocations after deducting `_start` (`altStackTotalPgLen ≤ 528,384` B),
    `OnceLock<Stdin>` (`524,288` B), `hashbrownStdinPhysBound stdinLen`, and
    `HASHBROWN_POOL_OVERHEAD` (`524,288` B) from `8 * 2^20 + 8 * stdinLen` (`8,388,608 + 8 * L`). -/
def hashbrownNetBudget (stdinLen : Nat) : Nat :=
  6811648 + 8 * stdinLen - hashbrownStdinPhysBound stdinLen

theorem tableAllocCost_of_ge_mmap {req : Nat} (hge : Mallocng.Pure.MMAP_THRESHOLD ≤ req) :
    tableAllocCost req = Arm64.Process.pageAlignUp (req + 20) := by
  have ht : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
  unfold tableAllocCost Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem isSwissTableReq_bounds {req : Nat} (h : IsSwissTableReq req) :
    76 ≤ req ∧ req ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
  rcases h with ⟨k, hk2, hk30, rfl⟩
  unfold tableAllocBytes Mallocng.Pure.MAX_MALLOC_REQ
  have hlo : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk2
  have hhi : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  omega

/-! ## 2. Tightened 6-Branch `Stdin::read_to_end` Budget Theorem -/

/-- Telescoping bound in the individual-`mmap` regime (`cap ≥ MMAP_THRESHOLD = 131,052`):
    each `realloc` refunds `pageAlignUp (cap + 20)`, so net overhead per doubling is `16,384` B. -/
private theorem growLoopPhysNeed_large_telescope_tight (fuel cap L : Nat)
    (hlarge : Mallocng.Pure.MMAP_THRESHOLD ≤ cap) (hcap2 : cap ≤ 2 * L) :
    growLoopPhysNeed fuel cap L + Mallocng.Pure.freePhysRefund cap ≤
      3 * L + 25000 + 16384 * fuel := by
  have hthresh : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
  induction fuel generalizing cap with
  | zero =>
    have hnot_lt_cap : ¬ cap < Mallocng.Pure.MMAP_THRESHOLD := by omega
    have href_cap_le : Mallocng.Pure.freePhysRefund cap ≤ cap + 4116 := by
      unfold Mallocng.Pure.freePhysRefund
      simp only [hnot_lt_cap, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      omega
    simp only [growLoopPhysNeed]
    omega
  | succ f ih =>
    have hnot_lt_cap : ¬ cap < Mallocng.Pure.MMAP_THRESHOLD := by omega
    have href_cap_le : Mallocng.Pure.freePhysRefund cap ≤ cap + 4116 := by
      unfold Mallocng.Pure.freePhysRefund
      simp only [hnot_lt_cap, ↓reduceIte]
      unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
      omega
    simp only [growLoopPhysNeed]
    by_cases hle : cap ≤ L
    · simp only [hle, ↓reduceIte]
      have h32 : 32 ≤ cap := by omega
      have hnew_eq : defaultReadGrowCap cap = 2 * cap := defaultReadGrowCap_eq_double h32
      have hnew_large : Mallocng.Pure.MMAP_THRESHOLD ≤ defaultReadGrowCap cap := by omega
      have hnew_le2 : defaultReadGrowCap cap ≤ 2 * L := by omega
      have hnot_lt_new : ¬ defaultReadGrowCap cap < Mallocng.Pure.MMAP_THRESHOLD := by omega
      have hcost_new :
          Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) =
            Mallocng.Pure.freePhysRefund (defaultReadGrowCap cap) + 16384 := by
        unfold Mallocng.Pure.reallocPhysCost Mallocng.Pure.mallocPhysCost Mallocng.Pure.freePhysRefund
        simp [hnot_lt_new]
      have href_new_le :
          Mallocng.Pure.freePhysRefund (defaultReadGrowCap cap) ≤ defaultReadGrowCap cap + 4116 := by
        unfold Mallocng.Pure.freePhysRefund
        simp only [hnot_lt_new, ↓reduceIte]
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
        omega
      have hR_le_C :
          Mallocng.Pure.freePhysRefund cap ≤ Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) :=
        Mallocng.Pure.freePhysRefund_le_mallocPhysCost (by omega)
      have hih := ih (defaultReadGrowCap cap) hnew_large hnew_le2
      have hmax_le : Nat.max (Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap))
          (growLoopPhysNeed f (defaultReadGrowCap cap) L +
            Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) -
            Mallocng.Pure.freePhysRefund cap) ≤
          3 * L + 25000 + 16384 * (f + 1) - Mallocng.Pure.freePhysRefund cap :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
    · simp only [hle, ↓reduceIte]
      omega

/-- Peel small-regime steps (`cap < MMAP_THRESHOLD`, where `freePhysRefund cap = 0`) into a pure
    `(remFuel, largeCap, smallCost)` triple independent of `L` whenever `MMAP_THRESHOLD ≤ L`. -/
private def peelSmallGrowHb : Nat → Nat → Nat × Nat × Nat
  | 0, cap => (0, cap, 0)
  | k + 1, cap =>
    if cap < Mallocng.Pure.MMAP_THRESHOLD then
      let newCap := defaultReadGrowCap cap
      let r := peelSmallGrowHb k newCap
      (r.1, r.2.1, Mallocng.Pure.reallocPhysCost newCap + r.2.2)
    else
      (k + 1, cap, 0)

private theorem peelSmallGrowHb_eq (k cap L : Nat)
    (hL : Mallocng.Pure.MMAP_THRESHOLD ≤ L) :
    growLoopPhysNeed k cap L =
      (peelSmallGrowHb k cap).2.2 +
        growLoopPhysNeed (peelSmallGrowHb k cap).1 (peelSmallGrowHb k cap).2.1 L := by
  induction k generalizing cap with
  | zero => simp [peelSmallGrowHb, growLoopPhysNeed]
  | succ f ih =>
    by_cases hlt : cap < Mallocng.Pure.MMAP_THRESHOLD
    · have hle : cap ≤ L := Nat.le_of_lt (Nat.lt_of_lt_of_le hlt hL)
      have href0 : Mallocng.Pure.freePhysRefund cap = 0 := by
        unfold Mallocng.Pure.freePhysRefund
        simp [hlt]
      have hlhs : growLoopPhysNeed (f + 1) cap L =
          Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) +
            growLoopPhysNeed f (defaultReadGrowCap cap) L := by
        simp only [growLoopPhysNeed, hle, ↓reduceIte, href0, Nat.sub_zero]
        exact Nat.le_antisymm
          (Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_of_eq (Nat.add_comm _ _)⟩)
          (Nat.le_trans (Nat.le_of_eq (Nat.add_comm _ _)) (Nat.le_max_right _ _))
      have hrhs : peelSmallGrowHb (f + 1) cap =
          let r := peelSmallGrowHb f (defaultReadGrowCap cap)
          (r.1, r.2.1, Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) + r.2.2) := by
        simp only [peelSmallGrowHb, hlt, ↓reduceIte]
      rw [hlhs, hrhs, ih (defaultReadGrowCap cap)]
      dsimp only
      omega
    · have hrhs : peelSmallGrowHb (f + 1) cap = (f + 1, cap, 0) := by
        simp only [peelSmallGrowHb, hlt, ↓reduceIte]
      rw [hrhs]
      simp

private theorem probe_hashbrown_bounds_fin (i : Fin 25) :
    let cap0 := i.val + 8
    let r := peelSmallGrowHb STDIN_GROW_FUEL cap0
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 4095 ≤ 1960000 ∧
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 16383 ≤ 3950000 ∧
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 32767 ≤ 5030000 ∧
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 65535 ≤ 6110000 ∧
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 131051 ≤ 6390000 ∧
    Mallocng.Pure.MMAP_THRESHOLD ≤ r.2.1 ∧
    r.2.1 ≤ 262104 ∧
    Mallocng.Pure.mallocPhysCost cap0 + r.2.2 + 25000 + 16384 * r.1 ≤
      6480000 + Mallocng.Pure.freePhysRefund r.2.1 := by
  revert i; decide

/-- Tightened 6-branch non-OOM `Stdin::read_to_end` budget theorem: for any `stdin` byte count `L`
    and any initial probe read `1 ≤ n0 ≤ 32`, the initial `small_probe_read` allocation
    (`cap0 = rawVecGrowCap 0 n0`) plus all subsequent `default_read_to_end` doublings fit inside
    `hashbrownStdinPhysBound L` and `stdinReadSlotsBudget` (`1280` `vaSlots`). -/
theorem stdin_probe_and_loop_hashbrown_budget {n0 L : Nat}
    (_hn1 : 1 ≤ n0) (hn32 : n0 ≤ 32) :
    let cap0 := rawVecGrowCap 0 n0
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 L ≤
      hashbrownStdinPhysBound L ∧
    Mallocng.Pure.mallocSlotsCost cap0 + growLoopSlotsNeed STDIN_GROW_FUEL cap0 L ≤
      stdinReadSlotsBudget := by
  dsimp only
  let cap0 := rawVecGrowCap 0 n0
  have hcap_bounds : 8 ≤ cap0 ∧ cap0 ≤ 32 := by
    have h8 := rawVecGrowCap_ge_eight 0 n0
    have hle : cap0 ≤ 32 := rawVecGrowCap_le_of_bounds hn32 (by omega) (by omega)
    exact ⟨h8, hle⟩
  let idx : Fin 25 := ⟨cap0 - 8, by omega⟩
  have hidx_eq : idx.val + 8 = cap0 := by dsimp [idx]; omega
  have hfin := probe_hashbrown_bounds_fin idx
  dsimp only at hfin
  rw [hidx_eq] at hfin
  rcases hfin with ⟨hb4095, hb16383, hb32767, hb65535, hb131051, hlarge, hcap_hi, hpeel_cost⟩
  constructor
  · change Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 L ≤
      hashbrownStdinPhysBound L
    unfold hashbrownStdinPhysBound
    by_cases h1 : L ≤ 4095
    · simp only [h1, ↓reduceIte]
      have hm := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0) h1
      omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : L ≤ 16383
      · simp only [h2, ↓reduceIte]
        have hm := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0) h2
        omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : L ≤ 32767
        · simp only [h3, ↓reduceIte]
          have hm := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0) h3
          omega
        · simp only [h3, ↓reduceIte]
          by_cases h4 : L ≤ 65535
          · simp only [h4, ↓reduceIte]
            have hm := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0) h4
            omega
          · simp only [h4, ↓reduceIte]
            by_cases h5 : L < 131052
            · simp only [h5, ↓reduceIte]
              have hm := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0)
                (L1 := L) (L2 := 131051) (by omega)
              omega
            · simp only [h5, ↓reduceIte]
              have hthresh : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
              have hL_ge : Mallocng.Pure.MMAP_THRESHOLD ≤ L := by omega
              have hpeel_eq := peelSmallGrowHb_eq STDIN_GROW_FUEL cap0 L hL_ge
              have htele := growLoopPhysNeed_large_telescope_tight
                (peelSmallGrowHb STDIN_GROW_FUEL cap0).1
                (peelSmallGrowHb STDIN_GROW_FUEL cap0).2.1 L hlarge (by omega)
              omega
  · exact (stdin_probe_and_loop_budget _hn1 hn32).2

end VerifiedLibraries.RustStd.Pure

end
