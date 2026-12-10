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

/-!
# Pure `Stdin` & `default_read_to_end` Doubling Budget Math (`VerifiedLibraries.RustStd.Proofs.Pure.StdinPure`)

Pure capacity-doubling simulation, telescoping `mallocng` physical-memory / `vaSlots` bounds,
and 64-bit register arithmetic lemmas proving that `std::io::default_read_to_end::<Stdin>` and
`<std::io::Stdin as std::io::Read>::read_to_end` never run out of memory for any `stdin` stream
of length `L ≤ 10 GiB` under `6,800,000 + 4 * L` B physical memory (`< 8 MiB + 8 * L`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.*.Proofs.Pure.*` (`pure-import-boundary`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. `Stdin` Capacity & Budget Constants -/

/-- Maximum supported `stdin` byte length (`10 GiB`), matching `LineCountCliMaxStdin`. -/
def MAX_STDIN_LEN : Nat := 10 * 2 ^ 30

/-- Default heap buffer size (`8192` bytes) allocated by `OnceLock<Stdin>::initialize` for
    `BufReader<StdinRaw>`. -/
def STDIN_BUF_CAP : Nat := 8192

/-- Loop fuel (`32` doublings: `8 * 2 ^ 32 = 32 GiB > 10 GiB`) sufficient for every
    `default_read_to_end` capacity-growth chain starting at `cap ≥ 8`. -/
def STDIN_GROW_FUEL : Nat := 32

/-- Sufficient `physMem` budget (`6,800,000 + 4 * L` B) for reading an `L`-byte `stdin` stream into
    an initially empty `Vec<u8>`, leaving `1,588,608 + 4 * L` B headroom inside `8 MiB + 8 * L`. -/
def stdinReadPhysBudget (L : Nat) : Nat :=
  6800000 + 4 * L

/-- Sufficient `vaSlots` budget (`1280` ≥ `32 + 32 * 36 = 1184`) for reading an `L`-byte `stdin`
    stream into an initially empty `Vec<u8>`. -/
def stdinReadSlotsBudget : Nat := 1280

@[simp] theorem stdin_buf_phys_cost :
    Mallocng.Pure.mallocPhysCost STDIN_BUF_CAP = 524288 := by decide

@[simp] theorem stdin_buf_slots_cost :
    Mallocng.Pure.mallocSlotsCost STDIN_BUF_CAP = 32 := by decide

/-! ## 2. `default_read_to_end` Growth Step (`max(cap + 32, 2 * cap)`) -/

/-- Exact capacity selected at `default_read_to_end+0x1f8` (`max(cap + 32, 2 * cap)`). -/
def defaultReadGrowCap (cap : Nat) : Nat :=
  Nat.max (cap + 32) (2 * cap)

theorem defaultReadGrowCap_ge_add32 (cap : Nat) :
    cap + 32 ≤ defaultReadGrowCap cap :=
  Nat.le_max_left _ _

theorem defaultReadGrowCap_ge_double (cap : Nat) :
    2 * cap ≤ defaultReadGrowCap cap :=
  Nat.le_max_right _ _

theorem defaultReadGrowCap_gt (cap : Nat) :
    cap < defaultReadGrowCap cap := by
  have h := defaultReadGrowCap_ge_add32 cap
  omega

theorem defaultReadGrowCap_pos (cap : Nat) :
    1 ≤ defaultReadGrowCap cap := by
  have h := defaultReadGrowCap_ge_add32 cap
  omega

theorem defaultReadGrowCap_eq_double {cap : Nat} (h32 : 32 ≤ cap) :
    defaultReadGrowCap cap = 2 * cap := by
  unfold defaultReadGrowCap
  exact Nat.max_eq_right (by omega)

theorem defaultReadGrowCap_le_max_malloc_req {cap maxLen : Nat}
    (hcap : cap ≤ maxLen) (hmax : maxLen ≤ MAX_STDIN_LEN) :
    defaultReadGrowCap cap ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
  unfold defaultReadGrowCap
  have h1 : MAX_STDIN_LEN = 10 * 2 ^ 30 := rfl
  have h2 : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

/-- Fuel invariant preservation: if `maxLen < cap * 2 ^ (fuel + 1)` and `cap ≤ maxLen`, then
    `maxLen < defaultReadGrowCap cap * 2 ^ fuel`. -/
theorem defaultReadGrowCap_fuel_step {fuel cap maxLen : Nat}
    (hbound : maxLen < cap * 2 ^ (fuel + 1)) :
    maxLen < defaultReadGrowCap cap * 2 ^ fuel := by
  have hdbl := defaultReadGrowCap_ge_double cap
  have hpow : 2 * cap * 2 ^ fuel ≤ defaultReadGrowCap cap * 2 ^ fuel :=
    Nat.mul_le_mul_right (2 ^ fuel) hdbl
  have hp : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
  have heq : cap * 2 ^ (fuel + 1) = 2 * cap * 2 ^ fuel := by
    calc cap * 2 ^ (fuel + 1)
      _ = cap * (2 * 2 ^ fuel) := by rw [hp]
      _ = cap * 2 * 2 ^ fuel := by rw [← Nat.mul_assoc]
      _ = 2 * cap * 2 ^ fuel := by rw [Nat.mul_comm cap 2]
  omega

theorem stdin_grow_fuel_init {cap maxLen : Nat}
    (hcap : 8 ≤ cap) (hmax : maxLen ≤ MAX_STDIN_LEN) :
    maxLen < cap * 2 ^ STDIN_GROW_FUEL := by
  unfold MAX_STDIN_LEN STDIN_GROW_FUEL at *
  have h8 : 8 * 2 ^ 32 ≤ cap * 2 ^ 32 := Nat.mul_le_mul_right (2 ^ 32) hcap
  omega

/-! ## 3. Recursive Remaining-Loop `physMem` and `vaSlots` Reserve Functions -/

/-- Exact worst-case `physMem` needed before up to `fuel` iterations of `cap ↦ defaultReadGrowCap cap`
    while `cap ≤ maxLen`, accounting for `freePhysRefund cap` returned after each `realloc`. -/
def growLoopPhysNeed : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, cap, maxLen =>
    if cap ≤ maxLen then
      let newCap := defaultReadGrowCap cap
      let tail := growLoopPhysNeed fuel newCap maxLen
      Nat.max (Mallocng.Pure.reallocPhysCost newCap)
        (tail + Mallocng.Pure.reallocPhysCost newCap - Mallocng.Pure.freePhysRefund cap)
    else 0

/-- Exact worst-case `vaSlots` needed across up to `fuel` iterations of `cap ↦ defaultReadGrowCap cap`
    while `cap ≤ maxLen`. -/
def growLoopSlotsNeed : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel + 1, cap, maxLen =>
    if cap ≤ maxLen then
      let newCap := defaultReadGrowCap cap
      Mallocng.Pure.reallocSlotsCost newCap + growLoopSlotsNeed fuel newCap maxLen
    else 0

/-- One growth step preserves any `slack`-padded `growLoopPhysNeed` lower bound on `physAvail`. -/
theorem growLoopPhysNeed_step_slack {fuel cap maxLen slack physAvail : Nat}
    (hcap_le : cap ≤ maxLen)
    (hphys : growLoopPhysNeed (fuel + 1) cap maxLen + slack ≤ physAvail) :
    let newCap := defaultReadGrowCap cap
    Mallocng.Pure.reallocPhysCost newCap ≤ physAvail ∧
    growLoopPhysNeed fuel newCap maxLen + slack ≤
      physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap := by
  dsimp only
  unfold growLoopPhysNeed at hphys
  simp only [hcap_le, ↓reduceIte] at hphys
  let newCap := defaultReadGrowCap cap
  let tail := growLoopPhysNeed fuel newCap maxLen
  let C := Mallocng.Pure.reallocPhysCost newCap
  let R := Mallocng.Pure.freePhysRefund cap
  have hle_cap : cap ≤ newCap := by
    have := defaultReadGrowCap_gt cap
    omega
  have hR_le_C : R ≤ C := Mallocng.Pure.freePhysRefund_le_mallocPhysCost hle_cap
  have hmax1 : C ≤ Nat.max C (tail + C - R) := Nat.le_max_left _ _
  have hmax2 : tail + C - R ≤ Nat.max C (tail + C - R) := Nat.le_max_right _ _
  change Nat.max C (tail + C - R) + slack ≤ physAvail at hphys
  change C ≤ physAvail ∧ tail + slack ≤ physAvail - C + R
  omega

/-- One growth step preserves any `slack`-padded `growLoopSlotsNeed` lower bound on `slotsAvail`. -/
theorem growLoopSlotsNeed_step_slack {fuel cap maxLen slack slotsAvail : Nat}
    (hcap_le : cap ≤ maxLen)
    (hslots : growLoopSlotsNeed (fuel + 1) cap maxLen + slack ≤ slotsAvail) :
    let newCap := defaultReadGrowCap cap
    Mallocng.Pure.reallocSlotsCost newCap ≤ slotsAvail ∧
    growLoopSlotsNeed fuel newCap maxLen + slack ≤
      slotsAvail - Mallocng.Pure.reallocSlotsCost newCap := by
  dsimp only
  unfold growLoopSlotsNeed at hslots
  simp only [hcap_le, ↓reduceIte] at hslots
  omega

/-! ## 4. Upper Bounds on `growLoopSlotsNeed` and `growLoopPhysNeed` -/

private theorem reallocSlotsCost_le_36 (req : Nat) :
    Mallocng.Pure.reallocSlotsCost req ≤ 36 := by
  unfold Mallocng.Pure.reallocSlotsCost Mallocng.Pure.mallocSlotsCost
  by_cases h : req < Mallocng.Pure.MMAP_THRESHOLD <;> simp [h]

theorem growLoopSlotsNeed_le (fuel cap maxLen : Nat) :
    growLoopSlotsNeed fuel cap maxLen ≤ 36 * fuel := by
  induction fuel generalizing cap with
  | zero => simp [growLoopSlotsNeed]
  | succ f ih =>
    unfold growLoopSlotsNeed
    by_cases h : cap ≤ maxLen
    · simp only [h, ↓reduceIte]
      have h1 := reallocSlotsCost_le_36 (defaultReadGrowCap cap)
      have h2 := ih (defaultReadGrowCap cap)
      omega
    · simp only [h, ↓reduceIte]
      omega

theorem growLoopPhysNeed_mono_maxLen {fuel cap L1 L2 : Nat} (hle : L1 ≤ L2) :
    growLoopPhysNeed fuel cap L1 ≤ growLoopPhysNeed fuel cap L2 := by
  induction fuel generalizing cap with
  | zero => simp [growLoopPhysNeed]
  | succ f ih =>
    simp only [growLoopPhysNeed]
    by_cases h1 : cap ≤ L1
    · have h2 : cap ≤ L2 := Nat.le_trans h1 hle
      simp only [h1, h2, ↓reduceIte]
      have htail := ih (cap := defaultReadGrowCap cap)
      exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.sub_le_sub_right (Nat.add_le_add_right htail _) _) (Nat.le_max_right _ _)⟩
    · simp only [h1, ↓reduceIte]
      exact Nat.zero_le _

/-- Telescoping bound in the individual-`mmap` regime (`cap ≥ MMAP_THRESHOLD = 131,052`):
    each `realloc` refunds `pageAlignUp (cap + 20)`, so net overhead per doubling is `16,384` B. -/
private theorem growLoopPhysNeed_large_telescope (fuel cap L : Nat)
    (hlarge : Mallocng.Pure.MMAP_THRESHOLD ≤ cap) (hcap2 : cap ≤ 2 * L) :
    growLoopPhysNeed fuel cap L + Mallocng.Pure.freePhysRefund cap ≤
      3 * L + 41000 + 16384 * fuel := by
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
          3 * L + 41000 + 16384 * (f + 1) - Mallocng.Pure.freePhysRefund cap :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      omega
    · simp only [hle, ↓reduceIte]
      omega

/-- Peel small-regime steps (`cap < MMAP_THRESHOLD`, where `freePhysRefund cap = 0`) into a pure
    `(remFuel, largeCap, smallCost)` triple independent of `L` whenever `MMAP_THRESHOLD ≤ L`. -/
private def peelSmallGrow : Nat → Nat → Nat × Nat × Nat
  | 0, cap => (0, cap, 0)
  | k + 1, cap =>
    if cap < Mallocng.Pure.MMAP_THRESHOLD then
      let newCap := defaultReadGrowCap cap
      let r := peelSmallGrow k newCap
      (r.1, r.2.1, Mallocng.Pure.reallocPhysCost newCap + r.2.2)
    else
      (k + 1, cap, 0)

private theorem peelSmallGrow_eq (k cap L : Nat)
    (hL : Mallocng.Pure.MMAP_THRESHOLD ≤ L) :
    growLoopPhysNeed k cap L =
      (peelSmallGrow k cap).2.2 +
        growLoopPhysNeed (peelSmallGrow k cap).1 (peelSmallGrow k cap).2.1 L := by
  induction k generalizing cap with
  | zero => simp [peelSmallGrow, growLoopPhysNeed]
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
      have hrhs : peelSmallGrow (f + 1) cap =
          let r := peelSmallGrow f (defaultReadGrowCap cap)
          (r.1, r.2.1, Mallocng.Pure.reallocPhysCost (defaultReadGrowCap cap) + r.2.2) := by
        simp only [peelSmallGrow, hlt, ↓reduceIte]
      rw [hlhs, hrhs, ih (defaultReadGrowCap cap)]
      dsimp only
      omega
    · have hrhs : peelSmallGrow (f + 1) cap = (f + 1, cap, 0) := by
        simp only [peelSmallGrow, hlt, ↓reduceIte]
      rw [hrhs]
      simp

private theorem probe_small_bound_fin (i : Fin 25) :
    let cap0 := i.val + 8
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 131051 ≤ 6500000 := by
  revert i; decide

private theorem probe_peel_bound_fin (i : Fin 25) :
    let cap0 := i.val + 8
    let r := peelSmallGrow STDIN_GROW_FUEL cap0
    r.1 ≤ 20 ∧
    Mallocng.Pure.MMAP_THRESHOLD ≤ r.2.1 ∧
    r.2.1 ≤ 262104 ∧
    Mallocng.Pure.mallocPhysCost cap0 + r.2.2 ≤ 6500000 := by
  revert i; decide

/-- Main non-OOM budget theorem: for any `stdin` byte count `L ≤ 10 GiB` and any initial probe read
    `1 ≤ n0 ≤ 32` (`n0 ≤ L`), the initial `small_probe_read` allocation (`cap0 = rawVecGrowCap 0 n0`)
    plus all subsequent `default_read_to_end` doublings fit inside `stdinReadPhysBudget L`
    (`6,800,000 + 4 * L` B) and `stdinReadSlotsBudget` (`1280` `vaSlots`). -/
theorem stdin_probe_and_loop_budget {n0 L : Nat}
    (_hn1 : 1 ≤ n0) (hn32 : n0 ≤ 32) :
    let cap0 := rawVecGrowCap 0 n0
    Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 L ≤
      stdinReadPhysBudget L ∧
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
  constructor
  · unfold stdinReadPhysBudget
    by_cases hL : L < Mallocng.Pure.MMAP_THRESHOLD
    · have hthresh : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
      have hmono := growLoopPhysNeed_mono_maxLen (fuel := STDIN_GROW_FUEL) (cap := cap0)
        (L1 := L) (L2 := 131051) (by omega)
      have hfin := probe_small_bound_fin idx
      dsimp only at hfin
      rw [hidx_eq] at hfin
      change Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 L ≤
        6800000 + 4 * L
      omega
    · have hL_ge : Mallocng.Pure.MMAP_THRESHOLD ≤ L := by omega
      have hthresh : Mallocng.Pure.MMAP_THRESHOLD = 131052 := rfl
      have hpeel_eq := peelSmallGrow_eq STDIN_GROW_FUEL cap0 L hL_ge
      have hpeel := probe_peel_bound_fin idx
      dsimp only at hpeel
      rw [hidx_eq] at hpeel
      rcases hpeel with ⟨hrem_le, hlarge, hcap_hi, hsmall_cost⟩
      have htele := growLoopPhysNeed_large_telescope
        (peelSmallGrow STDIN_GROW_FUEL cap0).1
        (peelSmallGrow STDIN_GROW_FUEL cap0).2.1 L hlarge (by omega)
      change Mallocng.Pure.mallocPhysCost cap0 + growLoopPhysNeed STDIN_GROW_FUEL cap0 L ≤
        6800000 + 4 * L
      omega
  · unfold stdinReadSlotsBudget
    have hc0 : Mallocng.Pure.mallocSlotsCost cap0 ≤ 32 := by
      unfold Mallocng.Pure.mallocSlotsCost
      by_cases h : cap0 < Mallocng.Pure.MMAP_THRESHOLD <;> simp [h]
    have hloop := growLoopSlotsNeed_le STDIN_GROW_FUEL cap0 L
    change Mallocng.Pure.mallocSlotsCost cap0 + growLoopSlotsNeed STDIN_GROW_FUEL cap0 L ≤ 1280
    unfold STDIN_GROW_FUEL at hloop ⊢
    omega

/-- End-to-end budget corollary connecting `LineCountStdinBudget` (`8 MiB + 8 * L ≤ physInit`) to
    `STDIN_BUF_CAP` (`OnceLock<Stdin>::initialize` `512 KiB`) + `stdinReadPhysBudget L`
    (`Stdin::read_to_end` `6,800,000 + 4 * L` B), still leaving `≥ 1,064,320 + 4 * L` B for
    `_start` (`altStackTotalPgLen` `≤ 528,384` B) and `Stdout` (`180,224` B). -/
theorem lineCount_budget_covers_stdin {L physInit : Nat}
    (hbudget : 8 * 2 ^ 20 + 8 * L ≤ physInit) :
    Mallocng.Pure.mallocPhysCost STDIN_BUF_CAP + stdinReadPhysBudget L + (1064320 + 4 * L) ≤
      physInit := by
  rw [stdin_buf_phys_cost]
  unfold stdinReadPhysBudget
  omega

/-! ## 5. BitVec Register Arithmetic Helpers for `default_read_to_end` -/

/-- Evaluates the `csel x24, x9, x8, hi` capacity computation at `default_read_to_end+0x1f8..0x218`. -/
theorem defaultReadGrowCap_bv_eq {cap : Nat} (hcap : cap ≤ MAX_STDIN_LEN) :
    let bvCap := BitVec.ofNat 64 cap
    let dbl := bvCap <<< 1
    let plus32 := bvCap + 32#64
    (if decide (dbl < plus32) = true then plus32 else dbl) =
      BitVec.ofNat 64 (defaultReadGrowCap cap) := by
  dsimp only
  have hmax : MAX_STDIN_LEN = 10 * 2 ^ 30 := rfl
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hdbl_lt : 2 * cap < 2 ^ 64 := by omega
  have hadd_lt : cap + 32 < 2 ^ 64 := by omega
  have hdbl_eq : (BitVec.ofNat 64 cap <<< 1) = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcap_lt, Nat.shiftLeft_eq]
    have : cap * 2 = 2 * cap := Nat.mul_comm _ _
    rw [this, Nat.mod_eq_of_lt hdbl_lt]
  have hadd_eq : BitVec.ofNat 64 cap + 32#64 = BitVec.ofNat 64 (cap + 32) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hdbl_eq, hadd_eq]
  unfold defaultReadGrowCap
  by_cases hlt : 2 * cap < cap + 32
  · have hb : decide (BitVec.ofNat 64 (2 * cap) < BitVec.ofNat 64 (cap + 32)) = true := by
      simp only [decide_eq_true_eq, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdbl_lt, Nat.mod_eq_of_lt hadd_lt]
      exact hlt
    rw [hb]
    simp [Nat.max_eq_left (Nat.le_of_lt hlt)]
  · have hb : decide (BitVec.ofNat 64 (2 * cap) < BitVec.ofNat 64 (cap + 32)) = false := by
      simp only [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hdbl_lt, Nat.mod_eq_of_lt hadd_lt]
      exact hlt
    rw [hb]
    have hge : cap + 32 ≤ 2 * cap := by omega
    simp [Nat.max_eq_right hge]

/-- Evaluates the two `csel` clamping instructions `min(min(readMax, cap - len), isize::MAX)` at
    `default_read_to_end+0x128..0x148` whenever `cap - len ≤ readMax.toNat` and
    `cap ≤ MAX_MALLOC_REQ`. -/
theorem defaultReadClamp_bv_eq {cap len : Nat} {readMax : BitVec 64}
    (hle : len ≤ cap) (hcap : cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hrmax : cap - len ≤ readMax.toNat) :
    let spare := BitVec.ofNat 64 cap - BitVec.ofNat 64 len
    let m1 := if decide (readMax < spare) = true then readMax else spare
    let m2 := if decide (m1 < 0x7fffffffffffffff#64) = true then m1 else 0x7fffffffffffffff#64
    m2 = BitVec.ofNat 64 (cap - len) := by
  dsimp only
  have hmax : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
  have hcap_lt : cap < 2 ^ 64 := by omega
  have hlen_lt : len < 2 ^ 64 := by omega
  have hsub_lt : cap - len < 2 ^ 64 := by omega
  have hbv_le : BitVec.ofNat 64 len ≤ BitVec.ofNat 64 cap := by
    simp only [BitVec.le_def, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hcap_lt]
    exact hle
  have hspare_eq : BitVec.ofNat 64 cap - BitVec.ofNat 64 len = BitVec.ofNat 64 (cap - len) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub_of_le hbv_le, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hcap_lt, Nat.mod_eq_of_lt hlen_lt, Nat.mod_eq_of_lt hsub_lt]
  rw [hspare_eq]
  have hnot_lt1 : ¬ (readMax < BitVec.ofNat 64 (cap - len)) := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
    omega
  have hb1 : decide (readMax < BitVec.ofNat 64 (cap - len)) = false :=
    decide_eq_false hnot_lt1
  rw [hb1]
  have hisize : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := by decide
  have hlt2 : BitVec.ofNat 64 (cap - len) < 0x7fffffffffffffff#64 := by
    simp only [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt, hisize]
    omega
  have hb2 : decide ((if false = true then readMax else BitVec.ofNat 64 (cap - len)) <
      0x7fffffffffffffff#64) = true :=
    decide_eq_true hlt2
  rw [hb2]
  rfl

end VerifiedLibraries.RustStd.Pure
end
