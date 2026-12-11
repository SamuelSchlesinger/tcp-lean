/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model

/-!
# Pure `FrcCli` String & Heap-Budget Model (`VerifiedLibraries.FrcCli.Proofs.Pure`)

1. Pure byte literals and NUL-free invariants for `"decode"` and `"encode"` CLI mode dispatch
   (`frc_streq` and `main`).
2. Exact telescoping physical-memory and `vaSlots` recurrence for `frc_read_all`'s doubling loop
   (`cap = 4096 * 2 ^ k`), proving that `readAllPhysReserve maxIn = 8 MiB + 3 * maxIn` and
   `readAllSlotsReserve = 1000` cover both the transient `realloc(b, 2 * cap)` peak while `oldCap`
   remains live and the post-`frc_read_all` retained buffer prior to `frc_codec`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli.Pure

open Arm64
open Arm64.Process
open VerifiedLibraries.Mallocng.Pure

/-! ## 1. CLI Argument Byte Literals (`"decode"`, `"encode"`) -/

/-- Exact 6-byte ASCII payload of `"decode"` (excluding trailing NUL). -/
def decodeBytes : List (BitVec 8) :=
  [0x64#8, 0x65#8, 0x63#8, 0x6f#8, 0x64#8, 0x65#8]

/-- Exact 6-byte ASCII payload of `"encode"` (excluding trailing NUL). -/
def encodeBytes : List (BitVec 8) :=
  [0x65#8, 0x6e#8, 0x63#8, 0x6f#8, 0x64#8, 0x65#8]

theorem decodeBytes_eq_bytesOfString : decodeBytes = bytesOfString "decode" := by decide

theorem encodeBytes_eq_bytesOfString : encodeBytes = bytesOfString "encode" := by decide

theorem zero_not_mem_decodeBytes : 0#8 ∉ decodeBytes := by decide

theorem zero_not_mem_encodeBytes : 0#8 ∉ encodeBytes := by decide

theorem decodeBytes_ne_encodeBytes : decodeBytes ≠ encodeBytes := by decide

theorem cstr_decode_eq :
    decodeBytes ++ [0#8] = [0x64#8, 0x65#8, 0x63#8, 0x6f#8, 0x64#8, 0x65#8, 0x00#8] := rfl

theorem cstr_encode_eq :
    encodeBytes ++ [0#8] = [0x65#8, 0x6e#8, 0x63#8, 0x6f#8, 0x64#8, 0x65#8, 0x00#8] := rfl

/-! ## 2. `frc_read_all` Doubling Capacity & Telescoping Heap-Budget Recurrence -/

/-- Buffer capacity `4096 * 2 ^ k` at doubling depth `k` in `frc_read_all`. -/
def readAllCap (k : Nat) : Nat :=
  4096 * (2 ^ k)

/-- Maximum doubling depth (`4096 * 2 ^ 21 = 8 GiB`, `4096 * 2 ^ 22 = 16 GiB`, `k ≤ 24` covers up
    to `64 GiB`, strictly exceeding `MAX_MALLOC_REQ = 20 GiB`). -/
def MAX_READ_ALL_DOUBLINGS : Nat := 24

/-- Maximum `maxIn` (`10 GiB`) guaranteeing `2 * cap ≤ 2 * maxIn ≤ MAX_MALLOC_REQ` (`20 GiB`)
    whenever `frc_read_all` doubles at `n = cap ≤ stdin.length ≤ maxIn`. -/
def MAX_FRC_IN : Nat := 10 * (2 ^ 30)

theorem readAllCap_zero : readAllCap 0 = 4096 := rfl

theorem readAllCap_succ (k : Nat) : readAllCap (k + 1) = 2 * readAllCap k := by
  unfold readAllCap
  rw [Nat.pow_succ]
  omega

theorem readAllCap_pos (k : Nat) : 1 ≤ readAllCap k := by
  unfold readAllCap
  have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  omega

theorem readAllCap_lt_of_gt_24 {k : Nat} (hcap : readAllCap k ≤ MAX_MALLOC_REQ) :
    k ≤ MAX_READ_ALL_DOUBLINGS := by
  refine Classical.byContradiction fun hgt => ?_
  have hge : 25 ≤ k := by unfold MAX_READ_ALL_DOUBLINGS at hgt; omega
  have hpow : 2 ^ 25 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge
  unfold readAllCap MAX_MALLOC_REQ at hcap
  omega

/-- Cumulative non-refundable `physMem` retained in allocator metadata / slotted pools after
    `malloc(4096)` followed by `k` `realloc` doublings up to `readAllCap k`. -/
def readAllRetainedPhys : Nat → Nat
  | 0 => mallocRetainedCost (readAllCap 0)
  | k + 1 => readAllRetainedPhys k + mallocRetainedCost (readAllCap (k + 1))

/-- Cumulative `vaSlots` consumed after `malloc(4096)` followed by `k` `realloc` doublings. -/
def readAllUsedSlots : Nat → Nat
  | 0 => mallocSlotsCost (readAllCap 0)
  | k + 1 => readAllUsedSlots k + reallocSlotsCost (readAllCap (k + 1))

/-- Conservative physical-memory reserve (`8 MiB + 3 * maxIn`) sufficient for the entire
    `frc_read_all` doubling loop (both transient peak during `realloc(b, 2 * cap)` and final live
    input buffer before `free(in)`). -/
def readAllPhysReserve (maxIn : Nat) : Nat :=
  8 * (2 ^ 20) + 3 * maxIn

/-- Conservative `vaSlots` reserve (`1000` slots) sufficient for `frc_read_all` up to `MAX_FRC_IN`. -/
def readAllSlotsReserve : Nat := 1000

private theorem readAllCap_ge_mmap_of_ge_5 {j : Nat} (hj : 5 ≤ j) :
    MMAP_THRESHOLD ≤ readAllCap j := by
  unfold readAllCap MMAP_THRESHOLD
  have hpow : 2 ^ 5 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
  omega

private theorem readAllRetainedPhys_five_le :
    readAllRetainedPhys 4 ≤ 5 * 1081344 := by
  have h0 := mallocRetainedCost_le (readAllCap 0)
  have h1 := mallocRetainedCost_le (readAllCap 1)
  have h2 := mallocRetainedCost_le (readAllCap 2)
  have h3 := mallocRetainedCost_le (readAllCap 3)
  have h4 := mallocRetainedCost_le (readAllCap 4)
  change mallocRetainedCost (readAllCap 0) + mallocRetainedCost (readAllCap 1) +
    mallocRetainedCost (readAllCap 2) + mallocRetainedCost (readAllCap 3) +
    mallocRetainedCost (readAllCap 4) ≤ 5 * 1081344
  omega

private theorem readAllRetainedPhys_ge_4 {k : Nat} (hk : 4 ≤ k) :
    readAllRetainedPhys k ≤ 5 * 1081344 + (k - 4) * 16384 := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm4 : m = 3
    · subst hm4
      simpa using readAllRetainedPhys_five_le
    · have hm_ge : 4 ≤ m := by omega
      have hih := ih hm_ge
      have hcost : mallocRetainedCost (readAllCap (m + 1)) = 16384 :=
        mallocRetainedCost_of_ge (readAllCap_ge_mmap_of_ge_5 (by omega))
      dsimp only [readAllRetainedPhys]
      rw [hcost]
      omega

/-- Across any doubling depth `k ≤ 24` (`≤ 64 GiB`), cumulative non-refundable `mallocng` overhead
    is at most `5,734,400` bytes (`< 5.5 MiB`). -/
theorem readAllRetainedPhys_le {k : Nat} (hk : k ≤ MAX_READ_ALL_DOUBLINGS) :
    readAllRetainedPhys k ≤ 5734400 := by
  unfold MAX_READ_ALL_DOUBLINGS at hk
  have h0 := mallocRetainedCost_le (readAllCap 0)
  have h1 := mallocRetainedCost_le (readAllCap 1)
  have h2 := mallocRetainedCost_le (readAllCap 2)
  have h3 := mallocRetainedCost_le (readAllCap 3)
  match k with
  | 0 => change mallocRetainedCost (readAllCap 0) ≤ 5734400; omega
  | 1 =>
    change mallocRetainedCost (readAllCap 0) + mallocRetainedCost (readAllCap 1) ≤ 5734400
    omega
  | 2 =>
    change mallocRetainedCost (readAllCap 0) + mallocRetainedCost (readAllCap 1) +
      mallocRetainedCost (readAllCap 2) ≤ 5734400
    omega
  | 3 =>
    change mallocRetainedCost (readAllCap 0) + mallocRetainedCost (readAllCap 1) +
      mallocRetainedCost (readAllCap 2) + mallocRetainedCost (readAllCap 3) ≤ 5734400
    omega
  | m + 4 =>
    have hge := readAllRetainedPhys_ge_4 (k := m + 4) (by omega)
    omega

private theorem reallocSlotsCost_le_36 (req : Nat) : reallocSlotsCost req ≤ 36 := by
  unfold reallocSlotsCost mallocSlotsCost
  split <;> decide

/-- Across any doubling depth `k ≤ 24`, cumulative `vaSlots` consumed by `frc_read_all` is at most
    `32 + 24 * 36 = 896 ≤ 1000`. -/
theorem readAllUsedSlots_le {k : Nat} (hk : k ≤ MAX_READ_ALL_DOUBLINGS) :
    readAllUsedSlots k ≤ readAllSlotsReserve := by
  have haux : ∀ m, readAllUsedSlots m ≤ 32 + 36 * m := by
    intro m
    induction m with
    | zero =>
      dsimp only [readAllUsedSlots, mallocSlotsCost, readAllCap, MMAP_THRESHOLD]
      decide
    | succ m ih =>
      have hc := reallocSlotsCost_le_36 (readAllCap (m + 1))
      dsimp only [readAllUsedSlots]
      omega
  have hm := haux k
  unfold MAX_READ_ALL_DOUBLINGS at hk
  unfold readAllSlotsReserve
  omega

private theorem freePhysRefund_le_add_slack (req : Nat) :
    freePhysRefund req ≤ req + 4116 := by
  unfold freePhysRefund
  split
  · omega
  · unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

/-- Initial `malloc(4096)` step in `frc_read_all` fits inside `physInit` and `slotsInit` and leaves
    exact state `(physInit - (freePhysRefund 4096 + readAllRetainedPhys 0), slotsInit - readAllUsedSlots 0)`. -/
theorem readAll_init_budget {maxIn codecPhys codecSlots physInit slotsInit : Nat}
    (hphys : readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots : readAllSlotsReserve + codecSlots ≤ slotsInit) :
    1 ≤ readAllCap 0 ∧
    readAllCap 0 ≤ MAX_MALLOC_REQ ∧
    mallocPhysCost (readAllCap 0) ≤ physInit ∧
    mallocSlotsCost (readAllCap 0) ≤ slotsInit ∧
    physInit - mallocPhysCost (readAllCap 0) =
      physInit - (freePhysRefund (readAllCap 0) + readAllRetainedPhys 0) ∧
    slotsInit - mallocSlotsCost (readAllCap 0) =
      slotsInit - readAllUsedSlots 0 := by
  have hcost_eq := mallocPhysCost_eq_refund_add_retained (readAllCap 0)
  have href := freePhysRefund_le_add_slack (readAllCap 0)
  have hret := readAllRetainedPhys_le (k := 0) (by decide)
  have hsl := readAllUsedSlots_le (k := 0) (by decide)
  have hcap0 : readAllCap 0 = 4096 := rfl
  have hmax : MAX_MALLOC_REQ = 20 * (2 ^ 30) := rfl
  unfold readAllPhysReserve at hphys
  refine ⟨by omega, by omega, ?_, ?_, ?_, rfl⟩
  · rw [hcost_eq]; dsimp only [readAllRetainedPhys] at hret; omega
  · dsimp only [readAllUsedSlots] at hsl; omega
  · rw [hcost_eq]; rfl

/-- Doubling `realloc(b, 2 * readAllCap k)` when `readAllCap k ≤ maxIn` (`maxIn ≤ MAX_FRC_IN`)
    satisfies `reallocGrowSpec`'s budget preconditions and telescopes `freePhysRefund (readAllCap k)`
    cleanly into step `k + 1`. -/
theorem readAll_step_budget {k maxIn codecPhys codecSlots physInit slotsInit : Nat}
    (hmax_in : maxIn ≤ MAX_FRC_IN)
    (hcap_le : readAllCap k ≤ maxIn)
    (hphys : readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots : readAllSlotsReserve + codecSlots ≤ slotsInit) :
    let curPhys := physInit - (freePhysRefund (readAllCap k) + readAllRetainedPhys k)
    let curSlots := slotsInit - readAllUsedSlots k
    readAllCap k ≤ readAllCap (k + 1) ∧
    1 ≤ readAllCap (k + 1) ∧
    readAllCap (k + 1) ≤ MAX_MALLOC_REQ ∧
    reallocPhysCost (readAllCap (k + 1)) ≤ curPhys ∧
    reallocSlotsCost (readAllCap (k + 1)) ≤ curSlots ∧
    curPhys - reallocPhysCost (readAllCap (k + 1)) + freePhysRefund (readAllCap k) =
      physInit - (freePhysRefund (readAllCap (k + 1)) + readAllRetainedPhys (k + 1)) ∧
    curSlots - reallocSlotsCost (readAllCap (k + 1)) =
      slotsInit - readAllUsedSlots (k + 1) := by
  intro curPhys curSlots
  have hsucc := readAllCap_succ k
  have hnew_le_max : readAllCap (k + 1) ≤ MAX_MALLOC_REQ := by
    unfold MAX_FRC_IN at hmax_in; unfold MAX_MALLOC_REQ; omega
  have hk1_le : k + 1 ≤ MAX_READ_ALL_DOUBLINGS := readAllCap_lt_of_gt_24 hnew_le_max
  have hret1 := readAllRetainedPhys_le hk1_le
  have hsl1 := readAllUsedSlots_le hk1_le
  have href_old := freePhysRefund_le_add_slack (readAllCap k)
  have href_new := freePhysRefund_le_add_slack (readAllCap (k + 1))
  have hrcost := reallocPhysCost_eq_refund_add_retained (readAllCap (k + 1))
  unfold readAllPhysReserve at hphys
  dsimp only [readAllRetainedPhys] at hret1
  dsimp only [readAllUsedSlots] at hsl1
  refine ⟨by omega, readAllCap_pos (k + 1), hnew_le_max, ?_, ?_, ?_, ?_⟩
  · dsimp only [curPhys]; rw [hrcost]; omega
  · dsimp only [curSlots]; omega
  · dsimp only [curPhys, readAllRetainedPhys]; rw [hrcost]; omega
  · dsimp only [curSlots, readAllUsedSlots]; omega

/-- At loop exit (either `k = 0` or `readAllCap (k - 1) ≤ maxIn`), the remaining heap budget
    `(curPhys, curSlots)` covers `(codecPhys, codecSlots)` while the input buffer remains live! -/
theorem readAll_finish_budget {k maxIn codecPhys codecSlots physInit slotsInit : Nat}
    (hmax_in : maxIn ≤ MAX_FRC_IN)
    (hend : k = 0 ∨ (1 ≤ k ∧ readAllCap (k - 1) ≤ maxIn))
    (hphys : readAllPhysReserve maxIn + codecPhys ≤ physInit)
    (hslots : readAllSlotsReserve + codecSlots ≤ slotsInit) :
    codecPhys ≤ physInit - (freePhysRefund (readAllCap k) + readAllRetainedPhys k) ∧
    codecSlots ≤ slotsInit - readAllUsedSlots k := by
  have hcap_max : readAllCap k ≤ MAX_MALLOC_REQ := by
    unfold MAX_FRC_IN at hmax_in; unfold MAX_MALLOC_REQ
    rcases hend with rfl | ⟨hk1, hprev⟩
    · have hc0 : readAllCap 0 = 4096 := rfl
      omega
    · have hs := readAllCap_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hs
      omega
  have hcap_bound : readAllCap k ≤ 4096 + 2 * maxIn := by
    rcases hend with rfl | ⟨hk1, hprev⟩
    · have hc0 : readAllCap 0 = 4096 := rfl
      omega
    · have hs := readAllCap_succ (k - 1)
      rw [show k - 1 + 1 = k by omega] at hs
      omega
  have hk_le : k ≤ MAX_READ_ALL_DOUBLINGS := readAllCap_lt_of_gt_24 hcap_max
  have hret := readAllRetainedPhys_le hk_le
  have hsl := readAllUsedSlots_le hk_le
  have href := freePhysRefund_le_add_slack (readAllCap k)
  unfold readAllPhysReserve at hphys
  refine ⟨by omega, by omega⟩

/-! ## 3. Specialization to `CodecSpec` Standard Memory Budgets -/

/-- Under standard `CodecSpec` budget bounds (`2 ^ 16 ≤ maxIn`, `maxIn ≤ maxOut`,
    `memBase + memPerByte * (maxIn + maxOut) ≤ 2 ^ 34`, `8 MiB ≤ memBase`, `3 ≤ memPerByte`),
    `physInit := memBase + memPerByte * (maxIn + maxOut)` fits inside `MAX_HEAP_PHYS_INIT`,
    `maxIn ≤ MAX_FRC_IN`, and `frc_read_all` leaves at least
    `(memBase - 8 MiB) + (memPerByte - 3) * maxIn + memPerByte * maxOut` physical bytes and `2998`
    `vaSlots` (out of `3998`) for `frc_codec`! -/
theorem codec_budget_bounds {maxIn maxOut memBase memPerByte : Nat}
    (_hmin_in : 2 ^ 16 ≤ maxIn)
    (_hin_out : maxIn ≤ maxOut)
    (hmem_cap : memBase + memPerByte * (maxIn + maxOut) ≤ 2 ^ 34)
    (hbase : 8 * (2 ^ 20) ≤ memBase)
    (hper : 3 ≤ memPerByte) :
    let physInit := memBase + memPerByte * (maxIn + maxOut)
    let codecPhys := (memBase - 8 * (2 ^ 20)) + (memPerByte - 3) * maxIn + memPerByte * maxOut
    maxIn ≤ MAX_FRC_IN ∧
    physInit ≤ MAX_HEAP_PHYS_INIT ∧
    readAllPhysReserve maxIn + codecPhys ≤ physInit ∧
    readAllSlotsReserve + 2998 ≤ 3998 := by
  intro physInit codecPhys
  have hm_in : 3 * maxIn ≤ memPerByte * maxIn := Nat.mul_le_mul_right maxIn hper
  have hm_out : 3 * maxOut ≤ memPerByte * maxOut := Nat.mul_le_mul_right maxOut hper
  have hsplit : memPerByte * (maxIn + maxOut) = memPerByte * maxIn + memPerByte * maxOut :=
    Nat.mul_add memPerByte maxIn maxOut
  have hsub_in : (memPerByte - 3) * maxIn + 3 * maxIn = memPerByte * maxIn := by
    rw [Nat.sub_mul]
    omega
  unfold MAX_FRC_IN MAX_HEAP_PHYS_INIT readAllPhysReserve readAllSlotsReserve
  refine ⟨?_, ?_, ?_, by decide⟩
  · omega
  · dsimp only [physInit]; omega
  · dsimp only [physInit, codecPhys]; omega

end VerifiedLibraries.FrcCli.Pure

end
