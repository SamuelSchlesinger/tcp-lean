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
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe

/-!
# Pure `mallocng` Metadata Graph & Budget Model (`VerifiedLibraries.Mallocng.Proofs.Pure.Model`)

Pure state descriptors, circular doubly-linked ring predicates, group stride & slot offset formulas,
ghost block-token encoding, physical-memory / `vaSlots` budget cost & refund functions, and the
pure allocator state invariant `MallocngStateInv` (together with its non-vacuity witness
`MallocngStateInv_init`).

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-! ## 1. Group Stride (`get_stride`) & Budget Cost / Refund Functions -/

/-- Exact `get_stride(g)` computation shared across `__libc_free`, `nontrivial_free`, `alloc_slot`,
    and `__libc_realloc`:
    - for `sc < 48` with `lastIdx = 0` and `0 < mapPages` (single-slot `mmap` group),
      `mapPages * 4096 - 16`;
    - for all other `sc < 48` groups, `sizeClassStride sc`;
    - for `sc = 63` (`MMAP_SC`), `mapPages * 4096 - 16`. -/
def groupStride (sc lastIdx mapPages : Nat) : Nat :=
  if sc < 48 then
    if lastIdx == 0 && 0 < mapPages then mapPages * 4096 - 16
    else sizeClassStride sc
  else
    mapPages * 4096 - 16

theorem groupStride_multi_slot {sc lastIdx mapPages : Nat}
    (hsc : sc < 48) (h : lastIdx ≠ 0 ∨ mapPages = 0) :
    groupStride sc lastIdx mapPages = sizeClassStride sc := by
  unfold groupStride
  rcases h with hlast | hmap
  · have hb : (lastIdx == 0) = false := beq_false_of_ne hlast
    simp [hsc, hb]
  · subst hmap
    simp [hsc]

theorem groupStride_mmap {lastIdx mapPages : Nat} :
    groupStride MMAP_SC lastIdx mapPages = mapPages * 4096 - 16 := by
  unfold groupStride MMAP_SC
  simp

/-- Maximum initial physical-memory pool (`120 GiB`) under which `meta_alloc_shift` can never
    reach `24` (`33,554,406` `meta_area` pages `> 127.99 GiB`). Note `LineCountStdinBudget` for
    `L ≤ 10 GiB` is `≤ 80.01 GiB < 120 GiB`. -/
def MAX_HEAP_PHYS_INIT : Nat := 120 * (2 ^ 30)

/-- Maximum single-allocation request bound (`20 GiB`), well within `mallocMaxReq` and `2^36` `mmap`
    page-length bounds while covering `LineCountCli`'s `Vec` doubling up to `20 GiB`. -/
def MAX_MALLOC_REQ : Nat := 20 * (2 ^ 30)

/-- Worst-case `physMem` bytes consumed by `malloc(reqSize)`:
    - `min(1,081,344, 131,072 + 48 * reqSize)` B for slotted requests `reqSize < MMAP_THRESHOLD`
      (`131,052` B), covering both nested `alloc_slot` chains (`≤ 6` `__malloc_alloc_meta` calls +
      root `mmap` `≤ 64 KiB` `< 128 KiB`) and direct root `mmap` groups (`≤ min(1 MiB, 32 * stride)`
      at `alloc_slot+0x31c` plus `__malloc_alloc_meta` headroom);
    - `pageAlignUp (reqSize + 20) + 16384` for individual `mmap` requests (`sc = 63`), covering
      `mmap(reqSize + 20)` plus `__malloc_alloc_meta`'s `16 KiB` entry reserve (and `≤ 4 KiB`
      cycling-offset rounding in `mremap`). -/
def mallocPhysCost (reqSize : Nat) : Nat :=
  if reqSize < MMAP_THRESHOLD then Nat.min 1081344 (131072 + 48 * reqSize)
  else Arm64.Process.pageAlignUp (reqSize + 20) + 16384

/-- Worst-case `vaSlots` consumed by `malloc(reqSize)`. -/
def mallocSlotsCost (reqSize : Nat) : Nat :=
  if reqSize < MMAP_THRESHOLD then 32 else 12

/-- Guaranteed `physMem` bytes refunded to `Heap` by `free(ptr)` on an allocation of size `reqSize`:
    - `0` for slotted allocations (`reqSize < MMAP_THRESHOLD`, retained in active rings or freed on
      last-slot `munmap` into `physExtra`),
    - `pageAlignUp (reqSize + 20)` for individual `mmap` allocations (`reqSize ≥ MMAP_THRESHOLD`,
      immediately unmapped by `nontrivial_free` via `munmap`). -/
def freePhysRefund (reqSize : Nat) : Nat :=
  if reqSize < MMAP_THRESHOLD then 0
  else Arm64.Process.pageAlignUp (reqSize + 20)

/-- Worst-case `physMem` needed prior to `realloc(ptr, newReq)` (before crediting
    `freePhysRefund oldReq` on completion). -/
def reallocPhysCost ( newReq : Nat ) : Nat :=
  mallocPhysCost newReq

/-- Worst-case `vaSlots` consumed by `realloc(ptr, newReq)`. -/
def reallocSlotsCost (newReq : Nat) : Nat :=
  mallocSlotsCost newReq + 4

theorem freePhysRefund_le_mallocPhysCost {oldReq newReq : Nat} (hle : oldReq ≤ newReq) :
    freePhysRefund oldReq ≤ mallocPhysCost newReq := by
  unfold freePhysRefund mallocPhysCost
  by_cases hold : oldReq < MMAP_THRESHOLD
  · simp [hold]
  · have hnew : ¬ newReq < MMAP_THRESHOLD := by omega
    simp only [hold, hnew, ↓reduceIte]
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

/-- Non-refundable `physMem` cost retained in allocator pools / `meta_area` reserve on `malloc(req)`. -/
def mallocRetainedCost (req : Nat) : Nat :=
  mallocPhysCost req - freePhysRefund req

/-- Non-refundable `vaSlots` cost of `malloc(req)`. -/
def mallocSlotsRetainedCost (req : Nat) : Nat :=
  mallocSlotsCost req

theorem freePhysRefund_le_mallocPhysCost_self (req : Nat) :
    freePhysRefund req ≤ mallocPhysCost req :=
  freePhysRefund_le_mallocPhysCost (Nat.le_refl req)

theorem mallocPhysCost_eq_refund_add_retained (req : Nat) :
    mallocPhysCost req = freePhysRefund req + mallocRetainedCost req := by
  have hle := freePhysRefund_le_mallocPhysCost_self req
  unfold mallocRetainedCost
  omega

theorem reallocPhysCost_eq_refund_add_retained (req : Nat) :
    reallocPhysCost req = freePhysRefund req + mallocRetainedCost req :=
  mallocPhysCost_eq_refund_add_retained req

theorem mallocRetainedCost_of_lt {req : Nat} (hlt : req < MMAP_THRESHOLD) :
    mallocRetainedCost req = Nat.min 1081344 (131072 + 48 * req) := by
  unfold mallocRetainedCost mallocPhysCost freePhysRefund
  simp [hlt]

theorem mallocRetainedCost_of_ge {req : Nat} (hge : MMAP_THRESHOLD ≤ req) :
    mallocRetainedCost req = 16384 := by
  have hlt : ¬ req < MMAP_THRESHOLD := by omega
  unfold mallocRetainedCost mallocPhysCost freePhysRefund
  simp [hlt]

theorem mallocRetainedCost_le (req : Nat) :
    mallocRetainedCost req ≤ 1081344 := by
  by_cases hlt : req < MMAP_THRESHOLD
  · rw [mallocRetainedCost_of_lt hlt]; exact Nat.min_le_left _ _
  · rw [mallocRetainedCost_of_ge (by omega)]; decide

theorem mallocRetainedCost_le_linear (req : Nat) :
    mallocRetainedCost req ≤ 131072 + 48 * req := by
  by_cases hlt : req < MMAP_THRESHOLD
  · rw [mallocRetainedCost_of_lt hlt]; exact Nat.min_le_right _ _
  · rw [mallocRetainedCost_of_ge (by omega)]; omega

theorem freePhysRefund_le_linear (req : Nat) :
    freePhysRefund req ≤ req + 4115 := by
  unfold freePhysRefund
  by_cases hlt : req < MMAP_THRESHOLD
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    omega

theorem mallocSlotsRetainedCost_le (req : Nat) :
    mallocSlotsRetainedCost req ≤ 32 := by
  unfold mallocSlotsRetainedCost mallocSlotsCost
  split <;> decide

/-- Exact conservation of `retainedSunk + liveRefundable + physAvail` across `malloc(req)`. -/
theorem malloc_budget_conservation {req retainedSunk liveRefundable physAvail : Nat}
    (hcost : mallocPhysCost req ≤ physAvail) :
    (retainedSunk + mallocRetainedCost req) + (liveRefundable + freePhysRefund req) +
      (physAvail - mallocPhysCost req) =
    retainedSunk + liveRefundable + physAvail := by
  have heq := mallocPhysCost_eq_refund_add_retained req
  omega

/-- Sufficient-headroom check for `malloc(req)` from peak-budget conservation. -/
theorem malloc_sufficient_headroom {req retainedSunk liveRefundable physAvail B : Nat}
    (hcons : retainedSunk + liveRefundable + physAvail = B)
    (hneed : retainedSunk + liveRefundable + mallocPhysCost req ≤ B) :
    mallocPhysCost req ≤ physAvail := by
  omega

/-- Exact conservation of `retainedSunk + liveRefundable + physAvail` across `free(req)`. -/
theorem free_budget_conservation {req retainedSunk liveRefundable physAvail : Nat}
    (hlive : freePhysRefund req ≤ liveRefundable) :
    retainedSunk + (liveRefundable - freePhysRefund req) + (physAvail + freePhysRefund req) =
    retainedSunk + liveRefundable + physAvail := by
  omega

/-- Exact conservation of `retainedSunk + liveRefundable + physAvail` across `realloc(oldReq → newReq)`. -/
theorem reallocGrow_budget_conservation {oldReq newReq retainedSunk liveRefundable physAvail : Nat}
    (hcost : reallocPhysCost newReq ≤ physAvail)
    (hlive : freePhysRefund oldReq ≤ liveRefundable) :
    (retainedSunk + mallocRetainedCost newReq) +
      (liveRefundable - freePhysRefund oldReq + freePhysRefund newReq) +
      (physAvail - reallocPhysCost newReq + freePhysRefund oldReq) =
    retainedSunk + liveRefundable + physAvail := by
  have heq := reallocPhysCost_eq_refund_add_retained newReq
  omega

/-- Sufficient-headroom check for `realloc(oldReq → newReq)` from peak-budget conservation. -/
theorem reallocGrow_sufficient_headroom {newReq retainedSunk liveRefundable physAvail B : Nat}
    (hcons : retainedSunk + liveRefundable + physAvail = B)
    (hneed : retainedSunk + liveRefundable + reallocPhysCost newReq ≤ B) :
    reallocPhysCost newReq ≤ physAvail := by
  omega

/-- Sum of `freePhysRefund` across a list of live block request sizes. -/
def liveRefundSum (reqs : List Nat) : Nat :=
  (reqs.map freePhysRefund).sum

/-- Sum of `mallocRetainedCost` across a history of allocated/grown block request sizes. -/
def liveRetainedSum (reqs : List Nat) : Nat :=
  (reqs.map mallocRetainedCost).sum

@[simp] theorem liveRefundSum_nil : liveRefundSum [] = 0 := rfl

@[simp] theorem liveRefundSum_cons (r : Nat) (rs : List Nat) :
    liveRefundSum (r :: rs) = freePhysRefund r + liveRefundSum rs := by
  simp [liveRefundSum]

@[simp] theorem liveRefundSum_append (as bs : List Nat) :
    liveRefundSum (as ++ bs) = liveRefundSum as + liveRefundSum bs := by
  simp [liveRefundSum, List.sum_append]

theorem freePhysRefund_le_liveRefundSum {r : Nat} {rs : List Nat} (h : r ∈ rs) :
    freePhysRefund r ≤ liveRefundSum rs := by
  induction rs with
  | nil => nomatch h
  | cons a as ih =>
    simp only [liveRefundSum_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem liveRefundSum_eraseIdx {rs : List Nat} {i : Nat} (hi : i < rs.length) :
    liveRefundSum (rs.eraseIdx i) + freePhysRefund (rs[i]'hi) = liveRefundSum rs := by
  induction rs generalizing i with
  | nil => nomatch hi
  | cons a as ih =>
    cases i with
    | zero => simp [Nat.add_comm]
    | succ k =>
      have hk : k < as.length := Nat.lt_of_succ_lt_succ hi
      have hih := ih hk
      simp only [List.eraseIdx_cons_succ, liveRefundSum_cons, List.getElem_cons_succ]
      omega

theorem liveRefundSum_set {rs : List Nat} {i newReq : Nat} (hi : i < rs.length) :
    liveRefundSum (rs.set i newReq) =
      liveRefundSum rs - freePhysRefund (rs[i]'hi) + freePhysRefund newReq := by
  induction rs generalizing i with
  | nil => nomatch hi
  | cons a as ih =>
    cases i with
    | zero => simp; omega
    | succ k =>
      have hk : k < as.length := Nat.lt_of_succ_lt_succ hi
      have hle : freePhysRefund (as[k]'hk) ≤ liveRefundSum as :=
        freePhysRefund_le_liveRefundSum (List.getElem_mem hk)
      have hih := ih hk
      simp only [List.set_cons_succ, liveRefundSum_cons, List.getElem_cons_succ]
      omega

@[simp] theorem liveRetainedSum_nil : liveRetainedSum [] = 0 := rfl

@[simp] theorem liveRetainedSum_cons (r : Nat) (rs : List Nat) :
    liveRetainedSum (r :: rs) = mallocRetainedCost r + liveRetainedSum rs := by
  simp [liveRetainedSum]

@[simp] theorem liveRetainedSum_append (as bs : List Nat) :
    liveRetainedSum (as ++ bs) = liveRetainedSum as + liveRetainedSum bs := by
  simp [liveRetainedSum, List.sum_append]

theorem malloc_live_budget_conservation {req retainedSunk physAvail : Nat} {live : List Nat}
    (hcost : mallocPhysCost req ≤ physAvail) :
    (retainedSunk + mallocRetainedCost req) + liveRefundSum (req :: live) +
      (physAvail - mallocPhysCost req) =
    retainedSunk + liveRefundSum live + physAvail := by
  rw [liveRefundSum_cons, Nat.add_comm (freePhysRefund req) (liveRefundSum live)]
  exact malloc_budget_conservation hcost

theorem free_live_budget_conservation {retainedSunk physAvail : Nat} {live : List Nat}
    {i : Nat} (hi : i < live.length) :
    retainedSunk + liveRefundSum (live.eraseIdx i) + (physAvail + freePhysRefund (live[i]'hi)) =
    retainedSunk + liveRefundSum live + physAvail := by
  have heq := liveRefundSum_eraseIdx hi
  omega

theorem realloc_live_budget_conservation {newReq retainedSunk physAvail : Nat} {live : List Nat}
    {i : Nat} (hi : i < live.length) (hcost : reallocPhysCost newReq ≤ physAvail) :
    (retainedSunk + mallocRetainedCost newReq) + liveRefundSum (live.set i newReq) +
      (physAvail - reallocPhysCost newReq + freePhysRefund (live[i]'hi)) =
    retainedSunk + liveRefundSum live + physAvail := by
  rw [liveRefundSum_set hi]
  exact reallocGrow_budget_conservation hcost (freePhysRefund_le_liveRefundSum (List.getElem_mem hi))

/-! ## 2. Ghost Block Token Payload (`BlockInfo`) & Injective Byte Serialization -/

/-- Metadata associated with a live external user allocation `Block γ ptr reqSize`. -/
structure BlockInfo where
  ptr : BitVec 64
  reqSize : Nat
  groupId : Nat
  slotIdx : Nat
  offUnits : Nat
  sc : Nat
  mapPages : Nat
  deriving DecidableEq, Repr

/-- Serialize `BlockInfo` into `56` little-endian bytes (`7 × 8` bytes) for `ghostNatMapFrag`. -/
def encodeBlockInfo (b : BlockInfo) : List (BitVec 8) :=
  Arm64.leBytes64 b.ptr ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.reqSize) ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.groupId) ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.slotIdx) ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.offUnits) ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.sc) ++
  Arm64.leBytes64 (BitVec.ofNat 64 b.mapPages)

@[simp] theorem encodeBlockInfo_length (b : BlockInfo) :
    (encodeBlockInfo b).length = 56 := rfl

/-- Decode `BlockInfo` back from `56` little-endian bytes. -/
def decodeBlockInfo (bs : List (BitVec 8)) : BlockInfo where
  ptr := Arm64.word64OfBytesLE bs 0
  reqSize := (Arm64.word64OfBytesLE bs 8).toNat
  groupId := (Arm64.word64OfBytesLE bs 16).toNat
  slotIdx := (Arm64.word64OfBytesLE bs 24).toNat
  offUnits := (Arm64.word64OfBytesLE bs 32).toNat
  sc := (Arm64.word64OfBytesLE bs 40).toNat
  mapPages := (Arm64.word64OfBytesLE bs 48).toNat

private theorem word64_drop8 (v : BitVec 64) (rest : List (BitVec 8)) (k : Nat) :
    Arm64.word64OfBytesLE (Arm64.leBytes64 v ++ rest) (k + 8) = Arm64.word64OfBytesLE rest k := by
  unfold Arm64.leBytes64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  simp only [List.cons_append, List.nil_append]
  have s0 : k + 8 = ((((k + 1) + 1) + 1) + 1 + 1 + 1 + 1) + 1 := by omega
  have s1 : k + 8 + 1 = (((((k + 1) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1 := by omega
  have s2 : k + 8 + 2 = ((((((k + 2) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  have s3 : k + 8 + 3 = ((((((k + 3) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  have s4 : k + 8 + 4 = ((((((k + 4) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  have s5 : k + 8 + 4 + 1 = ((((((k + 4 + 1) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  have s6 : k + 8 + 4 + 2 = ((((((k + 4 + 2) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  have s7 : k + 8 + 4 + 3 = ((((((k + 4 + 3) + 1) + 1) + 1 + 1 + 1 + 1) + 1) + 1) := by omega
  rw [s7, s6, s5, s4, s3, s2, s1, s0]
  rfl

private theorem word64_prefix8 (v : BitVec 64) (rest : List (BitVec 8)) :
    Arm64.word64OfBytesLE (Arm64.leBytes64 v ++ rest) 0 = v := by
  have heq : Arm64.word64OfBytesLE (Arm64.leBytes64 v ++ rest) 0 =
      Arm64.word64OfBytesLE (Arm64.leBytes64 v) 0 := rfl
  rw [heq, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem decodeBlockInfo_encodeBlockInfo (b : BlockInfo)
    (hreq : b.reqSize < 2 ^ 64)
    (hgid : b.groupId < 2 ^ 64)
    (hidx : b.slotIdx < 2 ^ 64)
    (hoff : b.offUnits < 2 ^ 64)
    (hsc : b.sc < 2 ^ 64)
    (hmap : b.mapPages < 2 ^ 64) :
    decodeBlockInfo (encodeBlockInfo b) = b := by
  unfold decodeBlockInfo encodeBlockInfo
  simp only [List.append_assoc]
  let w1 := BitVec.ofNat 64 b.reqSize
  let w2 := BitVec.ofNat 64 b.groupId
  let w3 := BitVec.ofNat 64 b.slotIdx
  let w4 := BitVec.ofNat 64 b.offUnits
  let w5 := BitVec.ofNat 64 b.sc
  let w6 := BitVec.ofNat 64 b.mapPages
  let l6 := Arm64.leBytes64 w6
  let l5 := Arm64.leBytes64 w5 ++ l6
  let l4 := Arm64.leBytes64 w4 ++ l5
  let l3 := Arm64.leBytes64 w3 ++ l4
  let l2 := Arm64.leBytes64 w2 ++ l3
  let l1 := Arm64.leBytes64 w1 ++ l2
  let l0 := Arm64.leBytes64 b.ptr ++ l1
  have h0 : Arm64.word64OfBytesLE l0 0 = b.ptr := word64_prefix8 b.ptr l1
  have h1 : Arm64.word64OfBytesLE l0 8 = w1 :=
    (word64_drop8 b.ptr l1 0).trans (word64_prefix8 w1 l2)
  have h2 : Arm64.word64OfBytesLE l0 16 = w2 :=
    (word64_drop8 b.ptr l1 8).trans ((word64_drop8 w1 l2 0).trans (word64_prefix8 w2 l3))
  have h3 : Arm64.word64OfBytesLE l0 24 = w3 :=
    (word64_drop8 b.ptr l1 16).trans ((word64_drop8 w1 l2 8).trans
      ((word64_drop8 w2 l3 0).trans (word64_prefix8 w3 l4)))
  have h4 : Arm64.word64OfBytesLE l0 32 = w4 :=
    (word64_drop8 b.ptr l1 24).trans ((word64_drop8 w1 l2 16).trans
      ((word64_drop8 w2 l3 8).trans ((word64_drop8 w3 l4 0).trans (word64_prefix8 w4 l5))))
  have h5 : Arm64.word64OfBytesLE l0 40 = w5 :=
    (word64_drop8 b.ptr l1 32).trans ((word64_drop8 w1 l2 24).trans
      ((word64_drop8 w2 l3 16).trans ((word64_drop8 w3 l4 8).trans
        ((word64_drop8 w4 l5 0).trans (word64_prefix8 w5 l6)))))
  have h6 : Arm64.word64OfBytesLE l0 48 = w6 :=
    (word64_drop8 b.ptr l1 40).trans ((word64_drop8 w1 l2 32).trans
      ((word64_drop8 w2 l3 24).trans ((word64_drop8 w3 l4 16).trans
        ((word64_drop8 w4 l5 8).trans ((word64_drop8 w5 l6 0).trans
          (AtomSep.Pure.word64OfBytesLE_leBytes64 w6))))))
  change BlockInfo.mk (Arm64.word64OfBytesLE l0 0)
    (Arm64.word64OfBytesLE l0 8).toNat
    (Arm64.word64OfBytesLE l0 16).toNat
    (Arm64.word64OfBytesLE l0 24).toNat
    (Arm64.word64OfBytesLE l0 32).toNat
    (Arm64.word64OfBytesLE l0 40).toNat
    (Arm64.word64OfBytesLE l0 48).toNat = b
  rw [h0, h1, h2, h3, h4, h5, h6]
  cases b
  simp only [w1, w2, w3, w4, w5, w6, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hreq, Nat.mod_eq_of_lt hgid, Nat.mod_eq_of_lt hidx,
    Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hsc, Nat.mod_eq_of_lt hmap]

/-! ## 3. Pure Metadata Graph (`SlotStatus`, `GroupDesc`, `MetaAreaDesc`, `MallocngState`) -/

/-- Pure state of a single slot `[slot - 4, slot + stride - 4)` within a `mallocng` group:
    - `free hdr3`: available, freed, or not-yet-activated (`idx > activeIdx`); `[slot - 4] = 0#8`,
      `[slot - 3 .. slot)` is either initialized (`some (b3, off16)`) or uninitialized (`none`),
      and `[slot .. slot + stride - 4)` is `ptsToUninit`;
    - `userAlloc allocId reqSize offUnits`: active external user allocation at
      `p = slot + 16 * offUnits` (`[p .. p + reqSize)` owned by caller, IB framing owned by `Heap`);
    - `nestedGroup childGroupId parentReq offUnits`: active nested `struct group` at
      `g_child = slot + 16 * offUnits` (`parentReq = childCnt * childStride + 12`). -/
inductive SlotStatus where
  | free (hdr3 : Option (BitVec 8 × BitVec 16))
  | userAlloc (allocId : Nat) (reqSize : Nat) (offUnits : Nat)
  | nestedGroup (childGroupId : Nat) (parentReq : Nat) (offUnits : Nat)
  deriving DecidableEq, Repr

/-- Pure descriptor of a `4096`-byte `struct meta_area` page (`check = secret`, `next`, `nslots = 101`,
    plus `101 × 40`-byte `meta` slots, of which the first `carvedSlots` have been handed out to
    live groups or `freeMetaRing`, and the remaining `101 - carvedSlots` are untouched `avail_meta`
    slots when this is the active `avail_meta` page). -/
structure MetaAreaDesc where
  base : BitVec 64
  next : BitVec 64
  carvedSlots : Nat
  fromMmap : Bool
  vgTag : Nat := 0
  deriving DecidableEq, Repr

/-- Number of `meta_area` pages unsealed from `avail_meta_areas` (`ma.fromMmap = true`). -/
def mprotectMetaCount (areas : List MetaAreaDesc) : Nat :=
  (areas.filter MetaAreaDesc.fromMmap).length

theorem mprotectMetaCount_le_length (areas : List MetaAreaDesc) :
    mprotectMetaCount areas ≤ areas.length :=
  List.length_filter_le MetaAreaDesc.fromMmap areas

@[simp] theorem mprotectMetaCount_nil : mprotectMetaCount [] = 0 := rfl

@[simp] theorem mprotectMetaCount_append (as bs : List MetaAreaDesc) :
    mprotectMetaCount (as ++ bs) = mprotectMetaCount as + mprotectMetaCount bs := by
  simp [mprotectMetaCount, List.filter_append]

/-- Pure descriptor of a live `struct meta` + `struct group` pair. -/
structure GroupDesc where
  groupId : Nat
  metaAddr : BitVec 64
  groupAddr : BitVec 64
  prevMeta : BitVec 64
  nextMeta : BitVec 64
  availMask : BitVec 32
  freedMask : BitVec 32
  lastIdx : Nat
  freeable : Bool
  sc : Nat
  mapPages : Nat
  activeIdx : Nat
  parentSlot : Option (Nat × Nat)
  nestedBytes : Nat
  nestingDepth : Nat
  slots : List SlotStatus
  deriving DecidableEq, Repr

namespace GroupDesc

/-- Slot stride in bytes (`get_stride(g)`). -/
def stride (g : GroupDesc) : Nat :=
  groupStride g.sc g.lastIdx g.mapPages

/-- Start address `g->storage + idx * stride` of slot `idx`'s payload region. -/
def slotAddr (g : GroupDesc) (idx : Nat) : BitVec 64 :=
  g.groupAddr + BitVec.ofNat 64 (16 + idx * g.stride)

/-- End address `slot + stride - 4` (`= next_slot - 4`) of slot `idx`. -/
def slotEndAddr (g : GroupDesc) (idx : Nat) : BitVec 64 :=
  g.groupAddr + BitVec.ofNat 64 (12 + (idx + 1) * g.stride)

/-- Physical bytes backed directly by this group (`mapPages * 4096` for `mmap` groups, `0` for nested). -/
def physBytes (g : GroupDesc) : Nat :=
  g.mapPages * 4096

end GroupDesc

/-- Circular doubly-linked ring neighbor `prev` in `addrs` (`addrs.Nodup`) at index `i`. -/
def ringPrev (addrs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if addrs.isEmpty then 0#64
  else addrs.getD ((i + addrs.length - 1) % addrs.length) 0#64

/-- Circular doubly-linked ring neighbor `next` in `addrs` (`addrs.Nodup`) at index `i`. -/
def ringNext (addrs : List (BitVec 64)) (i : Nat) : BitVec 64 :=
  if addrs.isEmpty then 0#64
  else addrs.getD ((i + 1) % addrs.length) 0#64

/-- Pure global state of `mallocng`. -/
structure MallocngState where
  secret : BitVec 64
  initDone : Nat
  mmapCounter : Nat
  availMeta : BitVec 64
  availMetaCount : Nat
  availMetaAreas : Nat
  metaAllocShift : Nat
  metaAreaHead : BitVec 64
  metaAreaTail : BitVec 64
  availMetaAreaBrk : BitVec 64
  usageByClass : List (BitVec 64)
  unmapSeq : List (BitVec 8)
  bounces : List (BitVec 8)
  seq : BitVec 8
  ctxBrk : BitVec 64
  brkCur : BitVec 64
  brkStart : BitVec 64
  nextGroupId : Nat
  nextAllocId : Nat
  freeMetaRing : List (BitVec 64)
  metaAreas : List MetaAreaDesc
  groups : List GroupDesc
  activeRings : List (List Nat)

/-- Initial zero-initialized `.bss` state of `mallocng` prior to the first `malloc` call. -/
def MallocngState.empty (brk0 : BitVec 64) : MallocngState where
  secret := 0#64
  initDone := 0
  mmapCounter := 0
  availMeta := 0#64
  availMetaCount := 0
  availMetaAreas := 0
  metaAllocShift := 0
  metaAreaHead := 0#64
  metaAreaTail := 0#64
  availMetaAreaBrk := 0#64
  usageByClass := List.replicate 48 0#64
  unmapSeq := List.replicate 32 0#8
  bounces := List.replicate 32 0#8
  seq := 0#8
  ctxBrk := 0#64
  brkCur := brk0
  brkStart := brk0
  nextGroupId := 0
  nextAllocId := 0
  freeMetaRing := []
  metaAreas := []
  groups := []
  activeRings := List.replicate 48 []

/-- Live user-allocation IDs within a single `GroupDesc`. -/
def userAllocIds (g : GroupDesc) : List Nat :=
  g.slots.filterMap fun sl =>
    match sl with
    | .userAlloc aid _ _ => some aid
    | _ => none

/-- Single-group lookup helper for `MallocngState.allocTable`. -/
def groupAllocHit (g : GroupDesc) (allocId : Nat) : Option (List (BitVec 8)) :=
  (g.slots.zipIdx).findSome? fun (sl, idx) =>
    match sl with
    | .userAlloc aid req off =>
        if aid == allocId then
          let p := g.slotAddr idx + BitVec.ofNat 64 (16 * off)
          some (encodeBlockInfo {
            ptr := p
            reqSize := req
            groupId := g.groupId
            slotIdx := idx
            offUnits := off
            sc := g.sc
            mapPages := g.mapPages
          })
        else none
    | _ => none

/-- Ghost `authNatMap` projection induced by all `SlotStatus.userAlloc` entries in `st.groups`
    (with freed IDs `< st.nextAllocId` tombstoned as `some []` so `ghostNatMap_update` retires
    freed blocks without needing key deletion). -/
def MallocngState.allocTable (st : MallocngState) (allocId : Nat) : Option (List (BitVec 8)) :=
  match st.groups.findSome? (groupAllocHit · allocId) with
  | some bs => some bs
  | none => if allocId < st.nextAllocId then some [] else none

/-! ## 4. Pure State Invariant (`MallocngStateInv`) & Non-Vacuity Witness (`MallocngStateInv_init`) -/

/-- Pure copies of `Arm64.MMAP_MIN_ADDR` (`65536`) and `Arm64.USER_VA_LIMIT` (`2 ^ 48`) so
    `Pure/Model.lean` stays strictly within `ProofLib.Pure` (`pure-import-boundary`). -/
def PURE_MMAP_MIN_ADDR : Nat := 65536
def PURE_USER_VA_LIMIT : Nat := 2 ^ 48

/-- Well-formedness of a single `GroupDesc` within `st`. -/
def GroupWf (st : MallocngState) (g : GroupDesc) : Prop :=
  g.groupId < st.nextGroupId ∧
  g.metaAddr ≠ 0#64 ∧
  (∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
    g.metaAddr = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  g.groupAddr ≠ 0#64 ∧
  g.groupAddr.toNat % 16 = 0 ∧
  g.lastIdx < 32 ∧
  g.activeIdx ≤ g.lastIdx ∧
  g.freeable = true ∧
  (g.sc < 48 ∨ g.sc = MMAP_SC) ∧
  (g.sc = MMAP_SC → g.lastIdx = 0 ∧ 0 < g.mapPages ∧ g.parentSlot = none) ∧
  (g.parentSlot = none ↔ 0 < g.mapPages) ∧
  (0 < g.mapPages →
    g.nestedBytes = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ g.groupAddr.toNat ∧
    g.groupAddr.toNat % 4096 = 0 ∧
    16 + (g.lastIdx + 1) * g.stride ≤ g.mapPages * 4096 ∧
    g.groupAddr.toNat + g.mapPages * 4096 ≤ PURE_USER_VA_LIMIT) ∧
  (g.mapPages = 0 →
    (g.lastIdx + 1) * g.stride ≤ 0xfffff ∧
    12 + (g.lastIdx + 1) * g.stride ≤ g.nestedBytes ∧
    g.groupAddr.toNat + g.nestedBytes < PURE_USER_VA_LIMIT) ∧
  (g.sc < 48 → (g.availMask ≠ 0#32 ∨ g.freedMask ≠ 0#32) →
    sizeClassStride g.sc ≤ g.stride) ∧
  ((g.lastIdx + 1) * g.stride ≤ 0xfffff ∨ g.lastIdx = 0) ∧
  ((g.sc < 48 → g.nestingDepth + g.sc ≤ 47) ∧ g.nestingDepth ≤ 48) ∧
  g.slots.length = g.lastIdx + 1 ∧
  -- Mask / slot status agreement:
  (g.availMask &&& g.freedMask) = 0#32 ∧
  (g.availMask.toNat < 2 ^ (g.activeIdx + 1)) ∧
  (g.availMask.toNat < 2 ^ (g.lastIdx + 1)) ∧
  (g.freedMask.toNat < 2 ^ (g.lastIdx + 1)) ∧
  (∀ idx : Nat, g.activeIdx < idx → idx ≤ g.lastIdx → g.freedMask.getLsbD idx = true) ∧
  (g.sc < 48 → g.activeIdx < g.lastIdx →
    ∀ g2 ∈ st.groups, g2.sc = g.sc → g2.activeIdx < g2.lastIdx → g2.groupId = g.groupId) ∧
  (∀ idx : Nat, (hidx : idx < g.slots.length) →
    let bitSet := ((g.availMask ||| g.freedMask).getLsbD idx) || decide (g.activeIdx < idx)
    match g.slots[idx]'hidx with
    | .free _ => bitSet = true
    | .userAlloc aid req off =>
        bitSet = false ∧
        aid < st.nextAllocId ∧
        off ≤ 255 ∧
        16 * off + req + 4 ≤ g.stride ∧
        (MMAP_THRESHOLD ≤ req → g.sc = MMAP_SC) ∧
        (g.sc = MMAP_SC → (g.mapPages * 4096) - (16 + 16 * off + req + 4) < 4096)
    | .nestedGroup cgid preq off =>
        bitSet = false ∧
        g.sc < 48 ∧
        off ≤ 255 ∧
        16 * off + preq + 4 ≤ g.stride ∧
        ∃ cg ∈ st.groups,
          cg.groupId = cgid ∧
          cg.sc < g.sc ∧
          cg.mapPages = 0 ∧
          cg.parentSlot = some (g.groupId, idx) ∧
          cg.nestingDepth = g.nestingDepth + 1 ∧
          cg.groupAddr = g.slotAddr idx + BitVec.ofNat 64 (16 * off) ∧
          preq = cg.nestedBytes)

/-- Pure state invariant of `mallocng` across all 9 functions:
    - fixed table lengths (`usageByClass = 48`, `unmapSeq = 32`, `bounces = 32`, `activeRings = 48`),
    - `initDone ≤ 1`, `mmapCounter < 2^32`, `metaAllocShift ≤ 23` (enforced by physical-memory
      conservation `≤ 120 GiB`),
    - `freeMetaRing` is a duplicate-free ring of valid `40`-byte `meta` slots disjoint from live
      groups and uncarved `availMeta` tail,
    - `activeRings[sc]` (`sc < 48`) is a duplicate-free ring of `sc`-groups where **every non-head
      group has `availMask = 0#32`** (`nontrivial_free` dequeue invariant!),
    - every group in `st.groups` satisfies `GroupWf`, has unique `groupId` and `metaAddr`, and
      every `userAlloc` has a unique `allocId`. -/
def MallocngStateInv (st : MallocngState) : Prop :=
  st.initDone ≤ 1 ∧
  st.mmapCounter < 2 ^ 32 ∧
  st.availMetaCount ≤ META_AREA_NSLOTS ∧
  st.metaAllocShift ≤ 24 ∧
  st.usageByClass.length = 48 ∧
  st.unmapSeq.length = 32 ∧
  st.bounces.length = 32 ∧
  st.activeRings.length = 48 ∧
  (st.initDone = 0 →
    st.freeMetaRing = [] ∧
    st.availMetaCount = 0 ∧
    st.availMetaAreas = 0 ∧
    st.metaAllocShift = 0 ∧
    st.metaAreas = [] ∧
    st.groups = [] ∧
    st.activeRings = List.replicate 48 []) ∧
  (0 < st.availMetaCount →
    st.availMeta ≠ 0#64 ∧
    st.availMeta.toNat % 8 = 0 ∧
    (st.availMeta.toNat % 4096) ≥ 24 ∧
    (st.availMeta.toNat % 4096) + 40 * st.availMetaCount ≤ 4096 ∧
    ∃ ma ∈ st.metaAreas,
      ma.base = BitVec.ofNat 64 (st.availMeta.toNat - (st.availMeta.toNat % 4096)) ∧
      24 + 40 * ma.carvedSlots = st.availMeta.toNat % 4096 ∧
      ma.carvedSlots + st.availMetaCount = META_AREA_NSLOTS) ∧
  (0 < st.availMetaAreas →
    st.availMetaAreaBrk.toNat % 4096 = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ st.availMetaAreaBrk.toNat ∧
    st.availMetaAreaBrk.toNat + 4096 * st.availMetaAreas ≤ PURE_USER_VA_LIMIT) ∧
  PURE_MMAP_MIN_ADDR ≤ st.brkStart.toNat ∧
  st.brkStart.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT ∧
  st.brkStart.toNat ≤ st.brkCur.toNat ∧
  st.brkCur.toNat ≤ st.brkStart.toNat + 8192 + 4096 * st.metaAreas.length ∧
  (st.ctxBrk = 0#64 →
    st.metaAreas = [] ∧ st.availMetaAreas = 0 ∧ st.brkCur = st.brkStart) ∧
  (st.ctxBrk ≠ 0#64 ∧ st.ctxBrk ≠ -1#64 →
    st.ctxBrk = st.brkCur ∧ st.ctxBrk.toNat % 4096 = 0) ∧
  (st.metaAreas = [] ↔ st.metaAreaTail = 0#64) ∧
  (∀ ma, st.metaAreas.getLast? = some ma →
    ma.base = st.metaAreaTail ∧ ma.next = 0#64) ∧
  (st.metaAreas.map MetaAreaDesc.base).Nodup ∧
  (∀ ma ∈ st.metaAreas,
    ma.base ≠ 0#64 ∧
    ma.base.toNat % 4096 = 0 ∧
    PURE_MMAP_MIN_ADDR ≤ ma.base.toNat ∧
    ma.base.toNat + 4096 ≤ PURE_USER_VA_LIMIT ∧
    ma.carvedSlots ≤ META_AREA_NSLOTS) ∧
  st.freeMetaRing.Nodup ∧
  (∀ m ∈ st.freeMetaRing,
    m ≠ 0#64 ∧
    ∃ ma ∈ st.metaAreas, ∃ k < ma.carvedSlots,
      m = ma.base + BitVec.ofNat 64 (24 + 40 * k)) ∧
  (st.groups.map GroupDesc.groupId).Nodup ∧
  (st.groups.map GroupDesc.metaAddr).Nodup ∧
  (∀ m ∈ st.freeMetaRing, m ∉ st.groups.map GroupDesc.metaAddr) ∧
  (∀ g ∈ st.groups, GroupWf st g) ∧
  (∀ g ∈ st.groups, ∀ pid pidx, g.parentSlot = some (pid, pidx) →
    ∃ pg ∈ st.groups, pg.groupId = pid ∧
      ∃ (h : pidx < pg.slots.length) (preq off : Nat),
        pg.slots[pidx]'h = .nestedGroup g.groupId preq off) ∧
  -- Active rings invariant (`sc < 48`), including non-head `availMask = 0#32`:
  (∀ (sc : Nat) (hsc : sc < st.activeRings.length),
    let ring := st.activeRings[sc]'hsc
    ring.Nodup ∧
    (∀ gid ∈ ring, ∃ g ∈ st.groups, g.groupId = gid ∧ g.sc = sc) ∧
    (∀ gid ∈ ring.drop 1, ∀ g ∈ st.groups, g.groupId = gid →
      g.availMask = 0#32 ∧ g.freedMask ≠ 0#32) ∧
    (∀ (i : Nat) (hi : i < ring.length), ∀ g ∈ st.groups, g.groupId = ring[i]'hi →
      let ringAddrs := ring.map fun gid =>
        match st.groups.find? (fun x => x.groupId == gid) with
        | some x => x.metaAddr
        | none => 0#64
      g.prevMeta = ringPrev ringAddrs i ∧ g.nextMeta = ringNext ringAddrs i)) ∧
  ((st.groups.flatMap userAllocIds).Nodup ∧
    ∀ g ∈ st.groups,
      (g.sc ≥ 48 ∨ ∀ (hsc : g.sc < st.activeRings.length), g.groupId ∉ st.activeRings[g.sc]'hsc) →
        g.prevMeta = 0#64 ∧ g.nextMeta = 0#64 ∧
        (g.sc < 48 → g.availMask = 0#32 ∧ g.freedMask = 0#32)) ∧
  -- Physical-memory conservation ensuring `metaAllocShift` never reaches `24` when `availMetaAreas = 0`,
  -- bundled with the 3 group consolidation invariants in the 32nd conjunct:
  4096 * st.metaAreas.length +
    (st.groups.map GroupDesc.physBytes).sum ≤ MAX_HEAP_PHYS_INIT ∧
  ((0 < st.metaAllocShift →
      (2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift) ≤
        mprotectMetaCount st.metaAreas + st.availMetaAreas) ∧
    (∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx) ∧
    (∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1))) ∧
    (∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31))

theorem MallocngStateInv.shift_area_lb {st : MallocngState} (hinv : MallocngStateInv st) :
    0 < st.metaAllocShift →
      (2 ^ (st.metaAllocShift + 1) - 2 - 2 * st.metaAllocShift) ≤
        mprotectMetaCount st.metaAreas + st.availMetaAreas :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem MallocngStateInv.sc0_active_eq_last {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, g.sc = 0 → g.activeIdx = g.lastIdx :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem MallocngStateInv.single_mmap_sc_ge28 {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.lastIdx = 0 → 0 < g.mapPages →
      (28 ≤ g.sc ∨ (g.sc = 27 ∧ g.mapPages = 1)) :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem MallocngStateInv.stride_lt_2pow31 {st : MallocngState} (hinv : MallocngStateInv st) :
    ∀ g ∈ st.groups, g.sc < 48 → g.stride < 2 ^ 31 :=
  hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- Non-vacuity witness (`lean-sig inv-audit`): the zero-initialized `.bss` state satisfies
    `MallocngStateInv` for any initial `brk0` in `[PURE_MMAP_MIN_ADDR, PURE_USER_VA_LIMIT - 2^40]`. -/
theorem MallocngStateInv_init {brk0 : BitVec 64}
    (hmin : PURE_MMAP_MIN_ADDR ≤ brk0.toNat)
    (hlim : brk0.toNat + 2 ^ 40 ≤ PURE_USER_VA_LIMIT) :
    MallocngStateInv (MallocngState.empty brk0) := by
  unfold MallocngStateInv MallocngState.empty MAX_HEAP_PHYS_INIT META_AREA_NSLOTS
  dsimp only
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, hmin, hlim, Nat.le_refl _, by omega, ?_, ?_, ?_, ?_,
    List.nodup_nil, ?_, List.nodup_nil, ?_, List.nodup_nil, List.nodup_nil,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; omega
  · intro h; omega
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro ⟨h0, _⟩; exact False.elim (h0 rfl)
  · exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro _ h; nomatch h
  · intro _ h; nomatch h
  · intro _ hm; cases hm
  · intro _ hm; cases hm
  · intro _ hg; cases hg
  · intro _ hg; cases hg
  · intro sc hsc
    simp only [List.getElem_replicate]
    refine ⟨List.nodup_nil, ?_, ?_, ?_⟩
    · intro _ h; nomatch h
    · intro _ h; nomatch h
    · intro _ h; nomatch h
  · exact ⟨List.nodup_nil, fun _ hg => nomatch hg⟩
  · simp
  · exact ⟨fun h => by omega, by simp, by simp, by simp⟩

end VerifiedLibraries.Mallocng.Pure
end
