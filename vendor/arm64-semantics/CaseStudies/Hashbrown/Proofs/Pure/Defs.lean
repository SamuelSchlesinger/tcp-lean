/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool

/-!
# Shared Pure Definitions for `SwissTable` & `hashbrown_cli` (`CaseStudies.Hashbrown.Proofs.Pure.Defs`)

Shared pure types, constants, hash functions (`FxHasher64`), control-byte mirroring
(`mirrorCtrlBytes`), probe-sequence geometry (`probePos`), `SwissTableInv`, `CliMap` refinement,
and physical-memory budget accounting formulas.

Imports **only** `ProofLib.Pure` (`pure-import-boundary` compliant — zero ISA, `Process`, or
separation-logic imports).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown.Pure

/-! ## 1. `FxHasher64` & `SwissTable` Control-Byte Tags (`hashbrown` v0.17.1) -/

/-- `FxHasher64` 64-bit polynomial multiplier (`0x517cc1b727220a95`). -/
def FX_SEED : BitVec 64 := 0x517cc1b727220a95#64

/-- Intermediate `FxHasher64` state after `write_u64(k)` from `state = 0`:
    `(0.rotateLeft 5 ^^^ k) * FX_SEED = k * FX_SEED`. -/
def fxState (k : BitVec 64) : BitVec 64 :=
  k * FX_SEED

/-- Finished 64-bit hash `FxHasher64::finish` for a single `u64` key `k`:
    `s ^^^ (s >>> 32)` where `s = k * FX_SEED`. -/
def fxHash (k : BitVec 64) : BitVec 64 :=
  let s := fxState k
  s ^^^ (s >>> 32)

/-- 7-bit SwissTable `h2` control tag `(hash >> 57) as u8` (`0x00..0x7f`, bit 7 is always `0`).
    Note `(fxHash k >>> 57).truncate 8 = (fxState k >>> 57).truncate 8`. -/
def h2Tag (k : BitVec 64) : BitVec 8 :=
  (fxState k >>> 57).truncate 8

/-- `Tag::EMPTY` in `hashbrown` v0.17.1 (`0xff`, sign bit `1`, bit 0 `1`). -/
def TAG_EMPTY : BitVec 8 := 0xff#8

/-- `Tag::DELETED` tombstone in `hashbrown` v0.17.1 (`0x80`, sign bit `1`, bit 0 `0`). -/
def TAG_DELETED : BitVec 8 := 0x80#8

/-! ## 2. Bucket Entries, Mirror Control Bytes, & Capacity Formulas -/

/-- Logical state of one SwissTable bucket (`0 ≤ i < buckets`). -/
inductive BucketEntry where
  | empty
  | deleted
  | full (k v : BitVec 64)
  deriving DecidableEq, Repr

namespace BucketEntry

def isFull : BucketEntry → Bool
  | .full _ _ => true
  | _ => false

def isDeleted : BucketEntry → Bool
  | .deleted => true
  | _ => false

def isEmpty : BucketEntry → Bool
  | .empty => true
  | _ => false

def isSpecial : BucketEntry → Bool
  | .full _ _ => false
  | _ => true

def ctrlByte : BucketEntry → BitVec 8
  | .empty => TAG_EMPTY
  | .deleted => TAG_DELETED
  | .full k _ => h2Tag k

def key? : BucketEntry → Option (BitVec 64)
  | .full k _ => some k
  | _ => none

def kv? : BucketEntry → Option (BitVec 64 × BitVec 64)
  | .full k v => some (k, v)
  | _ => none

end BucketEntry

/-- `Group::WIDTH` on AArch64 NEON in `hashbrown` v0.17.1 (`8`-byte `uint8x8_t` groups). -/
def GROUP_WIDTH : Nat := 8

/-- Exact `(buckets + 8)`-byte control slice `[ctrl, ctrl + buckets + 8)` maintained by
    `memset(ctrl, 0xff, buckets + 8)` and `set_ctrl(idx, b)` (`ctrl[idx] = b` and
    `ctrl[((idx - 8) & bucket_mask) + 8] = b`):
    - when `buckets = 4`: `primary` (`[0..4)`) ++ `[0xff; 4]` (`[4..8)`) ++ `primary` (`[8..12)`),
    - when `buckets ≥ 8`: `primary` (`[0..buckets)`) ++ `primary.take 8` (`[buckets..buckets+8)`). -/
def mirrorCtrlBytes (buckets : Nat) (primary : List (BitVec 8)) : List (BitVec 8) :=
  if buckets = 4 then
    primary ++ List.replicate 4 TAG_EMPTY ++ primary
  else
    primary ++ primary.take 8

/-- Maximum `items + deleted` capacity (`bucket_mask_to_capacity`) before resizing/rehashing:
    - `0` when `buckets = 0`,
    - `buckets - 1` when `0 < buckets ≤ 8` (`3` for `buckets = 4`, `7` for `buckets = 8`),
    - `(buckets / 8) * 7` when `buckets > 8`. -/
def fullCapacity (buckets : Nat) : Nat :=
  if buckets = 0 then 0
  else if buckets ≤ 8 then buckets - 1
  else (buckets / 8) * 7

/-- Smallest power of two `2^k` (`k ≥ 5`, `acc ≥ 32`) satisfying `cap ≤ (acc / 8) * 7`, bounded by
    fuel `fuel` (`fuel = 30` covers all `cap ≤ 7 * 2^27`). -/
def nextPow2BucketsAux : Nat → Nat → Nat → Nat
  | 0, acc, _ => acc
  | fuel + 1, acc, cap =>
    if cap ≤ (acc / 8) * 7 then acc
    else nextPow2BucketsAux fuel (2 * acc) cap

/-- Exact `capacity_to_buckets(cap)` bucket count produced by `hashbrown` v0.17.1 (`0` for
    `cap = 0`, `4` for `1..3`, `8` for `4..7`, `16` for `8..14`, and smallest `2^k ≥ 32` with
    `cap ≤ 7 * (2^k / 8)` for `cap ≥ 15`). -/
def capacityToBuckets (cap : Nat) : Nat :=
  if cap = 0 then 0
  else if cap < 4 then 4
  else if cap < 8 then 8
  else if cap < 15 then 16
  else nextPow2BucketsAux 30 32 cap

export VerifiedLibraries.RustStd.Pure
  (tableAllocBytes hashbrownStdinPhysBound tableAllocCost HASHBROWN_POOL_OVERHEAD hashbrownNetBudget)

/-! ## 3. Triangular Probe Sequence & `SwissTableInv` -/

/-- Starting index of the `step`-th 8-byte probe group (`0, 8, 24, 48, ...`) in a table of size
    `buckets = 2^k`: `(hash.toNat + 4 * step * (step + 1)) % buckets`. -/
def probeGroupPos (hash : BitVec 64) (buckets step : Nat) : Nat :=
  (hash.toNat + 4 * step * (step + 1)) % buckets

/-- Control byte read at lane `lane < 8` of the 8-byte group starting at `pos < buckets` in
    `mirrorCtrlBytes buckets (entries.map BucketEntry.ctrlByte)`:
    - for `buckets = 4`: lanes `4 - pos .. 7 - pos` read the `[4..8)` `TAG_EMPTY` padding, while all
      other lanes read `entries[(pos + lane) % 4].ctrlByte`;
    - for `buckets ≥ 8`: lane `lane < 8` reads `entries[(pos + lane) % buckets].ctrlByte`. -/
def groupLaneByte (entries : List BucketEntry) (pos lane : Nat) : BitVec 8 :=
  let buckets := entries.length
  if buckets = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8 then
    TAG_EMPTY
  else
    (entries[(pos + lane) % buckets]?.map BucketEntry.ctrlByte).getD TAG_EMPTY

/-- Pure data-structure invariant for `RawTable<(u64, u64)>` (`HashMap<u64, u64, FxBuildHasher>`):
    - **Unallocated (`entries = []`)**: `growthLeft = 0 ∧ items = 0`.
    - **Allocated (`entries.length = 2 ^ k` with `2 ≤ k ≤ 30`)**:
      1. `items` equals the count of `.full` buckets,
      2. `items + deleted + growthLeft = fullCapacity (2 ^ k)` (which implies at least one `.empty`
         bucket exists since `fullCapacity (2 ^ k) < 2 ^ k`),
      3. All `.full` keys in `entries` are pairwise distinct (`Nodup`),
      4. **Probe-chain invariant**: For every `idx < entries.length` and `k, v` with
         `entries[idx]? = some (.full k v)`:
         - if `entries.length = 4`, `(entries.map BucketEntry.ctrlByte)` finds `idx` in `step = 0`
           (automatic since all 4 buckets appear in the `step = 0` mirrored window!);
         - in general (`entries.length ≥ 4`), there exist `step < entries.length` and `lane < 8`
           such that:
           * `¬ (entries.length = 4 ∧ 4 ≤ probeGroupPos (fxHash k) entries.length step + lane ∧
                 probeGroupPos (fxHash k) entries.length step + lane < 8)`,
           * `(probeGroupPos (fxHash k) entries.length step + lane) % entries.length = idx`, and
           * for every earlier probe group `s < step` and every `l < 8`,
             `groupLaneByte entries (probeGroupPos (fxHash k) entries.length s) l ≠ TAG_EMPTY`. -/
def SwissTableInv (entries : List BucketEntry) (growthLeft items : Nat) : Prop :=
  (entries = [] ∧ growthLeft = 0 ∧ items = 0) ∨
  (∃ k : Nat,
    2 ≤ k ∧ k ≤ 30 ∧
    entries.length = 2 ^ k ∧
    items = entries.countP BucketEntry.isFull ∧
    items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k) ∧
    (entries.filterMap BucketEntry.key?).Nodup ∧
    (∀ (idx : Nat) (key val : BitVec 64),
      entries[idx]? = some (.full key val) →
      ∃ (step lane : Nat),
        step < entries.length ∧
        lane < 8 ∧
        ¬ (entries.length = 4 ∧
            4 ≤ probeGroupPos (fxHash key) entries.length step + lane ∧
            probeGroupPos (fxHash key) entries.length step + lane < 8) ∧
        (probeGroupPos (fxHash key) entries.length step + lane) % entries.length = idx ∧
        (∀ s l : Nat, s < step → l < 8 →
          groupLaneByte entries (probeGroupPos (fxHash key) entries.length s) l ≠ TAG_EMPTY)))

/-! ## 4. Finite-Map Refinement (`RefinesCliMap`) & Input Weight Accounting -/

/-- Pure association-list lookup (mirroring `CaseStudies.Hashbrown.cliMapLookup` without importing
    `Spec.Top` into `Proofs/Pure/`). -/
def assocLookup (k : BitVec 64) : List (BitVec 64 × BitVec 64) → Option (BitVec 64)
  | [] => none
  | (k', v') :: rest => if k' == k then some v' else assocLookup k rest

/-- `entries` refines the pure association list `m` (`CliMap`):
    1. `m` has pairwise distinct keys (`(m.map Prod.fst).Nodup`),
    2. `entries.countP BucketEntry.isFull = m.length`, and
    3. For every `k : BitVec 64`:
       - `assocLookup k m = some v` iff `∃ idx < entries.length, entries[idx]? = some (.full k v)`,
       - `assocLookup k m = none` iff `∀ idx < entries.length, ∀ v, entries[idx]? ≠ some (.full k v)`. -/
def RefinesAssocMap (entries : List BucketEntry) (m : List (BitVec 64 × BitVec 64)) : Prop :=
  (m.map Prod.fst).Nodup ∧
  entries.countP BucketEntry.isFull = m.length ∧
  ∀ (k v : BitVec 64),
    assocLookup k m = some v ↔ ∃ idx : Nat, entries[idx]? = some (.full k v)

/-- Minimum `stdin` byte weight contributed by a live key `k` in `m`:
    `"insert <k> <v>"` plus line separator takes at least `10 + (Arm64.formatDecimalNat k.toNat).length`
    bytes (`≥ 11` for `< 10,000` and `≥ 15` for `≥ 10,000`). -/
def keyStdinWeight (k : BitVec 64) : Nat :=
  10 + (Arm64.formatDecimalNat k.toNat).length

/-- Total minimum `stdin` byte weight for all currently live keys in `m`. -/
def assocMapWeight (m : List (BitVec 64 × BitVec 64)) : Nat :=
  (m.map (fun kv => keyStdinWeight kv.1)).sum

end CaseStudies.Hashbrown.Pure

end
