/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.Base

/-!
# Shared AAPCS64 Function Contracts for `hashbrown_verified` (`CaseStudies.Hashbrown.Proofs.MapSpecs`)

Defines the shared `AbiSpec` contracts and `HashbrownMapOps` bundle for all 10 `hashbrown_*` entry
points so `Phase 2` (`New`, `Len`, `IsEmpty`, `Clear`, `ContainsKey`, `Get`, `Remove`, `Drop`,
`WithCapacity`, `Insert`) and `Phase 3` (`RustMain`, `Main`, `Link`) compile cleanly in parallel.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-- `hashbrown_new()` (`x8 = mapPtr`): writes an unallocated empty `U64MapOwn` at `mapPtr`. -/
def hbNewSpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x8 = mapPtr ∧ mapPtr ≠ 0#64 ∧ mapPtr.toNat % 8 = 0 ∧ mapPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit mapPtr 32
  post := fun _ _ =>
    U64MapOwn block mapPtr [] []

/-- `hashbrown_len(&map)` (`x0 = mapPtr`): returns `m.length` in `x0`. -/
def hbLenSpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ rb' =>
    ⌜rb'.x0 = BitVec.ofNat 64 m.length⌝ ∗ U64MapOwn block mapPtr entries m

/-- `hashbrown_is_empty(&map)` (`x0 = mapPtr`): returns `1` if `m.isEmpty` else `0` in `x0`. -/
def hbIsEmptySpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ rb' =>
    ⌜rb'.x0 = (if m.isEmpty then 1#64 else 0#64)⌝ ∗ U64MapOwn block mapPtr entries m

/-- `hashbrown_clear(&mut map)` (`x0 = mapPtr`): erases all elements (`m' = []`), preserving
    `entries.length` (`liveTableCost`) and never increasing `.deleted` tombstones (when `items = 0`,
    `RawTable::clear` returns early without `memset`). -/
def hbClearSpec (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜rb.x0 = mapPtr⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ _ =>
    ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted⌝ ∗
      U64MapOwn block mapPtr entries' []

/-- `hashbrown_contains_key(&map, k)` (`x0 = mapPtr`, `x1 = k`): returns `1` if `k` is in `m`
    else `0` in `x0`. -/
def hbContainsKeySpec (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1 = k⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ rb' =>
    ⌜rb'.x0 = (if (cliMapLookup k m).isSome then 1#64 else 0#64)⌝ ∗
    U64MapOwn block mapPtr entries m

/-- `hashbrown_get(&map, k)` (`x0 = mapPtr`, `x1 = k`): returns `(1, v)` if `cliMapLookup k m = some v`
    or `(0, _)` if `none`. -/
def hbGetSpec (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1 = k⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ rb' =>
    ⌜match cliMapLookup k m with
     | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
     | none => rb'.x0 = 0#64⌝ ∗
    U64MapOwn block mapPtr entries m

/-- `hashbrown_remove(&mut map, k)` (`x0 = mapPtr`, `x1 = k`): erases `k` from `m`, preserving
    `entries.length` (`liveTableCost`) and adding at most `1` `.deleted` tombstone iff `k` was
    present in `m` (`0` tombstones added when `k` was absent). -/
def hbRemoveSpec (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ rb.x1 = k⌝ ∗ U64MapOwn block mapPtr entries m
  post := fun _ rb' =>
    ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.length = entries.length ∧
        entries'.countP Pure.BucketEntry.isDeleted ≤
          entries.countP Pure.BucketEntry.isDeleted + (if (cliMapLookup k m).isSome then 1 else 0) ∧
        (match cliMapLookup k m with
         | some v => rb'.x0 = 1#64 ∧ rb'.x1 = v
         | none => rb'.x0 = 0#64)⌝ ∗
      U64MapOwn block mapPtr entries' (cliMapErase k m)

/-- `hashbrown_drop(map)` (`x0 = mapPtr`): frees any allocated backing table into `ta.Pool` and
    leaves `ptsToUninit mapPtr 32`. -/
def hbDropSpec (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (freeStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧ liveTableCost entries ≤ liveUsed ∧ liveUsed ≤ netBudget⌝ ∗
    U64MapOwn block mapPtr entries m ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ _ =>
    ptsToUninit mapPtr 32 ∗
    pool netBudget (liveUsed - liveTableCost entries) 0 sc

/-- `hashbrown_with_capacity(cap)` (`x0 = cap`, `x8 = mapPtr`, `cap.toNat ≤ 4096`): initializes an
    empty `U64MapOwn` with `capacityToBuckets cap.toNat` buckets (`0` tombstones). -/
def hbWithCapacitySpec (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed : Nat) :
    AbiSpec where
  stackNeed := 128 + mallocStackNeed
  pre := fun rb =>
    let buckets := Pure.capacityToBuckets cap.toNat
    let newEntries := List.replicate buckets Pure.BucketEntry.empty
    ⌜rb.x0 = cap ∧
      rb.x8 = mapPtr ∧
      cap.toNat ≤ MaxWithCapacity ∧
      mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      liveUsed + liveTableCost newEntries ≤ netBudget⌝ ∗
    ptsToUninit mapPtr 32 ∗
    pool netBudget liveUsed 0 sc
  post := fun _ _ =>
    let buckets := Pure.capacityToBuckets cap.toNat
    let newEntries := List.replicate buckets Pure.BucketEntry.empty
    U64MapOwn block mapPtr newEntries [] ∗
    pool netBudget (liveUsed + liveTableCost newEntries) (liveTableCount newEntries) sc

/-- Budget side-condition guaranteeing `hashbrown_insert` never overflows capacity (`k ≤ 29` when
    doubling) or exceeds `netBudget` during `reserve_rehash`:
    - if `entries = []`: `liveUsed ≤ netBudget` (`tableAllocCost 76 = 0`);
    - if `entries` has `growthLeft = 0` (`countP isFull + countP isDeleted = fullCapacity entries.length`)
      and `reserve_rehash(1)` takes the `resize` branch (`fullCapacity entries.length / 2 < countP isFull + 1`):
      `entries.length ≤ 2 ^ 29` (`2 * entries.length ≤ 2 ^ 30`) and
      `liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 * entries.length)) ≤ netBudget`;
    - otherwise (`growthLeft > 0` or `rehash_in_place`): `liveUsed ≤ netBudget`. -/
def InsertBudgetOk (entries : List Pure.BucketEntry) (_k : BitVec 64) (_m : CliMap)
    (netBudget liveUsed : Nat) : Prop :=
  liveTableCost entries ≤ liveUsed ∧
  liveUsed ≤ netBudget ∧
  (Pure.fullCapacity entries.length / 2 < entries.countP Pure.BucketEntry.isFull + 1 →
    entries ≠ [] →
    entries.countP Pure.BucketEntry.isFull + entries.countP Pure.BucketEntry.isDeleted =
      Pure.fullCapacity entries.length →
    entries.length ≤ 2 ^ 29 ∧
      liveUsed + Pure.tableAllocCost (Pure.tableAllocBytes (2 * entries.length)) ≤ netBudget)

/-- `hashbrown_insert(&mut map, k, v)` (`x0 = mapPtr`, `x1 = k`, `x2 = v`): inserts or overwrites
    `(k, v)` in `m`, never increasing `.deleted` tombstone count (`entries'.countP isDeleted ≤
    entries.countP isDeleted`), and updating `ta.Pool`'s `liveUsed` and `liveTableCount`. -/
def hbInsertSpec (pool : Nat → Nat → Nat → Bool → SepProp) (block : BitVec 64 → Nat → SepProp)
    (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (m : CliMap)
    (netBudget liveUsed : Nat) (sc : Bool) (mallocStackNeed freeStackNeed : Nat) : AbiSpec where
  stackNeed := 256 + Nat.max mallocStackNeed freeStackNeed
  pre := fun rb =>
    ⌜rb.x0 = mapPtr ∧
      rb.x1 = k ∧
      rb.x2 = v ∧
      InsertBudgetOk entries k m netBudget liveUsed⌝ ∗
    U64MapOwn block mapPtr entries m ∗
    pool netBudget liveUsed (liveTableCount entries) sc
  post := fun _ rb' =>
    ∃ₛ entries' : List Pure.BucketEntry,
      ⌜entries'.countP Pure.BucketEntry.isDeleted ≤ entries.countP Pure.BucketEntry.isDeleted ∧
        liveUsed - liveTableCost entries + liveTableCost entries' ≤ netBudget ∧
        (match cliMapLookup k m with
         | some oldV => rb'.x0 = 1#64 ∧ rb'.x1 = oldV
         | none => rb'.x0 = 0#64)⌝ ∗
      U64MapOwn block mapPtr entries' (cliMapInsert k v m) ∗
      pool netBudget (liveUsed - liveTableCost entries + liveTableCost entries')
        (liveTableCount entries') sc

#derive_abi_frames hbNewSpec
#derive_abi_frames hbLenSpec
#derive_abi_frames hbIsEmptySpec
#derive_abi_frames hbClearSpec
#derive_abi_frames hbContainsKeySpec
#derive_abi_frames hbGetSpec
#derive_abi_frames hbRemoveSpec
#derive_abi_frames hbDropSpec
#derive_abi_frames hbWithCapacitySpec
#derive_abi_frames hbInsertSpec

/-- Bundle of all 10 verified `hashbrown_verified` public entry-point contracts consumed by
    `RustMain.lean` (`Phase 3`) and discharged by `Phase 2` (`Subagent B` + `Subagent C`). -/
structure HashbrownMapOps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) (m : MallocngIface onExit pl) (ta : HashbrownTableAlloc onExit pl m) where
  new_ok : ∀ (mapPtr : BitVec 64),
    AbiCallOk onExit (pl.symAddr "hashbrown_new") ctx (hbNewSpec m.Block mapPtr)
  len_ok : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_len") ctx (hbLenSpec m.Block mapPtr entries mapM)
  is_empty_ok : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_is_empty") ctx (hbIsEmptySpec m.Block mapPtr entries mapM)
  clear_ok : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_clear") ctx (hbClearSpec m.Block mapPtr entries mapM)
  contains_key_ok : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_contains_key") ctx
      (hbContainsKeySpec m.Block mapPtr k entries mapM)
  get_ok : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_get") ctx (hbGetSpec m.Block mapPtr k entries mapM)
  remove_ok : ∀ (mapPtr k : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap),
    AbiCallOk onExit (pl.symAddr "hashbrown_remove") ctx (hbRemoveSpec m.Block mapPtr k entries mapM)
  drop_ok : ∀ (mapPtr : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
      (netBudget liveUsed : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "hashbrown_drop") ctx
      (hbDropSpec ta.Pool m.Block mapPtr entries mapM netBudget liveUsed sc m.freeStackNeed)
  with_capacity_ok : ∀ (mapPtr cap : BitVec 64) (netBudget liveUsed : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "hashbrown_with_capacity") ctx
      (hbWithCapacitySpec ta.Pool m.Block mapPtr cap netBudget liveUsed sc m.mallocStackNeed)
  insert_ok : ∀ (mapPtr k v : BitVec 64) (entries : List Pure.BucketEntry) (mapM : CliMap)
      (netBudget liveUsed : Nat) (sc : Bool),
    AbiCallOk onExit (pl.symAddr "hashbrown_insert") ctx
      (hbInsertSpec ta.Pool m.Block mapPtr k v entries mapM netBudget liveUsed sc
        m.mallocStackNeed m.freeStackNeed)

end CaseStudies.Hashbrown

end
