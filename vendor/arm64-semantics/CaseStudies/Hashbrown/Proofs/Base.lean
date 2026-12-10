/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import CaseStudies.Hashbrown.Spec.Top
public import CaseStudies.Hashbrown.Generated.HashbrownAtoms
public import CaseStudies.Hashbrown.Proofs.Pure.Defs
public import CaseStudies.Hashbrown.Proofs.SimdStep
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.TableAllocBase

/-!
# Shared Separation-Logic Foundations for `CaseStudies.Hashbrown` (`CaseStudies.Hashbrown.Proofs.Base`)

Defines the shared layout-generic (`D16.A` — zero `*Placement.lean` imports) interfaces for the
`Hashbrown` CLI verification campaign:
1. Atom and symbol abbreviations for `hashbrown_verified`, `hashbrown_cli_alloc_shim`,
   `hashbrown_cli_bin`, `hashbrown`, and `std_stderr`,
2. Static placement invariant `HashbrownAppPlacement pl` (defaulting every field to `by decide`),
3. Multi-resize / `with_capacity` allocator pool interface `HashbrownTableAlloc onExit pl m`
   (`D1.A` / `D1.B` — parameterized purely over `m : MallocngIface onExit pl`),
4. `U64Map` header and backing-table spatial ownership (`RawMapHdr`, `rawMapHdrOwn`,
   `BucketSlotOwn`, `TableBucketsOwn`, `TableBackingOwn`, `U64MapOwn`).
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries VerifiedLibraries.Mallocng VerifiedLibraries.RustStd
open CaseStudies.Hashbrown.Pure

/-! ## 1. Atom & Symbol Abbreviations -/

-- `hashbrown_verified` code & `.rodata` atoms
abbrev reserveRehashAtom : CodeAtom :=
  rINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1FAtom
abbrev hbClearAtom : CodeAtom := hashbrown_clearAtom
abbrev hbContainsKeyAtom : CodeAtom := hashbrown_contains_keyAtom
abbrev hbDropAtom : CodeAtom := hashbrown_dropAtom
abbrev hbGetAtom : CodeAtom := hashbrown_getAtom
abbrev hbInsertAtom : CodeAtom := hashbrown_insertAtom
abbrev hbIsEmptyAtom : CodeAtom := hashbrown_is_emptyAtom
abbrev hbLenAtom : CodeAtom := hashbrown_lenAtom
abbrev hbNewAtom : CodeAtom := hashbrown_newAtom
abbrev hbRemoveAtom : CodeAtom := hashbrown_removeAtom
abbrev hbWithCapacityAtom : CodeAtom := hashbrown_with_capacityAtom
abbrev hbEmptyCtrlDataAtom : ObjDataAtom := hashbrown_verified_cst8Atom
abbrev hbNewTemplateDataAtom : ObjDataAtom := lanon_b95e6117cdb27b44b433125271dada84_1Atom

-- `hashbrown_cli_alloc_shim` code atoms
abbrev rustAllocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc12_rust_allocAtom
abbrev rustDeallocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_deallocAtom
abbrev rustReallocShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc14_rust_reallocAtom
abbrev rustAllocZeroedShimAtom : CodeAtom := rNvCs1njKG4L9aB3_7_rustc19_rust_alloc_zeroedAtom
abbrev rustNoAllocShimAtom : CodeAtom :=
  rNvCs1njKG4L9aB3_7_rustc35_rust_no_alloc_shim_is_unstable_v2Atom

-- `hashbrown_cli_bin` code & `.rodata` atoms
abbrev langStartAtom : CodeAtom :=
  rINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB4_7process8ExitCodeECsgSBH4q8JdHO_13hashbrown_cliAtom
abbrev backtraceAtom : CodeAtom :=
  rINvNtNtCsiKaSbYLw9fL_3std3sys9backtrace28_rust_begin_short_backtraceFENtNtB6_7process8ExitCodeB19_ECsgSBH4q8JdHO_13hashbrown_cliAtom
abbrev langStartClosureAtom : CodeAtom :=
  rNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtB6_7process8ExitCodeE0CsgSBH4q8JdHO_13hashbrown_cliAtom
abbrev langStartVtableShimAtom : CodeAtom :=
  rNSNvYNCINvNtCsiKaSbYLw9fL_3std2rt10lang_startNtNtBb_7process8ExitCodeE0INtNtNtCs2kXltWtc1W_4core3ops8function6FnOnceuE9call_once6vtableCsgSBH4q8JdHO_13hashbrown_cliAtom
abbrev printBoolAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli10print_boolAtom
abbrev stripPrefixAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefixAtom
abbrev parseCommandAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli13parse_commandAtom
abbrev splitOnceSpaceAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_spaceAtom
abbrev parseDecimalU64Atom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64Atom
abbrev rustMainAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli4mainAtom
abbrev bytesEqAtom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eqAtom
abbrev printU64Atom : CodeAtom := rNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64Atom
abbrev langStartVtableDataAtom : ObjDataAtom := lanon_d36d2eed9b662d3db7870aca30fd1475_0Atom

-- `std_stderr` code & data atoms
abbrev stderrWriteAllAtom : CodeAtom :=
  rNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_allAtom
abbrev stderrRefWriteAllAtom : CodeAtom :=
  rNvXsp_NtNtCsiKaSbYLw9fL_3std2io5stdioRNtB5_6StderrNtB7_5Write9write_allAtom
abbrev unixStderrWriteAllAtom : CodeAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StderrNtNtBa_2io5Write9write_allBaAtom
abbrev dropIoErrorAtom : CodeAtom :=
  rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom
abbrev stderrInstanceDataAtom : ObjDataAtom :=
  rNvNvNtNtCsiKaSbYLw9fL_3std2io5stdio6stderr8INSTANCEAtom

-- Symbol names
abbrev reserveRehashSym : String :=
  "_RINvMs6_NtCs89ugn4b1LpI_9hashbrown3rawINtB6_8RawTableTyyEE14reserve_rehashNCINvNtB8_3map11make_hasheryyNtCshFcXHcRlu86_18hashbrown_verified13FxBuildHasherE0EB1F_"
abbrev rustAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc"
abbrev rustDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc"
abbrev rustReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc"
abbrev rustAllocZeroedSym : String := "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed"
abbrev rustNoAllocShimSym : String :=
  "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2"
abbrev rdlAllocSym : String := "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc"
abbrev rdlDeallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_dealloc"
abbrev rdlReallocSym : String := "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc"
abbrev rustMainSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli4main"
abbrev printU64Sym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli9print_u64"
abbrev printBoolSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli10print_bool"
abbrev parseCommandSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli13parse_command"
abbrev parseDecimalU64Sym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli17parse_decimal_u64"
abbrev splitOnceSpaceSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli16split_once_space"
abbrev stripPrefixSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli12strip_prefix"
abbrev bytesEqSym : String := "_RNvCsgSBH4q8JdHO_13hashbrown_cli8bytes_eq"
abbrev stderrWriteAllSym : String :=
  "_RNvXso_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_6StderrNtB7_5Write9write_all"
abbrev langStartInternalSym : String := "_RNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internal"

/-! ## 2. Multi-Resize `SwissTable` Allocator Pool (`HashbrownTableAlloc`, `D1.A` / `D1.B`) -/

export VerifiedLibraries.RustStd
  (IsSwissTableReq tableAllocCost_of_ge_mmap isSwissTableReq_bounds
   mallocTablePoolSpec mallocTablePoolSpec_frameX16 mallocTablePoolSpec_frameX30
   freeTablePoolSpec freeTablePoolSpec_frameX16 freeTablePoolSpec_frameX30
   stdinFirstPoolInitSpec stdinFirstPoolInitSpec_frameX16 stdinFirstPoolInitSpec_frameX30
   HashbrownStdinVecResultProps
   stdinReadPoolInitSpec stdinReadPoolInitSpec_frameX16 stdinReadPoolInitSpec_frameX30
   HashbrownTableAlloc)


/-! ## 3. `U64Map` Spatial Representation (`U64MapOwn`) -/

/-- 32-byte stack/memory header of `hashbrown::HashMap<u64, u64, FxBuildHasher>`:
    `+0x00`: `ctrl`, `+0x08`: `bucketMask`, `+0x10`: `growthLeft`, `+0x18`: `items`. -/
structure RawMapHdr where
  ctrl : BitVec 64
  bucketMask : BitVec 64
  growthLeft : BitVec 64
  items : BitVec 64
  deriving DecidableEq, Repr

/-- Ownership of the 32-byte `U64Map` header at `mapPtr` as 4 contiguous `u64` words. -/
def rawMapHdrOwn (mapPtr : BitVec 64) (dq : Dfrac) (h : RawMapHdr) : SepProp :=
  ptsToU64 mapPtr dq h.ctrl ∗
  ptsToU64 (mapPtr + 8#64) dq h.bucketMask ∗
  ptsToU64 (mapPtr + 16#64) dq h.growthLeft ∗
  ptsToU64 (mapPtr + 24#64) dq h.items

/-- Address `ctrl - 16 * (idx + 1)` of `(u64, u64)` bucket slot `idx` (`0 ≤ idx < buckets`). -/
def bucketSlotAddr (ctrl : BitVec 64) (idx : Nat) : BitVec 64 :=
  ctrl - BitVec.ofNat 64 (16 * (idx + 1))

/-- Ownership of a single 16-byte `(u64, u64)` bucket slot at `addr`:
    initialized `(k, v)` when `.full k v`, or `ptsToUninit addr 16` when `.empty` / `.deleted`. -/
def BucketSlotOwn (addr : BitVec 64) : Pure.BucketEntry → SepProp
  | .full k v => ptsTo addr .full (leBytes64 k ++ leBytes64 v)
  | .empty => ptsToUninit addr 16
  | .deleted => ptsToUninit addr 16

theorem bucketSlotOwn_to_uninit (addr : BitVec 64) (e : Pure.BucketEntry) :
    BucketSlotOwn addr e ⊢ |==> ptsToUninit addr 16 := by
  cases e with
  | empty => exact bupd_intro _
  | deleted => exact bupd_intro _
  | full k v =>
    dsimp only [BucketSlotOwn]
    have hlen : (leBytes64 k ++ leBytes64 v).length = 16 := by
      simp [List.length_append]
    rw [← hlen]
    exact ptsTo_uninit_of_full addr (leBytes64 k ++ leBytes64 v)

/-- Ownership of the first `n` bucket slots `0 .. n - 1` (`[ctrl - 16*n, ctrl)`). -/
def TableBucketsPrefixOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    TableBucketsPrefixOwn ctrl entries n ∗
    BucketSlotOwn (bucketSlotAddr ctrl n) (entries[n]?.getD .empty)

/-- Ownership of all `entries.length` bucket slots `[ctrl - 16 * buckets, ctrl)`. -/
def TableBucketsOwn (ctrl : BitVec 64) (entries : List Pure.BucketEntry) : SepProp :=
  TableBucketsPrefixOwn ctrl entries entries.length

/-- Live physical-pool charge in `HashbrownTableAlloc.Pool` for `entries`:
    `0` when unallocated (`entries = []`), or `tableAllocCost (17 * buckets + 8)` when allocated. -/
def liveTableCost (entries : List Pure.BucketEntry) : Nat :=
  if entries.isEmpty then 0 else Pure.tableAllocCost (Pure.tableAllocBytes entries.length)

/-- Live backing-table count in `HashbrownTableAlloc.Pool` for `entries`:
    `0` when unallocated (`entries = []`), or `1` when allocated (`entries ≠ []`). -/
def liveTableCount (entries : List Pure.BucketEntry) : Nat :=
  if entries.isEmpty then 0 else 1

@[simp] theorem liveTableCount_nil : liveTableCount [] = 0 := rfl

theorem liveTableCount_of_length_eq {e1 e2 : List Pure.BucketEntry} (h : e1.length = e2.length) :
    liveTableCount e1 = liveTableCount e2 := by
  unfold liveTableCount
  cases e1 <;> cases e2 <;> simp_all

/-- Backing heap ownership & pointer geometry for `entries` matching header `h`:
    - Unallocated (`entries = []`): `bucketMask = 0`, `growthLeft = 0`, `items = 0`, and `ctrl`
      points to a persistent 8-byte `0xff` static empty control group (`ctrl.toNat + 8 ≤ 2^64`).
    - Allocated (`entries.length = buckets = 2^k ≥ 4`): `allocBase = ctrl - 16 * buckets` is
      non-null, 16-byte aligned, within `USER_VA_LIMIT`, backed by `block allocBase (17*buckets+8)`,
      `TableBucketsOwn ctrl entries`, and `[ctrl, ctrl + buckets + 8)` holding
      `mirrorCtrlBytes buckets (entries.map BucketEntry.ctrlByte)`. -/
def TableBackingOwn (block : BitVec 64 → Nat → SepProp) (h : RawMapHdr)
    (entries : List Pure.BucketEntry) : SepProp :=
  if entries.isEmpty then
    ⌜entries = [] ∧
      h.bucketMask = 0#64 ∧
      h.growthLeft = 0#64 ∧
      h.items = 0#64 ∧
      h.ctrl ≠ 0#64 ∧
      h.ctrl.toNat % 8 = 0 ∧
      h.ctrl.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo h.ctrl .discarded (List.replicate 8 Pure.TAG_EMPTY)
  else
    let buckets := entries.length
    let allocBase := h.ctrl - BitVec.ofNat 64 (16 * buckets)
    let req := Pure.tableAllocBytes buckets
    ⌜h.bucketMask = BitVec.ofNat 64 (buckets - 1) ∧
      h.growthLeft = BitVec.ofNat 64 (h.growthLeft.toNat) ∧
      h.items = BitVec.ofNat 64 (h.items.toNat) ∧
      allocBase ≠ 0#64 ∧
      allocBase.toNat % 16 = 0 ∧
      h.ctrl.toNat = allocBase.toNat + 16 * buckets ∧
      allocBase.toNat + req ≤ USER_VA_LIMIT ∧
      allocBase.toNat + req ≤ 2 ^ 64⌝ ∗
    block allocBase req ∗
    TableBucketsOwn h.ctrl entries ∗
    ptsTo h.ctrl .full (Pure.mirrorCtrlBytes buckets (entries.map Pure.BucketEntry.ctrlByte))

/-- Complete representation predicate for a valid `U64Map` at `mapPtr` refining logical bucket list
    `entries` and association list `m` (`CliMap`). -/
def U64MapOwn (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List Pure.BucketEntry) (m : CliMap) : SepProp :=
  ∃ₛ h : RawMapHdr,
    ⌜mapPtr ≠ 0#64 ∧
      mapPtr.toNat % 8 = 0 ∧
      mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
      Pure.SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
      Pure.RefinesAssocMap entries m⌝ ∗
    rawMapHdrOwn mapPtr .full h ∗
    TableBackingOwn block h entries

/-! ## 4. Static Placement Invariant (`HashbrownAppPlacement`) -/

/-- Static symbol-to-atom, non-null global, and direct-branch (`veneerAt = none`) conditions for
    `hashbrown_verified`, `hashbrown_cli_alloc_shim`, `hashbrown_cli_bin`, and `std_stderr`.
    Every field defaults to `by decide` so `Link.lean` discharges `{}` in 1 line. -/
structure HashbrownAppPlacement (pl : LinkPlacement) : Prop where
  sym_hb_new : pl.symAddr "hashbrown_new" = pl.atomAddr hbNewAtom.id := by decide
  sym_hb_with_cap : pl.symAddr "hashbrown_with_capacity" = pl.atomAddr hbWithCapacityAtom.id := by decide
  sym_hb_insert : pl.symAddr "hashbrown_insert" = pl.atomAddr hbInsertAtom.id := by decide
  sym_hb_get : pl.symAddr "hashbrown_get" = pl.atomAddr hbGetAtom.id := by decide
  sym_hb_contains : pl.symAddr "hashbrown_contains_key" = pl.atomAddr hbContainsKeyAtom.id := by decide
  sym_hb_remove : pl.symAddr "hashbrown_remove" = pl.atomAddr hbRemoveAtom.id := by decide
  sym_hb_len : pl.symAddr "hashbrown_len" = pl.atomAddr hbLenAtom.id := by decide
  sym_hb_is_empty : pl.symAddr "hashbrown_is_empty" = pl.atomAddr hbIsEmptyAtom.id := by decide
  sym_hb_clear : pl.symAddr "hashbrown_clear" = pl.atomAddr hbClearAtom.id := by decide
  sym_hb_drop : pl.symAddr "hashbrown_drop" = pl.atomAddr hbDropAtom.id := by decide
  sym_reserve_rehash : pl.symAddr reserveRehashSym = pl.atomAddr reserveRehashAtom.id := by decide
  sym_rust_alloc : pl.symAddr rustAllocSym = pl.atomAddr rustAllocShimAtom.id := by decide
  sym_rust_dealloc : pl.symAddr rustDeallocSym = pl.atomAddr rustDeallocShimAtom.id := by decide
  sym_rust_realloc : pl.symAddr rustReallocSym = pl.atomAddr rustReallocShimAtom.id := by decide
  sym_rust_alloc_zeroed :
    pl.symAddr rustAllocZeroedSym = pl.atomAddr rustAllocZeroedShimAtom.id := by decide
  sym_rust_no_alloc_shim :
    pl.symAddr rustNoAllocShimSym = pl.atomAddr rustNoAllocShimAtom.id := by decide
  sym_bytes_eq : pl.symAddr bytesEqSym = pl.atomAddr bytesEqAtom.id := by decide
  sym_strip_prefix : pl.symAddr stripPrefixSym = pl.atomAddr stripPrefixAtom.id := by decide
  sym_split_once_space : pl.symAddr splitOnceSpaceSym = pl.atomAddr splitOnceSpaceAtom.id := by decide
  sym_parse_decimal_u64 : pl.symAddr parseDecimalU64Sym = pl.atomAddr parseDecimalU64Atom.id := by decide
  sym_parse_command : pl.symAddr parseCommandSym = pl.atomAddr parseCommandAtom.id := by decide
  sym_print_u64 : pl.symAddr printU64Sym = pl.atomAddr printU64Atom.id := by decide
  sym_print_bool : pl.symAddr printBoolSym = pl.atomAddr printBoolAtom.id := by decide
  sym_rust_main : pl.symAddr rustMainSym = pl.atomAddr rustMainAtom.id := by decide
  sym_main : pl.symAddr "main" = pl.atomAddr mainAtom.id := by decide
  sym_stderr_write_all : pl.symAddr stderrWriteAllSym = pl.atomAddr stderrWriteAllAtom.id := by decide
  empty_ctrl_nonnull : pl.atomAddr hbEmptyCtrlDataAtom.id ≠ 0#64 := by decide
  empty_ctrl_align : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat % 8 = 0 := by decide
  empty_ctrl_bound : (pl.atomAddr hbEmptyCtrlDataAtom.id).toNat + 8 ≤ 2 ^ 64 := by decide
  new_tmpl_align : (pl.atomAddr hbNewTemplateDataAtom.id).toNat % 8 = 0 := by decide
  new_tmpl_bound : (pl.atomAddr hbNewTemplateDataAtom.id).toNat + 32 ≤ 2 ^ 64 := by decide
  stdin_nonnull : stdinInstanceAddr pl ≠ 0#64 := by decide
  stdout_nonnull : stdoutGlobalAddr pl ≠ 0#64 := by decide
  stderr_nonnull : pl.atomAddr stderrInstanceDataAtom.id ≠ 0#64 := by decide
  -- Direct-call / tail-call non-veneer conditions
  ven_rust_alloc : pl.veneerAt rustAllocShimAtom.id 0x0 = none := by decide
  ven_rust_dealloc : pl.veneerAt rustDeallocShimAtom.id 0x0 = none := by decide
  ven_rust_realloc : pl.veneerAt rustReallocShimAtom.id 0x0 = none := by decide
  ven_hb_drop : pl.veneerAt hbDropAtom.id 0x24 = none := by decide
  ven_hb_clear_memset : pl.veneerAt hbClearAtom.id 0x2c = none := by decide
  ven_hb_insert_rehash : pl.veneerAt hbInsertAtom.id 0x150 = none := by decide
  ven_hb_with_cap_shim : pl.veneerAt hbWithCapacityAtom.id 0xb8 = none := by decide
  ven_hb_with_cap_alloc : pl.veneerAt hbWithCapacityAtom.id 0xc4 = none := by decide
  ven_hb_with_cap_memset : pl.veneerAt hbWithCapacityAtom.id 0xf4 = none := by decide
  ven_rehash_shim : pl.veneerAt reserveRehashAtom.id 0x29c = none := by decide
  ven_rehash_alloc : pl.veneerAt reserveRehashAtom.id 0x2a8 = none := by decide
  ven_rehash_memset : pl.veneerAt reserveRehashAtom.id 0x2d8 = none := by decide
  ven_rehash_dealloc : pl.veneerAt reserveRehashAtom.id 0x420 = none := by decide
  ven_rehash_memmove : pl.veneerAt reserveRehashAtom.id 0x464 = none := by decide
  ven_closure_bt : pl.veneerAt langStartClosureAtom.id 0xc = none := by decide
  ven_vtable_bt : pl.veneerAt langStartVtableShimAtom.id 0xc = none := by decide
  ven_print_u64 : pl.veneerAt printU64Atom.id 0x2c = none := by decide
  ven_print_bool_t : pl.veneerAt printBoolAtom.id 0x10 = none := by decide
  ven_print_bool_f : pl.veneerAt printBoolAtom.id 0x20 = none := by decide

end CaseStudies.Hashbrown

end
