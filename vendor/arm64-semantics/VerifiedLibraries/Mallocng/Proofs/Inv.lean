/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Generated.MallocngAtoms
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass
public import VerifiedLibraries.Mallocng.Proofs.Pure.Enframe
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.Mallocng.Proofs.Deps

/-!
# Concrete Spatial Representation & Invariants (`VerifiedLibraries.Mallocng.Proofs.Inv`)

Defines:
1. `MallocngPlacement pl` + `MallocngCodeRodataCtx` (`[SepPersistent ...]`),
2. Concrete spatial layout predicates for `__malloc_context` (`928` B), `meta_area` pages,
   `free_meta_head` rings, `struct meta` (`40` B), `struct group` headers/tails, and per-slot
   intervals `[slot - 4, slot + stride - 4)` (`slotSep`),
3. `MallocngHeap γ pl physAvail slotsAvail` and `MallocngBlock γ ptr reqSize` (keeping caller
   payload `[ptr, ptr + reqSize)` completely separate from `MallocngHeap`),
4. `heap_init` formation theorem (`|==>` allocating ghost `γ` from zero-initialized `.bss` globals),
   `MallocngHeap_mono`, and non-vacuity witnesses (`lean-sig inv-audit`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Separating Conjunction Over Lists & `.rodata` Table Byte Equalities -/

/-- Separating conjunction over a list of elements (`sepList f [] = emp`). -/
def sepList {α : Type} (f : α → SepProp) : List α → SepProp
  | [] => emp
  | x :: xs => f x ∗ sepList f xs

@[simp] theorem sepList_nil {α : Type} (f : α → SepProp) : sepList f [] = emp := rfl
@[simp] theorem sepList_cons {α : Type} (f : α → SepProp) (x : α) (xs : List α) :
    sepList f (x :: xs) = (f x ∗ sepList f xs) := rfl

theorem sepList_append {α : Type} (f : α → SepProp) (xs ys : List α) :
    sepList f (xs ++ ys) = (sepList f xs ∗ sepList f ys) := by
  induction xs with
  | nil => simp [emp_sepConj]
  | cons x xs ih => simp [ih, sepConj_assoc]

theorem sepList_extract {α : Type} (f : α → SepProp) (xs : List α) (i : Nat) (hi : i < xs.length) :
    sepList f xs = (f (xs[i]'hi) ∗ sepList f (xs.take i ++ xs.drop (i + 1))) := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [sepList_cons, List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons,
        List.cons_append]
      rw [ih i hi']
      ac_rfl

theorem sepList_set {α : Type} (f : α → SepProp) (xs : List α) (i : Nat) (hi : i < xs.length)
    (v : α) :
    (f v ∗ sepList f (xs.take i ++ xs.drop (i + 1))) = sepList f (xs.set i v) := by
  induction xs generalizing i with
  | nil => nomatch hi
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append, sepList_cons,
        List.set_cons_succ]
      rw [← ih i hi']
      ac_rfl

theorem malloc_size_classesAtom_bytes_eq :
    malloc_size_classesAtom.bytes = Pure.sizeClassBytes := by decide

theorem debruijn32_4681Atom_bytes_eq :
    debruijn32_4681Atom.bytes = Pure.debruijn32Bytes := by decide

theorem debruijn32_5048Atom_bytes_eq :
    debruijn32_5048Atom.bytes = Pure.debruijn32Bytes := by decide

theorem med_cnt_tabAtom_bytes_eq :
    med_cnt_tabAtom.bytes = Pure.medCntTabBytes := by decide

theorem small_cnt_tabAtom_bytes_eq :
    small_cnt_tabAtom.bytes = Pure.smallCntTabBytes := by decide

/-! ## 2. Static Link Placement (`MallocngPlacement`) & Persistent `MallocngCodeRodataCtx` -/

/-- Static link-placement hypotheses for the 9 reachable `mallocng` code atoms, 5 `.rodata` tables,
    3 `.bss` globals, `__libc`, and musl internal symbol aliases (`__mmap`, `___errno_location`,
    `__mremap`). -/
structure MallocngPlacement (pl : LinkPlacement) : Prop where
  sym_malloc : pl.symAddr "malloc" = pl.atomAddr mallocAtom.id
  sym_libc_malloc_impl :
    pl.symAddr "__libc_malloc_impl" = pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id
  ndef_libc_malloc_impl : pl.undefWeak "__libc_malloc_impl" = false
  sym_alloc_meta : pl.symAddr "__malloc_alloc_meta" = pl.atomAddr malloc_alloc_metaAtom.id
  sym_alloc_slot : pl.symAddr "alloc_slot" = pl.atomAddr alloc_slotAtom.id
  sym_realloc : pl.symAddr "realloc" = pl.atomAddr reallocAtom.id
  sym_libc_realloc : pl.symAddr "__libc_realloc" = pl.atomAddr libc_reallocAtom.id
  sym_free : pl.symAddr "free" = pl.atomAddr freeAtom.id
  sym_libc_free : pl.symAddr "__libc_free" = pl.atomAddr libc_freeAtom.id
  sym_nontrivial_free : pl.symAddr "nontrivial_free" = pl.atomAddr nontrivial_freeAtom.id
  sym_size_classes : pl.symAddr "__malloc_size_classes" = pl.atomAddr malloc_size_classesAtom.id
  sym_malloc_context : pl.symAddr "__malloc_context" = pl.atomAddr malloc_contextAtom.id
  sym_malloc_lock : pl.symAddr "__malloc_lock" = pl.atomAddr malloc_lockAtom.id
  sym_malloc_replaced : pl.symAddr "__malloc_replaced" = pl.atomAddr malloc_replacedAtom.id
  sym_mmap_alias : pl.symAddr "__mmap" = pl.symAddr "mmap"
  sym_errno_alias : pl.symAddr "___errno_location" = pl.symAddr "__errno_location"
  sym_mremap_alias : pl.symAddr "__mremap" = pl.symAddr "mremap"
  ctx_align : (pl.atomAddr malloc_contextAtom.id).toNat % 8 = 0
  ctx_bound : (pl.atomAddr malloc_contextAtom.id).toNat + 928 ≤ USER_VA_LIMIT
  lock_align : (pl.atomAddr malloc_lockAtom.id).toNat % 4 = 0
  lock_bound : (pl.atomAddr malloc_lockAtom.id).toNat + 4 ≤ USER_VA_LIMIT
  replaced_align : (pl.atomAddr malloc_replacedAtom.id).toNat % 4 = 0
  replaced_bound : (pl.atomAddr malloc_replacedAtom.id).toNat + 4 ≤ USER_VA_LIMIT
  libc_align : (pl.symAddr "__libc").toNat % 8 = 0
  libc_bound : (pl.symAddr "__libc").toNat + 0x38 ≤ USER_VA_LIMIT
  ven_malloc : pl.veneerAt mallocAtom.id 0x0 = none
  ven_free : pl.veneerAt freeAtom.id 0x0 = none
  ven_realloc : pl.veneerAt reallocAtom.id 0x0 = none
  ven_am_memcpy : pl.veneerAt malloc_alloc_metaAtom.id 0xa0 = none
  ven_am_mmap1 : pl.veneerAt malloc_alloc_metaAtom.id 0x16c = none
  ven_am_mmap2 : pl.veneerAt malloc_alloc_metaAtom.id 0x1f8 = none
  ven_am_mprotect : pl.veneerAt malloc_alloc_metaAtom.id 0x230 = none
  ven_am_errno : pl.veneerAt malloc_alloc_metaAtom.id 0x238 = none
  ven_as_am : pl.veneerAt alloc_slotAtom.id 0x294 = none
  ven_as_mmap : pl.veneerAt alloc_slotAtom.id 0x454 = none
  ven_mi_unlock1 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x1a0 = none
  ven_mi_errno : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x1c8 = none
  ven_mi_mmap : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x1fc = none
  ven_mi_am : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x240 = none
  ven_mi_lock1 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x290 = none
  ven_mi_unlock2 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2c0 = none
  ven_mi_munmap : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2cc = none
  ven_mi_lock2 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2ec = none
  ven_mi_as : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x2fc = none
  ven_mi_unlock3 : pl.veneerAt mallocng_malloc_libc_malloc_implAtom.id 0x324 = none
  ven_lf_nf : pl.veneerAt libc_freeAtom.id 0x2c0 = none
  ven_lf_unlock : pl.veneerAt libc_freeAtom.id 0x2d0 = none
  ven_lf_errno : pl.veneerAt libc_freeAtom.id 0x2d8 = none
  ven_lf_munmap : pl.veneerAt libc_freeAtom.id 0x2ec = none
  ven_lf_lock : pl.veneerAt libc_freeAtom.id 0x2fc = none
  ven_lr_mi1 : pl.veneerAt libc_reallocAtom.id 0x68 = none
  ven_lr_mi2 : pl.veneerAt libc_reallocAtom.id 0x264 = none
  ven_lr_memcpy : pl.veneerAt libc_reallocAtom.id 0x280 = none
  ven_lr_lf : pl.veneerAt libc_reallocAtom.id 0x288 = none
  ven_lr_errno : pl.veneerAt libc_reallocAtom.id 0x2b8 = none
  ven_lr_mremap : pl.veneerAt libc_reallocAtom.id 0x3dc = none

/-- Persistent code + `.rodata` + `__libc`/`auxv` + `deps.Ctx` context for `VerifiedLibraries.Mallocng`. -/
def MallocngCodeRodataCtx (pl : LinkPlacement) (depsCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) : SepProp :=
  CodeAtomLoaded mallocAtom pl ∗
  CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl ∗
  CodeAtomLoaded alloc_slotAtom pl ∗
  CodeAtomLoaded malloc_alloc_metaAtom pl ∗
  CodeAtomLoaded reallocAtom pl ∗
  CodeAtomLoaded libc_reallocAtom pl ∗
  CodeAtomLoaded freeAtom pl ∗
  CodeAtomLoaded libc_freeAtom pl ∗
  CodeAtomLoaded nontrivial_freeAtom pl ∗
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_4681Atom pl ∗
  RODataAtomLoaded debruijn32_5048Atom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl ∗
  MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
  depsCtx

instance instSepPersistentMallocngCodeRodataCtx
    (pl : LinkPlacement) (depsCtx : SepProp) [SepPersistent depsCtx]
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) :
    SepPersistent (MallocngCodeRodataCtx pl depsCtx auxvPtr pairs randPtr rand16 secureByte) := by
  unfold MallocngCodeRodataCtx
  infer_instance

/-- Persistent non-`realloc` code + `.rodata` + `__libc`/`auxv` + `depsCtx` context for
    `VerifiedLibraries.Mallocng`. -/
def MallocngCoreCodeRodataCtx (pl : LinkPlacement) (depsCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) : SepProp :=
  CodeAtomLoaded mallocAtom pl ∗
  CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl ∗
  CodeAtomLoaded alloc_slotAtom pl ∗
  CodeAtomLoaded malloc_alloc_metaAtom pl ∗
  CodeAtomLoaded freeAtom pl ∗
  CodeAtomLoaded libc_freeAtom pl ∗
  CodeAtomLoaded nontrivial_freeAtom pl ∗
  RODataAtomLoaded malloc_size_classesAtom pl ∗
  RODataAtomLoaded debruijn32_4681Atom pl ∗
  RODataAtomLoaded med_cnt_tabAtom pl ∗
  RODataAtomLoaded small_cnt_tabAtom pl ∗
  MallocngLibcAuxvCtx (pl.symAddr "__libc") auxvPtr pairs randPtr rand16 secureByte ∗
  depsCtx

instance instSepPersistentMallocngCoreCodeRodataCtx
    (pl : LinkPlacement) (depsCtx : SepProp) [SepPersistent depsCtx]
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) :
    SepPersistent (MallocngCoreCodeRodataCtx pl depsCtx auxvPtr pairs randPtr rand16 secureByte) := by
  unfold MallocngCoreCodeRodataCtx
  infer_instance

theorem MallocngCodeRodataCtx_to_core
    (pl : LinkPlacement) (depsCtx : SepProp)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) :
    MallocngCodeRodataCtx pl depsCtx auxvPtr pairs randPtr rand16 secureByte ⊢
      MallocngCoreCodeRodataCtx pl depsCtx auxvPtr pairs randPtr rand16 secureByte := by
  unfold MallocngCodeRodataCtx MallocngCoreCodeRodataCtx
  sep_cancel

/-! ## 3. Spatial Serialization of `__malloc_context`, `meta_area`s, `meta`s, and `group`s -/

/-- Head `metaAddr` of `st.activeRings[sc]` (`0#64` if empty). -/
def activeHeadMetaAddr (st : Pure.MallocngState) (sc : Nat) : BitVec 64 :=
  match (st.activeRings.getD sc []).head? with
  | none => 0#64
  | some gid =>
      match st.groups.find? (fun g => g.groupId == gid) with
      | some g => g.metaAddr
      | none => 0#64

/-- Decomposed field-level spatial ownership of `struct malloc_context` (`__malloc_context`,
    `928` bytes at `ctxAddr`), allowing `sym_step` and `sym_stxr` to access individual scalar
    fields and `active[sc]` / `usage_by_class[sc]` / `unmap_seq[sc]` / `bounces[sc]` entries
    directly without manual byte-list slicing! -/
def mallocCtxSep (ctxAddr : BitVec 64) (st : Pure.MallocngState) : SepProp :=
  ptsToU64 ctxAddr .full st.secret ∗
  ptsToU32 (ctxAddr + 0x08#64) .full (BitVec.ofNat 32 st.initDone) ∗
  ptsToU32 (ctxAddr + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗
  ptsToU64 (ctxAddr + 0x10#64) .full (st.freeMetaRing.headD 0#64) ∗
  ptsTo (ctxAddr + 0x18#64) .full
    (leBytes64 st.availMeta ++ leBytes64 (BitVec.ofNat 64 st.availMetaCount)) ∗
  ptsTo (ctxAddr + 0x28#64) .full
    (leBytes64 (BitVec.ofNat 64 st.availMetaAreas) ++ leBytes64 (BitVec.ofNat 64 st.metaAllocShift)) ∗
  ptsToU64 (ctxAddr + 0x38#64) .full st.metaAreaHead ∗
  ptsToU64 (ctxAddr + 0x40#64) .full st.metaAreaTail ∗
  ptsToU64 (ctxAddr + 0x48#64) .full st.availMetaAreaBrk ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
    (activeHeadMetaAddr st sc)) (List.range 48) ∗
  sepList (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
    (st.usageByClass.getD sc 0#64)) (List.range 48) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
    [st.unmapSeq.getD i 0#8]) (List.range 32) ∗
  sepList (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
    [st.bounces.getD i 0#8]) (List.range 32) ∗
  ptsTo (ctxAddr + 0x390#64) .full [st.seq] ∗
  ptsTo (ctxAddr + 0x391#64) .full (List.replicate 7 0#8) ∗
  ptsToU64 (ctxAddr + 0x398#64) .full st.ctxBrk

private theorem rep_append {α : Type} (m n : Nat) (x : α) :
    List.replicate m x ++ List.replicate n x = List.replicate (m + n) x := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih, Nat.succ_add]

private theorem ptsTo_rep_split (base : BitVec 64) (off m n : Nat) (h : m + n ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate (m + n) 0#8) =
      (ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate m 0#8) ∗
       ptsTo (base + BitVec.ofNat 64 (off + m)) .full (List.replicate n 0#8)) := by
  rw [← rep_append m n 0#8, ptsTo_append (by simp [h])]
  have hadj : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 (List.replicate m 0#8).length =
      base + BitVec.ofNat 64 (off + m) := by
    simp [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hadj]

private theorem getD_replicate {α : Type} (n i : Nat) (x : α) :
    (List.replicate n x).getD i x = x := by
  by_cases h : i < n <;> simp [List.getD, h]

private theorem ptsTo_rep_u64_range (base : BitVec 64) (off n : Nat) (h : 8 * n ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate (8 * n) 0#8) =
      sepList (fun i => ptsToU64 (base + BitVec.ofNat 64 (off + 8 * i)) .full 0#64)
        (List.range n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : 8 * (n + 1) = 8 * n + 8 := by omega
    rw [hmul, ptsTo_rep_split base off (8 * n) 8 (by omega), ih (by omega),
      List.range_succ, sepList_append]
    dsimp only [sepList]
    have h8 : List.replicate 8 0#8 = leBytes64 0#64 := by decide
    rw [h8, sepConj_emp]
    rfl

private theorem ptsTo_rep_u8_range (base : BitVec 64) (off n : Nat) (h : n ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 off) .full (List.replicate n 0#8) =
      sepList (fun i => ptsTo (base + BitVec.ofNat 64 (off + i)) .full [0#8])
        (List.range n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ptsTo_rep_split base off n 1 (by omega), ih (by omega),
      List.range_succ, sepList_append]
    dsimp only [sepList, List.replicate]
    rw [sepConj_emp]

theorem mallocCtxSep_empty (ctxAddr brk0 : BitVec 64) :
    ptsTo ctxAddr .full (List.replicate 928 0#8) =
      mallocCtxSep ctxAddr (Pure.MallocngState.empty brk0) := by
  have h0 : ctxAddr = ctxAddr + BitVec.ofNat 64 0 := (BitVec.add_zero ctxAddr).symm
  conv => lhs; rw [h0]
  rw [show (928 : Nat) = 8 + 920 from rfl, ptsTo_rep_split ctxAddr 0 8 920 (by decide)]
  rw [show (920 : Nat) = 4 + 916 from rfl, ptsTo_rep_split ctxAddr 8 4 916 (by decide)]
  rw [show (916 : Nat) = 4 + 912 from rfl, ptsTo_rep_split ctxAddr 12 4 912 (by decide)]
  rw [show (912 : Nat) = 8 + 904 from rfl, ptsTo_rep_split ctxAddr 16 8 904 (by decide)]
  rw [show (904 : Nat) = 16 + 888 from rfl, ptsTo_rep_split ctxAddr 24 16 888 (by decide)]
  rw [show (888 : Nat) = 16 + 872 from rfl, ptsTo_rep_split ctxAddr 40 16 872 (by decide)]
  rw [show (872 : Nat) = 8 + 864 from rfl, ptsTo_rep_split ctxAddr 56 8 864 (by decide)]
  rw [show (864 : Nat) = 8 + 856 from rfl, ptsTo_rep_split ctxAddr 64 8 856 (by decide)]
  rw [show (856 : Nat) = 8 + 848 from rfl, ptsTo_rep_split ctxAddr 72 8 848 (by decide)]
  rw [show (848 : Nat) = (8 * 48) + 464 from rfl, ptsTo_rep_split ctxAddr 80 (8 * 48) 464 (by decide)]
  rw [show (464 : Nat) = (8 * 48) + 80 from rfl, ptsTo_rep_split ctxAddr 464 (8 * 48) 80 (by decide)]
  rw [show (80 : Nat) = 32 + 48 from rfl, ptsTo_rep_split ctxAddr 848 32 48 (by decide)]
  rw [show (48 : Nat) = 32 + 16 from rfl, ptsTo_rep_split ctxAddr 880 32 16 (by decide)]
  rw [show (16 : Nat) = 1 + 15 from rfl, ptsTo_rep_split ctxAddr 912 1 15 (by decide)]
  rw [show (15 : Nat) = 7 + 8 from rfl, ptsTo_rep_split ctxAddr 913 7 8 (by decide)]
  rw [ptsTo_rep_u64_range ctxAddr 80 48 (by decide)]
  rw [ptsTo_rep_u64_range ctxAddr 464 48 (by decide)]
  rw [ptsTo_rep_u8_range ctxAddr 848 32 (by decide)]
  rw [ptsTo_rep_u8_range ctxAddr 880 32 (by decide)]
  have h8 : List.replicate 8 0#8 = leBytes64 0#64 := by decide
  have h4 : List.replicate 4 0#8 = leBytes32 0#32 := by decide
  have h16 : List.replicate 16 0#8 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  have h1 : List.replicate 1 0#8 = [0#8] := rfl
  have hact : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x50 + 8 * sc)) .full
      (activeHeadMetaAddr (Pure.MallocngState.empty brk0) sc)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (80 + 8 * sc)) .full 0#64) := by
    funext sc
    have hv : activeHeadMetaAddr (Pure.MallocngState.empty brk0) sc = 0#64 := by
      change (match ((List.replicate 48 ([] : List Nat)).getD sc []).head? with
        | none => 0#64 | some _ => 0#64) = 0#64
      rw [getD_replicate]
      rfl
    rw [hv]
  have husg : (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (0x1d0 + 8 * sc)) .full
      ((Pure.MallocngState.empty brk0).usageByClass.getD sc 0#64)) =
      (fun sc => ptsToU64 (ctxAddr + BitVec.ofNat 64 (464 + 8 * sc)) .full 0#64) := by
    funext sc
    rw [show (Pure.MallocngState.empty brk0).usageByClass = List.replicate 48 0#64 from rfl,
      getD_replicate]
  have hunm : (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x350 + i)) .full
      [(Pure.MallocngState.empty brk0).unmapSeq.getD i 0#8]) =
      (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (848 + i)) .full [0#8]) := by
    funext i
    rw [show (Pure.MallocngState.empty brk0).unmapSeq = List.replicate 32 0#8 from rfl,
      getD_replicate]
  have hbnc : (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (0x370 + i)) .full
      [(Pure.MallocngState.empty brk0).bounces.getD i 0#8]) =
      (fun i => ptsTo (ctxAddr + BitVec.ofNat 64 (880 + i)) .full [0#8]) := by
    funext i
    rw [show (Pure.MallocngState.empty brk0).bounces = List.replicate 32 0#8 from rfl,
      getD_replicate]
  unfold mallocCtxSep
  rw [hact, husg, hunm, hbnc]
  dsimp only [Pure.MallocngState.empty, List.headD]
  have hb0 : BitVec.ofNat 32 0 = 0#32 := rfl
  have hb64 : BitVec.ofNat 64 0 = 0#64 := rfl
  have hc0 : ctxAddr + BitVec.ofNat 64 0 = ctxAddr := BitVec.add_zero ctxAddr
  rw [hb0, hb64, hc0, h8, h4, h16, h1]
  rfl

/-- Decode `MetaAreaDesc.vgTag` into its `VaGranularity`. -/
def metaAreaVg : Nat → VaGranularity
  | 1 => .gib2
  | 2 => .mib256
  | 3 => .mib64
  | 4 => .mib512
  | 5 => .gib1
  | _ => .gib64

/-- Encode `vg : VaGranularity` for `MetaAreaDesc.vgTag`. -/
def vgToTag : VaGranularity → Nat
  | .gib64  => 0
  | .gib2   => 1
  | .mib256 => 2
  | .mib64  => 3
  | .mib512 => 4
  | .gib1   => 5

@[simp] theorem metaAreaVg_vgToTag (vg : VaGranularity) :
    metaAreaVg (vgToTag vg) = vg := by
  cases vg <;> rfl

/-- Spatial ownership of a `meta_area` page's header, uncarved `avail_meta` tail, 32-byte tail,
    and parked `vaSlotsAt` token when unsealed from `avail_meta_areas`. -/
def metaAreaSep (secret : BitVec 64) (ma : Pure.MetaAreaDesc) : SepProp :=
  ptsToU64 ma.base .full secret ∗
  (if ma.next == 0#64 then ptsToUninit (ma.base + 8#64) 8
   else ptsToU64 (ma.base + 8#64) .full ma.next) ∗
  ptsToU32 (ma.base + 16#64) .full 101#32 ∗
  ptsToUninit (ma.base + 20#64) 4 ∗
  ptsToUninit (ma.base + BitVec.ofNat 64 (24 + 40 * ma.carvedSlots))
    (40 * (Pure.META_AREA_NSLOTS - ma.carvedSlots)) ∗
  ptsToUninit (ma.base + 4064#64) 32 ∗
  (if ma.fromMmap then vaSlotsAt (metaAreaVg ma.vgTag) 2 else emp)

/-- Spatial ownership of a free `40`-byte `struct meta` node at index `i` in `freeMetaRing`. -/
def freeMetaNodeSep (ring : List (BitVec 64)) (pair : BitVec 64 × Nat) : SepProp :=
  let (m, i) := pair
  ptsToU64 m .full (Pure.ringPrev ring i) ∗
  ptsToU64 (m + 8#64) .full (Pure.ringNext ring i) ∗
  ptsToUninit (m + 16#64) 24

/-- Spatial ownership of the IB prefix `[slot - 4, slot + 16 * offUnits)` of an active `userAlloc`
    slot. Note its first byte `[slot - 4]` is always `0#8`! -/
def activeSlotPrefixSep (slot : BitVec 64) (idx remSlack baseOffUnits offUnits : Nat) : SepProp :=
  let p := slot + BitVec.ofNat 64 (16 * offUnits)
  let offset16 := baseOffUnits + offUnits
  if offUnits == 0 then
    ptsTo (slot - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16)
  else
    ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 offUnits)) ∗
    ptsToUninit slot (16 * offUnits - 4) ∗
    ptsTo (p - 4#64) .full (Pure.ibHeaderBytes idx remSlack offset16)

/-- Spatial ownership of the IB prefix `[slot - 4, slot + 16 * offUnits)` of an active `nestedGroup`
    slot (`p[-3] = (idx & 31) | (6 << 5) = (idx & 31) | 0xc0`, written at `alloc_slot+0x898`). -/
def nestedSlotPrefixSep (slot : BitVec 64) (idx baseOffUnits offUnits : Nat) : SepProp :=
  let p := slot + BitVec.ofNat 64 (16 * offUnits)
  let offset16 := baseOffUnits + offUnits
  let nestedHdr :=
    [0#8, (BitVec.ofNat 8 (idx % 32)) ||| 0xc0#8] ++ leBytes16 (BitVec.ofNat 16 offset16)
  if offUnits == 0 then
    ptsTo (slot - 4#64) .full nestedHdr
  else
    ptsTo (slot - 4#64) .full ([0#8, 0xe0#8] ++ leBytes16 (BitVec.ofNat 16 offUnits)) ∗
    ptsToUninit slot (16 * offUnits - 4) ∗
    ptsTo (p - 4#64) .full nestedHdr

/-- Spatial ownership of the IB suffix `[p + reqSize, slotEnd)` (`remSlack = slotEnd - (p + reqSize)`
    bytes) of an active slot. -/
def activeSlotSuffixSep (payloadEnd slotEnd : BitVec 64) (remSlack : Nat) : SepProp :=
  if remSlack == 0 then
    emp
  else if remSlack ≤ 4 then
    ptsTo payloadEnd .full [0#8] ∗
    ptsToUninit (payloadEnd + 1#64) (remSlack - 1)
  else if remSlack == 5 then
    ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 5#32)
  else
    ptsTo payloadEnd .full [0#8] ∗
    ptsToUninit (payloadEnd + 1#64) (remSlack - 6) ∗
    ptsTo (slotEnd - 5#64) .full ([0#8] ++ leBytes32 (BitVec.ofNat 32 remSlack))

/-- Spatial ownership of slot `idx`'s interval `[slot - 4, slot + stride - 4)` owned by `Heap`:
    - for `free hdr3`, `Heap` owns the entire `stride` bytes (`[slot - 4] = 0#8`);
    - for `userAlloc`, `Heap` owns `activeSlotPrefixSep` and `activeSlotSuffixSep`, while the caller
      externally owns `[p, p + reqSize)`!
    - for `nestedGroup`, `Heap` owns `activeSlotPrefixSep` and `activeSlotSuffixSep`, while the
      child `GroupDesc` owns `[g_child, g_child + parentReq)`! -/
def slotSep (g : Pure.GroupDesc) (pair : Pure.SlotStatus × Nat) : SepProp :=
  let (sl, idx) := pair
  let slot := g.slotAddr idx
  let slotEnd := g.slotEndAddr idx
  let baseOffUnits := idx * (g.stride / 16)
  match sl with
  | .free (some (b3, off16)) =>
      ptsTo (slot - 4#64) .full ([0#8, b3] ++ leBytes16 off16) ∗
      ptsToUninit slot (g.stride - 4)
  | .free none =>
      ptsTo (slot - 4#64) .full [0#8] ∗
      ptsToUninit (slot - 3#64) 3 ∗
      ptsToUninit slot (g.stride - 4)
  | .userAlloc _ req off =>
      let remSlack := (g.stride - 4) - (16 * off + req)
      let pEnd := slot + BitVec.ofNat 64 (16 * off + req)
      activeSlotPrefixSep slot idx remSlack baseOffUnits off ∗
      activeSlotSuffixSep pEnd slotEnd remSlack
  | .nestedGroup _ preq off =>
      let remSlack := (g.stride - 4) - (16 * off + preq)
      let pEnd := slot + BitVec.ofNat 64 (16 * off + preq)
      nestedSlotPrefixSep slot idx baseOffUnits off ∗
      activeSlotSuffixSep pEnd slotEnd remSlack

/-- View a `.gib64` `MallocngDepsIface` as a `MallocngDepsIfaceAt .gib64`. -/
def MallocngDepsIface.toAtGib64 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MallocngDepsIface onExit pl) : MallocngDepsIfaceAt .gib64 onExit pl where
  Ctx := d.Ctx
  isPers := d.isPers
  errno_location_ok := d.errno_location_ok
  lock_ok := d.lock_ok
  unlock_ok := d.unlock_ok
  memcpy_uninit_ok := d.memcpy_uninit_ok
  memcpy_ok := d.memcpy_ok
  mmap_anon_rw_ok := by
    have h : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
      unfold mmapAnonRwSpecAt mmapAnonRwSpec; simp [VaGranularity.slotBytes, vaSlotsAt_gib64]
    exact h ▸ d.mmap_anon_rw_ok
  mmap_anon_rw_zero_ok := by
    have h : MuslRust.mmapAnonRwZeroSpecAt .gib64 = MuslRust.mmapAnonRwZeroSpec := by
      unfold MuslRust.mmapAnonRwZeroSpecAt MuslRust.mmapAnonRwZeroSpec
      simp [VaGranularity.slotBytes, vaSlotsAt_gib64]
    exact h ▸ d.mmap_anon_rw_zero_ok
  mmap_anon_protNone_ok := by
    have h : mmapAnonProtNoneSpecAt .gib64 = mmapAnonProtNoneSpec := by
      unfold mmapAnonProtNoneSpecAt mmapAnonProtNoneSpec
      simp [VaGranularity.slotBytes, vaSlotsAt_gib64]
    exact h ▸ d.mmap_anon_protNone_ok
  mmap_fixed_protNone_ok := d.mmap_fixed_protNone_ok
  mprotect_uninit_to_protNone_ok := d.mprotect_uninit_to_protNone_ok
  mprotect_protNone_to_uninit_ok := d.mprotect_protNone_to_uninit_ok
  munmap_ok := d.munmap_ok
  mremap_maymove_ok bs := by
    have h : mremapMaymoveSpecAt .gib64 bs = mremapMaymoveSpec bs := by
      unfold mremapMaymoveSpecAt mremapMaymoveSpec; simp [VaGranularity.slotBytes, vaSlotsAt_gib64]
    exact h ▸ d.mremap_maymove_ok bs
  mmap_anon_rw_vma_ok := by
    have h : mmapAnonRwVmaSpecAt .gib64 = mmapAnonRwVmaSpec := by
      unfold mmapAnonRwVmaSpecAt mmapAnonRwVmaSpec
      simp [VaGranularity.maxVmaBytes, vaSlotsAt_gib64, vmaTokenAt_gib64]
    exact h ▸ d.mmap_anon_rw_vma_ok
  mmap_anon_rw_zero_vma_ok := by
    have h : MuslRust.mmapAnonRwZeroVmaSpecAt .gib64 = MuslRust.mmapAnonRwZeroVmaSpec := by
      unfold MuslRust.mmapAnonRwZeroVmaSpecAt MuslRust.mmapAnonRwZeroVmaSpec
      simp [VaGranularity.maxVmaBytes, vaSlotsAt_gib64, vmaTokenAt_gib64]
    exact h ▸ d.mmap_anon_rw_zero_vma_ok
  munmap_vma_ok P_mem refund := by
    have h : munmapVmaSpecAt .gib64 P_mem refund = munmapVmaSpec P_mem refund := by
      unfold munmapVmaSpecAt munmapVmaSpec; simp [vaSlotsAt_gib64, vmaTokenAt_gib64]
    exact h ▸ d.munmap_vma_ok P_mem refund
  mremap_maymove_vma_ok bs := by
    have h : mremapMaymoveVmaSpecAt .gib64 bs = mremapMaymoveVmaSpec bs := by
      unfold mremapMaymoveVmaSpecAt mremapMaymoveVmaSpec
      simp [VaGranularity.maxVmaBytes, vaSlotsAt_gib64, vmaTokenAt_gib64]
    exact h ▸ d.mremap_maymove_vma_ok bs
  mmap_anon_rw_zero_vma_large_ok k := by
    refine AbiCallOk.conseq (spec := MuslRust.mmapAnonRwZeroVmaSpec.frame (vaSlots k))
      (Nat.le_refl _) ?_ ?_ (AbiCallOk.frame (vaSlots k) d.mmap_anon_rw_zero_vma_ok)
    · intro rb
      dsimp only [MuslRust.mmapAnonRwZeroVmaLargeSpecAt, AbiSpec.frame,
        MuslRust.mmapAnonRwZeroVmaSpec]
      have hcost : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x1.toNat) = 2 := rfl
      have hmax : VaGranularity.gib64.maxLargeVmaBytes = 2 ^ 36 := rfl
      rw [hcost, hmax, vaSlotsAt_gib64, show k + 2 = 2 + k by omega, vaSlots_add]
      refine pure_sepConj_elim_left fun hp => ?_
      rcases hp with ⟨h0, h1, h2, _, h3, h4, h5, h6⟩
      have hp' : rb.x0 = 0#64 ∧ 0 < rb.x1.toNat ∧
          Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36 ∧ rb.x2.truncate 32 = 3#32 ∧
          (rb.x3.truncate 32 = 0x22#32 ∨ rb.x3.truncate 32 = 0x20022#32) ∧
          rb.x4.truncate 32 = 0xffffffff#32 ∧ rb.x5 = 0#64 := ⟨h0, h1, h2, h3, h4, h5, h6⟩
      sep_frame
    · intro rb rb'
      dsimp only [MuslRust.mmapAnonRwZeroVmaLargeSpecAt, AbiSpec.frame,
        MuslRust.mmapAnonRwZeroVmaSpec]
      rw [vaSlotsAt_gib64, vmaTokenAt_gib64]
      sep_frame
  munmap_vma_exact_ok P_mem refund := by
    have h : munmapVmaExactSpecAt .gib64 P_mem refund = munmapVmaSpec P_mem refund := by
      unfold munmapVmaExactSpecAt munmapVmaSpec
      simp [vmaTokenSlotCost, vaSlotsAt_gib64, vmaTokenAt_gib64]
    exact h ▸ d.munmap_vma_ok P_mem refund
  mremap_maymove_vma_large_ok bs k := by
    by_cases hk2 : 2 ≤ k
    · have hk_split : vaSlots k = (vaSlots 2 ∗ vaSlots (k - 2)) := by
        rw [← vaSlots_add, show 2 + (k - 2) = k by omega]
      refine AbiCallOk.conseq (spec := (mremapMaymoveVmaSpec bs).frame (vaSlots (k - 2)))
        (Nat.le_refl _) ?_ ?_ (AbiCallOk.frame (vaSlots (k - 2)) (d.mremap_maymove_vma_ok bs))
      · intro rb
        dsimp only [mremapMaymoveVmaLargeSpecAt, AbiSpec.frame, mremapMaymoveVmaSpec]
        have hdelta : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x2.toNat) -
            vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x1.toNat) = 0 := rfl
        have hmax : VaGranularity.gib64.maxLargeVmaBytes = 2 ^ 36 := rfl
        rw [hdelta, Nat.add_zero, hmax, vaSlotsAt_gib64, vmaTokenAt_gib64, hk_split]
        refine pure_sepConj_elim_left fun hp => ?_
        rcases hp with ⟨h0, h1, h2, h3, h4, _, _, h5, h6, h7⟩
        have hp' : rb.x0.toNat % PAGE_SIZE = 0 ∧ 0 < rb.x1.toNat ∧ 0 < rb.x2.toNat ∧
            Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat ∧
            Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36 ∧
            rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT ∧
            bs.length ≤ Arm64.pageAlignUp rb.x1.toNat ∧ rb.x3.truncate 32 = 1#32 :=
          ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
        sep_frame
      · intro rb rb'
        dsimp only [mremapMaymoveVmaLargeSpecAt, AbiSpec.frame, mremapMaymoveVmaSpec]
        have hdelta : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x2.toNat) -
            vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x1.toNat) = 0 := rfl
        rw [hdelta, Nat.add_zero, sepConj_assoc]
        simp only [vaSlotsAt_gib64, vmaTokenAt_gib64]
        refine sepConj_mono_right ErrnoOwn ?_
        rw [sepOr_sepConj_left]
        exact sepOr_elim
          (Entails.trans (by rw [hk_split]; sep_frame) (sepOr_intro_left _ _))
          (Entails.trans (by rw [hk_split]; sep_frame) (sepOr_intro_right _ _))
    · apply AbiCallOk.of_exact_stack; intro rb _
      dsimp only [mremapMaymoveVmaLargeSpecAt]
      have hdelta : vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x2.toNat) -
          vmaTokenSlotCost .gib64 (Arm64.pageAlignUp rb.x1.toNat) = 0 := rfl
      rw [hdelta, Nat.add_zero]
      exact Reaches.assert_pure (φ := 2 ≤ k) (by sep_frame) fun h => absurd h hk2
  read_uninit_in_ctx := d.read_uninit_in_ctx

@[simp] theorem MallocngDepsIface.toAtGib64_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MallocngDepsIface onExit pl) :
    d.toAtGib64.Ctx = d.Ctx := rfl

/-- Initial heap physical-memory ceiling parameterized by `VaGranularity`. -/
def maxHeapPhysInit : VaGranularity → Nat
  | .gib64  => Pure.MAX_HEAP_PHYS_INIT
  | .gib2   => Pure.MAX_HEAP_PHYS_INIT
  | .gib1   => Pure.MAX_HEAP_PHYS_INIT
  | .mib512 => Pure.MAX_HEAP_PHYS_INIT
  | .mib256 => Pure.MAX_HEAP_PHYS_INIT
  | .mib64  => Pure.MAX_HEAP_PHYS_INIT

@[simp] theorem maxHeapPhysInit_gib64 : maxHeapPhysInit .gib64 = Pure.MAX_HEAP_PHYS_INIT := rfl
@[simp] theorem maxHeapPhysInit_gib2 : maxHeapPhysInit .gib2 = Pure.MAX_HEAP_PHYS_INIT := rfl
@[simp] theorem maxHeapPhysInit_gib1 : maxHeapPhysInit .gib1 = Pure.MAX_HEAP_PHYS_INIT := rfl
@[simp] theorem maxHeapPhysInit_mib512 : maxHeapPhysInit .mib512 = Pure.MAX_HEAP_PHYS_INIT := rfl
@[simp] theorem maxHeapPhysInit_mib256 : maxHeapPhysInit .mib256 = Pure.MAX_HEAP_PHYS_INIT := rfl
@[simp] theorem maxHeapPhysInit_mib64 : maxHeapPhysInit .mib64 = Pure.MAX_HEAP_PHYS_INIT := rfl

theorem maxHeapPhysInit_eq_max (vg : VaGranularity) :
    maxHeapPhysInit vg = Pure.MAX_HEAP_PHYS_INIT := by
  cases vg <;> rfl

/-- Maximum individual `malloc`/`realloc` request size parameterized by `VaGranularity`. -/
def maxMallocReqAt : VaGranularity → Nat
  | .gib64  => Pure.MAX_MALLOC_REQ
  | .gib2   => 2 ^ 30
  | .gib1   => 2 ^ 30
  | .mib512 => 3 * 2 ^ 27
  | .mib256 => 2 ^ 28
  | .mib64  => 2 ^ 28

@[simp] theorem maxMallocReqAt_gib64 : maxMallocReqAt .gib64 = Pure.MAX_MALLOC_REQ := rfl
@[simp] theorem maxMallocReqAt_gib2 : maxMallocReqAt .gib2 = 2 ^ 30 := rfl
@[simp] theorem maxMallocReqAt_gib1 : maxMallocReqAt .gib1 = 2 ^ 30 := rfl
@[simp] theorem maxMallocReqAt_mib512 : maxMallocReqAt .mib512 = 3 * 2 ^ 27 := rfl
@[simp] theorem maxMallocReqAt_mib256 : maxMallocReqAt .mib256 = 2 ^ 28 := rfl
@[simp] theorem maxMallocReqAt_mib64 : maxMallocReqAt .mib64 = 2 ^ 28 := rfl

/-- Maximum individual `mmap` (`sc = 63`) request size supported at `VaGranularity` `vg`
    (using multi-slot large mappings up to `256 MiB + 128 KiB` on `.mib64`). -/
def maxMmapSlotReqAt : VaGranularity → Nat
  | .gib64  => Pure.MAX_MALLOC_REQ
  | .gib2   => 2 ^ 31 - 4096
  | .gib1   => 2 ^ 30 + 2 ^ 17 - 4096
  | .mib512 => 2 ^ 29 - 4096
  | .mib256 => 2 ^ 28 + 2 ^ 17 - 4096
  | .mib64  => 2 ^ 28 + 2 ^ 17 - 4096

@[simp] theorem maxMmapSlotReqAt_gib64 : maxMmapSlotReqAt .gib64 = Pure.MAX_MALLOC_REQ := rfl
@[simp] theorem maxMmapSlotReqAt_gib2 : maxMmapSlotReqAt .gib2 = 2 ^ 31 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAt_gib1 : maxMmapSlotReqAt .gib1 = 2 ^ 30 + 2 ^ 17 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAt_mib512 : maxMmapSlotReqAt .mib512 = 2 ^ 29 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAt_mib256 : maxMmapSlotReqAt .mib256 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAt_mib64 : maxMmapSlotReqAt .mib64 = 2 ^ 28 + 2 ^ 17 - 4096 := rfl

theorem maxMallocReqAt_le_mmapSlot (vg : VaGranularity) :
    maxMallocReqAt vg ≤ maxMmapSlotReqAt vg := by
  cases vg <;> decide

theorem maxMmapSlotReqAt_le_max (vg : VaGranularity) :
    maxMmapSlotReqAt vg ≤ Pure.MAX_MALLOC_REQ := by
  cases vg <;> decide

/-- Granularity-specific bound on `st.metaAreas.length + extra` ensuring slow-path `PROT_NONE`
    `meta_area` `mmap` (`4096 * 2 ^ (st.metaAllocShift + 1)`) fits in a single `vg.slotBytes`
    window. Holds unconditionally (`True`) at `.gib64`, `.gib2`, and `.gib1`. -/
def metaShiftGuardAt : VaGranularity → Pure.MallocngState → Nat → Prop
  | .gib64,  _,  _     => True
  | .gib2,   _,  _     => True
  | .gib1,   _,  _     => True
  | .mib512, st, extra => st.metaAreas.length + extra ≤ 262107
  | .mib256, st, extra => st.metaAreas.length + extra ≤ 131037
  | .mib64,  st, extra => st.metaAreas.length + extra ≤ 32737

@[simp] theorem metaShiftGuardAt_gib64 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .gib64 st extra = True := rfl
@[simp] theorem metaShiftGuardAt_gib2 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .gib2 st extra = True := rfl
@[simp] theorem metaShiftGuardAt_gib1 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .gib1 st extra = True := rfl
@[simp] theorem metaShiftGuardAt_mib512 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .mib512 st extra = (st.metaAreas.length + extra ≤ 262107) := rfl
@[simp] theorem metaShiftGuardAt_mib256 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .mib256 st extra = (st.metaAreas.length + extra ≤ 131037) := rfl
@[simp] theorem metaShiftGuardAt_mib64 (st : Pure.MallocngState) (extra : Nat) :
    metaShiftGuardAt .mib64 st extra = (st.metaAreas.length + extra ≤ 32737) := rfl

theorem metaShiftGuardAt_mono {vg : VaGranularity} {st st' : Pure.MallocngState} {e e' : Nat}
    (h : metaShiftGuardAt vg st e)
    (hle : st'.metaAreas.length + e' ≤ st.metaAreas.length + e) :
    metaShiftGuardAt vg st' e' := by
  cases vg <;> simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
    metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] at h ⊢ <;> omega

/-- Granularity-specific VA-slot reserve guard ensuring multi-slot large mappings
    (`pgLen > vg.maxVmaBytes`, only `.mib64` `> 64 MiB` up to `256 MiB + 128 KiB`)
    have at least `VaGranularity.mib64LargeVaReserve` live `vaSlotsAt vg` tokens before
    calling `mmap`/`mremap`. Holds unconditionally (`True`) for all `vg ≠ .mib64` and for
    all `.mib64` requests with `pgLen ≤ 2 ^ 26` (`64 MiB`). -/
def largeVaReserveGuardAt : VaGranularity → Nat → Nat → Prop
  | .mib64, pgLen, slotsTotal =>
      pgLen ≤ VaGranularity.mib64.maxVmaBytes ∨ VaGranularity.mib64LargeVaReserve ≤ slotsTotal
  | _, _, _ => True

@[simp] theorem largeVaReserveGuardAt_gib64 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .gib64 pgLen slotsTotal = True := rfl
@[simp] theorem largeVaReserveGuardAt_gib2 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .gib2 pgLen slotsTotal = True := rfl
@[simp] theorem largeVaReserveGuardAt_gib1 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .gib1 pgLen slotsTotal = True := rfl
@[simp] theorem largeVaReserveGuardAt_mib512 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .mib512 pgLen slotsTotal = True := rfl
@[simp] theorem largeVaReserveGuardAt_mib256 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .mib256 pgLen slotsTotal = True := rfl
@[simp] theorem largeVaReserveGuardAt_mib64 (pgLen slotsTotal : Nat) :
    largeVaReserveGuardAt .mib64 pgLen slotsTotal =
      (pgLen ≤ VaGranularity.mib64.maxVmaBytes ∨ VaGranularity.mib64LargeVaReserve ≤ slotsTotal) := rfl

theorem largeVaReserveGuardAt_mono {vg : VaGranularity} {pgLen pgLen' s s' : Nat}
    (h : largeVaReserveGuardAt vg pgLen s) (hpg : pgLen' ≤ pgLen) (hs : s ≤ s') :
    largeVaReserveGuardAt vg pgLen' s' := by
  cases vg <;> simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
    largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512, largeVaReserveGuardAt_mib256,
    largeVaReserveGuardAt_mib64] at h ⊢ <;> omega

theorem largeMmapReserve_le_of_guard {vg : VaGranularity} {pgLen slotsTotal : Nat}
    (_hpos : 1 ≤ slotsTotal) (hg : largeVaReserveGuardAt vg pgLen slotsTotal) :
    vg.largeMmapReserve pgLen ≤ slotsTotal := by
  cases vg with
  | mib64 =>
    dsimp only [VaGranularity.largeMmapReserve]
    dsimp only [largeVaReserveGuardAt, VaGranularity.maxVmaBytes,
      VaGranularity.mib64LargeVaReserve] at hg ⊢
    by_cases hle : pgLen ≤ 2 ^ 26
    · simp only [hle, ↓reduceIte]; exact Nat.zero_le _
    · simp only [hle, ↓reduceIte]; omega
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    dsimp only [VaGranularity.largeMmapReserve]; exact Nat.zero_le _

theorem vmaTokenSlotCost_le_of_guard {vg : VaGranularity} {pgLen slotsTotal : Nat}
    (h2 : 2 ≤ slotsTotal) (hg : largeVaReserveGuardAt vg pgLen slotsTotal) :
    vmaTokenSlotCost vg pgLen ≤ slotsTotal := by
  cases vg with
  | mib64 =>
    dsimp only [vmaTokenSlotCost]
    dsimp only [largeVaReserveGuardAt, VaGranularity.maxVmaBytes,
      VaGranularity.mib64LargeVaReserve] at hg ⊢
    by_cases hle : pgLen ≤ 2 ^ 26
    · simp only [hle, ↓reduceIte]; exact h2
    · simp only [hle, ↓reduceIte]; omega
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    exact h2

theorem vmaTokenSlotCost_le_six (vg : VaGranularity) (pgLen : Nat) :
    vmaTokenSlotCost vg pgLen ≤ 6 := by
  cases vg with
  | mib64 =>
    dsimp only [vmaTokenSlotCost]
    by_cases hle : pgLen ≤ 2 ^ 26 <;> simp only [hle, ↓reduceIte] <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 =>
    dsimp only [vmaTokenSlotCost]; omega

/-- Maximum individual `mmap` (`sc = 63`) request size at `vg` given `slotsBudget` live VA slots.
    Definitionally `maxMmapSlotReqAt vg` for all `vg ≠ .mib64`; on `.mib64`, grants multi-slot
    requests up to `256 MiB + 128 KiB - 4 KiB` whenever `VaGranularity.mib64LargeVaReserve ≤ slotsBudget`
    and otherwise retains the single-slot `64 MiB - 4 KiB` ceiling. -/
abbrev maxMmapSlotReqAtBudget : VaGranularity → Nat → Nat
  | .mib64, slotsBudget =>
      if VaGranularity.mib64LargeVaReserve ≤ slotsBudget then 2 ^ 28 + 2 ^ 17 - 4096
      else 2 ^ 26 - 20
  | vg, _ => maxMmapSlotReqAt vg

@[simp] theorem maxMmapSlotReqAtBudget_gib64 (sb : Nat) :
    maxMmapSlotReqAtBudget .gib64 sb = Pure.MAX_MALLOC_REQ := rfl
@[simp] theorem maxMmapSlotReqAtBudget_gib2 (sb : Nat) :
    maxMmapSlotReqAtBudget .gib2 sb = 2 ^ 31 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAtBudget_gib1 (sb : Nat) :
    maxMmapSlotReqAtBudget .gib1 sb = 2 ^ 30 + 2 ^ 17 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAtBudget_mib512 (sb : Nat) :
    maxMmapSlotReqAtBudget .mib512 sb = 2 ^ 29 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAtBudget_mib256 (sb : Nat) :
    maxMmapSlotReqAtBudget .mib256 sb = 2 ^ 28 + 2 ^ 17 - 4096 := rfl
@[simp] theorem maxMmapSlotReqAtBudget_mib64 (sb : Nat) :
    maxMmapSlotReqAtBudget .mib64 sb =
      (if VaGranularity.mib64LargeVaReserve ≤ sb then 2 ^ 28 + 2 ^ 17 - 4096 else 2 ^ 26 - 20) := rfl

theorem maxMmapSlotReqAtBudget_le_maxMmapSlotReqAt (vg : VaGranularity) (sb : Nat) :
    maxMmapSlotReqAtBudget vg sb ≤ maxMmapSlotReqAt vg := by
  cases vg with
  | mib64 =>
    dsimp only [maxMmapSlotReqAtBudget, maxMmapSlotReqAt]
    split <;> omega
  | gib64 | gib2 | gib1 | mib512 | mib256 => exact Nat.le_refl _

theorem maxMmapSlotReqAtBudget_le_max (vg : VaGranularity) (sb : Nat) :
    maxMmapSlotReqAtBudget vg sb ≤ Pure.MAX_MALLOC_REQ :=
  Nat.le_trans (maxMmapSlotReqAtBudget_le_maxMmapSlotReqAt vg sb) (maxMmapSlotReqAt_le_max vg)

theorem largeVaReserveGuardAt_of_le_maxMmapSlotReqAtBudget {vg : VaGranularity} {req sb : Nat}
    (h : req ≤ maxMmapSlotReqAtBudget vg sb) :
    largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) sb := by
  cases vg with
  | mib64 =>
    dsimp only [maxMmapSlotReqAtBudget] at h
    dsimp only [largeVaReserveGuardAt, VaGranularity.maxVmaBytes]
    by_cases hsb : VaGranularity.mib64LargeVaReserve ≤ sb
    · exact Or.inr hsb
    · simp only [hsb, ↓reduceIte] at h
      left; unfold Arm64.pageAlignUp PAGE_SIZE; omega
  | gib64 | gib2 | gib1 | mib512 | mib256 => trivial

theorem le_maxMmapSlotReqAtBudget_of_guard {vg : VaGranularity} {req sb : Nat}
    (hreq : req ≤ maxMmapSlotReqAt vg)
    (hg : largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) sb) :
    req ≤ maxMmapSlotReqAtBudget vg sb := by
  cases vg with
  | mib64 =>
    dsimp only [maxMmapSlotReqAt] at hreq
    dsimp only [largeVaReserveGuardAt, VaGranularity.maxVmaBytes] at hg
    dsimp only [maxMmapSlotReqAtBudget]
    by_cases hsb : VaGranularity.mib64LargeVaReserve ≤ sb
    · simp only [hsb, ↓reduceIte]; exact hreq
    · simp only [hsb, ↓reduceIte]
      rcases hg with hpg | hsb'
      · unfold Arm64.pageAlignUp PAGE_SIZE at hpg; omega
      · exact absurd hsb' hsb
  | gib64 | gib2 | gib1 | mib512 | mib256 => exact hreq

/-- Spatial ownership of a live `GroupDesc` at `VaGranularity` `vg` (`vmaTokenAt vg`). -/
def groupSepAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗
     vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

/-- Spatial ownership of a live `GroupDesc`: its `40`-byte `struct meta`, `12`-byte `struct group`
    header `[g .. g + 12)`, all `lastIdx + 1` slot frames, and (for `mmap` groups `0 < g.mapPages`)
    the group end canary + page tail `[g + 12 + cnt * stride .. g + mapPages * 4096)` + `anonRange`
    (or, for nested groups with `12 + cnt * stride < g.nestedBytes`, the end canary + uninit tail
    inside `[g + 12 + cnt * stride .. g + g.nestedBytes)`). -/
def groupSep (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1
  let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  -- `40`-byte `struct meta`:
  ptsToU64 g.metaAddr .full g.prevMeta ∗
  ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
  ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗
  ptsToU64 (g.metaAddr + 32#64) .full
    (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  -- `12`-byte `struct group` header (`[g .. g + 12)`):
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ activeByte : BitVec 8,
    ⌜activeByte &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗
    ptsTo (g.groupAddr + 8#64) .full [activeByte]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗
  -- Per-slot intervals `[slot - 4, slot + stride - 4)`:
  sepList (slotSep g) g.slots.zipIdx ∗
  -- `mmap`-backed group page tail, `anonRange`, & `vmaToken` (or nested group's nominal-stride tail):
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗
     vmaToken g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗
     ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

@[simp] theorem groupSepAt_gib64 : groupSepAt .gib64 = groupSep := by
  funext g; unfold groupSepAt groupSep; simp [vmaTokenAt_gib64]

/-! ## 4. Concrete `MallocngHeap` & `MallocngBlock` + Formation & Monotonicity Theorems -/

/-- Per-allocation metadata token exposing the ghost allocation ID `allocId`. -/
def MallocngBlockWithId (γ : GName) (allocId : Nat) (ptr : BitVec 64) (reqSize : Nat) : SepProp :=
  ∃ₛ (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + reqSize ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧
      info.reqSize = reqSize⌝ ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)

/-- Per-allocation metadata token `Block` parameterized by ghost map name `γ`:
    carries pure non-null, 16-byte-alignment, and no-wraparound guarantees together with a full
    ghost-map fragment `ghostNatMapFrag γ allocId .full (encodeBlockInfo info)`.
    Crucially, user payload bytes `[ptr, ptr + reqSize)` are **disjoint** from `MallocngBlock` and
    `MallocngHeap`, so callers read/write payload directly with `sym_step` without unfolding! -/
def MallocngBlock (γ : GName) (ptr : BitVec 64) (reqSize : Nat) : SepProp :=
  ∃ₛ (allocId : Nat) (info : Pure.BlockInfo),
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + reqSize ≤ 2 ^ 64 ∧
      info.ptr = ptr ∧
      info.reqSize = reqSize⌝ ∗
    ghostNatMapFrag γ allocId .full (Pure.encodeBlockInfo info)

/-- Exclusive `mallocng` heap core state (without `ErrnoOwn`) parameterized by ghost map name `γ`,
    link placement `pl`, and guaranteed remaining physical-memory (`physAvail`) and `vaSlots`
    (`slotsAvail`) budgets. Separating `ErrnoOwn` out of `MallocngHeapCore` lets `RustStd` and
    binary `main` keep a single `ErrnoOwn` token and join `ErrnoOwn ∗ HeapCore = Heap` on demand
    when invoking allocator routines. -/
def MallocngHeapCore (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList groupSep st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlots (slotsAvail + slotsExtra)

/-- Exclusive `mallocng` heap state parameterized by ghost map name `γ`, link placement `pl`, and
    guaranteed remaining physical-memory (`physAvail`) and `vaSlots` (`slotsAvail`) budgets. -/
def MallocngHeap (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ Pure.MAX_HEAP_PHYS_INIT⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList groupSep st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlots (slotsAvail + slotsExtra)

/-- Exact decomposition `MallocngHeap = ErrnoOwn ∗ MallocngHeapCore`. -/
theorem MallocngHeap_eq_errno_sep (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat) :
    MallocngHeap γ pl physAvail slotsAvail =
      (ErrnoOwn ∗ MallocngHeapCore γ pl physAvail slotsAvail) := by
  unfold MallocngHeap MallocngHeapCore
  simp only [sepExists_sepConj_right]
  congr 1; funext st
  congr 1; funext physExtra
  congr 1; funext slotsExtra
  congr 1; funext retiredIds
  ac_rfl

/-- Downward budget monotonicity of `MallocngHeapCore`. -/
theorem MallocngHeapCore_mono {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapCore γ pl phys1 slots1 ⊢ MallocngHeapCore γ pl phys2 slots2 := by
  unfold MallocngHeapCore
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (phys1 - phys2 + physExtra))
  refine Entails.trans ?_ (sepExists_intro _ (slots1 - slots2 + slotsExtra))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hp_eq : phys2 + (phys1 - phys2 + physExtra) = phys1 + physExtra := by omega
  have hs_eq : slots2 + (slots1 - slots2 + slotsExtra) = slots1 + slotsExtra := by omega
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      phys2 + (phys1 - phys2 + physExtra) ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap'⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

/-- Initial `MallocngHeapCore` formation (`|==>` allocating fresh ghost map `γ`, without `ErrnoOwn`):
    turns zero-initialized `.bss` globals (`malloc_contextAtom`, `malloc_lockAtom`,
    `malloc_replacedAtom`), `brkOwn brk0 brk0`, `physMem physInit`, and `vaSlots slotsInit` into
    `MallocngHeapCore γ pl physInit slotsInit`. -/
theorem MallocngHeapCore_init (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ Pure.MAX_HEAP_PHYS_INIT) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlots slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapCore γ pl physInit slotsInit := by
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlots slotsInit
  change R ⊢ |==> ∃ₛ γ : GName, MallocngHeapCore γ pl physInit slotsInit
  have halloc : R ⊢ |==> ((∃ₛ γ, ghostNatMapAuth γ (fun _ => none)) ∗ R) :=
    Entails.trans (by rw [emp_sepConj]; exact Entails.refl R)
      (Entails.trans (sepConj_mono_left R ghostNatMap_alloc_empty) (bupd_frame_r _ R))
  refine Entails.trans halloc (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  unfold MallocngHeapCore
  refine Entails.trans ?_ (sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List Nat))
  have hinv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hbrk
  have hcap : 4096 * (Pure.MallocngState.empty brk0).metaAreas.length +
      ((Pure.MallocngState.empty brk0).groups.map Pure.GroupDesc.physBytes).sum +
      physInit + 0 ≤ Pure.MAX_HEAP_PHYS_INIT := by
    simpa [Pure.MallocngState.empty] using hphys
  refine pure_sepConj_intro_left ⟨hinv, hcap⟩ ?_
  have htbl : (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
    funext aid; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]
  have hs0 : sepList (fun aid => ghostNatMapFrag γ aid .full []) ([] : List Nat) = emp := rfl
  have hpnone : protNoneRange (Pure.MallocngState.empty brk0).availMetaAreaBrk
      (4096 * (Pure.MallocngState.empty brk0).availMetaAreas) = emp :=
    protNoneRange_zero 0#64
  have hs1 : sepList (metaAreaSep (Pure.MallocngState.empty brk0).secret)
      (Pure.MallocngState.empty brk0).metaAreas = emp := rfl
  have hs2 : sepList (freeMetaNodeSep (Pure.MallocngState.empty brk0).freeMetaRing)
      (Pure.MallocngState.empty brk0).freeMetaRing.zipIdx = emp := rfl
  have hs3 : sepList groupSep (Pure.MallocngState.empty brk0).groups = emp := rfl
  have hbrks : (Pure.MallocngState.empty brk0).brkStart = brk0 := rfl
  have hbrkc : (Pure.MallocngState.empty brk0).brkCur = brk0 := rfl
  rw [htbl, hs0, hpnone, hs1, hs2, hs3, hbrks, hbrkc]
  simp only [Nat.add_zero, emp_sepConj]
  dsimp only [R]
  rw [mallocCtxSep_empty (pl.atomAddr malloc_contextAtom.id) brk0]
  sep_perm

/-- Downward budget monotonicity of `MallocngHeap` (pure entailment, no `|==>` needed!). -/
theorem MallocngHeap_mono {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeap γ pl phys1 slots1 ⊢ MallocngHeap γ pl phys2 slots2 := by
  unfold MallocngHeap
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (phys1 - phys2 + physExtra))
  refine Entails.trans ?_ (sepExists_intro _ (slots1 - slots2 + slotsExtra))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hp_eq : phys2 + (phys1 - phys2 + physExtra) = phys1 + physExtra := by omega
  have hs_eq : slots2 + (slots1 - slots2 + slotsExtra) = slots1 + slotsExtra := by omega
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      phys2 + (phys1 - phys2 + physExtra) ≤ Pure.MAX_HEAP_PHYS_INIT := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap'⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

/-- Initial heap formation (`|==>` allocating fresh ghost map `γ`): turns zero-initialized `.bss`
    globals (`malloc_contextAtom`, `malloc_lockAtom`, `malloc_replacedAtom`), `brkOwn brk0 brk0`,
    `ErrnoOwn`, `physMem physInit`, and `vaSlots slotsInit` into `MallocngHeap γ pl physInit slotsInit`! -/
theorem MallocngHeap_init (pl : LinkPlacement) (brk0 : BitVec 64) (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ Pure.MAX_HEAP_PHYS_INIT) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      ErrnoOwn ∗
      physMem physInit ∗
      vaSlots slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeap γ pl physInit slotsInit := by
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn brk0 brk0 ∗ ErrnoOwn ∗ physMem physInit ∗ vaSlots slotsInit
  change R ⊢ |==> ∃ₛ γ : GName, MallocngHeap γ pl physInit slotsInit
  have halloc : R ⊢ |==> ((∃ₛ γ, ghostNatMapAuth γ (fun _ => none)) ∗ R) :=
    Entails.trans (by rw [emp_sepConj]; exact Entails.refl R)
      (Entails.trans (sepConj_mono_left R ghostNatMap_alloc_empty) (bupd_frame_r _ R))
  refine Entails.trans halloc (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  unfold MallocngHeap
  refine Entails.trans ?_ (sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List Nat))
  have hinv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hbrk
  have hcap : 4096 * (Pure.MallocngState.empty brk0).metaAreas.length +
      ((Pure.MallocngState.empty brk0).groups.map Pure.GroupDesc.physBytes).sum +
      physInit + 0 ≤ Pure.MAX_HEAP_PHYS_INIT := by
    simpa [Pure.MallocngState.empty] using hphys
  refine pure_sepConj_intro_left ⟨hinv, hcap⟩ ?_
  have htbl : (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
    funext aid; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]
  have hs0 : sepList (fun aid => ghostNatMapFrag γ aid .full []) ([] : List Nat) = emp := rfl
  have hpnone : protNoneRange (Pure.MallocngState.empty brk0).availMetaAreaBrk
      (4096 * (Pure.MallocngState.empty brk0).availMetaAreas) = emp :=
    protNoneRange_zero 0#64
  have hs1 : sepList (metaAreaSep (Pure.MallocngState.empty brk0).secret)
      (Pure.MallocngState.empty brk0).metaAreas = emp := rfl
  have hs2 : sepList (freeMetaNodeSep (Pure.MallocngState.empty brk0).freeMetaRing)
      (Pure.MallocngState.empty brk0).freeMetaRing.zipIdx = emp := rfl
  have hs3 : sepList groupSep (Pure.MallocngState.empty brk0).groups = emp := rfl
  have hbrks : (Pure.MallocngState.empty brk0).brkStart = brk0 := rfl
  have hbrkc : (Pure.MallocngState.empty brk0).brkCur = brk0 := rfl
  rw [htbl, hs0, hpnone, hs1, hs2, hs3, hbrks, hbrkc]
  simp only [Nat.add_zero, emp_sepConj]
  dsimp only [R]
  rw [mallocCtxSep_empty (pl.atomAddr malloc_contextAtom.id) brk0]
  sep_perm

theorem MallocngBlock_eq_exists_withId (γ : GName) (ptr : BitVec 64) (reqSize : Nat) :
    MallocngBlock γ ptr reqSize = ∃ₛ allocId, MallocngBlockWithId γ allocId ptr reqSize := rfl

theorem MallocngBlockWithId_to_block {γ : GName} {allocId : Nat} {ptr : BitVec 64} {reqSize : Nat} :
    MallocngBlockWithId γ allocId ptr reqSize ⊢ MallocngBlock γ ptr reqSize :=
  sepExists_intro (fun aid => MallocngBlockWithId γ aid ptr reqSize) allocId

/-- Granularity-parameterized `ErrnoOwn`-free `mallocng` heap core state (`vaSlotsAt vg`,
    `groupSepAt vg`, `maxHeapPhysInit vg`). -/
def MallocngHeapCoreAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlotsAt vg (slotsAvail + slotsExtra)

@[simp] theorem MallocngHeapCoreAt_gib64 : MallocngHeapCoreAt .gib64 = MallocngHeapCore := by
  funext γ pl pa sa; unfold MallocngHeapCoreAt MallocngHeapCore
  simp [groupSepAt_gib64, vaSlotsAt_gib64]

/-- Granularity-parameterized `mallocng` heap state (`ErrnoOwn ∗ MallocngHeapCoreAt vg`). -/
def MallocngHeapAt (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) : SepProp :=
  ∃ₛ (st : Pure.MallocngState) (physExtra slotsExtra : Nat) (retiredIds : List Nat),
    ⌜Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length +
        (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + physExtra ≤ maxHeapPhysInit vg⌝ ∗
    ghostNatMapAuth γ st.allocTable ∗
    sepList (fun aid => ghostNatMapFrag γ aid .full []) retiredIds ∗
    mallocCtxSep (pl.atomAddr malloc_contextAtom.id) st ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn st.brkStart st.brkCur ∗
    ErrnoOwn ∗
    protNoneRange st.availMetaAreaBrk (4096 * st.availMetaAreas) ∗
    sepList (metaAreaSep st.secret) st.metaAreas ∗
    sepList (freeMetaNodeSep st.freeMetaRing) st.freeMetaRing.zipIdx ∗
    sepList (groupSepAt vg) st.groups ∗
    physMem (physAvail + physExtra) ∗
    vaSlotsAt vg (slotsAvail + slotsExtra)

@[simp] theorem MallocngHeapAt_gib64 : MallocngHeapAt .gib64 = MallocngHeap := by
  funext γ pl pa sa; unfold MallocngHeapAt MallocngHeap
  simp [groupSepAt_gib64, vaSlotsAt_gib64]

theorem MallocngHeapAt_eq_errno_sep (vg : VaGranularity) (γ : GName) (pl : LinkPlacement)
    (physAvail slotsAvail : Nat) :
    MallocngHeapAt vg γ pl physAvail slotsAvail =
      (ErrnoOwn ∗ MallocngHeapCoreAt vg γ pl physAvail slotsAvail) := by
  unfold MallocngHeapAt MallocngHeapCoreAt
  simp only [sepExists_sepConj_right]
  congr 1; funext st
  congr 1; funext physExtra
  congr 1; funext slotsExtra
  congr 1; funext retiredIds
  ac_rfl

theorem MallocngHeapCoreAt_mono (vg : VaGranularity) {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapCoreAt vg γ pl phys1 slots1 ⊢ MallocngHeapCoreAt vg γ pl phys2 slots2 := by
  unfold MallocngHeapCoreAt
  refine sepExists_elim fun st => sepExists_elim fun physExtra =>
    sepExists_elim fun slotsExtra => sepExists_elim fun retiredIds => ?_
  refine pure_sepConj_elim_left fun ⟨hinv, hcap⟩ => ?_
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ (phys1 - phys2 + physExtra))
  refine Entails.trans ?_ (sepExists_intro _ (slots1 - slots2 + slotsExtra))
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  have hp_eq : phys2 + (phys1 - phys2 + physExtra) = phys1 + physExtra := by omega
  have hs_eq : slots2 + (slots1 - slots2 + slotsExtra) = slots1 + slotsExtra := by omega
  have hcap' : 4096 * st.metaAreas.length +
      (st.groups.map Pure.GroupDesc.physBytes).sum +
      phys2 + (phys1 - phys2 + physExtra) ≤ maxHeapPhysInit vg := by omega
  refine pure_sepConj_intro_left ⟨hinv, hcap'⟩ ?_
  rw [hp_eq, hs_eq]
  exact Entails.rfl

theorem MallocngHeapAt_mono (vg : VaGranularity) {γ : GName} {pl : LinkPlacement}
    {phys1 phys2 slots1 slots2 : Nat}
    (hp : phys2 ≤ phys1) (hs : slots2 ≤ slots1) :
    MallocngHeapAt vg γ pl phys1 slots1 ⊢ MallocngHeapAt vg γ pl phys2 slots2 := by
  rw [MallocngHeapAt_eq_errno_sep, MallocngHeapAt_eq_errno_sep]
  exact sepConj_mono_right ErrnoOwn (MallocngHeapCoreAt_mono vg hp hs)

theorem MallocngHeapCoreAt_init (vg : VaGranularity) (pl : LinkPlacement) (brk0 : BitVec 64)
    (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ maxHeapPhysInit vg) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      physMem physInit ∗
      vaSlotsAt vg slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapCoreAt vg γ pl physInit slotsInit := by
  let R :=
    ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
    ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
    ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
    brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt vg slotsInit
  change R ⊢ |==> ∃ₛ γ : GName, MallocngHeapCoreAt vg γ pl physInit slotsInit
  have halloc : R ⊢ |==> ((∃ₛ γ, ghostNatMapAuth γ (fun _ => none)) ∗ R) :=
    Entails.trans (by rw [emp_sepConj]; exact Entails.refl R)
      (Entails.trans (sepConj_mono_left R ghostNatMap_alloc_empty) (bupd_frame_r _ R))
  refine Entails.trans halloc (bupd_mono ?_)
  rw [sepExists_sepConj_left]
  refine sepExists_mono fun γ => ?_
  unfold MallocngHeapCoreAt
  refine Entails.trans ?_ (sepExists_intro _ (Pure.MallocngState.empty brk0))
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ ([] : List Nat))
  have hinv : Pure.MallocngStateInv (Pure.MallocngState.empty brk0) :=
    Pure.MallocngStateInv_init hmin hbrk
  have hcap : 4096 * (Pure.MallocngState.empty brk0).metaAreas.length +
      ((Pure.MallocngState.empty brk0).groups.map Pure.GroupDesc.physBytes).sum +
      physInit + 0 ≤ maxHeapPhysInit vg := by
    simpa [Pure.MallocngState.empty] using hphys
  refine pure_sepConj_intro_left ⟨hinv, hcap⟩ ?_
  have htbl : (Pure.MallocngState.empty brk0).allocTable = (fun _ => none) := by
    funext aid; simp [Pure.MallocngState.allocTable, Pure.MallocngState.empty]
  have hs0 : sepList (fun aid => ghostNatMapFrag γ aid .full []) ([] : List Nat) = emp := rfl
  have hpnone : protNoneRange (Pure.MallocngState.empty brk0).availMetaAreaBrk
      (4096 * (Pure.MallocngState.empty brk0).availMetaAreas) = emp :=
    protNoneRange_zero 0#64
  have hs1 : sepList (metaAreaSep (Pure.MallocngState.empty brk0).secret)
      (Pure.MallocngState.empty brk0).metaAreas = emp := rfl
  have hs2 : sepList (freeMetaNodeSep (Pure.MallocngState.empty brk0).freeMetaRing)
      (Pure.MallocngState.empty brk0).freeMetaRing.zipIdx = emp := rfl
  have hs3 : sepList (groupSepAt vg) (Pure.MallocngState.empty brk0).groups = emp := rfl
  have hbrks : (Pure.MallocngState.empty brk0).brkStart = brk0 := rfl
  have hbrkc : (Pure.MallocngState.empty brk0).brkCur = brk0 := rfl
  rw [htbl, hs0, hpnone, hs1, hs2, hs3, hbrks, hbrkc]
  simp only [Nat.add_zero, emp_sepConj]
  dsimp only [R]
  rw [mallocCtxSep_empty (pl.atomAddr malloc_contextAtom.id) brk0]
  sep_perm

theorem MallocngHeapAt_init (vg : VaGranularity) (pl : LinkPlacement) (brk0 : BitVec 64)
    (physInit slotsInit : Nat)
    (hmin : MMAP_MIN_ADDR ≤ brk0.toNat)
    (hbrk : brk0.toNat + 2 ^ 40 ≤ USER_VA_LIMIT)
    (hphys : physInit ≤ maxHeapPhysInit vg) :
    (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
      ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
      ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
      brkOwn brk0 brk0 ∗
      ErrnoOwn ∗
      physMem physInit ∗
      vaSlotsAt vg slotsInit) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapAt vg γ pl physInit slotsInit := by
  have hcore := MallocngHeapCoreAt_init vg pl brk0 physInit slotsInit hmin hbrk hphys
  have hframe :
      (ErrnoOwn ∗
        (ptsTo (pl.atomAddr malloc_contextAtom.id) .full (List.replicate 928 0#8) ∗
          ptsToU32 (pl.atomAddr malloc_lockAtom.id) .full 0#32 ∗
          ptsToU32 (pl.atomAddr malloc_replacedAtom.id) .full 0#32 ∗
          brkOwn brk0 brk0 ∗ physMem physInit ∗ vaSlotsAt vg slotsInit)) ⊢
      |==> ∃ₛ γ : GName, MallocngHeapAt vg γ pl physInit slotsInit := by
    refine Entails.trans (Entails.trans (sepConj_mono_right ErrnoOwn hcore) (bupd_frame_l ErrnoOwn _))
      (bupd_mono ?_)
    rw [sepExists_sepConj_right]
    refine sepExists_mono fun γ => ?_
    rw [MallocngHeapAt_eq_errno_sep]
    exact Entails.rfl
  exact Entails.trans (by sep_perm) hframe

end VerifiedLibraries.Mallocng
end
