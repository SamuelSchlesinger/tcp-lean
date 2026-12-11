/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.Mallocng.Proofs.Iface

/-!
# Growable Handle-Table Proofs (`VerifiedLibraries.FrcCli.Proofs.Handles`)

Verifies all five exported functions of `Implementation/frc_handles.c` with placement-generic
`AbiCallOk` contracts and `@[fn_spec]` symbol-addressed wrappers:
- `frc_handles_init` (3 insns, `stackNeed = 0`)
- `frc_handles_get` (9 insns, `stackNeed = 0`)
- `frc_handles_free_slot` (10 insns, `stackNeed = 0`)
- `frc_handles_alloc` (44 insns, `stackNeed = 48 + m.reallocStackNeed`)
- `frc_handles_clear_all` (31 insns, `stackNeed = 48 + m.freeStackNeed` for `dtor = NULL` and
  `48 + max dtorStack m.freeStackNeed` for arbitrary indirect `dtor` callbacks)
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Handle-Table Spatial Representation & Per-Slot Destructor Invariant -/

/-- Full ownership of a `struct frc_handles { void **slots; size_t len; size_t cap; }` at `hPtr`
    holding `slots` inside a `mallocng`-backed array of capacity `cap` (or `{NULL, 0, 0}` when
    `cap = 0`). -/
@[expose] public def FrcHandlesOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hPtr : BitVec 64)
    (slots : List (BitVec 64)) (cap : Nat) : SepProp :=
  ⌜hPtr.toNat % 8 = 0 ∧
    hPtr.toNat + 24 ≤ 2 ^ 64 ∧
    slots.length ≤ cap ∧
    cap ≤ 0xffffffff⌝ ∗
  ((⌜cap = 0 ∧ slots = []⌝ ∗
      ptsToU64 hPtr .full 0#64 ∗
      ptsToU64 (hPtr + 8#64) .full 0#64 ∗
      ptsToU64 (hPtr + 16#64) .full 0#64) ∨ₛ
    (∃ₛ bufPtr : BitVec 64,
      ⌜0 < cap ∧
        bufPtr ≠ 0#64 ∧
        bufPtr.toNat % 16 = 0 ∧
        cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        bufPtr.toNat + cap * 8 ≤ 2 ^ 64⌝ ∗
      ptsToU64 hPtr .full bufPtr ∗
      ptsToU64 (hPtr + 8#64) .full (BitVec.ofNat 64 slots.length) ∗
      ptsToU64 (hPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      m.Block bufPtr (cap * 8) ∗
      PtsToU64Array bufPtr .full slots ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8)) ((cap - slots.length) * 8)))

/-- Iterated separating conjunction of `SlotInv p` over all non-null slots `p` in `slots`. -/
@[expose] public def FrcHandleSlotsInv (SlotInv : BitVec 64 → SepProp) :
    List (BitVec 64) → SepProp
  | [] => emp
  | p :: ps => (if p = 0#64 then emp else SlotInv p) ∗ FrcHandleSlotsInv SlotInv ps

@[simp] public theorem FrcHandleSlotsInv_nil (SlotInv : BitVec 64 → SepProp) :
    FrcHandleSlotsInv SlotInv [] = emp := rfl

@[simp] public theorem FrcHandleSlotsInv_cons (SlotInv : BitVec 64 → SepProp)
    (p : BitVec 64) (ps : List (BitVec 64)) :
    FrcHandleSlotsInv SlotInv (p :: ps) =
      ((if p = 0#64 then emp else SlotInv p) ∗ FrcHandleSlotsInv SlotInv ps) := rfl

public theorem FrcHandleSlotsInv_append (SlotInv : BitVec 64 → SepProp)
    (xs ys : List (BitVec 64)) :
    FrcHandleSlotsInv SlotInv (xs ++ ys) =
      (FrcHandleSlotsInv SlotInv xs ∗ FrcHandleSlotsInv SlotInv ys) := by
  induction xs with
  | nil => simp [emp_sepConj]
  | cons x xs ih =>
    simp only [List.cons_append, FrcHandleSlotsInv_cons, ih, sepConj_assoc]

public theorem FrcHandleSlotsInv_push_nonnull (SlotInv : BitVec 64 → SepProp)
    (xs : List (BitVec 64)) {p : BitVec 64} (hp : p ≠ 0#64) :
    FrcHandleSlotsInv SlotInv (xs ++ [p]) = (FrcHandleSlotsInv SlotInv xs ∗ SlotInv p) := by
  rw [FrcHandleSlotsInv_append, FrcHandleSlotsInv_cons, FrcHandleSlotsInv_nil,
      sepConj_emp, ite_eq_right hp]

public theorem FrcHandleSlotsInv_extract_set_zero (SlotInv : BitVec 64 → SepProp)
    (xs : List (BitVec 64)) {i : Nat} (hi : i < xs.length) :
    FrcHandleSlotsInv SlotInv xs =
      ((if xs[i]'hi = 0#64 then emp else SlotInv (xs[i]'hi)) ∗
        FrcHandleSlotsInv SlotInv (xs.set i 0#64)) := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.set_cons_zero, FrcHandleSlotsInv_cons,
        ↓reduceIte, emp_sepConj]
    | succ j =>
      have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ, List.set_cons_succ, FrcHandleSlotsInv_cons]
      rw [ih hj]
      sep_perm

/-! ## 2. Capacity & Allocator Budget Helpers -/

/-- Resulting capacity after `frc_handles_alloc` succeeds on a table with `(len, cap)`. -/
@[expose] public def frcHandlesNextCap (len cap : Nat) : Nat :=
  if len < cap then cap else if cap = 0 then 16 else cap * 2

/-- Physical memory budget required before `frc_handles_alloc` on `(len, cap)`. -/
@[expose] public def frcHandlesAllocPhysNeed (len cap : Nat) : Nat :=
  if len < cap then 0
  else if cap = 0 then Mallocng.Pure.mallocPhysCost (16 * 8)
  else Mallocng.Pure.reallocPhysCost (cap * 2 * 8)

/-- VMA-slot budget required before `frc_handles_alloc` on `(len, cap)`. -/
@[expose] public def frcHandlesAllocSlotsNeed (len cap : Nat) : Nat :=
  if len < cap then 0
  else if cap = 0 then Mallocng.Pure.mallocSlotsCost (16 * 8)
  else Mallocng.Pure.reallocSlotsCost (cap * 2 * 8)

/-- Remaining physical memory budget after `frc_handles_alloc` succeeds on `(len, cap)`. -/
@[expose] public def frcHandlesAllocPhysAfter (len cap physAvail : Nat) : Nat :=
  if len < cap then physAvail
  else if cap = 0 then physAvail - Mallocng.Pure.mallocPhysCost (16 * 8)
  else physAvail - Mallocng.Pure.reallocPhysCost (cap * 2 * 8) +
    Mallocng.Pure.freePhysRefund (cap * 8)

/-- Remaining VMA-slot budget after `frc_handles_alloc` succeeds on `(len, cap)`. -/
@[expose] public def frcHandlesAllocSlotsAfter (len cap slotsAvail : Nat) : Nat :=
  if len < cap then slotsAvail
  else if cap = 0 then slotsAvail - Mallocng.Pure.mallocSlotsCost (16 * 8)
  else slotsAvail - Mallocng.Pure.reallocSlotsCost (cap * 2 * 8)

/-- Physical memory refunded when freeing a handle table's backing array of capacity `cap`. -/
@[expose] public def frcHandlesFreeRefund (cap : Nat) : Nat :=
  if cap = 0 then 0 else Mallocng.Pure.freePhysRefund (cap * 8)

/-! ## 3. Placement, Persistent Context, & AAPCS64 `AbiSpec`s -/

/-- Pure symbol-resolution and veneer-absence side conditions for `frc_handles_*`.
    Every field defaults to `by decide`. -/
public structure FrcHandlesPlacement (pl : LinkPlacement) : Prop where
  sym_init : pl.symAddr "frc_handles_init" = pl.atomAddr frc_handles_initAtom.id := by decide
  sym_get : pl.symAddr "frc_handles_get" = pl.atomAddr frc_handles_getAtom.id := by decide
  sym_free_slot : pl.symAddr "frc_handles_free_slot" = pl.atomAddr frc_handles_free_slotAtom.id := by decide
  sym_alloc : pl.symAddr "frc_handles_alloc" = pl.atomAddr frc_handles_allocAtom.id := by decide
  sym_clear_all : pl.symAddr "frc_handles_clear_all" = pl.atomAddr frc_handles_clear_allAtom.id := by decide
  ven_alloc_realloc : pl.veneerAt frc_handles_allocAtom.id 0x60 = none := by decide
  ven_clear_free : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none := by decide

/-- Persistent loaded-code context for all five `frc_handles_*` atoms. -/
@[expose] public def FrcHandlesCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_handles_initAtom pl ∗
  CodeAtomLoaded frc_handles_getAtom pl ∗
  CodeAtomLoaded frc_handles_free_slotAtom pl ∗
  CodeAtomLoaded frc_handles_allocAtom pl ∗
  CodeAtomLoaded frc_handles_clear_allAtom pl

public instance instSepPersistentFrcHandlesCtx (pl : LinkPlacement) :
    SepPersistent (FrcHandlesCtx pl) := by
  unfold FrcHandlesCtx
  infer_instance

/-- AAPCS64 contract for `frc_handles_init(h)`. -/
@[expose] public def frcHandlesInitSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0.toNat % 8 = 0 ∧ rb.x0.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x0 24
  post := fun rb _rb' =>
    FrcHandlesOwn m rb.x0 [] 0

#derive_abi_frames frcHandlesInitSpec

/-- AAPCS64 contract for `frc_handles_get(h, id)`. -/
@[expose] public def frcHandlesGetSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    FrcHandlesOwn m rb.x0 slots cap
  post := fun rb rb' =>
    let id := (rb.x1.truncate 32).toNat
    ⌜rb'.x0 = if id < slots.length then slots[id]! else 0#64⌝ ∗
    FrcHandlesOwn m rb.x0 slots cap

#derive_abi_frames frcHandlesGetSpec

/-- AAPCS64 contract for `frc_handles_free_slot(h, id)`. -/
@[expose] public def frcHandlesFreeSlotSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    FrcHandlesOwn m rb.x0 slots cap
  post := fun rb rb' =>
    let id := (rb.x1.truncate 32).toNat
    ⌜rb'.x0 = if id < slots.length then slots[id]! else 0#64⌝ ∗
    FrcHandlesOwn m rb.x0 (if id < slots.length then slots.set id 0#64 else slots) cap

#derive_abi_frames frcHandlesFreeSlotSpec

/-- AAPCS64 contract for `frc_handles_alloc(h, ptr, out_id)` covering both rejection
    (`ptr = NULL` or `slots.length ≥ 0xffffffff`, returning `1`) and non-OOM allocation
    (returning `0`, storing `(uint32_t)slots.length` into `*out_id`, and appending `ptr`). -/
@[expose] public def frcHandlesAllocSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap physAvail slotsAvail : Nat) :
    AbiSpec where
  stackNeed := 48 + m.reallocStackNeed
  pre := fun rb =>
    ⌜(rb.x1 ≠ 0#64 ∧ slots.length < 0xffffffff →
        frcHandlesNextCap slots.length cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        frcHandlesAllocPhysNeed slots.length cap ≤ physAvail ∧
        frcHandlesAllocSlotsNeed slots.length cap ≤ slotsAvail)⌝ ∗
    ptsToUninit rb.x2 4 ∗
    FrcHandlesOwn m rb.x0 slots cap ∗
    m.Heap physAvail slotsAvail
  post := fun rb rb' =>
    if rb.x1 = 0#64 ∨ 0xffffffff ≤ slots.length then
      ⌜rb'.x0 = 1#64⌝ ∗
      ptsToUninit rb.x2 4 ∗
      FrcHandlesOwn m rb.x0 slots cap ∗
      m.Heap physAvail slotsAvail
    else
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsToU32 rb.x2 .full (BitVec.ofNat 32 slots.length) ∗
      FrcHandlesOwn m rb.x0 (slots ++ [rb.x1]) (frcHandlesNextCap slots.length cap) ∗
      m.Heap (frcHandlesAllocPhysAfter slots.length cap physAvail)
        (frcHandlesAllocSlotsAfter slots.length cap slotsAvail)

#derive_abi_frames frcHandlesAllocSpec

/-- AAPCS64 callback contract for a handle destructor `dtor(ptr, ctx)` invoked on each non-null
    slot during `frc_handles_clear_all`. Consumes `SlotInv ptr`, threads `CtxInv`, and preserves
    at least `(minPhys, minSlots)` inside `m.Heap`. -/
@[expose] public def frcHandleDtorSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (SlotInv : BitVec 64 → SepProp) (CtxInv : SepProp)
    (ctxPtr : BitVec 64) (minPhys minSlots dtorStack : Nat) : AbiSpec where
  stackNeed := dtorStack
  pre := fun rb =>
    ∃ₛ (phys slots : Nat),
      ⌜rb.x0 ≠ 0#64 ∧ rb.x1 = ctxPtr ∧ minPhys ≤ phys ∧ minSlots ≤ slots⌝ ∗
      SlotInv rb.x0 ∗ CtxInv ∗ m.Heap phys slots
  post := fun _rb _rb' =>
    ∃ₛ (phys' slots' : Nat),
      ⌜minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗
      CtxInv ∗ m.Heap phys' slots'

#derive_abi_frames frcHandleDtorSpec

/-- AAPCS64 fast-path contract for `frc_handles_clear_all(h, NULL, ctx)` when `dtor = NULL`:
    frees `h->slots`, refunds `frcHandlesFreeRefund cap`, and resets `*h` to `{NULL, 0, 0}`. -/
@[expose] public def frcHandlesClearAllNullSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (slots : List (BitVec 64))
    (cap physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 48 + m.freeStackNeed
  pre := fun rb =>
    ⌜rb.x1 = 0#64⌝ ∗
    FrcHandlesOwn m rb.x0 slots cap ∗
    m.Heap physAvail slotsAvail
  post := fun rb _rb' =>
    FrcHandlesOwn m rb.x0 [] 0 ∗
    m.Heap (physAvail + frcHandlesFreeRefund cap) slotsAvail

#derive_abi_frames frcHandlesClearAllNullSpec

/-- AAPCS64 destructor-callback contract for `frc_handles_clear_all(h, dtor, ctx)` (`dtor ≠ NULL`):
    invokes `dtor(p, ctx)` on every non-null slot `p` (consuming `FrcHandleSlotsInv SlotInv slots`),
    frees `h->slots`, and resets `*h` to `{NULL, 0, 0}`. -/
@[expose] public def frcHandlesClearAllSpec {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (SlotInv : BitVec 64 → SepProp) (CtxInv : SepProp)
    (dtor ctxPtr : BitVec 64) (slots : List (BitVec 64))
    (cap physAvail slotsAvail minPhys minSlots dtorStack : Nat) : AbiSpec where
  stackNeed := 48 + max dtorStack m.freeStackNeed
  pre := fun rb =>
    ⌜rb.x1 = dtor ∧ dtor ≠ 0#64 ∧ rb.x2 = ctxPtr ∧
      minPhys ≤ physAvail ∧ minSlots ≤ slotsAvail⌝ ∗
    FrcHandlesOwn m rb.x0 slots cap ∗
    FrcHandleSlotsInv SlotInv slots ∗
    CtxInv ∗
    m.Heap physAvail slotsAvail
  post := fun rb _rb' =>
    ∃ₛ (physEnd slotsEnd : Nat),
      ⌜minPhys + frcHandlesFreeRefund cap ≤ physEnd ∧ minSlots ≤ slotsEnd⌝ ∗
      FrcHandlesOwn m rb.x0 [] 0 ∗
      CtxInv ∗
      m.Heap physEnd slotsEnd

#derive_abi_frames frcHandlesClearAllSpec

/-! ## 4. Private Packing & Arithmetic Helpers -/

private theorem frcHandlesOwn_empty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {hPtr : BitVec 64}
    (halign : hPtr.toNat % 8 = 0) (hbound : hPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 hPtr .full 0#64 ∗
      ptsToU64 (hPtr + 8#64) .full 0#64 ∗
      ptsToU64 (hPtr + 16#64) .full 0#64) ⊢
      FrcHandlesOwn m hPtr [] 0 := by
  unfold FrcHandlesOwn
  refine pure_sepConj_intro_left ⟨halign, hbound, by simp, by omega⟩ ?_
  refine Entails.trans ?_ (sepOr_intro_left _ _)
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl

private theorem frcHandlesOwn_nonempty {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {hPtr bufPtr : BitVec 64} {slots : List (BitVec 64)} {cap : Nat}
    (halign : hPtr.toNat % 8 = 0) (hbound : hPtr.toNat + 24 ≤ 2 ^ 64)
    (hlen : slots.length ≤ cap) (hcap_u32 : cap ≤ 0xffffffff)
    (hpos : 0 < cap) (hne : bufPtr ≠ 0#64) (hbuf_align : bufPtr.toNat % 16 = 0)
    (hmax : cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ) (hbuf_bound : bufPtr.toNat + cap * 8 ≤ 2 ^ 64) :
    (ptsToU64 hPtr .full bufPtr ∗
      ptsToU64 (hPtr + 8#64) .full (BitVec.ofNat 64 slots.length) ∗
      ptsToU64 (hPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      m.Block bufPtr (cap * 8) ∗
      PtsToU64Array bufPtr .full slots ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8)) ((cap - slots.length) * 8)) ⊢
      FrcHandlesOwn m hPtr slots cap := by
  unfold FrcHandlesOwn
  refine pure_sepConj_intro_left ⟨halign, hbound, hlen, hcap_u32⟩ ?_
  refine Entails.trans ?_ (sepOr_intro_right _ _)
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  exact pure_sepConj_intro_left ⟨hpos, hne, hbuf_align, hmax, hbuf_bound⟩ Entails.rfl

private theorem frcHandlesOwn_empty_pair {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {hPtr : BitVec 64}
    (halign : hPtr.toNat % 8 = 0) (hbound : hPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsTo hPtr .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (hPtr + 16#64) .full (leBytes64 0#64)) ⊢
      FrcHandlesOwn m hPtr [] 0 := by
  rw [ptsTo_append (by decide), show (leBytes64 0#64).length = 8 by decide, sepConj_assoc]
  exact frcHandlesOwn_empty m halign hbound

private theorem leBytes64_length_eq (x : BitVec 64) : (Arm64.leBytes64 x).length = 8 := by
  simp [Arm64.leBytes64]

private theorem flatMap_leBytes64_length (xs : List (BitVec 64)) :
    (xs.flatMap Arm64.leBytes64).length = xs.length * 8 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, leBytes64_length_eq, ih]
    omega

private theorem ptsToU64Array_eq_flatMap (base : BitVec 64) (xs : List (BitVec 64))
    (h264 : xs.length * 8 ≤ 2 ^ 64) :
    PtsToU64Array base .full xs = ptsTo base .full (xs.flatMap Arm64.leBytes64) :=
  (ptsTo_flatMap_eq_PtsToArray (fun x _ => leBytes64_length_eq x) (by omega)).symm

private theorem ptsToU64Array_append_one (base : BitVec 64) (xs : List (BitVec 64))
    (x : BitVec 64) :
    (PtsToU64Array base .full xs ∗ ptsToU64 (base + BitVec.ofNat 64 (xs.length * 8)) .full x) =
      PtsToU64Array base .full (xs ++ [x]) := by
  unfold PtsToU64Array
  rw [PtsToArray_append, PtsToArray_singleton, Nat.mul_comm 8 xs.length]
  rfl

private theorem bv64_shl3_eq_mul8 (n : Nat) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (8 * n) := by
  bv_solve

private theorem bv64_shl3_eq_mul8_comm (n : Nat) :
    BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (n * 8) := by
  bv_solve

/-! ## 5. `frc_handles_init` Proof -/

public theorem frc_handles_init_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) :
    AbiCallOk onExit (pl.atomAddr frc_handles_initAtom.id)
      (CodeAtomLoaded frc_handles_initAtom pl) (frcHandlesInitSpec m) := by
  sym_open_inv frcHandlesInitSpec as ⟨halign, hbound⟩
  sym_steps
  sep_apply (frcHandlesOwn_empty_pair m halign (by omega))
  sym_ret

@[fn_spec "frc_handles_init"]
public theorem frc_handles_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hpl : FrcHandlesPlacement pl) :
    AbiCallOk onExit (pl.symAddr "frc_handles_init")
      (FrcHandlesCtx pl) (frcHandlesInitSpec m) := by
  rw [hpl.sym_init]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel) (frc_handles_init_atom_ok m)

/-! ## 6. `frc_handles_get` Proof -/

private theorem w_mov_zext32_shl3 (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 v))) <<< 3 =
      BitVec.ofNat 64 (8 * (v.truncate 32).toNat) := by
  bv_solve

public theorem frc_handles_get_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat) :
    AbiCallOk onExit (pl.atomAddr frc_handles_getAtom.id)
      (CodeAtomLoaded frc_handles_getAtom pl) (frcHandlesGetSpec m slots cap) := by
  sym_open_inv [frcHandlesGetSpec, FrcHandlesOwn] as ⟨halign, hbound, hlen_cap, hcap_u32⟩
  sym_split_or
  · sym_open_inv as ⟨hcap0, hslots⟩
    subst hcap0; subst hslots
    sym_steps
    sym_branch hbr
    · sym_steps
      sep_apply (frcHandlesOwn_empty m halign hbound)
      sym_ret
    · exfalso
      bv_solve
  · sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
    sym_steps
    sym_branch hbr
    · have hge : slots.length ≤ (rb0.x1.truncate 32).toNat := by bv_solve
      sym_steps
      sep_apply (frcHandlesOwn_nonempty m halign hbound hlen_cap hcap_u32 hpos hne
        hbuf_align hmax hbuf_bound)
      sym_ret
      intro hlt
      simp only [BitVec.toNat_setWidth] at hge
      omega
    · have hlt : (rb0.x1.truncate 32).toNat < slots.length := by bv_solve
      sym_step
      have haddr :
          bufPtr +
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))) <<< 3) =
            bufPtr + BitVec.ofNat 64 (8 * (rb0.x1.truncate 32).toNat) := by
        rw [w_mov_zext32_shl3]
      sep_rw [PtsToArray_focus_eq (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) hlt haddr]
      sym_step
      sep_apply (PtsToArray_unfocus_ro (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := slots) (i := (rb0.x1.truncate 32).toNat)
        (bs := Arm64.leBytes64 (slots[(rb0.x1.truncate 32).toNat]'hlt)) haddr
        (fun _ => rfl))
      sep_apply (frcHandlesOwn_nonempty m halign hbound hlen_cap hcap_u32 hpos hne
        hbuf_align hmax hbuf_bound)
      sym_ret
      have hlt' : rb0.x1.toNat % 4294967296 < slots.length := by
        simpa [BitVec.toNat_setWidth] using hlt
      simp only [hlt', ↓reduceIte, List.getElem?_eq_getElem hlt', Option.getD_some]

@[fn_spec "frc_handles_get"]
public theorem frc_handles_get_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat)
    (hpl : FrcHandlesPlacement pl) :
    AbiCallOk onExit (pl.symAddr "frc_handles_get")
      (FrcHandlesCtx pl) (frcHandlesGetSpec m slots cap) := by
  rw [hpl.sym_get]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel)
    (frc_handles_get_atom_ok m slots cap)

/-! ## 7. `frc_handles_free_slot` Proof -/

public theorem frc_handles_free_slot_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat) :
    AbiCallOk onExit (pl.atomAddr frc_handles_free_slotAtom.id)
      (CodeAtomLoaded frc_handles_free_slotAtom pl) (frcHandlesFreeSlotSpec m slots cap) := by
  sym_open_inv [frcHandlesFreeSlotSpec, FrcHandlesOwn] as ⟨halign, hbound, hlen_cap, hcap_u32⟩
  sym_split_or
  · sym_open_inv as ⟨hcap0, hslots⟩
    subst hcap0; subst hslots
    sym_steps
    sym_branch hbr
    · sym_steps
      sep_apply (frcHandlesOwn_empty m halign hbound)
      sym_ret
    · exfalso
      bv_solve
  · sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
    sym_steps
    sym_branch hbr
    · have hge : slots.length ≤ (rb0.x1.truncate 32).toNat := by bv_solve
      sym_steps
      have hnot : ¬ (rb0.x1.truncate 32).toNat < slots.length := by omega
      simp only [hnot, ↓reduceIte]
      sep_apply (frcHandlesOwn_nonempty m halign hbound hlen_cap hcap_u32 hpos hne
        hbuf_align hmax hbuf_bound)
      sym_ret
    · have hlt : (rb0.x1.truncate 32).toNat < slots.length := by bv_solve
      sym_step
      have haddr :
          bufPtr +
            (BitVec.zeroExtend 64
              (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                  BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))) <<< 3) =
            bufPtr + BitVec.ofNat 64 (8 * (rb0.x1.truncate 32).toNat) := by
        rw [w_mov_zext32_shl3]
      sep_rw [PtsToArray_focus_eq (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) hlt haddr]
      sym_steps
      sep_apply (PtsToArray_unfocus_set (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := slots) (i := (rb0.x1.truncate 32).toNat)
        (v := 0#64) haddr rfl)
      have hlen_set : (slots.set (rb0.x1.truncate 32).toNat 0#64).length = slots.length :=
        List.length_set
      have hlen_set_le : (slots.set (rb0.x1.truncate 32).toNat 0#64).length ≤ cap := by
        omega
      simp only [hlt, ↓reduceIte]
      have hpack :
          (ptsToU64 rb0.x0 .full bufPtr ∗
            ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 slots.length) ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
            m.Block bufPtr (cap * 8) ∗
            PtsToU64Array bufPtr .full (slots.set (rb0.x1.truncate 32).toNat 0#64) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8))
              ((cap - slots.length) * 8)) ⊢
            FrcHandlesOwn m rb0.x0 (slots.set (rb0.x1.truncate 32).toNat 0#64) cap := by
        simpa only [hlen_set] using
          frcHandlesOwn_nonempty m halign hbound hlen_set_le hcap_u32 hpos hne
            hbuf_align hmax hbuf_bound
      sep_apply hpack
      sym_ret
      have hlt' : rb0.x1.toNat % 4294967296 < slots.length := by
        simpa [BitVec.toNat_setWidth] using hlt
      simp only [List.getElem?_eq_getElem hlt', Option.getD_some]

@[fn_spec "frc_handles_free_slot"]
public theorem frc_handles_free_slot_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap : Nat)
    (hpl : FrcHandlesPlacement pl) :
    AbiCallOk onExit (pl.symAddr "frc_handles_free_slot")
      (FrcHandlesCtx pl) (frcHandlesFreeSlotSpec m slots cap) := by
  rw [hpl.sym_free_slot]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel)
    (frc_handles_free_slot_atom_ok m slots cap)

/-! ## 8. `frc_handles_alloc` Proof -/

private theorem max_malloc_req_div8_le_u32 {n : Nat}
    (h : n * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ) : n ≤ 0xffffffff := by
  unfold Mallocng.Pure.MAX_MALLOC_REQ at h
  omega

public theorem frc_handles_alloc_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap physAvail slotsAvail : Nat)
    (hven : pl.veneerAt frc_handles_allocAtom.id 0x60 = none) :
    AbiCallOk onExit (pl.atomAddr frc_handles_allocAtom.id)
      (CodeAtomLoaded frc_handles_allocAtom pl ∗ m.Ctx)
      (frcHandlesAllocSpec m slots cap physAvail slotsAvail) := by
  sym_open_inv frcHandlesAllocSpec as ⟨hpre⟩
  sym_branch hcbz
  · have hnull : rb0.x1 = 0#64 := beq_iff_eq.mp hcbz
    sym_steps
    simp only [hnull, true_or, ↓reduceIte]
    sym_ret
  · have hptr_ne : rb0.x1 ≠ 0#64 := beq_eq_false_iff_ne.mp hcbz
    sep_rw [show FrcHandlesOwn m rb0.x0 slots cap =
        (⌜rb0.x0.toNat % 8 = 0 ∧
          rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧
          slots.length ≤ cap ∧
          cap ≤ 0xffffffff⌝ ∗
        ((⌜cap = 0 ∧ slots = []⌝ ∗
            ptsToU64 rb0.x0 .full 0#64 ∗
            ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗
            ptsToU64 (rb0.x0 + 16#64) .full 0#64) ∨ₛ
          (∃ₛ bufPtr : BitVec 64,
            ⌜0 < cap ∧
              bufPtr ≠ 0#64 ∧
              bufPtr.toNat % 16 = 0 ∧
              cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
              bufPtr.toNat + cap * 8 ≤ 2 ^ 64⌝ ∗
            ptsToU64 rb0.x0 .full bufPtr ∗
            ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 slots.length) ∗
            ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
            m.Block bufPtr (cap * 8) ∗
            PtsToU64Array bufPtr .full slots ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8))
              ((cap - slots.length) * 8)))) from rfl]
    sym_open_inv as ⟨halign, hbound, hlen_cap, hcap_u32⟩
    sym_split_or
    · -- Empty table (`cap = 0`, `slots = []`): grows via `realloc(NULL, 128)`.
      sym_open_inv as ⟨hcap0, hslots⟩
      subst hcap0; subst hslots
      have hbud := hpre ⟨hptr_ne, by simp⟩
      simp only [frcHandlesNextCap, frcHandlesAllocPhysNeed, frcHandlesAllocSlotsNeed,
        List.length_nil, Nat.not_lt_zero, ↓reduceIte] at hbud
      rcases hbud with ⟨hmax128, hphys128, hslots128⟩
      sym_steps to 0x1c
      sym_stack_alloc 48
      stack_frame split (rb0.sp - 48#64) [16, 16, 16]
      sym_steps to 0x60
      sym_call (m.realloc_null_ok physAvail slotsAvail)
      -- Post-`realloc(NULL, 128)`: `rb_ret.x0 = ns ≠ 0#64`.
      sym_open_inv as ⟨hns_ne, hns_align, _hns_va, hns_bound⟩
      have h128 : (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) <<< 3).toNat = 128 := rfl
      rw [h128] at hns_bound
      sym_branch hns_cbz
      · exfalso; exact hns_ne (beq_iff_eq.mp hns_cbz)
      · sym_steps to 0x84
        sep_rw [show ptsToUninit rb_ret.x0
              (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) <<< 3).toNat =
            (ptsToUninit rb_ret.x0 8 ∗ ptsToUninit (rb_ret.x0 + 8#64) 120) by
          rw [h128, show (128 : Nat) = 8 + 120 by rfl, ptsToUninit_add (by omega)]]
        sep_rw [show m.Block rb_ret.x0
              (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) <<< 3).toNat =
            m.Block rb_ret.x0 (16 * 8) by rw [h128]]
        sep_rw [show m.Heap
              (physAvail - Mallocng.Pure.mallocPhysCost
                (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) <<< 3).toNat)
              (slotsAvail - Mallocng.Pure.mallocSlotsCost
                (BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) <<< 3).toNat) =
            m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (16 * 8))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (16 * 8)) by rw [h128]]
        sym_steps
        sym_stack_free
        simp only [hptr_ne, ↓reduceIte, List.nil_append, List.length_nil,
          frcHandlesNextCap, frcHandlesAllocPhysAfter, frcHandlesAllocSlotsAfter,
          Nat.not_lt_zero, false_or, show ¬ (4294967295 ≤ 0) by decide]
        have harr : ptsToU64 rb_ret.x0 .full rb0.x1 = PtsToU64Array rb_ret.x0 .full [rb0.x1] := by
          unfold PtsToU64Array; rw [PtsToArray_singleton]; rfl
        sep_rw [harr]
        have hpack := frcHandlesOwn_nonempty m (slots := [rb0.x1]) (cap := 16)
          halign hbound (by simp) (by omega) (by omega) hns_ne hns_align hmax128 (by omega)
        simp only [List.length_singleton, Nat.one_mul,
          show (16 - 1) * 8 = 120 by rfl] at hpack
        sep_apply hpack
        sym_ret
    · -- Non-empty table (`0 < cap`).
      sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
      sym_steps to 0x10
      sym_branch hlen_ok
      · -- `slots.length < 0xffffffff`.
        have hlen_lt : slots.length < 0xffffffff := by bv_solve
        have hbud := hpre ⟨hptr_ne, hlen_lt⟩
        sym_stack_alloc 48
        stack_frame split (rb0.sp - 48#64) [16, 16, 16]
        sym_steps to 0x38
        sym_branch hcap_ne
        · -- Fast path: `slots.length < cap` (no `realloc`).
          have hlt_cap : slots.length < cap := by bv_solve
          have hrem_split : (cap - slots.length) * 8 = 8 + (cap - (slots.length + 1)) * 8 := by
            omega
          have haddr_off :
              bufPtr + (BitVec.ofNat 64 slots.length <<< 3) =
                bufPtr + BitVec.ofNat 64 (slots.length * 8) := by
            rw [bv64_shl3_eq_mul8_comm]
          have hnext_addr :
              bufPtr + BitVec.ofNat 64 (slots.length * 8) + 8#64 =
                bufPtr + BitVec.ofNat 64 ((slots.length + 1) * 8) := by
            bv_solve
          sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8))
                ((cap - slots.length) * 8) =
              (ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8)) 8 ∗
               ptsToUninit (bufPtr + BitVec.ofNat 64 ((slots.length + 1) * 8))
                 ((cap - (slots.length + 1)) * 8)) by
            rw [hrem_split, ptsToUninit_add (by omega), hnext_addr]]
          sym_steps
          sym_stack_free
          have hcond : ¬ (rb0.x1 = 0#64 ∨ 0xffffffff ≤ slots.length) := by
            intro h; rcases h with h | h; exact hptr_ne h; omega
          simp only [hcond, ↓reduceIte, frcHandlesNextCap, frcHandlesAllocPhysAfter,
            frcHandlesAllocSlotsAfter, hlt_cap]
          sep_rw [ptsToU64Array_append_one bufPtr slots rb0.x1]
          have hlen_app : (slots ++ [rb0.x1]).length = slots.length + 1 := by simp
          have hpack :
              (ptsToU64 rb0.x0 .full bufPtr ∗
                ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 slots.length + 1#64) ∗
                ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
                m.Block bufPtr (cap * 8) ∗
                PtsToU64Array bufPtr .full (slots ++ [rb0.x1]) ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 ((slots.length + 1) * 8))
                  ((cap - (slots.length + 1)) * 8)) ⊢
                FrcHandlesOwn m rb0.x0 (slots ++ [rb0.x1]) cap := by
            have hadd1 : BitVec.ofNat 64 slots.length + 1#64 =
                BitVec.ofNat 64 (slots ++ [rb0.x1]).length := by
              rw [hlen_app]; bv_solve
            rw [hadd1]
            simpa only [hlen_app] using
              frcHandlesOwn_nonempty m (slots := slots ++ [rb0.x1]) halign hbound (by omega)
                hcap_u32 hpos hne hbuf_align hmax hbuf_bound
          sep_apply hpack
          sym_ret
        · -- Growth path: `slots.length = cap`, `0 < cap`, calls `realloc(bufPtr, cap * 2 * 8)`.
          have heq_cap : slots.length = cap := by bv_solve
          have hnot_lt : ¬ slots.length < cap := by omega
          have hcap_ne0 : cap ≠ 0 := by omega
          simp only [frcHandlesNextCap, frcHandlesAllocPhysNeed, frcHandlesAllocSlotsNeed,
            hnot_lt, hcap_ne0, ↓reduceIte] at hbud
          rcases hbud with ⟨hmax_new, hphys_new, hslots_new⟩
          have hcap2_u32 : cap * 2 ≤ 0xffffffff := max_malloc_req_div8_le_u32 hmax_new
          sym_steps to 0x60
          have hflat_len : (slots.flatMap Arm64.leBytes64).length = cap * 8 := by
            rw [flatMap_leBytes64_length, heq_cap]
          have hnew_req_eq :
              ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat = cap * 2 * 8 := by
            bv_solve
          have hncap_eq :
              (if (BitVec.ofNat 64 slots.length == 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                else BitVec.ofNat 64 slots.length <<< 1) = BitVec.ofNat 64 (cap * 2) := by
            bv_solve
          have hpre_le : (slots.flatMap Arm64.leBytes64).length ≤
              ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat := by
            rw [hflat_len, hnew_req_eq]; omega
          have hpre_pos : 1 ≤
              ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat := by
            rw [hnew_req_eq]; omega
          have hpre_max :
              ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                  BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat ≤
                Mallocng.Pure.MAX_MALLOC_REQ := by
            rw [hnew_req_eq]; exact hmax_new
          have hpre_phys :
              Mallocng.Pure.reallocPhysCost
                ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                    BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                  else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat ≤ physAvail := by
            rw [hnew_req_eq]; exact hphys_new
          have hpre_slots :
              Mallocng.Pure.reallocSlotsCost
                ((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                    BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                  else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat ≤ slotsAvail := by
            rw [hnew_req_eq]; exact hslots_new
          sep_rw [ptsToU64Array_eq_flatMap bufPtr slots (by omega)]
          sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (slots.length * 8))
                ((cap - slots.length) * 8) = emp by
            rw [heq_cap, Nat.sub_self, Nat.zero_mul, ptsToUninit_zero]]
          sep_rw [show m.Block bufPtr (cap * 8) =
              m.Block bufPtr (slots.flatMap Arm64.leBytes64).length by
            rw [hflat_len]]
          sym_call (m.realloc_full_ok_in_ctx (ctx := m.Ctx) Entails.rfl bufPtr
            (slots.flatMap Arm64.leBytes64) physAvail slotsAvail)
          -- Post-`realloc`: `rb_ret.x0 = ns ≠ 0#64`.
          sym_open_inv as ⟨hns_ne, hns_align, _hns_va, hns_bound⟩
          rw [hnew_req_eq] at hns_bound
          sym_branch hns_cbz
          · exfalso; exact hns_ne (beq_iff_eq.mp hns_cbz)
          · sym_steps to 0x84
            sep_rw [(ptsToU64Array_eq_flatMap rb_ret.x0 slots (by omega)).symm]
            have hrem_split : cap * 2 * 8 - (slots.flatMap Arm64.leBytes64).length =
                8 + (cap * 2 - (slots.length + 1)) * 8 := by
              rw [hflat_len]; omega
            have haddr_off :
                rb_ret.x0 + (BitVec.ofNat 64 slots.length <<< 3) =
                  rb_ret.x0 + BitVec.ofNat 64 (slots.length * 8) := by
              rw [bv64_shl3_eq_mul8_comm]
            have hnext_addr :
                rb_ret.x0 + BitVec.ofNat 64 (slots.length * 8) + 8#64 =
                  rb_ret.x0 + BitVec.ofNat 64 ((slots.length + 1) * 8) := by
              bv_solve
            sep_rw [show ptsToUninit
                  (rb_ret.x0 + BitVec.ofNat 64 (slots.flatMap Arm64.leBytes64).length)
                  (((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                      BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                     else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat -
                    (slots.flatMap Arm64.leBytes64).length) =
                (ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 (slots.length * 8)) 8 ∗
                 ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 ((slots.length + 1) * 8))
                   ((cap * 2 - (slots.length + 1)) * 8)) by
              rw [hnew_req_eq, hrem_split, ptsToUninit_add (by omega), hflat_len, ← heq_cap,
                hnext_addr]]
            sep_rw [show m.Block rb_ret.x0
                  (((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                      BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                     else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat) =
                m.Block rb_ret.x0 (cap * 2 * 8) by
              rw [hnew_req_eq]]
            sep_rw [show m.Heap
                  (physAvail - Mallocng.Pure.reallocPhysCost
                    (((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                        BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                       else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat) +
                    Mallocng.Pure.freePhysRefund (slots.flatMap Arm64.leBytes64).length)
                  (slotsAvail - Mallocng.Pure.reallocSlotsCost
                    (((if (BitVec.ofNat 64 slots.length == 0#64) = true then
                        BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                       else BitVec.ofNat 64 slots.length <<< 1) <<< 3).toNat)) =
                m.Heap (frcHandlesAllocPhysAfter slots.length cap physAvail)
                  (frcHandlesAllocSlotsAfter slots.length cap slotsAvail) by
              simp only [frcHandlesAllocPhysAfter, frcHandlesAllocSlotsAfter, hnot_lt, hcap_ne0,
                ↓reduceIte, hnew_req_eq, hflat_len]]
            sym_steps
            sym_stack_free
            have hcond : ¬ (rb0.x1 = 0#64 ∨ 0xffffffff ≤ slots.length) := by
              intro h; rcases h with h | h; exact hptr_ne h; omega
            simp only [hcond, ↓reduceIte, frcHandlesNextCap, hnot_lt, hcap_ne0]
            sep_rw [ptsToU64Array_append_one rb_ret.x0 slots rb0.x1]
            have hlen_app : (slots ++ [rb0.x1]).length = slots.length + 1 := by simp
            have hpack :
                (ptsToU64 rb0.x0 .full rb_ret.x0 ∗
                  ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 slots.length + 1#64) ∗
                  ptsToU64 (rb0.x0 + 16#64) .full
                    (if (BitVec.ofNat 64 slots.length == 0#64) = true then
                      BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)
                     else BitVec.ofNat 64 slots.length <<< 1) ∗
                  m.Block rb_ret.x0 (cap * 2 * 8) ∗
                  PtsToU64Array rb_ret.x0 .full (slots ++ [rb0.x1]) ∗
                  ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 ((slots.length + 1) * 8))
                    ((cap * 2 - (slots.length + 1)) * 8)) ⊢
                  FrcHandlesOwn m rb0.x0 (slots ++ [rb0.x1]) (cap * 2) := by
              have hadd1 : BitVec.ofNat 64 slots.length + 1#64 =
                  BitVec.ofNat 64 (slots ++ [rb0.x1]).length := by
                rw [hlen_app]; bv_solve
              rw [hadd1, hncap_eq]
              simpa only [hlen_app] using
                frcHandlesOwn_nonempty m (slots := slots ++ [rb0.x1]) halign hbound (by omega)
                  hcap2_u32 (by omega) hns_ne hns_align hmax_new (by omega)
            sep_apply hpack
            sym_ret
      · -- `slots.length ≥ 0xffffffff`: returns `1`.
        have hlen_ge : 0xffffffff ≤ slots.length := by bv_solve
        sym_steps
        have hcond : rb0.x1 = 0#64 ∨ 0xffffffff ≤ slots.length := Or.inr hlen_ge
        simp only [hcond, ↓reduceIte]
        sep_apply (frcHandlesOwn_nonempty m halign hbound hlen_cap hcap_u32 hpos hne
          hbuf_align hmax hbuf_bound)
        sym_ret

@[fn_spec "frc_handles_alloc"]
public theorem frc_handles_alloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (slots : List (BitVec 64)) (cap physAvail slotsAvail : Nat)
    (hpl : FrcHandlesPlacement pl) :
    AbiCallOk onExit (pl.symAddr "frc_handles_alloc")
      (FrcHandlesCtx pl ∗ m.Ctx)
      (frcHandlesAllocSpec m slots cap physAvail slotsAvail) := by
  rw [hpl.sym_alloc]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel)
    (frc_handles_alloc_atom_ok m slots cap physAvail slotsAvail hpl.ven_alloc_realloc)

/-! ## 9. `frc_handles_clear_all` Proofs (Fast `dtor = NULL` & General `dtor` Callback) -/

/-- Callee-saved registers not spilled onto `frc_handles_clear_all`'s 48-byte stack frame. -/
private structure ClearAllFramePreserved (rb0 rb : MachineRegs) : Prop where
  sp_eq : rb.sp = rb0.sp - 48#64
  x19_eq : rb.x19 = rb0.x0
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

/-- The three 16-byte callee-saved register pairs spilled by `frc_handles_clear_all`'s prologue. -/
private def ClearAllSavedFrame (rb0 : MachineRegs) : SepProp :=
  ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Shared tail at `frc_handles_clear_all+0x5c`: frees `h->slots`, resets `*h` to `{NULL, 0, 0}`,
    restores the 48-byte callee-saved frame, and returns to `rb0.x30`. -/
private theorem frc_handles_clear_all_tail_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_handles_clear_allAtom pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hven : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none)
    {rb0 rb : MachineRegs} {stackRem : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hframe_stack : m.freeStackNeed ≤ stackRem)
    (hf : ClearAllFramePreserved rb0 rb)
    {curSlots : List (BitVec 64)} {cap physAvail slotsAvail : Nat} :
    Reaches onExit (pl.atomAddr frc_handles_clear_allAtom.id + 0x5c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) stackRem ∗
        ClearAllSavedFrame rb0 ∗
        FrcHandlesOwn m rb0.x0 curSlots cap ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (48 + stackRem) ∗
        FrcHandlesOwn m rb0.x0 [] 0 ∗
        m.Heap (physAvail + frcHandlesFreeRefund cap) slotsAvail) := by
  rcases hf with ⟨hsp_cur, hx19, hx23, hx24, hx25, hx26, hx27, hx28,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrb_eq : rb = { rb with sp := rb0.sp - 48#64, x19 := rb0.x0 } := by
    cases rb; simp_all
  sep_rw [show regsOwn rb = regsOwn { rb with sp := rb0.sp - 48#64, x19 := rb0.x0 } by
    rw [← hrb_eq]]
  sep_rw [show ClearAllSavedFrame rb0 =
      (ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
       ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
       ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)) from rfl]
  sep_rw [show FrcHandlesOwn m rb0.x0 curSlots cap =
      (⌜rb0.x0.toNat % 8 = 0 ∧
        rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧
        curSlots.length ≤ cap ∧
        cap ≤ 0xffffffff⌝ ∗
      ((⌜cap = 0 ∧ curSlots = []⌝ ∗
          ptsToU64 rb0.x0 .full 0#64 ∗
          ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗
          ptsToU64 (rb0.x0 + 16#64) .full 0#64) ∨ₛ
        (∃ₛ bufPtr : BitVec 64,
          ⌜0 < cap ∧
            bufPtr ≠ 0#64 ∧
            bufPtr.toNat % 16 = 0 ∧
            cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            bufPtr.toNat + cap * 8 ≤ 2 ^ 64⌝ ∗
          ptsToU64 rb0.x0 .full bufPtr ∗
          ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 curSlots.length) ∗
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          m.Block bufPtr (cap * 8) ∗
          PtsToU64Array bufPtr .full curSlots ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (curSlots.length * 8))
            ((cap - curSlots.length) * 8)))) from rfl]
  sym_open_inv as ⟨halign, hbound, hlen_cap, hcap_u32⟩
  sym_split_or
  · sym_open_inv as ⟨hcap0, hcur0⟩
    subst hcap0; subst hcur0
    norm_regs
    sym_steps to 0x60
    sym_call (m.free_null_ok_in_ctx hmctx physAvail slotsAvail)
    have hd8' := hcs.d8_eq.trans hd8
    have hd9' := hcs.d9_eq.trans hd9
    have hd10' := hcs.d10_eq.trans hd10
    have hd11' := hcs.d11_eq.trans hd11
    have hd12' := hcs.d12_eq.trans hd12
    have hd13' := hcs.d13_eq.trans hd13
    have hd14' := hcs.d14_eq.trans hd14
    have hd15' := hcs.d15_eq.trans hd15
    sym_steps
    sym_stack_free
    simp only [frcHandlesFreeRefund, ↓reduceIte, Nat.add_zero]
    sep_apply (frcHandlesOwn_empty m halign hbound)
    sym_ret
  · sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
    norm_regs
    sym_steps to 0x60
    sep_rw [ptsToU64Array_eq_flatMap bufPtr curSlots (by omega)]
    have hflat_len : (curSlots.flatMap Arm64.leBytes64).length = curSlots.length * 8 :=
      flatMap_leBytes64_length curSlots
    sep_rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (curSlots.length * 8))
          ((cap - curSlots.length) * 8) =
        ptsToUninit (bufPtr + BitVec.ofNat 64 (curSlots.flatMap Arm64.leBytes64).length)
          (cap * 8 - (curSlots.flatMap Arm64.leBytes64).length) by
      rw [hflat_len, Nat.sub_mul]]
    sym_bupd (m.reclaim_vec_prefix (ptr := bufPtr) (bs := curSlots.flatMap Arm64.leBytes64)
      (req := cap * 8) (by omega) (by omega))
    sym_call (m.free_block_ok_in_ctx hmctx bufPtr (cap * 8) physAvail slotsAvail)
    have hd8' := hcs.d8_eq.trans hd8
    have hd9' := hcs.d9_eq.trans hd9
    have hd10' := hcs.d10_eq.trans hd10
    have hd11' := hcs.d11_eq.trans hd11
    have hd12' := hcs.d12_eq.trans hd12
    have hd13' := hcs.d13_eq.trans hd13
    have hd14' := hcs.d14_eq.trans hd14
    have hd15' := hcs.d15_eq.trans hd15
    sym_steps
    sym_stack_free
    have hcap_ne0 : cap ≠ 0 := by omega
    simp only [frcHandlesFreeRefund, hcap_ne0, ↓reduceIte]
    sep_apply (frcHandlesOwn_empty m halign hbound)
    sym_ret

/-- Wrapper lifting `frc_handles_clear_all_tail_ok` into the existential-budget postcondition of
    `frcHandlesClearAllSpec` with framed `CtxInv`. -/
private theorem frc_handles_clear_all_tail_dtor_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) {ctx CtxInv : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_handles_clear_allAtom pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hven : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none)
    {rb0 rb : MachineRegs} {stackRem minPhys minSlots : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hframe_stack : m.freeStackNeed ≤ stackRem)
    (hf : ClearAllFramePreserved rb0 rb)
    {curSlots : List (BitVec 64)} {cap physAvail slotsAvail : Nat}
    (hphys : minPhys ≤ physAvail) (hslots : minSlots ≤ slotsAvail) :
    Reaches onExit (pl.atomAddr frc_handles_clear_allAtom.id + 0x5c#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) stackRem ∗
        ClearAllSavedFrame rb0 ∗
        FrcHandlesOwn m rb0.x0 curSlots cap ∗
        CtxInv ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (48 + stackRem) ∗
        ∃ₛ (physEnd slotsEnd : Nat),
          ⌜minPhys + frcHandlesFreeRefund cap ≤ physEnd ∧ minSlots ≤ slotsEnd⌝ ∗
          FrcHandlesOwn m rb0.x0 [] 0 ∗
          CtxInv ∗
          m.Heap physEnd slotsEnd) := by
  have htail := Reaches.frame CtxInv
    (frc_handles_clear_all_tail_ok m hcode hmctx hven hsp0 hsp_bound hframe_stack hf
      (curSlots := curSlots) (cap := cap) (physAvail := physAvail) (slotsAvail := slotsAvail))
  refine Reaches.conseq (by sep_perm) ?_ htail
  intro pc'
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left
  intro hpc
  refine pure_sepConj_intro_left hpc ?_
  refine Entails.trans (sepConj_mono_left CtxInv (sepExists_elim fun rb' => sepImp_intro ?_))
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) (sepImp_mp_symm CtxInv _))
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left
  intro hcs'
  refine Entails.trans ?_ (sepExists_intro _ rb')
  refine pure_sepConj_intro_left hcs' ?_
  have hrearr :
      ((regsOwn rb' ∗ StackBelow rb0.sp (48 + stackRem) ∗
        FrcHandlesOwn m rb0.x0 [] 0 ∗ m.Heap (physAvail + frcHandlesFreeRefund cap) slotsAvail) ∗
      CtxInv) =
      (regsOwn rb' ∗ StackBelow rb0.sp (48 + stackRem) ∗
        (FrcHandlesOwn m rb0.x0 [] 0 ∗ CtxInv ∗
          m.Heap (physAvail + frcHandlesFreeRefund cap) slotsAvail)) := by
    sep_perm
  rw [hrearr]
  apply sepConj_mono_right
  apply sepConj_mono_right
  refine Entails.trans ?_ (sepExists_intro _ (physAvail + frcHandlesFreeRefund cap))
  refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
  exact pure_sepConj_intro_left ⟨by omega, hslots⟩ Entails.rfl

public theorem frc_handles_clear_all_null_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (slots : List (BitVec 64))
    (cap physAvail slotsAvail : Nat)
    (hven : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none) :
    AbiCallOk onExit (pl.atomAddr frc_handles_clear_allAtom.id)
      (CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx)
      (frcHandlesClearAllNullSpec m slots cap physAvail slotsAvail) := by
  sym_open_inv frcHandlesClearAllNullSpec as ⟨hdtor0⟩
  sym_stack_alloc 48
  stack_frame split (rb0.sp - 48#64) [16, 16, 16]
  sym_steps to 0x14
  sym_branch hdtor_cbz
  · sym_bind_regs rbCur
    sep_rw [show StackBelow (rb0.sp - 48#64) (48 + m.freeStackNeed - 48) =
        StackBelow (rb0.sp - 48#64) m.freeStackNeed by rw [Nat.add_sub_cancel_left]]
    exact Reaches.mono_pre (by unfold ClearAllSavedFrame; sep_perm)
      (frc_handles_clear_all_tail_ok m (ctx := CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx)
        (rb := rbCur) (curSlots := slots)
        (by sep_cancel) (by sep_cancel) hven
        hsp (by omega) (Nat.le_refl _)
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  · exfalso; exact (beq_eq_false_iff_ne.mp hdtor_cbz) hdtor0

@[fn_spec "frc_handles_clear_all"]
public theorem frc_handles_clear_all_null_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl) (slots : List (BitVec 64))
    (cap physAvail slotsAvail : Nat) (hpl : FrcHandlesPlacement pl) :
    AbiCallOk onExit (pl.symAddr "frc_handles_clear_all")
      (FrcHandlesCtx pl ∗ m.Ctx)
      (frcHandlesClearAllNullSpec m slots cap physAvail slotsAvail) := by
  rw [hpl.sym_clear_all]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel)
    (frc_handles_clear_all_null_atom_ok m slots cap physAvail slotsAvail hpl.ven_clear_free)

private theorem pack_dtor_pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (SlotInv : BitVec 64 → SepProp) (CtxInv : SepProp)
    {p : BitVec 64} {minPhys minSlots phys slots : Nat}
    (hp : p ≠ 0#64) (hphys : minPhys ≤ phys) (hslots : minSlots ≤ slots) :
    (SlotInv p ∗ CtxInv ∗ m.Heap phys slots) ⊢
      (∃ₛ (phys' slots' : Nat),
        ⌜p ≠ 0#64 ∧ True ∧ minPhys ≤ phys' ∧ minSlots ≤ slots'⌝ ∗
        SlotInv p ∗ CtxInv ∗ m.Heap phys' slots') := by
  refine Entails.trans ?_ (sepExists_intro _ phys)
  refine Entails.trans ?_ (sepExists_intro _ slots)
  exact pure_sepConj_intro_left ⟨hp, trivial, hphys, hslots⟩ Entails.rfl

/-- Loop invariant proof for `frc_handles_clear_all` starting at `+0x3c` by structural induction
    on the remaining suffix `rest` after the current element `p` at index `pref.length`. -/
private theorem frc_handles_clear_all_loop_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    {SlotInv : BitVec 64 → SepProp} {CtxInv : SepProp}
    {dtor ctxPtr : BitVec 64} {minPhys minSlots dtorStack : Nat}
    {ctx : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ CodeAtomLoaded frc_handles_clear_allAtom pl)
    (hmctx : ctx ⊢ m.Ctx)
    (hven : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none)
    (hdtor : AbiCallOk onExit dtor ctx
      (frcHandleDtorSpec m SlotInv CtxInv ctxPtr minPhys minSlots dtorStack))
    {rb0 : MachineRegs} {bufPtr : BitVec 64} {cap stackRem : Nat}
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb0.sp.toNat)
    (halign : rb0.x0.toNat % 8 = 0) (hbound : rb0.x0.toNat + 24 ≤ 2 ^ 64)
    (hcap_u32 : cap ≤ 0xffffffff) (hpos : 0 < cap)
    (hne : bufPtr ≠ 0#64) (hbuf_align : bufPtr.toNat % 16 = 0)
    (hmax : cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hbuf_bound : bufPtr.toNat + cap * 8 ≤ 2 ^ 64)
    (hdtor_stack : dtorStack ≤ stackRem) (hfree_stack : m.freeStackNeed ≤ stackRem)
    (rest : List (BitVec 64)) :
    ∀ (pref : List (BitVec 64)) (p : BitVec 64) (rb : MachineRegs)
      (physAvail slotsAvail : Nat),
      pref.length + 1 + rest.length ≤ cap →
      minPhys ≤ physAvail →
      minSlots ≤ slotsAvail →
      ClearAllFramePreserved rb0 rb →
      rb.x8 = BitVec.ofNat 64 (pref.length + 1 + rest.length) →
      rb.x20 = ctxPtr →
      rb.x21 = dtor →
      rb.x22 = BitVec.ofNat 64 pref.length →
      Reaches onExit (pl.atomAddr frc_handles_clear_allAtom.id + 0x3c#64)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 48#64) stackRem ∗
          ClearAllSavedFrame rb0 ∗
          ptsToU64 rb0.x0 .full bufPtr ∗
          ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 (pref.length + 1 + rest.length)) ∗
          ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
          m.Block bufPtr (cap * 8) ∗
          PtsToU64Array bufPtr .full (pref ++ p :: rest) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 ((pref.length + 1 + rest.length) * 8))
            ((cap - (pref.length + 1 + rest.length)) * 8) ∗
          FrcHandleSlotsInv SlotInv (p :: rest) ∗
          CtxInv ∗
          m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (48 + stackRem) ∗
          ∃ₛ (physEnd slotsEnd : Nat),
            ⌜minPhys + frcHandlesFreeRefund cap ≤ physEnd ∧ minSlots ≤ slotsEnd⌝ ∗
            FrcHandlesOwn m rb0.x0 [] 0 ∗
            CtxInv ∗
            m.Heap physEnd slotsEnd) := by
  induction rest with
  | nil =>
    intro pref p rb physAvail slotsAvail hlen hphys hslots hf hx8 hx20 hx21 hx22
    rcases hf with ⟨hsp_cur, hx19, hx23, hx24, hx25, hx26, hx27, hx28,
      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 48#64, x8 := BitVec.ofNat 64 (pref.length + 1 + 0),
          x19 := rb0.x0, x20 := ctxPtr, x21 := dtor, x22 := BitVec.ofNat 64 pref.length } := by
      cases rb; simp_all
    sep_rw [show regsOwn rb = regsOwn
        { rb with
          sp := rb0.sp - 48#64, x8 := BitVec.ofNat 64 (pref.length + 1 + 0),
          x19 := rb0.x0, x20 := ctxPtr, x21 := dtor, x22 := BitVec.ofNat 64 pref.length } by
      rw [← hrb_eq]]
    norm_regs
    sym_step
    have hcur_len : (pref ++ [p]).length = pref.length + 1 := by simp
    have hi : pref.length < (pref ++ [p]).length := by omega
    have hget : (pref ++ [p])[pref.length]'hi = p := by simp
    have haddr :
        bufPtr + (BitVec.ofNat 64 pref.length <<< 3) =
          bufPtr + BitVec.ofNat 64 (8 * pref.length) := by
      rw [bv64_shl3_eq_mul8]
    sep_rw [PtsToArray_focus_eq_bs (base := bufPtr) (dq := .full) (stride := 8)
      (encode := Arm64.leBytes64) (xs := pref ++ [p]) hi haddr (by rw [hget])]
    sym_step
    sym_branch hcbz
    · -- `p = 0#64`: skip `dtor`, exit loop to `+0x5c`.
      have hp0 : p = 0#64 := beq_iff_eq.mp hcbz
      sep_apply (PtsToArray_unfocus_ro (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := pref ++ [p]) (i := pref.length)
        (bs := Arm64.leBytes64 p) haddr
        (fun _ => by rw [hget]))
      sep_rw [show FrcHandleSlotsInv SlotInv (p :: []) = emp by
        simp [hp0]]
      sym_steps to 0x38
      sym_branch hexit
      · have hpack :
            (ptsToU64 rb0.x0 .full bufPtr ∗
              ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 (pref.length + 1 + 0)) ∗
              ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
              m.Block bufPtr (cap * 8) ∗
              PtsToU64Array bufPtr .full (pref ++ [p]) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((pref.length + 1 + 0) * 8))
                ((cap - (pref.length + 1 + 0)) * 8)) ⊢
              FrcHandlesOwn m rb0.x0 (pref ++ [p]) cap := by
          simpa only [hcur_len, Nat.add_zero] using
            frcHandlesOwn_nonempty m (slots := pref ++ [p]) halign hbound (by omega) hcap_u32
              hpos hne hbuf_align hmax hbuf_bound
        sep_apply hpack
        sym_bind_regs rbTail
        exact Reaches.mono_pre (by sep_perm)
          (frc_handles_clear_all_tail_dtor_ok m (rb := rbTail) (curSlots := pref ++ [p])
            hcode hmctx hven hsp0 hsp_bound hfree_stack
            ⟨rfl, rfl, hx23, hx24, hx25, hx26, hx27, hx28,
             hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩ hphys hslots)
      · exfalso; bv_solve
    · -- `p ≠ 0#64`: clear slot, invoke `dtor(p, ctxPtr)`, exit loop to `+0x5c`.
      have hp_ne : p ≠ 0#64 := beq_eq_false_iff_ne.mp hcbz
      sep_rw [show FrcHandleSlotsInv SlotInv (p :: []) = SlotInv p by
        simp [hp_ne, sepConj_emp]]
      sym_steps to 0x50
      sep_apply (PtsToArray_unfocus_set (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := pref ++ [p]) (i := pref.length) (v := 0#64)
        haddr rfl)
      sep_apply (pack_dtor_pre m SlotInv CtxInv hp_ne hphys hslots)
      sym_call hdtor
      have hd8' := hcs.d8_eq.trans hd8
      have hd9' := hcs.d9_eq.trans hd9
      have hd10' := hcs.d10_eq.trans hd10
      have hd11' := hcs.d11_eq.trans hd11
      have hd12' := hcs.d12_eq.trans hd12
      have hd13' := hcs.d13_eq.trans hd13
      have hd14' := hcs.d14_eq.trans hd14
      have hd15' := hcs.d15_eq.trans hd15
      sym_open_inv as ⟨phys1, slots1, hphys1, hslots1⟩
      sym_steps to 0x38
      sym_branch hexit
      · have hset_len : ((pref ++ [p]).set pref.length 0#64).length = pref.length + 1 := by
          simp
        have hpack :
            (ptsToU64 rb0.x0 .full bufPtr ∗
              ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 (pref.length + 1 + 0)) ∗
              ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
              m.Block bufPtr (cap * 8) ∗
              PtsToU64Array bufPtr .full ((pref ++ [p]).set pref.length 0#64) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((pref.length + 1 + 0) * 8))
                ((cap - (pref.length + 1 + 0)) * 8)) ⊢
              FrcHandlesOwn m rb0.x0 ((pref ++ [p]).set pref.length 0#64) cap := by
          simpa only [hset_len, Nat.add_zero] using
            frcHandlesOwn_nonempty m (slots := (pref ++ [p]).set pref.length 0#64)
              halign hbound (by omega) hcap_u32 hpos hne hbuf_align hmax hbuf_bound
        sep_apply hpack
        sym_bind_regs rbTail
        exact Reaches.mono_pre (by sep_perm)
          (frc_handles_clear_all_tail_dtor_ok m (rb := rbTail)
            (curSlots := (pref ++ [p]).set pref.length 0#64)
            hcode hmctx hven hsp0 hsp_bound hfree_stack
            ⟨rfl, rfl, hx23, hx24, hx25, hx26, hx27, hx28,
             hd8', hd9', hd10', hd11', hd12', hd13', hd14', hd15'⟩ hphys1 hslots1)
      · exfalso; bv_solve
  | cons p' rest' ih =>
    intro pref p rb physAvail slotsAvail hlen hphys hslots hf hx8 hx20 hx21 hx22
    rcases hf with ⟨hsp_cur, hx19, hx23, hx24, hx25, hx26, hx27, hx28,
      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
    have hrb_eq : rb =
        { rb with
          sp := rb0.sp - 48#64, x8 := BitVec.ofNat 64 (pref.length + 1 + (p' :: rest').length),
          x19 := rb0.x0, x20 := ctxPtr, x21 := dtor, x22 := BitVec.ofNat 64 pref.length } := by
      cases rb; simp_all
    sep_rw [show regsOwn rb = regsOwn
        { rb with
          sp := rb0.sp - 48#64, x8 := BitVec.ofNat 64 (pref.length + 1 + (p' :: rest').length),
          x19 := rb0.x0, x20 := ctxPtr, x21 := dtor, x22 := BitVec.ofNat 64 pref.length } by
      rw [← hrb_eq]]
    norm_regs
    sym_step
    have hcur_len : (pref ++ p :: p' :: rest').length = pref.length + 1 + (rest'.length + 1) := by
      simp; omega
    have hi : pref.length < (pref ++ p :: p' :: rest').length := by omega
    have hget : (pref ++ p :: p' :: rest')[pref.length]'hi = p := by simp
    have haddr :
        bufPtr + (BitVec.ofNat 64 pref.length <<< 3) =
          bufPtr + BitVec.ofNat 64 (8 * pref.length) := by
      rw [bv64_shl3_eq_mul8]
    sep_rw [PtsToArray_focus_eq_bs (base := bufPtr) (dq := .full) (stride := 8)
      (encode := Arm64.leBytes64) (xs := pref ++ p :: p' :: rest') hi haddr (by rw [hget])]
    sym_step
    sym_branch hcbz
    · -- `p = 0#64`: skip `dtor`, advance to `pref ++ [0#64]`, `p'`, `rest'`.
      have hp0 : p = 0#64 := beq_iff_eq.mp hcbz
      sep_apply (PtsToArray_unfocus_ro (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := pref ++ p :: p' :: rest') (i := pref.length)
        (bs := Arm64.leBytes64 p) haddr
        (fun _ => by rw [hget]))
      sep_rw [show FrcHandleSlotsInv SlotInv (p :: p' :: rest') =
          FrcHandleSlotsInv SlotInv (p' :: rest') by
        simp [hp0, emp_sepConj]]
      sym_steps to 0x38
      sym_branch hexit
      · exfalso; bv_solve
      · have hnext_list : pref ++ p :: p' :: rest' = (pref ++ [0#64]) ++ p' :: rest' := by
          simp [hp0]
        have hlen_next : (pref ++ [0#64]).length + 1 + rest'.length =
            pref.length + 1 + (p' :: rest').length := by
          simp; omega
        have hx22_next : BitVec.ofNat 64 pref.length + 1#64 =
            BitVec.ofNat 64 (pref ++ [0#64]).length := by
          simp; bv_solve
        sym_bind_regs rbNext
        refine Reaches.mono_pre ?_
          (ih (pref ++ [0#64]) p' rbNext physAvail slotsAvail (by omega) hphys hslots
            ⟨rfl, rfl, hx23, hx24, hx25, hx26, hx27, hx28,
             hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
            (by rw [hlen_next]; rfl) rfl rfl (by exact hx22_next))
        rw [hnext_list, hlen_next]
        sep_perm
    · -- `p ≠ 0#64`: clear slot, invoke `dtor(p, ctxPtr)`, advance to `pref ++ [0#64]`, `p'`, `rest'`.
      have hp_ne : p ≠ 0#64 := beq_eq_false_iff_ne.mp hcbz
      sep_rw [show FrcHandleSlotsInv SlotInv (p :: p' :: rest') =
          (SlotInv p ∗ FrcHandleSlotsInv SlotInv (p' :: rest')) by
        simp [hp_ne]]
      sym_steps to 0x50
      sep_apply (PtsToArray_unfocus_set (base := bufPtr) (dq := .full) (stride := 8)
        (encode := Arm64.leBytes64) (xs := pref ++ p :: p' :: rest') (i := pref.length)
        (v := 0#64) haddr rfl)
      sep_apply (pack_dtor_pre m SlotInv CtxInv hp_ne hphys hslots)
      sym_call hdtor
      have hd8' := hcs.d8_eq.trans hd8
      have hd9' := hcs.d9_eq.trans hd9
      have hd10' := hcs.d10_eq.trans hd10
      have hd11' := hcs.d11_eq.trans hd11
      have hd12' := hcs.d12_eq.trans hd12
      have hd13' := hcs.d13_eq.trans hd13
      have hd14' := hcs.d14_eq.trans hd14
      have hd15' := hcs.d15_eq.trans hd15
      sym_open_inv as ⟨phys1, slots1, hphys1, hslots1⟩
      sym_steps to 0x38
      sym_branch hexit
      · exfalso; bv_solve
      · have hnext_list :
            (pref ++ p :: p' :: rest').set pref.length 0#64 =
              (pref ++ [0#64]) ++ p' :: rest' := by
          simp
        have hlen_next : (pref ++ [0#64]).length + 1 + rest'.length =
            pref.length + 1 + (p' :: rest').length := by
          simp; omega
        have hx22_next : BitVec.ofNat 64 pref.length + 1#64 =
            BitVec.ofNat 64 (pref ++ [0#64]).length := by
          simp; bv_solve
        sym_bind_regs rbNext
        refine Reaches.mono_pre ?_
          (ih (pref ++ [0#64]) p' rbNext phys1 slots1 (by omega) hphys1 hslots1
            ⟨rfl, rfl, hx23, hx24, hx25, hx26, hx27, hx28,
             hd8', hd9', hd10', hd11', hd12', hd13', hd14', hd15'⟩
            (by rw [hlen_next]; rfl) rfl rfl (by exact hx22_next))
        rw [hnext_list, hlen_next]
        sep_perm

public theorem frc_handles_clear_all_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (SlotInv : BitVec 64 → SepProp) (CtxInv dtorCtx : SepProp) [SepPersistent dtorCtx]
    (dtor ctxPtr : BitVec 64) (slots : List (BitVec 64))
    (cap physAvail slotsAvail minPhys minSlots dtorStack : Nat)
    (hven : pl.veneerAt frc_handles_clear_allAtom.id 0x60 = none)
    (hdtor : AbiCallOk onExit dtor dtorCtx
      (frcHandleDtorSpec m SlotInv CtxInv ctxPtr minPhys minSlots dtorStack)) :
    AbiCallOk onExit (pl.atomAddr frc_handles_clear_allAtom.id)
      (CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx ∗ dtorCtx)
      (frcHandlesClearAllSpec m SlotInv CtxInv dtor ctxPtr slots cap
        physAvail slotsAvail minPhys minSlots dtorStack) := by
  sym_open_inv frcHandlesClearAllSpec as ⟨hdtor_eq, hdtor_ne, hctx_eq, hphys, hslots⟩
  subst hdtor_eq; subst hctx_eq
  sym_stack_alloc 48
  stack_frame split (rb0.sp - 48#64) [16, 16, 16]
  sym_steps to 0x14
  sym_branch hdtor_cbz
  · exfalso; exact hdtor_ne (beq_iff_eq.mp hdtor_cbz)
  · cases slots with
    | nil =>
      -- `slots = []`: `h->len = 0`, skips the destructor loop and jumps to `+0x5c`.
      sep_rw [show FrcHandleSlotsInv SlotInv [] = emp by rfl]
      sep_rw [show FrcHandlesOwn m rb0.x0 [] cap =
          (⌜rb0.x0.toNat % 8 = 0 ∧
            rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧
            0 ≤ cap ∧
            cap ≤ 0xffffffff⌝ ∗
          ((⌜cap = 0 ∧ ([] : List (BitVec 64)) = []⌝ ∗
              ptsToU64 rb0.x0 .full 0#64 ∗
              ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗
              ptsToU64 (rb0.x0 + 16#64) .full 0#64) ∨ₛ
            (∃ₛ bufPtr : BitVec 64,
              ⌜0 < cap ∧
                bufPtr ≠ 0#64 ∧
                bufPtr.toNat % 16 = 0 ∧
                cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                bufPtr.toNat + cap * 8 ≤ 2 ^ 64⌝ ∗
              ptsToU64 rb0.x0 .full bufPtr ∗
              ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗
              ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
              m.Block bufPtr (cap * 8) ∗
              PtsToU64Array bufPtr .full [] ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 0) (cap * 8)))) from rfl]
      sym_open_inv as ⟨halign, hbound, _hlen0, hcap_u32⟩
      sym_split_or
      · sym_open_inv as ⟨hcap0, _⟩
        subst hcap0
        sym_steps to 0x5c
        sep_apply (frcHandlesOwn_empty m halign hbound)
        sym_bind_regs rbCur
        sep_rw [show StackBelow (rb0.sp - 48#64) (48 + max dtorStack m.freeStackNeed - 48) =
            StackBelow (rb0.sp - 48#64) (max dtorStack m.freeStackNeed) by
          rw [Nat.add_sub_cancel_left]]
        exact Reaches.mono_pre (by unfold ClearAllSavedFrame; sep_perm)
          (frc_handles_clear_all_tail_dtor_ok m
            (ctx := CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx ∗ dtorCtx)
            (rb := rbCur) (curSlots := [])
            (by sep_cancel) (by sep_cancel) hven
            hsp (by omega) (Nat.le_max_right dtorStack m.freeStackNeed)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            hphys hslots)
      · sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
        sym_steps to 0x5c
        have hpack := frcHandlesOwn_nonempty m (slots := []) (cap := cap)
          halign hbound (by simp) hcap_u32 hpos hne hbuf_align hmax hbuf_bound
        simp only [List.length_nil, Nat.zero_mul, Nat.sub_zero] at hpack
        sep_apply hpack
        sym_bind_regs rbCur
        sep_rw [show StackBelow (rb0.sp - 48#64) (48 + max dtorStack m.freeStackNeed - 48) =
            StackBelow (rb0.sp - 48#64) (max dtorStack m.freeStackNeed) by
          rw [Nat.add_sub_cancel_left]]
        exact Reaches.mono_pre (by unfold ClearAllSavedFrame; sep_perm)
          (frc_handles_clear_all_tail_dtor_ok m
            (ctx := CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx ∗ dtorCtx)
            (rb := rbCur) (curSlots := [])
            (by sep_cancel) (by sep_cancel) hven
            hsp (by omega) (Nat.le_max_right dtorStack m.freeStackNeed)
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            hphys hslots)
    | cons p rest =>
      -- Non-empty `slots = p :: rest`: enters the loop at `+0x3c`.
      sep_rw [show FrcHandlesOwn m rb0.x0 (p :: rest) cap =
          (⌜rb0.x0.toNat % 8 = 0 ∧
            rb0.x0.toNat + 24 ≤ 2 ^ 64 ∧
            (p :: rest).length ≤ cap ∧
            cap ≤ 0xffffffff⌝ ∗
          ((⌜cap = 0 ∧ p :: rest = []⌝ ∗
              ptsToU64 rb0.x0 .full 0#64 ∗
              ptsToU64 (rb0.x0 + 8#64) .full 0#64 ∗
              ptsToU64 (rb0.x0 + 16#64) .full 0#64) ∨ₛ
            (∃ₛ bufPtr : BitVec 64,
              ⌜0 < cap ∧
                bufPtr ≠ 0#64 ∧
                bufPtr.toNat % 16 = 0 ∧
                cap * 8 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
                bufPtr.toNat + cap * 8 ≤ 2 ^ 64⌝ ∗
              ptsToU64 rb0.x0 .full bufPtr ∗
              ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 (p :: rest).length) ∗
              ptsToU64 (rb0.x0 + 16#64) .full (BitVec.ofNat 64 cap) ∗
              m.Block bufPtr (cap * 8) ∗
              PtsToU64Array bufPtr .full (p :: rest) ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 ((p :: rest).length * 8))
                ((cap - (p :: rest).length) * 8)))) from rfl]
      sym_open_inv as ⟨halign, hbound, hlen_cap, hcap_u32⟩
      sym_split_or
      · sym_open_inv as ⟨_, hcontra⟩; cases hcontra
      · sym_open_inv as ⟨bufPtr, hpos, hne, hbuf_align, hmax, hbuf_bound⟩
        sym_steps to 0x1c
        sym_branch hlen_cbz
        · exfalso
          have hlen_zero : (p :: rest).length = 0 := by bv_solve
          simp at hlen_zero
        · sym_steps to 0x3c
          have hlen_eq : ([] : List (BitVec 64)).length + 1 + rest.length = (p :: rest).length := by
            simp; omega
          have hdtor_ctx : AbiCallOk onExit rb0.x1
              (CodeAtomLoaded frc_handles_clear_allAtom pl ∗ m.Ctx ∗ dtorCtx)
              (frcHandleDtorSpec m SlotInv CtxInv rb0.x2 minPhys minSlots dtorStack) :=
            AbiCallOk.mono_ctx (by sep_cancel) hdtor
          sym_bind_regs rbLoop
          sep_rw [show StackBelow (rb0.sp - 48#64) (48 + max dtorStack m.freeStackNeed - 48) =
              StackBelow (rb0.sp - 48#64) (max dtorStack m.freeStackNeed) by
            rw [Nat.add_sub_cancel_left]]
          refine Reaches.mono_pre ?_
            (frc_handles_clear_all_loop_ok m (by sep_cancel) (by sep_cancel) hven hdtor_ctx
              hsp (by omega) halign hbound hcap_u32 hpos hne hbuf_align hmax hbuf_bound
              (Nat.le_max_left dtorStack m.freeStackNeed)
              (Nat.le_max_right dtorStack m.freeStackNeed)
              rest [] p rbLoop physAvail slotsAvail (by omega) hphys hslots
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              (by rw [hlen_eq]; rfl) rfl rfl rfl)
          unfold ClearAllSavedFrame
          simp only [List.nil_append, hlen_eq]
          sep_perm

@[fn_spec "frc_handles_clear_all"]
public theorem frc_handles_clear_all_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (m : MallocngIface onExit pl)
    (SlotInv : BitVec 64 → SepProp) (CtxInv dtorCtx : SepProp) [SepPersistent dtorCtx]
    (dtor ctxPtr : BitVec 64) (slots : List (BitVec 64))
    (cap physAvail slotsAvail minPhys minSlots dtorStack : Nat)
    (hpl : FrcHandlesPlacement pl)
    (hdtor : AbiCallOk onExit dtor dtorCtx
      (frcHandleDtorSpec m SlotInv CtxInv ctxPtr minPhys minSlots dtorStack)) :
    AbiCallOk onExit (pl.symAddr "frc_handles_clear_all")
      (FrcHandlesCtx pl ∗ m.Ctx ∗ dtorCtx)
      (frcHandlesClearAllSpec m SlotInv CtxInv dtor ctxPtr slots cap
        physAvail slotsAvail minPhys minSlots dtorStack) := by
  rw [hpl.sym_clear_all]
  exact AbiCallOk.mono_ctx (by unfold FrcHandlesCtx; sep_cancel)
    (frc_handles_clear_all_atom_ok m SlotInv CtxInv dtorCtx dtor ctxPtr slots cap
      physAvail slotsAvail minPhys minSlots dtorStack hpl.ven_clear_free hdtor)

end VerifiedLibraries.FrcCli
