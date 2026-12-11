/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.AlignedAllocBase
public import VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms

import ProofLib.SymExec.Stepper
import ProofLib.SymExec.FnRegistry
import ProofLib.SymExec.InvFrame
import ProofLib.Sep.Tactics
import ProofLib.ABI.DeriveFnSpecs

/-!
# Itanium C++ ABI `operator new` / `operator delete` Proofs (`VerifiedLibraries.CxxAbi.Proofs.NewDelete`)

Verifies all 20 `operator new` / `operator delete` atoms in `VerifiedLibraries.CxxAbi`:
1. Unaligned `operator new` (4 atoms: `_Znwm`, `_Znam`, `_ZnwmRKSt9nothrow_t`, `_ZnamRKSt9nothrow_t`),
   parameterized over any non-OOM `mallocNonOomSpec` contract (`cxxNewNonOomSpec`).
2. Aligned `operator new` (4 atoms: `_ZnwmSt11align_val_t`, `_ZnamSt11align_val_t`,
   `_ZnwmSt11align_val_tRKSt9nothrow_t`, `_ZnamSt11align_val_tRKSt9nothrow_t`),
   parameterized over any non-OOM `alignedAllocNonOomSpec` contract (`cxxNewAlignedNonOomSpec`).
3. All 12 `operator delete` / `operator delete[]` overloads (single-instruction `b free`
   tail-call trampolines), lifted generically via `cxx_delete_tailcall_free_ok` over ANY
   `free` `AbiSpec` (both `freeSpec` and `freeNullSpec`, or custom allocator contracts).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng

/-! ## 1. Specifications (`cxxNewNonOomSpec`, `cxxNewAlignedNonOomSpec`) -/

/-- Non-OOM AAPCS64 `operator new(size)` / `operator new[](size)` (throwing and `nothrow`)
    contract parameterized over any `heap`/`block` allocator predicates.
    Following C++ `[basic.stc.dynamic.allocation]`, a zero-byte request (`rb.x0 = 0#64`)
    clamps to `req = max rb.x0.toNat 1 = 1` and returns a non-null 16-byte-aligned pointer. -/
@[expose] def cxxNewNonOomSpec (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := max rb.x0.toNat 1
    ⌜req ≤ Pure.MAX_MALLOC_REQ ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewNonOomSpec

/-- Non-OOM AAPCS64 aligned `operator new(size, align)` / `operator new[](size, align)`
    (throwing and `nothrow`) contract for `align ∈ {1, 2, 4, 8, 16}` (`rb.x0 = size`,
    `rb.x1 = align`), clamping zero-byte requests to `req = max rb.x0.toNat 1` and
    delegating to `aligned_alloc(align, req)`. -/
@[expose] def cxxNewAlignedNonOomSpec (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat)
    (maxReq : Nat := Pure.MMAP_THRESHOLD - 1) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    ⌜(align = 1 ∨ align = 2 ∨ align = 4 ∨ align = 8 ∨ align = 16) ∧
      req ≤ maxReq ∧
      Pure.mallocPhysCost req ≤ physAvail ∧
      Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    heap physAvail slotsAvail
  post := fun rb rb' =>
    let align := rb.x1.toNat
    let req := max rb.x0.toNat 1
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat % align = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    heap (physAvail - Pure.mallocPhysCost req) (slotsAvail - Pure.mallocSlotsCost req)

#derive_abi_frames cxxNewAlignedNonOomSpec

/-! ## 2. Pure & Generic Tail-Call Helpers -/

private theorem csinc_hi_one_toNat (x : BitVec 64) :
    (if decide (1#64 < x) = true then x else 1#64).toNat = max x.toNat 1 := by
  by_cases h : (1#64 : BitVec 64) < x
  · simp only [h, decide_true, ↓reduceIte]
    have hlt : 1 < x.toNat := BitVec.lt_def.mp h
    omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : x.toNat ≤ 1 := by
      have : ¬ (1 < x.toNat) := fun hlt => h (BitVec.lt_def.mpr hlt)
      omega
    simp [Nat.max_eq_right hle]

private theorem tailcall_jump26_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  refine tail_atom_jump26_addend
    (r := { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    hcode hrel rfl rfl hw0 halign hsp (Nat.le_refl _) ?_
  simpa [LinkPlacement.callTargetAddend_noVeneer pl atom.id 0 _ 0 hven,
    LinkPlacement.resolveTarget] using hcallee

/-! ## 3. Unaligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_Znwm` (`operator new(unsigned long)`): clamps `size == 0` to `1`, calls `malloc`, and
    returns the non-null pointer without reaching `abort`. -/
theorem operator_new_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_newAtom pl)
    (hven : pl.veneerAt operator_newAtom.id 0x10 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail (mallocStack + 16)) := by
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sym_stack_alloc 16
  sym_block to 0x10
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call hmalloc
  sym_open_inv as ⟨hptr_nz, hptr_al, hptr_va, hptr_64⟩
  rw [hreq] at hptr_va hptr_64 ⊢
  sym_branch hbr
  · exact False.elim (hptr_nz (beq_iff_eq.mp hbr))
  · sym_block
    sym_stack_free
    sym_ret

#derive_fn_specs sym "_Znwm" from operator_new_atom_ok as operator_new_sym_ok

/-- `_Znam` (`operator new[](unsigned long)`): 1-instruction `b _Znwm` tail-call trampoline. -/
theorem operator_new_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded operator_new_arrayAtom pl)
    (hven : pl.veneerAt operator_new_arrayAtom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_Znwm") ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack)) :
    AbiCallOk onExit (pl.atomAddr operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_Znam" from operator_new_array_atom_ok as operator_new_array_sym_ok

/-- `_ZnwmRKSt9nothrow_t` (`operator new(unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_newAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_newAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_newAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) := by
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sym_block to 0x08
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call hmalloc
  · simpa only [hreq] using hpure
  · rw [hreq]; sep_perm

#derive_fn_specs sym "_ZnwmRKSt9nothrow_t" from operator_new_nothrow_atom_ok as operator_new_nothrow_sym_ok

/-- `_ZnamRKSt9nothrow_t` (`operator new[](unsigned long, std::nothrow_t const&)`):
    clamps `size == 0` to `1` and tail-calls `malloc`. -/
theorem operator_new_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail mallocStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_arrayAtom.id 0x08 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpec heap block physAvail slotsAvail mallocStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_arrayAtom.id) ctx
      (cxxNewNonOomSpec heap block physAvail slotsAvail mallocStack) := by
  sym_open_inv as ⟨hmax, hphys, hslots⟩
  sym_block to 0x08
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call hmalloc
  · simpa only [hreq] using hpure
  · rw [hreq]; sep_perm

#derive_fn_specs sym "_ZnamRKSt9nothrow_t" from operator_new_array_nothrow_atom_ok as operator_new_array_nothrow_sym_ok

/-! ## 4. Aligned `operator new` / `operator new[]` (4 Atoms) -/

/-- `_ZnwmSt11align_val_t` (`operator new(unsigned long, std::align_val_t)`):
    swaps `(size, align)` to `(align, max size 1)`, calls `aligned_alloc`, and returns
    the non-null aligned pointer without reaching `abort`. -/
theorem operator_new_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s5Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s5Atom.id 0x18 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s5Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq (alignedStack + 16)) := by
  sym_open_inv as ⟨halign, hmax, hphys, hslots⟩
  sym_stack_alloc 16
  sym_block to 0x18
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call haligned
  sym_open_inv as ⟨hptr_nz, hptr_al16, hptr_al, hptr_va, hptr_64⟩
  rw [hreq] at hptr_va hptr_64 ⊢
  sym_branch hbr
  · exact False.elim (hptr_nz (beq_iff_eq.mp hbr))
  · sym_block
    sym_stack_free
    sym_ret

#derive_fn_specs sym "_ZnwmSt11align_val_t" from operator_new_aligned_atom_ok as operator_new_aligned_sym_ok

/-- `_ZnamSt11align_val_t` (`operator new[](unsigned long, std::align_val_t)`):
    1-instruction `b _ZnwmSt11align_val_t` tail-call trampoline. -/
theorem operator_new_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq newStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s6Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s6Atom.id 0 = none)
    (hnew : AbiCallOk onExit (pl.symAddr "_ZnwmSt11align_val_t") ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s6Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq newStack) :=
  tailcall_jump26_atom_ok hcode hven hnew

#derive_fn_specs sym "_ZnamSt11align_val_t" from operator_new_array_aligned_atom_ok as operator_new_array_aligned_sym_ok

/-- `_ZnwmSt11align_val_tRKSt9nothrow_t`
    (`operator new(unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_s7Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_s7Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_s7Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) := by
  sym_open_inv as ⟨halign, hmax, hphys, hslots⟩
  sym_block to 0x10
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call haligned
  · simpa only [hreq] using hpure
  · rw [hreq]; sep_perm

#derive_fn_specs sym "_ZnwmSt11align_val_tRKSt9nothrow_t" from operator_new_aligned_nothrow_atom_ok as operator_new_aligned_nothrow_sym_ok

/-- `_ZnamSt11align_val_tRKSt9nothrow_t`
    (`operator new[](unsigned long, std::align_val_t, std::nothrow_t const&)`):
    swaps `(size, align)` to `(align, max size 1)` and tail-calls `aligned_alloc`. -/
theorem operator_new_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {heap : Nat → Nat → SepProp} {block : BitVec 64 → Nat → SepProp}
    {physAvail slotsAvail maxReq alignedStack : Nat}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_new_array_s8Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_new_array_s8Atom.id 0x10 = none)
    (haligned : AbiCallOk onExit (pl.symAddr "aligned_alloc") ctx
      (alignedAllocNonOomSpec heap block physAvail slotsAvail maxReq alignedStack)) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_new_array_s8Atom.id) ctx
      (cxxNewAlignedNonOomSpec heap block physAvail slotsAvail maxReq alignedStack) := by
  sym_open_inv as ⟨halign, hmax, hphys, hslots⟩
  sym_block to 0x10
  have hreq : (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat =
      max rb0.x0.toNat 1 := csinc_hi_one_toNat rb0.x0
  have hreq1 : 1 ≤ (if decide (1#64 < rb0.x0) = true then rb0.x0 else 1#64).toNat := by omega
  rw [← hreq] at hmax hphys hslots
  sym_call haligned
  · simpa only [hreq] using hpure
  · rw [hreq]; sep_perm

#derive_fn_specs sym "_ZnamSt11align_val_tRKSt9nothrow_t" from operator_new_array_aligned_nothrow_atom_ok as operator_new_array_aligned_nothrow_sym_ok

/-! ## 5. All 12 `operator delete` / `operator delete[]` Overloads -/

/-- Generic 1-instruction `b free` tail-call lifter for any `operator delete` / `operator delete[]`
    trampoline atom. Works for ANY `free` contract `spec : AbiSpec` (both `freeSpec` and
    `freeNullSpec`, or custom allocator contracts). -/
theorem cxx_delete_tailcall_free_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : pl.veneerAt atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym "free" false, addend := 0 } := by decide)
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign : Nat.max atom.align 4 % 4 = 0 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec :=
  tailcall_jump26_atom_ok hcode hven hfree hrel hw0 halign

/-- `_ZdlPv` (`operator delete(void*)`). -/
theorem operator_delete_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPv"]
theorem operator_delete_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPv" = pl.atomAddr operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_deleteAtom pl)
    (hven : pl.veneerAt operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPv") ctx spec :=
  hsym ▸ operator_delete_atom_ok hcode hven hfree

/-- `_ZdlPvm` (`operator delete(void*, unsigned long)`). -/
theorem operator_delete_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_deleteAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvm"]
theorem operator_delete_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvm" = pl.atomAddr cxx_abi_operator_deleteAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_deleteAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_deleteAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvm") ctx spec :=
  hsym ▸ operator_delete_sized_atom_ok hcode hven hfree

/-- `_ZdaPv` (`operator delete[](void*)`). -/
theorem operator_delete_array_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPv"]
theorem operator_delete_array_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPv" = pl.atomAddr operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded operator_delete_arrayAtom pl)
    (hven : pl.veneerAt operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPv") ctx spec :=
  hsym ▸ operator_delete_array_atom_ok hcode hven hfree

/-- `_ZdaPvm` (`operator delete[](void*, unsigned long)`). -/
theorem operator_delete_array_sized_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_arrayAtom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvm"]
theorem operator_delete_array_sized_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvm" = pl.atomAddr cxx_abi_operator_delete_arrayAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_arrayAtom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_arrayAtom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvm") ctx spec :=
  hsym ▸ operator_delete_array_sized_atom_ok hcode hven hfree

/-- `_ZdlPvRKSt9nothrow_t` (`operator delete(void*, std::nothrow_t const&)`). -/
theorem operator_delete_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s13Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvRKSt9nothrow_t"]
theorem operator_delete_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_s13Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s13Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s13Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvRKSt9nothrow_t` (`operator delete[](void*, std::nothrow_t const&)`). -/
theorem operator_delete_array_nothrow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvRKSt9nothrow_t"]
theorem operator_delete_array_nothrow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvRKSt9nothrow_t" = pl.atomAddr cxx_abi_operator_delete_array_s14Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s14Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s14Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_nothrow_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_t` (`operator delete(void*, std::align_val_t)`). -/
theorem operator_delete_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s15Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_t"]
theorem operator_delete_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s15Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s15Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s15Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_t` (`operator delete[](void*, std::align_val_t)`). -/
theorem operator_delete_array_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_t"]
theorem operator_delete_array_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s16Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s16Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s16Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvmSt11align_val_t` (`operator delete(void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s17Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvmSt11align_val_t"]
theorem operator_delete_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_s17Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s17Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s17Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdaPvmSt11align_val_t` (`operator delete[](void*, unsigned long, std::align_val_t)`). -/
theorem operator_delete_array_sized_aligned_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvmSt11align_val_t"]
theorem operator_delete_array_sized_aligned_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvmSt11align_val_t" = pl.atomAddr cxx_abi_operator_delete_array_s18Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s18Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s18Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvmSt11align_val_t") ctx spec :=
  hsym ▸ operator_delete_array_sized_aligned_atom_ok hcode hven hfree

/-- `_ZdlPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete(void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_s19Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdlPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_s19Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_s19Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_s19Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdlPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_aligned_nothrow_atom_ok hcode hven hfree

/-- `_ZdaPvSt11align_val_tRKSt9nothrow_t`
    (`operator delete[](void*, std::align_val_t, std::nothrow_t const&)`). -/
theorem operator_delete_array_aligned_nothrow_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id) ctx spec :=
  cxx_delete_tailcall_free_ok hcode hven hfree

@[fn_spec "_ZdaPvSt11align_val_tRKSt9nothrow_t"]
theorem operator_delete_array_aligned_nothrow_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hsym : pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t" =
      pl.atomAddr cxx_abi_operator_delete_array_s20Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded cxx_abi_operator_delete_array_s20Atom pl)
    (hven : pl.veneerAt cxx_abi_operator_delete_array_s20Atom.id 0 = none)
    (hfree : AbiCallOk onExit (pl.symAddr "free") ctx spec) :
    AbiCallOk onExit (pl.symAddr "_ZdaPvSt11align_val_tRKSt9nothrow_t") ctx spec :=
  hsym ▸ operator_delete_array_aligned_nothrow_atom_ok hcode hven hfree

end VerifiedLibraries.CxxAbi

end
