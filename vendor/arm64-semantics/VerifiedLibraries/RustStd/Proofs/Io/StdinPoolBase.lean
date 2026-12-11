/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Pure.HashbrownPool
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
public import VerifiedLibraries.RustStd.Proofs.IfaceBase

/-!
# Step-Indexed `Stdin` Startup Pool Contracts (`VerifiedLibraries.RustStd.Proofs.Io.StdinPoolBase`)

Defines step-indexed `initHeap` allocator contracts (`mallocInitStepSpec`, `rdlAllocInitStepSpec`),
generic-heap `__rdl_realloc` growth (`rdl_realloc_grow_gen_sym_ok`), binary-crate allocator shim
forwarding (`RustStdAllocShimFwd`, `mkRustStdAllocShimFwd`), and cold-start
`std::io::stdio::stdin()` pool initialization (`stdinFirstPoolInitSpec`,
`stdin_first_pool_init_rust_sym_ok`, `stdin_first_pool_init_sym_ok`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Step-Indexed `malloc` / `__rdl_alloc` & Generic-Heap `__rdl_realloc` -/

/-- Non-OOM AAPCS64 `malloc(req)` startup-step contract advancing `initHeap k` to `initHeap (k + 1)`. -/
def mallocInitStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧
      req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames mallocInitStepSpec

/-- Non-OOM startup-step contract for `__rdl_alloc(size, align)` / `__rust_alloc(size, align)`
    on `align ≤ 16 ∧ align ≤ size`, advancing `initHeap k` to `initHeap (k + 1)`. -/
def rdlAllocInitStepSpec (initHeap : Nat → Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜1 ≤ req ∧
      req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      align ≤ 16 ∧
      align ≤ req ∧
      Mallocng.Pure.mallocPhysCost req ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost req ≤ slotsAvail⌝ ∗
    initHeap k physAvail slotsAvail
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    initHeap (k + 1) (physAvail - Mallocng.Pure.mallocPhysCost req)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost req)

#derive_abi_frames rdlAllocInitStepSpec

attribute [local simp]
  mallocInitStepSpec_frameX16 mallocInitStepSpec_frameX30
  rdlAllocInitStepSpec_frameX16 rdlAllocInitStepSpec_frameX30
  reallocGrowSpec_frameX16 reallocGrowSpec_frameX30
  rdlReallocGrowSpec_frameX16 rdlReallocGrowSpec_frameX30
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  outlinedFunction72Spec_frameX16 outlinedFunction72Spec_frameX30
  onceClosureSpec_frameX16 onceClosureSpec_frameX30
  onceCallIncompleteSpec_frameX16 onceCallIncompleteSpec_frameX30

theorem rdl_alloc_init_step_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id) ctx
      (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlAllocInitStepSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
        (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        initHeap k physAvail slotsAvail)) =
      (⌜1 ≤ rb.x0.toNat ∧ rb.x0.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          rb.x1.toNat ≤ 16 ∧ rb.x1.toNat ≤ rb.x0.toNat ∧
          Mallocng.Pure.mallocPhysCost rb.x0.toNat ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost rb.x0.toNat ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp allocStackNeed ∗
          initHeap k physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hreq1, hreqMax, halign16, halignReq, hphys, hslots⟩ => ?_
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      sym_call hmalloc

theorem rdl_alloc_init_step_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (initHeap : Nat → Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (k physAvail slotsAvail allocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hmalloc : AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc") ctx
      (rdlAllocInitStepSpec initHeap block k physAvail slotsAvail allocStackNeed) := by
  rw [hsym]
  exact rdl_alloc_init_step_atom_ok initHeap block k physAvail slotsAvail allocStackNeed
    hcode hven hmalloc

theorem rdl_realloc_grow_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id) ctx
      (rdlReallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 reallocStackNeed)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [rdlReallocGrowSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 reallocStackNeed) ∗
        (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
        block ptr oldReq ∗
        heap physAvail slotsAvail)) =
      (⌜rb.x0 = ptr ∧ ptr ≠ 0#64 ∧ rb.x2.toNat ≤ 16 ∧ rb.x2.toNat ≤ rb.x3.toNat ∧
          bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧ 1 ≤ rb.x3.toNat ∧
          rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
          Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (Nat.max 64 reallocStackNeed) ∗
          ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
          block ptr oldReq ∗
          heap physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hx0, hne, halign16, halignNew, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 64
  sym_steps
  sym_branch hbr
  · exfalso; simp [BitVec.lt_def] at hbr; omega
  · sym_steps
    sym_branch hbr2
    · exfalso; simp [BitVec.lt_def] at hbr2; omega
    · sym_steps
      sym_stack_free
      have hx19_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 8 =
            rb.x19 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      have hx20_restore :
          word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 rb.x20 ++ leBytes64 rb.x19) 0 16) 0 =
            rb.x20 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le]
      rw [hx19_restore, hx20_restore]
      have hpre_exact :
          rb.x0 ≠ 0#64 ∧ bs.length ≤ oldReq ∧ oldReq ≤ rb.x3.toNat ∧
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
            Mallocng.Pure.reallocPhysCost rb.x3.toNat ≤ physAvail ∧
            Mallocng.Pure.reallocSlotsCost rb.x3.toNat ≤ slotsAvail :=
        ⟨hne, hbsOld, holdNew, hnew1, hnewMax, hphys, hslots⟩
      sym_call hrealloc

theorem rdl_realloc_grow_gen_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (oldReq physAvail slotsAvail reallocStackNeed : Nat)
    (hsym : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" =
      pl.atomAddr rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom pl)
    (hven : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc13_rdl_reallocAtom.id 0x40 = none)
    (hrealloc : AbiCallOk onExit (pl.symAddr "realloc") ctx
      (reallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed)) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc") ctx
      (rdlReallocGrowSpec heap block ptr bs oldReq physAvail slotsAvail
        (Nat.max 64 reallocStackNeed)) := by
  rw [hsym]
  exact rdl_realloc_grow_gen_atom_ok heap block ptr bs oldReq physAvail slotsAvail reallocStackNeed
    hcode hven hrealloc

/-! ## 2. Binary-Crate `___rustc*` Allocator Shim Forwarding (`RustStdAllocShimFwd`) -/

/-- Spec-generic forwarding from binary-crate `___rustc` allocator shims (`__rust_alloc`,
    `__rust_realloc`, `__rust_no_alloc_shim_is_unstable_v2`) to `__rdl_alloc` / `__rdl_realloc`. -/
structure RustStdAllocShimFwd (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (extraCtx : SepProp) : Prop where
  no_alloc_shim_ok :
    AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      extraCtx rustNoAllocShimSpec
  rust_alloc_fwd :
    ∀ {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec},
      (ctx ⊢ extraCtx) →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc") ctx spec →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx spec
  rust_realloc_fwd :
    ∀ {ctx : SepProp} [SepPersistent ctx] {spec : AbiSpec},
      (ctx ⊢ extraCtx) →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc") ctx spec →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc") ctx spec

/-- Generic 1-instruction `.jump26` tail-call wrapper for a 4-byte `b targetSym` shim atom. -/
theorem alloc_shim_tail_jump26_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom} {shimSym targetSym : String}
    {spec : AbiSpec}
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hsym : pl.symAddr shimSym = pl.atomAddr atom.id)
    (hrel : relocSiteAt atom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym targetSym false, addend := 0 })
    (hw0 : (word32OfBytesLE atom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32)
    (halign : Nat.max atom.align 4 % 4 = 0)
    (hven : pl.veneerAt atom.id 0x0 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr targetSym) ctx spec) :
    AbiCallOk onExit (pl.symAddr shimSym) ctx spec := by
  rw [hsym]
  have htgt : pl.callTarget atom.id 0 (.sym targetSym false) = pl.symAddr targetSym := by
    simp [LinkPlacement.callTarget, hven, LinkPlacement.targetBase]
  rw [← htgt] at hcallee
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  have hpc : pl.atomAddr atom.id = pl.atomAddr atom.id + BitVec.ofNat 64 0 := by simp
  rw [hpc]
  exact step_atom_tail_jump26 hcode hrel (hkind := rfl) (hadd := rfl) (hndef := rfl)
    (hw0 := hw0) (halign_atom := halign) (hsp := hsp) (hcap := Nat.le_refl _) (hok := hcallee)

/-- Turnkey `RustStdAllocShimFwd` constructor from the binary crate's 3 `___rustc*` shim atoms. -/
theorem mkRustStdAllocShimFwd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (allocShimAtom reallocShimAtom : CodeAtom)
    (hno_shim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      extraCtx rustNoAllocShimSpec)
    (hcode_alloc : extraCtx ⊢ CodeAtomLoaded allocShimAtom pl)
    (hcode_realloc : extraCtx ⊢ CodeAtomLoaded reallocShimAtom pl)
    (hsym_alloc : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" =
      pl.atomAddr allocShimAtom.id := by decide)
    (hrel_alloc : relocSiteAt allocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26,
             target := .sym "_RNvCs1njKG4L9aB3_7___rustc11___rdl_alloc" false,
             addend := 0 } := by decide)
    (hw0_alloc : (word32OfBytesLE allocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (hal_alloc : Nat.max allocShimAtom.align 4 % 4 = 0 := by decide)
    (hven_alloc : pl.veneerAt allocShimAtom.id 0x0 = none := by decide)
    (hsym_realloc : pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" =
      pl.atomAddr reallocShimAtom.id := by decide)
    (hrel_realloc : relocSiteAt reallocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26,
             target := .sym "_RNvCs1njKG4L9aB3_7___rustc13___rdl_realloc" false,
             addend := 0 } := by decide)
    (hw0_realloc : (word32OfBytesLE reallocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (hal_realloc : Nat.max reallocShimAtom.align 4 % 4 = 0 := by decide)
    (hven_realloc : pl.veneerAt reallocShimAtom.id 0x0 = none := by decide) :
    RustStdAllocShimFwd onExit pl extraCtx where
  no_alloc_shim_ok := hno_shim
  rust_alloc_fwd hextra hrdl :=
    alloc_shim_tail_jump26_sym_ok (Entails.trans hextra hcode_alloc) hsym_alloc
      hrel_alloc hw0_alloc hal_alloc hven_alloc hrdl
  rust_realloc_fwd hextra hrdl :=
    alloc_shim_tail_jump26_sym_ok (Entails.trans hextra hcode_realloc) hsym_realloc
      hrel_realloc hw0_realloc hal_realloc hven_realloc hrdl

/-! ## 3. Cold-Start `std::io::stdio::stdin()` Pool Contract (`stdinFirstPoolInitSpec`) -/

/-- Cold-start `std::io::stdio::stdin()` contract stepping `initHeap 0` (`0` live allocations) to
    `initHeap 1` (`1` live allocation: the `8192`-byte `OnceLock<Stdin>` buffer). -/
def stdinFirstPoolInitSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 192 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    RWDataAtomInit stdinInstanceAtom pl ∗
    initHeap 0 physAvail slotsAvail
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinFirstPoolInitSpec

def stdinInitClosurePoolPre (pl : LinkPlacement)
    (initHeap : Nat → Nat → Nat → SepProp) (closurePtr slotPtr : BitVec 64)
    (physAvail slotsAvail : Nat) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
    slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
    base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
    Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
    Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full base ∗
  StdinPayloadZero pl ∗
  initHeap 0 physAvail slotsAvail

def stdinInitClosurePoolPost {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (closurePtr slotPtr : BitVec 64) (physAvail slotsAvail : Nat) : SepProp :=
  ptsToU64 closurePtr .full slotPtr ∗
  ptsToU64 slotPtr .full 0#64 ∗
  StdinPayloadReady pl m ∗
  initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
    (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

private theorem split_u64_pair_pool (addr off1 off2 v1 v2 : BitVec 64)
    (heq : off1 + 8#64 = off2) :
    ptsTo (addr + off1) .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 (addr + off1) .full v1 ∗ ptsToU64 (addr + off2) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    have h1 : (leBytes64 v1).length = 8 := rfl
    have h2 : (leBytes64 v2).length = 8 := rfl
    omega
  rw [ptsTo_append hbnd]
  have hlen : BitVec.ofNat 64 (leBytes64 v1).length = 8#64 := rfl
  rw [hlen, BitVec.add_assoc, heq]; rfl

private theorem reaches_contradict_false_pool {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (hf : P ⊢ ⌜False⌝) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (P' := ⌜False⌝ ∗ emp) (by refine Entails.trans hf ?_; simp; exact Entails.rfl)
    (Reaches.pure_left False.elim)

private theorem bupd_closure_pool_post_intro {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) (bufPtr : BitVec 64) :
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧
      bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + 8192 ≤ 2 ^ 64⌝ ∗
    ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
    ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsToU64 (stdinInstanceAddr pl + 8#64) .full bufPtr ∗
    ptsToU64 (stdinInstanceAddr pl + 16#64) .full 8192#64 ∗
    ptsToU64 (stdinInstanceAddr pl + 24#64) .full 0#64 ∗
    ptsToU64 (stdinInstanceAddr pl + 32#64) .full 0#64 ∗
    ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
    ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr 8192 ∗
    m.Block bufPtr 8192 ⊢
    |==> StdinPayloadReady pl m := by
  unfold StdinPayloadReady
  dsimp only [Pure.STDIN_BUF_CAP]
  refine Entails.trans ?_ (bupd_mono (sepExists_intro _ bufPtr))
  sep_cancel

theorem stdin_init_closure_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (closurePtr slotPtr : BitVec 64) (physAvail slotsAvail allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl)
    (hven_shim : pl.veneerAt stdinInitClosureAtom.id 0x1c = none)
    (hven_alloc : pl.veneerAt stdinInitClosureAtom.id 0x28 = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitClosureAtom.id) ctx
      (onceClosureSpec closurePtr (32 + allocStackNeed)
        (stdinInitClosurePoolPre pl initHeap closurePtr slotPtr physAvail slotsAvail)
        (stdinInitClosurePoolPost pl m initHeap closurePtr slotPtr physAvail slotsAvail)) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [onceClosureSpec, stdinInitClosurePoolPre, stdinInitClosurePoolPost, StdinPayloadZero]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
        (⌜rb.x0 = closurePtr⌝ ∗
          (⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
            slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
            stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
            (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
            Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          (ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
            ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
            ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
            ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
            ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8)) ∗
          initHeap 0 physAvail slotsAvail))) =
      (⌜rb.x0 = closurePtr⌝ ∗
        ⌜closurePtr.toNat % 8 = 0 ∧ closurePtr.toNat + 8 ≤ 2 ^ 64 ∧
          slotPtr.toNat % 8 = 0 ∧ slotPtr.toNat + 8 ≤ 2 ^ 64 ∧
          stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
          (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + allocStackNeed) ∗
          ptsToU64 closurePtr .full slotPtr ∗ ptsToU64 slotPtr .full (stdinInstanceAddr pl) ∗
          ptsToU32 (stdinInstanceAddr pl) .full 0#32 ∗
          ptsToU8 (stdinInstanceAddr pl + 4#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsTo (stdinInstanceAddr pl + 8#64) .full (List.replicate 16 0#8) ∗
          ptsTo (stdinInstanceAddr pl + 24#64) .full (List.replicate 16 0#8) ∗
          ptsToU8 (stdinInstanceAddr pl + 40#64) .full 0#8 ∗
          ptsTo (stdinInstanceAddr pl + 41#64) .full (List.replicate 7 0#8) ∗
          initHeap 0 physAvail slotsAvail)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun hx0 => Reaches.pure_left
    fun ⟨hca, hcb, hsa, hsb, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  subst hx0
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr_inst
  · exfalso; simp [hbase_ne] at hbr_inst
  · sym_call hshim
    sym_steps
    have hx0_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat = 8192 := rfl
    have hx1_val : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
    have hmax_req : Mallocng.Pure.MAX_MALLOC_REQ = 20 * 2 ^ 30 := rfl
    have hphys' : Mallocng.Pure.mallocPhysCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ physAvail := hphys
    have hslots' : Mallocng.Pure.mallocSlotsCost
        (BitVec.zeroExtend 64 (BitVec.truncate 32 8192#64)).toNat ≤ slotsAvail := hslots
    sym_call halloc
    sym_branch hbr_oom
    · simp only [beq_iff_eq] at hbr_oom
      simp only [hbr_oom, ne_eq, not_true_eq_false, false_and]
      exact reaches_contradict_false_pool (by sep_cancel)
    · sym_steps
      sym_stack_free
      rw [hx0_val,
          split_u64_pair_pool (stdinInstanceAddr pl) 8#64 16#64 _ _ rfl,
          split_u64_pair_pool (stdinInstanceAddr pl) 24#64 32#64 _ _ rfl]
      dsimp only [Pure.STDIN_BUF_CAP]
      sym_ret
      refine Entails.trans ?_ (bupd_closure_pool_post_intro pl m rb_ret.x0)
      sep_cancel

def stdinInitializeIncompletePoolSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat) : AbiSpec where
  stackNeed := 176 + allocStackNeed
  pre := fun _ =>
    ⌜stdinInstanceAddr pl ≠ 0#64 ∧
      (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
    initHeap 0 physAvail slotsAvail
  post := fun _ _ =>
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinInstanceReady pl m ∗
    initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)

#derive_abi_frames stdinInitializeIncompletePoolSpec

private def StdinVtabSlotPool (pl : LinkPlacement) : SepProp :=
  ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
    (pl.atomAddr stdinInitClosureAtom.id)

private theorem sp_sub48_bounds_pool {sp : BitVec 64} (hsp : sp.toNat % 16 = 0)
    (hbnd : 48 ≤ sp.toNat) :
    (sp - 48#64).toNat % 8 = 0 ∧
    (sp - 48#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp - 48#64 + 16#64).toNat % 8 = 0 ∧
    (sp - 48#64 + 16#64).toNat + 8 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 48#64).toNat = sp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ sp.toNat; omega)]; rfl
  have hadd16 : (sp - 48#64 + 16#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub, Nat.mod_eq_of_lt (by change sp.toNat - 48 + 16 < 2 ^ 64; omega)]
    change sp.toNat - 48 + 16 = sp.toNat - 32; omega
  omega

private theorem reaches_pure_4th_pool {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post := by
  have h : (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) = (⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) := by ac_rfl
  rw [h]; exact Reaches.pure_left hk

theorem stdin_initialize_incomplete_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.atomAddr stdinInitializeAtom.id) ctx
      (stdinInitializeIncompletePoolSpec pl m initHeap dqLse lseFlag
        physAvail slotsAvail allocStackNeed) := by
  have hcode : ctx ⊢ CodeAtomLoaded stdinInitializeAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_clos : ctx ⊢ CodeAtomLoaded stdinInitClosureAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_out72 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_72Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_out31 : ctx ⊢ CodeAtomLoaded oUTLINED_FUNCTION_31Atom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hcode_once :
      ctx ⊢ CodeAtomLoaded
        rNvMs0_NtNtNtNtCsiKaSbYLw9fL_3std3sys4sync4once5futexNtB5_4Once4callAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_cas : ctx ⊢ CodeAtomLoaded aarch64_cas4_acqAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hcode_swp : ctx ⊢ CodeAtomLoaded aarch64_swp4_relAtom pl :=
    Entails.trans hcode_rs
      (by dsimp only [RustStdCodeCtx, langStartCodeCtx, langStartCleanupCodeCtx]; sep_cancel)
  have hvtab : ctx ⊢ RODataAtomLoaded stdinInitVtableDataAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hven_out72 := hpl.ven_stdin_init_out72
  have hven_out31 := hpl.ven_stdin_init_out31
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinInitializeIncompletePoolSpec]
  have hvtab_fn : ctx ⊢ StdinVtabSlotPool pl :=
    Entails.trans hvtab (stdin_vtable_fnPtr_pers pl)
  have hctx_dup : ctx ⊢ ctx ∗ StdinVtabSlotPool pl :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right _ hvtab_fn)
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        (stdinInstanceAddr pl).toNat % 8 = 0 ∧
        (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
        Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdinVtabSlotPool pl ∗
        StdinPayloadZero pl ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        initHeap 0 physAvail slotsAvail))
    (Entails.trans (sepConj_mono_left _ hctx_dup) (by sep_cancel)) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  sym_stack_alloc 48
  rw [show 176 + allocStackNeed - 48 = 128 + allocStackNeed by omega]
  have ⟨hspf_al, hspf_24, hcl_al, hcl_8⟩ := sp_sub48_bounds_pool hsp hsp_bound
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  have hout72 := AbiCallOk.mono_ctx hcode_out72 (outlined_function_72_atom_ok onExit pl)
  sym_call hout72
  have hcs72 := ‹CalleeSavedPreserved _ rb_ret›
  have hrb72 : rb_ret = { rb_ret with sp := rb.sp - 48#64 } := by
    cases rb_ret; cases hcs72; subst_vars; rfl
  conv => arg 3; rw [hrb72]
  refine reaches_pure_4th_pool fun ⟨_, _, _, hx3_eq, _, _, _, _, hx8_eq, _, hx10_eq, _⟩ => ?_
  sym_steps
  rw [ptsToUninit_add (addr := rb.sp - 48#64) (m := 24) (n := 8) (by decide)]
  have hclos_ok := stdin_init_closure_pool_atom_ok m initHeap (rb.sp - 48#64 + 16#64) (rb.sp - 48#64)
    physAvail slotsAvail allocStackNeed
    hcode_clos hpl.ven_stdin_clos_shim hpl.ven_stdin_clos_alloc hshim halloc
  have honce_ok := once_call_incomplete_builtins_sym_ok
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosurePoolPre pl initHeap (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdinInitClosurePoolPost pl m initHeap (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    hpl.sym_once_call hpl.sym_cas4_acq hpl.sym_swp4_rel hcode_once hcode_cas hcode_swp
    hpl.ven_once_60 hpl.ven_once_1f4 hpl.ven_once_124 hclos_ok
  let callSpec31 := onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
    (stdinInstanceAddr pl + 48#64) (rb.sp - 48#64 + 16#64)
    (pl.atomAddr stdinInitVtableDataAtom.id)
    (pl.atomAddr stdinInitClosureAtom.id) dqLse .discarded lseFlag (32 + allocStackNeed)
    (stdinInitClosurePoolPre pl initHeap (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
    (stdinInitClosurePoolPost pl m initHeap (rb.sp - 48#64 + 16#64) (rb.sp - 48#64) physAvail slotsAvail)
  let extraPre31 : MachineRegs → SepProp := fun r =>
    ⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
      r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
      r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinVtabSlotPool pl ∗
    StdinPayloadZero pl ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
    initHeap 0 physAvail slotsAvail
  let outPost31 : MachineRegs → MachineRegs → SepProp := fun r _ =>
    ptsToU64 (rb.sp - 48#64) .full 0#64 ∗
    ptsToU64 (r.sp + 8#64) .full r.x9 ∗
    ptsToU64 (rb.sp - 48#64 + 16#64) .full (rb.sp - 48#64) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    StdinPayloadReady pl m ∗
    ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_COMPLETE ∗
    initHeap 1 (physAvail - Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP)
      (slotsAvail - Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP)
  have hout31_ok := outlined_function_31_env_atom_ok hcode_out31 hpl.ven_out31_10 callSpec31
    (extraPre := extraPre31)
    (frameR := fun r => ptsToU64 (r.sp + 8#64) .full r.x9)
    (outPost := outPost31)
    (fun r => by
      dsimp only [extraPre31, callSpec31, StdinVtabSlotPool, onceCallIncompleteSpec,
        stdinInitClosurePoolPre]
      have hfront :
          (ptsToU64 r.sp .full r.x8 ∗
            ptsToU64 (r.sp + 8#64) .full r.x9 ∗
            ptsToU64 (r.sp + 16#64) .full r.x10 ∗
            (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              initHeap 0 physAvail slotsAvail)) =
          (⌜r.sp = rb.sp - 48#64 ∧ r.x0 = stdinInstanceAddr pl + 48#64 ∧
              r.x3 = pl.atomAddr stdinInitVtableDataAtom.id ∧
              r.x8 = stdinInstanceAddr pl ∧ r.x10 = rb.sp - 48#64⌝ ∗
            (ptsToU64 r.sp .full r.x8 ∗
              ptsToU64 (r.sp + 8#64) .full r.x9 ∗
              ptsToU64 (r.sp + 16#64) .full r.x10 ∗
              ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
              ptsToU64 (pl.atomAddr stdinInitVtableDataAtom.id + 0x20#64) .discarded
                (pl.atomAddr stdinInitClosureAtom.id) ∗
              StdinPayloadZero pl ∗
              ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
              initHeap 0 physAvail slotsAvail)) := by ac_rfl
      rw [hfront]
      apply pure_sepConj_elim_left; intro ⟨hrsp, hrx0, hrx3, hrx8, hrx10⟩
      rw [hrsp, hrx0, hrx3, hrx8, hrx10]
      sep_cancel
      exact ⟨hcl_al, hcl_8, hspf_al, by omega, hbase_ne, hbase_al, hbase_bnd, hphys, hslots⟩)
    (fun r r' _ => by
      dsimp only [outPost31, callSpec31, onceCallIncompleteSpec, stdinInitClosurePoolPost]
      sep_cancel)
    honce_ok
  have hout31_x16 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX16 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  have hout31_x30 : (outlinedFunction31EnvSpec callSpec31.stackNeed extraPre31 outPost31).FrameX30 :=
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  dsimp only [extraPre31, outPost31, callSpec31, onceCallIncompleteSpec] at hout31_ok hout31_x16 hout31_x30
  sym_call hout31_ok
  sym_steps
  sym_stack_free
  rw [show 128 + allocStackNeed + 48 = 176 + allocStackNeed by omega]
  unfold StdinInstanceReady
  sym_ret

/-- Cold-start `std::io::stdio::stdin()` pool initialization parameterized directly over
    `__rust_no_alloc_shim_is_unstable_v2` and `__rust_alloc` (`initHeap 0 → initHeap 1`). -/
theorem stdin_first_pool_init_rust_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rdlAllocInitStepSpec initHeap m.Block 0 physAvail slotsAvail allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstPoolInitSpec pl m initHeap dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  rw [hpl.sym_stdin]
  have hven_init := hpl.ven_stdin_init
  have hcode : ctx ⊢ CodeAtomLoaded stdinAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hinit := stdin_initialize_incomplete_pool_atom_ok m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed hpl hcode_rs hshim halloc
  have hinit_x16 := stdinInitializeIncompletePoolSpec_frameX16 pl m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed
  have hinit_x30 := stdinInitializeIncompletePoolSpec_frameX30 pl m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinFirstPoolInitSpec]
  refine Reaches.mono_pre (P' :=
      ⌜stdinInstanceAddr pl ≠ 0#64 ∧
        Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
      ⌜(stdinInstanceAddr pl).toNat % 8 = 0 ∧ (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        StdinPayloadZero pl ∗
        ptsToU32 (stdinInstanceAddr pl + 48#64) .full Pure.ONCE_INCOMPLETE ∗
        ptsTo (stdinInstanceAddr pl + 52#64) .full (List.replicate 4 0#8) ∗
        initHeap 0 physAvail slotsAvail))
    (by
      have hsplit := stdinInstance_rwInit_split pl
      dsimp only at hsplit
      let R_rest : SepProp :=
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
        ⌜stdinInstanceAddr pl ≠ 0#64 ∧
          Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        initHeap 0 physAvail slotsAvail
      have hperm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (192 + allocStackNeed) ∗
          (⌜stdinInstanceAddr pl ≠ 0#64 ∧
            Mallocng.Pure.mallocPhysCost Pure.STDIN_BUF_CAP ≤ physAvail ∧
            Mallocng.Pure.mallocSlotsCost Pure.STDIN_BUF_CAP ≤ slotsAvail⌝ ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          RWDataAtomInit stdinInstanceAtom pl ∗
          initHeap 0 physAvail slotsAvail)) =
          (RWDataAtomInit stdinInstanceAtom pl ∗ R_rest) := by
        dsimp only [R_rest]; ac_rfl
      rw [hperm]
      refine Entails.trans (sepConj_mono_left R_rest hsplit) ?_
      dsimp only [R_rest]; sep_cancel) ?_
  refine Reaches.pure_left fun ⟨hbase_ne, hphys, hslots⟩ =>
    Reaches.pure_left fun ⟨hbase_al, hbase_bnd⟩ => ?_
  have honce_al := stdinInstance_once_align hbase_al hbase_bnd
  have hbase_bnd' : (stdinInstanceAddr pl).toNat ≤ 281474976710600 := by
    have : (2 : Nat) ^ 48 = 281474976710656 := rfl; omega
  sym_stack_alloc 16
  rw [show 192 + allocStackNeed - 16 = 176 + allocStackNeed by omega]
  sym_steps 1
  rw [resolve_stdinInstance48 pl]
  sym_steps
  sym_call hinit
  have hcs_init := ‹CalleeSavedPreserved _ rb_ret›
  have hrb_init : rb_ret = { rb_ret with sp := rb.sp - 16#64 } := by
    cases rb_ret; cases hcs_init; subst_vars; rfl
  conv => arg 3; rw [hrb_init]
  sym_steps
  sym_stack_free
  rw [show 176 + allocStackNeed + 16 = 192 + allocStackNeed by omega]
  sym_ret

/-- Cold-start `std::io::stdio::stdin()` pool initialization stepping `initHeap 0` to `initHeap 1`
    directly from `mallocInitStepSpec` (`0 → 1`) and `RustStdAllocShimFwd`. -/
@[fn_spec "_RNvNtNtCsiKaSbYLw9fL_3std2io5stdio5stdin"]
theorem stdin_first_pool_init_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx extraCtx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (initHeap : Nat → Nat → Nat → SepProp)
    (dqLse : Dfrac) (lseFlag : BitVec 8)
    (physAvail slotsAvail allocStackNeed : Nat)
    (hpl : RustStdPlacement pl)
    (hcode_rs : ctx ⊢ RustStdCodeCtx pl)
    (hextra : ctx ⊢ extraCtx)
    (hfwd : RustStdAllocShimFwd onExit pl extraCtx)
    (halloc01 : ∀ pa sa : Nat,
      AbiCallOk onExit (pl.symAddr "malloc") ctx
        (mallocInitStepSpec initHeap m.Block 0 pa sa allocStackNeed)) :
    AbiCallOk onExit (pl.symAddr stdinSym) ctx
      (stdinFirstPoolInitSpec pl m initHeap dqLse lseFlag physAvail slotsAvail allocStackNeed) := by
  have hrdl_code : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl :=
    Entails.trans hcode_rs (by dsimp only [RustStdCodeCtx]; sep_cancel)
  have hrdl_ok := rdl_alloc_init_step_sym_ok initHeap m.Block 0 physAvail slotsAvail allocStackNeed
    hpl.sym_rdl_alloc hrdl_code hpl.ven_rdl_alloc (halloc01 physAvail slotsAvail)
  exact stdin_first_pool_init_rust_sym_ok m initHeap dqLse lseFlag
    physAvail slotsAvail allocStackNeed hpl hcode_rs
    (AbiCallOk.mono_ctx hextra hfwd.no_alloc_shim_ok)
    (hfwd.rust_alloc_fwd hextra hrdl_ok)

end VerifiedLibraries.RustStd

end
