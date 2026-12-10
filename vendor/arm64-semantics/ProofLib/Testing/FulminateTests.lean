/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Logic.ABI
import ProofLib.Core.ObjUnit
import ProofLib.Fulminate

/-!
# Clean-Slate `AtomSep` Fulminate Compiler Tests (`ProofLib.Testing.FulminateTests`)

- **Layer / Role**: Untrusted regression test suite (`ProofLib:Testing`, `0` TCB LOC).
- **Purpose**: Exercises positive and negative (`#guard_msgs`) compilation of:
  1. Pure ADTs, bitvector/nat helpers, named clause splitting, and linear slack folding.
  2. Module-sealed `AtomSep.SepProp` lowering across all 4 core memory primitives (`ptsTo`,
     `ptsToUninit`, `ptsToLazyFree`, `protNoneRange`), `@[expose]` wrappers (`ptsToU8..U64`,
     `StackBelow`), and automatic `Dfrac` → `CellPerm::Ro` (`RoSnapshot`) vs `.full` → `Rw`.
  3. Whole-machine OS/VMA/budget atoms (`regsOwn`, `tpidrOwn`, `brkOwn`, `anonRange`, `physMem`,
     `vaSlotsAt`, `RODataAtomLoaded`, `CodeAtomLoaded`) and `LinkPlacement` (`pl.atomAddr` →
     `pl.sym(...)`).
  4. Iris ghost allocator bridge (`GName`, `ghostNatMapAuth`, `ghostNatMapFrag`) and Iris
     modalities (`|==>`, `□`, `∨ₛ` checkpoint/rollback, `@[fulminate_extern]`, and negative
     rejection of bare `-∗`).
  5. Curried `AtomSep.AbiSpec` extraction (`stackNeed` + `arm_stack_guard_*`) and opt-in
     `@[fulminate_loop "sym" byteOff]` cutpoints.
-/

set_option autoImplicit false

namespace ProofLib.Testing.FulminateTests

open AtomSep AtomSep.ObjLink

/-! ## 1. Pure ADTs & Named Clause Splitting -/

structure WidgetHeader where
  base : BitVec 64
  len : Nat
  flags : BitVec 32

def WidgetValid (hdr : WidgetHeader) : Prop :=
  hdr.base ≠ 0#64 ∧
  hdr.base.toNat % 16 = 0 ∧
  hdr.len ≤ 4096

def widgetGlobalAtom : ObjDataAtom :=
  { id := { unit := "widget.o", idx := 0 }, debugName := "widget_global", kind := .rodata, size := 8, bytes := [] }

def widgetCodeAtom : CodeAtom :=
  { id := { unit := "widget.o", idx := 1 }, debugName := "widget_step", bytes := [] }

/-! ## 2. Spatial `AtomSep.SepProp` Fixtures -/

/-- Symbolic `dq : Dfrac` must lower to `CellPerm::Ro`, while `.full` lowers to `CellPerm::Rw`. -/
def WidgetBorrowOwn (dq : Dfrac) (inPtr outPtr : BitVec 64) (inWord : BitVec 64) : SepProp :=
  ptsToU64 inPtr dq inWord ∗
  ptsToUninit outPtr 16 ∗
  ptsToLazyFree (outPtr + 16#64) 32 ∗
  protNoneRange (outPtr + 48#64) 4096

/-- OS, VMA, `LinkPlacement`, ghost allocator map, and monotone credit slack folding. -/
def WidgetHeapOwn (γ : GName) (pl : LinkPlacement) (physAvail slotsAvail : Nat)
    (brkLo brkHi anonPtr : BitVec 64) : SepProp :=
  ∃ₛ (physExtra slotsExtra : Nat) (hdrVal : BitVec 64),
    ⌜4096 + physAvail + physExtra ≤ 1048576 ∧ slotsAvail + slotsExtra ≤ 64⌝ ∗
    ptsToU64 (pl.atomAddr widgetGlobalAtom.id) .full hdrVal ∗
    brkOwn brkLo brkHi ∗
    anonRange anonPtr 4096 ∗
    ghostNatMapAuth γ (fun _ => none) ∗
    RODataAtomLoaded widgetGlobalAtom pl ∗
    CodeAtomLoaded widgetCodeAtom pl ∗
    physMem (physAvail + physExtra) ∗
    vaSlotsAt .gib64 (slotsAvail + slotsExtra)

/-- Allocator block token verifying liveness without claiming caller payload bytes. -/
def WidgetBlockOwn (γ : GName) (ptr : BitVec 64) (reqSize : Nat) : SepProp :=
  ∃ₛ (allocId : Nat),
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + reqSize ≤ 2 ^ 64⌝ ∗
    ghostNatMapFrag γ allocId .full []

/-- Iris modalities: `|==>`, `□` (forces `CellPerm::Ro`), and `∨ₛ` (checkpoint/rollback). -/
def WidgetModalOwn (p q : BitVec 64) (v : BitVec 32) : SepProp :=
  |==> (□ ptsToU32 p .full v ∗ (ptsToU32 q .full 1#32 ∨ₛ ptsToU32 q .full 2#32))

/-- Bare `-∗` without `@[fulminate_extern]` must be rejected with an actionable error. -/
def WidgetBadWandOwn (p : BitVec 64) : SepProp :=
  ptsToU32 p .full 0#32 -∗ ptsToU32 p .full 1#32

/-- `@[fulminate_extern]` overrides higher-order wand predicates cleanly. -/
@[fulminate_extern "custom_widget_wand_check"]
def WidgetExternWandOwn (p : BitVec 64) : SepProp :=
  ptsToU32 p .full 0#32 -∗ ptsToU32 p .full 1#32

/-! ## 3. Curried `AbiSpec` Contract & `@[fulminate_loop]` Cutpoint -/

def widgetWriteSpec (γ : GName) (pl : LinkPlacement) (dq : Dfrac)
    (outPtr inPtr : BitVec 64) (inWord : BitVec 64) : AbiSpec where
  stackNeed := 96
  pre rb :=
    ⌜rb.x0 = outPtr ∧ rb.x1 = inPtr⌝ ∗
    StackBelow rb.sp 96 ∗
    ptsToU64 inPtr dq inWord ∗
    ptsToUninit outPtr 8 ∗
    WidgetBlockOwn γ outPtr 8 ∗
    WidgetExternWandOwn (pl.symAddr "widget_global")
  post rb rb' :=
    ⌜rb'.x0 = 0#64 ∧ rb.x0 = outPtr⌝ ∗
    ptsToU64 inPtr dq inWord ∗
    ptsToU64 outPtr .full inWord

@[fulminate_loop "widget_step" 24]
def widgetLoopInv (pl : LinkPlacement) (rb : MachineRegs) : SepProp :=
  ⌜rb.x0 ≠ 0#64⌝ ∗
  ptsToU64 (pl.atomAddr widgetGlobalAtom.id) .discarded rb.x0

/-! ## 4. Positive & Negative `#guard_msgs` Compilation Checks -/

#fulminate_assert [WidgetValid] contains [
  "pub struct WidgetHeader",
  "pub fn check_clauses_widget_valid",
  "sink.record(\"widget_valid::clause_0\"",
  "pub fn pure_widget_valid"
]

#fulminate_assert [WidgetBorrowOwn] contains [
  "pub fn sep_widget_borrow_own",
  "ctx.claim_u64_eq(in_ptr, CellPerm::Ro, in_word",
  "ctx.claim_mem_region(out_ptr, 16u128, CellPerm::Rw",
  "CellPerm::Lazy",
  "CellPerm::ProtNone"
]

#fulminate_assert [WidgetHeapOwn] contains [
  "pub fn sep_widget_heap_own",
  "(pl).sym(\"widget_global\")?",
  "ctx.read_u64(",
  "ctx.check_brk_range(brk_lo, brk_hi",
  "ctx.check_anon_range(anon_ptr, 4096u128",
  "((4096u128 + phys_avail) <= 1048576u128)",
  "(slots_avail <= 64u128)",
  "ghost_nat_map_auth"
]

#fulminate_assert [WidgetBlockOwn] contains [
  "pub fn sep_widget_block_own",
  "ctx.check_ghost_alloc_live(ptr, req_size"
]

#fulminate_assert [WidgetModalOwn] contains [
  "pub fn sep_widget_modal_own",
  "ctx.claim_u32_eq(p, CellPerm::Ro, v",
  "ctx.checkpoint()",
  "ctx.restore("
]

#fulminate_assert [widgetWriteSpec, widgetLoopInv] contains [
  "pub struct WidgetWriteSpecArgs",
  "pub fn stack_need_widget_write_spec",
  "96u64",
  "pub fn check_pre_widget_write_spec",
  "ctx.check_stack_below(s0.sp, 96u128",
  "CellPerm::Ro",
  "custom_widget_wand_check(ctx, (pl).sym(\"widget_global\")?)?",
  "pub fn contract_widget_write_spec",
  ".with_stack_need(stack_need)",
  "pub fn arm_stack_guard_widget_write_spec",
  "fulminate_rt::arm_stack_guard_hook(uc, entry_sp, stack_need, guard_window, stop_on_violation)",
  "pub fn cutpoint_widget_loop_inv",
  "symbol: \"widget_step\"",
  "offset: 24u64",
  "pub fn check_loop_widget_loop_inv"
]

/-- error: Fulminate: bare magic wand (`-∗` / `AtomSep.sepImp`) is not dynamically checkable; annotate the enclosing definition with `@[fulminate_extern "..."]` to supply a custom Rust checker. -/
#guard_msgs in
#fulminate_check WidgetBadWandOwn

end ProofLib.Testing.FulminateTests
