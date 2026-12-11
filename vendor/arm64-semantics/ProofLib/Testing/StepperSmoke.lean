/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.SymExec.Stepper

/-!
# Relocation-Native Smoke Tests for `ProofLib.SymExec.Stepper` (`ProofLib:Testing`)
-/

set_option autoImplicit false

/-!
## Part 3: Self-Contained Relocation-Native Smoke Tests (`private section`)
-/

section StepperSmokeTests

namespace AtomSep.StepperSmoke

open AtomSep AtomSep.ObjLink Arm64.Obj

private def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

private def smokeBssId : AtomId := { unit := "smoke.o", idx := 10 }
private def smokeBssAtom : ObjDataAtom :=
  { id := smokeBssId, kind := .bss, align := 8, size := 8 }

/-! ### Smoke Test 1: `sym_stack_alloc` + `STP` + `adrpAdd` + `gotPair` + `:lo12:` load/store + `LDP` + `sym_stack_free` + `sym_ret` -/

private def smokeCode1Id : AtomId := { unit := "smoke.o", idx := 1 }

private def smokeCode1Atom : CodeAtom :=
  { id := smokeCode1Id
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xa9007bfd#32, -- 0x04: stp x29, x30, [sp]
      0x90000008#32, -- 0x08: adrp x8, smokeBssAtom        (adrpAdd pair)
      0x91000108#32, -- 0x0c: add  x8, x8, :lo12:smokeBss
      0x90000009#32, -- 0x10: adrp x9, :got:ext_glob       (gotPair)
      0xf9400129#32, -- 0x14: ldr  x9, [x9, :got_lo12:ext_glob]
      0x9000000a#32, -- 0x18: adrp x10, smokeBssAtom       (standalone .adrpHi21)
      0x8b090000#32, -- 0x1c: add  x0, x0, x9
      0xf9000140#32, -- 0x20: str  x0, [x10, :lo12:smokeBss] (.ldst64Lo12 store)
      0xf9400140#32, -- 0x24: ldr  x0, [x10, :lo12:smokeBss] (.ldst64Lo12 load)
      0xa9407bfd#32, -- 0x28: ldp  x29, x30, [sp]
      0x910043ff#32, -- 0x2c: add  sp, sp, #16
      0xd65f03c0#32  -- 0x30: ret
    ]
    relocs := [
      { offset := 0x08, kind := .adrpHi21,      target := .atom smokeBssId 0, addend := 0 },
      { offset := 0x0c, kind := .addLo12,       target := .atom smokeBssId 0, addend := 0 },
      { offset := 0x10, kind := .adrGotPage,    target := .sym "ext_glob" false, addend := 0 },
      { offset := 0x14, kind := .ld64GotLo12Nc, target := .sym "ext_glob" false, addend := 0 },
      { offset := 0x18, kind := .adrpHi21,      target := .atom smokeBssId 0, addend := 0 },
      { offset := 0x20, kind := .ldst64Lo12,    target := .atom smokeBssId 0, addend := 0 },
      { offset := 0x24, kind := .ldst64Lo12,    target := .atom smokeBssId 0, addend := 0 }
    ] }

private theorem smoke_test_1_reloc_stack_and_lo12
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (cap : Nat)
    (hsp : rb0.sp.toNat % 16 = 0) (hcap : 16 ≤ cap) :
    let ctx := CodeAtomLoaded smokeCode1Atom pl ∗ GotSlotFrozen pl (.sym "ext_glob" false)
    Reaches onExit (pl.atomAddr smokeCode1Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ BssDataAtomInit smokeBssAtom pl)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ptsToU64 (pl.atomAddr smokeBssAtom.id) .full (rb0.x0 + pl.symAddr "ext_glob") ∗
          ⌜rb'.x0 = rb0.x0 + pl.symAddr "ext_glob"⌝) := by
  intro ctx
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret

/-! ### Smoke Test 2: `sym_branch` Splitting Symbolic `CBZ` into Taken & Fallthrough Offsets -/

private def smokeCode2Id : AtomId := { unit := "smoke.o", idx := 2 }

private def smokeCode2Atom : CodeAtom :=
  { id := smokeCode2Id
    align := 4
    bytes := wordsToBytes [
      0xb4000060#32, -- 0x00: cbz x0, .+12 (taken -> 0x0c, fallthrough -> 0x04)
      0x91000400#32, -- 0x04: add x0, x0, #1
      0xd65f03c0#32, -- 0x08: ret
      0xd2800540#32, -- 0x0c: mov x0, #42
      0xd65f03c0#32  -- 0x10: ret
    ] }

private theorem smoke_test_2_branch_cbz
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr smokeCode2Atom.id)
      (CodeAtomLoaded smokeCode2Atom pl ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ⌜rb'.x0 = if rb0.x0 == 0#64 then 42#64 else rb0.x0 + 1#64⌝) := by
  sym_branch hzero
  · sym_steps
    sym_ret
  · sym_steps
    sym_ret

/-! ### Smoke Test 3: `sym_call` Resolving `@[fn_spec]` over `.call26` (`BL`) & `sym_jump` over `.jump26` -/

private def smokeHelperSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝

@[fn_spec "__atomsep_stepper_smoke_add7"]
private theorem smoke_helper_add7_spec_thm
    {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp}
    (hcall_ok : AbiCallOk onExit (pl.symAddr "__atomsep_stepper_smoke_add7") ctx smokeHelperSpec) :
    AbiCallOk onExit (pl.symAddr "__atomsep_stepper_smoke_add7") ctx smokeHelperSpec :=
  hcall_ok

private def smokeCode3Id : AtomId := { unit := "smoke.o", idx := 3 }

private def smokeCode3Atom : CodeAtom :=
  { id := smokeCode3Id
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  __atomsep_stepper_smoke_add7 (.call26)
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "__atomsep_stepper_smoke_add7" false, addend := 0 }
    ] }

private theorem smoke_test_3_call26_fn_spec
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hven : pl.veneerAt smokeCode3Atom.id 0x08 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__atomsep_stepper_smoke_add7")
      (CodeAtomLoaded smokeCode3Atom pl) smokeHelperSpec) :
    AbiCallOk onExit (pl.atomAddr smokeCode3Atom.id)
      (CodeAtomLoaded smokeCode3Atom pl)
      { stackNeed := 16
        pre := fun _ => emp
        post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 7#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  sym_stack_alloc 16
  sym_steps
  sym_call
  sym_steps
  sym_stack_free
  sym_ret

private def smokeStartId : AtomId := { unit := "smoke.o", idx := 4 }

private def smokeStartAtom : CodeAtom :=
  { id := smokeStartId
    align := 4
    bytes := wordsToBytes [0x14000000#32] -- 0x00: b smokeCode2Atom (.jump26)
    relocs := [
      { offset := 0x00, kind := .jump26, target := .atom smokeCode2Id 0, addend := 0 }
    ] }

private theorem smoke_test_4_jump26_startup
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (hven : pl.veneerAt smokeStartAtom.id 0x00 = none)
    (htarget : Reaches onExit (pl.atomAddr smokeCode2Atom.id)
      (CodeAtomLoaded smokeStartAtom pl ∗ regsOwn rb0) (fun _ => ⌜False⌝)) :
    Reaches onExit (pl.atomAddr smokeStartAtom.id)
      (CodeAtomLoaded smokeStartAtom pl ∗ regsOwn rb0) (fun _ => ⌜False⌝) := by
  sym_jump
  exact htarget

/-! ### Smoke Test 5: `sym_call` Persistent Preconditions (`dupPersistent`) & `Nat.max` Stack Capacity -/

private def smokeTlsReadSpec (tp : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun _ => tpidrOwn .discarded tp
  post := fun _ rb' => tpidrOwn .discarded tp ∗ ⌜rb'.x0 = tp - 0xa4#64⌝

private def smokeReadOnlySliceSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x1.toNat = bs.length⌝ ∗ ptsTo rb.x0 dq bs
  post := fun rb rb' => ⌜rb'.x0 = BitVec.ofNat 64 bs.length⌝ ∗ ptsTo rb.x0 dq bs

private def smokeCode5Id : AtomId := { unit := "smoke.o", idx := 5 }

private def smokeCode5Atom : CodeAtom :=
  { id := smokeCode5Id
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  __smoke_tls_read
      0xaa1303e0#32, -- 0x0c: mov x0, x19
      0xaa1403e1#32, -- 0x10: mov x1, x20
      0x94000000#32, -- 0x14: bl  __smoke_ro_slice
      0xf94003fe#32, -- 0x18: ldr x30, [sp]
      0x910043ff#32, -- 0x1c: add sp, sp, #16
      0xd65f03c0#32  -- 0x20: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "__smoke_tls_read" false, addend := 0 },
      { offset := 0x14, kind := .call26, target := .sym "__smoke_ro_slice" false, addend := 0 }
    ] }

private theorem smoke_test_5_call_persistent_dup
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (tp roAddr : BitVec 64) (roBs : List (BitVec 8)) (extraNeed : Nat)
    (hro_len : roBs.length ≤ 256)
    (hven1 : pl.veneerAt smokeCode5Atom.id 0x08 = none)
    (hven2 : pl.veneerAt smokeCode5Atom.id 0x14 = none)
    (htls : ∀ tp' : BitVec 64,
      AbiCallOk onExit (pl.symAddr "__smoke_tls_read")
        (CodeAtomLoaded smokeCode5Atom pl) (smokeTlsReadSpec tp'))
    (hro : ∀ (dq : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__smoke_ro_slice")
        (CodeAtomLoaded smokeCode5Atom pl) (smokeReadOnlySliceSpec dq bs)) :
    AbiCallOk onExit (pl.atomAddr smokeCode5Atom.id)
      (CodeAtomLoaded smokeCode5Atom pl ∗ tpidrOwn .discarded tp ∗ ptsTo roAddr .discarded roBs)
      { stackNeed := 16 + Nat.max 16 extraNeed
        pre := fun rb => ⌜rb.x19 = roAddr ∧ rb.x20 = BitVec.ofNat 64 roBs.length⌝
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 roBs.length⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  have hpure_front :
      ((CodeAtomLoaded smokeCode5Atom pl ∗ tpidrOwn .discarded tp ∗ ptsTo roAddr .discarded roBs) ∗
        regsOwn rb ∗
        StackBelow rb.sp (16 + Nat.max 16 extraNeed) ∗
        ⌜rb.x19 = roAddr ∧ rb.x20 = BitVec.ofNat 64 roBs.length⌝) =
      (⌜rb.x19 = roAddr ∧ rb.x20 = BitVec.ofNat 64 roBs.length⌝ ∗
        ((CodeAtomLoaded smokeCode5Atom pl ∗ tpidrOwn .discarded tp ∗ ptsTo roAddr .discarded roBs) ∗
          regsOwn rb ∗
          StackBelow rb.sp (16 + Nat.max 16 extraNeed))) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx19, hx20⟩ => ?_
  have hrb : rb = { rb with x19 := roAddr, x20 := BitVec.ofNat 64 roBs.length } := by
    cases rb; simp at hx19 hx20; subst hx19 hx20; rfl
  rw [hrb]
  sym_stack_alloc 16
  sym_steps
  sym_call htls
  sym_steps
  sym_call hro
  sym_steps
  sym_stack_free
  sym_ret

/-! ### Smoke Test 6: `sym_call` Sub-Slice Carving & Post-Call Re-Merging (`ptsTo` & `ptsToUninit`) -/

private def smokeMutateSliceSpec (stackNeed : Nat) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => ⌜rb.x1.toNat = bs.length⌝ ∗ ptsTo rb.x0 .full bs
  post := fun rb _ => ptsTo rb.x0 .full (bs.map (fun b => b ^^^ 0x20#8))

private def smokeCode6aId : AtomId := { unit := "smoke.o", idx := 6 }

private def smokeCode6aAtom : CodeAtom :=
  { id := smokeCode6aId
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0xaa1303e0#32, -- 0x08: mov x0, x19            (prefix [0, 16))
      0xd2800201#32, -- 0x0c: mov x1, #16
      0x94000000#32, -- 0x10: bl  __smoke_ro_slice
      0x91004260#32, -- 0x14: add x0, x19, #16       (suffix [16, n))
      0xd1004281#32, -- 0x18: sub x1, x20, #16
      0x94000000#32, -- 0x1c: bl  __smoke_ro_slice
      0x91002260#32, -- 0x20: add x0, x19, #8        (middle [8, 24))
      0xd2800201#32, -- 0x24: mov x1, #16
      0x94000000#32, -- 0x28: bl  __smoke_mut_slice
      0xf94003fe#32, -- 0x2c: ldr x30, [sp]
      0x910043ff#32, -- 0x30: add sp, sp, #16
      0xd65f03c0#32  -- 0x34: ret
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "__smoke_ro_slice" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "__smoke_ro_slice" false, addend := 0 },
      { offset := 0x28, kind := .call26, target := .sym "__smoke_mut_slice" false, addend := 0 }
    ] }

private theorem smoke_test_6a_ptsTo_prefix_mid_suffix
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (buf : BitVec 64) (fullBs : List (BitVec 8)) (n mutNeed : Nat)
    (hn_eq : fullBs.length = n) (hn_lo : 32 ≤ n) (hn_hi : n ≤ 256)
    (hven1 : pl.veneerAt smokeCode6aAtom.id 0x10 = none)
    (hven2 : pl.veneerAt smokeCode6aAtom.id 0x1c = none)
    (hven3 : pl.veneerAt smokeCode6aAtom.id 0x28 = none)
    (hro : ∀ (dq : Dfrac) (bs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__smoke_ro_slice")
        (CodeAtomLoaded smokeCode6aAtom pl) (smokeReadOnlySliceSpec dq bs))
    (hmut : ∀ bs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "__smoke_mut_slice")
        (CodeAtomLoaded smokeCode6aAtom pl) (smokeMutateSliceSpec mutNeed bs)) :
    AbiCallOk onExit (pl.atomAddr smokeCode6aAtom.id)
      (CodeAtomLoaded smokeCode6aAtom pl)
      { stackNeed := 16 + Nat.max 16 mutNeed
        pre := fun rb =>
          ⌜rb.x19 = buf ∧ rb.x20 = BitVec.ofNat 64 n⌝ ∗ ptsTo buf .full fullBs
        post := fun _ _ =>
          ptsTo buf .full
            (fullBs.take 8 ++
              ((fullBs.drop 8).take 16).map (fun b => b ^^^ 0x20#8) ++
              fullBs.drop 24) } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  have hpure_front :
      (CodeAtomLoaded smokeCode6aAtom pl ∗
        regsOwn rb ∗
        StackBelow rb.sp (16 + Nat.max 16 mutNeed) ∗
        (⌜rb.x19 = buf ∧ rb.x20 = BitVec.ofNat 64 n⌝ ∗ ptsTo buf .full fullBs)) =
      (⌜rb.x19 = buf ∧ rb.x20 = BitVec.ofNat 64 n⌝ ∗
        (CodeAtomLoaded smokeCode6aAtom pl ∗
          regsOwn rb ∗
          StackBelow rb.sp (16 + Nat.max 16 mutNeed) ∗
          ptsTo buf .full fullBs)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx19, hx20⟩ => ?_
  have hrb : rb = { rb with x19 := buf, x20 := BitVec.ofNat 64 n } := by
    cases rb; simp at hx19 hx20; subst hx19 hx20; rfl
  rw [hrb]
  sym_stack_alloc 16
  sym_steps
  sym_call hro
  sym_steps
  sym_call hro
  sym_steps
  sym_call hmut
  sym_steps
  sym_stack_free
  sym_ret

private def smokeUninitScratchSpec : AbiSpec where
  stackNeed := 16
  pre := fun rb => ptsToUninit rb.x0 rb.x1.toNat
  post := fun rb _ => ptsToUninit rb.x0 rb.x1.toNat

private def smokeCode6bId : AtomId := { unit := "smoke.o", idx := 7 }

private def smokeCode6bAtom : CodeAtom :=
  { id := smokeCode6bId
    align := 4
    bytes := wordsToBytes [
      0xd10103ff#32, -- 0x00: sub sp, sp, #64
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x910043e0#32, -- 0x08: add x0, sp, #16
      0xd2800401#32, -- 0x0c: mov x1, #32
      0x94000000#32, -- 0x10: bl  __smoke_uninit_scratch
      0xf94003fe#32, -- 0x14: ldr x30, [sp]
      0x910103ff#32, -- 0x18: add sp, sp, #64
      0xd65f03c0#32  -- 0x1c: ret
    ]
    relocs := [
      { offset := 0x10, kind := .call26, target := .sym "__smoke_uninit_scratch" false, addend := 0 }
    ] }

private theorem smoke_test_6b_ptsToUninit_subslice
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hven : pl.veneerAt smokeCode6bAtom.id 0x10 = none)
    (huninit : AbiCallOk onExit (pl.symAddr "__smoke_uninit_scratch")
      (CodeAtomLoaded smokeCode6bAtom pl) smokeUninitScratchSpec) :
    AbiCallOk onExit (pl.atomAddr smokeCode6bAtom.id)
      (CodeAtomLoaded smokeCode6bAtom pl)
      { stackNeed := 80
        pre := fun _ => emp
        post := fun _ _ => emp } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  sym_stack_alloc 64
  sym_steps
  sym_call huninit
  sym_steps
  sym_stack_free
  sym_ret

/-! ### Smoke Test 7: Pre/Post-Indexed `STP`/`LDP`, `LDRB`+`SXTW`, `ptsToU64` Refold, & Deep `CodeAtom` -/

private def smokeCode7Id : AtomId := { unit := "smoke.o", idx := 8 }

private def smokeCode7Atom : CodeAtom :=
  { id := smokeCode7Id
    align := 4
    bytes := wordsToBytes [
      0xa9bf7bfd#32, -- 0x00: stp  x29, x30, [sp, #-16]!
      0x39400008#32, -- 0x04: ldrb w8, [x0]
      0x93407d08#32, -- 0x08: sxtw x8, w8
      0xf9000028#32, -- 0x0c: str  x8, [x1]
      0xf9400020#32, -- 0x10: ldr  x0, [x1]
      0xa8c17bfd#32, -- 0x14: ldp  x29, x30, [sp], #16
      0xd65f03c0#32  -- 0x18: ret
    ] }

private abbrev smokeRetPost7 (rb0 : MachineRegs) (slot : BitVec 64) (b : BitVec 8) :
    BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
      ptsToU64 slot .full (b.zeroExtend 64) ∗
      ⌜rb'.x0 = b.zeroExtend 64⌝

private theorem smoke_test_7_prepost_index_sxtw_ldrb_ptsToU64
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (b : BitVec 8) (tailBs : List (BitVec 8))
    (oldSlotVal : BitVec 64)
    (hsp : rb0.sp.toNat % 16 = 0) :
    Reaches onExit (pl.atomAddr smokeCode7Atom.id)
      (CodeAtomLoaded smokeCode7Atom pl ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16 ∗
        ptsTo rb0.x0 .discarded (b :: tailBs) ∗ ptsToU64 rb0.x1 .full oldSlotVal)
      (smokeRetPost7 rb0 rb0.x1 b) := by
  sym_stack_alloc 16
  sym_steps
  sym_stack_free
  sym_ret

private def smokeCode8Id : AtomId := { unit := "smoke.o", idx := 9 }

private def smokeCode8Atom : CodeAtom :=
  { id := smokeCode8Id
    align := 4
    bytes := wordsToBytes (List.replicate 52 0x91000400#32 ++ [0xd65f03c0#32]) }

private theorem smoke_test_8_deep_code_atom_no_recdepth
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr smokeCode8Atom.id)
      (CodeAtomLoaded smokeCode8Atom pl ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = rb0.x0 + 52#64⌝) := by
  sym_steps
  sym_ret

/-! ### Smoke Test 9: Left-Associated Multi-Field Struct `LDR`/`STR`/`LDP`/`STP` Slices -/

private def smokeCode9Id : AtomId := { unit := "smoke.o", idx := 10 }

private def smokeCode9Atom : CodeAtom :=
  { id := smokeCode9Id
    align := 4
    bytes := wordsToBytes [
      0xa9408c02#32, -- 0x00: ldp x2, x3, [x0, #8]
      0x91000442#32, -- 0x04: add x2, x2, #1
      0xa9008803#32, -- 0x08: stp x3, x2, [x0, #8]
      0xf9400c04#32, -- 0x0c: ldr x4, [x0, #24]
      0xf9000004#32, -- 0x10: str x4, [x0]
      0x8b040060#32, -- 0x14: add x0, x3, x4
      0xd65f03c0#32  -- 0x18: ret
    ] }

private theorem smoke_test_9_multifield_left_assoc_slices
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (a b c d : BitVec 64) :
    Reaches onExit (pl.atomAddr smokeCode9Atom.id)
      (CodeAtomLoaded smokeCode9Atom pl ∗ regsOwn rb0 ∗
        ptsTo rb0.x0 .full
          (((Arm64.leBytes64 a ++ Arm64.leBytes64 b) ++ Arm64.leBytes64 c) ++ Arm64.leBytes64 d))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsTo rb0.x0 .full
            (((Arm64.leBytes64 d ++ Arm64.leBytes64 c) ++ Arm64.leBytes64 (b + 1#64)) ++
              Arm64.leBytes64 d) ∗
          ⌜rb'.x0 = c + d⌝) := by
  sym_block
  sym_ret

/-! ### Smoke Test 10: Paired Adjacent `ptsToU64` Auto-Merging for `LDP` and `STP` -/

private def smokeCode10Id : AtomId := { unit := "smoke.o", idx := 11 }

private def smokeCode10Atom : CodeAtom :=
  { id := smokeCode10Id
    align := 4
    bytes := wordsToBytes [
      0xa9400c02#32, -- 0x00: ldp x2, x3, [x0]
      0xa9000803#32, -- 0x04: stp x3, x2, [x0]
      0x8b030040#32, -- 0x08: add x0, x2, x3
      0xd65f03c0#32  -- 0x0c: ret
    ] }

private theorem smoke_test_10_paired_ptsToU64_ldp_stp
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (v0 v1 : BitVec 64) :
    Reaches onExit (pl.atomAddr smokeCode10Atom.id)
      (CodeAtomLoaded smokeCode10Atom pl ∗ regsOwn rb0 ∗
        ptsToU64 rb0.x0 .full v0 ∗ ptsToU64 (rb0.x0 + 8#64) .full v1)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsToU64 rb0.x0 .full v1 ∗ ptsToU64 (rb0.x0 + 8#64) .full v0 ∗
          ⌜rb'.x0 = v0 + v1⌝) := by
  sym_block
  sym_ret

/-! ### Smoke Test 11: `sym_block to`, `sym_steps to`, Intra-Atom `b`, & Local Negation Branch -/

private def smokeCode11Id : AtomId := { unit := "smoke.o", idx := 12 }

private def smokeCode11Atom : CodeAtom :=
  { id := smokeCode11Id
    align := 4
    bytes := wordsToBytes [
      0x91000400#32, -- 0x00: add x0, x0, #1
      0x14000002#32, -- 0x04: b   0x0c
      0xd2800c60#32, -- 0x08: mov x0, #99 (skipped)
      0xb4000041#32, -- 0x0c: cbz x1, 0x14
      0x91002800#32, -- 0x10: add x0, x0, #10
      0x91000800#32, -- 0x14: add x0, x0, #2
      0xd65f03c0#32  -- 0x18: ret
    ] }

private theorem smoke_test_11_sym_block_to_and_intra_atom_branches
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (hnz : ¬ ((rb0.x1 == 0#64) = true)) :
    Reaches onExit (pl.atomAddr smokeCode11Atom.id)
      (CodeAtomLoaded smokeCode11Atom pl ∗ regsOwn { rb0 with x2 := 5#64 })
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ ⌜rb'.x0 = rb0.x0 + 13#64 ∧ rb'.x2 = 5#64⌝) := by
  sym_block to 0x0c
  sym_steps to 0x14
  sym_block
  sym_ret

/-! ### Smoke Test 12: `LDRSB` + `TBNZ w8, #31` Sign-Bit Simplification in `sym_branch` -/

private def smokeCode12Id : AtomId := { unit := "smoke.o", idx := 13 }

private def smokeCode12Atom : CodeAtom :=
  { id := smokeCode12Id
    align := 4
    bytes := wordsToBytes [
      0x39c00008#32, -- 0x00: ldrsb w8, [x0]
      0x37f80068#32, -- 0x04: tbnz  w8, #31, 0x10
      0xd2800000#32, -- 0x08: mov   x0, #0
      0xd65f03c0#32, -- 0x0c: ret
      0xd2800020#32, -- 0x10: mov   x0, #1
      0xd65f03c0#32  -- 0x14: ret
    ] }

private theorem smoke_test_12_ldrsb_tbnz_sign_bit
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (b : BitVec 8) (tailBs : List (BitVec 8)) :
    Reaches onExit (pl.atomAddr smokeCode12Atom.id)
      (CodeAtomLoaded smokeCode12Atom pl ∗ regsOwn rb0 ∗
        ptsTo rb0.x0 .discarded (b :: tailBs))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ⌜rb'.x0 = if b.getLsbD 7 then 1#64 else 0#64⌝) := by
  sym_step
  sym_branch hsign
  · have _hcheck : b.getLsbD 7 = true := hsign
    sym_block
    sym_ret
  · have _hcheck : b.getLsbD 7 = false := hsign
    sym_block
    sym_ret

/-! ### Smoke Test 13: Nested `@[expose]` `AbiSpec` Combinators Unfolded in `sym_call` -/

private def smokeInnerSpec : AbiSpec where
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 3#64⌝

private def smokeWrapSlotSpec (inner : AbiSpec) (extraStack : Nat) : AbiSpec where
  stackNeed := inner.stackNeed + extraStack
  pre := fun rb => ptsToU64 rb.x8 .full 0#64 ∗ inner.pre rb
  post := fun rb rb' => ptsToU64 rb.x8 .full rb.x0 ∗ inner.post rb rb'

private def smokeCode13Id : AtomId := { unit := "smoke.o", idx := 14 }

private def smokeCode13Atom : CodeAtom :=
  { id := smokeCode13Id
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl  __atomsep_stepper_smoke_wrapped (.call26)
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [
      { offset := 0x08, kind := .call26, target := .sym "__atomsep_stepper_smoke_wrapped" false, addend := 0 }
    ] }

private theorem smoke_test_13_nested_abispec_combinator_call
    (onExit : Arm64.Process.ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hven : pl.veneerAt smokeCode13Atom.id 0x08 = none)
    (hcallee : AbiCallOk onExit (pl.symAddr "__atomsep_stepper_smoke_wrapped")
      (CodeAtomLoaded smokeCode13Atom pl) (smokeWrapSlotSpec smokeInnerSpec 0)) :
    AbiCallOk onExit (pl.atomAddr smokeCode13Atom.id)
      (CodeAtomLoaded smokeCode13Atom pl)
      { stackNeed := 16
        pre := fun rb => ptsToU64 rb.x8 .full 0#64
        post := fun rb rb' => ptsToU64 rb.x8 .full rb.x0 ∗ ⌜rb'.x0 = rb.x0 + 3#64⌝ } := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only
  sym_stack_alloc 16
  sym_block
  sym_call hcallee
  sym_block
  sym_stack_free
  sym_ret

end AtomSep.StepperSmoke

end StepperSmokeTests
