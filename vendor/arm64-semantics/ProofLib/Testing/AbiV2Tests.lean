/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.ABI.V2
import ProofLib.IPM

/-!
# Calling-Convention-Abstract ABI V2 Tests (`ProofLib.Testing.AbiV2Tests`)

Covers:
1. Universal `FrameX16` / `FrameX30` / `FrameX18` for any `CallSpec` with zero per-spec proofs.
2. First-class persistent `FnSpecAt` + `SymFnSpec` manipulation inside IPM.
3. Exact `fnSpecAt_iff_abiCallOk` interop with V1 `AbiCallOk`.
4. Veneer-free discharge (`atomVeneersLoaded_of_noVeneers`) and transparent veneer transport
   (`veneerLoaded_fnSpecAt`, `atomVeneersLoaded_callTargetAddend`).
-/

set_option autoImplicit false

namespace AtomSep.Testing.AbiV2Tests

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink AtomSep.ABI.V2

/-- Example V2 `CallSpec`: zero `MachineRegs`, zero `FrameX16`, zero `FrameX30`. -/
def addOneSpec : CallSpec :=
  .fn1 (stackNeed := 0)
    (pre := fun _x => emp)
    (post := fun x r => ⌜r = x + 1#64⌝)

/-- 1. Universal `FrameX16`, `FrameX30`, `FrameX18` hold automatically for every `CallSpec`. -/
theorem test_universal_frames :
    addOneSpec.toAbiSpec.FrameX16 ∧
    addOneSpec.toAbiSpec.FrameX30 ∧
    addOneSpec.toAbiSpec.FrameX18 :=
  ⟨addOneSpec.toAbiSpec_frameX16,
   addOneSpec.toAbiSpec_frameX30,
   addOneSpec.toAbiSpec_frameX18⟩

/-- 2. `FnSpecAt` is first-class persistent in IPM: duplicate freely across split goals. -/
theorem test_fnSpecAt_persistent (onExit : ProcessOutcome → Prop) (addr : BitVec 64) :
    FnSpecAt onExit addr addOneSpec ⊢
      (FnSpecAt onExit addr addOneSpec ∗ FnSpecAt onExit addr addOneSpec) := by
  iIntros #hfn
  iFrame

/-- 3. Seamless V1 ↔ V2 bijection (`AbiCallOk ↔ (ctx ⊢ FnSpecAt ...)`). -/
theorem test_v1_v2_roundtrip (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (h : AbiCallOk onExit entry ctx addOneSpec.toAbiSpec .sysv) :
    AbiCallOk onExit entry ctx addOneSpec.toAbiSpec .sysv :=
  abiCallOk_of_fnSpecAt (fnSpecAt_of_abiCallOk h)

/-- 4. Non-veneer placements discharge `AtomVeneersLoaded` from `emp` in one line. -/
theorem test_no_veneers_emp (atom : CodeAtom) (pl : LinkPlacement)
    (hno : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl ⊢ (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl) := by
  iIntros #hcode
  iDestruct (atomVeneersLoaded_of_noVeneers hno) as #hven
  iFrame

/-- 5. Transparent veneer transport inside IPM without mentioning `x16`. -/
theorem test_veneer_transport (onExit : ProcessOutcome → Prop)
    (atom : CodeAtom) (pl : LinkPlacement) (r : RelocSite)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26) :
    (AtomVeneersLoaded atom pl ∗
     FnSpecAt onExit (pl.resolveTarget r.target r.addend) addOneSpec) ⊢
      FnSpecAt onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) addOneSpec := by
  exact atomVeneersLoaded_callTargetAddend hmem (Or.inl hkind)

/-- 6. Symbol rebinding is just `SymFnSpec.of_atom` (no `#derive_fn_specs` needed). -/
theorem test_sym_rebind (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (hsym : pl.symAddr "add_one" = pl.atomAddr id)
    (hnonweak : pl.undefWeak "add_one" = false) :
    FnSpecAt onExit (pl.atomAddr id) addOneSpec ⊢
      SymFnSpec onExit pl "add_one" addOneSpec :=
  SymFnSpec.of_atom hsym hnonweak

/-- 7. `CallSpec.sret0` and `CallSpec.a128` universal frames and `atomVeneersLoaded_of_noCallRelocs`. -/
def sret0InitSpec : CallSpec :=
  .sret0 (pre := fun dst => ptsToUninit dst 32) (post := fun dst => ptsToUninit dst 32)

theorem test_sret0_frames :
    sret0InitSpec.toAbiSpec.FrameX16 ∧ sret0InitSpec.toAbiSpec.FrameX30 :=
  ⟨sret0InitSpec.toAbiSpec_frameX16, sret0InitSpec.toAbiSpec_frameX30⟩

theorem test_noCallRelocs_rodata_atom (pl : LinkPlacement) :
    let roAtom : CodeAtom := {
      id := ⟨"test", 0⟩
      bytes := []
      relocs := [{ offset := 0, kind := .adrpHi21, target := .sym "ro" false, addend := 0 }]
    }
    emp ⊢ AtomVeneersLoaded roAtom pl :=
  atomVeneersLoaded_of_noCallRelocs

/-! ## 8. Extended GPR & FP/SIMD `CallSpec` Constructors -/

def fn0PairSpec : CallSpec :=
  .fn0_pair (pre := emp) (post := fun r0 r1 => ⌜r0 = r1⌝)

def fn4PairSpec : CallSpec :=
  .fn4_pair (pre := fun _ _ _ _ => emp)
    (post := fun a b c d r0 r1 => ⌜r0 = a + b ∧ r1 = c + d⌝)

def fn5VoidSpec : CallSpec :=
  .fn5_void (pre := fun a _ _ _ _ => ptsToUninit a 8)
    (post := fun a _ _ _ _ => ptsToUninit a 8)

def fn6Spec : CallSpec :=
  .fn6 (pre := fun _ _ _ _ _ _ => emp)
    (post := fun a b c d e f r => ⌜r = a + b + c + d + e + f⌝)

def fn6VoidSpec : CallSpec :=
  .fn6_void (pre := fun a _ _ _ _ _ => ptsToUninit a 8)
    (post := fun a _ _ _ _ _ => ptsToUninit a 8)

def fn7Spec : CallSpec :=
  .fn7 (pre := fun _ _ _ _ _ _ _ => emp)
    (post := fun a b c d e f g r => ⌜r = a + b + c + d + e + f + g⌝)

def fn7VoidSpec : CallSpec :=
  .fn7_void (pre := fun a _ _ _ _ _ _ => ptsToUninit a 8)
    (post := fun a _ _ _ _ _ _ => ptsToUninit a 8)

def fn8Spec : CallSpec :=
  .fn8 (pre := fun _ _ _ _ _ _ _ _ => emp)
    (post := fun a b c d e f g h r => ⌜r = a + b + c + d + e + f + g + h⌝)

def fn8VoidSpec : CallSpec :=
  .fn8_void (pre := fun a _ _ _ _ _ _ _ => ptsToUninit a 8)
    (post := fun a _ _ _ _ _ _ _ => ptsToUninit a 8)

def sret4Spec : CallSpec :=
  .sret4 (pre := fun dst _ _ _ _ => ptsToUninit dst 16)
    (post := fun dst _ _ _ _ => ptsToUninit dst 16)

def simdSpecs : List CallSpec := [
  .fn_v1 (pre := fun _ => emp) (post := fun v r => ⌜r = v.truncate 64⌝),
  .fn_v2 (pre := fun _ _ => emp) (post := fun v0 v1 r => ⌜r = (v0 + v1).truncate 64⌝),
  .fn_x1_v1 (pre := fun _ _ => emp) (post := fun x v r => ⌜r = x + v.truncate 64⌝),
  .fn_x2_v1 (pre := fun _ _ _ => emp) (post := fun x0 x1 v r => ⌜r = x0 + x1 + v.truncate 64⌝),
  .fn_x1_v1_pair (pre := fun _ _ => emp)
    (post := fun x v r0 r1 => ⌜r0 = x ∧ r1 = v.truncate 64⌝),
  .fn_v1_ret_v1 (pre := fun _ => emp) (post := fun v r => ⌜r = v⌝),
  .fn_v2_ret_v1 (pre := fun _ _ => emp) (post := fun v0 v1 r => ⌜r = v0 + v1⌝),
  .fn_x1_v1_ret_v1 (pre := fun _ _ => emp)
    (post := fun x v r => ⌜r = v + x.zeroExtend 128⌝),
  .fn_v1_void (pre := fun _ => emp) (post := fun _ => emp),
  .fn_x1_v1_void (pre := fun a _ => ptsToUninit a 16) (post := fun a _ => ptsToUninit a 16)
]

theorem test_all_new_constructors_universal_frames :
    (∀ s ∈ [fn0PairSpec, fn4PairSpec, fn5VoidSpec, fn6Spec, fn6VoidSpec,
            fn7Spec, fn7VoidSpec, fn8Spec, fn8VoidSpec, sret4Spec] ++ simdSpecs,
      s.toAbiSpec.FrameX16 ∧ s.toAbiSpec.FrameX30 ∧ s.toAbiSpec.FrameX18) := by
  intro s _
  exact ⟨s.toAbiSpec_frameX16, s.toAbiSpec_frameX30, s.toAbiSpec_frameX18⟩

/-- Verify FP/SIMD `toAbiSpec` reads `rb.simd.v0` / `rb.x0` and returns `rb'.simd.v0` definitionally. -/
theorem test_simd_constructor_projection (rb rb' : MachineRegs) :
    let s := CallSpec.fn_x1_v1_ret_v1
      (pre := fun x v => ⌜x = v.truncate 64⌝)
      (post := fun x v r => ⌜r = v + x.zeroExtend 128⌝)
    s.toAbiSpec.pre rb = ⌜rb.x0 = rb.simd.v0.truncate 64⌝ ∧
    s.toAbiSpec.post rb rb' = ⌜rb'.simd.v0 = rb.simd.v0 + rb.x0.zeroExtend 128⌝ :=
  ⟨rfl, rfl⟩

/-! ## 9. One-Line V1 `AbiSpec` → V2 `FnSpecAt` Bridge -/

private def sampleV1CopySpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre rb := ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq bs ∗ ⌜bs.length = rb.x2.toNat⌝
  post rb rb' := ⌜rb'.x0 = rb.x0⌝ ∗ ptsTo rb.x0 .full bs ∗ ptsTo rb.x1 dq bs

theorem test_v1_c_one_line_bridge (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx (sampleV1CopySpec dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (CallSpec.ofAbiSpec (.c 3 1 16 .sysv) (sampleV1CopySpec dq bs)) :=
  fnSpecAt_of_abiCallOk_c 3 1 hok

private def sampleV1SretSpec : AbiSpec where
  stackNeed := 32
  pre rb := ptsToUninit rb.x8 16 ∗ ⌜rb.x0 = rb.x1⌝
  post rb _rb' := ptsToUninit rb.x8 16

theorem test_v1_sret_one_line_bridge (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (hok : AbiCallOk onExit entry ctx sampleV1SretSpec .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (CallSpec.ofAbiSpec (.sret 2 32 .sysv) sampleV1SretSpec) :=
  fnSpecAt_of_abiCallOk_sret 2 hok

private def sampleV1MixedSpec : AbiSpec where
  stackNeed := 0
  pre rb := ⌜rb.x0 = rb.simd.v0.truncate 64⌝
  post rb rb' := ⌜rb'.simd.v0 = rb.simd.v0⌝

theorem test_v1_mixed_one_line_bridge (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx]
    (hok : AbiCallOk onExit entry ctx sampleV1MixedSpec .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (CallSpec.ofAbiSpec (.mixed 1 1 0 1 0 .sysv) sampleV1MixedSpec) :=
  fnSpecAt_of_abiCallOk_ofAbiSpec (.mixed 1 1 0 1 0 .sysv) hok

-- Negative `#guard_msgs` test: bridging a 3-arg V1 `AbiSpec` with arity 1 rejects cleanly.
/--
error: could not synthesize default value for parameter 'hpre' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  (sampleV1CopySpec dq bs).pre
    (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).argLocs
      ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readArgs rb))
is not definitionally equal to the right-hand side
  (sampleV1CopySpec dq bs).pre rb

onExit : ProcessOutcome → Prop
entry : BitVec 64
ctx : SepProp
inst✝ : SepPersistent ctx
dq : Dfrac
bs : List (BitVec 8)
hok : AbiCallOk onExit entry ctx (sampleV1CopySpec dq bs)
rb : MachineRegs
⊢ (sampleV1CopySpec dq bs).pre
      (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).argLocs
        ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readArgs rb)) =
    (sampleV1CopySpec dq bs).pre rb
---
error: could not synthesize default value for parameter 'hpost' using tactics
---
error: Tactic `rfl` failed: The left-hand side
  (sampleV1CopySpec dq bs).post rb rb'
is not definitionally equal to the right-hand side
  (sampleV1CopySpec dq bs).post
    (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).argLocs
      ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readArgs rb))
    (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).retLocs
      ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readRets rb'))

onExit : ProcessOutcome → Prop
entry : BitVec 64
ctx : SepProp
inst✝ : SepPersistent ctx
dq : Dfrac
bs : List (BitVec 8)
hok : AbiCallOk onExit entry ctx (sampleV1CopySpec dq bs)
rb rb' : MachineRegs
⊢ (sampleV1CopySpec dq bs).post rb rb' =
    (sampleV1CopySpec dq bs).post
      (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).argLocs
        ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readArgs rb))
      (CallSig.regsOfVals (CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).retLocs
        ((CallSig.c 1 1 (sampleV1CopySpec dq bs).stackNeed).readRets rb'))
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (ctx : SepProp) [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hok : AbiCallOk onExit entry ctx (sampleV1CopySpec dq bs) .sysv) :
    ctx ⊢ FnSpecAt onExit entry
      (CallSpec.ofAbiSpec (.c 1 1 16 .sysv) (sampleV1CopySpec dq bs)) :=
  fnSpecAt_of_abiCallOk_c 1 1 hok

/-! ## 10. Direct `FnSpecAt` Combinators (`fnSpecAt_mono`, `fnSpecAt_frame`) -/

theorem test_fnSpecAt_mono (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (P : SepProp) :
    let weakSpec : CallSpec :=
      .fn1 (stackNeed := 16)
        (pre := fun _ => P)
        (post := fun x r => ⌜r = x + 1#64⌝ ∨ₛ ⌜r = 0#64⌝)
    FnSpecAt onExit entry addOneSpec ⊢ FnSpecAt onExit entry weakSpec :=
  fnSpecAt_mono
    (hpre := fun _ => affine_elim P)
    (hpost := fun _ _ => sepOr_intro_left _ _)

theorem test_fnSpecAt_frame (onExit : ProcessOutcome → Prop) (entry : BitVec 64)
    (R : SepProp) :
    FnSpecAt onExit entry addOneSpec ⊢ FnSpecAt onExit entry (addOneSpec.frame R) :=
  fnSpecAt_frame addOneSpec R

-- Negative `#guard_msgs` test: `fnSpecAt_mono` rejects shrinking `stackNeed` (16 → 0).
/--
error: could not synthesize default value for parameter 'hstack' using tactics
---
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  b ≥ 0
  a ≥ 0
  a - b ≥ 1
where
 a := ↑(CallSpec.fn1 16 AbiFlavor.sysv (fun x => emp) fun x r => ⌜r = x + 1#64⌝).sig.stackNeed
 b := ↑addOneSpec.sig.stackNeed
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (entry : BitVec 64) :
    let bigStackSpec : CallSpec :=
      .fn1 (stackNeed := 16) (pre := fun _ => emp) (post := fun x r => ⌜r = x + 1#64⌝)
    FnSpecAt onExit entry bigStackSpec ⊢ FnSpecAt onExit entry addOneSpec :=
  fnSpecAt_mono (hpre := fun _ => Entails.rfl) (hpost := fun _ _ => Entails.rfl)

end AtomSep.Testing.AbiV2Tests
