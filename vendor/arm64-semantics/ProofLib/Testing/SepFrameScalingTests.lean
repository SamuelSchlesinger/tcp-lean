/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Large-Frame Scaling & Fast-Reject Regression Tests (`ProofLib.Testing.SepFrameScalingTests`)

- **Layer / Role**: Positive and negative (`#guard_msgs`) regression test suite (`ProofLib:Testing`).
- **Purpose**: Verifies near-linear matching and shallow proof-spine construction across `60–100`-atom
  separation-logic frames under tight `maxHeartbeats` (`200000`) and `maxRecDepth` (`1024`) budgets.
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.SepFrameScaling

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

def opaquePayloadA (seed : BitVec 64) : List (BitVec 8) :=
  List.replicate 4096 (BitVec.truncate 8 seed)

def opaquePayloadB (seed : BitVec 64) : List (BitVec 8) :=
  List.replicate 4096 (BitVec.truncate 8 (seed + 1#64))

def widgetSlotPred (addr : BitVec 64) (tag : Nat) (seed : BitVec 64) : SepProp :=
  ptsTo addr .full (List.replicate 256 (BitVec.ofNat 8 tag) ++ Arm64.leBytes64 seed)

@[expose] def alphaCodeAtomA : CodeAtom :=
  { id := { unit := "alpha_scale.o", idx := 1 }
    align := 4
    bytes := List.replicate 1024 0x1f#8 }

@[expose] def alphaCodeAtomB : CodeAtom :=
  { id := { unit := "alpha_scale.o", idx := 2 }
    align := 4
    bytes := List.replicate 1024 0xd6#8 }

@[expose] def alphaCodeAtomC : CodeAtom :=
  { id := { unit := "alpha_scale.o", idx := 3 }
    align := 4
    bytes := List.replicate 1024 0x90#8 }

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_80_atom_sep_frame_stress
    (sp bufA bufB bufC : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) (cap : Nat) (hcap : 128 ≤ cap) :
    (regsOwn rb ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomC pl ∗
     StackBelow sp cap ∗
     ⌜cap ≤ 65536⌝ ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufC .full (opaquePayloadB rb.x3) ∗
     ptsToUninit (sp + 0x300#64) 64 ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     widgetSlotPred (sp + 0x520#64) 2 rb.x2 ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗
     ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗ ptsToU64 (sp + 0x1e8#64) .full (v 61) ∗
     ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗ ptsToU64 (sp + 0x1f8#64) .full (v 63) ∗
     ptsToU64 (sp + 0x200#64) .full (v 64) ∗ ptsToU64 (sp + 0x208#64) .full (v 65) ∗
     ptsToU64 (sp + 0x210#64) .full (v 66) ∗ ptsToU64 (sp + 0x218#64) .full (v 67) ∗
     ptsToU64 (sp + 0x220#64) .full (v 68) ∗ ptsToU64 (sp + 0x228#64) .full (v 69) ∗
     ptsToU64 (sp + 0x230#64) .full (v 70) ∗ ptsToU64 (sp + 0x238#64) .full (v 71) ∗
     ptsToU64 (sp + 0x240#64) .full (v 72) ∗ ptsToU64 (sp + 0x248#64) .full (v 73) ∗
     ptsToU64 (sp + 0x250#64) .full (v 74) ∗ ptsToU64 (sp + 0x258#64) .full (v 75) ∗
     ptsToU64 (sp + 0x260#64) .full (v 76) ∗ ptsToU64 (sp + 0x268#64) .full (v 77) ∗
     ptsToU64 (sp + 0x270#64) .full (v 78) ∗ ptsToU64 (sp + 0x278#64) .full (v 79)) ⊢
    (ptsToU64 (sp + 0x278#64) .full (v 79) ∗ ptsToU64 (sp + 0x270#64) .full (v 78) ∗
     ptsToU64 (sp + 0x268#64) .full (v 77) ∗ ptsToU64 (sp + 0x260#64) .full (v 76) ∗
     ptsToU64 (sp + 0x258#64) .full (v 75) ∗ ptsToU64 (sp + 0x250#64) .full (v 74) ∗
     ptsToU64 (sp + 0x248#64) .full (v 73) ∗ ptsToU64 (sp + 0x240#64) .full (v 72) ∗
     ptsToU64 (sp + 0x238#64) .full (v 71) ∗ ptsToU64 (sp + 0x230#64) .full (v 70) ∗
     ptsToU64 (sp + 0x228#64) .full (v 69) ∗ ptsToU64 (sp + 0x220#64) .full (v 68) ∗
     ptsToU64 (sp + 0x218#64) .full (v 67) ∗ ptsToU64 (sp + 0x210#64) .full (v 66) ∗
     ptsToU64 (sp + 0x208#64) .full (v 65) ∗ ptsToU64 (sp + 0x200#64) .full (v 64) ∗
     ptsToU64 (sp + 0x1f8#64) .full (v 63) ∗ ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗
     ptsToU64 (sp + 0x1e8#64) .full (v 61) ∗ ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗
     ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗ ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗
     ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗ ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗
     ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗ ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗
     ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗ ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗
     ptsToU64 (sp + 0x198#64) .full (v 51) ∗ ptsToU64 (sp + 0x190#64) .full (v 50) ∗
     ptsToU64 (sp + 0x188#64) .full (v 49) ∗ ptsToU64 (sp + 0x180#64) .full (v 48) ∗
     ptsToU64 (sp + 0x178#64) .full (v 47) ∗ ptsToU64 (sp + 0x170#64) .full (v 46) ∗
     ptsToU64 (sp + 0x168#64) .full (v 45) ∗ ptsToU64 (sp + 0x160#64) .full (v 44) ∗
     ptsToU64 (sp + 0x158#64) .full (v 43) ∗ ptsToU64 (sp + 0x150#64) .full (v 42) ∗
     ptsToU64 (sp + 0x148#64) .full (v 41) ∗ ptsToU64 (sp + 0x140#64) .full (v 40) ∗
     ptsToU64 (sp + 0x138#64) .full (v 39) ∗ ptsToU64 (sp + 0x130#64) .full (v 38) ∗
     ptsToU64 (sp + 0x128#64) .full (v 37) ∗ ptsToU64 (sp + 0x120#64) .full (v 36) ∗
     ptsToU64 (sp + 0x118#64) .full (v 35) ∗ ptsToU64 (sp + 0x110#64) .full (v 34) ∗
     ptsToU64 (sp + 0x108#64) .full (v 33) ∗ ptsToU64 (sp + 0x100#64) .full (v 32) ∗
     ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗ ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗
     ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗ ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗
     ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗ ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗
     ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗ ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗
     ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗ ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗
     ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗ ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗
     ptsToU64 (sp + 0x098#64) .full (v 19) ∗ ptsToU64 (sp + 0x090#64) .full (v 18) ∗
     ptsToU64 (sp + 0x088#64) .full (v 17) ∗ ptsToU64 (sp + 0x080#64) .full (v 16) ∗
     ptsToU64 (sp + 0x078#64) .full (v 15) ∗ ptsToU64 (sp + 0x070#64) .full (v 14) ∗
     ptsToU64 (sp + 0x068#64) .full (v 13) ∗ ptsToU64 (sp + 0x060#64) .full (v 12) ∗
     ptsToU64 (sp + 0x058#64) .full (v 11) ∗ ptsToU64 (sp + 0x050#64) .full (v 10) ∗
     ptsToU64 (sp + 0x048#64) .full (v 9) ∗ ptsToU64 (sp + 0x040#64) .full (v 8) ∗
     ptsToU64 (sp + 0x038#64) .full (v 7) ∗ ptsToU64 (sp + 0x030#64) .full (v 6) ∗
     ptsToU64 (sp + 0x028#64) .full (v 5) ∗ ptsToU64 (sp + 0x020#64) .full (v 4) ∗
     ptsToU64 (sp + 0x018#64) .full (v 3) ∗ ptsToU64 (sp + 0x010#64) .full (v 2) ∗
     ptsToU64 (sp + 0x008#64) .full (v 1) ∗ ptsToU64 (sp + 0x000#64) .full (v 0) ∗
     widgetSlotPred (sp + 0x520#64) 2 rb.x2 ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsToUninit (sp + 0x310#64) 32 ∗
     ptsTo bufC .full (opaquePayloadB rb.x3) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufA .full ((List.replicate 4096 0#8).take 1024) ∗
     ⌜cap ≤ 131072⌝ ∗
     StackBelow sp 64 ∗
     CodeAtomLoaded alphaCodeAtomC pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     regsOwn rb) := by
  sep_frame

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_80_atom_sep_perm_stress
    (sp bufA bufB bufC : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) (cap : Nat) :
    (regsOwn rb ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomC pl ∗
     StackBelow sp cap ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufC .full (opaquePayloadB rb.x3) ∗
     ptsToUninit (sp + 0x300#64) 64 ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     widgetSlotPred (sp + 0x520#64) 2 rb.x2 ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗
     ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗ ptsToU64 (sp + 0x1e8#64) .full (v 61) ∗
     ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗ ptsToU64 (sp + 0x1f8#64) .full (v 63) ∗
     ptsToU64 (sp + 0x200#64) .full (v 64) ∗ ptsToU64 (sp + 0x208#64) .full (v 65) ∗
     ptsToU64 (sp + 0x210#64) .full (v 66) ∗ ptsToU64 (sp + 0x218#64) .full (v 67) ∗
     ptsToU64 (sp + 0x220#64) .full (v 68) ∗ ptsToU64 (sp + 0x228#64) .full (v 69) ∗
     ptsToU64 (sp + 0x230#64) .full (v 70) ∗ ptsToU64 (sp + 0x238#64) .full (v 71) ∗
     ptsToU64 (sp + 0x240#64) .full (v 72) ∗ ptsToU64 (sp + 0x248#64) .full (v 73) ∗
     ptsToU64 (sp + 0x250#64) .full (v 74) ∗ ptsToU64 (sp + 0x258#64) .full (v 75) ∗
     ptsToU64 (sp + 0x260#64) .full (v 76) ∗ ptsToU64 (sp + 0x268#64) .full (v 77) ∗
     ptsToU64 (sp + 0x270#64) .full (v 78) ∗ ptsToU64 (sp + 0x278#64) .full (v 79)) =
    (ptsToU64 (sp + 0x278#64) .full (v 79) ∗ ptsToU64 (sp + 0x270#64) .full (v 78) ∗
     ptsToU64 (sp + 0x268#64) .full (v 77) ∗ ptsToU64 (sp + 0x260#64) .full (v 76) ∗
     ptsToU64 (sp + 0x258#64) .full (v 75) ∗ ptsToU64 (sp + 0x250#64) .full (v 74) ∗
     ptsToU64 (sp + 0x248#64) .full (v 73) ∗ ptsToU64 (sp + 0x240#64) .full (v 72) ∗
     ptsToU64 (sp + 0x238#64) .full (v 71) ∗ ptsToU64 (sp + 0x230#64) .full (v 70) ∗
     ptsToU64 (sp + 0x228#64) .full (v 69) ∗ ptsToU64 (sp + 0x220#64) .full (v 68) ∗
     ptsToU64 (sp + 0x218#64) .full (v 67) ∗ ptsToU64 (sp + 0x210#64) .full (v 66) ∗
     ptsToU64 (sp + 0x208#64) .full (v 65) ∗ ptsToU64 (sp + 0x200#64) .full (v 64) ∗
     ptsToU64 (sp + 0x1f8#64) .full (v 63) ∗ ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗
     ptsToU64 (sp + 0x1e8#64) .full (v 61) ∗ ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗
     ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗ ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗
     ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗ ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗
     ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗ ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗
     ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗ ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗
     ptsToU64 (sp + 0x198#64) .full (v 51) ∗ ptsToU64 (sp + 0x190#64) .full (v 50) ∗
     ptsToU64 (sp + 0x188#64) .full (v 49) ∗ ptsToU64 (sp + 0x180#64) .full (v 48) ∗
     ptsToU64 (sp + 0x178#64) .full (v 47) ∗ ptsToU64 (sp + 0x170#64) .full (v 46) ∗
     ptsToU64 (sp + 0x168#64) .full (v 45) ∗ ptsToU64 (sp + 0x160#64) .full (v 44) ∗
     ptsToU64 (sp + 0x158#64) .full (v 43) ∗ ptsToU64 (sp + 0x150#64) .full (v 42) ∗
     ptsToU64 (sp + 0x148#64) .full (v 41) ∗ ptsToU64 (sp + 0x140#64) .full (v 40) ∗
     ptsToU64 (sp + 0x138#64) .full (v 39) ∗ ptsToU64 (sp + 0x130#64) .full (v 38) ∗
     ptsToU64 (sp + 0x128#64) .full (v 37) ∗ ptsToU64 (sp + 0x120#64) .full (v 36) ∗
     ptsToU64 (sp + 0x118#64) .full (v 35) ∗ ptsToU64 (sp + 0x110#64) .full (v 34) ∗
     ptsToU64 (sp + 0x108#64) .full (v 33) ∗ ptsToU64 (sp + 0x100#64) .full (v 32) ∗
     ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗ ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗
     ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗ ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗
     ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗ ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗
     ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗ ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗
     ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗ ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗
     ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗ ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗
     ptsToU64 (sp + 0x098#64) .full (v 19) ∗ ptsToU64 (sp + 0x090#64) .full (v 18) ∗
     ptsToU64 (sp + 0x088#64) .full (v 17) ∗ ptsToU64 (sp + 0x080#64) .full (v 16) ∗
     ptsToU64 (sp + 0x078#64) .full (v 15) ∗ ptsToU64 (sp + 0x070#64) .full (v 14) ∗
     ptsToU64 (sp + 0x068#64) .full (v 13) ∗ ptsToU64 (sp + 0x060#64) .full (v 12) ∗
     ptsToU64 (sp + 0x058#64) .full (v 11) ∗ ptsToU64 (sp + 0x050#64) .full (v 10) ∗
     ptsToU64 (sp + 0x048#64) .full (v 9) ∗ ptsToU64 (sp + 0x040#64) .full (v 8) ∗
     ptsToU64 (sp + 0x038#64) .full (v 7) ∗ ptsToU64 (sp + 0x030#64) .full (v 6) ∗
     ptsToU64 (sp + 0x028#64) .full (v 5) ∗ ptsToU64 (sp + 0x020#64) .full (v 4) ∗
     ptsToU64 (sp + 0x018#64) .full (v 3) ∗ ptsToU64 (sp + 0x010#64) .full (v 2) ∗
     ptsToU64 (sp + 0x008#64) .full (v 1) ∗ ptsToU64 (sp + 0x000#64) .full (v 0) ∗
     widgetSlotPred (sp + 0x520#64) 2 rb.x2 ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsToUninit (sp + 0x300#64) 64 ∗
     ptsTo bufC .full (opaquePayloadB rb.x3) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     StackBelow sp cap ∗
     CodeAtomLoaded alphaCodeAtomC pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     regsOwn rb) := by
  sep_perm

@[expose] def slotAddrAlias (sp : BitVec 64) : BitVec 64 :=
  sp + 0x120#64

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_68_atom_sep_frame_bupd_mvar_and_alias
    (sp bufA bufB : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) :
    ∃ valOut : BitVec 64,
      (regsOwn rb ∗
       CodeAtomLoaded alphaCodeAtomA pl ∗
       CodeAtomLoaded alphaCodeAtomB pl ∗
       ptsTo bufA .full (List.replicate 4096 0#8) ∗
       ptsTo bufB .full (opaquePayloadA rb.x0) ∗
       widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
       ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
       ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
       ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
       ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
       ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
       ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
       ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
       ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
       ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
       ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
       ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
       ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
       ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
       ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
       ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
       ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
       ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
       ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
       ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
       ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
       ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
       ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
       ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
       ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
       ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
       ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
       ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
       ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
       ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
       ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗
       ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗ ptsToU64 (sp + 0x1e8#64) .full (v 61)) ⊢
      |==>
      (ptsToU64 (slotAddrAlias sp) .full valOut ∗
       ptsTo bufB .discarded (opaquePayloadA rb.x0) ∗
       ptsToUninit (sp + 0x080#64) 8 ∗
       ptsTo (bufA + 64#64) .full (List.replicate 128 0#8) ∗
       CodeAtomLoaded alphaCodeAtomB pl ∗
       regsOwn rb) := by
  exact ⟨_, by sep_frame⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 512 in
theorem test_64_atom_sep_rw_low_recdepth
    (sp : BitVec 64) (v : Nat → BitVec 64)
    (P Q : SepProp) (hPQ : ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗ P = Q) :
    (P ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗
     ptsToU64 (sp + 0x1e0#64) .full (v 60) ∗ ptsToU64 (sp + 0x1e8#64) .full (v 61) ∗
     ptsToU64 (sp + 0x1f0#64) .full (v 62) ∗ ptsToU64 (sp + 0x1f8#64) .full (v 63)) ⊢ Q := by
  sep_rw [hPQ]
  sep_frame

set_option maxHeartbeats 80000 in
set_option maxRecDepth 1024 in
/-- error: sep_perm: could not derive RHS from LHS: -/
#guard_msgs (substring := true) in
theorem neg_66_atom_sep_perm_fast_reject_mismatch
    (sp bufA bufB : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) :
    (regsOwn rb ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59)) ⊢
    (ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗ ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗
     ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗ ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗
     ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗ ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗
     ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗ ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗
     ptsToU64 (sp + 0x198#64) .full (v 51) ∗ ptsToU64 (sp + 0x190#64) .full (v 50) ∗
     ptsToU64 (sp + 0x188#64) .full (v 49) ∗ ptsToU64 (sp + 0x180#64) .full (v 48) ∗
     ptsToU64 (sp + 0x178#64) .full (v 47) ∗ ptsToU64 (sp + 0x170#64) .full (v 46) ∗
     ptsToU64 (sp + 0x168#64) .full (v 45) ∗ ptsToU64 (sp + 0x160#64) .full (v 44) ∗
     ptsToU64 (sp + 0x158#64) .full (v 43) ∗ ptsToU64 (sp + 0x150#64) .full (v 42) ∗
     ptsToU64 (sp + 0x148#64) .full (v 41) ∗ ptsToU64 (sp + 0x140#64) .full (v 40) ∗
     ptsToU64 (sp + 0x138#64) .full (v 39) ∗ ptsToU64 (sp + 0x130#64) .full (v 38) ∗
     ptsToU64 (sp + 0x128#64) .full (v 37) ∗ ptsToU64 (sp + 0x120#64) .full (v 36) ∗
     ptsToU64 (sp + 0x118#64) .full (v 35) ∗ ptsToU64 (sp + 0x110#64) .full (v 34) ∗
     ptsToU64 (sp + 0x108#64) .full (v 33) ∗ ptsToU64 (sp + 0x100#64) .full (v 32) ∗
     ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗ ptsToU64 (sp + 0x998#64) .full (v 30) ∗
     ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗ ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗
     ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗ ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗
     ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗ ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗
     ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗ ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗
     ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗ ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗
     ptsToU64 (sp + 0x098#64) .full (v 19) ∗ ptsToU64 (sp + 0x090#64) .full (v 18) ∗
     ptsToU64 (sp + 0x088#64) .full (v 17) ∗ ptsToU64 (sp + 0x080#64) .full (v 16) ∗
     ptsToU64 (sp + 0x078#64) .full (v 15) ∗ ptsToU64 (sp + 0x070#64) .full (v 14) ∗
     ptsToU64 (sp + 0x068#64) .full (v 13) ∗ ptsToU64 (sp + 0x060#64) .full (v 12) ∗
     ptsToU64 (sp + 0x058#64) .full (v 11) ∗ ptsToU64 (sp + 0x050#64) .full (v 10) ∗
     ptsToU64 (sp + 0x048#64) .full (v 9) ∗ ptsToU64 (sp + 0x040#64) .full (v 8) ∗
     ptsToU64 (sp + 0x038#64) .full (v 7) ∗ ptsToU64 (sp + 0x030#64) .full (v 6) ∗
     ptsToU64 (sp + 0x028#64) .full (v 5) ∗ ptsToU64 (sp + 0x020#64) .full (v 4) ∗
     ptsToU64 (sp + 0x018#64) .full (v 3) ∗ ptsToU64 (sp + 0x010#64) .full (v 2) ∗
     ptsToU64 (sp + 0x008#64) .full (v 1) ∗ ptsToU64 (sp + 0x000#64) .full (v 0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     regsOwn rb) := by
  sep_perm

set_option maxHeartbeats 80000 in
set_option maxRecDepth 1024 in
/--
error: unsolved goals
sp bufA bufB : BitVec 64
pl : LinkPlacement
rb : MachineRegs
v : Nat → BitVec 64
⊢ CodeAtomLoaded alphaCodeAtomA pl ∗ CodeAtomLoaded alphaCodeAtomB pl ∗ ptsToU64 (sp + 240#64) Dfrac.full (v 30) ⊢
    ptsToU64 (sp + 2456#64) Dfrac.full (v 30)
-/
#guard_msgs in
theorem neg_66_atom_sep_frame_fast_reject_offset_mismatch
    (sp bufA bufB : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) :
    (regsOwn rb ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59)) ⊢
    (ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗ ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗
     ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗ ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗
     ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗ ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗
     ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗ ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗
     ptsToU64 (sp + 0x198#64) .full (v 51) ∗ ptsToU64 (sp + 0x190#64) .full (v 50) ∗
     ptsToU64 (sp + 0x188#64) .full (v 49) ∗ ptsToU64 (sp + 0x180#64) .full (v 48) ∗
     ptsToU64 (sp + 0x178#64) .full (v 47) ∗ ptsToU64 (sp + 0x170#64) .full (v 46) ∗
     ptsToU64 (sp + 0x168#64) .full (v 45) ∗ ptsToU64 (sp + 0x160#64) .full (v 44) ∗
     ptsToU64 (sp + 0x158#64) .full (v 43) ∗ ptsToU64 (sp + 0x150#64) .full (v 42) ∗
     ptsToU64 (sp + 0x148#64) .full (v 41) ∗ ptsToU64 (sp + 0x140#64) .full (v 40) ∗
     ptsToU64 (sp + 0x138#64) .full (v 39) ∗ ptsToU64 (sp + 0x130#64) .full (v 38) ∗
     ptsToU64 (sp + 0x128#64) .full (v 37) ∗ ptsToU64 (sp + 0x120#64) .full (v 36) ∗
     ptsToU64 (sp + 0x118#64) .full (v 35) ∗ ptsToU64 (sp + 0x110#64) .full (v 34) ∗
     ptsToU64 (sp + 0x108#64) .full (v 33) ∗ ptsToU64 (sp + 0x100#64) .full (v 32) ∗
     ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗ ptsToU64 (sp + 0x998#64) .full (v 30) ∗
     ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗ ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗
     ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗ ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗
     ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗ ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗
     ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗ ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗
     ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗ ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗
     ptsToU64 (sp + 0x098#64) .full (v 19) ∗ ptsToU64 (sp + 0x090#64) .full (v 18) ∗
     ptsToU64 (sp + 0x088#64) .full (v 17) ∗ ptsToU64 (sp + 0x080#64) .full (v 16) ∗
     ptsToU64 (sp + 0x078#64) .full (v 15) ∗ ptsToU64 (sp + 0x070#64) .full (v 14) ∗
     ptsToU64 (sp + 0x068#64) .full (v 13) ∗ ptsToU64 (sp + 0x060#64) .full (v 12) ∗
     ptsToU64 (sp + 0x058#64) .full (v 11) ∗ ptsToU64 (sp + 0x050#64) .full (v 10) ∗
     ptsToU64 (sp + 0x048#64) .full (v 9) ∗ ptsToU64 (sp + 0x040#64) .full (v 8) ∗
     ptsToU64 (sp + 0x038#64) .full (v 7) ∗ ptsToU64 (sp + 0x030#64) .full (v 6) ∗
     ptsToU64 (sp + 0x028#64) .full (v 5) ∗ ptsToU64 (sp + 0x020#64) .full (v 4) ∗
     ptsToU64 (sp + 0x018#64) .full (v 3) ∗ ptsToU64 (sp + 0x010#64) .full (v 2) ∗
     ptsToU64 (sp + 0x008#64) .full (v 1) ∗ ptsToU64 (sp + 0x000#64) .full (v 0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     regsOwn rb) := by
  sep_frame

set_option maxHeartbeats 80000 in
set_option maxRecDepth 1024 in
/--
error: unsolved goals
sp bufA bufB : BitVec 64
pl : LinkPlacement
rb : MachineRegs
v : Nat → BitVec 64
⊢ CodeAtomLoaded alphaCodeAtomA pl ∗ CodeAtomLoaded alphaCodeAtomB pl ∗ ptsTo bufB Dfrac.full (opaquePayloadA rb.x0) ⊢
    ptsTo bufB Dfrac.full (opaquePayloadB rb.x0)
-/
#guard_msgs in
theorem neg_66_atom_sep_frame_fast_reject_payload_mismatch
    (sp bufA bufB : BitVec 64) (pl : LinkPlacement) (rb : MachineRegs)
    (v : Nat → BitVec 64) :
    (regsOwn rb ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     ptsTo bufB .full (opaquePayloadA rb.x0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsToU64 (sp + 0x000#64) .full (v 0) ∗ ptsToU64 (sp + 0x008#64) .full (v 1) ∗
     ptsToU64 (sp + 0x010#64) .full (v 2) ∗ ptsToU64 (sp + 0x018#64) .full (v 3) ∗
     ptsToU64 (sp + 0x020#64) .full (v 4) ∗ ptsToU64 (sp + 0x028#64) .full (v 5) ∗
     ptsToU64 (sp + 0x030#64) .full (v 6) ∗ ptsToU64 (sp + 0x038#64) .full (v 7) ∗
     ptsToU64 (sp + 0x040#64) .full (v 8) ∗ ptsToU64 (sp + 0x048#64) .full (v 9) ∗
     ptsToU64 (sp + 0x050#64) .full (v 10) ∗ ptsToU64 (sp + 0x058#64) .full (v 11) ∗
     ptsToU64 (sp + 0x060#64) .full (v 12) ∗ ptsToU64 (sp + 0x068#64) .full (v 13) ∗
     ptsToU64 (sp + 0x070#64) .full (v 14) ∗ ptsToU64 (sp + 0x078#64) .full (v 15) ∗
     ptsToU64 (sp + 0x080#64) .full (v 16) ∗ ptsToU64 (sp + 0x088#64) .full (v 17) ∗
     ptsToU64 (sp + 0x090#64) .full (v 18) ∗ ptsToU64 (sp + 0x098#64) .full (v 19) ∗
     ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗ ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗
     ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗ ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗
     ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗ ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗
     ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗ ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗
     ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗ ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗
     ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗ ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗
     ptsToU64 (sp + 0x100#64) .full (v 32) ∗ ptsToU64 (sp + 0x108#64) .full (v 33) ∗
     ptsToU64 (sp + 0x110#64) .full (v 34) ∗ ptsToU64 (sp + 0x118#64) .full (v 35) ∗
     ptsToU64 (sp + 0x120#64) .full (v 36) ∗ ptsToU64 (sp + 0x128#64) .full (v 37) ∗
     ptsToU64 (sp + 0x130#64) .full (v 38) ∗ ptsToU64 (sp + 0x138#64) .full (v 39) ∗
     ptsToU64 (sp + 0x140#64) .full (v 40) ∗ ptsToU64 (sp + 0x148#64) .full (v 41) ∗
     ptsToU64 (sp + 0x150#64) .full (v 42) ∗ ptsToU64 (sp + 0x158#64) .full (v 43) ∗
     ptsToU64 (sp + 0x160#64) .full (v 44) ∗ ptsToU64 (sp + 0x168#64) .full (v 45) ∗
     ptsToU64 (sp + 0x170#64) .full (v 46) ∗ ptsToU64 (sp + 0x178#64) .full (v 47) ∗
     ptsToU64 (sp + 0x180#64) .full (v 48) ∗ ptsToU64 (sp + 0x188#64) .full (v 49) ∗
     ptsToU64 (sp + 0x190#64) .full (v 50) ∗ ptsToU64 (sp + 0x198#64) .full (v 51) ∗
     ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗ ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗
     ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗ ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗
     ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗ ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗
     ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗ ptsToU64 (sp + 0x1d8#64) .full (v 59)) ⊢
    (ptsToU64 (sp + 0x1d8#64) .full (v 59) ∗ ptsToU64 (sp + 0x1d0#64) .full (v 58) ∗
     ptsToU64 (sp + 0x1c8#64) .full (v 57) ∗ ptsToU64 (sp + 0x1c0#64) .full (v 56) ∗
     ptsToU64 (sp + 0x1b8#64) .full (v 55) ∗ ptsToU64 (sp + 0x1b0#64) .full (v 54) ∗
     ptsToU64 (sp + 0x1a8#64) .full (v 53) ∗ ptsToU64 (sp + 0x1a0#64) .full (v 52) ∗
     ptsToU64 (sp + 0x198#64) .full (v 51) ∗ ptsToU64 (sp + 0x190#64) .full (v 50) ∗
     ptsToU64 (sp + 0x188#64) .full (v 49) ∗ ptsToU64 (sp + 0x180#64) .full (v 48) ∗
     ptsToU64 (sp + 0x178#64) .full (v 47) ∗ ptsToU64 (sp + 0x170#64) .full (v 46) ∗
     ptsToU64 (sp + 0x168#64) .full (v 45) ∗ ptsToU64 (sp + 0x160#64) .full (v 44) ∗
     ptsToU64 (sp + 0x158#64) .full (v 43) ∗ ptsToU64 (sp + 0x150#64) .full (v 42) ∗
     ptsToU64 (sp + 0x148#64) .full (v 41) ∗ ptsToU64 (sp + 0x140#64) .full (v 40) ∗
     ptsToU64 (sp + 0x138#64) .full (v 39) ∗ ptsToU64 (sp + 0x130#64) .full (v 38) ∗
     ptsToU64 (sp + 0x128#64) .full (v 37) ∗ ptsToU64 (sp + 0x120#64) .full (v 36) ∗
     ptsToU64 (sp + 0x118#64) .full (v 35) ∗ ptsToU64 (sp + 0x110#64) .full (v 34) ∗
     ptsToU64 (sp + 0x108#64) .full (v 33) ∗ ptsToU64 (sp + 0x100#64) .full (v 32) ∗
     ptsToU64 (sp + 0x0f8#64) .full (v 31) ∗ ptsToU64 (sp + 0x0f0#64) .full (v 30) ∗
     ptsToU64 (sp + 0x0e8#64) .full (v 29) ∗ ptsToU64 (sp + 0x0e0#64) .full (v 28) ∗
     ptsToU64 (sp + 0x0d8#64) .full (v 27) ∗ ptsToU64 (sp + 0x0d0#64) .full (v 26) ∗
     ptsToU64 (sp + 0x0c8#64) .full (v 25) ∗ ptsToU64 (sp + 0x0c0#64) .full (v 24) ∗
     ptsToU64 (sp + 0x0b8#64) .full (v 23) ∗ ptsToU64 (sp + 0x0b0#64) .full (v 22) ∗
     ptsToU64 (sp + 0x0a8#64) .full (v 21) ∗ ptsToU64 (sp + 0x0a0#64) .full (v 20) ∗
     ptsToU64 (sp + 0x098#64) .full (v 19) ∗ ptsToU64 (sp + 0x090#64) .full (v 18) ∗
     ptsToU64 (sp + 0x088#64) .full (v 17) ∗ ptsToU64 (sp + 0x080#64) .full (v 16) ∗
     ptsToU64 (sp + 0x078#64) .full (v 15) ∗ ptsToU64 (sp + 0x070#64) .full (v 14) ∗
     ptsToU64 (sp + 0x068#64) .full (v 13) ∗ ptsToU64 (sp + 0x060#64) .full (v 12) ∗
     ptsToU64 (sp + 0x058#64) .full (v 11) ∗ ptsToU64 (sp + 0x050#64) .full (v 10) ∗
     ptsToU64 (sp + 0x048#64) .full (v 9) ∗ ptsToU64 (sp + 0x040#64) .full (v 8) ∗
     ptsToU64 (sp + 0x038#64) .full (v 7) ∗ ptsToU64 (sp + 0x030#64) .full (v 6) ∗
     ptsToU64 (sp + 0x028#64) .full (v 5) ∗ ptsToU64 (sp + 0x020#64) .full (v 4) ∗
     ptsToU64 (sp + 0x018#64) .full (v 3) ∗ ptsToU64 (sp + 0x010#64) .full (v 2) ∗
     ptsToU64 (sp + 0x008#64) .full (v 1) ∗ ptsToU64 (sp + 0x000#64) .full (v 0) ∗
     widgetSlotPred (sp + 0x400#64) 1 rb.x1 ∗
     ptsTo bufB .full (opaquePayloadB rb.x0) ∗
     ptsTo bufA .full (List.replicate 4096 0#8) ∗
     CodeAtomLoaded alphaCodeAtomB pl ∗
     CodeAtomLoaded alphaCodeAtomA pl ∗
     regsOwn rb) := by
  sep_frame

def opaqueFuelToken (n : Nat) : SepProp :=
  ⌜n < 1000000⌝

def opaqueByteStream (xs : List (BitVec 64)) : List (BitVec 8) :=
  xs.flatMap Arm64.leBytes64

set_option maxHeartbeats 80000 in
set_option maxRecDepth 1024 in
theorem test_open_defeq_struct_eta_nat_and_drop_zero
    (rb : MachineRegs) (addr : BitVec 64) (sNeed k : Nat) (xs : List (BitVec 64)) :
    (regsOwn
       { rb with
         x2 := 0#64
         simd :=
           { v0 := rb.simd.v0, v1 := rb.simd.v1, v2 := rb.simd.v2, v3 := rb.simd.v3
             v4 := rb.simd.v4, v5 := rb.simd.v5, v6 := rb.simd.v6, v7 := rb.simd.v7
             v8 := rb.simd.v8, v9 := rb.simd.v9, v10 := rb.simd.v10, v11 := rb.simd.v11
             v12 := rb.simd.v12, v13 := rb.simd.v13, v14 := rb.simd.v14, v15 := rb.simd.v15
             v16 := rb.simd.v16, v17 := rb.simd.v17, v18 := rb.simd.v18, v19 := rb.simd.v19
             v20 := rb.simd.v20, v21 := rb.simd.v21, v22 := rb.simd.v22, v23 := rb.simd.v23
             v24 := rb.simd.v24, v25 := rb.simd.v25, v26 := rb.simd.v26, v27 := rb.simd.v27
             v28 := rb.simd.v28, v29 := rb.simd.v29, v30 := rb.simd.v30, v31 := rb.simd.v31 } } ∗
     StackBelow (rb.sp - 32#64) (32 + Nat.max 16 sNeed - 32) ∗
     ptsTo addr .full (opaqueByteStream (List.drop 0 xs)) ∗
     opaqueFuelToken (k + 1 - 1)) =
    (opaqueFuelToken k ∗
     ptsTo addr .full (opaqueByteStream xs) ∗
     StackBelow ({ rb with sp := rb.sp - 32#64 }.sp) (32 + max 16 sNeed - 32) ∗
     regsOwn { rb with x2 := if (0#64 != 0#64) = true then rb.sp - 112#64 + 80#64 else 0#64 }) := by
  sep_perm

structure AlphaProjWrap where
  tag : Nat
  items : List (BitVec 64)

def bumpAlphaTag (w : AlphaProjWrap) : AlphaProjWrap :=
  { w with tag := w.tag + 1 }

def alphaWrapPred (xs : List (BitVec 64)) : SepProp :=
  ⌜xs.length ≤ 1024⌝

set_option maxHeartbeats 80000 in
set_option maxRecDepth 1024 in
theorem test_pass_b_cross_atom_mvar_and_proj
    (rb : MachineRegs) (w : AlphaProjWrap) (sNeed : Nat) :
    let w' := bumpAlphaTag w
    ∃ (rbOut : MachineRegs) (wOut : AlphaProjWrap),
      (regsOwn { rb with sp := rb.sp - 32#64 } ∗
       StackBelow (rb.sp - 32#64) (32 + Nat.max 16 sNeed - 32) ∗
       alphaWrapPred w.items ∗
       alphaWrapPred w.items) ⊢
      (StackBelow rbOut.sp (32 + max 16 sNeed - 32) ∗
       alphaWrapPred wOut.items ∗
       alphaWrapPred w'.items ∗
       regsOwn rbOut) := by
  intro w'
  exact ⟨_, _, by sep_cancel⟩

structure AlphaSlotDesc where
  baseAddr : BitVec 64
  stride : Nat
  payload : List (BitVec 8)

def alphaDescPred (f : AlphaSlotDesc → SepProp) (xs : List AlphaSlotDesc) : SepProp :=
  xs.foldr (fun d acc => f d ∗ acc) emp

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_ldecl_getelem_no_zetadelta_blowup
    (table : List AlphaSlotDesc) (idx : Nat) (hIdx : idx < table.length)
    (otherList : List AlphaSlotDesc) (slotFnA slotFnB : AlphaSlotDesc → SepProp) :
    let cur := table[idx]'hIdx
    (alphaDescPred slotFnB otherList ∗
     ptsToUninit cur.baseAddr 8 ∗
     ptsToUninit (cur.baseAddr + 8#64) 16 ∗
     alphaDescPred slotFnA [cur]) ⊢
    (alphaDescPred slotFnA [cur] ∗
     ptsToUninit (cur.baseAddr + 8#64) 16 ∗
     ptsToUninit cur.baseAddr 8 ∗
     alphaDescPred slotFnB otherList) := by
  intro cur
  sep_frame

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_fvar_pred_let_atom_and_ite_sep
    (block : BitVec 64 → Nat → SepProp) (ptr nextPtr : BitVec 64) (bs : List (BitVec 8)) :
    let chunk := bs.take 32
    let extra := ptsToU64 (ptr + 64#64) .full nextPtr
    (block ptr chunk.length ∗
     (if nextPtr == 0#64 then ptsToUninit (ptr + 8#64) 8 else ptsToU64 (ptr + 8#64) .full nextPtr) ∗
     extra) =
    (ptsToU64 (ptr + 64#64) .full nextPtr ∗
     (if nextPtr == 0#64 then ptsToUninit (ptr + 8#64) 8 else ptsTo (ptr + 8#64) .full (Arm64.leBytes64 nextPtr)) ∗
     block ptr (bs.take 32).length) := by
  intro chunk extra
  sep_perm

structure AlphaCustomRecord where
  transientTag : BitVec 8
  slotVal : BitVec 64
  auxVal : BitVec 64

def widgetRecordSep (addr : BitVec 64) (recVal : AlphaCustomRecord) : SepProp :=
  ptsTo addr .full [recVal.transientTag] ∗
  ptsToU64 (addr + 8#64) .full recVal.slotVal ∗
  ptsToU64 (addr + 16#64) .full recVal.auxVal

def widgetPartialRecordSep (addr : BitVec 64) (recVal : AlphaCustomRecord) : SepProp :=
  ptsToU64 (addr + 8#64) .full recVal.slotVal ∗
  ptsToU64 (addr + 16#64) .full recVal.auxVal

def alphaRecCount : Nat → Nat
  | 0 => 1
  | n + 1 => alphaRecCount n + 2

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_bucket_fallback_lebytes_len_and_closed_reg_ops
    (rb : MachineRegs) (sp a : BitVec 64) (xs : List (BitVec 8)) :
    ∃ (outTag : Nat) (outSeed : BitVec 64),
      (ptsToUninit (sp + 24#64) (Arm64.leBytes64 a).length ∗
       widgetSlotPred (sp + 32#64) (([] : List (BitVec 8)).length + 1) (alphaRecCount 0 |> BitVec.ofNat 64) ∗
       regsOwn
         { rb with
           x0 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 7#64))
           x1 := BitVec.ofNat 64 (Nat.shiftLeft 1 18 - 1)
           pstate := subPState
             (BitVec.truncate 32 (MachineRegs.readGpr { rb with x8 := 42#64 } 8#5)) 0#32 } ∗
       ptsTo (sp + 64#64) .full xs) ⊢
      (ptsToUninit (sp + 24#64) 8 ∗
       widgetSlotPred (sp + 32#64) outTag outSeed ∗
       regsOwn
         { rb with
           x0 := 7#64
           x1 := 262143#64
           pstate := subPState 42#32 0#32 }) := by
  exact ⟨_, _, by sep_frame⟩

set_option maxHeartbeats 50000 in
set_option maxRecDepth 512 in
theorem test_custom_struct_eta_and_partial_record_sep
    (addr : BitVec 64) (recVal : AlphaCustomRecord) :
    (widgetRecordSep addr
       { transientTag := recVal.transientTag, slotVal := recVal.slotVal, auxVal := recVal.auxVal } ∗
     widgetPartialRecordSep (addr + 64#64)
       { transientTag := 99#8, slotVal := recVal.slotVal, auxVal := recVal.auxVal }) =
    (widgetPartialRecordSep (addr + 64#64) recVal ∗
     widgetRecordSep addr recVal) := by
  sep_perm

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_tactic_nondep_let_addr_and_struct_proj
    (rb : MachineRegs) (val : BitVec 64) (sNeed : Nat) :
    (ptsToU64 (rb.sp - 80#64 + 72#64) .full val ∗
     StackBelow (rb.sp - 80#64) sNeed) ⊢
    (ptsToU64 (rb.sp - 8#64) .full val ∗
     StackBelow (rb.sp - 80#64) sNeed) := by
  let selfPtr := rb.sp - 80#64 + 72#64
  let rbCur := { rb with sp := rb.sp - 80#64 }
  change (ptsToU64 selfPtr .full val ∗ StackBelow rbCur.sp sNeed) ⊢
    (ptsToU64 (rb.sp - 8#64) .full val ∗ StackBelow (rb.sp - 80#64) sNeed)
  sep_frame

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_ctor_proj_fvar_head_sep_frame
    (ctx : SepProp) (stackNeed stackProvided : Nat)
    (pre : MachineRegs → SepProp) (post : MachineRegs → MachineRegs → SepProp)
    (rb : MachineRegs) :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackProvided ∗ pre rb) ⊢
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp stackProvided ∗
      ({ stackNeed := stackNeed, pre := pre, post := post } : AbiSpec).pre rb) := by
  sep_frame

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_ctor_proj_fvar_head_lhs_and_let_sep_frame
    (stackNeed : Nat) (pre : MachineRegs → SepProp) (post : MachineRegs → MachineRegs → SepProp)
    (rb : MachineRegs) :
    let spec : AbiSpec := { stackNeed := stackNeed, pre := pre, post := post }
    (({ stackNeed := stackNeed, pre := pre, post := post } : AbiSpec).pre rb ∗ regsOwn rb) ⊢
    (regsOwn rb ∗ spec.pre rb) := by
  intro spec
  sep_frame

def alphaClosedLargeBlobA : List (BitVec 8) :=
  (List.range 32768).map (fun i => BitVec.ofNat 8 i)

def alphaClosedLargeBlobB : List (BitVec 8) :=
  (List.range 32768).map (fun i => BitVec.ofNat 8 (i + 1))

def alphaOpenLargeBlobA (seed : BitVec 64) : List (BitVec 8) :=
  (List.range 32768).map (fun i => BitVec.truncate 8 seed + BitVec.ofNat 8 i)

def alphaOpenLargeBlobB (seed : BitVec 64) : List (BitVec 8) :=
  (List.range 32768).map (fun i => BitVec.truncate 8 seed + BitVec.ofNat 8 (i + 3))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
theorem neg_same_addr_distinct_global_def_bytelists_sep_frame
    (bufA bufB : BitVec 64) (rb : MachineRegs) :
    (regsOwn rb ∗
     ptsTo bufA .full alphaClosedLargeBlobA ∗
     ptsTo bufB .full (alphaOpenLargeBlobA rb.x0)) ⊢
    (regsOwn rb ∗
     ptsTo bufA .full alphaClosedLargeBlobB ∗
     ptsTo bufB .full (alphaOpenLargeBlobB rb.x0)) := by
  sep_frame

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
/-- error: sep_perm: could not derive RHS from LHS: -/
#guard_msgs (substring := true) in
theorem neg_same_addr_distinct_global_def_bytelists_sep_perm
    (bufA bufB : BitVec 64) (rb : MachineRegs) :
    (regsOwn rb ∗
     ptsTo bufA .full alphaClosedLargeBlobA ∗
     ptsTo bufB .full (alphaOpenLargeBlobA rb.x0)) ⊢
    (regsOwn rb ∗
     ptsTo bufA .full alphaClosedLargeBlobB ∗
     ptsTo bufB .full (alphaOpenLargeBlobB rb.x0)) := by
  sep_perm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
theorem test_same_addr_large_global_def_carve_no_timeout
    (buf : BitVec 64) (rb : MachineRegs) :
    (regsOwn rb ∗
     ptsTo buf .full ([0x11#8, 0x22#8, 0x33#8, 0x44#8] ++ alphaOpenLargeBlobA rb.x0)) ⊢
    (regsOwn rb ∗
     ptsTo buf .full [0x11#8, 0x22#8, 0x33#8, 0x44#8]) := by
  sep_frame

structure AlphaWideState where
  f0 : Nat → Nat
  f1 : Nat → Nat
  f2 : Nat
  f3 : Nat
  f4 : Int
  f5 : Int
  f6 : BitVec 64
  f7 : BitVec 64

def mkAlphaInitState (xs : List (BitVec 16)) (a b : Int) (p : BitVec 64) : AlphaWideState :=
  { f0 := fun i => (xs.getD i 0#16).toNat, f1 := fun _ => 0,
    f2 := 0, f3 := 573, f4 := a, f5 := b, f6 := p, f7 := 0#64 }

def stepAlphaState (s : AlphaWideState) : AlphaWideState :=
  { s with f2 := s.f2 + 1, f3 := s.f3 - 1, f6 := s.f6 + 8#64 }

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_nested_struct_let_pure_hyp_no_eta_blowup
    (pred : AlphaWideState → Nat → Prop)
    (xs : List (BitVec 16)) (a b : Int) (p : BitVec 64)
    (hp : pred (stepAlphaState (stepAlphaState (mkAlphaInitState xs a b p)))
            (mkAlphaInitState xs a b p).f3) :
    let s0 := mkAlphaInitState xs a b p
    let s1 := stepAlphaState (stepAlphaState s0)
    ptsToU64 p .full 1#64 ⊢ ⌜pred s1 s0.f3⌝ ∗ ptsToU64 p .full 1#64 := by
  intro s0 s1
  sep_cancel

def alphaRecBlobA : Nat → BitVec 8 → List (BitVec 8)
  | 0, _ => []
  | n + 1, b => (b + BitVec.ofNat 8 n) :: alphaRecBlobA n b

def alphaRecBlobB : Nat → BitVec 8 → List (BitVec 8)
  | 0, _ => []
  | n + 1, b => (b ^^^ BitVec.ofNat 8 n) :: alphaRecBlobB n b

set_option maxHeartbeats 200000 in
set_option maxRecDepth 1024 in
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
theorem neg_same_addr_recursive_closed_def_bytelists_capped
    (buf : BitVec 64) (v32 : BitVec 32) :
    (ptsToU32 (buf + 64#64) .full (BitVec.setWidth 32 v32) ∗
     ptsTo buf .full (alphaRecBlobA 16384 5#8)) ⊢
    (ptsToU32 (buf + 64#64) .full v32 ∗
     ptsTo buf .full (alphaRecBlobB 16384 7#8)) := by
  sep_frame

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_ptstou32_setwidth_congr_sep_perm
    (buf : BitVec 64) (v32 : BitVec 32) :
    ptsToU32 buf .full (BitVec.setWidth 32 v32) = ptsToU32 buf .full v32 := by
  sep_perm

def loopAlphaState : Nat → AlphaWideState → AlphaWideState
  | 0, s => s
  | k + 1, s => loopAlphaState k (stepAlphaState s)

def wrapAlphaPre (n : Nat) (s : AlphaWideState) : AlphaWideState :=
  let t := loopAlphaState n (stepAlphaState s)
  { t with f3 := t.f3 - 1, f1 := fun idx => if idx == t.f3 - 1 then t.f1 1 else t.f1 idx }

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_applied_struct_fn_field_let_chain_sep_cancel
    (pred : Nat → (Nat → Nat) → AlphaWideState → Prop)
    (xs : List (BitVec 16)) (a b : Int) (ptr : BitVec 64) (n : Nat)
    (hp :
      n ≤ 573 ∧
      pred ((stepAlphaState (mkAlphaInitState xs a b ptr)).f0 1)
        (stepAlphaState (mkAlphaInitState xs a b ptr)).f0
        (wrapAlphaPre n (mkAlphaInitState xs a b ptr)) ∧
      (∀ idx, (wrapAlphaPre n (mkAlphaInitState xs a b ptr)).f3 ≤ idx → idx < 573 →
        (wrapAlphaPre n (mkAlphaInitState xs a b ptr)).f1 idx < 65536 ∧
        (wrapAlphaPre n (mkAlphaInitState xs a b ptr)).f0 idx < 65536)) :
    let s0 := mkAlphaInitState xs a b ptr
    let t1 := stepAlphaState s0
    let S := wrapAlphaPre n s0
    ptsToU64 ptr .full 1#64 ⊢
      ⌜n ≤ 573 ∧
        pred (t1.f0 1) t1.f0 S ∧
        (∀ idx, S.f3 ≤ idx → idx < 573 → S.f1 idx < 65536 ∧ S.f0 idx < 65536)⌝ ∗
      ptsToU64 ptr .full 1#64 := by
  intro s0 t1 S
  sep_cancel

structure AlphaBudget6 where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  a5 : Nat

def AlphaBudget6.record (b : AlphaBudget6) (k : Nat) : AlphaBudget6 :=
  { b with a0 := b.a0 + k }

structure AlphaPoolOps (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : ObjLink.LinkPlacement) where
  Ctx : SepProp
  Pool : AlphaBudget6 → SepProp

structure AlphaCmd where
  op : BitVec 8
  args : List (List (BitVec 8))

set_option maxHeartbeats 50000 in
set_option maxRecDepth 1024 in
theorem test_proj_fn_vs_raw_proj_closed_ite_sep_cancel
    (onExit : Arm64.Process.ProcessOutcome → Prop) (pl : ObjLink.LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (pool : AlphaPoolOps onExit pl) (b : AlphaBudget6) (op : BitVec 8) :
    let c0 : AlphaCmd := { op := op, args := [] }
    (ctx ∗ pool.Pool b) ⊢
      (⌜if 0 < 0 then False else True⌝ ∗
        pool.Pool (if 1 ≤ c0.args.length then b.record (16 * c0.args.length) else b)) := by
  intro c0
  dsimp only [c0]
  simp only [Nat.lt_irrefl, ↓reduceIte, pure_true]
  sep_cancel

/-! ## Side-Obligation Pruning, Non-Arithmetic Bundles, & Byte-List Guard Tests -/

def WidgetBundleInv (rb : MachineRegs) (k : Nat) (tag : BitVec 64) : Prop :=
  rb.x0 = tag ∧ k < 1024

set_option maxHeartbeats 60000 in
/-- Regression/stress test: `sep_frame` with a 13-conjunct non-arithmetic pure obligation
    (register equalities + opaque user predicate) inside a crowded 40-hypothesis local context
    must skip `omega`, avoid partially mutating the goal, and stay well under 60k heartbeats. -/
theorem test_sep_frame_large_non_arith_conj_crowded_ctx
    (rb : MachineRegs) (sp0 tag : BitVec 64) (p0 p1 p2 : BitVec 64) (k : Nat)
    (bs0 bs1 bs2 bs3 bs4 bs5 : List (BitVec 8))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64)
    (_h0 : n0 < 100) (_h1 : n1 ≤ n0 + 8) (_h2 : n2 < n1 + 16) (_h3 : n3 ≤ n2 + 32)
    (_h4 : n4 < n3 + 64) (_h5 : n5 ≤ n4 + 128) (_h6 : n6 < n5 + 256) (_h7 : n7 ≤ n6 + 512)
    (_h8 : n8 < n7 + 1) (_h9 : n9 ≤ n8 + 2) (_h10 : n10 < n9 + 3) (_h11 : n11 ≤ n10 + 4)
    (_h12 : n12 < n11 + 5) (_h13 : n13 ≤ n12 + 6) (_h14 : n14 < n13 + 7) (_h15 : n15 ≤ n14 + 8)
    (_hb0 : bs0.length = 64) (_hb1 : bs1.length = 64) (_hb2 : bs2.length = 64)
    (_hb3 : bs3.length = 64) (_hb4 : bs4.length = 64) (_hb5 : bs5.length = 64)
    (_hv0 : v0 + 8#64 = v1) (_hv1 : v1 + 8#64 = v2) (_hv2 : v2 + 8#64 = v3)
    (_hv3 : v3 + 8#64 = v4) (_hv4 : v4 + 8#64 = v5) (_hv5 : v5 + 8#64 = v6)
    (_hv6 : v6 + 8#64 = v7)
    (hsp : rb.sp = sp0) (hx19 : rb.x19 = v0) (hx20 : rb.x20 = v1) (hx21 : rb.x21 = v2)
    (hx22 : rb.x22 = v3) (hx23 : rb.x23 = v4) (hx24 : rb.x24 = v5) (hx25 : rb.x25 = v6)
    (hx26 : rb.x26 = v7) (hx27 : rb.x27 = p0) (hx28 : rb.x28 = p1) (hx29 : rb.x29 = p2)
    (hinv : WidgetBundleInv rb k tag) :
    (ptsTo p0 .full bs0 ∗ ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2) ⊢
      (ptsTo p2 .full bs2 ∗ ptsTo p0 .full bs0 ∗ ptsTo p1 .full bs1 ∗
       ⌜rb.sp = sp0 ∧ rb.x19 = v0 ∧ rb.x20 = v1 ∧ rb.x21 = v2 ∧
        rb.x22 = v3 ∧ rb.x23 = v4 ∧ rb.x24 = v5 ∧ rb.x25 = v6 ∧
        rb.x26 = v7 ∧ rb.x27 = p0 ∧ rb.x28 = p1 ∧ rb.x29 = p2 ∧
        WidgetBundleInv rb k tag⌝) := by
  sep_frame
  exact ⟨hsp, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hinv⟩

set_option maxHeartbeats 50000 in
/-- Regression/stress test: context-pruned `tryOmegaMeta` closes an arithmetic side goal
    inside a crowded 40-hypothesis context with a 1-hop chain well under 50k heartbeats. -/
theorem test_sep_frame_pruned_omega_crowded_ctx
    (p0 p1 : BitVec 64) (bs0 bs1 bs2 bs3 : List (BitVec 8))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 n12 n13 n14 n15 : Nat)
    (cap need mid : Nat)
    (_h0 : n0 < 100) (_h1 : n1 ≤ n0 + 8) (_h2 : n2 < n1 + 16) (_h3 : n3 ≤ n2 + 32)
    (_h4 : n4 < n3 + 64) (_h5 : n5 ≤ n4 + 128) (_h6 : n6 < n5 + 256) (_h7 : n7 ≤ n6 + 512)
    (_h8 : n8 < n7 + 1) (_h9 : n9 ≤ n8 + 2) (_h10 : n10 < n9 + 3) (_h11 : n11 ≤ n10 + 4)
    (_h12 : n12 < n11 + 5) (_h13 : n13 ≤ n12 + 6) (_h14 : n14 < n13 + 7) (_h15 : n15 ≤ n14 + 8)
    (_hb0 : bs0.length = 64) (_hb1 : bs1.length = 64) (_hb2 : bs2 = bs3)
    (h1 : need + 16 ≤ mid) (h2 : mid ≤ cap) :
    (ptsTo p0 .full bs0 ∗ ptsTo p1 .full bs1) ⊢
      (ptsTo p1 .full bs1 ∗ ptsTo p0 .full bs0 ∗ ⌜need + 8 ≤ cap⌝) := by
  sep_frame

-- Negative regression test: `tryCarvePtsToAtom?` on mismatched rigid byte lists in a crowded
-- context rejects quickly without running `omega` on `List (BitVec 8)` equalities.
set_option maxHeartbeats 60000 in
/-- error: unsolved goals -/
#guard_msgs (substring := true) in
theorem neg_sep_frame_bytelist_mismatch_crowded_ctx
    (p0 p1 p2 p3 : BitVec 64)
    (bs0 bs1 bs2 bs3 bsWant : List (BitVec 8))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 : Nat)
    (_h0 : n0 < 100) (_h1 : n1 ≤ n0 + 8) (_h2 : n2 < n1 + 16) (_h3 : n3 ≤ n2 + 32)
    (_h4 : n4 < n3 + 64) (_h5 : n5 ≤ n4 + 128) (_h6 : n6 < n5 + 256) (_h7 : n7 ≤ n6 + 512)
    (_h8 : n8 < n7 + 1) (_h9 : n9 ≤ n8 + 2) (_h10 : n10 < n9 + 3) (_h11 : n11 ≤ n10 + 4)
    (_hb0 : bs0.length = 64) (_hb1 : bs1.length = 64) (_hb2 : bs2.length = 64)
    (_hb3 : bs3.length = 64) (_hbw : bsWant.length = 64) :
    (ptsTo p0 .full bs0 ∗ ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2 ∗ ptsTo p3 .full bs3) ⊢
      (ptsTo p0 .full bsWant ∗ ptsTo p1 .full bs1 ∗ ptsTo p2 .full bs2 ∗ ptsTo p3 .full bs3) := by
  sep_frame

/-- Regression test: `sep_frame!` closes an `And` pure obligation combining a byte-slice equality
    handled by `tryCloseSideObligationFallback` with a conjunct discharged by `simp`. -/
theorem test_sep_frame_bang_and_byte_slice_fallback_budget
    (p0 : BitVec 64) (w0 w1 w1' : BitVec 64) (bs : List (BitVec 8)) (n : Nat) :
    ptsTo p0 .full bs ⊢
      (ptsTo p0 .full bs ∗
       ⌜AtomSep.Pure.writeSlice (Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1) 8 (Arm64.leBytes64 w1') =
          Arm64.leBytes64 w0 ++ Arm64.leBytes64 w1' ∧ 0 ≤ n⌝) := by
  sep_frame!

end AtomSep.Testing.SepFrameScaling

end
