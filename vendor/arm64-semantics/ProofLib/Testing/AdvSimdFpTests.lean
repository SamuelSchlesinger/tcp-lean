/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression Tests for AdvSIMD Scalar FP & `2S` Indexed `FMUL` Stepping (`ProofLib.Testing.AdvSimdFpTests`)

Positive symbolic-execution (`sym_steps`, `sym_ret`) and negative (`#guard_msgs`) fail-closed tests
for `.simdFabdScalar` (`FABD`), `.simdIntToFpScalar` (`SCVTF`/`UCVTF`), `.simdFpToIntScalar`
(`FCVTZS`/`FCVTZU`), `.simdFmulElem2s` (`FMUL Vd.2S, Vn.2S, Vm.S[idx]`), and `.simdFaddpScalar`
(`FADDP`).
-/

public section

set_option autoImplicit false

namespace AtomSep.Testing.AdvSimdFp

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

@[expose] def advSimdFpKernelAtom : CodeAtom :=
  { id := { unit := "advsimd_fp_test.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x7ea0d420#32, -- 0x00: fabd   s0, s1, s0
      0x7ee2d422#32, -- 0x04: fabd   d2, d1, d2
      0x5ea1b800#32, -- 0x08: fcvtzs s0, s0
      0x7e21d800#32, -- 0x0c: ucvtf  s0, s0
      0x5e61d842#32, -- 0x10: scvtf  d2, d2
      0x7ee1b842#32, -- 0x14: fcvtzu d2, d2
      0x0f839083#32, -- 0x18: fmul   v3.2s, v4.2s, v3.s[0]
      0x7e30d863#32, -- 0x1c: faddp  s3, v3.2s
      0x7e70d8a4#32, -- 0x20: faddp  d4, v5.2d
      0xd65f03c0#32  -- 0x24: ret
    ]
    relocs := [] }

@[expose] def advSimdFpKernelSpec : AbiSpec where
  stackNeed := 0
  pre rb0 :=
    ⌜rb0.simd.v0 = 0xffffffffffffffff_ffffffff40a00000#128 ∧
      rb0.simd.v1 = 0xffffffffffffffff_ffffffffc0400000#128 ∧
      rb0.simd.v3 = 0xffffffffffffffff_3fc0000040000000#128 ∧
      rb0.simd.v4 = 0xdeadbeefcafebabe_bf00000040400000#128 ∧
      rb0.simd.v5 = 0x4008000000000000_bff0000000000000#128⌝
  post _rb0 rb' :=
    ⌜rb'.simd.v0 = 0x0000000000000000_0000000041000000#128 ∧
      rb'.simd.v3 = 0x0000000000000000_0000000040a00000#128 ∧
      rb'.simd.v4 = 0x0000000000000000_4000000000000000#128⌝

/-- Positive test: `sym_steps` + `sym_ret` steps all 5 AdvSIMD scalar/2S FP instruction classes,
    confirming upper-lane zero-extension (`V0`, `V3`, and `V4` upper bits cleared) and exact
    IEEE-754 evaluation on concrete operands. -/
theorem advSimdFpKernel_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr advSimdFpKernelAtom.id)
      (CodeAtomLoaded advSimdFpKernelAtom pl) advSimdFpKernelSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [advSimdFpKernelSpec]
  sym_open_inv as ⟨hv0, hv1, hv3, hv4, hv5⟩
  sym_steps 9
  sym_ret
  refine ⟨?_, ?_, ?_⟩
  · rw [hv0, hv1]; decide +kernel
  · rw [hv3, hv4]; decide +kernel
  · rw [hv5]; decide +kernel

/-- Unallocated FP16 scalar `FABD` (`0x7e401420`) atom for negative fail-closed test. -/
@[expose] def badFp16FabdAtom : CodeAtom :=
  { id := { unit := "advsimd_fp_test.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [0x7e401420#32, 0xd65f03c0#32]
    relocs := [] }

-- Negative test: unallocated/FP16 AdvSIMD FP encoding (`0x7e401420`) is rejected (`decode = none`),
-- so `sym_step` refuses to step past offset `0x0`.
/--
error: sym_step: failed to decode instruction word at offset 0 in `badFp16FabdAtom.id`
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr badFp16FabdAtom.id)
      (CodeAtomLoaded badFp16FabdAtom pl ∗ regsOwn rb0)
      (fun _ => ⌜True⌝) := by
  sym_step

end AtomSep.Testing.AdvSimdFp
