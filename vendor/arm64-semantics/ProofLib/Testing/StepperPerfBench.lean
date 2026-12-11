/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Regression & Performance Tests for `Stepper` Speedups and `bv_addr` (`ProofLib:Testing`)

Covers:
1. 35-instruction SHA-256-style GPR + load/store round exercising cached `Simp.Context`/`Simprocs`,
   compiled `Arm64.decode` fast-path (`instrToExpr`), non-pure/store skip, and `O(1)` register
   access simprocs (`sym_steps to 0x88` + `sym_ret`).
2. Mixed GPR + 128-bit NEON SIMD load/ALU/store block exercising `O(1)` `SimdRegs.read`/`write`
   and `readVReg128`/`writeVReg128` simprocs.
3. Positive and negative (`#guard_msgs`) tests for `bv_addr` / `bv_omega_goal` in crowded
   25-hypothesis `BitVec 64` local contexts (affine equalities, subtraction, `.toNat` bounds,
   16-byte alignment, symbolic `Nat` offsets, 2-hop alias chains, indirect `Nat` chains, and
   explicit `bv_addr [h1, h2]` selection).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.StepperPerfBench

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. 35-Instruction GPR + Load/Store `sym_steps` Workload -/

@[expose] def shaLikeRoundAtom : CodeAtom :=
  { id := { unit := "widget_perf_bench.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xb9400002#32, -- 0x00: ldr w2, [x0, #0]
      0xb9400403#32, -- 0x04: ldr w3, [x0, #4]
      0xb9400804#32, -- 0x08: ldr w4, [x0, #8]
      0xb9400c05#32, -- 0x0c: ldr w5, [x0, #12]
      0x0b030046#32, -- 0x10: add w6, w2, w3
      0x4a0400c7#32, -- 0x14: eor w7, w6, w4
      0x138718e8#32, -- 0x18: extr w8, w7, w7, #6
      0x13872ce9#32, -- 0x1c: extr w9, w7, w7, #11
      0x4a09010a#32, -- 0x20: eor w10, w8, w9
      0x138764eb#32, -- 0x24: extr w11, w7, w7, #25
      0x4a0b014a#32, -- 0x28: eor w10, w10, w11
      0x0a03004c#32, -- 0x2c: and w12, w2, w3
      0x0a22008d#32, -- 0x30: bic w13, w4, w2
      0x2a0d018c#32, -- 0x34: orr w12, w12, w13
      0x0b0c014e#32, -- 0x38: add w14, w10, w12
      0x0b0501ce#32, -- 0x3c: add w14, w14, w5
      0xb900002e#32, -- 0x40: str w14, [x1, #0]
      0xb9401002#32, -- 0x44: ldr w2, [x0, #16]
      0xb9401403#32, -- 0x48: ldr w3, [x0, #20]
      0x0b0201c6#32, -- 0x4c: add w6, w14, w2
      0x4a0300c7#32, -- 0x50: eor w7, w6, w3
      0x138708e8#32, -- 0x54: extr w8, w7, w7, #2
      0x138734e9#32, -- 0x58: extr w9, w7, w7, #13
      0x4a09010a#32, -- 0x5c: eor w10, w8, w9
      0x138758eb#32, -- 0x60: extr w11, w7, w7, #22
      0x4a0b014a#32, -- 0x64: eor w10, w10, w11
      0x0a03004c#32, -- 0x68: and w12, w2, w3
      0x2a03004d#32, -- 0x6c: orr w13, w2, w3
      0x0a0401ad#32, -- 0x70: and w13, w13, w4
      0x2a0d018c#32, -- 0x74: orr w12, w12, w13
      0x0b0c014f#32, -- 0x78: add w15, w10, w12
      0xb900042f#32, -- 0x7c: str w15, [x1, #4]
      0xb9000826#32, -- 0x80: str w6, [x1, #8]
      0xb9000c27#32, -- 0x84: str w7, [x1, #12]
      0xd65f03c0#32  -- 0x88: ret
    ]
    relocs := [] }

theorem bench_sha_like_35_insns
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (inBytes : List (BitVec 8)) (o0 o1 o2 o3 : BitVec 32)
    (hin : inBytes.length = 24) :
    Reaches onExit (pl.atomAddr shaLikeRoundAtom.id)
      (CodeAtomLoaded shaLikeRoundAtom pl ∗ regsOwn rb0 ∗
        ptsTo rb0.x0 .full inBytes ∗
        ptsToU32 rb0.x1 .full o0 ∗
        ptsToU32 (rb0.x1 + 4#64) .full o1 ∗
        ptsToU32 (rb0.x1 + 8#64) .full o2 ∗
        ptsToU32 (rb0.x1 + 12#64) .full o3)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded shaLikeRoundAtom pl ∗
        ptsTo rb0.x0 .full inBytes ∗
        (∃ₛ o3', ptsToU32 (rb0.x1 + 12#64) .full o3') ∗
        (∃ₛ o2', ptsToU32 (rb0.x1 + 8#64) .full o2') ∗
        (∃ₛ o1', ptsToU32 (rb0.x1 + 4#64) .full o1') ∗
        (∃ₛ o0', ptsToU32 rb0.x1 .full o0')) := by
  sym_steps to 0x88
  sym_ret
  apply Entails.trans _ (bupd_intro _)
  refine Entails.trans (sepConj_elim_right _ _) ?_
  exact sepConj_mono (sepExists_intro _ _)
    (sepConj_mono (sepExists_intro _ _)
      (sepConj_mono (sepExists_intro _ _)
        (sepExists_intro _ _)))

/-! ## 2. Mixed GPR + SIMD `O(1)` Register Simproc Regression Test -/

@[expose] def simdAddStoreAtom : CodeAtom :=
  { id := { unit := "widget_perf_bench.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0x3dc00000#32, -- 0x00: ldr q0, [x0]
      0x3dc00401#32, -- 0x04: ldr q1, [x0, #16]
      0x4ea18402#32, -- 0x08: add v2.4s, v0.4s, v1.4s
      0x3d800022#32, -- 0x0c: str q2, [x1]
      0xd65f03c0#32  -- 0x10: ret
    ]
    relocs := [] }

theorem test_simd_gpr_o1_simprocs
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (v0 v1 vOut : BitVec 128) :
    Reaches onExit (pl.atomAddr simdAddStoreAtom.id)
      (CodeAtomLoaded simdAddStoreAtom pl ∗ regsOwn rb0 ∗
        ptsToU128 rb0.x0 .full v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .full v1 ∗
        ptsToU128 rb0.x1 .full vOut)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        CodeAtomLoaded simdAddStoreAtom pl ∗
        ptsToU128 rb0.x0 .full v0 ∗
        ptsToU128 (rb0.x0 + 16#64) .full v1 ∗
        ptsToU128 rb0.x1 .full (Arm64.zipSimdLanes true 32 v0 v1 (· + ·))) := by
  sym_steps to 0x10
  sym_ret

/-! ## 3. `bv_addr` / `bv_omega_goal` Crowded-Context (25 `BitVec 64` Hyps) Unit Tests -/

theorem test_bv_addr_25_hyps_affine_add
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (_h0 : x0 = pubPtr + 0x10#64)   (_h1 : x1 = pubPtr + 0x20#64)
    (_h2 : x2 = pubPtr + 0x30#64)   (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64)   (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64)   (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64)   (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) (_h11 : x11 = pubPtr + 0xc0#64)
    (_h12 : x12 = pubPtr + 0xd0#64) (_h13 : x13 = pubPtr + 0xe0#64)
    (_h14 : x14 = pubPtr + 0xf0#64) (_h15 : x15 = pubPtr + 0x100#64)
    (_h16 : x16 = pubPtr + 0x110#64) (_h17 : x17 = pubPtr + 0x120#64)
    (_h18 : x18 = pubPtr + 0x130#64) (_h19 : x19 = pubPtr + 0x140#64)
    (_h20 : x20 = pubPtr + 0x150#64) (_h21 : x21 = pubPtr + 0x160#64)
    (_h22 : x22 = pubPtr + 0x170#64) (_h23 : x23 = pubPtr + 0x180#64)
    (_h24 : x24 = pubPtr + 0x190#64) :
    pubPtr + 0x840#64 + 0x800#64 + 0x200#64 = pubPtr + 0x840#64 + 0xa00#64 := by
  bv_addr

theorem test_bv_addr_25_hyps_sub
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (_h0 : x0 = pubPtr + 0x10#64)   (_h1 : x1 = pubPtr + 0x20#64)
    (_h2 : x2 = pubPtr + 0x30#64)   (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64)   (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64)   (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64)   (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) (_h11 : x11 = pubPtr + 0xc0#64)
    (_h12 : x12 = pubPtr + 0xd0#64) (_h13 : x13 = pubPtr + 0xe0#64)
    (_h14 : x14 = pubPtr + 0xf0#64) (_h15 : x15 = pubPtr + 0x100#64)
    (_h16 : x16 = pubPtr + 0x110#64) (_h17 : x17 = pubPtr + 0x120#64)
    (_h18 : x18 = pubPtr + 0x130#64) (_h19 : x19 = pubPtr + 0x140#64)
    (_h20 : x20 = pubPtr + 0x150#64) (_h21 : x21 = pubPtr + 0x160#64)
    (_h22 : x22 = pubPtr + 0x170#64) (_h23 : x23 = pubPtr + 0x180#64)
    (_h24 : x24 = pubPtr + 0x190#64) :
    pubPtr - 0x40#64 + 0x10#64 = pubPtr - 0x30#64 := by
  bv_addr

theorem test_bv_addr_25_hyps_toNat_bound
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (hbound : pubPtr.toNat + 0x1000 ≤ 2 ^ 64)
    (_h0 : x0 = pubPtr + 0x10#64)   (_h1 : x1 = pubPtr + 0x20#64)
    (_h2 : x2 = pubPtr + 0x30#64)   (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64)   (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64)   (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64)   (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) (_h11 : x11 = pubPtr + 0xc0#64)
    (_h12 : x12 = pubPtr + 0xd0#64) (_h13 : x13 = pubPtr + 0xe0#64)
    (_h14 : x14 = pubPtr + 0xf0#64) (_h15 : x15 = pubPtr + 0x100#64)
    (_h16 : x16 = pubPtr + 0x110#64) (_h17 : x17 = pubPtr + 0x120#64)
    (_h18 : x18 = pubPtr + 0x130#64) (_h19 : x19 = pubPtr + 0x140#64)
    (_h20 : x20 = pubPtr + 0x150#64) (_h21 : x21 = pubPtr + 0x160#64)
    (_h22 : x22 = pubPtr + 0x170#64) (_h23 : x23 = pubPtr + 0x180#64)
    (_h24 : x24 = pubPtr + 0x190#64) :
    (pubPtr + 0x840#64).toNat + 0x200 ≤ 2 ^ 64 := by
  bv_addr

theorem test_bv_addr_25_hyps_alignment
    (sp x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (halign : sp.toNat % 16 = 0)
    (_hge : 0x40 ≤ sp.toNat)
    (_h0 : x0 = sp + 0x10#64)   (_h1 : x1 = sp + 0x20#64)
    (_h2 : x2 = sp + 0x30#64)   (_h3 : x3 = sp + 0x40#64)
    (_h4 : x4 = sp + 0x50#64)   (_h5 : x5 = sp + 0x60#64)
    (_h6 : x6 = sp + 0x70#64)   (_h7 : x7 = sp + 0x80#64)
    (_h8 : x8 = sp + 0x90#64)   (_h9 : x9 = sp + 0xa0#64)
    (_h10 : x10 = sp + 0xb0#64) (_h11 : x11 = sp + 0xc0#64)
    (_h12 : x12 = sp + 0xd0#64) (_h13 : x13 = sp + 0xe0#64)
    (_h14 : x14 = sp + 0xf0#64) (_h15 : x15 = sp + 0x100#64)
    (_h16 : x16 = sp + 0x110#64) (_h17 : x17 = sp + 0x120#64)
    (_h18 : x18 = sp + 0x130#64) (_h19 : x19 = sp + 0x140#64)
    (_h20 : x20 = sp + 0x150#64) (_h21 : x21 = sp + 0x160#64)
    (_h22 : x22 = sp + 0x170#64) (_h23 : x23 = sp + 0x180#64)
    (_h24 : x24 = sp + 0x190#64) :
    (sp - 0x40#64).toNat % 16 = 0 := by
  bv_addr

theorem test_bv_addr_25_hyps_sym_nat_offset
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (k : Nat)
    (_h0 : x0 = pubPtr + 0x10#64)   (_h1 : x1 = pubPtr + 0x20#64)
    (_h2 : x2 = pubPtr + 0x30#64)   (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64)   (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64)   (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64)   (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) (_h11 : x11 = pubPtr + 0xc0#64)
    (_h12 : x12 = pubPtr + 0xd0#64) (_h13 : x13 = pubPtr + 0xe0#64)
    (_h14 : x14 = pubPtr + 0xf0#64) (_h15 : x15 = pubPtr + 0x100#64)
    (_h16 : x16 = pubPtr + 0x110#64) (_h17 : x17 = pubPtr + 0x120#64)
    (_h18 : x18 = pubPtr + 0x130#64) (_h19 : x19 = pubPtr + 0x140#64)
    (_h20 : x20 = pubPtr + 0x150#64) (_h21 : x21 = pubPtr + 0x160#64)
    (_h22 : x22 = pubPtr + 0x170#64) (_h23 : x23 = pubPtr + 0x180#64)
    (_h24 : x24 = pubPtr + 0x190#64) :
    pubPtr + BitVec.ofNat 64 (k + 8) = pubPtr + BitVec.ofNat 64 k + 8#64 := by
  bv_addr

theorem test_bv_addr_2hop_alias_chain
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
      x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 : BitVec 64)
    (_h0 : x0 = pubPtr + 0x10#64)   (h1 : x1 = pubPtr + 0x100#64)
    (h2 : x2 = x1 + 0x10#64)        (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64)   (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64)   (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64)   (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) (_h11 : x11 = pubPtr + 0xc0#64)
    (_h12 : x12 = pubPtr + 0xd0#64) (_h13 : x13 = pubPtr + 0xe0#64)
    (_h14 : x14 = pubPtr + 0xf0#64) (_h15 : x15 = pubPtr + 0x100#64)
    (_h16 : x16 = pubPtr + 0x110#64) (_h17 : x17 = pubPtr + 0x120#64)
    (_h18 : x18 = pubPtr + 0x130#64) (_h19 : x19 = pubPtr + 0x140#64)
    (_h20 : x20 = pubPtr + 0x150#64) (_h21 : x21 = pubPtr + 0x160#64)
    (_h22 : x22 = pubPtr + 0x170#64) (_h23 : x23 = pubPtr + 0x180#64)
    (_h24 : x24 = pubPtr + 0x190#64) :
    x2 + 0x20#64 = pubPtr + 0x130#64 := by
  bv_addr

theorem test_bv_addr_explicit_hyps_and_alias
    (pubPtr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : BitVec 64)
    (h1 : x1 = pubPtr + 0x100#64) (h2 : x2 = x1 + 0x10#64)
    (_h0 : x0 = pubPtr + 0x10#64) (_h3 : x3 = pubPtr + 0x40#64)
    (_h4 : x4 = pubPtr + 0x50#64) (_h5 : x5 = pubPtr + 0x60#64)
    (_h6 : x6 = pubPtr + 0x70#64) (_h7 : x7 = pubPtr + 0x80#64)
    (_h8 : x8 = pubPtr + 0x90#64) (_h9 : x9 = pubPtr + 0xa0#64)
    (_h10 : x10 = pubPtr + 0xb0#64) :
    x2 + 0x20#64 = pubPtr + 0x130#64 ∧
      (pubPtr + 0x840#64 + 0x800#64 = pubPtr + 0x1040#64) := by
  constructor
  · bv_addr [h1, h2]
  · bv_omega_goal

theorem test_bv_addr_indirect_nat_chain
    (p q x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : BitVec 64)
    (y : Nat)
    (h1 : p.toNat + 0x20 ≤ y)
    (h2 : y ≤ q.toNat)
    (_h0 : x0 = p + 0x10#64)   (_h1' : x1 = p + 0x20#64)
    (_h2' : x2 = p + 0x30#64)  (_h3 : x3 = p + 0x40#64)
    (_h4 : x4 = p + 0x50#64)   (_h5 : x5 = p + 0x60#64)
    (_h6 : x6 = p + 0x70#64)   (_h7 : x7 = p + 0x80#64)
    (_h8 : x8 = p + 0x90#64)   (_h9 : x9 = p + 0xa0#64)
    (_h10 : x10 = p + 0xb0#64) (_h11 : x11 = p + 0xc0#64) :
    (p + 0x10#64).toNat + 0x10 ≤ q.toNat := by
  bv_addr

-- Regression test: Stage 3 -> Stage 4a active-fvar propagation on alias-to-bound chains.
theorem test_bv_addr_alias_to_bound_chain
    (x y x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : BitVec 64)
    (z : Nat)
    (h1 : x = y + 0x20#64)
    (h2 : y.toNat + z ≤ 2 ^ 64)
    (h3 : 0x40 ≤ z)
    (_h0 : x0 = y + 0x10#64)   (_h1' : x1 = y + 0x20#64)
    (_h2' : x2 = y + 0x30#64)  (_h3' : x3 = y + 0x40#64)
    (_h4 : x4 = y + 0x50#64)   (_h5 : x5 = y + 0x60#64)
    (_h6 : x6 = y + 0x70#64)   (_h7 : x7 = y + 0x80#64)
    (_h8 : x8 = y + 0x90#64)   (_h9 : x9 = y + 0xa0#64)
    (_h10 : x10 = y + 0xb0#64) (_h11 : x11 = y + 0xc0#64) :
    x.toNat + 0x20 ≤ 2 ^ 64 := by
  bv_addr

-- Regression test: scalar `MachineRegs` projections (`rb0.x0`, `rb0.sp`) are kept by `bv_addr`.
theorem test_bv_addr_machine_regs_scalar_proj
    (rb0 : MachineRegs)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : BitVec 64)
    (hbound : rb0.x0.toNat + 0x100 ≤ 2 ^ 64)
    (halign : rb0.sp.toNat % 16 = 0)
    (hsp : 0x40 ≤ rb0.sp.toNat)
    (_h0 : x0 = rb0.x0 + 0x10#64)  (_h1 : x1 = rb0.x0 + 0x20#64)
    (_h2 : x2 = rb0.x0 + 0x30#64)  (_h3 : x3 = rb0.x0 + 0x40#64)
    (_h4 : x4 = rb0.x0 + 0x50#64)  (_h5 : x5 = rb0.x0 + 0x60#64)
    (_h6 : x6 = rb0.x0 + 0x70#64)  (_h7 : x7 = rb0.x0 + 0x80#64)
    (_h8 : x8 = rb0.x0 + 0x90#64)  (_h9 : x9 = rb0.x0 + 0xa0#64)
    (_h10 : x10 = rb0.x0 + 0xb0#64) (_h11 : x11 = rb0.x0 + 0xc0#64) :
    (rb0.x0 + 0x10#64).toNat + 0x20 ≤ 2 ^ 64 ∧
      (rb0.sp - 0x40#64).toNat % 16 = 0 ∧
      (rb0.sp - 0x40#64).toNat + 0x40 = rb0.sp.toNat := by
  refine ⟨?_, ?_, ?_⟩
  · bv_addr
  · bv_addr
  · bv_addr

-- Regression test: `SBFM`/`SXTW` + `rw` at implicit transparency after `sym_steps`
-- (ensures `O(1)` register simprocs emit explicit proofs so `Simp`'s `ite_congr` refreshes `Decidable`).
@[expose] def sxtwRwAtom : CodeAtom :=
  { id := { unit := "widget_sxtw_rw.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0x93407c00#32, -- 0x04: sxtw x0, w0
      0x910043ff#32, -- 0x08: add sp, sp, #16
      0xd65f03c0#32  -- 0x0c: ret
    ]
    relocs := [] }

theorem test_sbfm_sxtw_rw_after_sym_steps
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (hfd : rb.x0.truncate 32 = 0#32) :
    Reaches onExit (pl.atomAddr sxtwRwAtom.id)
      (CodeAtomLoaded sxtwRwAtom pl ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ ⌜rb'.x0 = 0#64⌝) := by
  sym_steps to 0x08
  have hsxtw :
      rb.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) =
      (rb.x0.truncate 32).signExtend 64 := sbfm64_sxtw rb.x0
  have hfd64 : (rb.x0.truncate 32).signExtend 64 = 0#64 := by rw [hfd]; rfl
  rw [hsxtw, hfd64]
  sym_steps
  sym_ret

-- Regression test: local `Bool` equality hypotheses in `buildValSimpCtx` must take priority
-- over base `valSimpLemmas` (e.g. `bool_beq_true` / `conditionHolds_NE_addPState`).
@[expose] def localBoolPrioAtom : CodeAtom :=
  { id := { unit := "widget_local_bool_prio.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [
      0x37000040#32, -- 0x00: tbnz w0, #0, +0x08
      0xd2800020#32, -- 0x04: mov x0, #1
      0xd65f03c0#32  -- 0x08: ret
    ]
    relocs := [] }

theorem test_local_bool_hyp_priority_over_valSimpLemmas
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb : MachineRegs) (c : Nat) (hc : rb.x0 = BitVec.ofNat 64 c)
    (hbit0 : ((BitVec.ofNat 64 c).getLsbD 0 == true) = (c % 2 == 1)) :
    Reaches onExit (pl.atomAddr localBoolPrioAtom.id)
      (CodeAtomLoaded localBoolPrioAtom pl ∗ regsOwn rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        ⌜rb'.x0 = if c % 2 = 1 then BitVec.ofNat 64 c else 1#64⌝) := by
  have hrb : rb = { rb with x0 := BitVec.ofNat 64 c } := by
    cases rb; dsimp only at hc; subst hc; rfl
  rw [hrb]
  sym_branch hodd
  · have hodd_nat : c % 2 = 1 := by simpa using hodd
    sym_ret
  · have heven_nat : c % 2 ≠ 1 := by simpa using hodd
    sym_steps
    sym_ret

-- Negative regression test: `bv_addr` fails cleanly on a false address offset identity.
/--
error: bv_addr: failed to close goal (pass explicit hypotheses with `bv_addr [h1, h2]` or use `bv_solve`)
-/
#guard_msgs in
example (pubPtr : BitVec 64) : pubPtr + 0x10#64 = pubPtr + 0x20#64 := by
  bv_addr

/-! ## 4. `sym_call` Multi-Atom Frame Scaling & `allowsWholeMatch` Ordering -/

@[expose] def widgetCalleeAtom : CodeAtom :=
  { id := { unit := "widget_call_scaling.o", idx := 0 }
    align := 4
    bytes := wordsToBytes [0xd65f03c0#32] -- 0x00: ret
    relocs := [] }

@[expose] def widgetCallerAtom : CodeAtom :=
  { id := { unit := "widget_call_scaling.o", idx := 1 }
    align := 4
    bytes := wordsToBytes [
      0xd10043ff#32, -- 0x00: sub sp, sp, #16
      0xf90003fe#32, -- 0x04: str x30, [sp]
      0x94000000#32, -- 0x08: bl widget_call_scaling_callee
      0xf94003fe#32, -- 0x0c: ldr x30, [sp]
      0x910043ff#32, -- 0x10: add sp, sp, #16
      0xd65f03c0#32  -- 0x14: ret
    ]
    relocs := [{ offset := 0x08, kind := .call26,
                 target := .sym "widget_call_scaling_callee" false, addend := 0 }] }

@[expose] def widgetSliceCalleeSpec (bs : List (BitVec 8)) : AbiSpec :=
  { stackNeed := 0
    pre := fun rb => ptsTo rb.x0 .full bs ∗ ⌜bs.length = 16⌝
    post := fun rb rb' => ptsTo rb.x0 .full bs ∗ ⌜rb'.x0 = 0#64⌝ }

set_option maxHeartbeats 150000 in
/-- Stress test: `sym_call` across a 20-`ptsTo` frame with a symbolic `?bs` (`?bs.length = 16`)
    callee precondition and a crowded arithmetic context must check address compatibility before
    `allowsWholeMatch`, roll back `?bs` on the 64-byte target buffer, and carve the 16-byte
    prefix within 150k heartbeats. -/
theorem test_sym_call_20_atom_frame_carve_scaling
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb : MachineRegs)
    (cap : Nat) (hcap : 16 ≤ cap) (hsp : rb.sp.toNat % 16 = 0)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : BitVec 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 bTgt : List (BitVec 8))
    (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 : Nat)
    (_h0 : n0 < 100) (_h1 : n1 ≤ n0 + 8) (_h2 : n2 < n1 + 16) (_h3 : n3 ≤ n2 + 32)
    (_h4 : n4 < n3 + 64) (_h5 : n5 ≤ n4 + 128) (_h6 : n6 < n5 + 256) (_h7 : n7 ≤ n6 + 512)
    (_h8 : n8 < n7 + 1) (_h9 : n9 ≤ n8 + 2) (_h10 : n10 < n9 + 3) (_h11 : n11 ≤ n10 + 4)
    (_hb0 : b0.length = 32) (_hb1 : b1.length = 32) (_hb2 : b2.length = 32)
    (_hb3 : b3.length = 32) (_hb4 : b4.length = 32) (_hb5 : b5.length = 32)
    (_hb6 : b6.length = 32) (_hb7 : b7.length = 32) (_hb8 : b8.length = 32)
    (_hb9 : b9.length = 32) (_hb10 : b10.length = 32) (_hb11 : b11.length = 32)
    (_hb12 : b12.length = 32) (_hb13 : b13.length = 32) (_hb14 : b14.length = 32)
    (_hb15 : b15.length = 32) (_hb16 : b16.length = 32) (_hb17 : b17.length = 32)
    (_hb18 : b18.length = 32) (hbTgt : bTgt.length = 64)
    (hVeneer : pl.veneerAt widgetCallerAtom.id 0x08 = none)
    (hCallee : ∀ bs, AbiCallOk onExit (pl.symAddr "widget_call_scaling_callee")
      (CodeAtomLoaded widgetCalleeAtom pl) (widgetSliceCalleeSpec bs)) :
    Reaches onExit (pl.atomAddr widgetCallerAtom.id)
      (CodeAtomLoaded widgetCallerAtom pl ∗ CodeAtomLoaded widgetCalleeAtom pl ∗
       regsOwn rb ∗ StackBelow rb.sp cap ∗
       ptsTo a0 .full b0 ∗ ptsTo a1 .full b1 ∗ ptsTo a2 .full b2 ∗ ptsTo a3 .full b3 ∗
       ptsTo a4 .full b4 ∗ ptsTo a5 .full b5 ∗ ptsTo a6 .full b6 ∗ ptsTo a7 .full b7 ∗
       ptsTo a8 .full b8 ∗ ptsTo a9 .full b9 ∗ ptsTo a10 .full b10 ∗ ptsTo a11 .full b11 ∗
       ptsTo a12 .full b12 ∗ ptsTo a13 .full b13 ∗ ptsTo a14 .full b14 ∗ ptsTo a15 .full b15 ∗
       ptsTo a16 .full b16 ∗ ptsTo a17 .full b17 ∗ ptsTo a18 .full b18 ∗
       ptsTo rb.x0 .full bTgt)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        ptsTo a0 .full b0 ∗ ptsTo a1 .full b1 ∗ ptsTo a2 .full b2 ∗ ptsTo a3 .full b3 ∗
        ptsTo a4 .full b4 ∗ ptsTo a5 .full b5 ∗ ptsTo a6 .full b6 ∗ ptsTo a7 .full b7 ∗
        ptsTo a8 .full b8 ∗ ptsTo a9 .full b9 ∗ ptsTo a10 .full b10 ∗ ptsTo a11 .full b11 ∗
        ptsTo a12 .full b12 ∗ ptsTo a13 .full b13 ∗ ptsTo a14 .full b14 ∗ ptsTo a15 .full b15 ∗
        ptsTo a16 .full b16 ∗ ptsTo a17 .full b17 ∗ ptsTo a18 .full b18 ∗
        ptsTo rb.x0 .full bTgt ∗ ⌜rb'.x0 = 0#64⌝) := by
  sym_stack_alloc 16
  sym_steps to 0x08
  sym_call hCallee
  sym_steps
  sym_stack_free
  sym_ret

end AtomSep.Testing.StepperPerfBench

end
