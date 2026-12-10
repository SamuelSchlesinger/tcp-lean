/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.CertCheck
public import ProofLib.BV.BitSliceCert

/-!
# Small-Scale Reflection `Kernel.whnf` Scaling Benchmark (`ProofLib.Testing.BvReflectionBench`)

- **Layer / Role**: Untrusted kernel micro-benchmark and soundness regression suite
  (`ProofLib:Testing`, strictly `[propext, Classical.choice, Quot.sound]`, zero `ofReduceBool`).
- **Purpose**: Verifies and benchmarks the small-scale reflective leaf checkers (`checkFarkas`,
  `checkModLin`, `checkKbDisjoint`, `checkSliceEq`, and width-parametric `checkBitwiseEq`) across
  `N = 10, 50, 200` AST nodes plus real ARM64 / SIMD leaves, with strict `#print axioms` guards.
  (`N = 1000` scaling measurements are recorded in `docs/dev/bv-smt-plan.md` to keep CI fast.)
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing.BvReflectionBench

open ProofLib.BV.CertCheck
open ProofLib.BV.BitSliceCert

/-! ## 1. Balanced Tree Builders for Parameterized `N`-Node Stress Tests -/

/-- Build a balanced telescoping Farkas chain of `n` inequalities:
    `x_0 - x_1 ≤ 1`, `x_1 - x_2 ≤ 1`, ..., `x_{n-1} - x_0 ≤ -n`, whose sum is `0 ≤ -1`. -/
@[expose] def mkFarkasChainAux (total : Nat) : Nat → Nat → Nat → BTree FarkasEntry
  | 0, _, _ => .empty
  | _ + 1, _, 0 => .empty
  | _ + 1, lo, 1 =>
    let lhs :=
      if lo + 1 < total then
        LinExpr.sub (.var (Pos.ofNat lo)) (.var (Pos.ofNat (lo + 1)))
      else
        LinExpr.sub (.var (Pos.ofNat lo)) (.var (Pos.ofNat 0))
    let rhs : Int := if lo + 1 < total then 1 else -(Int.ofNat total)
    .leaf { lhs := lhs, rhs := rhs, mult := 1 }
  | fuel + 1, lo, len =>
    let half := len / 2
    .node (mkFarkasChainAux total fuel lo half) (mkFarkasChainAux total fuel (lo + half) (len - half))

@[expose] def mkFarkasChain (n : Nat) : BTree FarkasEntry :=
  mkFarkasChainAux n 12 0 n

/-- Build a balanced sum of `n` linear terms `∑_{i=0}^{n-1} (i+1) * x_i`. -/
@[expose] def mkLinSumAux : Nat → Nat → Nat → LinExpr
  | 0, _, _ => .zero
  | _ + 1, _, 0 => .zero
  | _ + 1, lo, 1 => .smul (Int.ofNat (lo + 1)) (.var (Pos.ofNat lo))
  | fuel + 1, lo, len =>
    let half := len / 2
    .add (mkLinSumAux fuel lo half) (mkLinSumAux fuel (lo + half) (len - half))

/-- Build a reversed-order sum of the same `n` terms (shifted mod `2^64`). -/
@[expose] def mkLinSumRevAux (total : Nat) : Nat → Nat → Nat → LinExpr
  | 0, _, _ => .zero
  | _ + 1, _, 0 => .zero
  | _ + 1, lo, 1 =>
    let idx := total - 1 - lo
    .smul (Int.ofNat (idx + 1) + Int.ofNat (2 ^ 64)) (.var (Pos.ofNat idx))
  | fuel + 1, lo, len =>
    let half := len / 2
    .add (mkLinSumRevAux total fuel lo half) (mkLinSumRevAux total fuel (lo + half) (len - half))

/-- Build a balanced `KbExpr` tree of `n` aligned additions (`(sp + 0x10) + ...`). -/
@[expose] def mkAlignedKbTreeAux : Nat → Nat → KbExpr
  | 0, _ => .var .one
  | _ + 1, 0 => .var .one
  | _ + 1, 1 => .add (.var .one) (.const 0x10)
  | fuel + 1, len =>
    let half := len / 2
    .add (mkAlignedKbTreeAux fuel half) (mkAlignedKbTreeAux fuel (len - half))

@[expose] def alignedCtx : PosMap KnownBits :=
  .node { z := widthMask 4, o := 0 } .empty .empty

/-! ## 2. `checkFarkas` Scaling Benchmarks (`N = 10, 50, 200`) -/

theorem bench_farkas_10 (env : Pos → Int) (h : FarkasHolds env (mkFarkasChain 10)) : False :=
  checkFarkas_sound env (mkFarkasChain 10) rfl h

theorem bench_farkas_50 (env : Pos → Int) (h : FarkasHolds env (mkFarkasChain 50)) : False :=
  checkFarkas_sound env (mkFarkasChain 50) rfl h

theorem bench_farkas_200 (env : Pos → Int) (h : FarkasHolds env (mkFarkasChain 200)) : False :=
  checkFarkas_sound env (mkFarkasChain 200) rfl h

/-! ## 3. `checkModLin` Scaling Benchmarks (`N = 10, 50, 200`, `BitVec 64`) -/

theorem bench_modlin_10 (env : Pos → BitVec 64) :
    (mkLinSumAux 12 0 10).evalBv env = (mkLinSumRevAux 10 12 0 10).evalBv env :=
  checkModLin_sound 64 env _ _ rfl

theorem bench_modlin_50 (env : Pos → BitVec 64) :
    (mkLinSumAux 12 0 50).evalBv env = (mkLinSumRevAux 50 12 0 50).evalBv env :=
  checkModLin_sound 64 env _ _ rfl

theorem bench_modlin_200 (env : Pos → BitVec 64) :
    (mkLinSumAux 12 0 200).evalBv env = (mkLinSumRevAux 200 12 0 200).evalBv env :=
  checkModLin_sound 64 env _ _ rfl

/-! ## 4. `checkKbDisjoint` Scaling Benchmarks (`N = 10, 50, 200`, `BitVec 64`) -/

theorem bench_kb_10 (env : Pos → BitVec 64) (hctx : KbEnvHolds 64 env alignedCtx) :
    (mkAlignedKbTreeAux 12 10).eval env ||| (KbExpr.const 4).eval env =
      (mkAlignedKbTreeAux 12 10).eval env + (KbExpr.const 4).eval env :=
  checkKbDisjoint_or_eq_add 64 env alignedCtx _ _ rfl hctx

theorem bench_kb_50 (env : Pos → BitVec 64) (hctx : KbEnvHolds 64 env alignedCtx) :
    (mkAlignedKbTreeAux 12 50).eval env ||| (KbExpr.const 4).eval env =
      (mkAlignedKbTreeAux 12 50).eval env + (KbExpr.const 4).eval env :=
  checkKbDisjoint_or_eq_add 64 env alignedCtx _ _ rfl hctx

theorem bench_kb_200 (env : Pos → BitVec 64) (hctx : KbEnvHolds 64 env alignedCtx) :
    (mkAlignedKbTreeAux 12 200).eval env ||| (KbExpr.const 4).eval env =
      (mkAlignedKbTreeAux 12 200).eval env + (KbExpr.const 4).eval env :=
  checkKbDisjoint_or_eq_add 64 env alignedCtx _ _ rfl hctx

/-! ## 5. Real ARM64 / SIMD Leaves (Zero Tactic Overhead) -/

/-- Real ARM64 alignment + disjoint-OR + mod-2^64 sum (`f5_orr_add_aligned`). -/
theorem real_orr_add_aligned (sp : BitVec 64) (hsp : sp.toNat % 16 = 0) :
    (sp + 0x90#64) ||| 4#64 = sp + 0x94#64 := by
  let env : Pos → BitVec 64 := fun _ => sp
  have hctx : KbEnvHolds 64 env alignedCtx := ⟨knownBits_of_mod_pow2_eq_zero hsp, trivial, trivial⟩
  have hdisj : (sp + 0x90#64) ||| 4#64 = (sp + 0x90#64) + 4#64 :=
    checkKbDisjoint_or_eq_add 64 env alignedCtx (.add (.var .one) (.const 0x90)) (.const 4) rfl hctx
  have hlin : (sp + 0x90#64) + 4#64 = sp + 0x94#64 :=
    checkModLin_sound 64 env
      (.add (.add (.var .one) (.const 0x90)) (.const 4))
      (.add (.var .one) (.const 0x94)) rfl
  exact hdisj.trans hlin

/-- Real 64-bit `setWidth` + mask identity (`f2_zext64_and_0xfff32`). -/
theorem real_zext64_and_0xfff32 (z : BitVec 64) :
    (z.setWidth 32 &&& 0xfff#32).setWidth 64 = z &&& 0xfff#64 :=
  checkSliceEq_sound (fun w _ => z.setWidth w)
    (.setWidth 64 (.band (.setWidth 32 (.var 64 .one)) (.const 32 0xfff)))
    (.band (.var 64 .one) (.const 64 0xfff)) rfl

/-- Real 32-bit little-endian byte pack (`f6_le32_or_shifts_eq_append`). -/
theorem real_le32_pack (b0 b1 b2 b3 : BitVec 8) :
    (b0.setWidth 32 ||| (b1.setWidth 32 <<< 8) |||
      (b2.setWidth 32 <<< 16) ||| (b3.setWidth 32 <<< 24)) =
    b3 ++ b2 ++ b1 ++ b0 :=
  let env : (w : Nat) → Pos → BitVec w := fun w p =>
    match p with
    | .one => b0.setWidth w
    | .b0 .one => b1.setWidth w
    | .b1 .one => b2.setWidth w
    | _ => b3.setWidth w
  checkSliceEq_sound env
    (.bor (.bor (.bor (.setWidth 32 (.var 8 .one))
                      (.shl (.setWidth 32 (.var 8 (.b0 .one))) 8))
                (.shl (.setWidth 32 (.var 8 (.b1 .one))) 16))
          (.shl (.setWidth 32 (.var 8 (.b0 (.b0 .one)))) 24))
    (.append (.append (.append (.var 8 (.b0 (.b0 .one))) (.var 8 (.b1 .one)))
                      (.var 8 (.b0 .one))) (.var 8 .one)) rfl

/-- Real width-parametric AdvSIMD `BSL` identity (`f9_simd_bsl_xor`, `O(1)` in `w`). -/
theorem real_simd_bsl_parametric {w : Nat} (vd vn vm : BitVec w) :
    (((vn ^^^ vm) &&& vd) ^^^ vm) = ((vn &&& vd) ||| (vm &&& ~~~vd)) :=
  let env : Pos → BitVec w := fun p =>
    match p with
    | .one => vd
    | .b0 .one => vn
    | _ => vm
  checkBitwiseEq_sound env
    (.bxor (.band (.bxor (.var (.b0 .one)) (.var (.b1 .one))) (.var .one))
           (.var (.b1 .one)))
    (.bor (.band (.var (.b0 .one)) (.var .one))
          (.band (.var (.b1 .one)) (.bnot (.var .one)))) rfl

/-! ## 6. Strict Axiom-Cone Regression Guards (Zero `ofReduceBool` / `sorryAx`) -/

/--
info: 'AtomSep.Testing.BvReflectionBench.bench_farkas_200' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bench_farkas_200

/--
info: 'AtomSep.Testing.BvReflectionBench.bench_modlin_200' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bench_modlin_200

/--
info: 'AtomSep.Testing.BvReflectionBench.bench_kb_200' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms bench_kb_200

/--
info: 'AtomSep.Testing.BvReflectionBench.real_orr_add_aligned' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms real_orr_add_aligned

/--
info: 'AtomSep.Testing.BvReflectionBench.real_simd_bsl_parametric' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms real_simd_bsl_parametric

end AtomSep.Testing.BvReflectionBench

end
