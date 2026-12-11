/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.MProgAuto
import ProofLib.VDec.Extract.MonadicRefines
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

/-!
# Regression Tests for `VDec.Extract.MProgAuto` (`ProofLib.Testing.VDec.MProgAutoTests`)

Positive and `#guard_msgs` negative tests covering:
1. Multi-region `RWRegion` (`rw := [r0, r1, r2]` with `NoOvl`, including symmetric `NoOvl`,
   offsets `0`, `base + off`, and compound constant offset sums) stepped via `mprog_steps`.
2. Mixed `P`-backed `ptsToU64`/`ptsToU32` + `rw`-backed `RWRegion` program stepped in ONE
   `mprog_steps; mprog_branch; mprog_ret` pipeline, plus `mprog_open_inv`.
3. `mprog_peel_fuel` and `mprog_unfold_fuel` on both a fuel-indexed recursive `MProg` and an
   SCC-structured `*Scc0Run` / `*BlkStep` / `*FuelBlk` loop, plus idempotence on `f + 1`.
4. `mprog_call_auto` on `doCall0`, `doCall1`, `doCall2`, and raw `MProg.call`.
5. `#guard_msgs` negative tests for missing `NoOvl`, out-of-bounds reads, and uninitialized reads.
-/

set_option autoImplicit false

namespace VDec.Testing.MProgAuto

open Arm64 AtomSep VDec.IR VDec.Lift VDec.Extract VDec.Extract.RWArray

/-! ## 1. Multi-Region `RWRegion` Read & Write (`mprog_steps`, `mprog_rw_load`, `mprog_rw_store`) -/

/-- Multi-region (`rw := [r0, r1, r2]`) writes and reads across offsets `0`, `base + 8#64`,
    and compound constant sums (`b2 + 8#64 + 8#64`), using symmetric `NoOvl` hypotheses,
    discharged in one `mprog_steps` + `mprog_ret`. -/
theorem multi_region_rw_steps_test
    (callees : CalleeEnv) (b0 b1 b2 : BitVec 64)
    (obs0 obs1 obs2 : List (Option (BitVec 8)))
    (v0 v1 v2 : BitVec 64)
    (hLen0 : obs0.length = 16)
    (hLen1 : obs1.length = 32)
    (hLen2 : obs2.length = 32)
    (h01 : NoOvl b0 16 b1 32)
    (h20 : NoOvl b2 32 b0 16) -- intentionally reversed to test `NoOvl.symm`
    (h12 : NoOvl b1 32 b2 32) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store b0 (Arm64.leBytes64 v0)
        MProg.store (b1 + 8#64) (Arm64.leBytes64 v1)
        MProg.store (b2 + 8#64 + 8#64) (Arm64.leBytes64 v2)
        let bs0 ← MProg.load b0 .X64
        let bs1 ← MProg.load (b1 + 8#64) .X64
        let bs2 ← MProg.load (b2 + 16#64) .X64
        pure (bs0, bs1, bs2))
      [(b0, obs0), (b1, obs1), (b2, obs2)]
      emp
      (fun res rw' =>
        rwRegionsOwn rw' ∗
          ⌜res = (Arm64.leBytes64 v0, Arm64.leBytes64 v1, Arm64.leBytes64 v2)⌝) := by
  mprog_steps
  mprog_ret

/-- Multi-width (`u8`, `u16`, `u32`, `u128`) disjoint writes followed by reads on region 1
    (testing cross-width read-after-write commutativity + `readMem16`). -/
theorem multi_width_rw_test
    (callees : CalleeEnv) (b0 b1 : BitVec 64)
    (obs0 obs1 : List (Option (BitVec 8)))
    (x8 : BitVec 8) (x32 : BitVec 32) (x128 : BitVec 128)
    (hLen0 : obs0.length = 8)
    (hLen1 : obs1.length = 32)
    (h01 : NoOvl b0 8 b1 32) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store (b1 + 0#64) [x8]
        MProg.store (b1 + 4#64) (Arm64.leBytes32 x32)
        MProg.store (b1 + 16#64) (Arm64.leBytes128 x128)
        let bOut ← MProg.load b1 .B8
        let wOut ← MProg.load (b1 + 4#64) .W32
        let qOut ← MProg.load16 (b1 + 16#64)
        pure (bOut, wOut, qOut))
      [(b0, obs0), (b1, obs1)]
      emp
      (fun res rw' =>
        rwRegionsOwn rw' ∗
          ⌜res = ([x8], Arm64.leBytes32 x32, Arm64.leBytes128 x128)⌝) := by
  mprog_steps
  mprog_ret

/-- Terminal (non-`bind`) `MProg.readMem` and `MProg.writeMem` work directly with
    `mprog_rw_load` / `mprog_rw_store`. -/
theorem terminal_rw_op_test
    (callees : CalleeEnv) (b0 : BitVec 64) (v : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.load b0 .X64)
      [RWRegion.init b0 (Arm64.leBytes64 v)]
      emp
      (fun res rw' => rwRegionsOwn rw' ∗ ⌜res = Arm64.leBytes64 v⌝) := by
  mprog_rw_load
  mprog_ret

/-! ## 2. Mixed `P`-Backed `ptsTo` + `rw`-Backed `RWRegion` + `mprog_branch` + `mprog_open_inv` -/

/-- Simple spatial invariant for `mprog_open_inv` testing. -/
def PairInv (p : BitVec 64) (expected : BitVec 64) : SepProp :=
  ∃ₛ v : BitVec 64, ⌜v = expected⌝ ∗ ptsToU64 p .full v

/-- Mixed `P`-backed `ptsToU64` and `rw`-backed `RWRegion` stepped in ONE
    `mprog_open_inv; mprog_steps; mprog_branch; mprog_ret` sequence. -/
theorem mixed_ptsTo_and_rw_branch_test
    (callees : CalleeEnv) (p b0 b1 : BitVec 64)
    (obs0 obs1 : List (Option (BitVec 8)))
    (a b : BitVec 64)
    (hLen0 : obs0.length = 16)
    (hLen1 : obs1.length = 16)
    (h01 : NoOvl b0 16 b1 16) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let bsP ← MProg.load p .X64
        let vP := Arm64.word64OfBytesLE bsP 0
        MProg.store (b1 + 0#64) (Arm64.leBytes64 vP)
        let bsRW ← MProg.load (b1 + 0#64) .X64
        let vRW := Arm64.word64OfBytesLE bsRW 0
        MProg.store p (Arm64.leBytes64 (vRW + b))
        if vRW == 0#64 then
          pure b
        else
          pure (vRW + b))
      [(b0, obs0), (b1, obs1)]
      (PairInv p a)
      (fun res rw' =>
        rwRegionsOwn rw' ∗ ptsToU64 p .full (a + b) ∗
          ⌜res = a + b⌝) := by
  mprog_open_inv PairInv
  subst hpure
  mprog_steps
  have hvRW : vRW = x := by simp only [vRW, vP, AtomSep.Pure.word64OfBytesLE_leBytes64]
  mprog_branch hzero
  · rw [hvRW] at hzero ⊢
    rw [hzero]
    mprog_ret
  · rw [hvRW]
    mprog_ret

/-- `mprog_branch` auto-prunes trivially dead arms (leaving only 1 live branch) and normalizes
    `ConditionHolds .NE (subPState ...)` into clean `BitVec` equality/inequality. -/
theorem mprog_branch_dead_arm_prune_test
    (callees : CalleeEnv) (x : BitVec 64) (hx : x = 5#64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (if Arm64.ConditionHolds .NE (subPState x 5#64) then
        MProg.ret (0#64)
      else
        MProg.ret (42#64))
      [] emp
      (fun res _ => ⌜res = 42#64⌝) := by
  mprog_branch hne
  mprog_ret

/-! ## 3. Fuel Peeling & Targeted Unfolding (`mprog_peel_fuel` / `mprog_unfold_fuel`) -/

/-- Simple fuel-indexed recursive `MProg` summing `n` steps of `+ 1#64`. -/
def addLoopFuel : Nat → BitVec 64 → BitVec 64 → MProg (BitVec 64)
  | 0, _, _ => .fail
  | fuel + 1, acc, rem =>
      if rem == 0#64 then
        pure acc
      else
        addLoopFuel fuel (acc + 1#64) (rem - 1#64)

theorem addLoopFuel_ok (callees : CalleeEnv) :
    ∀ (n : Nat) (fuel : Nat) (acc rem : BitVec 64),
      rem.toNat = n →
      fuel ≥ n + 1 →
      MProgOk callees [] (fun _ => ⌜False⌝)
        (addLoopFuel fuel acc rem)
        [] emp
        (fun res _ => ⌜res = acc + rem⌝)
  | 0, fuel, acc, rem, hrem, hfuel => by
      have hr0 : rem = 0#64 := BitVec.eq_of_toNat_eq (by simpa using hrem)
      subst hr0
      mprog_unfold_fuel f0
      mprog_branch hz
      mprog_ret
  | n + 1, fuel, acc, rem, hrem, hfuel => by
      have hne : rem ≠ 0#64 := by
        intro h; subst h; simp at hrem
      mprog_unfold_fuel f0
      mprog_branch hz
      have hrem' : (rem - 1#64).toNat = n := by
        have h1 : (1#64).toNat = 1 := rfl
        have hle : (1#64).toNat ≤ rem.toNat := by omega
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
        omega
      have hsub := addLoopFuel_ok callees n f0 (acc + 1#64) (rem - 1#64) hrem' (by omega)
      refine MProgOk.mono_post ?_ hsub
      intro res rw'
      refine Entails.trans ?_ (bupd_intro _)
      apply pure_elim; intro hres
      exact pure_intro (by rw [hres]; bv_addr)

/-- SCC-style `*Scc0Run` / `*Blk0Step` / `*FuelBlk0` emitted pattern. -/
private structure MiniScc0Fns where
  blk0 : BitVec 64 → MProg (BitVec 64)

private def miniBlk0Step (_fuel : Nat)
    (_self : BitVec 64 → MProg (BitVec 64)) (x : BitVec 64) : MProg (BitVec 64) := do
  let y := x + 7#64
  pure y

private def miniScc0Run : Nat → MiniScc0Fns
  | 0 => { blk0 := fun _ => .fail }
  | fuel + 1 =>
      let prev := miniScc0Run fuel
      { blk0 := miniBlk0Step fuel prev.blk0 }

private def miniFuelBlk0 (fuel : Nat) (x : BitVec 64) : MProg (BitVec 64) :=
  (miniScc0Run fuel).blk0 x

/-- `mprog_unfold_fuel` unfolds `*FuelBlk*` → `*Scc*Run.eq_2` → `*Blk*Step` cleanly, and
    `mprog_peel_fuel` on already-`f + 1` fuel creates no redundant binder. -/
theorem scc_unfold_and_idempotent_peel_test (callees : CalleeEnv) (f : Nat) (x : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (miniFuelBlk0 (f + 1) x)
      [] emp
      (fun res _ => ⌜res = x + 7#64⌝) := by
  mprog_peel_fuel
  mprog_unfold_fuel
  mprog_steps
  mprog_ret

/-! ## 4. `mprog_call_auto` (`doCall0`, `doCall1`, `doCall2`, & raw `MProg.call`) -/

private def incAbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64⌝
}

private def touchAbiSpec (p : BitVec 64) (oldV newV : BitVec 64) : AbiSpec := {
  stackNeed := 0
  pre := fun _ => ptsToU64 p .full oldV
  post := fun _ _ => ptsToU64 p .full newV
}

private def pairAbiSpec : AbiSpec := {
  stackNeed := 0
  pre := fun _ => emp
  post := fun rb rb' => ⌜rb'.x0 = rb.x0 + 1#64 ∧ rb'.x1 = rb.x0 + 2#64⌝
}

/-- `mprog_call_auto` seamlessly handles `doCall0`, `doCall1`, and `doCall2` in sequence. -/
theorem mprog_call_auto_doCall_0_1_2_test
    (p x oldV newV : BitVec 64) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun sym s =>
        (sym = 0 ∧ s = abiCallSpec 0 0 (touchAbiSpec p oldV newV)) ∨
        (sym = 1 ∧ s = abiCallSpec 1 1 incAbiSpec) ∨
        (sym = 2 ∧ s = abiCallSpec 1 2 pairAbiSpec)
      hasCallAddr := fun _ _ => False
    }
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        doCall0 0 []
        let r1 ← doCall1 1 [.i64 x]
        let (a, b) ← doCall2 2 [.i64 r1]
        pure (a + b))
      []
      (ptsToU64 p .full oldV)
      (fun res _ => ptsToU64 p .full newV ∗ ⌜res = (x + 2#64) + (x + 3#64)⌝) := by
  intro callees
  have hc0 : callees.hasCall 0 (abiCallSpec 0 0 (touchAbiSpec p oldV newV)) := Or.inl ⟨rfl, rfl⟩
  have hc1 : callees.hasCall 1 (abiCallSpec 1 1 incAbiSpec) := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have hc2 : callees.hasCall 2 (abiCallSpec 1 2 pairAbiSpec) := Or.inr (Or.inr ⟨rfl, rfl⟩)
  mprog_call_auto (abiCallSpec 0 0 (touchAbiSpec p oldV newV))
  mprog_call_auto (abiCallSpec 1 1 incAbiSpec) with r1
  mprog_steps
  mprog_call_auto (abiCallSpec 1 2 pairAbiSpec) with a b
  mprog_steps
  rcases hpure_1 with ⟨ha, hb⟩
  mprog_ret

/-- `mprog_call_auto` also supports raw `MProg.call` (zero-overhead pass-through to `mprog_call`). -/
theorem mprog_call_auto_raw_call_test (x : BitVec 64) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun sym s => sym = 0 ∧ s = abiCallSpec 1 1 incAbiSpec
    }
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.call 0 [.i64 x] 1 (fun
        | [.i64 r] => pure (r + 10#64)
        | _ => .fail))
      [] emp
      (fun res _ => ⌜res = x + 11#64⌝) := by
  intro callees
  have hc : callees.hasCall 0 (abiCallSpec 1 1 incAbiSpec) := ⟨rfl, rfl⟩
  mprog_call_auto (abiCallSpec 1 1 incAbiSpec) with r
  mprog_steps
  mprog_ret

/-- `mprog_steps` stops cleanly (without spinning or throwing) at a load whose bounds are not discharged. -/
theorem mprog_steps_stops_cleanly_at_open_bounds_test
    (callees : CalleeEnv) (b0 : BitVec 64) (obs0 : List (Option (BitVec 8))) (off : Nat)
    (v : BitVec 64)
    (hCont : MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.readMem (b0 + BitVec.ofNat 64 off) .X64 (fun bs => MProg.ret bs))
      [(b0, obs0)] emp (fun res rw' => rwRegionsOwn rw' ∗ ⌜res = Arm64.leBytes64 v⌝)) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let bs ← MProg.load (b0 + BitVec.ofNat 64 off) .X64
        pure bs)
      [(b0, obs0)] emp
      (fun res rw' => rwRegionsOwn rw' ∗ ⌜res = Arm64.leBytes64 v⌝) := by
  mprog_steps
  exact hCont

/-! ## 5. Negative (`#guard_msgs`) Tests -/

-- Missing `NoOvl` between region 0 and region 1 fails cleanly with a diagnostic error instead of spinning.
/-- error: mprog_rw_load: missing `NoOvl` hypothesis between region 0 (`b0`) and region 1 (`b1`) -/
#guard_msgs in
example (callees : CalleeEnv) (b0 b1 : BitVec 64)
    (obs0 obs1 : List (Option (BitVec 8))) (v : BitVec 64)
    (hLen0 : obs0.length = 16) (hLen1 : obs1.length = 16)
    (hRead : readOptU64 obs1 0 = some v) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.load b1 .X64)
      [(b0, obs0), (b1, obs1)]
      emp
      (fun _ _ => emp) := by
  mprog_rw_load

-- Out-of-bounds read fails cleanly with an explicit bounds error instead of spinning.
/-- error: mprog_rw_load: out-of-bounds read at offset `16` (width `8`) in region 0 (`b0`, length `obs0.length`) -/
#guard_msgs in
example (callees : CalleeEnv) (b0 : BitVec 64) (obs0 : List (Option (BitVec 8)))
    (hLen0 : obs0.length = 16) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.load (b0 + 16#64) .X64)
      [(b0, obs0)]
      emp
      (fun _ _ => emp) := by
  mprog_rw_load

-- Reading from an uninitialized `RWRegion.uninit` fails cleanly instead of leaving metavariables.
/-- error: mprog_rw_load: could not determine initialized bytes at offset `0` (width `8`) in region 0 (`b0`) -/
#guard_msgs in
example (callees : CalleeEnv) (b0 : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.load b0 .X64)
      [RWRegion.uninit b0 16]
      emp
      (fun _ _ => emp) := by
  mprog_rw_load

/-! ## 6. Stack Alloca Transfer (`MProgOk.uninit_alloca_to_pre` & `mprog_alloca_to_pre`) -/

/-- `MProgOk.uninit_alloca_to_pre` moves a leading `RWRegion.uninit base n` from `rw` into `P`
    in 1 line, preserving both residual `P` and trailing `rw` regions. -/
theorem uninit_alloca_to_pre_direct_test
    (callees : CalleeEnv) (b0 b1 : BitVec 64) (v0 v1 : BitVec 64) (p : BitVec 64) (vp : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store b0 (Arm64.leBytes64 v0)
        MProg.store b1 (Arm64.leBytes64 v1)
        pure (v0 + v1))
      [RWRegion.uninit b0 8, RWRegion.uninit b1 8]
      (ptsToU64 p .full vp)
      (fun res rw' =>
        rwRegionsOwn rw' ∗ ptsToU64 b0 .full v0 ∗ ptsToU64 p .full vp ∗ ⌜res = v0 + v1⌝) := by
  apply MProgOk.uninit_alloca_to_pre
  mprog_steps
  mprog_ret

/-- `mprog_alloca_to_pre` normalizes `allocasToRWRegions ab [16] 0 ++ []` and moves the leading
    uninitialized stack alloca into `emp` (without trailing `∗ emp`). -/
theorem mprog_alloca_to_pre_tactic_test
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64) (v0 v1 : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store (ab 0) (Arm64.leBytes64 v0)
        MProg.store (ab 0 + 8#64) (Arm64.leBytes64 v1)
        pure (v0 + v1))
      (allocasToRWRegions ab [16] 0 ++ [])
      emp
      (fun res _ =>
        ptsTo (ab 0) .full (Arm64.leBytes64 v0) ∗
          ptsTo (ab 0 + 8#64) .full (Arm64.leBytes64 v1) ∗
          ⌜res = v0 + v1⌝) := by
  mprog_alloca_to_pre
  mprog_steps
  mprog_ret

/-- error: mprog_alloca_to_pre: head of `rw` is not an uninitialized alloca `(base, List.replicate n none)` -/
#guard_msgs (substring := true) in
example (callees : CalleeEnv) (b0 : BitVec 64) (v : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (pure ())
      [RWRegion.init b0 (Arm64.leBytes64 v)]
      emp
      (fun _ _ => emp) := by
  mprog_alloca_to_pre

/-! ## 7. Typed Tail-Call Combinators (`MProgOk.tailCall_0` & `MProgOk.tailCall_1`) -/

private def voidStoreSpec (p : BitVec 64) (oldV newV : BitVec 64) : AbiSpec := {
  stackNeed := 0
  pre := fun _ => ptsToU64 p .full oldV
  post := fun _ _ => ptsToU64 p .full newV
}

/-- `MProgOk.tailCall_0` eliminates `rcases rv` + `False.elim` for void (`0`-ret) tail calls. -/
theorem tailCall_0_test (p oldV newV : BitVec 64) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun sym s => sym = 0 ∧ s = abiCallSpec 1 0 (voidStoreSpec p oldV newV)
      hasCallAddr := fun _ _ => False
    }
    MProgOk callees []
      (abiCallPost (voidStoreSpec p oldV newV) [.i64 p] 0)
      (MProg.tailCall 0 [.i64 p] : MProg (List Val))
      []
      (ptsToU64 p .full oldV)
      (fun _ _ => ⌜False⌝) := by
  intro callees
  refine MProgOk.tailCall_0 (R := emp) ⟨rfl, rfl⟩ ?_ ?_
  · simp only [rwRegionsOwn, regionsOwn, tailPreWith, abiCallPre, packArgsAux, Option.elim,
      voidStoreSpec, emp_sepConj, sepConj_emp]
    exact bupd_intro _
  · simp only [abiCallPost, voidStoreSpec, sepConj_emp]
    exact bupd_intro _

/-- `MProgOk.tailCall_1` eliminates `rcases rv` + `False.elim` for `1`-ret tail calls and exposes
    the return value `r0 : BitVec 64` directly. -/
theorem tailCall_1_test (x : BitVec 64) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun sym s => sym = 0 ∧ s = abiCallSpec 1 1 incAbiSpec
      hasCallAddr := fun _ _ => False
    }
    MProgOk callees []
      (abiCallPost incAbiSpec [.i64 x] 1)
      (MProg.tailCall 0 [.i64 x] : MProg (List Val))
      []
      emp
      (fun _ _ => ⌜False⌝) := by
  intro callees
  refine MProgOk.tailCall_1 (R := emp) ⟨rfl, rfl⟩ ?_ fun r0 => ?_
  · simp only [rwRegionsOwn, regionsOwn, tailPreWith, abiCallPre, packArgsAux, Option.elim,
      incAbiSpec, sepConj_emp]
    exact bupd_intro _
  · simp only [abiCallPost, incAbiSpec, regsOfArgs, sepConj_emp]
    exact bupd_intro _

/-! ## 8. `MProg.bind_eq` in `mprog_unfold_fuel` / `mprog_steps` & Empty-Region Cleanup in `mprog_ret` -/

private def doFuelBlk : Nat → BitVec 64 → BitVec 64 → MProg (BitVec 64)
  | 0, _, _ => .fail
  | _ + 1, p, delta => do
      let bs ← MProg.load p .X64
      let v := Arm64.word64OfBytesLE bs 0
      pure (v + delta)

/-- `mprog_unfold_fuel` normalizes head `Bind.bind` via `MProg.bind_eq`, and `mprog_ret` cleans
    `rwRegionsOwn []`, `regionsOwn []`, `allocasUninit ab [] 0`, and `emp` units before `sep_frame`. -/
theorem unfold_bind_eq_and_ret_cleanup_test
    (callees : CalleeEnv) (ab : AllocaId → BitVec 64) (p v delta : BitVec 64) (f : Nat) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (doFuelBlk (f + 1) p delta)
      (allocasToRWRegions ab [] 0 ++ [])
      (ptsToU64 p .full v)
      (fun res rw' =>
        rwRegionsOwn rw' ∗ regionsOwn [] ∗ ptsToU64 p .full v ∗
          ⌜res = v + delta⌝ ∗ allocasUninit ab [] 0) := by
  mprog_unfold_fuel
  mprog_steps
  mprog_ret

/-! ## 9. `mprog_store_uninit` & `mprog_steps` Fallback into `ptsToUninit` -/

/-- Standalone `mprog_store_uninit` handles exact symbolic-length, prefix, suffix, and interior
    stores into `ptsToUninit base n` without manual `MProgOk.materialize_uninit`. -/
theorem mprog_store_uninit_exact_and_interior_test
    (callees : CalleeEnv) (p q : BitVec 64) (n m off : Nat)
    (b : BitVec 8) (v : BitVec 64)
    (hn : n = 8) (hoff : off + 1 ≤ m) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store p (Arm64.leBytes64 v)
        MProg.store (q + BitVec.ofNat 64 off) [b]
        pure ())
      []
      (ptsToUninit p n ∗ ptsToUninit q m)
      (fun _ _ =>
        ptsTo p .full (Arm64.leBytes64 v) ∗
          ptsToUninit q off ∗
          ptsTo (q + BitVec.ofNat 64 off) .full [b] ∗
          ptsToUninit (q + BitVec.ofNat 64 (off + 1)) (m - (off + 1))) := by
  mprog_store_uninit
  mprog_store_uninit
  mprog_ret

/-- `mprog_steps` automatically falls back to `mprog_store_uninit` when `P` holds a larger
    `ptsToUninit buf 4` buffer, stepping sequential prefix byte stores in ONE `mprog_steps`. -/
theorem mprog_steps_store_uninit_fallback_test
    (callees : CalleeEnv) (buf : BitVec 64) (b0 b1 : BitVec 8) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store buf [b0]
        MProg.store (buf + 1#64) [b1]
        pure (b0, b1))
      []
      (ptsToUninit buf 4)
      (fun res _ =>
        ptsTo buf .full [b0] ∗
          ptsTo (buf + 1#64) .full [b1] ∗
          ptsToUninit (buf + 2#64) 2 ∗
          ⌜res = (b0, b1)⌝) := by
  mprog_steps
  mprog_ret

/-- error: mprog_store_uninit: could not match store address `p` against any `ptsToUninit` in `P` -/
#guard_msgs in
example (callees : CalleeEnv) (p : BitVec 64) (b : BitVec 8) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.store p [b])
      [] emp (fun _ _ => emp) := by
  mprog_store_uninit

/-! ## 10. Slice-Aware Byte & Word Loads (`MProgOk.readMem_ptsTo_byte_at` & `mprog_load_byte_at`) -/

/-- Direct `MProgOk.readMem_ptsTo_byte_at` & standalone `mprog_load_byte_at` read a byte at
    `base + off` from `ptsTo base dq bs` (arbitrary `dq`) without mutating or splitting `ptsTo`. -/
theorem mprog_load_byte_at_standalone_test
    (callees : CalleeEnv) (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hi : i < bs.length) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let b ← MProg.load (base + BitVec.ofNat 64 i) .B8
        pure b)
      []
      (ptsTo base dq bs)
      (fun res _ => ptsTo base dq bs ∗ ⌜res = [bs[i]'hi]⌝) := by
  mprog_load_byte_at
  mprog_ret

/-- `mprog_steps` automatically uses `mprog_load_byte_at` (both 1-byte `.B8` and wider `.W32`
    sub-slices) on an intact `ptsTo base dq bs` resource in `P`! -/
theorem mprog_steps_load_ptsTo_slice_fallback_test
    (callees : CalleeEnv) (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (i : Nat) (hLen : 8 ≤ bs.length) (hi : i < bs.length) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let b0 ← MProg.load base .B8
        let bi ← MProg.load (base + BitVec.ofNat 64 i) .B8
        let w4 ← MProg.load (base + 4#64) .W32
        pure (b0, bi, w4))
      []
      (ptsTo base dq bs)
      (fun res _ =>
        ptsTo base dq bs ∗
          ⌜res = ([bs[0]'(by omega)], [bs[i]'hi], AtomSep.Pure.readSlice bs 4 4)⌝) := by
  mprog_steps
  mprog_ret

/-- error: mprog_load_byte_at: could not match load address `p` against any `ptsTo` slice in `P` -/
#guard_msgs in
example (callees : CalleeEnv) (p : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.load p .B8)
      [] emp (fun _ _ => emp) := by
  mprog_load_byte_at

/-! ## 11. `abbrev` `MProgOk` Wrappers, Fresh `hpure` Binders, `mprog_branch` `(n#w).toNat`, & `mprog_ret` `abiCallPost` -/

private structure DemoCtx where
  callees : CalleeEnv
  ro : List SepRegion
  tailPost : List Val → SepProp
  tailReclaim : Option SepProp

private abbrev DemoCtx.Ok (c : DemoCtx) {α : Type} (p : MProg α)
    (rw : List RWRegion) (P : SepProp) (Q : α → List RWRegion → SepProp) : Prop :=
  MProgOk c.callees c.ro c.tailPost p rw P Q c.tailReclaim

/-- Context-struct `abbrev` wrapper around `MProgOk` works seamlessly with `mprog_steps`
    (unpacking multiple `⌜...⌝` atoms into fresh `hpure`, `hpure_1`, `hpure_2` without collision),
    `mprog_branch` (normalizing `(16#64).toNat` directly to `16` so `omega` works immediately),
    and `mprog_ret`. -/
theorem mprog_abbrev_steps_branch_fresh_hpure_test
    (c : DemoCtx) (p x v : BitVec 64) (a b d : Nat) :
    c.Ok
      (do
        let bs ← MProg.load p .X64
        let w := Arm64.word64OfBytesLE bs 0
        if x < 16#64 then
          pure (w + x)
        else
          pure w)
      []
      (⌜a = 1⌝ ∗ ⌜b = 2⌝ ∗ ⌜d = 3⌝ ∗ ptsToU64 p .full v)
      (fun res _ =>
        ptsToU64 p .full v ∗
          ⌜a + b + d = 6 ∧ (x.toNat < 16 → res = v + x) ∧ (16 ≤ x.toNat → res = v)⌝) := by
  mprog_steps
  -- Verify all three pure hypotheses were unpacked into distinct fresh binders!
  have hsum : a + b + d = 6 := by omega
  have _ : a = 1 := hpure
  have _ : b = 2 := hpure_1
  have _ : d = 3 := hpure_2
  mprog_branch hlt
  · mprog_ret
    exact ⟨hsum, fun _ => by simp [w, AtomSep.Pure.word64OfBytesLE_leBytes64], fun hge => by omega⟩
  · mprog_ret
    exact ⟨hsum, fun hlt' => by omega, fun _ => by simp [w, AtomSep.Pure.word64OfBytesLE_leBytes64]⟩

/-- `abbrev` `MProgOk` wrapper works with `mprog_unfold_fuel` directly on a fuel-indexed block. -/
theorem mprog_abbrev_unfold_fuel_test
    (c : DemoCtx) (p v delta : BitVec 64) (f : Nat) :
    c.Ok
      (doFuelBlk (f + 1) p delta)
      []
      (ptsToU64 p .full v)
      (fun res _ => ptsToU64 p .full v ∗ ⌜res = v + delta⌝) := by
  mprog_unfold_fuel
  mprog_steps
  mprog_ret

/-- `abbrev` `MProgOk` wrapper works across `mprog_open_inv`, `mprog_rw_load`, `mprog_rw_store`,
    `mprog_call_auto`, and `mprog_ret` (including bounded `abiCallPost` + `allocasUninit` cleanup). -/
private def abbrevDemoInv (p v : BitVec 64) : SepProp :=
  ∃ₛ k : Nat, ⌜k = 7⌝ ∗ ptsToU64 p .full v

theorem mprog_abbrev_full_suite_test
    (ab : AllocaId → BitVec 64) (p b0 v x : BitVec 64) :
    let callees : CalleeEnv := {
      symAddr := fun _ => 0#64
      hasCall := fun sym s => sym = 0 ∧ s = abiCallSpec 1 1 incAbiSpec
      hasCallAddr := fun _ _ => False
    }
    let c : DemoCtx := ⟨callees, [], fun _ => ⌜False⌝, none⟩
    c.Ok
      (do
        let bs ← MProg.load b0 .X64
        MProg.store b0 (Arm64.leBytes64 (Arm64.word64OfBytesLE bs 0 + v))
        let rv ← MProg.doCall 0 [.i64 x] 1
        pure rv)
      [RWRegion.init b0 (Arm64.leBytes64 5#64)]
      (abbrevDemoInv p v)
      (fun rv _ =>
        ptsToU64 p .full v ∗
          rwRegionsOwn [(b0, writeOptU64 ((Arm64.leBytes64 5#64).map some) 0 (5#64 + v))] ∗
          abiCallPost incAbiSpec [.i64 x] 1 rv ∗
          allocasUninit ab [] 0) := by
  intro callees c
  mprog_open_inv abbrevDemoInv
  mprog_rw_load
  mprog_rw_store
  mprog_call_auto incAbiSpec with r0
  · exact ⟨rfl, rfl⟩
  · mprog_steps
    mprog_ret

/-- `mprog_ret` cleanly simplifies `abiCallPost` + `regsOfArgs` + empty `allocasUninit` via its
    bounded non-recursive simp pass directly on an `abbrev` wrapper. -/
theorem mprog_ret_abiCallPost_bounded_test
    (c : DemoCtx) (ab : AllocaId → BitVec 64) (x : BitVec 64) :
    c.Ok
      (MProg.ret [.i64 (x + 1#64)])
      []
      emp
      (fun rv _ => abiCallPost incAbiSpec [.i64 x] 1 rv ∗ allocasUninit ab [] 0) := by
  mprog_ret

end VDec.Testing.MProgAuto
