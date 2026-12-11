/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.VDec.Extract.MProgAuto
import ProofLib.Sep.Tactics
import ProofLib.Pure.Bytes

/-!
# Regression Tests for `VDec.Extract.MProgTheory` & Upgraded `MProgAuto` Tactics

Positive and `#guard_msgs` negative tests covering:
1. Sub-resource consequence (`MProgOk.conseq_sub`), disjunction elimination (`mprog_or_left`),
   and `MProgOk.false_left`.
2. `ptsTo` → `ptsToUninit` reclamation (`MProgOk.reclaim_ptsTo*`).
3. `RWRegion` & stack-alloca manipulation (`MProgOk.{rw_perm,rw_swap,push_rw_init,pop_rw_init,
   push_rw_uninit,pop_rw_uninit,unpack_allocas,unpack_alloca1,unpack_alloca2}`).
4. Exact `hpre`-first `ptsTo` / `ptsToUninit` load & store combinators.
5. Arbitrary-width (`readMem`/`readMem16`/`readMem32`/`readMemN`) sub-slice `ptsTo` loads and
   sub-slice `ptsTo` / keep-uninit stores (all with zero `2^64` side conditions).
6. Read-only (`ro`) `base + off` loads (`readMem{,16,32,N}_ro_mem_at`, `readMem_ro_byte_at`).
7. Upgraded `MProgAuto` tactics (`mprog_or_left`, `mprog_load_slice`, `mprog_store_slice`,
   and `mprog_steps` end-to-end across wide sub-slice loads + sub-slice stores).
8. `#guard_msgs` negative tests for `mprog_or_left`, `mprog_store_slice`, and `mprog_load_slice`.
-/

set_option autoImplicit false

namespace VDec.Testing.MProgTheory

open Arm64 AtomSep VDec.IR VDec.Extract

/-! ## 1. Structural Rules: `conseq_sub`, `false_left`, & `mprog_or_left` -/

theorem conseq_sub_and_or_left_test (callees : CalleeEnv) (A B C D : SepProp)
    (hAB : A ⊢ B) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret (0#64)) []
      (C ∗ (A ∨ₛ ⌜False⌝) ∗ D) (fun _ _ => B ∗ C ∗ D) := by
  mprog_or_left
  · refine MProgOk.conseq_sub (A := A) (B := B) (R := C ∗ D) (by sep_perm) hAB ?_
    exact mprog_ret_frame (by sep_perm)
  · refine MProgOk.pull_pure (by sep_perm) False.elim

theorem false_left_test (callees : CalleeEnv) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret (0#64)) []
      ⌜False⌝ (fun _ _ => emp) :=
  MProgOk.false_left

/-! ## 2. `ptsTo` → `ptsToUninit` Reclamation -/

theorem reclaim_ptsTo_variants_test (callees : CalleeEnv)
    (p1 p2 p3 p4 p5 p6 : BitVec 64) (b : BitVec 8) (v16 : BitVec 16)
    (v32 : BitVec 32) (v64 v64b : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 12) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret ()) []
      (ptsTo p1 .full [b] ∗ ptsTo p2 .full (Arm64.leBytes16 v16) ∗
       ptsTo p3 .full (Arm64.leBytes32 v32) ∗ ptsTo p4 .full (Arm64.leBytes64 v64) ∗
       ptsTo p5 .full (Arm64.leBytes64 v64 ++ Arm64.leBytes64 v64b) ∗
       ptsTo p6 .full bs)
      (fun _ _ =>
        ptsToUninit p1 1 ∗ ptsToUninit p2 2 ∗ ptsToUninit p3 4 ∗
        ptsToUninit p4 8 ∗ ptsToUninit p5 16 ∗ ptsToUninit p6 12) := by
  refine MProgOk.reclaim_ptsTo_u8 (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.reclaim_ptsTo_u16 (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.reclaim_ptsTo_u32 (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.reclaim_ptsTo_u64 (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.reclaim_ptsTo_pair64 (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.reclaim_ptsTo (by sep_frame; exact Entails.rfl) hbs ?_
  exact mprog_ret_frame (by sep_perm)

/-! ## 3. `RWRegion` & Stack-Alloca Manipulation -/

theorem rw_push_pop_swap_test (callees : CalleeEnv) (a b : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret ()) []
      (ptsTo a .full bs1 ∗ ptsTo b .full bs2)
      (fun _ _ => ptsTo a .full bs1 ∗ ptsTo b .full bs2) := by
  refine MProgOk.push_rw_init (addr := a) (bs := bs1) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.push_rw_init (addr := b) (bs := bs2) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.rw_swap ?_
  refine MProgOk.pop_rw_init ?_
  refine MProgOk.pop_rw_init ?_
  exact mprog_ret_frame (by sep_perm)

theorem unpack_alloca2_and_keep_uninit_test (callees : CalleeEnv)
    (ab : AllocaId → BitVec 64) (v : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store (ab 0 + 8#64) (Arm64.leBytes64 v)
        MProg.store (ab 1) (Arm64.leBytes64 v)
        pure ())
      (allocasToRWRegions ab [32, 16] 0 ++ []) emp
      (fun _ _ => ptsToUninit (ab 0) 32 ∗ ptsToUninit (ab 1) 16) := by
  refine MProgOk.unpack_alloca2 ?_
  simp only [MProg.bind_store]
  refine MProgOk.writeMem_ptsToUninit_keep_at (base := ab 0) (off := 8) (n := 32)
    rfl (by simp [Arm64.leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.writeMem_ptsToUninit_keep_zero (base := ab 1) (n := 16)
    (by simp [Arm64.leBytes64]) (by sep_frame; exact Entails.rfl) ?_
  exact mprog_ret_frame (by sep_perm)

/-! ## 4. Exact `hpre`-First Load/Store & Sub-Slice Load/Store -/

theorem hpre_first_load_store_test (callees : CalleeEnv) (p q : BitVec 64)
    (bs1 bs2 : List (BitVec 8)) (v : BitVec 64)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let x ← MProg.load p .X64
        MProg.store q (Arm64.leBytes64 v)
        pure x)
      [] (ptsTo p .discarded bs1 ∗ ptsTo q .full bs2)
      (fun r _ => ⌜r = bs1⌝ ∗ ptsTo p .discarded bs1 ∗ ptsTo q .full (Arm64.leBytes64 v)) := by
  simp only [MProg.bind_load, MProg.bind_store]
  refine MProgOk.load_ptsTo (by sep_frame; exact Entails.rfl) h1 ?_
  refine MProgOk.store_ptsTo (by sep_frame; exact Entails.rfl) (by simp [Arm64.leBytes64, h2]) ?_
  mprog_ret

theorem subslice_wide_loads_and_stores_manual_test (callees : CalleeEnv)
    (base : BitVec 64) (bs : List (BitVec 8)) (patch : List (BitVec 8))
    (hbs : bs.length = 64) (hp : patch.length = 8) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let b0 ← MProg.load base .B8
        let s16 ← MProg.load16 (base + 8#64)
        let s32 ← MProg.load32 (base + 16#64)
        let sN ← MProg.loadN (base + 4#64) 12
        MProg.store (base + 24#64) patch
        pure (b0, s16, s32, sN))
      [] (ptsTo base .full bs)
      (fun r _ =>
        ⌜r = ([bs[0]'(by omega)], AtomSep.Pure.readSlice bs 8 16,
          AtomSep.Pure.readSlice bs 16 32, AtomSep.Pure.readSlice bs 4 12)⌝ ∗
        ptsTo base .full (AtomSep.Pure.writeSlice bs 24 patch)) := by
  simp only [MProg.bind_load, MProg.bind_load16, MProg.bind_load32, MProg.bind_loadN, MProg.bind_store]
  refine MProgOk.readMem_ptsTo_byte_zero (bs := bs) (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.readMem16_ptsTo_slice_at (base := base) (bs := bs) (off := 8)
    rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.readMem32_ptsTo_slice_at (base := base) (bs := bs) (off := 16)
    rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.readMemN_ptsTo_slice_at (base := base) (bs := bs) (off := 4)
    rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
  refine MProgOk.writeMem_ptsTo_slice_at (base := base) (bs := bs) (off := 24)
    rfl (by omega) (by sep_frame; exact Entails.rfl) ?_
  mprog_ret

/-! ## 5. Automated `mprog_steps` Across Wide Sub-Slice Loads & Sub-Slice Stores -/

theorem subslice_auto_steps_test (callees : CalleeEnv)
    (base : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64)
    (hbs : bs.length = 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        let s16 ← MProg.load16 (base + 8#64)
        let s32 ← MProg.load32 (base + 16#64)
        let sN ← MProg.loadN (base + 4#64) 12
        MProg.store (base + 24#64) (Arm64.leBytes64 v)
        pure (s16, s32, sN))
      [] (ptsTo base .full bs)
      (fun r _ =>
        ⌜r = (AtomSep.Pure.readSlice bs 8 16, AtomSep.Pure.readSlice bs 16 32,
          AtomSep.Pure.readSlice bs 4 12)⌝ ∗
        ptsTo base .full (AtomSep.Pure.writeSlice bs 24 (Arm64.leBytes64 v))) := by
  mprog_steps
  mprog_ret

/-- Sequential sub-slice stores followed by post-store sub-slice loads on the same symbolic
    `ptsTo base .full bs` buffer, discharged end-to-end by `mprog_steps; mprog_ret`. -/
theorem subslice_sequential_store_then_load_test (callees : CalleeEnv)
    (base : BitVec 64) (bs : List (BitVec 8)) (v1 v2 : BitVec 64) (b : BitVec 8)
    (hbs : bs.length = 64) :
    let bs1 := AtomSep.Pure.writeSlice bs 8 (Arm64.leBytes64 v1)
    let bs2 := AtomSep.Pure.writeSlice bs1 24 (Arm64.leBytes64 v2)
    let bs3 := AtomSep.Pure.writeSlice bs2 0 [b]
    MProgOk callees [] (fun _ => ⌜False⌝)
      (do
        MProg.store (base + 8#64) (Arm64.leBytes64 v1)
        MProg.store (base + 24#64) (Arm64.leBytes64 v2)
        MProg.store base [b]
        let b0 ← MProg.load base .B8
        let s8 ← MProg.load (base + 8#64) .X64
        let s16 ← MProg.load16 (base + 16#64)
        pure (b0, s8, s16))
      [] (ptsTo base .full bs)
      (fun r _ =>
        ⌜r = ([bs3[0]'(by simp [bs3, bs2, bs1, AtomSep.Pure.writeSlice, hbs])],
          AtomSep.Pure.readSlice bs3 8 8, AtomSep.Pure.readSlice bs3 16 16)⌝ ∗
        ptsTo base .full bs3) := by
  dsimp only
  mprog_steps
  mprog_ret

/-! ## 6. Read-Only (`ro`) `base + off` Loads (Zero `2^64` Obligation) -/

theorem ro_mem_at_loads_test (callees : CalleeEnv)
    (r0 r1 : BitVec 64) (dq0 dq1 : Dfrac) (bs0 bs1 : List (BitVec 8))
    (h0 : bs0.length = 64) (h1 : bs1.length = 32) :
    MProgOk callees [(r0, dq0, bs0), (r1, dq1, bs1)] (fun _ => ⌜False⌝)
      (do
        let b ← MProg.load (r0 + 3#64) .B8
        let w8 ← MProg.load (r1 + 8#64) .X64
        let v16 ← MProg.load16 (r0 + 16#64)
        let v32 ← MProg.load32 (r0 + 32#64)
        let v0 ← MProg.loadN (r1 + 32#64) 0
        pure (b, w8, v16, v32, v0))
      [] emp
      (fun r _ =>
        ⌜r = ([bs0[3]'(by omega)], AtomSep.Pure.readSlice bs1 8 8,
          AtomSep.Pure.readSlice bs0 16 16, AtomSep.Pure.readSlice bs0 32 32,
          AtomSep.Pure.readSlice bs1 32 0)⌝ ∗
        regionsOwn [(r0, dq0, bs0), (r1, dq1, bs1)]) := by
  simp only [MProg.bind_load, MProg.bind_load16, MProg.bind_load32, MProg.bind_loadN]
  refine MProgOk.readMem_ro_byte_at (base := r0) (dq := dq0) (bs := bs0) (off := 3)
    (by simp) rfl (by omega) ?_
  refine MProgOk.readMem_ro_mem_at (base := r1) (dq := dq1) (bs := bs1) (off := 8)
    (by simp) rfl (by show 8 + 8 ≤ bs1.length; omega) ?_
  refine MProgOk.readMem16_ro_mem_at (base := r0) (dq := dq0) (bs := bs0) (off := 16)
    (by simp) rfl (by omega) ?_
  refine MProgOk.readMem32_ro_mem_at (base := r0) (dq := dq0) (bs := bs0) (off := 32)
    (by simp) rfl (by omega) ?_
  refine MProgOk.readMemN_ro_mem_at (base := r1) (dq := dq1) (bs := bs1) (off := 32)
    (by simp) rfl (by omega) ?_
  refine MProgOk.ret ?_
  simp only [rwRegionsOwn, emp_sepConj, sepConj_emp]
  exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
    (Entails.trans (sepConj_mono_left _ (pure_intro trivial)) (bupd_intro _))

/-! ## 7. `#guard_msgs` Negative Tests -/

/-- error: mprog_or_left: no disjunction (`∨ₛ`) found in `MProgOk` precondition -/
#guard_msgs in
example (callees : CalleeEnv) (A B : SepProp) :
    MProgOk callees [] (fun _ => ⌜False⌝) (MProg.ret ()) [] (A ∗ B) (fun _ _ => A ∗ B) := by
  mprog_or_left

/-- error: mprog_store_slice: could not match store address `base + 4#64` against any full `ptsTo` slice in `P` -/
#guard_msgs in
example (callees : CalleeEnv) (base : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 64) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.writeMem (base + 4#64) (Arm64.leBytes64 v) (MProg.ret ()))
      [] (ptsTo base .discarded bs) (fun _ _ => emp) := by
  mprog_store_slice

/-- error: mprog_load_byte_at: could not match load address `other + 4#64` against any `ptsTo` slice in `P` -/
#guard_msgs in
example (callees : CalleeEnv) (base other : BitVec 64) (bs : List (BitVec 8)) :
    MProgOk callees [] (fun _ => ⌜False⌝)
      (MProg.readMem16 (other + 4#64) fun _ => MProg.ret ())
      [] (ptsTo base .full bs) (fun _ _ => emp) := by
  mprog_load_slice

end VDec.Testing.MProgTheory
