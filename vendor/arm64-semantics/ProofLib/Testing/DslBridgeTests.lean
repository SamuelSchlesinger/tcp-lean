/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl
import ProofLib.Logic.DslBridge

/-!
# Regression Tests for `Specs.Dsl` & `ProofLib.Logic.DslBridge` (`ProofLib.Testing.DslBridgeTests`)

Verifies:
1. `Specs.Dsl.Heap ↔ AtomSep.GroundHeap` round-trip bijection and `Disjoint`/`Matches` transport;
2. `GroundPeel` instance synthesis across `ptsTo .full`, `ptsTo .discarded`, `ptsToUninit`,
   `ghostNatMapFrag .full`, `StackBelow`, `∗`, and `∃ₛ`;
3. Unified `c_spec` and `rust_spec` elaboration over ground `Specs.Dsl`:
   - outer Lean `def` binders + `fn% (...)` + optional `: ty` / `: (ret : ty)` + `∀ (...)` ghosts,
   - opt-in `SemType` clauses (`arg`, `ret`, `env`, `exists`, `caveat`) mixed with general Hoare
     clauses (`requires`, `preserves`, `ensures`, `returns`, `stack`),
   - non-reserved `arg` / `ret` / `env` identifiers inside `fn% (...)`,
   - `> 8` AAPCS64 stack-spilled arguments (`sp + (idx - 8) * 8`, including narrower scalars and
     fat-pointer slices crossing `x7`/stack),
   - negative `#guard_msgs` error checks for unknown `arg`, duplicate `arg`, and unnamed `ret`;
4. End-to-end `AtomSep.DslBridge.abiCallOk_to_subroutine_ok` lifting an abstract `AtomSep.AbiCallOk`
   into a ground `Specs.Dsl.subroutine_ok` contract;
5. OS- and ABI-parametric `Specs.Dsl.Core` bridge (`subroutine_ok_with`).
-/

set_option autoImplicit false

namespace ProofLib.Testing.DslBridgeTests

open Arm64 AtomSep AtomSep.DslBridge Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. Bijection & `GroundPeel` Instance Synthesis -/

example (h : Specs.Dsl.Heap) : ofGroundHeap (toGroundHeap h) = h :=
  ofGroundHeap_toGroundHeap h

example (g : GroundHeap) : toGroundHeap (ofGroundHeap g) = g :=
  toGroundHeap_ofGroundHeap g

example (a b c : BitVec 64) (bs ro : List (BitVec 8)) (γ : GName) (k : Nat) (v : List (BitVec 8))
    (sp : BitVec 64) (cap : Nat) :
    GroundPeel
      (ptsTo a .full bs ∗ ptsTo b .discarded ro ∗ ptsToUninit c 16 ∗
        ghostNatMapFrag γ k .full v ∗ StackBelow sp cap) :=
  inferInstance

example (a : BitVec 64) (bs : List (BitVec 8)) :
    GroundPeel (∃ₛ x : BitVec 64, ⌜x = a⌝ ∗ ptsTo x .full bs) :=
  inferInstance

/-! ## 2. Unified `c_spec` & `rust_spec` Elaboration -/

c_spec incU64CSpec fn% (x : u64) : u64 where
  returns (x + 1#64)

rust_spec optU64RustSpec fn% (x : u64) : RustAbi.optionU64 where
  returns (some (x + 1#64))

/-- Outer Lean binders (`{α : Type}`, `(inv : ...)`) + `fn% (...)` + `: (ret : ptr)` + `∀` ghosts +
    `arg`/`ret`/`env`/`exists`/`caveat` clauses in one unified `c_spec`. -/
c_spec refinedBufSpec
    {α : Type}
    (ty : SemType α)
    (envInv : Nat → State → Specs.Dsl.SepProp)
    fn% (src : ptr, dst : ptr, n : usize) : (ret : ptr)
    ∀ (x : α) (st : Nat) where
  arg src : ShrRef ty x
  arg dst : Uninit n.toNat ⇝ Bytes (List.replicate n.toNat 0#8)
  ret : Own U64Cell 1#64
  env envInv st s0 ⇝ envInv (st + 1) sf
  caveat [demo_bound] "illustrative refinement bound" : n.toNat ≤ 4096
  stack 128

example {α : Type} (ty : SemType α) (envInv : Nat → State → Specs.Dsl.SepProp)
    (src dst n : BitVec 64) (x : α) (st : Nat) (s0 : State) :
    (refinedBufSpec ty envInv).pre (src, dst, n, x, st) s0 =
      (⌜s0.readReg64 .x0 = src ∧ s0.readReg64 .x1 = dst ∧ s0.readReg64 .x2 = n ∧
          ty.pureWf src x ∧ n.toNat ≤ 4096⌝ ∗
        (ty.interp src x ∗ (memRegion dst n.toNat ∗ (envInv st s0 ∗ stackFrame s0 128)))) := rfl

example {α : Type} (ty : SemType α) (envInv : Nat → State → Specs.Dsl.SepProp)
    (src dst n : BitVec 64) (x : α) (st : Nat) (s0 sf : State) :
    (refinedBufSpec ty envInv).post (src, dst, n, x, st) s0 sf =
      (let ret := sf.readReg64 .x0
       ⌜Bytes.pureWf dst (List.replicate n.toNat 0#8) ∧ U64Cell.pureWf ret 1#64⌝ ∗
         (ty.interp src x ∗
           (Bytes.interp dst (List.replicate n.toNat 0#8) ∗
             (U64Cell.interp ret 1#64 ∗ (envInv (st + 1) sf ∗ stackFrame sf 128))))) := rfl

/-- `arg`, `ret`, and `env` are non-reserved and remain valid C parameter names in `fn% (...)`. -/
c_spec nonReservedNamesSpec fn% (arg : ptr, ret : ptr, env : u64) : u64 where
  requires arg ↦₆₄ env
  ensures ret ↦₆₄ env
  returns env

example (a r e : BitVec 64) (s0 : State) :
    nonReservedNamesSpec.pre (a, r, e) s0 =
      (⌜s0.readReg64 .x0 = a ∧ s0.readReg64 .x1 = r ∧ s0.readReg64 .x2 = e⌝ ∗ (a ↦₆₄ e)) := rfl

/-- `exists` binds a postcondition-only existential witness (`∃∗`) inside unified `c_spec`. -/
c_spec existsOutLenSpec fn% (outLen : ptr) : (rc : i32) where
  arg outLen : Uninit 8 ⇝ U64Cell written
  exists (written : BitVec 64)
  ensures_pure rc = 1#32 → written ≤ 64#64

example (outLen : BitVec 64) (s0 sf : State) :
    existsOutLenSpec.post outLen s0 sf =
      (let rc := (sf.readReg64 .x0).truncate 32
       ∃∗ (written : BitVec 64),
         ⌜U64Cell.pureWf outLen written ∧ (rc = 1#32 → written ≤ 64#64)⌝ ∗
           U64Cell.interp outLen written) := rfl

/-! ## 2b. `> 8` AAPCS64 Stack-Spilled Arguments -/

/-- 10-argument C function (`x0..x7` plus 2 stack-spilled 64-bit args at `sp` and `sp + 8`). -/
c_spec tenArgSealSpec
    fn% (ctx : ptr, out : ptr, outLen : ptr, maxOutLen : usize,
         nonce : ptr, nonceLen : usize,
         inp : ptr, inpLen : usize,
         ad : ptr, adLen : usize) : i32
    ∀ (pt adBytes : List (BitVec 8)) where
  arg inp : ShrRef Bytes pt
  arg ad : ShrRef Bytes adBytes
  requires_cond inpLen.toNat = pt.length ∧ adLen.toNat = adBytes.length
  returns 1#32

example (ctx out outLen maxOutLen nonce nonceLen inp inpLen ad adLen : BitVec 64)
    (pt adBytes : List (BitVec 8)) (s0 : State) :
    tenArgSealSpec.pre (ctx, out, outLen, maxOutLen, nonce, nonceLen, inp, inpLen, ad, adLen, pt, adBytes) s0 =
      (⌜s0.readReg64 .x0 = ctx ∧ s0.readReg64 .x1 = out ∧ s0.readReg64 .x2 = outLen ∧
          s0.readReg64 .x3 = maxOutLen ∧ s0.readReg64 .x4 = nonce ∧ s0.readReg64 .x5 = nonceLen ∧
          s0.readReg64 .x6 = inp ∧ s0.readReg64 .x7 = inpLen ∧
          Bytes.pureWf inp pt ∧ Bytes.pureWf ad adBytes ∧
          inpLen.toNat = pt.length ∧ adLen.toNat = adBytes.length⌝ ∗
        ((s0.sp ↦₆₄ ad) ∗ (((s0.sp + 8#64) ↦₆₄ adLen) ∗
          (Bytes.interp inp pt ∗ Bytes.interp ad adBytes)))) := rfl

example (ctx out outLen maxOutLen nonce nonceLen inp inpLen ad adLen : BitVec 64)
    (pt adBytes : List (BitVec 8)) (s0 sf : State) :
    tenArgSealSpec.post (ctx, out, outLen, maxOutLen, nonce, nonceLen, inp, inpLen, ad, adLen, pt, adBytes) s0 sf =
      (⌜(sf.readReg64 .x0).truncate 32 = 1#32⌝ ∗
        (memRegion sf.sp 8 ∗ (memRegion (sf.sp + 8#64) 8 ∗
          (Bytes.interp inp pt ∗ Bytes.interp ad adBytes)))) := rfl

/-- Narrower scalar (`u32`, `u8`) spilled to stack slots 8 and 9 carry value bytes + slot padding. -/
c_spec narrowSpillSpec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64,
         a4 : u64, a5 : u64, a6 : u64, a7 : u64,
         tag : u32, flag : u8) : u32 where
  returns tag

example (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 64) (tag : BitVec 32) (flag : BitVec 8) (s0 : State) :
    narrowSpillSpec.pre (a0, a1, a2, a3, a4, a5, a6, a7, tag, flag) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
          s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
          s0.readReg64 .x6 = a6 ∧ s0.readReg64 .x7 = a7⌝ ∗
        ((s0.sp ↦₃₂ tag) ∗ memRegion (s0.sp + 4#64) 4 ∗
          ((s0.sp + 8#64) ↦₈ flag) ∗ memRegion (s0.sp + 9#64) 7)) := rfl

/-- Fat-pointer `slice8` crossing `x7` (pointer) and stack slot 8 (length at `s0.sp`). -/
rust_spec sliceCrossSpillSpec
    fn% (a0 : u64, a1 : u64, a2 : u64, a3 : u64,
         a4 : u64, a5 : u64, a6 : u64, s : slice8) : usize where
  returns s.2

example (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (s : BitVec 64 × BitVec 64) (s0 : State) :
    sliceCrossSpillSpec.pre (a0, a1, a2, a3, a4, a5, a6, s) s0 =
      (⌜s0.readReg64 .x0 = a0 ∧ s0.readReg64 .x1 = a1 ∧ s0.readReg64 .x2 = a2 ∧
          s0.readReg64 .x3 = a3 ∧ s0.readReg64 .x4 = a4 ∧ s0.readReg64 .x5 = a5 ∧
          s0.readReg64 .x6 = a6 ∧ s0.readReg64 .x7 = s.1⌝ ∗
        (s0.sp ↦₆₄ s.2)) := rfl

/-! ## 2c. Negative `#guard_msgs` Regression Checks -/

/-- error: `arg bogus` does not name an ABI parameter of `fn% (...)` -/
#guard_msgs in
c_spec badUnknownArg fn% (p : ptr) where
  arg bogus : ShrRef U64Cell 0#64

/-- error: duplicate `arg` clause for 'p' -/
#guard_msgs in
c_spec badDupArg fn% (p : ptr) where
  arg p : ShrRef U64Cell 0#64
  arg p : ShrRef U64Cell 1#64

/-- error: `ret` clause requires a named return in the header, e.g. `: (ret : ptr)` -/
#guard_msgs in
c_spec badUnnamedRet fn% () : ptr where
  ret : Own U64Cell 0#64

/-! ## 3. End-to-End `AbiCallOk` → `Specs.Dsl.subroutine_ok` Bridge -/

/-- Lifting a stateless `AbiCallOk` returning `x0 + 1` into `Specs.Dsl.subroutine_ok` for
    `incU64CSpec`. -/
theorem incU64_abiCallOk_to_subroutine_ok
    {codeLoaded : Memory → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp} [SepPersistent ctx]
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false)
    (hctx : ∀ m, codeLoaded m → memPool m frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ }) :
    Specs.Dsl.subroutine_ok codeLoaded entry incU64CSpec := by
  refine abiCallOk_to_subroutine_ok hfrozen hctx ?_
  intro x s0 h_pre _haapcs hwf _hcode hpre_dsl hm_pre
  dsimp only [incU64CSpec, Specs.Dsl.SepProp.holds, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0⟩
  have hpre_at : GroundHoldsAt s0 (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    refine (GroundHoldsExact.to_holdsAt hwf.1 hwf.2
      ((toGroundHeap_matches_iff _ _).mpr hm_pre) GroundHoldsExact.emp).entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact pure_intro hx0
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb => ⌜rb.x0 = x⌝
      post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ },
    StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝,
    Nat.le_refl _, habi x, hpre_at, bupd_intro _,
    fun _ => inferInstance, ?_⟩
  intro sf h_post _hpc _hrun _hcs hpost_at
  have hpure : (MachineRegs.ofState sf).x0 = x + 1#64 :=
    GroundHoldsAt.pure_elim
      (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
  refine ⟨Specs.Dsl.Heap.empty,
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
  simp only [incU64CSpec, Specs.Dsl.SepProp.pure]
  exact ⟨trivial, hpure⟩

/-! ## 4. OS- & ABI-Parametric `Specs.Dsl.Core` Bridge (`subroutine_ok_with`) -/

/-- Mock non-Linux OS kernel extension (modeling e.g. Zircon handle-table state on `Mem Unit`). -/
structure MockZirconOs where
  liveHandles : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Pure OS-independent specification over `CpuState MockZirconOs Unit` (`Mem Unit`, zero Linux
    `WellFormedEntry` / `SigStateInv`), asserting `x0 ↦ x0 + 1` and preserving `s.os.liveHandles`. -/
def zirconIncCoreSpec : Specs.Dsl.SpecFor MockZirconOs Unit (BitVec 64) where
  pre  := fun x s0 => Specs.Dsl.SepProp.pure (s0.readReg64 Reg.x0 = x)
  post := fun x s0 sf =>
    Specs.Dsl.SepProp.pure (sf.readReg64 Reg.x0 = x + 1#64 ∧ sf.os = s0.os)

/-- Turnkey lifting of an `AbiCallOk (flavor := .fixedX18)` contract into
    `Specs.Dsl.subroutine_ok_with .fixedX18PreserveTpidr` over a non-Linux `CpuProgram MockZirconOs Unit`
    that traps on raw `SVC #0`, preserving `X18`, `TPIDR_EL0`, and `MockZirconOs` with zero
    `tpidrOwn` boilerplate in the `AbiSpec`. -/
theorem zirconInc_abiCallOk_to_subroutine_ok_core
    {prog : CpuProgram MockZirconOs Unit} {codeLoaded : Mem Unit → Prop} {entry : BitVec 64}
    {frozenDom : BitVec 64 → Bool} {ctx : AtomSep.SepProp}
    (hfrozen : ∀ m, codeLoaded m → ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.metaReadable a = true)
    (hctx : ∀ m, codeLoaded m → memPool (toLinuxMem m) frozenDom ⊢ |==> ctx)
    (habi : ∀ x : BitVec 64,
      AbiCallOk (fun _ => False) entry ctx
        { stackNeed := 0
          pre := fun rb => ⌜rb.x0 = x⌝
          post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ }
        .fixedX18) :
    Specs.Dsl.subroutine_ok_with .fixedX18PreserveTpidr prog codeLoaded entry
      zirconIncCoreSpec CoreSubroutineEntry := by
  refine abiCallOk_fixedX18_to_subroutine_ok_core (fun _ h _ => h) hfrozen hctx ?_
  intro x s0 h_pre _haapcs _hinv _hcode hpre_dsl _hm_pre
  dsimp only [zirconIncCoreSpec, Specs.Dsl.SepProp.pure] at hpre_dsl
  rcases hpre_dsl with ⟨rfl, hx0⟩
  have hexact : GroundHoldsExactBupd (toGroundHeap Specs.Dsl.Heap.empty)
      (StackBelow s0.sp 0 ∗ ⌜(MachineRegs.ofState s0).x0 = x⌝) := by
    rw [toGroundHeap_empty]
    refine GroundHoldsExactBupd.emp.entails ?_
    rw [stackBelow_zero, emp_sepConj]
    exact pure_intro hx0
  refine ⟨0,
    { stackNeed := 0
      pre := fun rb => ⌜rb.x0 = x⌝
      post := fun _ rb' => ⌜rb'.x0 = x + 1#64⌝ },
    Nat.le_refl _, habi x, hexact, fun _ => inferInstance, ?_⟩
  intro sf h_post _hpc _hrun hos _hccp hpost_at
  have hpure : (MachineRegs.ofState sf).x0 = x + 1#64 :=
    GroundHoldsAt.pure_elim
      (hpost_at.entails (by rw [stackBelow_zero, emp_sepConj]; exact Entails.refl _))
  refine ⟨Specs.Dsl.Heap.empty,
    ⟨fun _ _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ _ _ h => (nomatch h)⟩, ?_⟩
  exact ⟨rfl, hpure, hos⟩

-- Strict kernel axiom check: `zirconInc_abiCallOk_to_subroutine_ok_core` uses only standard
-- Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
/--
info: '_private.ProofLib.Testing.DslBridgeTests.0.ProofLib.Testing.DslBridgeTests.zirconInc_abiCallOk_to_subroutine_ok_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zirconInc_abiCallOk_to_subroutine_ok_core

-- Negative check: `abiCallOk_fixedX18_to_subroutine_ok_core` rejects a `.sysv` `AbiCallOk`
-- contract that may clobber platform register `X18`.
/--
error: Application type mismatch: The argument
  habi_sysv
has type
  AbiCallOk (fun x => False) entry ctx spec
but is expected to have type
  AbiCallOk (fun x => False) entry ctx spec AbiFlavor.fixedX18
in the application
  And.intro habi_sysv

Note: The following definitions were not unfolded because their definition is not exposed:
  AtomSep.pure ↦ 4
  Reaches ↦ 4
  AtomSep.sepExists ↦ 4
  AtomSep.sepConj ↦ 8
-/
#guard_msgs in
example {entry : BitVec 64} {ctx : AtomSep.SepProp} {spec : AbiSpec} {cap : Nat}
    (hcap : spec.stackNeed ≤ cap)
    (habi_sysv : AbiCallOk (fun _ => False) entry ctx spec)
    (hrest : True) :
    spec.stackNeed ≤ cap ∧ AbiCallOk (fun _ => False) entry ctx spec .fixedX18 ∧ True :=
  ⟨hcap, habi_sysv, hrest⟩

end ProofLib.Testing.DslBridgeTests
