/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
public import ProofLib.VDec.Extract.RWArray
public import ProofLib.BV.Addr
public import ProofLib.BV.Flags
public import ProofLib.Pure.Bytes
public import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus
import ProofLib.Sep.StackFrame
public meta import Lean
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.VDec.Extract.MonadicSound
public meta import ProofLib.VDec.Extract.MProgTheory
public meta import ProofLib.VDec.Extract.MonadicBridge
public meta import ProofLib.VDec.Extract.RWArray
public meta import ProofLib.Pure.Bytes
public meta import ProofLib.BV.Addr
public meta import ProofLib.BV.Flags

/-!
# Automated `MProgOk` Stepper, Fuel Peeler, & Multi-Region `RWArray` Framing (`VDec.Extract.MProgAuto`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: High-level proof automation for `MProgOk` goals, eliminating repetitive fuel-peeling,
  manual multi-region `RWArray` `readStateMem`/`writeRWRegions` boilerplate, manual `NoOvl` skip
  chaining, and ad-hoc branch/return/call wrappers:
  1. `mprog_peel_fuel [f]` and `mprog_unfold_fuel [f]`: Peel one step of fuel (`∃ k, fuel = k + 1`)
     or reuse an existing `f + 1` form, and cleanly unfold head `*FuelBlk*`, `*Scc*Run.eq_2`, and
     `*Blk*Step` definitions without expanding local `let` bindings.
  2. `mprog_rw_load` and `mprog_rw_store`: Multi-region `RWRegion` auto-framing over arbitrary
     cons-lists `parts.rw`, matching `addr` against `base` / `base + off` (via `bv_addr`),
     discharging `NoOvl` skips from local hypotheses, and stepping `readMem{,16,32,N}` / `writeMem`
     with typed `u8`/`u16`/`u32`/`u64`/`u128` `RWArray` hit lemmas.
  3. `mprog_steps [maxN]`: Unified bounded auto-stepper loop hoisting `let`s, normalizing binds,
     unpacking `⌜...⌝`/`∃ₛ` from `P`, and stepping `P`-backed, `ro`-backed, and `rw`-backed
     loads/stores until quiescent at `if`/`match`, calls, `ret`, or unresolved bounds.
  4. `mprog_branch [h]`, `mprog_open_inv`, `mprog_ret`, and `mprog_call_auto [spec]`:
     Branch splitting with condition normalization and dead-arm pruning, invariant/pure/existential
     opening, return closing via `sep_frame`, and ergonomic `doCall0`/`doCall1`/`doCall2` + raw
     `MProg.call` dispatch.
-/

set_option autoImplicit false

public section

namespace VDec.Extract

open Arm64 AtomSep VDec.IR VDec.Extract.RWArray

/-! ## 1. Reusable Multi-Region `RWArray`, `doCall`, & Structural Lemmas -/

theorem NoOvl.congr_len {b1 b2 : BitVec 64} {n1 n1' n2 n2' : Nat}
    (h : NoOvl b1 n1 b2 n2) (h1 : n1 = n1') (h2 : n2 = n2') :
    NoOvl b1 n1' b2 n2' := by
  subst h1; subst h2; exact h

theorem rwRegionsOwn_nil_eq : rwRegionsOwn [] = emp := rfl

theorem regionsOwn_nil_eq : regionsOwn [] = emp := rfl

theorem allocasUninit_nil_eq (ab : AllocaId → BitVec 64) (idx : Nat) :
    VDec.IR.allocasUninit ab [] idx = emp := rfl

theorem allocasToRWRegions_nil_eq (ab : AllocaId → BitVec 64) (idx : Nat) :
    allocasToRWRegions ab [] idx = [] := rfl

theorem bv_ofNat_lit_toNat {w n : Nat} :
    (OfNat.ofNat n : BitVec w).toNat = n % 2 ^ w :=
  BitVec.toNat_ofNat n w

theorem MProg.map_eq_bind {α β : Type} (f : α → β) (p : MProg α) :
    p.map f = p.bind (fun a => .ret (f a)) := rfl

theorem readStateMem_skip_noOvl (ro : List ReadRegion) {b1 b2 addr : BitVec 64}
    {obs1 : List (Option (BitVec 8))} {rest : List RWRegion} {n2 off : Nat} {w : MemWidth}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + w.bytes ≤ n2) :
    readStateMem ro ((b1, obs1) :: rest) addr w = readStateMem ro rest addr w := by
  unfold readStateMem
  rw [readRWRegions_skip_noOvl hno haddr hoff]

theorem readStateMem16_skip_noOvl (ro : List ReadRegion) {b1 b2 addr : BitVec 64}
    {obs1 : List (Option (BitVec 8))} {rest : List RWRegion} {n2 off : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + 16 ≤ n2) :
    readStateMem16 ro ((b1, obs1) :: rest) addr = readStateMem16 ro rest addr := by
  unfold readStateMem16
  rw [readRWRegions16_skip_noOvl hno haddr hoff]

theorem readStateMem32_skip_noOvl (ro : List ReadRegion) {b1 b2 addr : BitVec 64}
    {obs1 : List (Option (BitVec 8))} {rest : List RWRegion} {n2 off : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hoff : off + 32 ≤ n2) :
    readStateMem32 ro ((b1, obs1) :: rest) addr = readStateMem32 ro rest addr := by
  unfold readStateMem32
  rw [readRWRegions32_skip_noOvl hno haddr hoff]

theorem readStateMemN_skip_noOvl (ro : List ReadRegion) {b1 b2 addr : BitVec 64}
    {obs1 : List (Option (BitVec 8))} {rest : List RWRegion} {n2 off len : Nat}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hpos : 0 < len)
    (hoff : off + len ≤ n2) :
    readStateMemN ro ((b1, obs1) :: rest) addr len = readStateMemN ro rest addr len := by
  unfold readStateMemN
  rw [readRWRegionsN_skip_noOvl hno haddr hpos hoff]

theorem readStateMem_hit_head (ro : List ReadRegion) {base : BitVec 64}
    {obs : List (Option (BitVec 8))} {rest : List RWRegion} {off : Nat} {w : MemWidth}
    {bs : List (BitVec 8)}
    (hoffLt : off < 2 ^ 64)
    (hbnd : off + w.bytes ≤ obs.length)
    (hread : readOptBytes (readOptSlice obs off w.bytes) = some bs) :
    readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 off) w = some bs := by
  unfold readStateMem
  rw [readRWRegions_hit_head hoffLt hbnd hread]

theorem writeRWRegions_cons_skip_noOvl {b1 b2 addr : BitVec 64}
    {obs1 : List (Option (BitVec 8))} {rest rest' : List RWRegion}
    {n2 off : Nat} {patch : List (BitVec 8)}
    (hno : NoOvl b1 obs1.length b2 n2)
    (haddr : addr = b2 + BitVec.ofNat 64 off)
    (hpos : 0 < patch.length)
    (hoff : off + patch.length ≤ n2)
    (hrest : writeRWRegions rest addr patch = some rest') :
    writeRWRegions ((b1, obs1) :: rest) addr patch = some ((b1, obs1) :: rest') := by
  rw [writeRWRegions_skip_noOvl hno haddr hpos hoff, hrest]
  rfl

theorem readOptBytes_readOptSlice_map_some (bs : List (BitVec 8)) (off len : Nat) :
    readOptBytes (readOptSlice (bs.map some) off len) = some ((bs.drop off).take len) := by
  unfold readOptSlice
  rw [← List.map_drop, ← List.map_take, readOptBytes_map_some]

theorem readOptU8_writeOptSlice_disjoint {obs : List (Option (BitVec 8))}
    {off1 off2 : Nat} {patch : List (Option (BitVec 8))}
    (hbnd : off2 + patch.length ≤ obs.length)
    (hdisj : off1 + 1 ≤ off2 ∨ off2 + patch.length ≤ off1) :
    readOptU8 (writeOptSlice obs off2 patch) off1 = readOptU8 obs off1 := by
  unfold readOptU8
  rw [readOptSlice_writeOptSlice_disjoint hbnd hdisj]

theorem readOptU16_writeOptSlice_disjoint {obs : List (Option (BitVec 8))}
    {off1 off2 : Nat} {patch : List (Option (BitVec 8))}
    (hbnd : off2 + patch.length ≤ obs.length)
    (hdisj : off1 + 2 ≤ off2 ∨ off2 + patch.length ≤ off1) :
    readOptU16 (writeOptSlice obs off2 patch) off1 = readOptU16 obs off1 := by
  unfold readOptU16
  rw [readOptSlice_writeOptSlice_disjoint hbnd hdisj]

theorem readOptU32_writeOptSlice_disjoint {obs : List (Option (BitVec 8))}
    {off1 off2 : Nat} {patch : List (Option (BitVec 8))}
    (hbnd : off2 + patch.length ≤ obs.length)
    (hdisj : off1 + 4 ≤ off2 ∨ off2 + patch.length ≤ off1) :
    readOptU32 (writeOptSlice obs off2 patch) off1 = readOptU32 obs off1 := by
  unfold readOptU32
  rw [readOptSlice_writeOptSlice_disjoint hbnd hdisj]

theorem readOptU64_writeOptSlice_disjoint {obs : List (Option (BitVec 8))}
    {off1 off2 : Nat} {patch : List (Option (BitVec 8))}
    (hbnd : off2 + patch.length ≤ obs.length)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + patch.length ≤ off1) :
    readOptU64 (writeOptSlice obs off2 patch) off1 = readOptU64 obs off1 := by
  unfold readOptU64
  rw [readOptSlice_writeOptSlice_disjoint hbnd hdisj]

theorem readOptU128_writeOptSlice_disjoint {obs : List (Option (BitVec 8))}
    {off1 off2 : Nat} {patch : List (Option (BitVec 8))}
    (hbnd : off2 + patch.length ≤ obs.length)
    (hdisj : off1 + 16 ≤ off2 ∨ off2 + patch.length ≤ off1) :
    readOptU128 (writeOptSlice obs off2 patch) off1 = readOptU128 obs off1 := by
  unfold readOptU128
  rw [readOptSlice_writeOptSlice_disjoint hbnd hdisj]

theorem readOptU8_map_some_eq {v : BitVec 8} :
    readOptU8 ([v].map some) 0 = some v := rfl

theorem readOptU16_map_some_leBytes16 (v : BitVec 16) :
    readOptU16 ((Arm64.leBytes16 v).map some) 0 = some v := by
  unfold readOptU16
  rw [readOptBytes_readOptSlice_map_some]
  simp only [List.drop_zero,
    List.take_of_length_le (show (Arm64.leBytes16 v).length ≤ 2 by simp [Arm64.leBytes16]),
    Option.map_some, AtomSep.Pure.word16OfBytesLE_leBytes16]

theorem readOptU32_map_some_leBytes32 (v : BitVec 32) :
    readOptU32 ((Arm64.leBytes32 v).map some) 0 = some v := by
  unfold readOptU32
  rw [readOptBytes_readOptSlice_map_some]
  simp only [List.drop_zero,
    List.take_of_length_le (show (Arm64.leBytes32 v).length ≤ 4 by simp [Arm64.leBytes32]),
    Option.map_some, AtomSep.Pure.word32OfBytesLE_leBytes32]

theorem readOptU64_map_some_leBytes64 (v : BitVec 64) :
    readOptU64 ((Arm64.leBytes64 v).map some) 0 = some v := by
  unfold readOptU64
  rw [readOptBytes_readOptSlice_map_some]
  simp only [List.drop_zero,
    List.take_of_length_le (show (Arm64.leBytes64 v).length ≤ 8 by simp [Arm64.leBytes64]),
    Option.map_some, AtomSep.Pure.word64OfBytesLE_leBytes64]

theorem readOptU128_map_some_leBytes128 (v : BitVec 128) :
    readOptU128 ((Arm64.leBytes128 v).map some) 0 = some v := by
  unfold readOptU128
  rw [readOptBytes_readOptSlice_map_some]
  simp only [List.drop_zero,
    List.take_of_length_le (show (Arm64.leBytes128 v).length ≤ 16 by simp [Arm64.leBytes128, Arm64.leBytes64]),
    Option.map_some, AtomSep.Pure.word128OfBytesLE_leBytes128]

theorem readOptBytes_readOptSlice_writeOptSlice_same
    {obs : List (Option (BitVec 8))} {off : Nat} {patch : List (BitVec 8)}
    (hbnd : off + patch.length ≤ obs.length) :
    readOptBytes (readOptSlice (writeOptSlice obs off (patch.map some)) off patch.length) =
      some patch := by
  have hbnd' : off + (patch.map some).length ≤ obs.length := by
    simpa [List.length_map] using hbnd
  have hslice := readOptSlice_writeOptSlice_same hbnd'
  rw [List.length_map] at hslice
  rw [hslice, readOptBytes_map_some]

/-- Tail-call rule specialized to 0-return (`void`) `abiCallSpec argCount 0 calleeSpec`:
    automatically eliminates impossible non-empty return-value lists (`False.elim`) and exposes
    `calleeSpec.post (regsOfArgs args) {} ∗ R ⊢ |==> tailPost []` directly. -/
theorem MProgOk.tailCall_0 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {sym : SymId} {args : List Val} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {argCount : Nat} {calleeSpec : AbiSpec} {R : SepProp}
    (hcall : callees.hasCall sym (VDec.Lift.abiCallSpec argCount 0 calleeSpec))
    (hpre : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      |==> tailPreWith (VDec.Lift.abiCallPre calleeSpec argCount args) R tailReclaim)
    (hret : calleeSpec.post (VDec.Lift.regsOfArgs args) {} ∗ R ⊢ |==> tailPost []) :
    MProgOk callees ro tailPost (.tailCall sym args) rw P Q tailReclaim := by
  refine MProgOk.tailCall hcall hpre fun rv => ?_
  match rv with
  | [] => exact hret
  | _ :: _ => exact pure_sepConj_elim_left False.elim

/-- Tail-call rule specialized to 1-return (`x0`) `abiCallSpec argCount 1 calleeSpec`:
    automatically eliminates mismatched return-value lists (`False.elim`) and exposes
    `∀ r0, calleeSpec.post (regsOfArgs args) { x0 := r0 } ∗ R ⊢ |==> tailPost [.i64 r0]`. -/
theorem MProgOk.tailCall_1 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {sym : SymId} {args : List Val} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {argCount : Nat} {calleeSpec : AbiSpec} {R : SepProp}
    (hcall : callees.hasCall sym (VDec.Lift.abiCallSpec argCount 1 calleeSpec))
    (hpre : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      |==> tailPreWith (VDec.Lift.abiCallPre calleeSpec argCount args) R tailReclaim)
    (hret : ∀ r0 : BitVec 64,
      calleeSpec.post (VDec.Lift.regsOfArgs args) { x0 := r0 } ∗ R ⊢ |==> tailPost [.i64 r0]) :
    MProgOk callees ro tailPost (.tailCall sym args) rw P Q tailReclaim := by
  refine MProgOk.tailCall hcall hpre fun rv => ?_
  match rv with
  | [.i64 r0] => exact hret r0
  | [] | [.i32 _] | [.v128 _] | [.flags _] =>
      exact pure_sepConj_elim_left False.elim
  | a :: _ :: _ =>
      cases a <;> exact pure_sepConj_elim_left False.elim

/-- Tail-call rule specialized to 2-return (`x0, x1`) `abiCallSpec argCount 2 calleeSpec`. -/
theorem MProgOk.tailCall_2 {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {α : Type} {sym : SymId} {args : List Val} {rw : List RWRegion}
    {P : SepProp} {Q : α → List RWRegion → SepProp}
    {argCount : Nat} {calleeSpec : AbiSpec} {R : SepProp}
    (hcall : callees.hasCall sym (VDec.Lift.abiCallSpec argCount 2 calleeSpec))
    (hpre : rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢
      |==> tailPreWith (VDec.Lift.abiCallPre calleeSpec argCount args) R tailReclaim)
    (hret : ∀ r0 r1 : BitVec 64,
      calleeSpec.post (VDec.Lift.regsOfArgs args) { x0 := r0, x1 := r1 } ∗ R ⊢
        |==> tailPost [.i64 r0, .i64 r1]) :
    MProgOk callees ro tailPost (.tailCall sym args) rw P Q tailReclaim := by
  refine MProgOk.tailCall hcall hpre fun rv => ?_
  match rv with
  | [.i64 r0, .i64 r1] => exact hret r0 r1
  | [] => exact pure_sepConj_elim_left False.elim
  | [a] => cases a <;> exact pure_sepConj_elim_left False.elim
  | [.i32 _, _] | [.v128 _, _] | [.flags _, _]
  | [.i64 _, .i32 _] | [.i64 _, .v128 _] | [.i64 _, .flags _] =>
      exact pure_sepConj_elim_left False.elim
  | a :: b :: _ :: _ =>
      cases a <;> cases b <;> exact pure_sepConj_elim_left False.elim

/-! ## 2. Metaprogramming Core (`VDec.Extract.MProgAutoMeta`) -/

namespace MProgAutoMeta

open Lean Meta Elab Tactic

/-- Parsed fields of an `MProgOk` or `MProgOkCore` goal. -/
meta structure GoalParts where
  callees : Expr
  ro : Expr
  tailPost : Expr
  α : Expr
  p : Expr
  rw : Expr
  P : Expr
  Q : Expr
  tailReclaim : Expr

/-- Parse `MProgOk` / `MProgOkCore` from a goal type. -/
meta def parseGoal? (target : Expr) : Option GoalParts :=
  let t := target.cleanupAnnotations
  if t.isAppOfArity ``VDec.Extract.MProgOk 9 then
    let a := t.getAppArgs
    some ⟨a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!⟩
  else if t.isAppOfArity ``VDec.Extract.MProgOkCore 9 then
    let a := t.getAppArgs
    some ⟨a[0]!, a[1]!, a[2]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[3]!⟩
  else
    none

/-- Rebuild an `MProgOk` type from `GoalParts`. -/
meta def GoalParts.toExpr (parts : GoalParts) : Expr :=
  mkAppN (mkConst ``VDec.Extract.MProgOk)
    #[parts.callees, parts.ro, parts.tailPost, parts.α, parts.p,
      parts.rw, parts.P, parts.Q, parts.tailReclaim]

/-- Parse `MProgOk` / `MProgOkCore` from a goal type, unfolding only reducible (`abbrev`)
    head wrappers via `whnfR` without unfolding semireducible definitions. -/
meta def parseGoalR? (target : Expr) : MetaM (Option GoalParts) := do
  if let some parts := parseGoal? target then
    return some parts
  let tW := (← whnfR target.cleanupAnnotations).cleanupAnnotations
  return parseGoal? tW

/-- Extract an exact `Nat` literal from an expression (handles `OfNat.ofNat`, `Nat.zero`, `Nat.succ`). -/
meta partial def getNatLit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if let some n := e.rawNatLit? then some n
  else if e.isConstOf ``Nat.zero then some 0
  else if e.isAppOfArity ``Nat.succ 1 then (getNatLit? (e.getArg! 0)).map (· + 1)
  else if e.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (e.getArg! 1)
  else none

/-- Extract a constant `Nat` value from a `BitVec 64` literal (`OfNat.ofNat`, `BitVec.ofNat`,
    `BitVec.ofInt` of nonnegative int). -/
meta partial def getBv64NatLit? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``OfNat.ofNat 3 then
    getNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    getNatLit? (e.getArg! 1)
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    let i := (e.getArg! 1).cleanupAnnotations
    if i.isAppOfArity ``Int.ofNat 1 then getNatLit? (i.getArg! 0)
    else if i.isAppOfArity ``OfNat.ofNat 3 then getNatLit? (i.getArg! 1)
    else none
  else none

/-- Build `BitVec.ofNat 64 nExpr`. -/
meta def mkBv64OfNat (nExpr : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) nExpr

/-- Build `base + BitVec.ofNat 64 offNat`. -/
meta def mkBv64AddOfNat (base offNat : Expr) : Expr :=
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let hadd := mkApp (mkConst ``instHAdd [Level.zero]) bv64
    |>.app (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64))
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    bv64 bv64 bv64 hadd base (mkBv64OfNat offNat)

/-- Build `a + b` on `Nat`. -/
meta def mkNatAdd (a b : Expr) : Expr :=
  let natTy := mkConst ``Nat
  let hadd := mkApp2 (mkConst ``instHAdd [Level.zero]) natTy (mkConst ``instAddNat)
  mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
    natTy natTy natTy hadd a b

/-- Build `a - b` on `Nat`. -/
meta def mkNatSub (a b : Expr) : Expr :=
  let natTy := mkConst ``Nat
  let hsub := mkApp2 (mkConst ``instHSub [Level.zero]) natTy (mkConst ``instSubNat)
  mkApp6 (mkConst ``HSub.hSub [Level.zero, Level.zero, Level.zero])
    natTy natTy natTy hsub a b

/-- Build `a ≤ b` on `Nat`. -/
meta def mkNatLe (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LE.le [Level.zero]) (mkConst ``Nat) (mkConst ``instLENat) a b

/-- Build `a < b` on `Nat`. -/
meta def mkNatLt (a b : Expr) : Expr :=
  mkApp4 (mkConst ``LT.lt [Level.zero]) (mkConst ``Nat) (mkConst ``instLTNat) a b

/-- Build `2 ^ 64` as a `Nat` expression (`Nat.pow 2 64`, defeq to `2 ^ 64`). -/
meta def mkTwoPow64 : Expr :=
  mkApp2 (mkConst ``Nat.pow) (mkNatLit 2) (mkNatLit 64)

/-- Substring check helper. -/
meta def strContains (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Build `List.length` for `List (Option (BitVec 8))`. -/
meta def mkObsLen (obs : Expr) : Expr :=
  let optBv8 := mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
  mkApp2 (mkConst ``List.length [Level.zero]) optBv8 obs

/-- Build `List.length` for `List (BitVec 8)`. -/
meta def mkBytesLen (bs : Expr) : Expr :=
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  mkApp2 (mkConst ``List.length [Level.zero]) bv8 bs

/-- Build `BitVec.toNat` on `BitVec 64`. -/
meta def mkBv64ToNat (e : Expr) : Expr :=
  mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e

/-- Replace the `p` argument of an `MProgOk` goal using a proof `hp : p = p'`. -/
meta def replaceGoalProgWithEq (g : MVarId) (parts : GoalParts) (p' hp : Expr) : MetaM MVarId := do
  let target' := { parts with p := p' }.toExpr
  let mvar ← mkFreshExprSyntheticOpaqueMVar target'
  let eqProof ← withLocalDeclD `_p (mkApp (mkConst ``VDec.Extract.MProg) parts.α) fun pVar => do
    let motive ← mkLambdaFVars #[pVar] ({ parts with p := pVar }.toExpr)
    mkEqNDRec motive mvar (← mkEqSymm hp)
  g.assign eqProof
  return mvar.mvarId!

/-- Replace the `p` argument of an `MProgOk` goal with a definitionally equal `p'`. -/
meta def replaceGoalProgDefEq (g : MVarId) (parts : GoalParts) (p' : Expr) : MetaM MVarId := do
  let target' := { parts with p := p' }.toExpr
  g.change target'

/-- Pick a fresh, user-accessible local name (without macro scopes) not colliding with any
    existing local declaration (ignoring macro scopes on existing binders). -/
meta def getUnusedLocalName (base : Name) : MetaM Name := do
  let lctx ← getLCtx
  let isUsed (cand : Name) : Bool :=
    lctx.usesUserName cand ||
      lctx.any fun d => !d.isImplementationDetail && d.userName.eraseMacroScopes == cand
  if !isUsed base then
    return base
  let mut idx : Nat := 1
  while true do
    let cand := base.appendAfter s!"_{idx}"
    if !isUsed cand then
      return cand
    idx := idx + 1
  return base

/-- Strip any outer `Expr.mdata` annotations from the main goal so downstream tactics that match
    `MProgOk` syntactically (like `mprog_call` / `mprog_load`) never stumble on `let`-introduced mdata. -/
meta def stripGoalMData : TacticM Unit := do
  let g ← getMainGoal
  let target ← g.withContext do instantiateMVars (← g.getType)
  let clean := target.cleanupAnnotations
  if clean != target then
    let g' ← g.change clean
    replaceMainGoal [g']

/-- If the main goal is wrapped in an `@[reducible]` (`abbrev`) alias around `MProgOk` /
    `MProgOkCore`, unfold just that reducible head wrapper via `whnfR` and `change` the goal
    to the canonical `MProgOk ...` form so downstream tactics (`mprog_load`, `mprog_store`,
    `mprog_call`, `rw`, `getMProgOkProg?`) see `MProgOk` directly. Never unfolds semireducible
    definitions and leaves non-`MProgOk` goals untouched. -/
meta def unfoldMProgAbbrevGoal : TacticM Unit := do
  stripGoalMData
  let g ← getMainGoal
  let newTarget? ← g.withContext do
    let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
    if (parseGoal? target).isSome then
      return none
    let tW := (← whnfR target).cleanupAnnotations
    match parseGoal? tW with
    | some parts => return some parts.toExpr
    | none => return none
  if let some newTarget := newTarget? then
    let g' ← g.change newTarget
    replaceMainGoal [g']

/-! ### 2.1 Fuel Peeling & Targeted Head Unfolding (`mprog_peel_fuel` / `mprog_unfold_fuel`) -/

/-- Check if a `Nat` expression is already syntactically of the form `Nat.succ e` or `e + 1`. -/
meta def isAlreadySuccForm (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``Nat.succ 1 then true
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    getNatLit? (e.getArg! 5) == some 1
  else false

/-- Auto-detect the `Nat` fuel expression in the head call of an `MProg` expression `p`. -/
meta partial def findFuelExpr? (p : Expr) : MetaM (Option Expr) := do
  let p := p.cleanupAnnotations
  -- If `p` is a `bind`, inspect its left-hand operand first.
  if p.isAppOfArity ``VDec.Extract.MProg.bind 4 then
    if let some f ← findFuelExpr? (p.getArg! 2) then return some f
  else if p.isAppOfArity ``Bind.bind 6 then
    if let some f ← findFuelExpr? (p.getArg! 4) then return some f
  else if p.isAppOfArity ``SeqRight.seqRight 6 then
    if let some f ← findFuelExpr? (p.getArg! 4) then return some f
  -- Check struct projection `(sccRun ... fuel).blkN args...`.
  let fn := p.getAppFn
  let args := p.getAppArgs
  if let Expr.proj _ _ s := fn then
    if let some f ← findFuelExpr? s then return some f
  if let some c := fn.constName? then
    let env ← getEnv
    if env.isProjectionFn c && args.size > 0 then
      if let some f ← findFuelExpr? args[0]! then return some f
  -- Scan arguments of `p` for `Nat` arguments; prefer one whose name contains "fuel".
  let mut firstNat? : Option Expr := none
  let mut namedFuel? : Option Expr := none
  for a in args do
    let ty ← inferType a
    if ← isDefEq ty (mkConst ``Nat) then
      if firstNat?.isNone then firstNat? := some a
      if let Expr.fvar fv := a.cleanupAnnotations then
        let decl ← fv.getDecl
        let s := decl.userName.toString.toLower
        if strContains s "fuel" && namedFuel?.isNone then
          namedFuel? := some a
  return namedFuel?.orElse fun _ => firstNat?

/-- Peel one unit of fuel from a `Nat` expression `fuelExpr`.
    - Already `e + 1` / `Nat.succ e`: no-op.
    - Local non-`let` FVar `fuel`: `obtain ⟨f', rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩`.
    - Compound expression `e` (e.g. `k + 3 + extra`): rewrites `e = pred + 1` via `omega`. -/
meta def peelFuelCore (argId? : Option (TSyntax `ident)) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  let (fuelExpr, binderName?) ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let p? := (← parseGoalR? target).map (·.p)
    -- If user supplied an identifier, check whether it refers to an existing `Nat` local variable.
    if let some id := argId? then
      let lctx ← getLCtx
      let mut matchedFVar? : Option FVarId := none
      for decl in lctx do
        if !decl.isImplementationDetail && decl.userName == id.getId then
          if ← isDefEq decl.type (mkConst ``Nat) then
            matchedFVar? := some decl.fvarId
      if let some fv := matchedFVar? then
        return (Expr.fvar fv, none)
      else
        let some p := p?
          | throwError "mprog_peel_fuel: expected an `MProgOk` goal or existing `Nat` variable `{id}`"
        let some fe ← findFuelExpr? p
          | throwError "mprog_peel_fuel: could not find a `Nat` fuel argument in `{p}`"
        return (fe, some id.getId)
    else
      let some p := p?
        | throwError "mprog_peel_fuel: expected an `MProgOk` goal"
      let some fe ← findFuelExpr? p
        | throwError "mprog_peel_fuel: could not find a `Nat` fuel argument in `{p}`"
      return (fe, none)
  -- Already in `e + 1` or `Nat.succ e` form, or positive ground literal: nothing to peel!
  if isAlreadySuccForm fuelExpr then
    return
  if let some n := getNatLit? fuelExpr then
    if n > 0 then return
    throwError "mprog_peel_fuel: fuel is literally `0`"
  -- Case A: local FVar (non-`let`).
  if let Expr.fvar fv := fuelExpr.cleanupAnnotations then
    let isLet ← g.withContext do
      let decl ← fv.getDecl
      return decl.isLet
    if !isLet then
      let (fvName, freshNm) ← g.withContext do
        let decl ← fv.getDecl
        let base := binderName?.getD (Name.mkSimple (decl.userName.toString ++ "'"))
        let fresh ← getUnusedLocalName base
        return (decl.userName, fresh)
      let fvIdent := mkIdent fvName
      let newIdent := mkIdent freshNm
      let hExIdent := mkIdent (← g.withContext do mkFreshUserName `_hfuel_ex)
      let hEqIdent := mkIdent (← g.withContext do mkFreshUserName `_hfuel_eq)
      try
        evalTactic (← `(tactic|
          have $hExIdent:ident : ∃ k : Nat, $fvIdent:ident = k + 1 :=
            ⟨$fvIdent:ident - 1, by omega⟩;
          rcases $hExIdent:ident with ⟨$newIdent:ident, $hEqIdent:ident⟩;
          subst $hEqIdent:ident))
        return
      catch e =>
        throwError "mprog_peel_fuel: could not prove `{fvName} > 0` by `omega`:\n  {e.toMessageData}"
  -- Case B: compound `Nat` expression (or `let`-bound FVar).
  let (predExpr, hEqProof) ← g.withContext do
    let pred :=
      if fuelExpr.cleanupAnnotations.isAppOfArity ``HAdd.hAdd 6 then
        let lhs := fuelExpr.cleanupAnnotations.getArg! 4
        let rhs := fuelExpr.cleanupAnnotations.getArg! 5
        match getNatLit? rhs with
        | some c =>
            if c ≥ 2 then mkNatAdd lhs (mkNatLit (c - 1))
            else mkNatSub fuelExpr (mkNatLit 1)
        | none => mkNatSub fuelExpr (mkNatLit 1)
      else
        mkNatSub fuelExpr (mkNatLit 1)
    let rhs := mkNatAdd pred (mkNatLit 1)
    let eqTy ← mkEq fuelExpr rhs
    let mvar ← mkFreshExprSyntheticOpaqueMVar eqTy
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    try
      evalTactic (← `(tactic| omega))
    catch e =>
      setGoals savedGoals
      throwError "mprog_peel_fuel: could not prove `{fuelExpr} > 0` by `omega`:\n  {e.toMessageData}"
    let rem ← getGoals
    setGoals savedGoals
    if !rem.isEmpty then
      throwError "mprog_peel_fuel: could not prove `{fuelExpr} = {rhs}` by `omega`"
    return (pred, ← instantiateMVars mvar)
  if let some bn := binderName? then
    -- Bind a named variable `bn` via `obtain ⟨bn, h⟩ : ∃ k, fuelExpr = k + 1 := ⟨pred, hEqProof⟩`.
    let g ← getMainGoal
    let (newG, hName) ← g.withContext do
      let freshNm ← getUnusedLocalName bn
      let hNm ← mkFreshUserName `_hfuel_peel
      let (exTy, wit) ← withLocalDeclD `k (mkConst ``Nat) fun k => do
        let eqK ← mkEq fuelExpr (mkNatAdd k (mkNatLit 1))
        let lam ← mkLambdaFVars #[k] eqK
        let ex := mkApp2 (mkConst ``Exists [Level.succ Level.zero]) (mkConst ``Nat) lam
        let w := mkApp4 (mkConst ``Exists.intro [Level.succ Level.zero])
          (mkConst ``Nat) lam predExpr hEqProof
        return (ex, w)
      let (_, g1) ← (← g.assert hNm exTy wit).intro1P
      return (g1, (freshNm, hNm))
    replaceMainGoal [newG]
    let bnId := mkIdent hName.1
    let hId := mkIdent hName.2
    let hEqId := mkIdent (← mkFreshUserName `_hfuel_eq)
    evalTactic (← `(tactic|
      rcases $hId:ident with ⟨$bnId:ident, $hEqId:ident⟩;
      rw [$hEqId:ident];
      clear $hEqId:ident))
  else
    let g ← getMainGoal
    let hNm ← g.withContext do mkFreshUserName `_hfuel_eq
    let eqTy ← g.withContext do mkEq fuelExpr (mkNatAdd predExpr (mkNatLit 1))
    let (_, g1) ← (← g.assert hNm eqTy hEqProof).intro1P
    replaceMainGoal [g1]
    let hId := mkIdent hNm
    evalTactic (← `(tactic| rw [$hId:ident]; clear $hId:ident))

/-- Name helper for `VDec.Extract.doCall{0,1,2}` (from `MonadicRefines`, resolved dynamically
    by name so `MProgAuto` stays lean without forcing `MonadicRefines` into every import cone). -/
meta def isTypedDoCallName (c : Name) : Bool :=
  c == `VDec.Extract.doCall0 ||
  c == `VDec.Extract.doCall1 ||
  c == `VDec.Extract.doCall2

/-- Check if a constant name is a primitive `MProg` / control head where fuel unfolding must stop. -/
meta def isMProgStopHead (c : Name) : Bool :=
  c == ``VDec.Extract.MProg.ret ||
  c == ``VDec.Extract.MProg.fail ||
  c == ``VDec.Extract.MProg.bind ||
  c == ``VDec.Extract.MProg.map ||
  c == ``VDec.Extract.MProg.undef64 ||
  c == ``VDec.Extract.MProg.undef64M ||
  c == ``VDec.Extract.MProg.readMem ||
  c == ``VDec.Extract.MProg.load ||
  c == ``VDec.Extract.MProg.readMem16 ||
  c == ``VDec.Extract.MProg.load16 ||
  c == ``VDec.Extract.MProg.readMem32 ||
  c == ``VDec.Extract.MProg.load32 ||
  c == ``VDec.Extract.MProg.readMemN ||
  c == ``VDec.Extract.MProg.loadN ||
  c == ``VDec.Extract.MProg.writeMem ||
  c == ``VDec.Extract.MProg.store ||
  c == ``VDec.Extract.MProg.readAtomic ||
  c == ``VDec.Extract.MProg.loadAtomic ||
  c == ``VDec.Extract.MProg.writeAtomic ||
  c == ``VDec.Extract.MProg.storeAtomic ||
  c == ``VDec.Extract.MProg.atomicRmwOp ||
  c == ``VDec.Extract.MProg.atomicRmw ||
  c == ``VDec.Extract.MProg.casOp ||
  c == ``VDec.Extract.MProg.cas ||
  c == ``VDec.Extract.MProg.stxrOp ||
  c == ``VDec.Extract.MProg.stxr ||
  c == ``VDec.Extract.MProg.call ||
  c == ``VDec.Extract.MProg.doCall ||
  c == ``VDec.Extract.MProg.callIndirect ||
  c == ``VDec.Extract.MProg.doCallIndirect ||
  c == ``VDec.Extract.MProg.callIndirectSret ||
  c == ``VDec.Extract.MProg.doCallIndirectSret ||
  c == ``VDec.Extract.MProg.tailCall ||
  c == ``VDec.Extract.MProg.tailCallIndirect ||
  c == ``VDec.Extract.MProg.callNoRet ||
  isTypedDoCallName c ||
  c == ``Bind.bind ||
  c == ``SeqRight.seqRight ||
  c == ``Pure.pure ||
  c == ``ite ||
  c == ``dite ||
  c == ``cond

/-- Check if a name looks like a decompiled fuel/block/SCC helper definition. -/
meta def isFuelOrBlockDefName (c : Name) : Bool :=
  let s := c.toString
  strContains s "Fuel" || strContains s "Scc" ||
  strContains s "Blk" || s.endsWith "Step"

/-- Rewrite the program expression `p` at the head using a single targeted `Simp` pass
    with `zetaDelta := false` (so local `let`s are never expanded) and an explicit list of
    equational lemmas / declarations to unfold. -/
meta def simpProgHead (p : Expr) (lemmas : Array Name) (unfolds : Array Name) :
    MetaM (Option (Expr × Expr)) := do
  let mut thms : SimpTheorems := {}
  for l in lemmas do
    thms ← thms.addConst l
  for u in unfolds do
    thms ← thms.addDeclToUnfold u
  let cfg : Simp.Config := {
    zeta := true
    zetaDelta := false
    beta := true
    eta := false
    iota := true
    proj := true
    decide := false
    maxSteps := 2000
  }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← Simp.main p ctx
  if r.expr == p then
    return none
  let hp ← match r.proof? with
    | some prf => pure prf
    | none => mkEqRefl p
  return some (r.expr, hp)

/-- Try rewriting the program `p` using one of `eqns` via `MVarId.rewrite` (which uses `default`
    transparency and matches `f + 1` against `Nat.succ f`), then reduce beta/proj/local-inline-`let`
    without unfolding context `let`s (`zetaDelta := false`). -/
meta def tryRewriteProgWithEqns (g : MVarId) (parts : GoalParts) (eqns : Array Name)
    (unfolds : Array Name := #[]) : MetaM (Option MVarId) := do
  let p := parts.p
  for eqn in eqns.reverse do
    try
      let r ← g.rewrite p (mkConst eqn) (symm := false)
      if r.eNew != p && r.mvarIds.isEmpty then
        -- Reduce projection / inline-`let` / beta on `r.eNew` ONLY (`zetaDelta := false`).
        let (pFinal, hFinal) ← match ← simpProgHead r.eNew #[] unfolds with
          | some (p', hp') => pure (p', ← mkEqTrans r.eqProof hp')
          | none => pure (r.eNew, r.eqProof)
        return some (← replaceGoalProgWithEq g parts pFinal hFinal)
    catch _ =>
      pure ()
  return none

/-- Perform up to `maxSteps` targeted head unfoldings on an `MProgOk` goal's program `p`
    (peeling fuel first). Unfolds `*FuelBlk*`, `*Scc*Run.eq_2`, `*Blk*Step`, and recursive
    fuel-indexed `MProg` definitions cleanly without touching `P`, `Q`, or local `let`s. -/
meta def unfoldFuelCore (argId? : Option (TSyntax `ident)) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  peelFuelCore argId?
  let mut steps : Nat := 0
  let maxSteps : Nat := 6
  while steps < maxSteps do
    steps := steps + 1
    let g ← getMainGoal
    let nextG? ← g.withContext do
      let target ← instantiateMVars (← g.getType)
      let some parts := parseGoal? target | return none
      let p := parts.p.cleanupAnnotations
      if p.isLet then return none
      let fn := p.getAppFn
      let args := p.getAppArgs
      let env ← getEnv
      -- Case 1: struct projection `(sccRun ... (f + 1)).blkN args...`
      let projTarget? : Option (Option Name × Expr) :=
        match fn with
        | Expr.proj _ _ s => some (none, s)
        | _ =>
          match fn.constName? with
          | some c =>
              if env.isProjectionFn c && args.size > 0 then some (some c, args[0]!)
              else none
          | none => none
      if let some (projFn?, s) := projTarget? then
        if let some sccConst := s.cleanupAnnotations.getAppFn.constName? then
          let eqns := (← getEqnsFor? sccConst).getD #[]
          if !eqns.isEmpty then
            let unfolds := match projFn? with | some pf => #[pf] | none => #[]
            if let some g' ← tryRewriteProgWithEqns g parts eqns unfolds then
              return some g'
      -- Case 2: head constant `c`
      let some c := fn.constName? | return none
      if isMProgStopHead c then return none
      if isMatcherCore env c then return none
      -- Prefer generated equational lemmas `c.eq_*` for pattern-matching fuel functions.
      let eqns := (← getEqnsFor? c).getD #[]
      if eqns.size ≥ 2 then
        if let some g' ← tryRewriteProgWithEqns g parts eqns #[] then
          return some g'
      -- Otherwise, try single-step head `unfoldDefinition?` if it's the initial call or a fuel/block/step def.
      if steps == 1 || isFuelOrBlockDefName c then
        if let some (.defnInfo _) := env.find? c then
          if let some p' ← unfoldDefinition? p then
            if p' != p then
              return some (← replaceGoalProgDefEq g parts p')
      return none
    match nextG? with
    | some g' => replaceMainGoal [g']
    | none => break
  -- Normalize any head `Bind.bind` / `SeqRight.seqRight` / `Pure.pure` / `MProg.bind_assoc`
  -- exposed by unfolding `*FuelBlk*` / `*Scc*Run` / `*Blk*Step`.
  let mut normGuard : Nat := 16
  while normGuard > 0 do
    normGuard := normGuard - 1
    let g ← getMainGoal
    let target ← g.withContext do instantiateMVars (← g.getType)
    let some parts := parseGoal? target | break
    let pc := parts.p.cleanupAnnotations
    match pc.getAppFn.constName? with
    | some ``Bind.bind =>
        evalTactic (← `(tactic| rw [MProg.bind_eq]))
    | some ``SeqRight.seqRight =>
        evalTactic (← `(tactic| rw [MProg.seqRight_eq]))
    | some ``Pure.pure =>
        evalTactic (← `(tactic| rw [MProg.pure_eq]))
    | some ``VDec.Extract.MProg.map =>
        evalTactic (← `(tactic| rw [VDec.Extract.MProg.map_eq_bind]))
    | some ``VDec.Extract.MProg.bind =>
        let bArgs := pc.getAppArgs
        if bArgs.size ≥ 4 then
          match (bArgs[2]!).cleanupAnnotations.getAppFn.constName? with
          | some ``Bind.bind =>
              evalTactic (← `(tactic| (rw [MProg.bind_eq]; rw [MProg.bind_assoc])))
          | some ``SeqRight.seqRight =>
              evalTactic (← `(tactic| (rw [MProg.seqRight_eq]; rw [MProg.bind_assoc])))
          | some ``VDec.Extract.MProg.bind =>
              evalTactic (← `(tactic| rw [MProg.bind_assoc]))
          | _ => break
        else
          break
    | _ => break

/-! ### 2.2 Multi-Region `RWArray` Auto-Framing (`mprog_rw_load` / `mprog_rw_store`) -/

/-- Parsed element of a `parts.rw : List RWRegion` cons-list. -/
meta structure ParsedRWRegion where
  rawElem : Expr
  base : Expr
  obs : Expr

meta instance : Inhabited ParsedRWRegion := ⟨⟨default, default, default⟩⟩

/-- Extract `(base, obs)` from a single `RWRegion` expression (`(b, o)`, `RWRegion.init`,
    `RWRegion.uninit`, or opaque `r` as `(r.1, r.2)`). -/
meta def parseRWRegionElem (elem : Expr) : ParsedRWRegion :=
  let e := elem.cleanupAnnotations
  if e.isAppOfArity ``Prod.mk 4 then
    ⟨elem, e.getArg! 2, e.getArg! 3⟩
  else if e.isAppOfArity ``VDec.Extract.RWRegion.init 2 then
    let b := e.getArg! 0
    let bs := e.getArg! 1
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let optBv8 := mkApp (mkConst ``Option [Level.zero]) bv8
    let someFn := mkApp (mkConst ``Option.some [Level.zero]) bv8
    let obs := mkApp4 (mkConst ``List.map [Level.zero, Level.zero]) bv8 optBv8 someFn bs
    ⟨elem, b, obs⟩
  else if e.isAppOfArity ``VDec.Extract.RWRegion.uninit 2 then
    let b := e.getArg! 0
    let len := e.getArg! 1
    let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
    let optBv8 := mkApp (mkConst ``Option [Level.zero]) bv8
    let noneVal := mkApp (mkConst ``Option.none [Level.zero]) bv8
    let obs := mkApp3 (mkConst ``List.replicate [Level.zero]) optBv8 len noneVal
    ⟨elem, b, obs⟩
  else
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let optList := mkApp (mkConst ``List [Level.zero])
      (mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)))
    let b := mkApp3 (mkConst ``Prod.fst [Level.zero, Level.zero]) bv64 optList elem
    let o := mkApp3 (mkConst ``Prod.snd [Level.zero, Level.zero]) bv64 optList elem
    ⟨elem, b, o⟩

/-- Split a `List RWRegion` cons-list into its leading elements and remaining tail. -/
meta partial def parseRWRegionList (rw : Expr) : Array ParsedRWRegion × Expr :=
  let e := rw.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 then
    let hd := parseRWRegionElem (e.getArg! 1)
    let (rest, tail) := parseRWRegionList (e.getArg! 2)
    (#[hd] ++ rest, tail)
  else
    (#[], rw)

/-- Rebuild a `List RWRegion` from an array of element expressions and a tail. -/
meta def rebuildRWRegionList (elems : Array Expr) (tail : Expr) : Expr :=
  let rwTy := mkConst ``VDec.Extract.RWRegion
  elems.foldr (init := tail) fun elem acc =>
    mkApp3 (mkConst ``List.cons [Level.zero]) rwTy elem acc

/-- Try to prove `lhs = rhs` for `BitVec 64` using `isDefEq`, `bv_addr`, or `BitVec.ofNat_toNat` + `bv_addr`. -/
meta def tryProveBv64Eq? (lhs rhs : Expr) : TacticM (Option Expr) := do
  if ← isDefEq lhs rhs then
    return some (← mkEqRefl lhs)
  let saved ← Tactic.saveState
  try
    let eqTy ← mkEq lhs rhs
    let mvar ← mkFreshExprSyntheticOpaqueMVar eqTy
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| first
      | rfl
      | assumption
      | bv_addr
      | (simp only [BitVec.ofNat_toNat]; bv_addr)
      | (simp only [BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc, BitVec.ofNat_toNat];
         first | rfl | bv_addr | ac_rfl)))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      return some (← instantiateMVars mvar)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Convert a `BitVec 64` offset expression into a clean `Nat` expression `off` such that
    `BitVec.ofNat 64 off = rem`. -/
meta partial def bv64OffsetToNat (rem : Expr) : Expr :=
  let e := rem.cleanupAnnotations
  if let some n := getBv64NatLit? e then
    mkNatLit n
  else if e.isAppOfArity ``BitVec.ofNat 2 then
    e.getArg! 1
  else if e.isAppOfArity ``HAdd.hAdd 6 then
    let l := e.getArg! 4
    let r := e.getArg! 5
    match getBv64NatLit? l, getBv64NatLit? r with
    | some nl, some nr => mkNatLit ((nl + nr) % (2 ^ 64))
    | _, _ =>
        -- Handle `BitVec.ofNat 64 k + c#64` or `c#64 + BitVec.ofNat 64 k`
        if l.cleanupAnnotations.isAppOfArity ``BitVec.ofNat 2 then
          match getBv64NatLit? r with
          | some nr => mkNatAdd (l.cleanupAnnotations.getArg! 1) (mkNatLit nr)
          | none => mkBv64ToNat e
        else if r.cleanupAnnotations.isAppOfArity ``BitVec.ofNat 2 then
          match getBv64NatLit? l with
          | some nl => mkNatAdd (mkNatLit nl) (r.cleanupAnnotations.getArg! 1)
          | none => mkBv64ToNat e
        else
          mkBv64ToNat e
  else
    mkBv64ToNat e

/-- Collect additive terms of a `BitVec 64` expression (chasing local `let` values). -/
meta partial def collectBv64AddTerms (e : Expr) (depth : Nat := 8) : MetaM (Array Expr) := do
  if depth == 0 then return #[e]
  let e := e.cleanupAnnotations
  if let Expr.fvar fv := e then
    let decl ← fv.getDecl
    if let some v := decl.value? then
      return ← collectBv64AddTerms v (depth - 1)
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let l ← collectBv64AddTerms (e.getArg! 4) (depth - 1)
    let r ← collectBv64AddTerms (e.getArg! 5) (depth - 1)
    return l ++ r
  return #[e]

/-- Sum an array of `BitVec 64` terms (defaulting to `0#64` when empty). -/
meta def sumBv64Terms (terms : Array Expr) : Expr :=
  if terms.isEmpty then
    mkBv64OfNat (mkNatLit 0)
  else
    let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
    let hadd := mkApp (mkConst ``instHAdd [Level.zero]) bv64
      |>.app (mkApp (mkConst ``BitVec.instAdd) (mkNatLit 64))
    terms.foldl (init := terms[0]!) (start := 1) fun acc t =>
      mkApp6 (mkConst ``HAdd.hAdd [Level.zero, Level.zero, Level.zero])
        bv64 bv64 bv64 hadd acc t

/-- Try to match `addr` against `base + BitVec.ofNat 64 off`, returning `(off, haddr)`. -/
meta def matchAddrToBase? (addr base : Expr) : TacticM (Option (Expr × Expr)) := do
  -- Fast path 1: `addr` is defeq to `base` -> offset 0.
  if ← isDefEq addr base then
    let off0 := mkNatLit 0
    if let some h ← tryProveBv64Eq? addr (mkBv64AddOfNat base off0) then
      return some (off0, h)
  -- Path 2: Decompose additive terms of `addr` (including chasing `let`s) and check if `base` is a summand.
  let terms ← collectBv64AddTerms addr
  let mut matchIdx? : Option Nat := none
  for i in [0 : terms.size] do
    if ← isDefEq terms[i]! base then
      matchIdx? := some i
      break
  if let some idx := matchIdx? then
    let mut remTerms : Array Expr := #[]
    for i in [0 : terms.size] do
      if i != idx then remTerms := remTerms.push terms[i]!
    let offNat :=
      if remTerms.isEmpty then mkNatLit 0
      else bv64OffsetToNat (sumBv64Terms remTerms)
    if let some h ← tryProveBv64Eq? addr (mkBv64AddOfNat base offNat) then
      return some (offNat, h)
  -- Path 3: Check local equality hypotheses `h : addr = rhs` (or `rhs = addr`).
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let candidate? ←
        if ← isDefEq lhs addr then pure (some rhs)
        else if ← isDefEq rhs addr then pure (some lhs)
        else pure none
      if let some cand := candidate? then
        let cTerms ← collectBv64AddTerms cand
        let mut cIdx? : Option Nat := none
        for i in [0 : cTerms.size] do
          if ← isDefEq cTerms[i]! base then
            cIdx? := some i
            break
        if let some idx := cIdx? then
          let mut remTerms : Array Expr := #[]
          for i in [0 : cTerms.size] do
            if i != idx then remTerms := remTerms.push cTerms[i]!
          let offNat :=
            if remTerms.isEmpty then mkNatLit 0
            else bv64OffsetToNat (sumBv64Terms remTerms)
          if let some h ← tryProveBv64Eq? addr (mkBv64AddOfNat base offNat) then
            return some (offNat, h)
  return none

/-- Try to close an `obs.length` / bounds / arithmetic `Nat` goal via targeted length lemmas + `omega` / `bv_addr`. -/
meta def tryCloseNatGoal (g : MVarId) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    let savedGoals ← getGoals
    setGoals [g]
    evalTactic (← `(tactic| first
      | assumption
      | rfl
      | decide
      | omega
      | (simp only [
            VDec.Extract.RWArray.writeOptU8_length,
            VDec.Extract.RWArray.writeOptU16_length,
            VDec.Extract.RWArray.writeOptU32_length,
            VDec.Extract.RWArray.writeOptU64_length,
            VDec.Extract.RWArray.writeOptU128_length,
            VDec.Extract.writeOptSlice_length,
            AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice,
            Arm64.leBytes16, Arm64.leBytes32, Arm64.leBytes64, Arm64.leBytes128,
            Arm64.MemWidth.bytes,
            List.length_cons, List.length_nil, List.length_append,
            List.length_map, List.length_replicate, List.length_take, List.length_drop,
            Nat.zero_add, Nat.add_zero] <;>
         first | rfl | decide | omega | bv_addr | bv_omega)
      | bv_addr
      | bv_omega))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Prove `obs.length = obsInner.length` (or simplify `obs.length` through arbitrarily nested
    `writeOptU*` / `writeOptSlice` writes, discharging each write's bound against `innerLen`). -/
meta partial def simplifyObsLenEq? (obs : Expr) : TacticM (Expr × Expr) := do
  let lenE := mkObsLen obs
  let e := obs.cleanupAnnotations
  let proveBoundViaInner (off wExpr innerLen hInner : Expr) : TacticM (Option Expr) := do
    let bndSimpTy := mkNatLe (mkNatAdd off wExpr) innerLen
    let mvar ← mkFreshExprSyntheticOpaqueMVar bndSimpTy
    if ← tryCloseNatGoal mvar.mvarId! then
      let hSimp ← instantiateMVars mvar
      let motive ← withLocalDeclD `_n (mkConst ``Nat) fun n =>
        mkLambdaFVars #[n] (mkNatLe (mkNatAdd off wExpr) n)
      return some (← mkEqNDRec motive hSimp (← mkEqSymm hInner))
    return none
  -- `writeOptU8/16/32/64/128 inner off v`
  let checkWriteU (fnName lenThm : Name) (w : Nat) : TacticM (Option (Expr × Expr)) := do
    if e.isAppOfArity fnName 3 then
      let inner := e.getArg! 0
      let off := e.getArg! 1
      let v := e.getArg! 2
      let (innerLen, hInner) ← simplifyObsLenEq? inner
      if let some hbnd ← proveBoundViaInner off (mkNatLit w) innerLen hInner then
        let hStep := mkApp4 (mkConst lenThm) inner off v hbnd
        let hFull ← mkEqTrans hStep hInner
        return some (innerLen, hFull)
    return none
  if let some r ← checkWriteU ``VDec.Extract.RWArray.writeOptU8 ``VDec.Extract.RWArray.writeOptU8_length 1 then return r
  if let some r ← checkWriteU ``VDec.Extract.RWArray.writeOptU16 ``VDec.Extract.RWArray.writeOptU16_length 2 then return r
  if let some r ← checkWriteU ``VDec.Extract.RWArray.writeOptU32 ``VDec.Extract.RWArray.writeOptU32_length 4 then return r
  if let some r ← checkWriteU ``VDec.Extract.RWArray.writeOptU64 ``VDec.Extract.RWArray.writeOptU64_length 8 then return r
  if let some r ← checkWriteU ``VDec.Extract.RWArray.writeOptU128 ``VDec.Extract.RWArray.writeOptU128_length 16 then return r
  if e.isAppOfArity ``VDec.Extract.writeOptSlice 3 then
    let inner := e.getArg! 0
    let off := e.getArg! 1
    let patch := e.getArg! 2
    let (innerLen, hInner) ← simplifyObsLenEq? inner
    if let some hbnd ← proveBoundViaInner off (mkObsLen patch) innerLen hInner then
      let hStep := mkApp4 (mkConst ``VDec.Extract.writeOptSlice_length) inner patch off hbnd
      let hFull ← mkEqTrans hStep hInner
      return (innerLen, hFull)
  return (lenE, ← mkEqRefl lenE)

/-- Prove `bs.length = bsInner.length` through arbitrarily nested `AtomSep.Pure.writeSlice` writes,
    discharging each write's bound against `innerLen` via `AtomSep.Pure.writeSlice_length`. -/
meta partial def simplifyBytesLenEq? (bs : Expr) : TacticM (Expr × Expr) := do
  let lenE := mkBytesLen bs
  let e := bs.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.Pure.writeSlice 3 then
    let inner := e.getArg! 0
    let off := e.getArg! 1
    let patch := e.getArg! 2
    let (innerLen, hInner) ← simplifyBytesLenEq? inner
    let patchLen := mkBytesLen patch
    let bndSimpTy := mkNatLe (mkNatAdd off patchLen) innerLen
    let mvar ← mkFreshExprSyntheticOpaqueMVar bndSimpTy
    if ← tryCloseNatGoal mvar.mvarId! then
      let hSimp ← instantiateMVars mvar
      let motive ← withLocalDeclD `_n (mkConst ``Nat) fun n =>
        mkLambdaFVars #[n] (mkNatLe (mkNatAdd off patchLen) n)
      let hbnd ← mkEqNDRec motive hSimp (← mkEqSymm hInner)
      let hStep := mkApp4 (mkConst ``AtomSep.Pure.writeSlice_length) inner off patch hbnd
      let hFull ← mkEqTrans hStep hInner
      return (innerLen, hFull)
  return (lenE, ← mkEqRefl lenE)

/-- Try to close `lhs < bs.length` (`isLt = true`) or `lhs ≤ bs.length` (`isLt = false`),
    peeling arbitrarily nested `AtomSep.Pure.writeSlice` layers via `simplifyBytesLenEq?`. -/
meta def tryProveBytesBound? (isLt : Bool) (lhs bs : Expr) : TacticM (Option Expr) := do
  let mkRel (n : Expr) := if isLt then mkNatLt lhs n else mkNatLe lhs n
  let bndMV ← mkFreshExprSyntheticOpaqueMVar (mkRel (mkBytesLen bs))
  if ← tryCloseNatGoal bndMV.mvarId! then
    return some (← instantiateMVars bndMV)
  let (simpLen, hBs) ← simplifyBytesLenEq? bs
  let simpMV ← mkFreshExprSyntheticOpaqueMVar (mkRel simpLen)
  if ← tryCloseNatGoal simpMV.mvarId! then
    let hSimp ← instantiateMVars simpMV
    let motive ← withLocalDeclD `_n (mkConst ``Nat) fun n =>
      mkLambdaFVars #[n] (mkRel n)
    return some (← mkEqNDRec motive hSimp (← mkEqSymm hBs))
  return none

/-- Try to prove `n1 = obs.length` using `simplifyObsLenEq?` + `tryCloseNatGoal`. -/
meta def tryProveLenEq? (lhs obs : Expr) : TacticM (Option Expr) := do
  let targetTy ← mkEq lhs (mkObsLen obs)
  let mvar ← mkFreshExprSyntheticOpaqueMVar targetTy
  if ← tryCloseNatGoal mvar.mvarId! then
    return some (← instantiateMVars mvar)
  let (simpLen, hObs) ← simplifyObsLenEq? obs
  let eq1Ty ← mkEq lhs simpLen
  let mvar1 ← mkFreshExprSyntheticOpaqueMVar eq1Ty
  if ← tryCloseNatGoal mvar1.mvarId! then
    let h1 ← instantiateMVars mvar1
    let hFull ← mkEqTrans h1 (← mkEqSymm hObs)
    return some hFull
  return none

/-- Try to close `off + w ≤ obs.length` (using `simplifyObsLenEq?` first when `obs` has nested writes). -/
meta def tryProveObsBound? (off lenExpr obs : Expr) : TacticM (Option Expr) := do
  let bndTy := mkNatLe (mkNatAdd off lenExpr) (mkObsLen obs)
  let mvar ← mkFreshExprSyntheticOpaqueMVar bndTy
  if ← tryCloseNatGoal mvar.mvarId! then
    return some (← instantiateMVars mvar)
  let (simpLen, hObs) ← simplifyObsLenEq? obs
  let bnd2Ty := mkNatLe (mkNatAdd off lenExpr) simpLen
  let mvar2 ← mkFreshExprSyntheticOpaqueMVar bnd2Ty
  if ← tryCloseNatGoal mvar2.mvarId! then
    let h2 ← instantiateMVars mvar2
    let motive ← withLocalDeclD `_n (mkConst ``Nat) fun n =>
      mkLambdaFVars #[n] (mkNatLe (mkNatAdd off lenExpr) n)
    return some (← mkEqNDRec motive h2 (← mkEqSymm hObs))
  return none

/-- Check whether `off + lenExpr ≤ obs.length` is provably FALSE (out-of-bounds). -/
meta def isProvablyOutOfBounds (off lenExpr obs : Expr) : TacticM Bool := do
  let (simpLen, _) ← simplifyObsLenEq? obs
  let oobTy := mkNatLt simpLen (mkNatAdd off lenExpr)
  let mvar ← mkFreshExprSyntheticOpaqueMVar oobTy
  tryCloseNatGoal mvar.mvarId!

/-- Discharge `NoOvl b1 obs1.length b2 obs2.length` from local `NoOvl` hypotheses (direct or
    symmetric, with automatic `writeOpt*` length congruence) or raw VA disjointness facts. -/
meta def proveNoOvl? (b1 obs1 b2 obs2 : Expr) : TacticM (Option Expr) := do
  let lctx ← getLCtx
  -- Pass 1: search local hypotheses for `NoOvl a m1 b m2`.
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let tyc := ty.cleanupAnnotations
    if tyc.isAppOfArity ``VDec.Extract.RWArray.NoOvl 4 then
      let a := tyc.getArg! 0
      let m1 := tyc.getArg! 1
      let b := tyc.getArg! 2
      let m2 := tyc.getArg! 3
      -- Direct orientation: a = b1, b = b2
      if (← isDefEq a b1) && (← isDefEq b b2) then
        if let some h1 ← tryProveLenEq? m1 obs1 then
          if let some h2 ← tryProveLenEq? m2 obs2 then
            return some (mkAppN (mkConst ``VDec.Extract.NoOvl.congr_len)
              #[b1, b2, m1, mkObsLen obs1, m2, mkObsLen obs2, decl.toExpr, h1, h2])
      -- Symmetric orientation: a = b2, b = b1
      if (← isDefEq a b2) && (← isDefEq b b1) then
        if let some h1 ← tryProveLenEq? m2 obs1 then
          if let some h2 ← tryProveLenEq? m1 obs2 then
            let hSymm := mkApp5 (mkConst ``VDec.Extract.RWArray.NoOvl.symm) b2 b1 m1 m2 decl.toExpr
            return some (mkAppN (mkConst ``VDec.Extract.NoOvl.congr_len)
              #[b1, b2, m2, mkObsLen obs1, m1, mkObsLen obs2, hSymm, h1, h2])
  -- Pass 2: direct fallback via unfolding `NoOvl` and proving from VA bounds via `omega` / `bv_addr`.
  let saved ← Tactic.saveState
  try
    let noOvlTy := mkApp4 (mkConst ``VDec.Extract.RWArray.NoOvl) b1 (mkObsLen obs1) b2 (mkObsLen obs2)
    let mvar ← mkFreshExprSyntheticOpaqueMVar noOvlTy
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic|
      unfold VDec.Extract.RWArray.NoOvl;
      simp only [
        VDec.Extract.RWArray.writeOptU8_length,
        VDec.Extract.RWArray.writeOptU16_length,
        VDec.Extract.RWArray.writeOptU32_length,
        VDec.Extract.RWArray.writeOptU64_length,
        VDec.Extract.RWArray.writeOptU128_length,
        VDec.Extract.writeOptSlice_length,
        List.length_map, List.length_replicate,
        List.length_cons, List.length_nil, List.length_append];
      first | omega | bv_addr))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      return some (← instantiateMVars mvar)
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Typed width discriminator for `RWArray` `readOptU*` / `writeOptU*` dispatch. -/
meta inductive UWidth where
  | u8 | u16 | u32 | u64 | u128

meta def UWidth.eq : UWidth → UWidth → Bool
  | .u8, .u8 | .u16, .u16 | .u32, .u32 | .u64, .u64 | .u128, .u128 => true
  | _, _ => false

meta def UWidth.bytes : UWidth → Nat
  | .u8 => 1 | .u16 => 2 | .u32 => 4 | .u64 => 8 | .u128 => 16

meta def UWidth.bitWidth : UWidth → Nat
  | .u8 => 8 | .u16 => 16 | .u32 => 32 | .u64 => 64 | .u128 => 128

meta def UWidth.readOptConst : UWidth → Name
  | .u8 => ``VDec.Extract.RWArray.readOptU8
  | .u16 => ``VDec.Extract.RWArray.readOptU16
  | .u32 => ``VDec.Extract.RWArray.readOptU32
  | .u64 => ``VDec.Extract.RWArray.readOptU64
  | .u128 => ``VDec.Extract.RWArray.readOptU128

meta def UWidth.writeOptConst : UWidth → Name
  | .u8 => ``VDec.Extract.RWArray.writeOptU8
  | .u16 => ``VDec.Extract.RWArray.writeOptU16
  | .u32 => ``VDec.Extract.RWArray.writeOptU32
  | .u64 => ``VDec.Extract.RWArray.writeOptU64
  | .u128 => ``VDec.Extract.RWArray.writeOptU128

meta def UWidth.sameThm : UWidth → Name
  | .u8 => ``VDec.Extract.RWArray.readOptU8_writeOptU8_same
  | .u16 => ``VDec.Extract.RWArray.readOptU16_writeOptU16_same
  | .u32 => ``VDec.Extract.RWArray.readOptU32_writeOptU32_same
  | .u64 => ``VDec.Extract.RWArray.readOptU64_writeOptU64_same
  | .u128 => ``VDec.Extract.RWArray.readOptU128_writeOptU128_same

meta def UWidth.disjSliceThm : UWidth → Name
  | .u8 => ``VDec.Extract.readOptU8_writeOptSlice_disjoint
  | .u16 => ``VDec.Extract.readOptU16_writeOptSlice_disjoint
  | .u32 => ``VDec.Extract.readOptU32_writeOptSlice_disjoint
  | .u64 => ``VDec.Extract.readOptU64_writeOptSlice_disjoint
  | .u128 => ``VDec.Extract.readOptU128_writeOptSlice_disjoint

meta def UWidth.ofMemWidth? (w : Expr) : Option UWidth :=
  let wc := w.cleanupAnnotations
  if wc.isConstOf ``Arm64.MemWidth.B8 || wc.isConstOf ``Arm64.MemWidth.W8 then some .u8
  else if wc.isConstOf ``Arm64.MemWidth.H16 || wc.isConstOf ``Arm64.MemWidth.W16 then some .u16
  else if wc.isConstOf ``Arm64.MemWidth.W32 then some .u32
  else if wc.isConstOf ``Arm64.MemWidth.X64 || wc.isConstOf ``Arm64.MemWidth.W64 then some .u64
  else none

/-- Detect if `obs` is a `writeOptU*` or `writeOptSlice` write, returning
    `(innerObs, writeOff, writeLenExpr, writePatchOpt, maybeTypedWidthAndVal)`. -/
meta def parseWriteOpt? (obs : Expr) :
    Option (Expr × Expr × Expr × Expr × Option (UWidth × Expr)) :=
  let e := obs.cleanupAnnotations
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let optBv8 := mkApp (mkConst ``Option [Level.zero]) bv8
  let someFn := mkApp (mkConst ``Option.some [Level.zero]) bv8
  let mapSome (bs : Expr) :=
    mkApp4 (mkConst ``List.map [Level.zero, Level.zero]) bv8 optBv8 someFn bs
  if e.isAppOfArity ``VDec.Extract.RWArray.writeOptU8 3 then
    let v := e.getArg! 2
    let p := mkApp3 (mkConst ``List.cons [Level.zero]) optBv8 (mkApp2 (mkConst ``Option.some [Level.zero]) bv8 v)
      (mkApp (mkConst ``List.nil [Level.zero]) optBv8)
    some (e.getArg! 0, e.getArg! 1, mkNatLit 1, p, some (.u8, v))
  else if e.isAppOfArity ``VDec.Extract.RWArray.writeOptU16 3 then
    let v := e.getArg! 2
    some (e.getArg! 0, e.getArg! 1, mkNatLit 2, mapSome (mkApp (mkConst ``Arm64.leBytes16) v), some (.u16, v))
  else if e.isAppOfArity ``VDec.Extract.RWArray.writeOptU32 3 then
    let v := e.getArg! 2
    some (e.getArg! 0, e.getArg! 1, mkNatLit 4, mapSome (mkApp (mkConst ``Arm64.leBytes32) v), some (.u32, v))
  else if e.isAppOfArity ``VDec.Extract.RWArray.writeOptU64 3 then
    let v := e.getArg! 2
    some (e.getArg! 0, e.getArg! 1, mkNatLit 8, mapSome (mkApp (mkConst ``Arm64.leBytes64) v), some (.u64, v))
  else if e.isAppOfArity ``VDec.Extract.RWArray.writeOptU128 3 then
    let v := e.getArg! 2
    some (e.getArg! 0, e.getArg! 1, mkNatLit 16, mapSome (mkApp (mkConst ``Arm64.leBytes128) v), some (.u128, v))
  else if e.isAppOfArity ``VDec.Extract.writeOptSlice 3 then
    let p := e.getArg! 2
    some (e.getArg! 0, e.getArg! 1, mkObsLen p, p, none)
  else
    none

/-- Resolve `readOptU<w> obs off = some v` automatically through `writeOptU*` / `writeOptSlice`
    chains, local `readOptU*` hypotheses, and `RWRegion.init` (`leBytes*`) buffers. -/
meta partial def resolveReadOptU? (uw : UWidth) (obs off : Expr) (depth : Nat := 32) :
    TacticM (Option (Expr × Expr)) := do
  if depth == 0 then return none
  -- 1. Check local hypotheses `h : readOptU<w> obs' off' = some v`.
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsc := lhs.cleanupAnnotations
      let rhsc := rhs.cleanupAnnotations
      if lhsc.isAppOfArity uw.readOptConst 2 && rhsc.isAppOfArity ``Option.some 2 then
        let hObs := lhsc.getArg! 0
        let hOff := lhsc.getArg! 1
        let v := rhsc.getArg! 1
        if ← isDefEq hObs obs then
          let eqOffTy ← mkEq hOff off
          let mOff ← mkFreshExprSyntheticOpaqueMVar eqOffTy
          if ← tryCloseNatGoal mOff.mvarId! then
            let hOffEq ← instantiateMVars mOff
            let motive ← withLocalDeclD `_o (mkConst ``Nat) fun o => do
              mkLambdaFVars #[o] (← mkEq (mkApp2 (mkConst uw.readOptConst) obs o) rhs)
            let prf ← mkEqNDRec motive decl.toExpr hOffEq
            return some (v, prf)
  -- 2. Walk through `writeOptU*` / `writeOptSlice` chains.
  if let some (inner, wOff, wLen, wPatch, typed?) := parseWriteOpt? obs then
    -- 2a. Same width and equal offset -> `readOptU*_writeOptU*_same`!
    if let some (wUw, wVal) := typed? then
      if wUw.eq uw then
        let eqOffTy ← mkEq off wOff
        let mOff ← mkFreshExprSyntheticOpaqueMVar eqOffTy
        if ← tryCloseNatGoal mOff.mvarId! then
          if let some hbnd ← tryProveObsBound? wOff (mkNatLit uw.bytes) inner then
            let hSame := mkApp4 (mkConst uw.sameThm) inner wOff wVal hbnd
            let hOffEq ← instantiateMVars mOff
            -- Rewrite `wOff` to `off` in LHS of `hSame`.
            let motive ← withLocalDeclD `_o (mkConst ``Nat) fun o => do
              let vTy := mkApp (mkConst ``BitVec) (mkNatLit uw.bitWidth)
              mkLambdaFVars #[o] (← mkEq (mkApp2 (mkConst uw.readOptConst) obs o)
                (mkApp2 (mkConst ``Option.some [Level.zero]) vTy wVal))
            let prf ← mkEqNDRec motive hSame (← mkEqSymm hOffEq)
            return some (wVal, prf)
    -- 2b. Disjoint offset -> skip this write via `readOptU*_writeOptSlice_disjoint` and recurse!
    let disjTy := mkApp2 (mkConst ``Or)
      (mkNatLe (mkNatAdd off (mkNatLit uw.bytes)) wOff)
      (mkNatLe (mkNatAdd wOff (mkObsLen wPatch)) off)
    let mDisj ← mkFreshExprSyntheticOpaqueMVar disjTy
    if ← tryCloseNatGoal mDisj.mvarId! then
      if let some hbnd ← tryProveObsBound? wOff (mkObsLen wPatch) inner then
        if let some (v, hInner) ← resolveReadOptU? uw inner off (depth - 1) then
          let hSkip := mkAppN (mkConst uw.disjSliceThm)
            #[inner, off, wOff, wPatch, hbnd, ← instantiateMVars mDisj]
          let hFull ← mkEqTrans hSkip hInner
          return some (v, hFull)
    let _ := wLen
  -- 3. `RWRegion.init` (`bs.map some`) at offset 0 for exact typed `leBytes*`!
  let obsc := obs.cleanupAnnotations
  if obsc.isAppOfArity ``List.map 4 && getNatLit? off == some 0 then
    let bs := (obsc.getArg! 3).cleanupAnnotations
    match uw with
    | .u8 =>
        if bs.isAppOfArity ``List.cons 3 && (bs.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
          let v := bs.getArg! 1
          return some (v, mkApp (mkConst ``VDec.Extract.readOptU8_map_some_eq) v)
    | .u16 =>
        if bs.isAppOfArity ``Arm64.leBytes16 1 then
          let v := bs.getArg! 0
          return some (v, mkApp (mkConst ``VDec.Extract.readOptU16_map_some_leBytes16) v)
    | .u32 =>
        if bs.isAppOfArity ``Arm64.leBytes32 1 then
          let v := bs.getArg! 0
          return some (v, mkApp (mkConst ``VDec.Extract.readOptU32_map_some_leBytes32) v)
    | .u64 =>
        if bs.isAppOfArity ``Arm64.leBytes64 1 then
          let v := bs.getArg! 0
          return some (v, mkApp (mkConst ``VDec.Extract.readOptU64_map_some_leBytes64) v)
    | .u128 =>
        if bs.isAppOfArity ``Arm64.leBytes128 1 then
          let v := bs.getArg! 0
          return some (v, mkApp (mkConst ``VDec.Extract.readOptU128_map_some_leBytes128) v)
  return none

/-- Resolve `readOptBytes (readOptSlice obs off len) = some bs` for general byte slices. -/
meta partial def resolveReadOptBytes? (obs off lenExpr : Expr) (depth : Nat := 32) :
    TacticM (Option (Expr × Expr)) := do
  if depth == 0 then return none
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  -- 1. Check local hypotheses `h : readOptBytes (readOptSlice obs' off' len') = some bs`.
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsc := lhs.cleanupAnnotations
      let rhsc := rhs.cleanupAnnotations
      if lhsc.isAppOfArity ``VDec.Extract.readOptBytes 1 && rhsc.isAppOfArity ``Option.some 2 then
        let sl := (lhsc.getArg! 0).cleanupAnnotations
        if sl.isAppOfArity ``VDec.Extract.readOptSlice 3 then
          let hObs := sl.getArg! 0
          let hOff := sl.getArg! 1
          let hLen := sl.getArg! 2
          let bs := rhsc.getArg! 1
          if ← isDefEq hObs obs then
            let mOff ← mkFreshExprSyntheticOpaqueMVar (← mkEq hOff off)
            let mLen ← mkFreshExprSyntheticOpaqueMVar (← mkEq hLen lenExpr)
            if (← tryCloseNatGoal mOff.mvarId!) && (← tryCloseNatGoal mLen.mvarId!) then
              let hOffEq ← instantiateMVars mOff
              let hLenEq ← instantiateMVars mLen
              let motive1 ← withLocalDeclD `_o (mkConst ``Nat) fun o => do
                mkLambdaFVars #[o] (← mkEq
                  (mkApp (mkConst ``VDec.Extract.readOptBytes)
                    (mkApp3 (mkConst ``VDec.Extract.readOptSlice) obs o hLen))
                  rhs)
              let p1 ← mkEqNDRec motive1 decl.toExpr hOffEq
              let motive2 ← withLocalDeclD `_l (mkConst ``Nat) fun l => do
                mkLambdaFVars #[l] (← mkEq
                  (mkApp (mkConst ``VDec.Extract.readOptBytes)
                    (mkApp3 (mkConst ``VDec.Extract.readOptSlice) obs off l))
                  rhs)
              let p2 ← mkEqNDRec motive2 p1 hLenEq
              return some (bs, p2)
  -- 2. Walk through `writeOptU*` / `writeOptSlice` chains.
  if let some (inner, wOff, _wLen, wPatch, _typed?) := parseWriteOpt? obs then
    -- 2a. If `wPatch` is `pBytes.map some`, same offset, and `pBytes.length = lenExpr`:
    let wPatchC := wPatch.cleanupAnnotations
    if wPatchC.isAppOfArity ``List.map 4 then
      let pBytes := wPatchC.getArg! 3
      let mOff ← mkFreshExprSyntheticOpaqueMVar (← mkEq off wOff)
      let mLen ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkBytesLen pBytes) lenExpr)
      if (← tryCloseNatGoal mOff.mvarId!) && (← tryCloseNatGoal mLen.mvarId!) then
        if let some hbnd ← tryProveObsBound? wOff (mkBytesLen pBytes) inner then
          let hSame := mkApp4 (mkConst ``VDec.Extract.readOptBytes_readOptSlice_writeOptSlice_same)
            inner wOff pBytes hbnd
          let hOffEq ← instantiateMVars mOff
          let hLenEq ← instantiateMVars mLen
          let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) listBv8 pBytes
          let motive1 ← withLocalDeclD `_o (mkConst ``Nat) fun o => do
            mkLambdaFVars #[o] (← mkEq
              (mkApp (mkConst ``VDec.Extract.readOptBytes)
                (mkApp3 (mkConst ``VDec.Extract.readOptSlice) obs o (mkBytesLen pBytes)))
              rhs)
          let p1 ← mkEqNDRec motive1 hSame (← mkEqSymm hOffEq)
          let motive2 ← withLocalDeclD `_l (mkConst ``Nat) fun l => do
            mkLambdaFVars #[l] (← mkEq
              (mkApp (mkConst ``VDec.Extract.readOptBytes)
                (mkApp3 (mkConst ``VDec.Extract.readOptSlice) obs off l))
              rhs)
          let p2 ← mkEqNDRec motive2 p1 hLenEq
          return some (pBytes, p2)
    -- 2b. Disjoint offset -> skip this write!
    let disjTy := mkApp2 (mkConst ``Or)
      (mkNatLe (mkNatAdd off lenExpr) wOff)
      (mkNatLe (mkNatAdd wOff (mkObsLen wPatch)) off)
    let mDisj ← mkFreshExprSyntheticOpaqueMVar disjTy
    if ← tryCloseNatGoal mDisj.mvarId! then
      if let some hbnd ← tryProveObsBound? wOff (mkObsLen wPatch) inner then
        if let some (bs, hInner) ← resolveReadOptBytes? inner off lenExpr (depth - 1) then
          let hSl := mkAppN (mkConst ``VDec.Extract.RWArray.readOptSlice_writeOptSlice_disjoint)
            #[inner, wPatch, wOff, off, lenExpr, hbnd, ← instantiateMVars mDisj]
          let hCongr ← mkCongrArg (mkConst ``VDec.Extract.readOptBytes) hSl
          return some (bs, ← mkEqTrans hCongr hInner)
  -- 3. `RWRegion.init` (`bs.map some`) -> `readOptBytes_readOptSlice_map_some`!
  let obsc := obs.cleanupAnnotations
  if obsc.isAppOfArity ``List.map 4 then
    let bs := obsc.getArg! 3
    let fnArg := (obsc.getArg! 2).cleanupAnnotations
    if fnArg.isAppOf ``Option.some then
      let dropped := mkApp3 (mkConst ``List.drop [Level.zero]) bv8 off bs
      let sliced := mkApp3 (mkConst ``List.take [Level.zero]) bv8 lenExpr dropped
      let h := mkApp3 (mkConst ``VDec.Extract.readOptBytes_readOptSlice_map_some) bs off lenExpr
      return some (sliced, h)
  -- 4. Ground evaluation fallback (concrete `List (Option (BitVec 8))` + literal offset/len).
  if (getNatLit? off).isSome && (getNatLit? lenExpr).isSome then
    let lhs := mkApp (mkConst ``VDec.Extract.readOptBytes)
      (mkApp3 (mkConst ``VDec.Extract.readOptSlice) obs off lenExpr)
    let red ← whnf lhs
    if red.isAppOfArity ``Option.some 2 then
      let bs := red.getArg! 1
      let eqTy ← mkEq lhs red
      if ← isDefEq lhs red then
        let _ := eqTy
        return some (bs, ← mkEqRefl lhs)
  return none

/-- Normalize the head of an `MProgOk` goal so that a load or store (bound or terminal)
    appears directly as `MProg.readMem*` or `MProg.writeMem`. -/
meta partial def normalizeToRWMemHead (isLoad : Bool) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  let target ← g.withContext do instantiateMVars (← g.getType)
  let some (fn, args, pIdx) := VDec.Extract.Meta.getMProgOkProg? target | return
  let p := args[pIdx]!
  if let Expr.letE n ty val body _ := p then
    let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val body
    replaceMainGoal [g']
    normalizeToRWMemHead isLoad
    return
  match p.getAppFn.constName? with
  | some ``Bind.bind =>
      evalTactic (← `(tactic| rw [MProg.bind_eq]))
      normalizeToRWMemHead isLoad
  | some ``SeqRight.seqRight =>
      evalTactic (← `(tactic| rw [MProg.seqRight_eq]))
      normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.load =>
      if isLoad then evalTactic (← `(tactic| rw [MProg.load])); normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.load16 =>
      if isLoad then evalTactic (← `(tactic| rw [MProg.load16])); normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.load32 =>
      if isLoad then evalTactic (← `(tactic| rw [MProg.load32])); normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.loadN =>
      if isLoad then evalTactic (← `(tactic| rw [MProg.loadN])); normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.store =>
      if !isLoad then evalTactic (← `(tactic| rw [MProg.store])); normalizeToRWMemHead isLoad
  | some ``VDec.Extract.MProg.bind =>
      let bArgs := p.getAppArgs
      if bArgs.size ≥ 4 then
        let p1 := bArgs[2]!
        let cont := bArgs[3]!
        if let Expr.letE n ty val body _ := p1 then
          let newBind := mkAppN p.getAppFn (bArgs.set! 2 body |>.set! 3 (cont.liftLooseBVars 0 1))
          let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val newBind
          replaceMainGoal [g']
          normalizeToRWMemHead isLoad
          return
        match p1.getAppFn.constName? with
        | some ``Bind.bind =>
            evalTactic (← `(tactic| (rw [MProg.bind_eq]; rw [MProg.bind_assoc])))
            normalizeToRWMemHead isLoad
        | some ``SeqRight.seqRight =>
            evalTactic (← `(tactic| (rw [MProg.seqRight_eq]; rw [MProg.bind_assoc])))
            normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.bind =>
            evalTactic (← `(tactic| rw [MProg.bind_assoc]))
            normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.ret =>
            evalTactic (← `(tactic| rw [MProg.ret_bind]))
            normalizeToRWMemHead isLoad
        | some ``Pure.pure =>
            evalTactic (← `(tactic| (rw [MProg.pure_eq]; rw [MProg.ret_bind])))
            normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.readMem =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.readMem_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.load =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.load_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.readMem16 =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.readMem16_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.load16 =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.load16_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.readMem32 =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.readMem32_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.load32 =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.load32_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.readMemN =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.readMemN_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.loadN =>
            if isLoad then evalTactic (← `(tactic| rw [MProg.loadN_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.writeMem =>
            if !isLoad then evalTactic (← `(tactic| rw [MProg.writeMem_bind])); normalizeToRWMemHead isLoad
        | some ``VDec.Extract.MProg.store =>
            if !isLoad then evalTactic (← `(tactic| rw [MProg.store_bind])); normalizeToRWMemHead isLoad
        | _ => return
  | _ => return

/-- Build proof of `off < 2 ^ 64` (using `NoOvl` if `i > 0`, or `omega` / `bv_addr`). -/
meta def tryProveOffLt64? (off : Expr) (hbnd : Expr) (noOvl0? : Option Expr) :
    TacticM (Option Expr) := do
  let ty := mkNatLt off mkTwoPow64
  let mvar ← mkFreshExprSyntheticOpaqueMVar ty
  if ← tryCloseNatGoal mvar.mvarId! then
    return some (← instantiateMVars mvar)
  -- If we have `hno : NoOvl b0 _ bi obsi.length`, `hno.2.1 : bi.toNat + obsi.length ≤ 2 ^ 64`,
  -- combined with `hbnd : off + w ≤ obsi.length` (with `w ≥ 1`) gives `off < 2 ^ 64`!
  if let some hno := noOvl0? then
    let saved ← Tactic.saveState
    try
      let savedGoals ← getGoals
      setGoals [mvar.mvarId!]
      let h1Nm ← mkFreshUserName `_hno_bnd
      let h2Nm ← mkFreshUserName `_hoff_bnd
      let hnoTy ← inferType hno
      let hbndTy ← inferType hbnd
      let g0 ← getMainGoal
      let (_, g1) ← (← g0.assert h1Nm hnoTy hno).intro1P
      let (_, g2) ← (← g1.assert h2Nm hbndTy hbnd).intro1P
      setGoals [g2]
      let id1 := mkIdent h1Nm
      let id2 := mkIdent h2Nm
      evalTactic (← `(tactic|
        have := ($id1:ident).2.1;
        have := $id2:ident;
        simp only [Arm64.MemWidth.bytes, List.length_cons, List.length_nil,
          List.length_append, Arm64.leBytes16, Arm64.leBytes32, Arm64.leBytes64,
          Arm64.leBytes128] at *;
        omega))
      let rem ← getGoals
      setGoals savedGoals
      if rem.isEmpty then
        return some (← instantiateMVars mvar)
      saved.restore
    catch _ =>
      saved.restore
  return none

/-- Core implementation of `mprog_rw_load`. When `allowOpenBounds := false`, fails cleanly if any
    bounds side-condition remains unresolved (used by `mprog_steps`). -/
meta def mprogRWLoadCore (allowOpenBounds : Bool := true) : TacticM Unit := do
  normalizeToRWMemHead (isLoad := true)
  let g ← getMainGoal
  g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some parts := parseGoal? target
    | throwError "mprog_rw_load: expected an `MProgOk` goal, got:\n  {target}"
  let p := parts.p.cleanupAnnotations
  -- Parse head load constructor.
  let (kind, addr, lenExpr, wExpr?, k) ←
    if p.isAppOfArity ``VDec.Extract.MProg.readMem 4 then
      let a := p.getArg! 1; let w := p.getArg! 2; let k := p.getArg! 3
      let lenE := match UWidth.ofMemWidth? w with
        | some uw => mkNatLit uw.bytes
        | none => mkApp (mkConst ``Arm64.MemWidth.bytes) w
      pure (`readMem, a, lenE, some w, k)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMem16 3 then
      pure (`readMem16, p.getArg! 1, mkNatLit 16, none, p.getArg! 2)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMem32 3 then
      pure (`readMem32, p.getArg! 1, mkNatLit 32, none, p.getArg! 2)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMemN 4 then
      pure (`readMemN, p.getArg! 1, p.getArg! 2, none, p.getArg! 3)
    else
      throwError "mprog_rw_load: expected `MProg.readMem`/`readMem16`/`readMem32`/`readMemN` at head, got:\n  {p}"
  -- Parse `parts.rw` cons-list.
  let (regs, tailRw) := parseRWRegionList parts.rw
  if regs.isEmpty then
    throwError "mprog_rw_load: `rw` list `{parts.rw}` has no explicit `RWRegion` cons elements"
  -- Find matching region `i`.
  let mut matched? : Option (Nat × Expr × Expr) := none
  for i in [0 : regs.size] do
    if let some (off, haddr) ← matchAddrToBase? addr regs[i]!.base then
      matched? := some (i, off, haddr)
      break
  let some (hitIdx, off, haddr) := matched?
    | throwError "mprog_rw_load: address `{addr}` does not match any `RWRegion` base in `{parts.rw}`"
  let hitReg := regs[hitIdx]!
  -- Discharge `NoOvl` for all earlier regions `0 .. hitIdx - 1`.
  let mut noOvls : Array Expr := #[]
  for j in [0 : hitIdx] do
    let some hno ← proveNoOvl? regs[j]!.base regs[j]!.obs hitReg.base hitReg.obs
      | throwError "mprog_rw_load: missing `NoOvl` hypothesis between region {j} (`{regs[j]!.base}`) and region {hitIdx} (`{hitReg.base}`)"
    noOvls := noOvls.push hno
  -- Check bounds `off + len ≤ obsi.length` (reject provably OOB immediately).
  let mut sideGoals : List MVarId := []
  let hbnd ← match ← tryProveObsBound? off lenExpr hitReg.obs with
    | some h => pure h
    | none =>
        if ← isProvablyOutOfBounds off lenExpr hitReg.obs then
          throwError "mprog_rw_load: out-of-bounds read at offset `{off}` (width `{lenExpr}`) in region {hitIdx} (`{hitReg.base}`, length `{mkObsLen hitReg.obs}`)"
        if !allowOpenBounds then
          throwError "mprog_rw_load: could not discharge bounds `{off} + {lenExpr} ≤ {mkObsLen hitReg.obs}`"
        let bndTy := mkNatLe (mkNatAdd off lenExpr) (mkObsLen hitReg.obs)
        let m ← mkFreshExprSyntheticOpaqueMVar bndTy
        sideGoals := sideGoals ++ [m.mvarId!]
        pure m
  -- Discharge `off < 2 ^ 64`.
  let hoffLt ← match ← tryProveOffLt64? off hbnd noOvls[0]? with
    | some h => pure h
    | none =>
        if !allowOpenBounds then
          throwError "mprog_rw_load: could not discharge `{off} < 2 ^ 64`"
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLt off mkTwoPow64)
        sideGoals := sideGoals ++ [m.mvarId!]
        pure m
  -- For `readMemN` with `hitIdx > 0`, also discharge `0 < len`.
  let hposN? ←
    if kind == `readMemN && hitIdx > 0 then
      let posTy := mkNatLt (mkNatLit 0) lenExpr
      let m ← mkFreshExprSyntheticOpaqueMVar posTy
      if ← tryCloseNatGoal m.mvarId! then
        pure (some (← instantiateMVars m))
      else if !allowOpenBounds then
        throwError "mprog_rw_load: could not discharge `0 < {lenExpr}`"
      else
        sideGoals := sideGoals ++ [m.mvarId!]
        pure (some m)
    else
      pure none
  -- Build tail `RWRegion` list starting at `hitIdx`.
  let roMem := mkApp (mkConst ``VDec.Extract.sepRegionsToMem) parts.ro
  let suffixTail := rebuildRWRegionList (regs.extract (hitIdx + 1) regs.size |>.map (·.rawElem)) tailRw
  -- Resolve the bytes `bs` and prove the head hit at `hitReg`.
  let (bsExpr, hHitAtBaseOff) ← do
    if kind == `readMem then
      let w := wExpr?.get!
      -- Try typed `readOptU*` first for clean `leBytes*` values!
      let typedHit? ← match UWidth.ofMemWidth? w with
        | some uw =>
            match ← resolveReadOptU? uw hitReg.obs off with
            | some (v, hReadU) =>
                let (bsE, hitConst) := match uw with
                  | .u8 =>
                      let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
                      (mkApp3 (mkConst ``List.cons [Level.zero]) bv8 v (mkApp (mkConst ``List.nil [Level.zero]) bv8),
                       ``VDec.Extract.RWArray.readStateMem_hit_u8_head)
                  | .u16 => (mkApp (mkConst ``Arm64.leBytes16) v, ``VDec.Extract.RWArray.readStateMem_hit_u16_head)
                  | .u32 => (mkApp (mkConst ``Arm64.leBytes32) v, ``VDec.Extract.RWArray.readStateMem_hit_u32_head)
                  | .u64 => (mkApp (mkConst ``Arm64.leBytes64) v, ``VDec.Extract.RWArray.readStateMem_hit_u64_head)
                  | .u128 => (mkApp (mkConst ``Arm64.leBytes128) v, ``VDec.Extract.RWArray.readStateMem16_hit_u128_head)
                let hHit := mkAppN (mkConst hitConst)
                  #[roMem, hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd, hReadU]
                pure (some (bsE, hHit))
            | none => pure none
        | none => pure none
      match typedHit? with
      | some res => pure res
      | none =>
          -- Fallback to general `readOptBytes (readOptSlice obs off w.bytes) = some bs`.
          let some (bsE, hReadB) ← resolveReadOptBytes? hitReg.obs off lenExpr
            | throwError "mprog_rw_load: could not determine initialized bytes at offset `{off}` (width `{lenExpr}`) in region {hitIdx} (`{hitReg.base}`)"
          let hHit := mkAppN (mkConst ``VDec.Extract.readStateMem_hit_head)
            #[roMem, hitReg.base, hitReg.obs, suffixTail, off, w, bsE, hoffLt, hbnd, hReadB]
          pure (bsE, hHit)
    else if kind == `readMem16 then
      -- Try typed `readOptU128` first!
      match ← resolveReadOptU? .u128 hitReg.obs off with
      | some (v, hReadU) =>
          let bsE := mkApp (mkConst ``Arm64.leBytes128) v
          let hHit := mkAppN (mkConst ``VDec.Extract.RWArray.readStateMem16_hit_u128_head)
            #[roMem, hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd, hReadU]
          pure (bsE, hHit)
      | none =>
          let some (bsE, hReadB) ← resolveReadOptBytes? hitReg.obs off (mkNatLit 16)
            | throwError "mprog_rw_load: could not determine 16 initialized bytes at offset `{off}` in region {hitIdx} (`{hitReg.base}`)"
          let hHit := mkAppN (mkConst ``VDec.Extract.RWArray.readStateMem16_hit_head)
            #[roMem, hitReg.base, hitReg.obs, suffixTail, off, bsE, hoffLt, hbnd, hReadB]
          pure (bsE, hHit)
    else if kind == `readMem32 then
      -- Try `u128` pair (`off` and `off + 16`) first!
      let pairHit? ← do
        if let some (v1, h1) ← resolveReadOptU? .u128 hitReg.obs off then
          if let some (v2, h2) ← resolveReadOptU? .u128 hitReg.obs (mkNatAdd off (mkNatLit 16)) then
            let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
            let bsE := mkApp3 (mkConst ``List.append [Level.zero]) bv8
              (mkApp (mkConst ``Arm64.leBytes128) v1) (mkApp (mkConst ``Arm64.leBytes128) v2)
            let hHit := mkAppN (mkConst ``VDec.Extract.RWArray.readStateMem32_hit_u128_pair_head)
              #[roMem, hitReg.base, hitReg.obs, suffixTail, off, v1, v2, hoffLt, hbnd, h1, h2]
            pure (some (bsE, hHit))
          else pure none
        else pure none
      match pairHit? with
      | some res => pure res
      | none =>
          let some (bsE, hReadB) ← resolveReadOptBytes? hitReg.obs off (mkNatLit 32)
            | throwError "mprog_rw_load: could not determine 32 initialized bytes at offset `{off}` in region {hitIdx} (`{hitReg.base}`)"
          let hHit := mkAppN (mkConst ``VDec.Extract.RWArray.readStateMem32_hit_head)
            #[roMem, hitReg.base, hitReg.obs, suffixTail, off, bsE, hoffLt, hbnd, hReadB]
          pure (bsE, hHit)
    else -- `readMemN`
      let some (bsE, hReadB) ← resolveReadOptBytes? hitReg.obs off lenExpr
        | throwError "mprog_rw_load: could not determine {lenExpr} initialized bytes at offset `{off}` in region {hitIdx} (`{hitReg.base}`)"
      let hHit := mkAppN (mkConst ``VDec.Extract.RWArray.readStateMemN_hit_head)
        #[roMem, hitReg.base, hitReg.obs, suffixTail, off, lenExpr, bsE, hoffLt, hbnd, hReadB]
      pure (bsE, hHit)
  -- Transport `hHitAtBaseOff` from `hitReg.base + ofNat 64 off` to `addr` via `haddr.symm`.
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let listBv8 := mkApp (mkConst ``List [Level.zero]) bv8
  let someBs := mkApp2 (mkConst ``Option.some [Level.zero]) listBv8 bsExpr
  let hitSuffix := rebuildRWRegionList (regs.extract hitIdx regs.size |>.map (·.rawElem)) tailRw
  let mkReadCall (rwList a : Expr) : Expr :=
    if kind == `readMem then mkApp4 (mkConst ``VDec.Extract.readStateMem) roMem rwList a wExpr?.get!
    else if kind == `readMem16 then mkApp3 (mkConst ``VDec.Extract.readStateMem16) roMem rwList a
    else if kind == `readMem32 then mkApp3 (mkConst ``VDec.Extract.readStateMem32) roMem rwList a
    else mkApp4 (mkConst ``VDec.Extract.readStateMemN) roMem rwList a lenExpr
  let mut hRead : Expr ← withLocalDeclD `_a bv64 fun a => do
    let motive ← mkLambdaFVars #[a] (← mkEq (mkReadCall hitSuffix a) someBs)
    mkEqNDRec motive hHitAtBaseOff (← mkEqSymm haddr)
  -- Chain `readStateMem*_skip_noOvl` backwards from `hitIdx - 1` down to `0`.
  let mut curSuffix := hitSuffix
  for step in [0 : hitIdx] do
    let j := hitIdx - 1 - step
    let rj := regs[j]!
    let hno := noOvls[j]!
    let hSkip :=
      if kind == `readMem then
        mkAppN (mkConst ``VDec.Extract.readStateMem_skip_noOvl)
          #[roMem, rj.base, hitReg.base, addr, rj.obs, curSuffix, mkObsLen hitReg.obs, off,
            wExpr?.get!, hno, haddr, hbnd]
      else if kind == `readMem16 then
        mkAppN (mkConst ``VDec.Extract.readStateMem16_skip_noOvl)
          #[roMem, rj.base, hitReg.base, addr, rj.obs, curSuffix, mkObsLen hitReg.obs, off,
            hno, haddr, hbnd]
      else if kind == `readMem32 then
        mkAppN (mkConst ``VDec.Extract.readStateMem32_skip_noOvl)
          #[roMem, rj.base, hitReg.base, addr, rj.obs, curSuffix, mkObsLen hitReg.obs, off,
            hno, haddr, hbnd]
      else
        mkAppN (mkConst ``VDec.Extract.readStateMemN_skip_noOvl)
          #[roMem, rj.base, hitReg.base, addr, rj.obs, curSuffix, mkObsLen hitReg.obs, off, lenExpr,
            hno, haddr, hposN?.get!, hbnd]
    hRead ← mkEqTrans hSkip hRead
    curSuffix := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``VDec.Extract.RWRegion)
      rj.rawElem curSuffix
  -- Construct next continuation goal `(k bsExpr)` (beta-reduced!).
  let nextProg := Expr.beta k #[bsExpr]
  let nextTy := { parts with p := nextProg }.toExpr
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
  let prf :=
    if kind == `readMem then
      mkAppN (mkConst ``VDec.Extract.MProgOk.readMem)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, wExpr?.get!, k, parts.rw, parts.P, parts.Q, bsExpr, hRead, nextMVar]
    else if kind == `readMem16 then
      mkAppN (mkConst ``VDec.Extract.MProgOk.readMem16)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, k, parts.rw, parts.P, parts.Q, bsExpr, hRead, nextMVar]
    else if kind == `readMem32 then
      mkAppN (mkConst ``VDec.Extract.MProgOk.readMem32)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, k, parts.rw, parts.P, parts.Q, bsExpr, hRead, nextMVar]
    else
      mkAppN (mkConst ``VDec.Extract.MProgOk.readMemN)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, lenExpr, k, parts.rw, parts.P, parts.Q, bsExpr, hRead, nextMVar]
  g.assign prf
  replaceMainGoal (sideGoals ++ [nextMVar.mvarId!])

/-- Detect typed `patch` shapes for `mprog_rw_store` (`[v]`, `leBytes16..128`, `leBytes128 ++ leBytes128`). -/
meta inductive PatchShape where
  | u8 (v : Expr)
  | u16 (v : Expr)
  | u32 (v : Expr)
  | u64 (v : Expr)
  | u128 (v : Expr)
  | u128Pair (v1 v2 : Expr)
  | generic (patch : Expr)

meta def classifyPatch (patch : Expr) : PatchShape :=
  let e := patch.cleanupAnnotations
  if e.isAppOfArity ``List.cons 3 && (e.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
    .u8 (e.getArg! 1)
  else if e.isAppOfArity ``Arm64.leBytes16 1 then
    .u16 (e.getArg! 0)
  else if e.isAppOfArity ``Arm64.leBytes32 1 then
    .u32 (e.getArg! 0)
  else if e.isAppOfArity ``Arm64.leBytes64 1 then
    .u64 (e.getArg! 0)
  else if e.isAppOfArity ``Arm64.leBytes128 1 then
    .u128 (e.getArg! 0)
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    let l := (e.getArg! 4).cleanupAnnotations
    let r := (e.getArg! 5).cleanupAnnotations
    if l.isAppOfArity ``Arm64.leBytes128 1 && r.isAppOfArity ``Arm64.leBytes128 1 then
      .u128Pair (l.getArg! 0) (r.getArg! 0)
    else .generic patch
  else .generic patch

meta def PatchShape.lenExpr : PatchShape → Expr
  | .u8 _ => mkNatLit 1
  | .u16 _ => mkNatLit 2
  | .u32 _ => mkNatLit 4
  | .u64 _ => mkNatLit 8
  | .u128 _ => mkNatLit 16
  | .u128Pair _ _ => mkNatLit 32
  | .generic p => mkBytesLen p

/-- Core implementation of `mprog_rw_store`. When `allowOpenBounds := false`, fails cleanly if any
    bounds side-condition remains unresolved (used by `mprog_steps`). -/
meta def mprogRWStoreCore (allowOpenBounds : Bool := true) : TacticM Unit := do
  normalizeToRWMemHead (isLoad := false)
  let g ← getMainGoal
  g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some parts := parseGoal? target
    | throwError "mprog_rw_store: expected an `MProgOk` goal, got:\n  {target}"
  let p := parts.p.cleanupAnnotations
  if !p.isAppOfArity ``VDec.Extract.MProg.writeMem 4 then
    throwError "mprog_rw_store: expected `MProg.writeMem` at head, got:\n  {p}"
  let addr := p.getArg! 1
  let patch := p.getArg! 2
  let k := p.getArg! 3
  let shape := classifyPatch patch
  let lenExpr := shape.lenExpr
  -- Parse `parts.rw`.
  let (regs, tailRw) := parseRWRegionList parts.rw
  if regs.isEmpty then
    throwError "mprog_rw_store: `rw` list `{parts.rw}` has no explicit `RWRegion` cons elements"
  -- Match region `i`.
  let mut matched? : Option (Nat × Expr × Expr) := none
  for i in [0 : regs.size] do
    if let some (off, haddr) ← matchAddrToBase? addr regs[i]!.base then
      matched? := some (i, off, haddr)
      break
  let some (hitIdx, off, haddr) := matched?
    | throwError "mprog_rw_store: address `{addr}` does not match any `RWRegion` base in `{parts.rw}`"
  let hitReg := regs[hitIdx]!
  -- Discharge `NoOvl` for all earlier regions `0 .. hitIdx - 1`.
  let mut noOvls : Array Expr := #[]
  for j in [0 : hitIdx] do
    let some hno ← proveNoOvl? regs[j]!.base regs[j]!.obs hitReg.base hitReg.obs
      | throwError "mprog_rw_store: missing `NoOvl` hypothesis between region {j} (`{regs[j]!.base}`) and region {hitIdx} (`{hitReg.base}`)"
    noOvls := noOvls.push hno
  -- Check bounds `off + len ≤ obsi.length`.
  let mut sideGoals : List MVarId := []
  let hbnd ← match ← tryProveObsBound? off lenExpr hitReg.obs with
    | some h => pure h
    | none =>
        if ← isProvablyOutOfBounds off lenExpr hitReg.obs then
          throwError "mprog_rw_store: out-of-bounds write at offset `{off}` (width `{lenExpr}`) in region {hitIdx} (`{hitReg.base}`, length `{mkObsLen hitReg.obs}`)"
        if !allowOpenBounds then
          throwError "mprog_rw_store: could not discharge bounds `{off} + {lenExpr} ≤ {mkObsLen hitReg.obs}`"
        let bndTy := mkNatLe (mkNatAdd off lenExpr) (mkObsLen hitReg.obs)
        let m ← mkFreshExprSyntheticOpaqueMVar bndTy
        sideGoals := sideGoals ++ [m.mvarId!]
        pure m
  -- Also need `off + patch.length ≤ obsi.length` for `skip_noOvl` when `hitIdx > 0` and shape is typed.
  let hbndPatch? ←
    if hitIdx > 0 then
      match shape with
      | .generic _ => pure (some hbnd)
      | _ =>
          match ← tryProveObsBound? off (mkBytesLen patch) hitReg.obs with
          | some h => pure (some h)
          | none =>
              if !allowOpenBounds then
                throwError "mprog_rw_store: could not discharge `{off} + {patch}.length ≤ {mkObsLen hitReg.obs}`"
              let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLe (mkNatAdd off (mkBytesLen patch)) (mkObsLen hitReg.obs))
              sideGoals := sideGoals ++ [m.mvarId!]
              pure (some m)
    else pure none
  -- Discharge `0 < patch.length` if `hitIdx > 0`.
  let hpos? ←
    if hitIdx > 0 then
      let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLt (mkNatLit 0) (mkBytesLen patch))
      if ← tryCloseNatGoal m.mvarId! then
        pure (some (← instantiateMVars m))
      else if !allowOpenBounds then
        throwError "mprog_rw_store: could not discharge `0 < {patch}.length`"
      else
        sideGoals := sideGoals ++ [m.mvarId!]
        pure (some m)
    else pure none
  -- Discharge `off < 2 ^ 64`.
  let hoffLt ← match ← tryProveOffLt64? off hbnd noOvls[0]? with
    | some h => pure h
    | none =>
        if !allowOpenBounds then
          throwError "mprog_rw_store: could not discharge `{off} < 2 ^ 64`"
        let m ← mkFreshExprSyntheticOpaqueMVar (mkNatLt off mkTwoPow64)
        sideGoals := sideGoals ++ [m.mvarId!]
        pure m
  -- Build updated `obs'` and hit proof at `hitIdx`.
  let suffixTail := rebuildRWRegionList (regs.extract (hitIdx + 1) regs.size |>.map (·.rawElem)) tailRw
  let bv64 := mkApp (mkConst ``BitVec) (mkNatLit 64)
  let bv8 := mkApp (mkConst ``BitVec) (mkNatLit 8)
  let optBv8 := mkApp (mkConst ``Option [Level.zero]) bv8
  let optList := mkApp (mkConst ``List [Level.zero]) optBv8
  let rwTy := mkConst ``VDec.Extract.RWRegion
  let listRw := mkApp (mkConst ``List [Level.zero]) rwTy
  let (newObs, hHitAtBaseOff) := match shape with
    | .u8 v =>
        (mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU8) hitReg.obs off v,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u8_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd])
    | .u16 v =>
        (mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU16) hitReg.obs off v,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u16_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd])
    | .u32 v =>
        (mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU32) hitReg.obs off v,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u32_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd])
    | .u64 v =>
        (mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU64) hitReg.obs off v,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u64_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd])
    | .u128 v =>
        (mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU128) hitReg.obs off v,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u128_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v, hoffLt, hbnd])
    | .u128Pair v1 v2 =>
        let obs1 := mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU128) hitReg.obs off v1
        let obs2 := mkApp3 (mkConst ``VDec.Extract.RWArray.writeOptU128) obs1 (mkNatAdd off (mkNatLit 16)) v2
        (obs2,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_u128_pair_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, v1, v2, hoffLt, hbnd])
    | .generic pRaw =>
        let someFn := mkApp (mkConst ``Option.some [Level.zero]) bv8
        let pOpt := mkApp4 (mkConst ``List.map [Level.zero, Level.zero]) bv8 optBv8 someFn pRaw
        (mkApp3 (mkConst ``VDec.Extract.writeOptSlice) hitReg.obs off pOpt,
         mkAppN (mkConst ``VDec.Extract.RWArray.writeRWRegions_hit_head)
           #[hitReg.base, hitReg.obs, suffixTail, off, pRaw, hoffLt, hbnd])
  let newHitElem := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) bv64 optList hitReg.base newObs
  let hitSuffix := rebuildRWRegionList (regs.extract hitIdx regs.size |>.map (·.rawElem)) tailRw
  let mut curNewSuffix := mkApp3 (mkConst ``List.cons [Level.zero]) rwTy newHitElem suffixTail
  -- Transport `hHitAtBaseOff` from `hitReg.base + ofNat 64 off` to `addr`.
  let mut hWrite : Expr ← withLocalDeclD `_a bv64 fun a => do
    let lhs := mkApp3 (mkConst ``VDec.Extract.writeRWRegions) hitSuffix a patch
    let rhs := mkApp2 (mkConst ``Option.some [Level.zero]) listRw curNewSuffix
    let motive ← mkLambdaFVars #[a] (← mkEq lhs rhs)
    mkEqNDRec motive hHitAtBaseOff (← mkEqSymm haddr)
  -- Chain `writeRWRegions_cons_skip_noOvl` from `hitIdx - 1` down to `0`.
  let mut curOldSuffix := hitSuffix
  for step in [0 : hitIdx] do
    let j := hitIdx - 1 - step
    let rj := regs[j]!
    let hno := noOvls[j]!
    hWrite := mkAppN (mkConst ``VDec.Extract.writeRWRegions_cons_skip_noOvl)
      #[rj.base, hitReg.base, addr, rj.obs, curOldSuffix, curNewSuffix,
        mkObsLen hitReg.obs, off, patch, hno, haddr, hpos?.get!, hbndPatch?.get!, hWrite]
    curOldSuffix := mkApp3 (mkConst ``List.cons [Level.zero]) rwTy rj.rawElem curOldSuffix
    curNewSuffix := mkApp3 (mkConst ``List.cons [Level.zero]) rwTy rj.rawElem curNewSuffix
  -- Construct next goal with updated `rw := curNewSuffix`.
  let nextTy := { parts with p := k, rw := curNewSuffix }.toExpr
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
  let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem)
    #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
      addr, patch, k, parts.rw, curNewSuffix, parts.P, parts.Q, hWrite, nextMVar]
  g.assign prf
  replaceMainGoal (sideGoals ++ [nextMVar.mvarId!])

/-! ### 2.3 Pure / Existential Unpacking & `mprog_open_inv` -/

/-- Flatten a right/left-nested `sepConj` tree into an array of spatial atoms. -/
meta partial def flattenSepAtoms (e : Expr) : Array Expr :=
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    flattenSepAtoms (ec.getArg! 0) ++ flattenSepAtoms (ec.getArg! 1)
  else
    #[e]

/-- Unpack one leading or nested `∃ₛ x, Φ x` or `⌜φ⌝` from `P` in `MProgOk`.
    Returns `true` if progress was made. -/
meta def tryUnpackOnePureOrExists (splitAnd : Bool := true) : TacticM Bool := do
  let g ← getMainGoal
  let action? ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some parts ← parseGoalR? target | return none
    let P := parts.P.cleanupAnnotations
    -- Fast path 1: `P = ⌜φ⌝ ∗ R`
    if P.isAppOfArity ``AtomSep.sepConj 2 then
      let lhs := (P.getArg! 0).cleanupAnnotations
      if lhs.isAppOfArity ``AtomSep.pure 1 then
        return some (`pureHead, lhs, P)
    -- Fast path 2: `P = ⌜φ⌝`
    if P.isAppOfArity ``AtomSep.pure 1 then
      return some (`pureSingle, P, P)
    -- Fast path 3: `P = ∃ₛ x, Φ x`
    if P.isAppOfArity ``AtomSep.sepExists 2 then
      return some (`existsHead, P, P)
    -- General scan: find first `∃ₛ` or `⌜φ⌝` anywhere in `P`'s `∗` atoms.
    let atoms := flattenSepAtoms P
    for atom in atoms do
      let ac := atom.cleanupAnnotations
      if ac.isAppOfArity ``AtomSep.sepExists 2 then
        return some (`existsSub, atom, P)
    for atom in atoms do
      let ac := atom.cleanupAnnotations
      if ac.isAppOfArity ``AtomSep.pure 1 then
        return some (`pureSub, atom, P)
    return none
  let some (kind, atom, P) := action? | return false
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  match kind with
  | `pureHead =>
      let hNm ← g.withContext do getUnusedLocalName `hpure
      evalTactic (← `(tactic| refine VDec.Extract.MProgOk.pure_left ?_))
      let g1 ← getMainGoal
      let (fvarId, g2) ← g1.intro hNm
      replaceMainGoal [g2]
      if splitAnd then
        -- Split top-level `∧` if present.
        let isAnd ← g2.withContext do
          let ty ← instantiateMVars (← fvarId.getType)
          return ty.cleanupAnnotations.isAppOfArity ``And 2
        if isAnd then
          let id := mkIdent (← g2.withContext do return (← fvarId.getDecl).userName)
          try evalTactic (← `(tactic| rcases $id:ident with ⟨_, _⟩)) catch _ => pure ()
      return true
  | `pureSingle =>
      let hNm ← g.withContext do getUnusedLocalName `hpure
      evalTactic (← `(tactic| refine VDec.Extract.MProgOk.pure_single ?_))
      let g1 ← getMainGoal
      let (_, g2) ← g1.intro hNm
      replaceMainGoal [g2]
      return true
  | `existsHead =>
      evalTactic (← `(tactic| refine VDec.Extract.MProgOk.exists_left ?_))
      let g1 ← getMainGoal
      let (_, g2) ← g1.intro1P
      replaceMainGoal [g2]
      return true
  | `existsSub =>
      let saved ← Tactic.saveState
      try
        let pullRes ← g.withContext do AtomSep.pullAtomsToFront P atom (dupPersistent := false)
        let g1 ← getMainGoal
        let target ← g1.withContext do instantiateMVars (← g1.getType)
        let some parts ← g1.withContext do parseGoalR? target | return false
        let ac := atom.cleanupAnnotations
        let β := ac.getArg! 0
        let Φ := ac.getArg! 1
        let R := pullRes.frameExpr
        let nextTy ← g1.withContext do
          withLocalDeclD `x β fun x => do
            let nextP := mkApp2 (mkConst ``AtomSep.sepConj) (Expr.beta Φ #[x]) R
            mkForallFVars #[x] ({ parts with P := nextP }.toExpr)
        let nextMVar ← g1.withContext do mkFreshExprSyntheticOpaqueMVar nextTy
        let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.exists_sub_eq)
          #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α, β,
            parts.p, parts.rw, parts.P, R, Φ, parts.Q, pullRes.eqProof, nextMVar]
        g1.assign prf
        let (_, g2) ← nextMVar.mvarId!.intro1P
        replaceMainGoal [g2]
        return true
      catch _ =>
        saved.restore
        return false
  | `pureSub =>
      let saved ← Tactic.saveState
      try
        let pullRes ← g.withContext do AtomSep.pullAtomsToFront P atom (dupPersistent := false)
        let g1 ← getMainGoal
        let target ← g1.withContext do instantiateMVars (← g1.getType)
        let some parts ← g1.withContext do parseGoalR? target | return false
        let φ := atom.cleanupAnnotations.getArg! 0
        let R := pullRes.frameExpr
        let hNm ← g1.withContext do getUnusedLocalName `hpure
        let nextTy := Expr.forallE hNm φ ({ parts with P := R }.toExpr) .default
        let nextMVar ← g1.withContext do mkFreshExprSyntheticOpaqueMVar nextTy
        let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.pure_sub_eq)
          #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
            parts.p, parts.rw, φ, parts.P, R, parts.Q, pullRes.eqProof, nextMVar]
        g1.assign prf
        let (_, g2) ← nextMVar.mvarId!.intro hNm
        replaceMainGoal [g2]
        return true
      catch _ =>
        saved.restore
        return false
  | _ => return false

/-- Selectively unfold named invariant definitions inside `parts.P` ONLY (never touching `Q`, `ro`, `rw`, `p`),
    then unpack all `∃ₛ` and `⌜φ⌝` atoms from `P`. -/
meta def mprogOpenInvCore (invNames : Array Name) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  -- 1. Unfold requested invariant constants in `parts.P` only.
  if !invNames.isEmpty then
    let g ← getMainGoal
    let g' ← g.withContext do
      let target ← instantiateMVars (← g.getType)
      let some parts ← parseGoalR? target
        | throwError "mprog_open_inv: expected an `MProgOk` goal, got:\n  {target}"
      let mut thms : SimpTheorems := {}
      for nm in invNames do
        thms ← thms.addDeclToUnfold nm
      let cfg : Simp.Config := {
        zeta := false, zetaDelta := false, beta := true, iota := true, proj := true, decide := false
      }
      let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
      let (r, _) ← Simp.main parts.P ctx
      if r.expr == parts.P then
        return g
      let hP ← match r.proof? with
        | some prf => pure prf
        | none => mkEqRefl parts.P
      let nextTy := { parts with P := r.expr }.toExpr
      let mvar ← mkFreshExprSyntheticOpaqueMVar nextTy
      let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.conseq_pre)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          parts.p, parts.rw, parts.P, r.expr, parts.Q,
          mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P r.expr hP, mvar]
      g.assign prf
      return mvar.mvarId!
    replaceMainGoal [g']
  -- 2. Repeatedly unpack `∃ₛ` and `⌜φ⌝` from `P`.
  let mut fuel : Nat := 64
  while fuel > 0 do
    fuel := fuel - 1
    if !(← tryUnpackOnePureOrExists (splitAnd := false)) then
      break

/-- Split a separation-logic disjunction `P1 ∨ₛ P2` anywhere inside `parts.P` into two `MProgOk`
    subgoals, framing all sibling atoms automatically. -/
meta def mprogOrLeftCore : TacticM Unit := do
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  let action? ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some parts ← parseGoalR? target
      | throwError "mprog_or_left: expected an `MProgOk` goal, got:\n  {target}"
    let P := parts.P.cleanupAnnotations
    if P.isAppOfArity ``AtomSep.sepOr 2 then
      return some (`orHead, P, P)
    for atom in flattenSepAtoms P do
      if atom.cleanupAnnotations.isAppOfArity ``AtomSep.sepOr 2 then
        return some (`orSub, atom, P)
    return none
  let some (kind, atom, P) := action?
    | throwError "mprog_or_left: no disjunction (`∨ₛ`) found in `MProgOk` precondition"
  match kind with
  | `orHead =>
      evalTactic (← `(tactic| refine VDec.Extract.MProgOk.or_left ?_ ?_))
  | _ =>
      let pullRes ← g.withContext do AtomSep.pullAtomsToFront P atom (dupPersistent := false)
      let target ← g.withContext do instantiateMVars (← g.getType)
      let some parts ← g.withContext do parseGoalR? target
        | throwError "mprog_or_left: expected an `MProgOk` goal, got:\n  {target}"
      let ac := atom.cleanupAnnotations
      let p1 := ac.getArg! 0
      let p2 := ac.getArg! 1
      let R := pullRes.frameExpr
      let ty1 := { parts with P := mkApp2 (mkConst ``AtomSep.sepConj) p1 R }.toExpr
      let ty2 := { parts with P := mkApp2 (mkConst ``AtomSep.sepConj) p2 R }.toExpr
      let mv1 ← g.withContext do mkFreshExprSyntheticOpaqueMVar ty1
      let mv2 ← g.withContext do mkFreshExprSyntheticOpaqueMVar ty2
      let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.or_sub_eq)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          parts.p, parts.rw, parts.P, p1, p2, R, parts.Q, pullRes.eqProof, mv1, mv2]
      g.assign prf
      replaceMainGoal [mv1.mvarId!, mv2.mvarId!]

/-! ### 2.3b Stack Alloca Transfer, Uninit Store, & Slice-Aware `ptsTo` Load -/

/-- Move a leading uninitialized stack alloca (`RWRegion.uninit base n` / `(base, List.replicate n none)`)
    from `parts.rw` into `parts.P` as `ptsToUninit base n`, normalizing leading `allocasToRWRegions`
    and list appends on `rw` automatically. -/
meta def mprogAllocaToPreCore : TacticM Unit := do
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  let isEmpPre ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some parts := parseGoal? target
      | throwError "mprog_alloca_to_pre: expected an `MProgOk` goal, got:\n  {target}"
    return parts.P.cleanupAnnotations.isConstOf ``AtomSep.emp
  -- Normalize any leading `allocasToRWRegions ab (sz :: rest) idx ++ rw` on the goal's `rw`.
  try
    evalTactic (← `(tactic|
      dsimp only [VDec.Extract.allocasToRWRegions, VDec.Extract.RWRegion.uninit]))
  catch _ => pure ()
  try
    evalTactic (← `(tactic|
      simp only [List.cons_append, List.nil_append, List.append_nil]))
  catch _ => pure ()
  if isEmpPre then
    try
      evalTactic (← `(tactic| refine VDec.Extract.MProgOk.uninit_alloca_to_pre_emp ?_))
      return
    catch _ => pure ()
  try
    evalTactic (← `(tactic| refine VDec.Extract.MProgOk.uninit_alloca_to_pre ?_))
  catch e =>
    throwError "mprog_alloca_to_pre: head of `rw` is not an uninitialized alloca `(base, List.replicate n none)`:\n  {e.toMessageData}"

/-- Extract a concrete byte length for common `patch` expressions (`[b]`, `leBytes{16,32,64,128}`,
    list literals, and `++` concatenations). -/
meta partial def getPatchLenLit? (patch : Expr) : Option Nat :=
  let e := patch.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then (getPatchLenLit? (e.getArg! 2)).map (· + 1)
  else if e.isAppOfArity ``Arm64.leBytes16 1 then some 2
  else if e.isAppOfArity ``Arm64.leBytes32 1 then some 4
  else if e.isAppOfArity ``Arm64.leBytes64 1 then some 8
  else if e.isAppOfArity ``Arm64.leBytes128 1 then some 16
  else if e.isAppOfArity ``HAppend.hAppend 6 then
    match getPatchLenLit? (e.getArg! 4), getPatchLenLit? (e.getArg! 5) with
    | some l, some r => some (l + r)
    | _, _ => none
  else none

/-- Step `MProg.store` / `MProg.writeMem` directly into a `ptsToUninit base n` atom inside `P`
    (exact match, prefix split, suffix split, or interior 3-way split at `addr = base + off`). -/
meta def mprogStoreUninitCore (allowOpenBounds : Bool := true) : TacticM Unit := do
  normalizeToRWMemHead false
  let g ← getMainGoal
  g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some parts := parseGoal? target
    | throwError "mprog_store_uninit: expected an `MProgOk` goal, got:\n  {target}"
  let p := parts.p.cleanupAnnotations
  if !p.isAppOfArity ``VDec.Extract.MProg.writeMem 4 then
    throwError "mprog_store_uninit: expected `MProg.store` or `MProg.writeMem` at head, got:\n  {p}"
  let addr := p.getArg! 1
  let patch := p.getArg! 2
  let k := p.getArg! 3
  let patchLen := mkBytesLen patch
  let patchLenLit? := getPatchLenLit? patch
  let atoms := flattenSepAtoms parts.P
  let mut matchedCandidate? : Option (Expr × Expr × Expr × Expr × Expr) := none
  for atom in atoms do
    let ac := atom.cleanupAnnotations
    if !ac.isAppOfArity ``AtomSep.ptsToUninit 2 then continue
    let base := ac.getArg! 0
    let nExpr := ac.getArg! 1
    let some (off, haddrOff) ← matchAddrToBase? addr base | continue
    if matchedCandidate?.isNone then
      matchedCandidate? := some (atom, base, nExpr, off, haddrOff)
    let isZeroOff := getNatLit? off == some 0
    -- Subcase A: `off = 0` (`addr = base`).
    if isZeroOff then
      if let some haddrBase ← tryProveBv64Eq? addr base then
        -- A1: Exact size (`patch.length = n`).
        let exactTy ← mkEq patchLen nExpr
        let exactMV ← mkFreshExprSyntheticOpaqueMVar exactTy
        if ← tryCloseNatGoal exactMV.mvarId! then
          let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
          let R := pullRes.frameExpr
          let hpre := mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P
            (mkApp2 (mkConst ``AtomSep.sepConj) atom R) pullRes.eqProof
          let newP := mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp3 (mkConst ``AtomSep.ptsTo) base (mkConst ``AtomSep.Dfrac.full) patch) R
          let nextTy := { parts with p := k, P := newP }.toExpr
          let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
          let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsToUninit_exact)
            #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
              addr, base, patch, k, parts.rw, parts.P, R, parts.Q, nExpr,
              haddrBase, exactMV, hpre, nextMV]
          g.assign prf
          replaceMainGoal [nextMV.mvarId!]
          return
        -- A2: Prefix split (`patch.length ≤ n`).
        let leTy := mkNatLe patchLen nExpr
        let leMV ← mkFreshExprSyntheticOpaqueMVar leTy
        if ← tryCloseNatGoal leMV.mvarId! then
          let remExpr := match getNatLit? nExpr, patchLenLit? with
            | some nL, some pL => mkNatLit (nL - pL)
            | _, _ => mkNatSub nExpr patchLen
          let nextOffExpr := match patchLenLit? with
            | some pL => mkNatLit pL
            | none => patchLen
          let nextAddr := mkBv64AddOfNat base nextOffExpr
          let remMV ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkNatSub nExpr patchLen) remExpr)
          let nextAddrMV ← mkFreshExprSyntheticOpaqueMVar
            (← mkEq (mkBv64AddOfNat base patchLen) nextAddr)
          let okRem ← tryCloseNatGoal remMV.mvarId!
          let okNext ← do
            if let some hEq ← tryProveBv64Eq? (mkBv64AddOfNat base patchLen) nextAddr then
              nextAddrMV.mvarId!.assign hEq; pure true
            else if let some pL := patchLenLit? then
              let pLenEqMV ← mkFreshExprSyntheticOpaqueMVar (← mkEq patchLen (mkNatLit pL))
              if ← tryCloseNatGoal pLenEqMV.mvarId! then
                let fn ← withLocalDeclD `_k (mkConst ``Nat) fun kv =>
                  mkLambdaFVars #[kv] (mkBv64AddOfNat base kv)
                let hCongr ← mkCongrArg fn (← instantiateMVars pLenEqMV)
                nextAddrMV.mvarId!.assign hCongr; pure true
              else pure false
            else pure false
          if okRem && okNext then
            let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
            let R := pullRes.frameExpr
            let hpre := mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P
              (mkApp2 (mkConst ``AtomSep.sepConj) atom R) pullRes.eqProof
            let newP := mkApp2 (mkConst ``AtomSep.sepConj)
              (mkApp3 (mkConst ``AtomSep.ptsTo) base (mkConst ``AtomSep.Dfrac.full) patch)
              (mkApp2 (mkConst ``AtomSep.sepConj)
                (mkApp2 (mkConst ``AtomSep.ptsToUninit) nextAddr remExpr) R)
            let nextTy := { parts with p := k, P := newP }.toExpr
            let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
            let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsToUninit_prefix)
              #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
                addr, base, nextAddr, patch, k, parts.rw, parts.P, R, parts.Q, nExpr, remExpr,
                haddrBase, leMV, remMV, nextAddrMV, hpre, nextMV]
            g.assign prf
            replaceMainGoal [nextMV.mvarId!]
            return
    -- Subcase B: Suffix (`off + patch.length = n`).
    let sufEqTy ← mkEq (mkNatAdd off patchLen) nExpr
    let sufEqMV ← mkFreshExprSyntheticOpaqueMVar sufEqTy
    if ← tryCloseNatGoal sufEqMV.mvarId! then
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let R := pullRes.frameExpr
      let hpre := mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P
        (mkApp2 (mkConst ``AtomSep.sepConj) atom R) pullRes.eqProof
      let newP := mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp2 (mkConst ``AtomSep.ptsToUninit) base off)
        (mkApp2 (mkConst ``AtomSep.sepConj)
          (mkApp3 (mkConst ``AtomSep.ptsTo) addr (mkConst ``AtomSep.Dfrac.full) patch) R)
      let nextTy := { parts with p := k, P := newP }.toExpr
      let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
      let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsToUninit_suffix)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, base, patch, k, parts.rw, parts.P, R, parts.Q, nExpr, off,
          haddrOff, sufEqMV, hpre, nextMV]
      g.assign prf
      replaceMainGoal [nextMV.mvarId!]
      return
    -- Subcase C: Interior 3-way split (`off + patch.length ≤ n`).
    let bndTy := mkNatLe (mkNatAdd off patchLen) nExpr
    let bndMV ← mkFreshExprSyntheticOpaqueMVar bndTy
    if ← tryCloseNatGoal bndMV.mvarId! then
      let endOffExpr := match getNatLit? off, patchLenLit? with
        | some oL, some pL => mkNatLit (oL + pL)
        | _, _ => mkNatAdd off patchLen
      let sufLenExpr := match getNatLit? nExpr, getNatLit? off, patchLenLit? with
        | some nL, some oL, some pL => mkNatLit (nL - (oL + pL))
        | _, _, _ => mkNatSub nExpr (mkNatAdd off patchLen)
      let sufAddr := mkBv64AddOfNat base endOffExpr
      let sufLenMV ← mkFreshExprSyntheticOpaqueMVar
        (← mkEq (mkNatSub nExpr (mkNatAdd off patchLen)) sufLenExpr)
      let sufAddrMV ← mkFreshExprSyntheticOpaqueMVar
        (← mkEq (mkBv64AddOfNat base (mkNatAdd off patchLen)) sufAddr)
      let okLen ← tryCloseNatGoal sufLenMV.mvarId!
      let okAddr ← do
        if let some hEq ← tryProveBv64Eq? (mkBv64AddOfNat base (mkNatAdd off patchLen)) sufAddr then
          sufAddrMV.mvarId!.assign hEq; pure true
        else
          let endEqMV ← mkFreshExprSyntheticOpaqueMVar (← mkEq (mkNatAdd off patchLen) endOffExpr)
          if ← tryCloseNatGoal endEqMV.mvarId! then
            let fn ← withLocalDeclD `_k (mkConst ``Nat) fun kv =>
              mkLambdaFVars #[kv] (mkBv64AddOfNat base kv)
            let hCongr ← mkCongrArg fn (← instantiateMVars endEqMV)
            sufAddrMV.mvarId!.assign hCongr; pure true
          else pure false
      if okLen && okAddr then
        let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
        let R := pullRes.frameExpr
        let hpre := mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P
          (mkApp2 (mkConst ``AtomSep.sepConj) atom R) pullRes.eqProof
        let newP := mkApp2 (mkConst ``AtomSep.sepConj)
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) base off)
          (mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp3 (mkConst ``AtomSep.ptsTo) addr (mkConst ``AtomSep.Dfrac.full) patch)
            (mkApp2 (mkConst ``AtomSep.sepConj)
              (mkApp2 (mkConst ``AtomSep.ptsToUninit) sufAddr sufLenExpr) R))
        let nextTy := { parts with p := k, P := newP }.toExpr
        let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
        let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsToUninit_at)
          #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
            addr, base, sufAddr, patch, k, parts.rw, parts.P, R, parts.Q,
            nExpr, off, sufLenExpr,
            haddrOff, bndMV, sufLenMV, sufAddrMV, hpre, nextMV]
        g.assign prf
        replaceMainGoal [nextMV.mvarId!]
        return
  -- If `allowOpenBounds` and we found a matching `ptsToUninit base n`, defer the bound side goal
  -- so standalone `mprog_store_uninit` still works when the user wants to close the bound manually.
  if allowOpenBounds then
    if let some (atom, base, nExpr, off, haddrOff) := matchedCandidate? then
      let bndTy := mkNatLe (mkNatAdd off patchLen) nExpr
      let bndMV ← mkFreshExprSyntheticOpaqueMVar bndTy
      let sufLenExpr := mkNatSub nExpr (mkNatAdd off patchLen)
      let sufAddr := mkBv64AddOfNat base (mkNatAdd off patchLen)
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let R := pullRes.frameExpr
      let hpre := mkApp3 (mkConst ``AtomSep.Entails.of_eq) parts.P
        (mkApp2 (mkConst ``AtomSep.sepConj) atom R) pullRes.eqProof
      let newP := mkApp2 (mkConst ``AtomSep.sepConj)
        (mkApp2 (mkConst ``AtomSep.ptsToUninit) base off)
        (mkApp2 (mkConst ``AtomSep.sepConj)
          (mkApp3 (mkConst ``AtomSep.ptsTo) addr (mkConst ``AtomSep.Dfrac.full) patch)
          (mkApp2 (mkConst ``AtomSep.sepConj)
            (mkApp2 (mkConst ``AtomSep.ptsToUninit) sufAddr sufLenExpr) R))
      let nextTy := { parts with p := k, P := newP }.toExpr
      let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
      let prf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsToUninit_at)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, base, sufAddr, patch, k, parts.rw, parts.P, R, parts.Q,
          nExpr, off, sufLenExpr,
          haddrOff, bndMV, ← mkEqRefl sufLenExpr, ← mkEqRefl sufAddr, hpre, nextMV]
      g.assign prf
      replaceMainGoal [bndMV.mvarId!, nextMV.mvarId!]
      return
  throwError "mprog_store_uninit: could not match store address `{addr}` against any `ptsToUninit` in `P`"

/-- Step `MProg.load{,16,32,N}` / `MProg.readMem{,16,32,N}` at `addr = base + off` directly from a
    `ptsTo base dq bs` slice in `P` without splitting or mutating `ptsTo base dq bs` (using
    `readMem_ptsTo_byte_at_eq` for `.B8`/`.W8`, `readMem_ptsTo_slice_at_eq` for wider scalar widths,
    and `readMem{16,32,N}_ptsTo_slice_at_eq` for wide/variable loads). -/
meta def mprogLoadPtsToAtCore (allowOpenBounds : Bool := true) : TacticM Unit := do
  normalizeToRWMemHead true
  let g ← getMainGoal
  g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some parts := parseGoal? target
    | throwError "mprog_load_byte_at: expected an `MProgOk` goal, got:\n  {target}"
  let p := parts.p.cleanupAnnotations
  -- Classify `(kind, addr, widthOrLen?, k)` across `readMem`, `readMem16`, `readMem32`, `readMemN`.
  let some (loadKind, addr, extraArg?, k) :=
    if p.isAppOfArity ``VDec.Extract.MProg.readMem 4 then
      some (`readMem, p.getArg! 1, some (p.getArg! 2), p.getArg! 3)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMem16 3 then
      some (`readMem16, p.getArg! 1, none, p.getArg! 2)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMem32 3 then
      some (`readMem32, p.getArg! 1, none, p.getArg! 2)
    else if p.isAppOfArity ``VDec.Extract.MProg.readMemN 4 then
      some (`readMemN, p.getArg! 1, some (p.getArg! 2), p.getArg! 3)
    else none
    | throwError "mprog_load_byte_at: expected `MProg.load*` or `MProg.readMem*` at head, got:\n  {p}"
  let isByte := loadKind == `readMem &&
    (match extraArg?.bind UWidth.ofMemWidth? with | some .u8 => true | _ => false)
  let mkBoundLhs (off : Expr) : Expr :=
    if isByte then off
    else match loadKind with
      | `readMem => mkNatAdd off (mkApp (mkConst ``Arm64.MemWidth.bytes) extraArg?.get!)
      | `readMem16 => mkNatAdd off (mkNatLit 16)
      | `readMem32 => mkNatAdd off (mkNatLit 32)
      | _ => mkNatAdd off extraArg?.get!
  let mkBoundTy (off bsLen : Expr) : Expr :=
    if isByte then mkNatLt off bsLen else mkNatLe (mkBoundLhs off) bsLen
  let mkPartialPrf (base dq bs off haddr bndMV R eqProof : Expr) : Expr :=
    if isByte then
      mkAppN (mkConst ``VDec.Extract.MProgOk.readMem_ptsTo_byte_at_eq)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, base, k, parts.rw, parts.P, R, parts.Q, dq, bs, off,
          haddr, bndMV, eqProof]
    else match loadKind with
      | `readMem =>
          mkAppN (mkConst ``VDec.Extract.MProgOk.readMem_ptsTo_slice_at_eq)
            #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
              addr, base, extraArg?.get!, k, parts.rw, parts.P, R, parts.Q, dq, bs, off,
              haddr, bndMV, eqProof]
      | `readMem16 =>
          mkAppN (mkConst ``VDec.Extract.MProgOk.readMem16_ptsTo_slice_at_eq)
            #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
              addr, base, k, parts.rw, parts.P, R, parts.Q, dq, bs, off,
              haddr, bndMV, eqProof]
      | `readMem32 =>
          mkAppN (mkConst ``VDec.Extract.MProgOk.readMem32_ptsTo_slice_at_eq)
            #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
              addr, base, k, parts.rw, parts.P, R, parts.Q, dq, bs, off,
              haddr, bndMV, eqProof]
      | _ =>
          mkAppN (mkConst ``VDec.Extract.MProgOk.readMemN_ptsTo_slice_at_eq)
            #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
              addr, base, extraArg?.get!, k, parts.rw, parts.P, R, parts.Q, dq, bs, off,
              haddr, bndMV, eqProof]
  let atoms := flattenSepAtoms parts.P
  let mut matchedCandidate? : Option (Expr × Expr × Expr × Expr × Expr × Expr) := none
  for atom in atoms do
    let ac := atom.cleanupAnnotations
    if !ac.isAppOfArity ``AtomSep.ptsTo 3 then continue
    let base := ac.getArg! 0
    let dq := ac.getArg! 1
    let bs := ac.getArg! 2
    let some (off, haddr) ← matchAddrToBase? addr base | continue
    if matchedCandidate?.isNone then
      matchedCandidate? := some (atom, base, dq, bs, off, haddr)
    if let some bndPrf ← tryProveBytesBound? isByte (mkBoundLhs off) bs then
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let partialPrf := mkPartialPrf base dq bs off haddr bndPrf pullRes.frameExpr pullRes.eqProof
      let expectedTy ← whnf (← inferType partialPrf)
      let rawNextTy := expectedTy.bindingDomain!
      let nextTy := match parseGoal? rawNextTy with
        | some np => { np with p := np.p.headBeta }.toExpr
        | none => rawNextTy
      let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
      g.assign (mkApp partialPrf nextMV)
      replaceMainGoal [nextMV.mvarId!]
      return
  if allowOpenBounds then
    if let some (atom, base, dq, bs, off, haddr) := matchedCandidate? then
      let bsLen := mkBytesLen bs
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let bndMV ← mkFreshExprSyntheticOpaqueMVar (mkBoundTy off bsLen)
      let partialPrf := mkPartialPrf base dq bs off haddr bndMV pullRes.frameExpr pullRes.eqProof
      let expectedTy ← whnf (← inferType partialPrf)
      let rawNextTy := expectedTy.bindingDomain!
      let nextTy := match parseGoal? rawNextTy with
        | some np => { np with p := np.p.headBeta }.toExpr
        | none => rawNextTy
      let nextMV ← mkFreshExprSyntheticOpaqueMVar nextTy
      g.assign (mkApp partialPrf nextMV)
      replaceMainGoal [bndMV.mvarId!, nextMV.mvarId!]
      return
  throwError "mprog_load_byte_at: could not match load address `{addr}` against any `ptsTo` slice in `P`"

/-- Step `MProg.store` / `MProg.writeMem` at `addr = base + off` directly into a sub-slice of
    `ptsTo base .full bs` in `P`, updating it in place to
    `ptsTo base .full (AtomSep.Pure.writeSlice bs off patch)`. -/
meta def mprogStoreSliceCore (allowOpenBounds : Bool := true) : TacticM Unit := do
  normalizeToRWMemHead false
  let g ← getMainGoal
  g.withContext do
  let target ← instantiateMVars (← g.getType)
  let some parts := parseGoal? target
    | throwError "mprog_store_slice: expected an `MProgOk` goal, got:\n  {target}"
  let p := parts.p.cleanupAnnotations
  if !p.isAppOfArity ``VDec.Extract.MProg.writeMem 4 then
    throwError "mprog_store_slice: expected `MProg.store` or `MProg.writeMem` at head, got:\n  {p}"
  let addr := p.getArg! 1
  let patch := p.getArg! 2
  let k := p.getArg! 3
  let patchLen := mkBytesLen patch
  let atoms := flattenSepAtoms parts.P
  let mut matchedCandidate? : Option (Expr × Expr × Expr × Expr × Expr) := none
  for atom in atoms do
    let ac := atom.cleanupAnnotations
    if !ac.isAppOfArity ``AtomSep.ptsTo 3 then continue
    let base := ac.getArg! 0
    let dq := (ac.getArg! 1).cleanupAnnotations
    if !dq.isConstOf ``AtomSep.Dfrac.full then continue
    let bs := ac.getArg! 2
    let some (off, haddr) ← matchAddrToBase? addr base | continue
    if matchedCandidate?.isNone then
      matchedCandidate? := some (atom, base, bs, off, haddr)
    if let some bndPrf ← tryProveBytesBound? false (mkNatAdd off patchLen) bs then
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let R := pullRes.frameExpr
      let partialPrf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsTo_slice_at_eq)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, base, patch, k, parts.rw, parts.P, R, parts.Q, bs, off,
          haddr, bndPrf, pullRes.eqProof]
      let expectedTy ← whnf (← inferType partialPrf)
      let nextMV ← mkFreshExprSyntheticOpaqueMVar expectedTy.bindingDomain!
      g.assign (mkApp partialPrf nextMV)
      replaceMainGoal [nextMV.mvarId!]
      return
  if allowOpenBounds then
    if let some (atom, base, bs, off, haddr) := matchedCandidate? then
      let bsLen := mkBytesLen bs
      let pullRes ← AtomSep.pullAtomsToFront parts.P atom (dupPersistent := false)
      let R := pullRes.frameExpr
      let bndMV ← mkFreshExprSyntheticOpaqueMVar (mkNatLe (mkNatAdd off patchLen) bsLen)
      let partialPrf := mkAppN (mkConst ``VDec.Extract.MProgOk.writeMem_ptsTo_slice_at_eq)
        #[parts.callees, parts.ro, parts.tailPost, parts.tailReclaim, parts.α,
          addr, base, patch, k, parts.rw, parts.P, R, parts.Q, bs, off,
          haddr, bndMV, pullRes.eqProof]
      let expectedTy ← whnf (← inferType partialPrf)
      let nextMV ← mkFreshExprSyntheticOpaqueMVar expectedTy.bindingDomain!
      g.assign (mkApp partialPrf nextMV)
      replaceMainGoal [bndMV.mvarId!, nextMV.mvarId!]
      return
  throwError "mprog_store_slice: could not match store address `{addr}` against any full `ptsTo` slice in `P`"

/-! ### 2.4 Unified Auto-Stepper (`mprog_steps`) -/

/-- Run a tactic expecting it to leave strictly 1 goal (no unresolved side goals); otherwise
    restore state and return `false`. -/
meta def trySingleGoalStep (tac : TacticM Unit) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    let beforeGoals ← getGoals
    let some g := beforeGoals.head? | return false
    let rest := beforeGoals.tail!
    setGoals [g]
    tac
    let after ← getGoals
    if after.length == 1 then
      setGoals (after ++ rest)
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Perform one step of `mprog_steps`. Returns `true` if progress was made, `false` when quiescent. -/
meta def mprogStepsOnce : TacticM Bool := do
  let savedEntry ← Tactic.saveState
  unfoldMProgAbbrevGoal
  -- 1. Unpack `⌜φ⌝` or `∃ₛ` in `P` first.
  if ← tryUnpackOnePureOrExists (splitAnd := false) then
    return true
  let g ← getMainGoal
  let target ← g.withContext do instantiateMVars (← g.getType)
  let some (fn, args, pIdx) := VDec.Extract.Meta.getMProgOkProg? target
    | do savedEntry.restore; return false
  let p := (args[pIdx]!).cleanupAnnotations
  -- 2. Head beta redex `(fun x => body) arg` or concrete head matcher `match (a, b) with | (a, b) => ...`:
  if p.isHeadBetaTarget then
    let p' := p.headBeta
    if p' != p then
      let g' ← g.withContext do
        let some parts := parseGoal? target | return g
        replaceGoalProgDefEq g parts p'
      replaceMainGoal [g']
      return true
  let reducedMatch? ← g.withContext do
    match ← reduceMatcher? p with
    | .reduced r =>
        let r' := r.headBeta
        if r' != p then
          let some parts := parseGoal? target | return none
          return some (← replaceGoalProgDefEq g parts r')
        return none
    | _ => return none
  if let some g' := reducedMatch? then
    replaceMainGoal [g']
    return true
  -- 3. Hoist leading `let` binding in `p`.
  if let Expr.letE n ty val body _ := p then
    let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val body
    replaceMainGoal [g']
    return true
  let headName := p.getAppFn.constName?
  -- 4. Stop cleanly at control / call / return heads.
  match headName with
  | some ``ite | some ``dite | some ``cond
  | some ``VDec.Extract.MProg.ret
  | some ``VDec.Extract.MProg.fail
  | some ``VDec.Extract.MProg.call
  | some ``VDec.Extract.MProg.doCall
  | some ``VDec.Extract.MProg.callIndirect
  | some ``VDec.Extract.MProg.doCallIndirect
  | some ``VDec.Extract.MProg.callIndirectSret
  | some ``VDec.Extract.MProg.doCallIndirectSret
  | some ``VDec.Extract.MProg.tailCall
  | some ``VDec.Extract.MProg.tailCallIndirect
  | some ``VDec.Extract.MProg.callNoRet =>
      savedEntry.restore
      return false
  | some c =>
      if isTypedDoCallName c then
        savedEntry.restore
        return false
  | none => pure ()
  -- 5. Normalize `Pure.pure`, `Bind.bind`, `SeqRight.seqRight`, `MProg.map`.
  match headName with
  | some ``Pure.pure =>
      evalTactic (← `(tactic| rw [MProg.pure_eq])); return true
  | some ``Bind.bind =>
      evalTactic (← `(tactic| rw [MProg.bind_eq])); return true
  | some ``SeqRight.seqRight =>
      evalTactic (← `(tactic| rw [MProg.seqRight_eq])); return true
  | some ``VDec.Extract.MProg.map =>
      evalTactic (← `(tactic| rw [VDec.Extract.MProg.map_eq_bind])); return true
  | _ => pure ()
  -- 6. Step `MProg.bind p1 cont`.
  if headName == some ``VDec.Extract.MProg.bind then
    let bArgs := p.getAppArgs
    if bArgs.size ≥ 4 then
      let p1 := (bArgs[2]!).cleanupAnnotations
      let cont := bArgs[3]!
      if let Expr.letE n ty val body _ := p1 then
        let newBind := mkAppN p.getAppFn (bArgs.set! 2 body |>.set! 3 (cont.liftLooseBVars 0 1))
        let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val newBind
        replaceMainGoal [g']
        return true
      match p1.getAppFn.constName? with
      | some ``Bind.bind =>
          evalTactic (← `(tactic| (rw [MProg.bind_eq]; rw [MProg.bind_assoc]))); return true
      | some ``SeqRight.seqRight =>
          evalTactic (← `(tactic| (rw [MProg.seqRight_eq]; rw [MProg.bind_assoc]))); return true
      | some ``Pure.pure =>
          evalTactic (← `(tactic| (rw [MProg.pure_eq]; rw [MProg.ret_bind]))); return true
      | some ``VDec.Extract.MProg.bind =>
          evalTactic (← `(tactic| rw [MProg.bind_assoc])); return true
      | some ``VDec.Extract.MProg.ret =>
          evalTactic (← `(tactic| rw [MProg.ret_bind])); return true
      | some ``VDec.Extract.MProg.fail =>
          evalTactic (← `(tactic| rw [MProg.fail_bind])); return true
      | some ``VDec.Extract.MProg.undef64 =>
          evalTactic (← `(tactic| rw [MProg.undef64_bind])); return true
      | some ``VDec.Extract.MProg.undef64M =>
          evalTactic (← `(tactic| rw [MProg.undef64M_bind])); return true
      | some ``VDec.Extract.MProg.map =>
          evalTactic (← `(tactic| (rw [VDec.Extract.MProg.map_eq_bind]; rw [MProg.bind_assoc]))); return true
      | some ``VDec.Extract.MProg.readMem =>
          evalTactic (← `(tactic| rw [MProg.readMem_bind])); return true
      | some ``VDec.Extract.MProg.load =>
          evalTactic (← `(tactic| rw [MProg.load_bind])); return true
      | some ``VDec.Extract.MProg.readMem16 =>
          evalTactic (← `(tactic| rw [MProg.readMem16_bind])); return true
      | some ``VDec.Extract.MProg.load16 =>
          evalTactic (← `(tactic| rw [MProg.load16_bind])); return true
      | some ``VDec.Extract.MProg.readMem32 =>
          evalTactic (← `(tactic| rw [MProg.readMem32_bind])); return true
      | some ``VDec.Extract.MProg.load32 =>
          evalTactic (← `(tactic| rw [MProg.load32_bind])); return true
      | some ``VDec.Extract.MProg.readMemN =>
          evalTactic (← `(tactic| rw [MProg.readMemN_bind])); return true
      | some ``VDec.Extract.MProg.loadN =>
          evalTactic (← `(tactic| rw [MProg.loadN_bind])); return true
      | some ``VDec.Extract.MProg.writeMem =>
          evalTactic (← `(tactic| rw [MProg.writeMem_bind])); return true
      | some ``VDec.Extract.MProg.store =>
          evalTactic (← `(tactic| rw [MProg.store_bind])); return true
      | some ``VDec.Extract.MProg.tailCall =>
          evalTactic (← `(tactic| rw [MProg.tailCall_bind])); return true
      | some ``VDec.Extract.MProg.tailCallIndirect =>
          evalTactic (← `(tactic| rw [MProg.tailCallIndirect_bind])); return true
      | some ``VDec.Extract.MProg.callNoRet =>
          evalTactic (← `(tactic| rw [MProg.callNoRet_bind])); return true
      | some ``VDec.Extract.MProg.call | some ``VDec.Extract.MProg.doCall
      | some ``VDec.Extract.MProg.callIndirect | some ``VDec.Extract.MProg.doCallIndirect
      | some ``VDec.Extract.MProg.callIndirectSret | some ``VDec.Extract.MProg.doCallIndirectSret
      | some ``ite | some ``dite | some ``cond =>
          savedEntry.restore
          return false
      | _ =>
          savedEntry.restore
          return false
  -- 7. Step loads: try `mprog_load` (P-backed & ro-backed), then slice-aware `ptsTo` load,
  --    then `mprog_rw_load` (rw-backed).
  match headName with
  | some ``VDec.Extract.MProg.readMem | some ``VDec.Extract.MProg.load
  | some ``VDec.Extract.MProg.readMem16 | some ``VDec.Extract.MProg.load16
  | some ``VDec.Extract.MProg.readMem32 | some ``VDec.Extract.MProg.load32
  | some ``VDec.Extract.MProg.readMemN | some ``VDec.Extract.MProg.loadN =>
      if ← trySingleGoalStep (VDec.Extract.LoadStoreMeta.mprogLoadCore none) then
        return true
      if ← trySingleGoalStep (mprogLoadPtsToAtCore (allowOpenBounds := false)) then
        return true
      if ← trySingleGoalStep (mprogRWLoadCore (allowOpenBounds := false)) then
        return true
      savedEntry.restore
      return false
  -- 8. Step stores: try `mprog_store` (exact P-backed), then `mprog_store_slice` (sub-slice of
  --    `ptsTo`), then `mprog_store_uninit` (`ptsToUninit` slice), then `mprog_rw_store` (rw-backed).
  | some ``VDec.Extract.MProg.writeMem | some ``VDec.Extract.MProg.store =>
      if ← trySingleGoalStep VDec.Extract.LoadStoreMeta.mprogStoreCore then
        return true
      if ← trySingleGoalStep (mprogStoreSliceCore (allowOpenBounds := false)) then
        return true
      if ← trySingleGoalStep (mprogStoreUninitCore (allowOpenBounds := false)) then
        return true
      if ← trySingleGoalStep (mprogRWStoreCore (allowOpenBounds := false)) then
        return true
      savedEntry.restore
      return false
  | _ =>
      savedEntry.restore
      return false

/-- Bounded auto-stepper loop for `MProgOk`. -/
meta def mprogStepsCore (maxSteps : Nat := 64) : TacticM Unit := do
  let mut remaining := maxSteps
  while remaining > 0 do
    remaining := remaining - 1
    if !(← mprogStepsOnce) then
      break

/-! ### 2.5 Branch Splitting (`mprog_branch`), Return (`mprog_ret`), & Call (`mprog_call_auto`) -/

/-- Find the condition of a head `ite` / `dite` / `cond` (including inside `MProg.bind (if ...) k`). -/
meta partial def findBranchCond? (p : Expr) : Option (Name × Expr) :=
  let pc := p.cleanupAnnotations
  if pc.isAppOfArity ``ite 5 then some (``ite, pc.getArg! 1)
  else if pc.isAppOfArity ``dite 5 then some (``dite, pc.getArg! 1)
  else if pc.isAppOfArity ``cond 4 then some (``cond, pc.getArg! 1)
  else if pc.isAppOfArity ``VDec.Extract.MProg.bind 4 then findBranchCond? (pc.getArg! 2)
  else if pc.isAppOfArity ``Bind.bind 6 then findBranchCond? (pc.getArg! 4)
  else none

/-- Normalize a branch condition hypothesis `h` (`ConditionHolds`, `==`, `!=`, `decide`, `BitVec`
    comparisons, and `(n#w).toNat` literals) and try to close the branch if it is trivially dead.
    Returns `true` if closed. -/
meta def normalizeAndPruneBranch (hId : TSyntax `ident) : TacticM Bool := do
  -- Normalize `h` with targeted lemmas only (never global `simp`).
  try
    evalTactic (← `(tactic|
      simp only [
        AtomSep.conditionHolds_EQ_subPState, AtomSep.conditionHolds_NE_subPState,
        AtomSep.conditionHolds_CS_subPState, AtomSep.conditionHolds_CC_subPState,
        AtomSep.conditionHolds_HI_subPState, AtomSep.conditionHolds_LS_subPState,
        AtomSep.conditionHolds_GE_subPState, AtomSep.conditionHolds_LT_subPState,
        AtomSep.conditionHolds_GT_subPState, AtomSep.conditionHolds_LE_subPState,
        AtomSep.conditionHolds_MI_subPState, AtomSep.conditionHolds_PL_subPState,
        AtomSep.conditionHolds_EQ_addPState, AtomSep.conditionHolds_NE_addPState,
        AtomSep.conditionHolds_EQ_logicalPState, AtomSep.conditionHolds_NE_logicalPState,
        beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
        Bool.not_eq_true, Bool.and_eq_true, Bool.or_eq_true, Classical.not_not,
        BitVec.ult_iff_lt, BitVec.ule_iff_le, BitVec.lt_def, BitVec.le_def] at $hId:ident))
  catch _ => pure ()
  -- Reduce `(n#w).toNat` and `(BitVec.ofNat w n).toNat` (when `n < 2 ^ w` is provable) plus
  -- negated `Nat` inequalities so `omega` works immediately on the branch hypothesis.
  try
    evalTactic (← `(tactic|
      simp (discharger := first | assumption | decide | omega) only [
        BitVec.toNat_ofNat, BitVec.toNat_zero, VDec.Extract.bv_ofNat_lit_toNat,
        Nat.mod_eq_of_lt, Nat.not_lt, Nat.not_le] at $hId:ident))
  catch _ => pure ()
  -- Check if this branch is trivially dead (`False` provable by `contradiction` / `omega` / `bv_addr`).
  let saved ← Tactic.saveState
  try
    let g ← getMainGoal
    let savedGoals ← getGoals
    setGoals [g]
    evalTactic (← `(tactic|
      exfalso;
      first
        | contradiction
        | omega
        | bv_addr
        | bv_omega))
    let rem ← getGoals
    if rem.isEmpty then
      setGoals savedGoals.tail!
      return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

/-- Split a head `if` / `dite` / `cond` inside `MProgOk`, naming the condition `hName`,
    normalizing `BitVec` / `decide` / `ConditionHolds` predicates, and auto-closing dead arms. -/
meta def mprogBranchCore (hName : Name) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  -- Hoist any leading `let`s first so the `if` is exposed at the head.
  let mut hoisted := true
  while hoisted do
    let g ← getMainGoal
    let target ← g.withContext do instantiateMVars (← g.getType)
    match VDec.Extract.Meta.getMProgOkProg? target with
    | some (fn, args, pIdx) =>
        if let Expr.letE n ty val body _ := args[pIdx]! then
          let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val body
          replaceMainGoal [g']
        else
          hoisted := false
    | none => hoisted := false
  let g ← getMainGoal
  let (kind, condExpr) ← g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some parts ← parseGoalR? target
      | throwError "mprog_branch: expected an `MProgOk` goal, got:\n  {target}"
    let some kc := findBranchCond? parts.p
      | throwError "mprog_branch: expected `if`/`cond` at head of `MProgOk`, got:\n  {parts.p}"
    return kc
  let hId := mkIdent hName
  let mut liveGoals : List MVarId := []
  if kind == ``cond then
    -- Split `cond b t f` via `cases h : b`.
    let condStx ← g.withContext do PrettyPrinter.delab condExpr
    evalTactic (← `(tactic| cases $hId:ident : $condStx:term))
    -- `cases` on `Bool` produces `[falseGoal, trueGoal]`; reorder to `[trueGoal, falseGoal]`.
    let gs ← getGoals
    let ordered := match gs with
      | [gFalse, gTrue] => [gTrue, gFalse]
      | other => other
    for branchG in ordered do
      setGoals [branchG]
      try evalTactic (← `(tactic| simp only [cond_true, cond_false])) catch _ => pure ()
      if !(← normalizeAndPruneBranch hId) then
        liveGoals := liveGoals ++ (← getGoals)
  else
    -- `ite` or `dite` with propositional condition `condExpr`.
    let condStx ← g.withContext do PrettyPrinter.delab condExpr
    evalTactic (← `(tactic| by_cases $hId:ident : $condStx:term))
    let gs ← getGoals
    match gs with
    | [gTrue, gFalse] =>
        -- True branch
        setGoals [gTrue]
        evalTactic (← `(tactic| simp only [eq_true $hId:ident, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]))
        if !(← normalizeAndPruneBranch hId) then
          liveGoals := liveGoals ++ (← getGoals)
        -- False branch
        setGoals [gFalse]
        evalTactic (← `(tactic| simp only [eq_false $hId:ident, ↓reduceIte, ↓reduceDIte, Bool.false_eq_true, Bool.true_eq_false]))
        if !(← normalizeAndPruneBranch hId) then
          liveGoals := liveGoals ++ (← getGoals)
    | other =>
        liveGoals := other
  setGoals liveGoals

/-- Bounded, non-recursive `simp` cleanup on the return entailment produced by `MProgOk.ret`:
    reduces concrete `abiCallPost{,Sret,Locs}_{0,1,2}`, `regsOfArgs{,Sret}_{0..8}`, empty
    `allocasUninit`/`allocasToRWRegions`/`rwRegionsOwn`/`regionsOwn`, and `emp` units without
    ever recursively unfolding `abiCallPost` or `allocasUninit` (preventing `maxRecDepth`). -/
meta def mprogRetBoundedSimp : TacticM Unit := do
  let g ← getMainGoal
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  let lemmas : Array Name := #[
    ``VDec.Lift.abiCallPost_0, ``VDec.Lift.abiCallPost_1, ``VDec.Lift.abiCallPost_2,
    ``VDec.Lift.abiCallPostSret_0, ``VDec.Lift.abiCallPostSret_1, ``VDec.Lift.abiCallPostSret_2,
    ``VDec.Lift.abiCallPostLocs_0, ``VDec.Lift.abiCallPostLocs_1, ``VDec.Lift.abiCallPostLocs_2,
    ``VDec.Lift.regsOfArgs_0, ``VDec.Lift.regsOfArgs_1, ``VDec.Lift.regsOfArgs_2,
    ``VDec.Lift.regsOfArgs_3, ``VDec.Lift.regsOfArgs_4, ``VDec.Lift.regsOfArgs_5,
    ``VDec.Lift.regsOfArgs_6, ``VDec.Lift.regsOfArgs_7, ``VDec.Lift.regsOfArgs_8,
    ``VDec.Lift.regsOfArgsSret_0, ``VDec.Lift.regsOfArgsSret_1, ``VDec.Lift.regsOfArgsSret_2,
    ``VDec.Lift.regsOfArgsSret_3, ``VDec.Lift.regsOfArgsSret_4, ``VDec.Lift.regsOfArgsSret_5,
    ``VDec.Lift.regsOfArgsSret_6, ``VDec.Lift.regsOfArgsSret_7, ``VDec.Lift.regsOfArgsSret_8,
    ``VDec.Extract.allocasToRWRegions_nil_eq,
    ``VDec.Extract.allocasUninit_nil_eq,
    ``List.nil_append, ``List.append_nil,
    ``VDec.Extract.rwRegionsOwn_nil_eq,
    ``VDec.Extract.regionsOwn_nil_eq,
    ``AtomSep.emp_sepConj, ``AtomSep.sepConj_emp
  ]
  for lem in lemmas do
    if env.contains lem then
      thms ← thms.addConst lem
  let cfg : Simp.Config := {
    dsimp := false, beta := true, iota := false, proj := false,
    zeta := false, zetaDelta := false, decide := false, maxSteps := 512
  }
  let ctx ← Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r?, _) ← simpTarget g ctx #[]
  match r? with
  | none => replaceMainGoal []
  | some g' => replaceMainGoal [g']

/-- Close a terminal `MProgOk ... (.ret a) ...` goal via `MProgOk.ret`, `bupd_intro`, and
    `sep_frame` / `sep_perm` / `rfl` / `omega` / `bv_addr`. -/
meta def mprogRetCore : TacticM Unit := do
  -- Normalize leading `let`s and `Pure.pure` / `(ret a).bind k`.
  mprogStepsCore 16
  unfoldMProgAbbrevGoal
  let g ← getMainGoal
  g.withContext do
    let target ← instantiateMVars (← g.getType)
    let some parts ← parseGoalR? target
      | throwError "mprog_ret: expected an `MProgOk` goal, got:\n  {target}"
    let pc := parts.p.cleanupAnnotations
    if !pc.isAppOfArity ``VDec.Extract.MProg.ret 2 then
      throwError "mprog_ret: expected `MProg.ret` at head, got:\n  {parts.p}"
  evalTactic (← `(tactic| refine VDec.Extract.MProgOk.ret ?_))
  -- Bounded non-recursive cleanup of `abiCallPost*`, empty allocas/regions, and `emp` units.
  try mprogRetBoundedSimp catch _ => pure ()
  -- Try `sep_frame`, then close any remaining trivial pure goals (`rfl`, `trivial`, `omega`, `bv_addr`).
  let tryCloseSubgoals : TacticM Unit := do
    let gs ← getGoals
    let mut rem : List MVarId := []
    for sg in gs do
      setGoals [sg]
      let isEntails ← sg.withContext do
        let ty ← instantiateMVars (← sg.getType)
        return ty.cleanupAnnotations.isAppOf ``AtomSep.Entails
      let closed ← do
        let saved ← Tactic.saveState
        try
          if isEntails then
            evalTactic (← `(tactic| first
              | (exact AtomSep.Entails.trans (AtomSep.pure_intro (by first | rfl | trivial | omega | bv_addr)) (AtomSep.bupd_intro _))
              | (refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _); sep_perm)))
          else
            evalTactic (← `(tactic| first
              | rfl
              | trivial
              | assumption
              | omega
              | bv_addr))
          if (← getGoals).isEmpty then pure true
          else do saved.restore; pure false
        catch _ =>
          saved.restore; pure false
      if !closed then
        rem := rem ++ [sg]
    setGoals rem
  let saved ← Tactic.saveState
  try
    evalTactic (← `(tactic| sep_frame))
    tryCloseSubgoals
    return
  catch _ =>
    saved.restore
  -- Fallback: apply `bupd_intro` and try `sep_perm` / `sep_frame`.
  let saved2 ← Tactic.saveState
  try
    evalTactic (← `(tactic|
      refine AtomSep.Entails.trans ?_ (AtomSep.bupd_intro _);
      first | sep_perm | sep_frame))
    tryCloseSubgoals
    return
  catch _ =>
    saved2.restore
    tryCloseSubgoals

/-- Normalize `doCall0`/`doCall1`/`doCall2` (bound or terminal) into raw `MProg.call`, then invoke
    `mprog_call`, and cleanly reduce any `match [.i64 r0]` / `match [.i64 r0, .i64 r1]` wrapper
    left in the continuation. -/
meta def mprogCallAutoCore (specArg? : Option (TSyntax `term))
    (retNames : Array (TSyntax `ident)) : TacticM Unit := do
  unfoldMProgAbbrevGoal
  -- 1. Normalize leading `let`s, `Bind.bind`, `SeqRight.seqRight`, `bind_assoc`, and `doCall{0,1,2}`!
  let mut progress := true
  let mut guard : Nat := 24
  while progress && guard > 0 do
    guard := guard - 1
    progress := false
    let g ← getMainGoal
    let target ← g.withContext do instantiateMVars (← g.getType)
    let some (fn, args, pIdx) := VDec.Extract.Meta.getMProgOkProg? target | break
    let p := (args[pIdx]!).cleanupAnnotations
    if let Expr.letE n ty val body _ := p then
      let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val body
      replaceMainGoal [g']
      progress := true
      continue
    match p.getAppFn.constName? with
    | some ``Bind.bind =>
        evalTactic (← `(tactic| rw [MProg.bind_eq])); progress := true
    | some ``SeqRight.seqRight =>
        evalTactic (← `(tactic| rw [MProg.seqRight_eq])); progress := true
    | some c =>
        if isTypedDoCallName c then
          let g' ← g.withContext do
            if let some p' ← unfoldDefinition? p then
              if let some parts := parseGoal? target then
                return some (← replaceGoalProgDefEq g parts p')
            return none
          if let some gNext := g' then
            replaceMainGoal [gNext]; progress := true
        else if c == ``VDec.Extract.MProg.bind then
          let bArgs := p.getAppArgs
          if bArgs.size ≥ 4 then
            let p1 := (bArgs[2]!).cleanupAnnotations
            let cont := bArgs[3]!
            if let Expr.letE n ty val body _ := p1 then
              let newBind := mkAppN p.getAppFn (bArgs.set! 2 body |>.set! 3 (cont.liftLooseBVars 0 1))
              let g' ← g.withContext do VDec.Extract.Meta.hoistMProgLet g fn args pIdx n ty val newBind
              replaceMainGoal [g']
              progress := true
              continue
            match p1.getAppFn.constName? with
            | some ``Bind.bind =>
                evalTactic (← `(tactic| (rw [MProg.bind_eq]; rw [MProg.bind_assoc]))); progress := true
            | some ``SeqRight.seqRight =>
                evalTactic (← `(tactic| (rw [MProg.seqRight_eq]; rw [MProg.bind_assoc]))); progress := true
            | some ``VDec.Extract.MProg.bind =>
                evalTactic (← `(tactic| rw [MProg.bind_assoc])); progress := true
            | some c1 =>
                if isTypedDoCallName c1 then
                  let g' ← g.withContext do
                    if let some p1' ← unfoldDefinition? p1 then
                      if let some parts := parseGoal? target then
                        let p' := mkAppN p.getAppFn (bArgs.set! 2 p1')
                        return some (← replaceGoalProgDefEq g parts p')
                    return none
                  if let some gNext := g' then
                    replaceMainGoal [gNext]
                    try evalTactic (← `(tactic| rw [MProg.call_bind])) catch _ => pure ()
                    progress := true
            | none => pure ()
    | none => pure ()
  -- 2. Delegate to `mprogCallCore`.
  VDec.Extract.CallMeta.mprogCallCore specArg? retNames
  -- 3. Reduce any concrete head matcher `(match [.i64 r0] with | [.i64 r0] => .ret r0 | _ => .fail).bind k`
  --    or `match [.i64 r0] with | [.i64 r0] => k r0 | _ => .fail` in the continuation goal.
  let gs ← getGoals
  if let some lastG := gs.getLast? then
    let lastG' ← lastG.withContext do
      let ty ← instantiateMVars (← lastG.getType)
      let rec reduceProg (p : Expr) : MetaM Expr := do
        let pc := p.cleanupAnnotations
        -- `(match ...).bind k` -> reduce matcher on left, then `(MProg.ret x).bind k` = `k x` (defeq!)
        if pc.isAppOfArity ``VDec.Extract.MProg.bind 4 then
          let p1 := pc.getArg! 2
          let k := pc.getArg! 3
          let p1' ← match ← reduceMatcher? p1 with
            | .reduced r => pure r.headBeta
            | _ => pure p1.headBeta
          if p1'.cleanupAnnotations.isAppOfArity ``VDec.Extract.MProg.ret 2 then
            let res := (Expr.beta k #[p1'.cleanupAnnotations.getArg! 1]).headBeta
            match ← reduceMatcher? res.cleanupAnnotations with
            | .reduced r => return r.headBeta
            | _ => return res
          if p1' != p1 then
            return mkAppN pc.getAppFn (pc.getAppArgs.set! 2 p1')
        match ← reduceMatcher? pc with
        | .reduced r => return r.headBeta
        | _ => return p
      let rec reduceUnderForalls : Nat → Expr → MetaM Expr
        | 0, e => pure e
        | fuel + 1, Expr.forallE n d b bi =>
            withLocalDecl n bi d fun x => do
              let b' ← reduceUnderForalls fuel (b.instantiate1 x)
              mkForallFVars #[x] b'
        | _ + 1, e => do
            if let some parts ← parseGoalR? e then
              let p' ← reduceProg parts.p
              if p' != parts.p then
                return { parts with p := p' }.toExpr
            return e
      let ty' ← reduceUnderForalls 16 ty
      if ty' != ty then
        lastG.change ty'
      else
        return lastG
    setGoals (gs.dropLast ++ [lastG'])

end MProgAutoMeta

/-! ## 3. Exported Tactic Syntax & Elaborators -/

/-- Peel one unit of fuel (`∃ k, fuel = k + 1`) from the head `Nat` fuel argument of an `MProgOk`
    goal (or an explicit fuel variable/binder name `f`), reusing existing `f + 1` forms without
    creating redundant binders. -/
syntax (name := mprogPeelFuelTac) "mprog_peel_fuel" (ppSpace colGt ident)? : tactic

/-- Peel one unit of fuel and cleanly unfold head `*FuelBlk*`, `*Scc*Run.eq_2`, and `*Blk*Step`
    definitions in an `MProgOk` goal without expanding local `let` bindings. -/
syntax (name := mprogUnfoldFuelTac) "mprog_unfold_fuel" (ppSpace colGt ident)? : tactic

/-- Multi-region `RWRegion` auto-framing load tactic for `MProgOk`: matches `addr` against
    `base` / `base + off` in `parts.rw`, discharges `NoOvl` skips from local hypotheses, and steps
    `MProg.readMem{,16,32,N}` via `RWArray` typed/slice hit lemmas. -/
syntax (name := mprogRWLoadTac) "mprog_rw_load" : tactic

/-- Multi-region `RWRegion` auto-framing store tactic for `MProgOk`: matches `addr` against
    `base` / `base + off` in `parts.rw`, discharges `NoOvl` skips from local hypotheses, and steps
    `MProg.writeMem` via `RWArray` typed/slice hit lemmas. -/
syntax (name := mprogRWStoreTac) "mprog_rw_store" : tactic

/-- Unified bounded auto-stepper for `MProgOk` (default cap 64 steps): hoists `let`s, normalizes
    `bind`/`pure`, unpacks `⌜...⌝`/`∃ₛ` from `P`, and steps `P`-backed, `ro`-backed, and
    `rw`-backed loads/stores until quiescent at `if`/`match`, calls, `ret`, or unresolved bounds. -/
syntax (name := mprogStepsTac) "mprog_steps" (ppSpace colGt num)? : tactic

/-- Split a head `if` / `dite` / `cond` inside `MProgOk`, naming the condition `h` (default `hbr`),
    normalizing `BitVec` / `decide` / `ConditionHolds` hypotheses, and auto-closing trivially dead
    branches via `omega` / `bv_addr` / `bv_omega`. -/
syntax (name := mprogBranchTac) "mprog_branch" (ppSpace colGt ident)? : tactic

/-- Open `MProgOk` precondition invariants (selectively unfolding named definitions in `P` only)
    and unpack all `∃ₛ` and `⌜φ⌝` atoms from `P`. -/
syntax (name := mprogOpenInvTac) "mprog_open_inv" (ppSpace colGt (ident <|> ("[" ident,* "]")))? : tactic

/-- Close a terminal `MProgOk ... (.ret a) ...` goal via `MProgOk.ret`, `bupd_intro`, and
    `sep_frame` / `sep_perm` / `rfl` / `omega` / `bv_addr`. -/
syntax (name := mprogRetTac) "mprog_ret" : tactic

/-- Ergonomic wrapper over `mprog_call` supporting `doCall0`/`doCall1`/`doCall2` as well as raw
    `MProg.call`, `MProg.callIndirect`, `MProg.tailCall`, and `MProg.tailCallIndirect`. -/
syntax (name := mprogCallAutoTac) "mprog_call_auto" (ppSpace colGt term)? (" with" (ppSpace colGt ident)+)? : tactic

/-- Move a leading uninitialized stack alloca (`RWRegion.uninit base n` / `(base, List.replicate n none)`)
    from `rw` into the spatial precondition `P` as `ptsToUninit base n`. -/
syntax (name := mprogAllocaToPreTac) "mprog_alloca_to_pre" : tactic

/-- Step `MProg.store` / `MProg.writeMem` directly into a `ptsToUninit base n` resource inside `P`
    (exact size, prefix split, suffix split, or interior 3-way split at `base + off`). -/
syntax (name := mprogStoreUninitTac) "mprog_store_uninit" : tactic

/-- Step `MProg.load{,16,32,N}` / `MProg.readMem{,16,32,N}` at `base + off` directly from a
    `ptsTo base dq bs` slice inside `P` without splitting or mutating `ptsTo base dq bs`
    (returning `[bs[off]'hoff]` for 1-byte `.B8`/`.W8` loads and `AtomSep.Pure.readSlice bs off n`
    for wider widths). -/
syntax (name := mprogLoadByteAtTac) "mprog_load_byte_at" : tactic

/-- Alias for `mprog_load_byte_at` covering arbitrary 1/2/4/8/16/32/N-byte sub-slice loads. -/
syntax (name := mprogLoadSliceTac) "mprog_load_slice" : tactic

/-- Step `MProg.store` / `MProg.writeMem` at `base + off` directly into a sub-slice of
    `ptsTo base .full bs` inside `P`, updating it in place to `AtomSep.Pure.writeSlice bs off patch`. -/
syntax (name := mprogStoreSliceTac) "mprog_store_slice" : tactic

/-- Split a separation-logic disjunction `A ∨ₛ B` anywhere inside `P` into two `MProgOk` subgoals,
    framing all remaining atoms automatically. -/
syntax (name := mprogOrLeftTac) "mprog_or_left" : tactic

elab_rules : tactic
  | `(tactic| mprog_peel_fuel) => MProgAutoMeta.peelFuelCore none
  | `(tactic| mprog_peel_fuel $id:ident) => MProgAutoMeta.peelFuelCore (some id)
  | `(tactic| mprog_unfold_fuel) => MProgAutoMeta.unfoldFuelCore none
  | `(tactic| mprog_unfold_fuel $id:ident) => MProgAutoMeta.unfoldFuelCore (some id)
  | `(tactic| mprog_rw_load) => MProgAutoMeta.mprogRWLoadCore (allowOpenBounds := true)
  | `(tactic| mprog_rw_store) => MProgAutoMeta.mprogRWStoreCore (allowOpenBounds := true)
  | `(tactic| mprog_steps) => MProgAutoMeta.mprogStepsCore 64
  | `(tactic| mprog_steps $n:num) => MProgAutoMeta.mprogStepsCore n.getNat
  | `(tactic| mprog_branch) => MProgAutoMeta.mprogBranchCore `hbr
  | `(tactic| mprog_branch $id:ident) => MProgAutoMeta.mprogBranchCore id.getId
  | `(tactic| mprog_open_inv) => MProgAutoMeta.mprogOpenInvCore #[]
  | `(tactic| mprog_open_inv $id:ident) => do
      let nm ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id
      MProgAutoMeta.mprogOpenInvCore #[nm]
  | `(tactic| mprog_open_inv [$ids:ident,*]) => do
      let mut nms : Array Lean.Name := #[]
      for id in ids.getElems do
        nms := nms.push (← Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
      MProgAutoMeta.mprogOpenInvCore nms
  | `(tactic| mprog_ret) => MProgAutoMeta.mprogRetCore
  | `(tactic| mprog_call_auto) => MProgAutoMeta.mprogCallAutoCore none #[]
  | `(tactic| mprog_call_auto $spec:term) => MProgAutoMeta.mprogCallAutoCore (some spec) #[]
  | `(tactic| mprog_call_auto with $rs:ident*) => MProgAutoMeta.mprogCallAutoCore none rs
  | `(tactic| mprog_call_auto $spec:term with $rs:ident*) =>
      MProgAutoMeta.mprogCallAutoCore (some spec) rs
  | `(tactic| mprog_alloca_to_pre) => MProgAutoMeta.mprogAllocaToPreCore
  | `(tactic| mprog_store_uninit) => MProgAutoMeta.mprogStoreUninitCore (allowOpenBounds := true)
  | `(tactic| mprog_load_byte_at) => MProgAutoMeta.mprogLoadPtsToAtCore (allowOpenBounds := true)
  | `(tactic| mprog_load_slice) => MProgAutoMeta.mprogLoadPtsToAtCore (allowOpenBounds := true)
  | `(tactic| mprog_store_slice) => MProgAutoMeta.mprogStoreSliceCore (allowOpenBounds := true)
  | `(tactic| mprog_or_left) => MProgAutoMeta.mprogOrLeftCore

end VDec.Extract
