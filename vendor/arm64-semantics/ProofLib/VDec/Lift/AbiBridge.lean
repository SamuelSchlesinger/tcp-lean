/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnSound
import ProofLib.VDec.IR.Tactics

/-!
# Generic `AbiSpec ↔ IRCallSpec` & `CalleeAbiEnv` Bridge Combinators (`VDec.Lift.AbiBridge`)
Untrusted (`Role::Proof`, `0` TCB edits) bridge lifting `AtomSep.AbiSpec` (`0..8` `i64` args,
`0..2` `i64` rets, plus `x8` `sret` and mixed GPR/SIMD entry locations) into `VDec.IR.IRCallSpec`,
building `CalleeEnv`/`CalleeAbiEnv`, and wrapping `liftFnAtom_sound` / `liftFnAtom_sound_alloca`.
-/
public section
set_option autoImplicit false
namespace VDec.Lift
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 0. `AbiCallOk` Consequence Helpers -/

theorem abiCallOk_conseq_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec target : AbiSpec} {flavor : AbiFlavor}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx target flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  have hdup :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) := by
    conv => lhs; rw [pers_dup ctx]
    have hperm :
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) =
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ (ctx ∗ target.pre rb)) := by sep_perm
    rw [hperm]
    exact Entails.trans (sepConj_mono_right _ (hpre rb)) (by sep_perm)
  refine Reaches.conseq hdup
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))))
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle))

theorem abiCallOk_conseq_bupd
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {spec target : AbiSpec} {flavor : AbiFlavor}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ |==> target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx target flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  refine Reaches.bupd_post (Reaches.conseq
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpre rb))))
    (fun _ => ?_)
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle)))
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))) ?_
  let frame : SepProp := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap
  exact Entails.trans (by dsimp only [frame]; sep_perm)
    (Entails.trans (bupd_frame_l frame (target.post rb rb'))
      (bupd_mono (by dsimp only [frame]; sep_perm)))

theorem abiCallOk_conseq_bupd_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec target : AbiSpec} {flavor : AbiFlavor}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ |==> target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec flavor) :
    AbiCallOk onExit entry ctx target flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap hsp hle => ?_
  have hdup :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) := by
    conv => lhs; rw [pers_dup ctx]
    have hperm :
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) =
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ (ctx ∗ target.pre rb)) := by sep_perm
    rw [hperm]
    exact Entails.trans (sepConj_mono_right _ (hpre rb)) (by sep_perm)
  refine Reaches.bupd_post (Reaches.conseq hdup
    (fun _ => ?_)
    (AbiCallOk.def_iff.mp hok rb cap hsp (Nat.le_trans hneed hle)))
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ (Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _))
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))) ?_
  let frame : SepProp := ⌜CalleeSavedPreservedFor flavor rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap
  exact Entails.trans (by dsimp only [frame]; sep_perm)
    (Entails.trans (bupd_frame_l frame (target.post rb rb'))
      (bupd_mono (by dsimp only [frame]; sep_perm)))

/-- Any entry address satisfies the vacuous `False`-precondition `AbiSpec` with zero stack need
    (discharging unreachable callees with zero linker-veneer obligations). -/
theorem abiCallOk_false
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} {flavor : AbiFlavor} :
    AbiCallOk onExit entry ctx
      { pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 } flavor := by
  refine AbiCallOk.def_iff.mpr fun rb cap _ _ => ?_
  have hperm : (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜False⌝) =
      (⌜False⌝ ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) := by sep_perm
  rw [hperm]
  exact Reaches.pure_left False.elim

/-! ## 1. Register Packing & Standard ABI Locations -/
@[expose] def packArgsAux (rb : MachineRegs) : Nat → Nat → List Val → Option MachineRegs
  | _, 0, [] => some rb | i, n + 1, .i64 v :: rest => packArgsAux (rb.writeReg64 (.gpr (BitVec.ofNat 5 i)) v) (i + 1) n rest
  | _, _, _ => none

private theorem packArgsAux_s0 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 0 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x0 := v } 1 n rest := rfl
private theorem packArgsAux_s1 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 1 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x1 := v } 2 n rest := rfl
private theorem packArgsAux_s2 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 2 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x2 := v } 3 n rest := rfl
private theorem packArgsAux_s3 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 3 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x3 := v } 4 n rest := rfl
private theorem packArgsAux_s4 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 4 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x4 := v } 5 n rest := rfl
private theorem packArgsAux_s5 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 5 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x5 := v } 6 n rest := rfl
private theorem packArgsAux_s6 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 6 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x6 := v } 7 n rest := rfl
private theorem packArgsAux_s7 (rb : MachineRegs) (n : Nat) (v : BitVec 64) (rest : List Val) :
    packArgsAux rb 7 (n + 1) (.i64 v :: rest) = packArgsAux { rb with x7 := v } 8 n rest := rfl

private theorem packArgsAux_p1 (rb : MachineRegs) (a0) :
    packArgsAux rb 0 1 [.i64 a0] = some { rb with x0 := a0 } := rfl
private theorem packArgsAux_p2 (rb : MachineRegs) (a0 a1) :
    packArgsAux rb 0 2 [.i64 a0, .i64 a1] = some { rb with x0 := a0, x1 := a1 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1]; rfl
private theorem packArgsAux_p3 (rb : MachineRegs) (a0 a1 a2) :
    packArgsAux rb 0 3 [.i64 a0, .i64 a1, .i64 a2] = some { rb with x0 := a0, x1 := a1, x2 := a2 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2]; rfl
private theorem packArgsAux_p4 (rb : MachineRegs) (a0 a1 a2 a3) :
    packArgsAux rb 0 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2, packArgsAux_s3]; rfl
private theorem packArgsAux_p5 (rb : MachineRegs) (a0 a1 a2 a3 a4) :
    packArgsAux rb 0 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2, packArgsAux_s3, packArgsAux_s4]; rfl
private theorem packArgsAux_p6 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5) :
    packArgsAux rb 0 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2, packArgsAux_s3, packArgsAux_s4, packArgsAux_s5]; rfl
private theorem packArgsAux_p7 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5 a6) :
    packArgsAux rb 0 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2, packArgsAux_s3, packArgsAux_s4, packArgsAux_s5, packArgsAux_s6]; rfl
private theorem packArgsAux_p8 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5 a6 a7) :
    packArgsAux rb 0 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := by
  cases rb; rw [packArgsAux_s0, packArgsAux_s1, packArgsAux_s2, packArgsAux_s3, packArgsAux_s4, packArgsAux_s5, packArgsAux_s6, packArgsAux_s7]; rfl
@[expose] def regsOfArgs : List Val → MachineRegs
  | [] => {}
  | [.i64 a0] => { x0 := a0 }
  | [.i64 a0, .i64 a1] => { x0 := a0, x1 := a1 }
  | [.i64 a0, .i64 a1, .i64 a2] => { x0 := a0, x1 := a1, x2 := a2 }
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3] => { x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 }
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 }
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =>
      { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 }
  | args => (packArgsAux {} 0 args.length args).getD {}
theorem regsOfArgs_eq_packArgsAux : ∀ args : List Val,
    regsOfArgs args = (packArgsAux {} 0 args.length args).getD {}
  | [] => rfl
  | [.i64 a0] => congrArg (Option.getD · {}) (packArgsAux_p1 {} a0).symm
  | [.i64 a0, .i64 a1] => congrArg (Option.getD · {}) (packArgsAux_p2 {} a0 a1).symm
  | [.i64 a0, .i64 a1, .i64 a2] => congrArg (Option.getD · {}) (packArgsAux_p3 {} a0 a1 a2).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3] => congrArg (Option.getD · {}) (packArgsAux_p4 {} a0 a1 a2 a3).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] => congrArg (Option.getD · {}) (packArgsAux_p5 {} a0 a1 a2 a3 a4).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] => congrArg (Option.getD · {}) (packArgsAux_p6 {} a0 a1 a2 a3 a4 a5).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] => congrArg (Option.getD · {}) (packArgsAux_p7 {} a0 a1 a2 a3 a4 a5 a6).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] => congrArg (Option.getD · {}) (packArgsAux_p8 {} a0 a1 a2 a3 a4 a5 a6 a7).symm
  | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _
  | .i64 _ :: .i32 _ :: _ | .i64 _ :: .v128 _ :: _ | .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: _ :: _ => rfl
@[expose] def regsOfRets : List Val → MachineRegs
  | [] => {} | [.i64 r0] => { x0 := r0 } | [.i64 r0, .i64 r1] => { x0 := r0, x1 := r1 } | _ => {}
@[expose] def readCallArgVals (rb : MachineRegs) (n : Nat) : List Val :=
  (List.range n).map fun i => .i64 (rb.readReg64 (.gpr (BitVec.ofNat 5 i)))
@[expose] def abiEntryLocs (n : Nat) : List (Loc × Ty) := (List.range n).map fun i => (.gpr (BitVec.ofNat 5 i), .i64)
@[expose] def abiRetRegs (r : Nat) : List (Reg × Ty) := (List.range r).map fun i => (.gpr (BitVec.ofNat 5 i), .i64)
private theorem valsMatchCallArgs_aux {rb : MachineRegs} :
    ∀ (i n : Nat) {args : List Val}, valsMatchCallArgs rb i n args →
      args = (List.range n).map (fun k => .i64 (rb.readReg64 (.gpr (BitVec.ofNat 5 (i + k)))))
  | _, 0, [], _ => rfl | _, 0, _ :: _, h | _, _ + 1, [], h => False.elim h
  | i, n + 1, .i64 _ :: _, ⟨hv, hr⟩ => by rw [← hv, valsMatchCallArgs_aux (i + 1) n hr]; simp [List.range_succ_eq_map, Nat.add_assoc, Nat.add_comm 1]
  | _, _ + 1, .i32 _ :: _, h | _, _ + 1, .v128 _ :: _, h | _, _ + 1, .flags _ :: _, h => False.elim h
theorem valsMatchCallArgs_eq {rb : MachineRegs} {n : Nat} {args : List Val} (h : valsMatchCallArgs rb 0 n args) :
    args = readCallArgVals rb n := by simpa [readCallArgVals] using valsMatchCallArgs_aux 0 n h

private theorem valsMatchEntryLocs_map_self {rb : MachineRegs} :
    ∀ (idxs : List (BitVec 5)),
      valsMatchEntryLocs rb (idxs.map fun i => (.gpr i, .i64)) (idxs.map fun i => .i64 (rb.readReg64 (.gpr i)))
  | [] => trivial | _ :: is => ⟨rfl, valsMatchEntryLocs_map_self is⟩
private theorem valsMatchEntryLocs_map_eq {rb : MachineRegs} :
    ∀ (idxs : List (BitVec 5)) {args : List Val},
      valsMatchEntryLocs rb (idxs.map fun i => (.gpr i, .i64)) args →
      args = idxs.map fun i => .i64 (rb.readReg64 (.gpr i))
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => False.elim h
  | _ :: is, .i64 _ :: _, ⟨hv, hr⟩ => by rw [← hv, valsMatchEntryLocs_map_eq is hr]; rfl
  | _ :: _, .i32 _ :: _, h | _ :: _, .v128 _ :: _, h | _ :: _, .flags _ :: _, h => False.elim h
theorem valsMatchEntryLocs_self (n : Nat) (rb : MachineRegs) :
    valsMatchEntryLocs rb (abiEntryLocs n) (readCallArgVals rb n) := by
  simpa [abiEntryLocs, readCallArgVals, List.map_map, Function.comp_def] using
    valsMatchEntryLocs_map_self (rb := rb) ((List.range n).map (BitVec.ofNat 5))
theorem valsMatchEntryLocs_eq {rb : MachineRegs} {n : Nat} {args : List Val}
    (h : valsMatchEntryLocs rb (abiEntryLocs n) args) : args = readCallArgVals rb n := by
  have h' : valsMatchEntryLocs rb (((List.range n).map (BitVec.ofNat 5)).map fun i => (.gpr i, .i64)) args := by
    simpa [abiEntryLocs, List.map_map, Function.comp_def] using h
  simpa [readCallArgVals, List.map_map, Function.comp_def] using valsMatchEntryLocs_map_eq _ h'

private theorem valsMatchRetRegs_map_eq {rb : MachineRegs} :
    ∀ (regs : List Reg) {rets : List Val},
      valsMatchRetRegs rb (regs.map fun r => (r, .i64)) rets → rets = regs.map fun r => .i64 (rb.readReg64 r)
  | [], [], _ => rfl | [], _ :: _, h | _ :: _, [], h => False.elim h
  | _ :: rs, .i64 _ :: _, ⟨hv, hr⟩ => by rw [← hv, valsMatchRetRegs_map_eq rs hr]; rfl
  | _ :: _, .i32 _ :: _, h | _ :: _, .v128 _ :: _, h | _ :: _, .flags _ :: _, h => False.elim h
theorem valsMatchRetRegs_eq {rb : MachineRegs} {r : Nat} {rets : List Val}
    (hr : r ≤ 2) (h : valsMatchRetRegs rb (abiRetRegs r) rets) : rets = readCallRetVals rb r := by
  match r with
  | 0 => exact valsMatchRetRegs_map_eq [] h | 1 => exact valsMatchRetRegs_map_eq [.gpr 0#5] h
  | 2 => exact valsMatchRetRegs_map_eq [.gpr 0#5, .gpr 1#5] h | _ + 3 => omega

private theorem valsMatchRetLocs_eq_or_len_gt {rb : MachineRegs} {r : Nat}
    {vrs : List VReg} {rets : List Val}
    (hr : r ≤ 2) (h : valsMatchRetLocs rb (abiRetRegs r) vrs rets) :
    rets = readCallRetVals rb r ∨ r < rets.length := by
  cases vrs with
  | nil => exact Or.inl (valsMatchRetRegs_eq hr h)
  | cons _ _ =>
    rcases h with ⟨g, vs, rfl, hg, hv⟩
    have hg_eq := valsMatchRetRegs_eq hr hg
    cases vs with
    | nil => cases hv
    | cons _ _ =>
      right
      rw [hg_eq, List.length_append, readCallRetVals_length hr]
      simp

/-! ## 2. Direct `AbiSpec → IRCallSpec` Lifting -/

@[expose] def abiCallPre (s : AbiSpec) (argCount : Nat) (args : List Val) : SepProp :=
  Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ s.pre
@[expose] def abiCallPost (s : AbiSpec) (args : List Val) : Nat → List Val → SepProp
  | 0, [] => s.post (regsOfArgs args) {} | 1, [.i64 r0] => s.post (regsOfArgs args) { x0 := r0 }
  | 2, [.i64 r0, .i64 r1] => s.post (regsOfArgs args) { x0 := r0, x1 := r1 } | _, _ => ⌜False⌝
/-- Lift a `AtomSep.AbiSpec` (`0..6` `i64` args, `0..2` `i64` rets) directly into `IRCallSpec`. -/
@[expose] def abiCallSpec (argCount retCount : Nat) (s : AbiSpec) : IRCallSpec :=
  { pre := abiCallPre s argCount, post := fun args rv => abiCallPost s args retCount rv }
/-- Return-arity-polymorphic postcondition adapter for indirect calls (`BLR` / tail `BR`),
    matching `abiCallPost` identically when `args.length = argCount` and `rv.length = retCount`. -/
@[expose] def abiCallPostAddr (s : AbiSpec) (argCount retCount : Nat) (args rv : List Val) : SepProp :=
  if args.length == argCount then
    match retCount, rv with
    | 0, _ => s.post (regsOfArgs args) {}
    | 1, .i64 r0 :: _ => s.post (regsOfArgs args) { x0 := r0 }
    | 1, [] => ∃ₛ r0 : BitVec 64, s.post (regsOfArgs args) { x0 := r0 }
    | 2, [.i64 r0, .i64 r1] => s.post (regsOfArgs args) { x0 := r0, x1 := r1 }
    | 2, [.i64 r0] => ∃ₛ r1 : BitVec 64, s.post (regsOfArgs args) { x0 := r0, x1 := r1 }
    | 2, [] => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, s.post (regsOfArgs args) { x0 := r0, x1 := r1 }
    | _, _ => ⌜True⌝
  else ⌜True⌝
/-- Lift a `AtomSep.AbiSpec` (`0..6` `i64` args, `0..2` `i64` rets) into an `IRCallSpec` suitable for
    `CalleeEnv.hasCallAddr` and `calleeAddrOk_abi` (supports any caller `argCount ≤ 8, retCount ≤ 2`). -/
@[expose] def abiCallSpecAddr (argCount retCount : Nat) (s : AbiSpec) : IRCallSpec :=
  { pre := abiCallPre s argCount, post := fun args rv => abiCallPostAddr s argCount retCount args rv }
/-- Witness that `s` inspects only `x0..x(argCount-1)` and `x0..x(retCount-1)`; `{}` discharges standard specs. -/
structure OnlyArgsRets (argCount retCount : Nat) (s : AbiSpec) : Prop where
  pre_eq : ∀ rb : MachineRegs, s.pre (regsOfArgs (readCallArgVals rb argCount)) = s.pre rb :=
    by intro rb; first | rfl | (cases rb; rfl)
  post_eq : ∀ rb rb' : MachineRegs,
    s.post (regsOfArgs (readCallArgVals rb argCount)) (regsOfRets (readCallRetVals rb' retCount)) =
      s.post rb rb' :=
    by intro rb rb'; first | rfl | (cases rb; rfl) | (cases rb'; rfl) | (cases rb; cases rb'; rfl)

theorem regsOfArgs_readCallArgVals_0 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 0) = {} := rfl
theorem regsOfArgs_readCallArgVals_1 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 1) = { x0 := rb.x0 } := rfl
theorem regsOfArgs_readCallArgVals_2 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 2) = { x0 := rb.x0, x1 := rb.x1 } := rfl
theorem regsOfArgs_readCallArgVals_3 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 3) = { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } := rfl
theorem regsOfArgs_readCallArgVals_4 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 4) = { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3 } := rfl
theorem regsOfArgs_readCallArgVals_5 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 5) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4 } := rfl
theorem regsOfArgs_readCallArgVals_6 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 6) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } := rfl
theorem regsOfArgs_readCallArgVals_7 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 7) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6 } := rfl
theorem regsOfArgs_readCallArgVals_8 (rb : MachineRegs) :
    regsOfArgs (readCallArgVals rb 8) =
      { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6, x7 := rb.x7 } := rfl

theorem regsOfRets_readCallRetVals_0 (rb : MachineRegs) :
    regsOfRets (readCallRetVals rb 0) = {} := rfl
theorem regsOfRets_readCallRetVals_1 (rb : MachineRegs) :
    regsOfRets (readCallRetVals rb 1) = { x0 := rb.x0 } := rfl
theorem regsOfRets_readCallRetVals_2 (rb : MachineRegs) :
    regsOfRets (readCallRetVals rb 2) = { x0 := rb.x0, x1 := rb.x1 } := rfl

theorem regsOfArgs_readCallArgVals_eq (rb : MachineRegs) {n i : Nat} (hi : i < n) (hn : n ≤ 8) :
    (regsOfArgs (readCallArgVals rb n)).readReg64 (.gpr (BitVec.ofNat 5 i)) =
      rb.readReg64 (.gpr (BitVec.ofNat 5 i)) := by
  match n with
  | 0 => exact absurd hi (Nat.not_lt_zero _)
  | 1 => match i with | 0 => rfl | _ + 1 => omega
  | 2 => match i with | 0 | 1 => rfl | _ + 2 => omega
  | 3 => match i with | 0 | 1 | 2 => rfl | _ + 3 => omega
  | 4 => match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  | 5 => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => omega
  | 6 => match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
  | 7 => match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => omega
  | 8 => match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  | _ + 9 => omega

theorem regsOfRets_readCallRetVals_eq (rb : MachineRegs) {r j : Nat} (hj : j < r) (hr : r ≤ 2) :
    (regsOfRets (readCallRetVals rb r)).readReg64 (.gpr (BitVec.ofNat 5 j)) =
      rb.readReg64 (.gpr (BitVec.ofNat 5 j)) := by
  have hr_c : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  have hj_c : j = 0 ∨ j = 1 := by omega
  rcases hr_c with rfl | rfl | rfl <;> rcases hj_c with rfl | rfl <;> first | rfl | omega

theorem readCallArgVals_regsOfArgs_readCallArgVals (rb : MachineRegs) {n₁ n₂ : Nat}
    (hle : n₁ ≤ n₂) (hn₂ : n₂ ≤ 8) :
    readCallArgVals (regsOfArgs (readCallArgVals rb n₂)) n₁ = readCallArgVals rb n₁ := by
  change (List.range n₁).map (fun i => Val.i64 ((regsOfArgs (readCallArgVals rb n₂)).readReg64 (.gpr (BitVec.ofNat 5 i)))) =
    (List.range n₁).map (fun i => Val.i64 (rb.readReg64 (.gpr (BitVec.ofNat 5 i))))
  apply List.map_congr_left
  intro i hi
  rw [regsOfArgs_readCallArgVals_eq rb (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hle) hn₂]

theorem readCallRetVals_regsOfRets_readCallRetVals (rb : MachineRegs) {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) (hr₂ : r₂ ≤ 2) :
    readCallRetVals (regsOfRets (readCallRetVals rb r₂)) r₁ = readCallRetVals rb r₁ := by
  have h1 : r₁ = 0 ∨ r₁ = 1 ∨ r₁ = 2 := by omega
  have h2 : r₂ = 0 ∨ r₂ = 1 ∨ r₂ = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first | rfl | omega

/-- Constant `AbiSpec` whose `pre`/`post` ignore registers satisfies `OnlyArgsRets` for any `(n, r)`. -/
theorem OnlyArgsRets.of_const {n r k : Nat} {P Q : SepProp} :
    OnlyArgsRets n r { pre := fun _ => P, post := fun _ _ => Q, stackNeed := k } :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Frame a register-independent resource `P` onto the left of `s.pre`. -/
theorem OnlyArgsRets.frame_pre {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (P : SepProp) :
    OnlyArgsRets n r { s with pre := fun rb => P ∗ s.pre rb } :=
  ⟨fun rb => congrArg (P ∗ ·) (h.pre_eq rb), h.post_eq⟩

/-- Frame a register-independent resource `P` onto the right of `s.pre`. -/
theorem OnlyArgsRets.frame_pre_right {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (P : SepProp) :
    OnlyArgsRets n r { s with pre := fun rb => s.pre rb ∗ P } :=
  ⟨fun rb => congrArg (· ∗ P) (h.pre_eq rb), h.post_eq⟩

/-- Frame a register-independent resource `Q` onto the left of `s.post`. -/
theorem OnlyArgsRets.frame_post {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (Q : SepProp) :
    OnlyArgsRets n r { s with post := fun rb rb' => Q ∗ s.post rb rb' } :=
  ⟨h.pre_eq, fun rb rb' => congrArg (Q ∗ ·) (h.post_eq rb rb')⟩

/-- Frame a register-independent resource `Q` onto the right of `s.post`. -/
theorem OnlyArgsRets.frame_post_right {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (Q : SepProp) :
    OnlyArgsRets n r { s with post := fun rb rb' => s.post rb rb' ∗ Q } :=
  ⟨h.pre_eq, fun rb rb' => congrArg (· ∗ Q) (h.post_eq rb rb')⟩

/-- Frame a register-independent invariant `F` onto both `s.pre` and `s.post` (`s.frame F`). -/
theorem OnlyArgsRets.frame {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (F : SepProp) :
    OnlyArgsRets n r (s.frame F) :=
  ⟨fun rb => congrArg (· ∗ F) (h.pre_eq rb), fun rb rb' => congrArg (· ∗ F) (h.post_eq rb rb')⟩

/-- Changing `stackNeed` preserves `OnlyArgsRets`. -/
theorem OnlyArgsRets.withStackNeed {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s) (k : Nat) :
    OnlyArgsRets n r { s with stackNeed := k } :=
  ⟨h.pre_eq, h.post_eq⟩

/-- Monotonicity of `OnlyArgsRets`: a spec depending only on `(n₁, r₁)` registers also depends only
    on any larger `(n₂, r₂)` window (`n₁ ≤ n₂ ≤ 8`, `r₁ ≤ r₂ ≤ 2`). -/
theorem OnlyArgsRets.weaken {n₁ n₂ r₁ r₂ : Nat} {s : AbiSpec}
    (h : OnlyArgsRets n₁ r₁ s) (hn : n₁ ≤ n₂ := by omega) (hn₂ : n₂ ≤ 8 := by decide)
    (hr : r₁ ≤ r₂ := by omega) (hr₂ : r₂ ≤ 2 := by decide) :
    OnlyArgsRets n₂ r₂ s :=
  ⟨fun rb => by
     rw [← h.pre_eq (regsOfArgs (readCallArgVals rb n₂)),
       readCallArgVals_regsOfArgs_readCallArgVals rb hn hn₂, h.pre_eq rb],
   fun rb rb' => by
     rw [← h.post_eq (regsOfArgs (readCallArgVals rb n₂)) (regsOfRets (readCallRetVals rb' r₂)),
       readCallArgVals_regsOfArgs_readCallArgVals rb hn hn₂,
       readCallRetVals_regsOfRets_readCallRetVals rb' hr hr₂, h.post_eq rb rb']⟩

/-- Construct `OnlyArgsRets` from pointwise register-equality hypotheses, avoiding manual
    `regsOfArgs` / `readCallArgVals` unfolding on specs wrapping non-`@[expose]` definitions. -/
theorem OnlyArgsRets.of_regs_eq {n r : Nat} {s : AbiSpec}
    (hpre : ∀ rb₁ rb₂ : MachineRegs,
      (∀ i < n, rb₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = rb₂.readReg64 (.gpr (BitVec.ofNat 5 i))) →
      s.pre rb₁ = s.pre rb₂)
    (hpost : ∀ rb₁ rb₂ rb₁' rb₂' : MachineRegs,
      (∀ i < n, rb₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = rb₂.readReg64 (.gpr (BitVec.ofNat 5 i))) →
      (∀ j < r, rb₁'.readReg64 (.gpr (BitVec.ofNat 5 j)) = rb₂'.readReg64 (.gpr (BitVec.ofNat 5 j))) →
      s.post rb₁ rb₁' = s.post rb₂ rb₂')
    (hn : n ≤ 8 := by decide) (hr : r ≤ 2 := by decide) :
    OnlyArgsRets n r s :=
  ⟨fun rb => hpre _ rb fun _ hi => regsOfArgs_readCallArgVals_eq rb hi hn,
   fun rb rb' => hpost _ rb _ rb'
     (fun _ hi => regsOfArgs_readCallArgVals_eq rb hi hn)
     (fun _ hj => regsOfRets_readCallRetVals_eq rb' hj hr)⟩
private theorem onlyArgsRets_frame {n r : Nat} {s : AbiSpec} (h : OnlyArgsRets n r s)
    (upd : MachineRegs → BitVec 64 → MachineRegs)
    (hargs : ∀ rb v, readCallArgVals (upd rb v) n = readCallArgVals rb n) :
    (∀ rb v, s.pre (upd rb v) = s.pre rb) ∧ (∀ rb rb' v, s.post (upd rb v) rb' = s.post rb rb') :=
  ⟨fun rb v => by rw [← h.pre_eq (upd rb v), hargs, h.pre_eq],
   fun rb rb' v => by rw [← h.post_eq (upd rb v) rb', hargs, h.post_eq]⟩
private theorem readCallArgVals_congr {rb₁ rb₂ : MachineRegs} {n : Nat}
    (h : ∀ i < n, rb₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = rb₂.readReg64 (.gpr (BitVec.ofNat 5 i))) :
    readCallArgVals rb₁ n = readCallArgVals rb₂ n :=
  List.map_congr_left fun i hi => congrArg Val.i64 (h i (List.mem_range.mp hi))

private theorem readCallArgVals_upd_x30 (rb : MachineRegs) (v : BitVec 64) {n : Nat} (hn : n ≤ 8) :
    readCallArgVals { rb with x30 := v } n = readCallArgVals rb n :=
  readCallArgVals_congr fun i hi =>
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => by omega

private theorem readCallArgVals_upd_x16 (rb : MachineRegs) (v : BitVec 64) {n : Nat} (hn : n ≤ 8) :
    readCallArgVals { rb with x16 := v } n = readCallArgVals rb n :=
  readCallArgVals_congr fun i hi =>
    match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => by omega

theorem OnlyArgsRets.frameX30 {n r : Nat} {s : AbiSpec} (hn : n ≤ 8) (h : OnlyArgsRets n r s) : s.FrameX30 :=
  onlyArgsRets_frame h (fun rb v => { rb with x30 := v }) fun rb v => readCallArgVals_upd_x30 rb v hn
theorem OnlyArgsRets.frameX16 {n r : Nat} {s : AbiSpec} (hn : n ≤ 8) (h : OnlyArgsRets n r s) : s.FrameX16 :=
  onlyArgsRets_frame h (fun rb v => { rb with x16 := v }) fun rb v => readCallArgVals_upd_x16 rb v hn
private theorem packArgsAux_read {n : Nat} (rb0 : MachineRegs) :
    ∀ (i : Nat) (rb : MachineRegs),
      ∃ out, packArgsAux rb i n ((List.range n).map fun k => .i64 (rb0.readReg64 (.gpr (BitVec.ofNat 5 (i + k))))) = some out := by
  induction n with
  | zero => intro _ rb; exact ⟨rb, rfl⟩
  | succ m ih =>
    intro i rb; rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simpa [packArgsAux, Function.comp_def, Nat.add_assoc, Nat.add_comm 1] using
      ih (i + 1) (rb.writeReg64 (.gpr (BitVec.ofNat 5 i)) (rb0.readReg64 (.gpr (BitVec.ofNat 5 (i + 0)))))
private theorem readCallArgVals_length (rb : MachineRegs) (n : Nat) :
    (readCallArgVals rb n).length = n := by
  rw [readCallArgVals, List.length_map, List.length_range]

private theorem ret_len_gt_false {r : Nat} {rv : List Val} (hr : r ≤ 2) (hgt : r < rv.length) :
    (r = 0 ∧ ∃ a t, rv = a :: t) ∨ (r = 1 ∧ ∃ a b t, rv = a :: b :: t) ∨ (r = 2 ∧ ∃ a b c t, rv = a :: b :: c :: t) := by
  match r, rv with
  | 0, [] => cases hgt
  | 0, a :: t => exact Or.inl ⟨rfl, a, t, rfl⟩
  | 1, [] => cases hgt
  | 1, [_] => exact absurd hgt (Nat.lt_irrefl _)
  | 1, a :: b :: t => exact Or.inr (Or.inl ⟨rfl, a, b, t, rfl⟩)
  | 2, [] => cases hgt
  | 2, [_] => cases hgt with | step h => cases h
  | 2, [_, _] => exact absurd hgt (Nat.lt_irrefl _)
  | 2, a :: b :: c :: t => exact Or.inr (Or.inr ⟨rfl, a, b, c, t, rfl⟩)
  | _ + 3, _ => omega

private theorem packArgsAux_read0 (rb0 : MachineRegs) (n : Nat) (rb : MachineRegs) :
    ∃ out, packArgsAux rb 0 n (readCallArgVals rb0 n) = some out := by
  simpa [readCallArgVals] using packArgsAux_read (n := n) rb0 0 rb

private theorem abiCallPre_read (n : Nat) (s : AbiSpec) (rb : MachineRegs) :
    abiCallPre s n (readCallArgVals rb n) = s.pre (regsOfArgs (readCallArgVals rb n)) := by
  obtain ⟨out, hout⟩ := packArgsAux_read0 rb n {}
  rw [regsOfArgs_eq_packArgsAux, readCallArgVals_length, abiCallPre, hout]; rfl
private theorem abiCallPost_read {r : Nat} (hr : r ≤ 2) (s : AbiSpec) (args : List Val) (rb' : MachineRegs) :
    abiCallPost s args r (readCallRetVals rb' r) = s.post (regsOfArgs args) (regsOfRets (readCallRetVals rb' r)) := by
  match r with | 0 | 1 | 2 => rfl | _ + 3 => omega
theorem abiCallPre_entails_of_only {n r : Nat} {s : AbiSpec} (honly : OnlyArgsRets n r s)
    {rb : MachineRegs} {args : List Val} (hargs : valsMatchCallArgs rb 0 n args) :
    (abiCallSpec n r s).pre args ⊢ s.pre rb := by
  rw [valsMatchCallArgs_eq hargs]; change abiCallPre s n (readCallArgVals rb n) ⊢ s.pre rb
  rw [abiCallPre_read, honly.pre_eq]; exact Entails.rfl
theorem abiCallPost_entails_of_only {n r : Nat} {s : AbiSpec} (hr : r ≤ 2) (honly : OnlyArgsRets n r s)
    {rb rb' : MachineRegs} {args : List Val} (hargs : valsMatchCallArgs rb 0 n args) :
    s.post rb rb' ⊢ (abiCallSpec n r s).post args (readCallRetVals rb' r) := by
  rw [valsMatchCallArgs_eq hargs]
  change s.post rb rb' ⊢ abiCallPost s (readCallArgVals rb n) r (readCallRetVals rb' r)
  rw [abiCallPost_read hr, honly.post_eq]; exact Entails.rfl

/-! ## 3. `CalleeEnv` & `CalleeAbiEnv` Builders -/

@[expose] def calleePredAt : List (IRCallSpec → Prop) → SymId → IRCallSpec → Prop
  | [], _ => fun _ => False | P :: _, 0 => P | _ :: rest, n + 1 => calleePredAt rest n
@[expose] def symAddrOfSigs (pl : LinkPlacement) (symSigs : List (TargetRef × Nat × Nat)) (i : SymId) : BitVec 64 :=
  match symSigs[i]? with | some (t, _, _) => pl.targetBase t | none => 0#64
@[expose] def calleeEnvOfList (pl : LinkPlacement) (symSigs : List (TargetRef × Nat × Nat))
    (specs : List (IRCallSpec → Prop)) : CalleeEnv :=
  { symAddr := symAddrOfSigs pl symSigs, hasCall := calleePredAt specs }
@[expose] def calleeEnvOfListWithAddr (pl : LinkPlacement) (symSigs : List (TargetRef × Nat × Nat))
    (specs : List (IRCallSpec → Prop)) (addrSpecs : BitVec 64 → IRCallSpec → Prop) : CalleeEnv :=
  { symAddr := symAddrOfSigs pl symSigs, hasCall := calleePredAt specs, hasCallAddr := addrSpecs }
@[expose] def calleeEnvEmpty (pl : LinkPlacement) (symSigs : List (TargetRef × Nat × Nat) := []) : CalleeEnv :=
  calleeEnvOfList pl symSigs []

private theorem symAddrOfSigs_eq {pl : LinkPlacement} {symSigs : List (TargetRef × Nat × Nat)}
    {symId : SymId} {tgt : TargetRef} {ac rc : Nat} (hsig : symSigs[symId]? = some (tgt, ac, rc)) :
    symAddrOfSigs pl symSigs symId = pl.targetBase tgt := by
  unfold symAddrOfSigs; rw [hsig]

private theorem relocSiteAt_offset {relocs : List RelocSite} {off : Nat} {r : RelocSite}
    (hr : relocSiteAt relocs off = some r) : r.offset = off := by
  unfold relocSiteAt at hr
  exact beq_iff_eq.mp (List.find?_some (p := fun (r : RelocSite) => r.offset == off) hr)
theorem callTarget_eq_targetBase_of_noVeneers {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {target : TargetRef}
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = target → pl.veneerAt atom.id r.offset = none)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = target) :
    pl.callTarget atom.id off target = pl.targetBase target := by
  rcases hreloc with ⟨r, hr, hkind, _, htgt⟩; unfold relocSiteAt at hr
  have hoff : r.offset = off := relocSiteAt_offset hr
  rw [← hoff]; simp [LinkPlacement.callTarget, hnoVen r (List.mem_of_find?_eq_some hr) hkind htgt]
theorem callTarget_eq_symAddr_of_noVeneers {atom : CodeAtom} {pl : LinkPlacement} {off : Nat} {symName : String}
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .sym symName false) :
    pl.callTarget atom.id off (.sym symName false) = pl.symAddr symName :=
  callTarget_eq_targetBase_of_noVeneers hnoVen hreloc

theorem callTargetAddend_eq_targetBase_of_noVeneers {atom : CodeAtom} {pl : LinkPlacement}
    {off : Nat} {sigTarget target : TargetRef} {addend : Int}
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      effectiveCallTarget r.target r.addend = sigTarget → pl.veneerAt atom.id r.offset = none)
    (heff : effectiveCallTarget target addend = sigTarget)
    (hva : validCallAddend target addend = true)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧
      (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = target) :
    pl.callTargetAddend atom.id off target addend = pl.targetBase sigTarget := by
  rcases hreloc with ⟨r, hr, hkind, hadd, htgt⟩; unfold relocSiteAt at hr
  have hoff : r.offset = off := relocSiteAt_offset hr
  have heff_r : effectiveCallTarget r.target r.addend = sigTarget := by rw [htgt, hadd]; exact heff
  rw [← hoff]
  simp only [LinkPlacement.callTargetAddend, hnoVen r (List.mem_of_find?_eq_some hr) hkind heff_r,
    Option.getD_none, resolveTarget_eq_targetBase_effectiveCallTarget pl hva, heff]

/-- Whether a `TargetRef` has zero section offset (`.sym _ _` or `.atom _ 0`). -/
@[expose] def isZeroOffTarget : TargetRef → Bool
  | .atom _ 0 => true
  | .sym _ _ => true
  | .atom _ (_ + 1) => false

private theorem effectiveCallTarget_eq_of_zero {sigTarget target : TargetRef} {addend : Int}
    (heff : effectiveCallTarget target addend = sigTarget) (hva : validCallAddend target addend = true)
    (hz : isZeroOffTarget sigTarget = true) :
    target = sigTarget ∧ addend = 0 := by
  cases target with
  | sym name weak =>
    have h0 : addend = 0 := beq_iff_eq.mp hva
    simp only [effectiveCallTarget] at heff
    exact ⟨heff, h0⟩
  | atom id secOff =>
    have hnn : 0 ≤ addend := of_decide_eq_true hva
    simp only [effectiveCallTarget, hnn, ↓reduceIte] at heff
    subst heff
    cases hsum : secOff + addend.toNat with
    | zero =>
      have hs0 : secOff = 0 := by omega
      have ha0 : addend.toNat = 0 := by omega
      have h0 : addend = 0 := by omega
      subst hs0; subst h0; exact ⟨rfl, rfl⟩
    | succ k =>
      simp [isZeroOffTarget, hsum] at hz

private theorem isUndefWeakTarget_of_effective {pl : LinkPlacement} {sigTarget target : TargetRef} {addend : Int}
    (heff : effectiveCallTarget target addend = sigTarget) (hva : validCallAddend target addend = true)
    (hndef : pl.isUndefWeakTarget sigTarget = false) :
    pl.isUndefWeakTarget target = false := by
  cases target with
  | atom _ _ => rfl
  | sym name weak =>
    have h0 : addend = 0 := beq_iff_eq.mp hva
    simp only [effectiveCallTarget] at heff
    rw [heff]; exact hndef

private theorem callTargetAddend_zero (pl : LinkPlacement) (aid : AtomId) (off : Nat) (tgt : TargetRef) :
    pl.callTargetAddend aid off tgt 0 = pl.callTarget aid off tgt := by
  unfold LinkPlacement.callTargetAddend LinkPlacement.callTarget
  cases pl.veneerAt aid off <;> simp

private theorem effectiveCallTarget_atom_zero (id : AtomId) :
    effectiveCallTarget (.atom id 0) 0 = .atom id 0 := rfl

private theorem targetBase_atom_zero (pl : LinkPlacement) (calleeId : AtomId) :
    pl.targetBase (.atom calleeId 0) = pl.atomAddr calleeId :=
  BitVec.add_zero _

section CalleeBuilders
variable {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
  {ctx : SepProp} {maxCalleeStack : Nat} {symSigs : List (TargetRef × Nat × Nat)}
  {sretSyms : List SymId} {flavor : AbiFlavor}
@[expose] def CalleeEntryOk (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (symId : SymId) (P : IRCallSpec → Prop) (sretSyms : List SymId := [])
    (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (off : Nat) (target : TargetRef) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (target, argCount, retCount) →
    (match target with
     | .atom id 0 =>
         if id == atom.id then
           (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) ∨
           relocSiteAt atom.relocs off = none
         else
           ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0
     | .atom id (k + 1) =>
         ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
           validCallAddend r.target r.addend = true ∧ effectiveCallTarget r.target r.addend = .atom id (k + 1)
     | .sym name weak =>
         ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .sym name weak) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit
        (match target with
         | .atom id 0 =>
             if id == atom.id then
               match relocSiteAt atom.relocs off with
               | some _ => pl.callTarget atom.id off target
               | none => pl.atomAddr atom.id
             else pl.callTarget atom.id off target
         | .atom _ (_ + 1) =>
             match relocSiteAt atom.relocs off with
             | some r => pl.callTargetAddend atom.id off r.target r.addend
             | none => pl.targetBase target
         | .sym _ _ => pl.callTarget atom.id off target)
        ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))
/-- Data-symbol entry `(target, 0, 0)` used only by `adrpAdd` (never called via `.call26`/`.jump26`). -/
theorem calleeEntryOk_data {symId : SymId} :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId (fun _ => False) sretSyms flavor :=
  fun _ _ _ _ _ h => False.elim h
/-- Discharge `CalleeEntryOk` with zero linker-veneer obligations whenever every spec matching `P`
    has a `False` precondition (`irSpec.pre args ⊢ ⌜False⌝`). -/
theorem calleeEntryOk_falsePre {symId : SymId} {P : IRCallSpec → Prop}
    (hfalse : ∀ irSpec, P irSpec → ∀ args, irSpec.pre args ⊢ ⌜False⌝)
    (hndef : ∀ target ac rc, symSigs[symId]? = some (target, ac, rc) →
      pl.isUndefWeakTarget target = false := by
        intro target _ _ h
        first
        | (cases h; rfl)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; rfl)) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor := by
  intro off target ac rc irSpec hP hsig _ _ _
  refine ⟨hndef target ac rc hsig,
    { pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 },
    ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Nat.zero_le _, abiCallOk_false,
    fun _ argVals _ => hfalse irSpec hP argVals,
    fun _ _ _ _ _ => pure_elim False.elim⟩
theorem calleeEntryOk_abi_atTargetAddend {symId : SymId} {sigTarget : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (sigTarget, argCount, retCount))
    (hok : ∀ off target addend irSpec,
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor)
    (hself : ∀ off irSpec, sigTarget = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget sigTarget = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor := by
  have hmk : ∀ (addr : BitVec 64) (irSpec : IRCallSpec) (abiSpec : AbiSpec),
      irSpec = abiCallSpec argCount retCount abiSpec →
      OnlyArgsRets argCount retCount abiSpec →
      abiSpec.stackNeed ≤ maxCalleeStack →
      AbiCallOk onExit addr ctx abiSpec flavor →
      ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit addr ctx abiSpec flavor ∧
        (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
    intro addr irSpec abiSpec heq honly hstack habi
    subst heq
    exact ⟨abiSpec, honly.frameX30 harg, hstack, habi,
      fun _ _ h => abiCallPre_entails_of_only honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h),
      fun _ _ _ h _ => abiCallPost_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h)⟩
  intro off tgt ac rc irSpec hP hsig' hrel _ _
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
  cases sigTarget with
  | sym name weak =>
    obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
      hok off (.sym name weak) 0 irSpec rfl rfl hrel hP
    exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
      (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with hrel | hnone
        · rcases hrel with ⟨r, hr, hk, ha, ht⟩
          rw [hr]
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hok off (.atom id 0) 0 irSpec (effectiveCallTarget_atom_zero id) rfl ⟨r, hr, hk, ha, ht⟩ hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
            (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
        · rw [hnone]
          have hid' : id = atom.id := beq_iff_eq.mp hid
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hself off irSpec (by rw [hid']) hnone hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
          hok off (.atom id 0) 0 irSpec (effectiveCallTarget_atom_zero id) rfl hrel hP
        exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
          (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
    | succ k =>
      dsimp only at hrel ⊢
      rcases hrel with ⟨r, hr, hk, hva, heff⟩
      rw [hr]
      obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
        hok off r.target r.addend irSpec heff hva ⟨r, hr, hk, rfl, rfl⟩ hP
      exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
theorem calleeEntryOk_abi_atTarget {symId : SymId} {target : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hok : ∀ off irSpec,
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTarget atom.id off target) ctx abiSpec flavor)
    (hself : ∀ off irSpec, target = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_atTargetAddend hsig
    (fun off tgt addend irSpec heff hva hreloc hP => by
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok off irSpec hreloc hP
      exact ⟨abiSpec, h1, h2, h3, (callTargetAddend_zero pl atom.id off _).symm ▸ habi⟩)
    hself harg hret hndef hnotSret
theorem calleeEntryOk_abi_target {symId : SymId} {target : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = target → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_atTarget hsig
    (fun _ irSpec hreloc hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [callTarget_eq_targetBase_of_noVeneers hnoVen hreloc]; exact habi⟩)
    (fun _ irSpec htgt _ hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [htgt] at habi; simpa [LinkPlacement.targetBase] using habi⟩)
    harg hret hndef hnotSret hz
/-- Alternate-entry `.atom calleeId secOff` callee entry (for non-zero `.call26`/`.jump26` addends
    targeting offset `secOff` inside a merged multi-entry section atom). -/
theorem calleeEntryOk_abi_atom_off {symId : SymId} {calleeId : AtomId} {secOff : Nat}
    {argCount retCount : Nat} {P : IRCallSpec → Prop}
    (hsig : symSigs[symId]? = some (.atom calleeId secOff, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      effectiveCallTarget r.target r.addend = .atom calleeId secOff → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr calleeId + BitVec.ofNat 64 secOff) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_atTargetAddend hsig
    (fun _ _ _ irSpec heff hva hreloc hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by
        rw [callTargetAddend_eq_targetBase_of_noVeneers hnoVen heff hva hreloc]
        exact habi⟩)
    (fun _ irSpec htgt _ hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      cases htgt
      exact ⟨abiSpec, h1, h2, h3, by simpa using habi⟩)
    harg hret rfl hnotSret
theorem calleeEntryOk_abi {symId : SymId} {symName : String} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_target hsig hnoVen hok harg hret rfl hnotSret rfl
theorem calleeEntryOk_abi_atom {symId : SymId} {calleeId : AtomId} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_target hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hnotSret rfl
/-- Direct self-recursive callee entry `(.atom atom.id 0, argCount, retCount)` (for `RelocExpect.selfCall`). -/
theorem calleeEntryOk_abi_self {symId : SymId} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (.atom atom.id 0, argCount, retCount))
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec)
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .atom atom.id 0 → pl.veneerAt atom.id r.offset = none :=
      by intro r hr _ _; simp at hr)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms :=
  calleeEntryOk_abi_atom hsig hnoVen hok harg hret hnotSret
/-- Offset-list-filtered variant of `calleeEntryOk_abi_target`: discharges relocation-site veneer
    absence against an explicit list `offs` of call/jump offsets (checking `atom.relocs` coverage
    via `by decide`). -/
theorem calleeEntryOk_abi_target_atOffsets {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = target →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_target hsig (fun r hr hkind htgt => hnoVen r.offset (hrelocs r hr hkind htgt))
    hok harg hret hndef hnotSret hz
/-- Offset-list-filtered variant of `calleeEntryOk_abi` for `.sym symName false` callees. -/
theorem calleeEntryOk_abi_atOffsets {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym symName false →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_target_atOffsets offs hsig hnoVen hok hrelocs harg hret rfl hnotSret rfl
/-- Offset-list-filtered variant of `calleeEntryOk_abi_atom` for `.atom calleeId 0` callees. -/
theorem calleeEntryOk_abi_atom_atOffsets {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .atom calleeId 0 →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_target_atOffsets offs hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    hrelocs harg hret rfl hnotSret rfl
private theorem calleePredAt_eq_some :
    ∀ {specs : List (IRCallSpec → Prop)} {i : SymId} {s : IRCallSpec}, calleePredAt specs i s → ∃ P, specs[i]? = some P ∧ P s
  | [], _, _, h => False.elim h | P :: _, 0, _, h => ⟨P, rfl, h⟩
  | _ :: rest, _ + 1, _, h => calleePredAt_eq_some (specs := rest) h
private theorem calleeEntryOk_call26 {symId : SymId} {P : IRCallSpec → Prop}
    (h : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor)
    {off : Nat} {sigTarget tgt : TargetRef} {addend : Int} {ac rc : Nat} {irSpec : IRCallSpec}
    (hP : P irSpec) (hsig : symSigs[symId]? = some (sigTarget, ac, rc))
    (heff : effectiveCallTarget tgt addend = sigTarget)
    (hva : validCallAddend tgt addend = true)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = tgt)
    (harg : ac ≤ 8) (hret : rc ≤ 2) :
    pl.isUndefWeakTarget tgt = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off tgt addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' rc)) := by
  cases sigTarget with
  | sym name weak =>
    obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva rfl
    have hres := h off (.sym name weak) ac rc irSpec hP hsig hreloc harg hret
    rw [callTargetAddend_zero]; exact hres
  | atom id secOff =>
    cases secOff with
    | zero =>
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva rfl
      rcases hreloc with ⟨r, hr, hk, ha, ht⟩
      have harg_rel : (if id == atom.id then
            (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) ∨
            relocSiteAt atom.relocs off = none
          else
            ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) := by
        split
        · exact Or.inl ⟨r, hr, hk, ha, ht⟩
        · exact ⟨r, hr, hk, ha, ht⟩
      have hres := h off (.atom id 0) ac rc irSpec hP hsig harg_rel harg hret
      have haddr : (if (id == atom.id) = true then
          match relocSiteAt atom.relocs off with | some _ => pl.callTarget atom.id off (.atom id 0) | none => pl.atomAddr atom.id
          else pl.callTarget atom.id off (.atom id 0)) = pl.callTargetAddend atom.id off (.atom id 0) 0 := by
        rw [hr, callTargetAddend_zero]; split <;> rfl
      exact haddr ▸ hres
    | succ k =>
      rcases hreloc with ⟨r, hr, hk, ha, ht⟩
      have harg_rel : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          validCallAddend r.target r.addend = true ∧ effectiveCallTarget r.target r.addend = .atom id (k + 1) :=
        ⟨r, hr, hk, by rwa [ht, ha], by rwa [ht, ha]⟩
      have hres := h off (.atom id (k + 1)) ac rc irSpec hP hsig harg_rel harg hret
      have haddr : (match relocSiteAt atom.relocs off with
          | some r => pl.callTargetAddend atom.id off r.target r.addend
          | none => pl.targetBase (.atom id (k + 1))) = pl.callTargetAddend atom.id off tgt addend := by
        rw [hr]; change pl.callTargetAddend atom.id off r.target r.addend = _; rw [ht, ha]
      exact ⟨isUndefWeakTarget_of_effective heff hva hres.1, haddr ▸ hres.2⟩
private theorem calleeEntryOk_selfCall {symId : SymId} {P : IRCallSpec → Prop}
    (h : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor)
    {off : Nat} {ac rc : Nat} {irSpec : IRCallSpec}
    (hP : P irSpec) (hsig : symSigs[symId]? = some (.atom atom.id 0, ac, rc))
    (hnone : relocSiteAt atom.relocs off = none)
    (harg : ac ≤ 8) (hret : rc ≤ 2) :
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' rc)) := by
  have hid : (atom.id == atom.id) = true := beq_self_eq_true atom.id
  have hres := h off (.atom atom.id 0) ac rc irSpec hP hsig
    (by simp only [hid, ↓reduceIte]; exact Or.inr hnone) harg hret
  simp only [hid, ↓reduceIte, hnone] at hres
  exact hres.2
theorem calleeAbiEnv_ofList {specs : List (IRCallSpec → Prop)}
    (hall : ∀ i P, specs[i]? = some P → CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs i P sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs specs) sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hcall hsig heff hva hreloc harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOk_call26 (hall symId P hget) hP hsig heff hva hreloc harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOk_selfCall (hall symId P hget) hP hsig hnone harg hret,
   fun _ _ h => h⟩
theorem calleeAbiEnv_ofListWithAddr {specs : List (IRCallSpec → Prop)}
    {addrSpecs : BitVec 64 → IRCallSpec → Prop}
    (hall : ∀ i P, specs[i]? = some P → CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs i P sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfListWithAddr pl symSigs specs addrSpecs) sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hcall hsig heff hva hreloc harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOk_call26 (hall symId P hget) hP hsig heff hva hreloc harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOk_selfCall (hall symId P hget) hP hsig hnone harg hret,
   fun _ _ h => h⟩
/-- Combine two disjoint or overlapping indirect-callee contracts into a single `CalleeAddrOk`. -/
theorem calleeAddrOk_or {p1 p2 : BitVec 64 → IRCallSpec → Prop}
    (h1 : CalleeAddrOk onExit ctx maxCalleeStack p1 flavor)
    (h2 : CalleeAddrOk onExit ctx maxCalleeStack p2 flavor) :
    CalleeAddrOk onExit ctx maxCalleeStack (fun t s => p1 t s ∨ p2 t s) flavor := by
  intro target ac rc irSpec h harg hret
  rcases h with h | h
  · exact h1 target ac rc irSpec h harg hret
  · exact h2 target ac rc irSpec h harg hret
/-- Discharge `CalleeAddrOk` for functions with no indirect callees. -/
theorem calleeAddrOk_empty : CalleeAddrOk onExit ctx maxCalleeStack (fun _ _ => False) flavor :=
  fun _ _ _ _ h => False.elim h
private theorem packArgsAux_none_of_len_ne :
    ∀ {n i : Nat} {rb : MachineRegs} {args : List Val},
      args.length ≠ n → packArgsAux rb i n args = none
  | 0, _, _, [], h => absurd rfl h
  | 0, _, _, _ :: _, _ => rfl
  | _ + 1, _, _, [], _ => rfl
  | n + 1, i, rb, .i64 v :: rest, h =>
      packArgsAux_none_of_len_ne (n := n) (i := i + 1)
        (rb := rb.writeReg64 (.gpr (BitVec.ofNat 5 i)) v) (by simpa using h)
  | _ + 1, _, _, .i32 _ :: _, _ => rfl
  | _ + 1, _, _, .v128 _ :: _, _ => rfl
  | _ + 1, _, _, .flags _ :: _, _ => rfl
private theorem abiCallPostAddr_entails_of_only {n r rc : Nat} {s : AbiSpec}
    (hr : r ≤ 2) (hrc : rc ≤ 2) (honly : OnlyArgsRets n r s)
    {rb rb' : MachineRegs} {args : List Val}
    (hargs : valsMatchCallArgs rb 0 n args) :
    s.post rb rb' ⊢ abiCallPostAddr s n r args (readCallRetVals rb' rc) := by
  have heq := valsMatchCallArgs_eq hargs
  subst heq
  have hbeq : ((readCallArgVals rb n).length == n) = true := by
    rw [readCallArgVals_length]; exact beq_self_eq_true _
  unfold abiCallPostAddr
  rw [ite_eq_left hbeq]
  rw [← honly.post_eq rb rb']
  match r, rc with
  | 0, 0 | 0, 1 | 0, 2 => exact Entails.rfl
  | 1, 0 => exact sepExists_intro (fun r0 => s.post (regsOfArgs (readCallArgVals rb n)) { x0 := r0 }) rb'.x0
  | 1, 1 | 1, 2 => exact Entails.rfl
  | 2, 0 =>
    refine Entails.trans
      (sepExists_intro (fun r1 => s.post (regsOfArgs (readCallArgVals rb n)) { x0 := rb'.x0, x1 := r1 }) rb'.x1) ?_
    exact sepExists_intro (fun r0 => ∃ₛ r1, s.post (regsOfArgs (readCallArgVals rb n)) { x0 := r0, x1 := r1 }) rb'.x0
  | 2, 1 => exact sepExists_intro (fun r1 => s.post (regsOfArgs (readCallArgVals rb n)) { x0 := rb'.x0, x1 := r1 }) rb'.x1
  | 2, 2 => exact Entails.rfl
  | _ + 3, _ => omega
  | _, _ + 3 => omega
/-- Discharge `CalleeAddrOk` in 1 line from `abiCallSpecAddr` + `OnlyArgsRets` + `AbiCallOk`. -/
theorem calleeAddrOk_abi {addrSpecs : BitVec 64 → IRCallSpec → Prop}
    (hok : ∀ (target : BitVec 64) (irSpec : IRCallSpec),
      addrSpecs target irSpec →
      ∃ (argCount retCount : Nat) (abiSpec : AbiSpec),
        argCount ≤ 8 ∧ retCount ≤ 2 ∧
        irSpec = abiCallSpecAddr argCount retCount abiSpec ∧
        OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit target ctx abiSpec flavor) :
    CalleeAddrOk onExit ctx maxCalleeStack addrSpecs flavor := by
  intro target ac rc irSpec haddr _ hrc
  obtain ⟨n, r, abiSpec, hn8, hr2, rfl, honly, hstack, habi⟩ := hok target irSpec haddr
  refine ⟨abiSpec, honly.frameX30 hn8, hstack, habi, ?_, ?_, fun h => by simp [abiCallSpecAddr] at h⟩
  · intro rb argVals hargs
    by_cases heq : ac = n
    · subst heq; exact abiCallPre_entails_of_only honly hargs
    · have hlen : argVals.length ≠ n := by
        rw [valsMatchCallArgs_eq hargs]; simp [readCallArgVals, heq]
      change Option.elim (packArgsAux {} 0 n argVals) ⌜False⌝ abiSpec.pre ⊢ abiSpec.pre rb
      rw [packArgsAux_none_of_len_ne hlen]
      exact pure_elim False.elim
  · intro rb rb' argVals hargs _
    by_cases heq : ac = n
    · subst heq; exact abiCallPostAddr_entails_of_only hr2 hrc honly hargs
    · have hlen : (argVals.length == n) = false := by
        rw [valsMatchCallArgs_eq hargs]; simp [readCallArgVals, heq]
      change abiSpec.post rb rb' ⊢ abiCallPostAddr abiSpec n r argVals (readCallRetVals rb' rc)
      unfold abiCallPostAddr
      rw [hlen]
      exact pure_intro trivial
theorem calleeAbiEnv_empty {symSimdSigs : List (SymId × Nat × Nat)} :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvEmpty pl symSigs) sretSyms flavor symSimdSigs :=
  ⟨fun _ _ _ _ _ _ _ _ h => by simp [calleeEnvEmpty, calleeEnvOfList, calleePredAt] at h,
   fun _ _ _ _ hsig => by simp [calleeEnvEmpty, calleeEnvOfList, symAddrOfSigs, hsig],
   fun _ _ _ _ _ h => by simp [calleeEnvEmpty, calleeEnvOfList, calleePredAt] at h,
   fun _ _ h => h⟩
theorem calleeAbiEnv_1 {P0} (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0]) sretSyms flavor :=
  calleeAbiEnv_ofList fun i _ h => by match i with | 0 => cases h; exact h0 | _ + 1 => cases h
theorem calleeAbiEnv_2 {P0 P1} (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1]) sretSyms flavor :=
  calleeAbiEnv_ofList fun i _ h => by match i with | 0 => cases h; exact h0 | 1 => cases h; exact h1 | _ + 2 => cases h
theorem calleeAbiEnv_3 {P0 P1 P2} (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2]) sretSyms flavor :=
  calleeAbiEnv_ofList fun i _ h => by
    match i with | 0 => cases h; exact h0 | 1 => cases h; exact h1 | 2 => cases h; exact h2 | _ + 3 => cases h
theorem calleeAbiEnv_4 {P0 P1 P2 P3} (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 3 P3 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3]) sretSyms flavor :=
  calleeAbiEnv_ofList fun i _ h => by
    match i with
    | 0 => cases h; exact h0 | 1 => cases h; exact h1 | 2 => cases h; exact h2 | 3 => cases h; exact h3 | _ + 4 => cases h
/-- Positional list of `CalleeEntryOk` obligations aligned 1-to-1 with `specs` starting at `base`. -/
@[expose] def CalleeEntriesOk (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (sretSyms : List SymId) (flavor : AbiFlavor) (base : Nat) :
    List (IRCallSpec → Prop) → Prop
  | [] => True
  | P :: rest =>
      CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs base P sretSyms flavor ∧
      CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor (base + 1) rest
theorem calleeEntriesOk_nil {base : Nat} :
    CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor base [] := trivial
theorem calleeEntriesOk_cons {base : Nat} {P : IRCallSpec → Prop} {rest : List (IRCallSpec → Prop)}
    (h : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs base P sretSyms flavor)
    (hrest : CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor (base + 1) rest) :
    CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor base (P :: rest) :=
  ⟨h, hrest⟩
private theorem calleeEntriesOk_getElem? {specs : List (IRCallSpec → Prop)} :
    ∀ {base i : Nat} {P : IRCallSpec → Prop},
      CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor base specs →
      specs[i]? = some P →
      CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs (base + i) P sretSyms flavor := by
  induction specs with
  | nil => intro _ _ _ _ h; cases h
  | cons Q rest ih =>
      intro base i P ⟨hQ, hrest⟩ hget
      cases i with
      | zero => cases hget; exact hQ
      | succ j =>
          have h := ih hrest hget
          rwa [show base + (j + 1) = (base + 1) + j by omega]
theorem calleeAbiEnv_ofEntries {specs : List (IRCallSpec → Prop)}
    (h : CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor 0 specs) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs specs) sretSyms flavor :=
  calleeAbiEnv_ofList fun i P hget => by simpa using calleeEntriesOk_getElem? h hget
theorem calleeAbiEnvWithAddr_ofEntries {specs : List (IRCallSpec → Prop)}
    {addrSpecs : BitVec 64 → IRCallSpec → Prop}
    (h : CalleeEntriesOk onExit atom pl ctx maxCalleeStack symSigs sretSyms flavor 0 specs) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfListWithAddr pl symSigs specs addrSpecs) sretSyms flavor :=
  calleeAbiEnv_ofListWithAddr fun i P hget => by simpa using calleeEntriesOk_getElem? h hget
theorem calleeAbiEnv_5 {P0 P1 P2 P3 P4}
    (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 3 P3 sretSyms flavor)
    (h4 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 4 P4 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3, P4]) sretSyms flavor :=
  calleeAbiEnv_ofEntries ⟨h0, h1, h2, h3, h4, trivial⟩
theorem calleeAbiEnv_6 {P0 P1 P2 P3 P4 P5}
    (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 3 P3 sretSyms flavor)
    (h4 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 4 P4 sretSyms flavor)
    (h5 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 5 P5 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3, P4, P5]) sretSyms flavor :=
  calleeAbiEnv_ofEntries ⟨h0, h1, h2, h3, h4, h5, trivial⟩
theorem calleeAbiEnv_7 {P0 P1 P2 P3 P4 P5 P6}
    (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 3 P3 sretSyms flavor)
    (h4 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 4 P4 sretSyms flavor)
    (h5 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 5 P5 sretSyms flavor)
    (h6 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 6 P6 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3, P4, P5, P6]) sretSyms flavor :=
  calleeAbiEnv_ofEntries ⟨h0, h1, h2, h3, h4, h5, h6, trivial⟩
theorem calleeAbiEnv_8 {P0 P1 P2 P3 P4 P5 P6 P7}
    (h0 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 3 P3 sretSyms flavor)
    (h4 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 4 P4 sretSyms flavor)
    (h5 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 5 P5 sretSyms flavor)
    (h6 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 6 P6 sretSyms flavor)
    (h7 : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs 7 P7 sretSyms flavor) :
    CalleeAbiEnv onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3, P4, P5, P6, P7]) sretSyms flavor :=
  calleeAbiEnv_ofEntries ⟨h0, h1, h2, h3, h4, h5, h6, h7, trivial⟩

/-- Tail-call-aware per-entry contract for `CalleeAbiEnvTail`: `.call26` / self-calls require
    `abiSpec.stackNeed ≤ maxCalleeStack`, while `.jump26` tail calls only require
    `abiSpec.stackNeed ≤ tailMaxCalleeStack` (= `frameSize + maxCalleeStack`). -/
@[expose] def CalleeEntryOkTail (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack tailMaxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (symId : SymId) (P : IRCallSpec → Prop) (sretSyms : List SymId := [])
    (flavor : AbiFlavor := .sysv) : Prop :=
  (∀ (off : Nat) (sigTarget target : TargetRef) (addend : Int) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (sigTarget, argCount, retCount) →
    effectiveCallTarget target addend = sigTarget →
    validCallAddend target addend = true →
    (∃ r, relocSiteAt atom.relocs off = some r ∧ r.kind = .call26 ∧ r.addend = addend ∧ r.target = target) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (sigTarget target : TargetRef) (addend : Int) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (sigTarget, argCount, retCount) →
    effectiveCallTarget target addend = sigTarget →
    validCallAddend target addend = true →
    (∃ r, relocSiteAt atom.relocs off = some r ∧ r.kind = .jump26 ∧ r.addend = addend ∧ r.target = target) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
    relocSiteAt atom.relocs off = none →
    off % 4 = 0 → off + 4 ≤ atom.bytes.length →
    (∃ imm, Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm)) →
    argCount ≤ 8 → retCount ≤ 2 →
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
    relocSiteAt atom.relocs off = none →
    argCount ≤ 8 → retCount ≤ 2 →
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)))

/-- Lift any uniform `CalleeEntryOk` into `CalleeEntryOkTail` when `maxCalleeStack ≤ tailMaxCalleeStack`. -/
theorem CalleeEntryOk.toTail {symId : SymId} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hle : maxCalleeStack ≤ tailMaxCalleeStack)
    (h : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor :=
  ⟨fun _ _ _ _ _ _ _ hP hsig heff hva hrel harg hret => by
     rcases hrel with ⟨r, hr, hk, ha, ht⟩
     exact calleeEntryOk_call26 h hP hsig heff hva ⟨r, hr, Or.inl hk, ha, ht⟩ harg hret,
   fun _ _ _ _ _ _ _ hP hsig heff hva hrel harg hret => by
     rcases hrel with ⟨r, hr, hk, ha, ht⟩
     obtain ⟨hndef, abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
       calleeEntryOk_call26 h hP hsig heff hva ⟨r, hr, Or.inr hk, ha, ht⟩ harg hret
     exact ⟨hndef, abiSpec, hx30, Nat.le_trans hneed hle, hok, hpre, hpost⟩,
   fun _ _ _ _ hP hsig hnone _ _ _ harg hret =>
     calleeEntryOk_selfCall h hP hsig hnone harg hret,
   fun _ _ _ _ hP hsig hnone harg hret => by
     obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
       calleeEntryOk_selfCall h hP hsig hnone harg hret
     exact ⟨abiSpec, hx30, Nat.le_trans hneed hle, hok, hpre, hpost⟩⟩

/-- Data-symbol entry for `CalleeAbiEnvTail`. -/
theorem calleeEntryOkTail_data {symId : SymId} {tailMaxCalleeStack : Nat} :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId (fun _ => False) sretSyms flavor :=
  ⟨fun _ _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ _ h => False.elim h,
   fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

/-- Discharge `CalleeEntryOkTail` with zero linker-veneer obligations whenever every spec matching
    `P` has a `False` precondition (`irSpec.pre args ⊢ ⌜False⌝`). -/
theorem calleeEntryOkTail_falsePre {symId : SymId} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hfalse : ∀ irSpec, P irSpec → ∀ args, irSpec.pre args ⊢ ⌜False⌝)
    (hndef : ∀ target ac rc, symSigs[symId]? = some (target, ac, rc) →
      pl.isUndefWeakTarget target = false := by
        intro target _ _ h
        first
        | (cases h; rfl)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; rfl)) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor :=
  ⟨fun _ sigTarget _ _ ac rc irSpec hP hsig heff hva _ _ _ =>
     ⟨isUndefWeakTarget_of_effective heff hva (hndef sigTarget ac rc hsig),
      { pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 },
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Nat.zero_le _, abiCallOk_false,
      fun _ argVals _ => hfalse irSpec hP argVals,
      fun _ _ _ _ _ => pure_elim False.elim⟩,
   fun _ sigTarget _ _ ac rc irSpec hP hsig heff hva _ _ _ =>
     ⟨isUndefWeakTarget_of_effective heff hva (hndef sigTarget ac rc hsig),
      { pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 },
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Nat.zero_le _, abiCallOk_false,
      fun _ argVals _ => hfalse irSpec hP argVals,
      fun _ _ _ _ _ => pure_elim False.elim⟩,
   fun _ _ _ irSpec hP _ _ _ _ _ _ _ =>
     ⟨{ pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 },
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Nat.zero_le _, abiCallOk_false,
      fun _ argVals _ => hfalse irSpec hP argVals,
      fun _ _ _ _ _ => pure_elim False.elim⟩,
   fun _ _ _ irSpec hP _ _ _ _ =>
     ⟨{ pre := fun _ => ⌜False⌝, post := fun _ _ => ⌜False⌝, stackNeed := 0 },
      ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, Nat.zero_le _, abiCallOk_false,
      fun _ argVals _ => hfalse irSpec hP argVals,
      fun _ _ _ _ _ => pure_elim False.elim⟩⟩

/-- Tail-only `.jump26` callee entry (never invoked via `.call26`): only requires
    `abiSpec.stackNeed ≤ tailMaxCalleeStack` (`frameSize + maxCalleeStack`). -/
theorem calleeEntryOkTail_abi_target {symId : SymId} {target : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoCall26 : ∀ r ∈ atom.relocs, r.target = target → r.kind ≠ .call26 := by decide)
    (hnoSelf : target ≠ .atom atom.id 0 := by decide)
    (hnoVen : ∀ r ∈ atom.relocs, r.kind = .jump26 → r.target = target → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor := by
  refine ⟨fun off stgt tgt addend ac rc irSpec _ hsig' heff hva hrel _ _ => ?_,
    fun off stgt tgt addend ac rc irSpec hP hsig' heff hva hrel _ _ => ?_,
    fun _ _ _ _ _ hsig' _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ hsig' _ _ _ => ?_⟩
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
    rcases hrel with ⟨r, hr, hk, _, ht⟩
    exact False.elim (hnoCall26 r (List.mem_of_find?_eq_some hr) ht hk)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    obtain ⟨ht_eq, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
    subst tgt
    obtain ⟨abiSpec, rfl, honly, hstack, habi⟩ := hok irSpec hP
    rcases hrel with ⟨r, hr, hk, _, ht⟩
    have hoff : r.offset = off := relocSiteAt_offset hr
    have hct : pl.callTargetAddend atom.id off target 0 = pl.targetBase target := by
      rw [← hoff]; simp [LinkPlacement.callTargetAddend, LinkPlacement.resolveTarget,
        hnoVen r (List.mem_of_find?_eq_some hr) hk ht]
    refine ⟨hndef, abiSpec, honly.frameX30 harg, hstack, by rwa [hct],
      fun _ _ h => abiCallPre_entails_of_only honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h),
      fun _ _ _ h _ => abiCallPost_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h)⟩
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
    exact False.elim (hnoSelf hsig'.1)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
    exact False.elim (hnoSelf hsig'.1)

/-- Tail-only `.jump26` `.sym` callee entry (e.g. a tail-called helper), charging `stackNeed ≤ tailMaxCalleeStack`. -/
theorem calleeEntryOkTail_abi {symId : SymId} {symName : String} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, r.kind = .jump26 → r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hnoCall26 : ∀ r ∈ atom.relocs, r.target = .sym symName false → r.kind ≠ .call26 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOkTail_abi_target hsig hnoCall26 (by intro h; cases h) hnoVen hok harg hret rfl hnotSret rfl

/-- Tail-only `.jump26` `.atom` callee entry, charging `stackNeed ≤ tailMaxCalleeStack`. -/
theorem calleeEntryOkTail_abi_atom {symId : SymId} {calleeId : AtomId} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, r.kind = .jump26 → r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hnoCall26 : ∀ r ∈ atom.relocs, r.target = .atom calleeId 0 → r.kind ≠ .call26 := by decide)
    (hnoSelf : TargetRef.atom calleeId 0 ≠ .atom atom.id 0 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOkTail_abi_target hsig hnoCall26 hnoSelf hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hnotSret rfl

/-- Check that `atom` has no unrelocated `bl` instruction (so `.selfCall` cannot occur). -/
@[expose] def atomHasNoSelfBl (atom : CodeAtom) : Bool :=
  (List.range (atom.bytes.length / 4)).all fun i =>
    let off := i * 4
    (relocSiteAt atom.relocs off).isSome ||
    match Arm64.decode (word32OfBytesLE atom.bytes off) with
    | some (.bl _) => false
    | _ => true

private theorem atomHasNoSelfBl_elim {atom : CodeAtom} (h : atomHasNoSelfBl atom = true)
    {off : Nat} (hnone : relocSiteAt atom.relocs off = none)
    (halign : off % 4 = 0) (hbound : off + 4 ≤ atom.bytes.length)
    {imm : BitVec 64} (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm)) :
    False := by
  have hi : off / 4 < atom.bytes.length / 4 := by omega
  have hmem : off / 4 ∈ List.range (atom.bytes.length / 4) := List.mem_range.mpr hi
  have hall := List.all_eq_true.mp h (off / 4) hmem
  have hmul : off / 4 * 4 = off := by omega
  simp only [hmul, hnone, Option.isSome_none, Bool.false_or, hdec] at hall
  cases hall

/-- Tail-only self-recursive `.selfTailCall` (`b 0`, no ELF relocation) callee entry,
    charging `stackNeed ≤ tailMaxCalleeStack` (`frameSize + maxCalleeStack`). -/
theorem calleeEntryOkTail_abi_self {symId : SymId} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (hsig : symSigs[symId]? = some (.atom atom.id 0, argCount, retCount))
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (hnoReloc : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) →
      effectiveCallTarget r.target r.addend ≠ .atom atom.id 0 := by decide)
    (hnoBl : atomHasNoSelfBl atom = true := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor := by
  refine ⟨fun off stgt tgt addend ac rc irSpec _ hsig' heff _ hrel _ _ => ?_,
    fun off stgt tgt addend ac rc irSpec _ hsig' heff _ hrel _ _ => ?_,
    fun off ac rc irSpec _ _ hnone halign hbound hbl _ _ => ?_,
    fun off ac rc irSpec hP hsig' _ _ _ => ?_⟩
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    rcases hrel with ⟨r, hr, hk, rfl, rfl⟩
    exact False.elim (hnoReloc r (List.mem_of_find?_eq_some hr) (Or.inl hk) heff)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    rcases hrel with ⟨r, hr, hk, rfl, rfl⟩
    exact False.elim (hnoReloc r (List.mem_of_find?_eq_some hr) (Or.inr hk) heff)
  · rcases hbl with ⟨imm, hdec⟩
    exact False.elim (atomHasNoSelfBl_elim hnoBl hnone halign hbound hdec)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨_, rfl, rfl⟩
    obtain ⟨abiSpec, rfl, honly, hstack, habi⟩ := hok irSpec hP
    exact ⟨abiSpec, honly.frameX30 harg, hstack, habi,
      fun _ _ h => abiCallPre_entails_of_only honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h),
      fun _ _ _ h _ => abiCallPost_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h)⟩

theorem calleeAbiEnvTail_ofList {specs : List (IRCallSpec → Prop)} {tailMaxCalleeStack : Nat}
    (hall : ∀ i P, specs[i]? = some P →
      CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs i P sretSyms flavor) :
    CalleeAbiEnvTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hcall hsig heff hva hrel harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).1 off sigTgt tgt addend ac rc irSpec hP hsig heff hva hrel harg hret,
   fun off symId sigTgt tgt addend ac rc irSpec hcall hsig heff hva hrel harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.1 off sigTgt tgt addend ac rc irSpec hP hsig heff hva hrel harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone halign hbound hbl harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.2.1 off ac rc irSpec hP hsig hnone halign hbound hbl harg hret,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.2.2 off ac rc irSpec hP hsig hnone harg hret⟩

theorem calleeAbiEnvTail_1 {P0} {tailMaxCalleeStack : Nat}
    (h0 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 sretSyms flavor) :
    CalleeAbiEnvTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0]) sretSyms flavor :=
  calleeAbiEnvTail_ofList fun i _ h => by match i with | 0 => cases h; exact h0 | _ + 1 => cases h

theorem calleeAbiEnvTail_2 {P0 P1} {tailMaxCalleeStack : Nat}
    (h0 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 sretSyms flavor) :
    CalleeAbiEnvTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1]) sretSyms flavor :=
  calleeAbiEnvTail_ofList fun i _ h => by match i with | 0 => cases h; exact h0 | 1 => cases h; exact h1 | _ + 2 => cases h

theorem calleeAbiEnvTail_3 {P0 P1 P2} {tailMaxCalleeStack : Nat}
    (h0 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 2 P2 sretSyms flavor) :
    CalleeAbiEnvTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1, P2]) sretSyms flavor :=
  calleeAbiEnvTail_ofList fun i _ h => by
    match i with | 0 => cases h; exact h0 | 1 => cases h; exact h1 | 2 => cases h; exact h2 | _ + 3 => cases h

theorem calleeAbiEnvTail_4 {P0 P1 P2 P3} {tailMaxCalleeStack : Nat}
    (h0 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 sretSyms flavor)
    (h1 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 sretSyms flavor)
    (h2 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 2 P2 sretSyms flavor)
    (h3 : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 3 P3 sretSyms flavor) :
    CalleeAbiEnvTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1, P2, P3]) sretSyms flavor :=
  calleeAbiEnvTail_ofList fun i _ h => by
    match i with
    | 0 => cases h; exact h0 | 1 => cases h; exact h1 | 2 => cases h; exact h2 | 3 => cases h; exact h3 | _ + 4 => cases h
end CalleeBuilders

/-- Build a `CalleeAbiEnv` for an arbitrary-length `calleeEnvOfList` from positional
    `CalleeEntryOk` witnesses `[h0, h1, ...]` without writing manual `match i`. -/
syntax "callee_abi_env" "[" term,* "]" : term
/-- Build a `CalleeAbiEnv` for an arbitrary-length `calleeEnvOfListWithAddr` from positional
    `CalleeEntryOk` witnesses `[h0, h1, ...]`. -/
syntax "callee_abi_env_with_addr" "[" term,* "]" : term

macro_rules
  | `(callee_abi_env [$hs:term,*]) => do
      let chain ← hs.getElems.toList.foldrM
        (fun h acc => `(VDec.Lift.calleeEntriesOk_cons $h $acc))
        (← `(VDec.Lift.calleeEntriesOk_nil))
      `(VDec.Lift.calleeAbiEnv_ofEntries $chain)
  | `(callee_abi_env_with_addr [$hs:term,*]) => do
      let chain ← hs.getElems.toList.foldrM
        (fun h acc => `(VDec.Lift.calleeEntriesOk_cons $h $acc))
        (← `(VDec.Lift.calleeEntriesOk_nil))
      `(VDec.Lift.calleeAbiEnvWithAddr_ofEntries $chain)

/-! ## 4. `IRFnOk` Entry Unpackers & End-to-End `liftFnAtom_abi_sound` -/

private theorem packArgsAux_eq_some :
    ∀ {n : Nat} {rb : MachineRegs} {i : Nat} {args : List Val} {rb' : MachineRegs},
      packArgsAux rb i n args = some rb' → args.length = n ∧ ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x
  | 0, _, _, [], _, _ => ⟨rfl, by simp⟩
  | 0, _, _, _ :: _, _, h | _ + 1, _, _, [], _, h => by cases h
  | n + 1, rb, i, .i64 x :: rest, _, h => by
      obtain ⟨hl, hall⟩ := packArgsAux_eq_some (n := n) (rb := rb.writeReg64 (.gpr (BitVec.ofNat 5 i)) x)
        (i := i + 1) (args := rest) h
      exact ⟨by simp [hl], fun v hv => by rcases List.mem_cons.mp hv with rfl | hm; exact ⟨x, rfl⟩; exact hall v hm⟩
  | _ + 1, _, _, .i32 _ :: _, _, h | _ + 1, _, _, .v128 _ :: _, _, h | _ + 1, _, _, .flags _ :: _, _, h => by cases h

/-- `IRFnOkWith` variant whose precondition also supplies a persistent ambient context `ctx`
    (duplicated into the `LowIR` precondition via `abiCallOk_conseq_ctx`). -/
abbrev IRFnOkWithCtx (inv : (AllocaId → BitVec 64) → Prop) (ctx : SepProp)
    (fn : IRFn) (callees : CalleeEnv) (spec : IRCallSpec) : Prop :=
  IRFnOkWith inv fn callees { pre := fun args => ctx ∗ spec.pre args, post := spec.post }

/-- `IRFnOkAlloca` variant whose precondition also supplies a persistent ambient context `ctx`
    (duplicated into the `LowIR` precondition via `abiCallOk_conseq_ctx`). -/
abbrev IRFnOkAllocaCtx (ctx : SepProp) (fn : IRFn) (callees : CalleeEnv) (spec : IRCallSpec) : Prop :=
  IRFnOkWithCtx (AllocaBaseOk fn.allocas) ctx fn callees spec

/-- `IRFnOkAllocaBounds` variant whose precondition also supplies a persistent ambient context `ctx`
    (duplicated into the `LowIR` precondition via `abiCallOk_conseq_ctx`). -/
abbrev IRFnOkAllocaBoundsCtx (ctx : SepProp) (fn : IRFn) (callees : CalleeEnv) (spec : IRCallSpec) : Prop :=
  IRFnOkWithCtx (AllocaBaseBoundsOk fn.allocas) ctx fn callees spec

private theorem unpackArgs0 {args : List Val} (hl : args.length = 0) : [] = args :=
  match args, hl with | [], _ => rfl | _ :: _, hl => Nat.noConfusion hl

private theorem unpackArgs_step {n : Nat} {args : List Val}
    (hl : args.length = n + 1) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 rest, .i64 a0 :: rest = args ∧ rest.length = n ∧ (∀ v ∈ rest, ∃ x : BitVec 64, v = .i64 x) :=
  match args, hl, ha with
  | [], hl, _ => Nat.noConfusion hl
  | v :: rest, hl, ha =>
    let ⟨a0, h0⟩ := ha v (.head _)
    ⟨a0, rest, h0 ▸ rfl, Nat.succ.inj hl, fun w hw => ha w (.tail _ hw)⟩

private theorem unpackArgs1 {args : List Val}
    (hl : args.length = 1) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0, [.i64 a0] = args :=
  let ⟨a0, _, h0, hl', _⟩ := unpackArgs_step hl ha
  ⟨a0, unpackArgs0 hl' ▸ h0⟩
private theorem unpackArgs2 {args : List Val}
    (hl : args.length = 2) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1, [.i64 a0, .i64 a1] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, h1⟩ := unpackArgs1 hl' ha'
  ⟨a0, a1, h1 ▸ h0⟩
private theorem unpackArgs3 {args : List Val}
    (hl : args.length = 3) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2, [.i64 a0, .i64 a1, .i64 a2] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, h1⟩ := unpackArgs2 hl' ha'
  ⟨a0, a1, a2, h1 ▸ h0⟩
private theorem unpackArgs4 {args : List Val}
    (hl : args.length = 4) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2 a3, [.i64 a0, .i64 a1, .i64 a2, .i64 a3] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, a3, h1⟩ := unpackArgs3 hl' ha'
  ⟨a0, a1, a2, a3, h1 ▸ h0⟩
private theorem unpackArgs5 {args : List Val}
    (hl : args.length = 5) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2 a3 a4, [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, a3, a4, h1⟩ := unpackArgs4 hl' ha'
  ⟨a0, a1, a2, a3, a4, h1 ▸ h0⟩
private theorem unpackArgs6 {args : List Val}
    (hl : args.length = 6) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2 a3 a4 a5, [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, a3, a4, a5, h1⟩ := unpackArgs5 hl' ha'
  ⟨a0, a1, a2, a3, a4, a5, h1 ▸ h0⟩
private theorem unpackArgs7 {args : List Val}
    (hl : args.length = 7) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2 a3 a4 a5 a6, [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, a3, a4, a5, a6, h1⟩ := unpackArgs6 hl' ha'
  ⟨a0, a1, a2, a3, a4, a5, a6, h1 ▸ h0⟩
private theorem unpackArgs8 {args : List Val}
    (hl : args.length = 8) (ha : ∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = args :=
  let ⟨a0, _, h0, hl', ha'⟩ := unpackArgs_step hl ha
  let ⟨a1, a2, a3, a4, a5, a6, a7, h1⟩ := unpackArgs7 hl' ha'
  ⟨a0, a1, a2, a3, a4, a5, a6, a7, h1 ▸ h0⟩

section EntryUnpack
variable {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec} {retCount : Nat}

private theorem irFnOkWith_abi_general {inv : (AllocaId → BitVec 64) → Prop} {argCount : Nat}
    (h : ∀ ab (args : List Val), inv ab → args.length = argCount → (∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab (fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry args (s.pre (regsOfArgs args) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPost s args retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec argCount retCount s) := fun ab args hinv => by
  cases hp : packArgsAux {} 0 argCount args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ s.pre ∗ _) _
    rw [hp]; exact IRReaches.pure_left False.elim
  | some rb =>
    obtain ⟨hl, hall⟩ := packArgsAux_eq_some hp
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ s.pre ∗ _) _
    rw [hp]
    have hregs : rb = regsOfArgs args := by rw [regsOfArgs_eq_packArgsAux, hl, hp]; rfl
    rw [hregs]
    exact h ab args hinv hl hall

private theorem irFnOk_abi_general {argCount : Nat}
    (h : ∀ ab (args : List Val), args.length = argCount → (∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab (fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry args (s.pre (regsOfArgs args) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPost s args retCount)) :
    IRFnOk fn callees (abiCallSpec argCount retCount s) := fun ab args =>
  irFnOkWith_abi_general (inv := fun _ => True) (fun ab args _ hl hall => h ab args hl hall) ab args trivial

theorem irFnOk_abi0 (h : ∀ ab, IRReaches fn callees ab (fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [] (s.pre {} ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [] retCount)) :
    IRFnOk fn callees (abiCallSpec 0 retCount s) :=
  irFnOk_abi_general fun ab _ hl _ => unpackArgs0 hl ▸ h ab
theorem irFnOk_abi1 (h : ∀ ab a0, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0] (s.pre { x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0] retCount)) :
    IRFnOk fn callees (abiCallSpec 1 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab a0
theorem irFnOk_abi2 (h : ∀ ab a0 a1, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1] (s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    IRFnOk fn callees (abiCallSpec 2 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab a0 a1
theorem irFnOk_abi3 (h : ∀ ab a0 a1 a2, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2] (s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOk fn callees (abiCallSpec 3 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab a0 a1 a2
theorem irFnOk_abi4 (h : ∀ ab a0 a1 a2 a3, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOk fn callees (abiCallSpec 4 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab a0 a1 a2 a3
theorem irFnOk_abi5 (h : ∀ ab a0 a1 a2 a3 a4, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOk fn callees (abiCallSpec 5 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4
theorem irFnOk_abi6 (h : ∀ ab a0 a1 a2 a3 a4 a5, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOk fn callees (abiCallSpec 6 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5
theorem irFnOk_abi7 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOk fn callees (abiCallSpec 7 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6
theorem irFnOk_abi8 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6 a7, IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOk fn callees (abiCallSpec 8 retCount s) :=
  irFnOk_abi_general fun ab _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 a7

theorem irFnOkAlloca_abi0 (h : ∀ ab, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [] (s.pre {} ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 0 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl _ => unpackArgs0 hl ▸ h ab hab
theorem irFnOkAlloca_abi1 (h : ∀ ab a0, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0] (s.pre { x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 1 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab a0 hab
theorem irFnOkAlloca_abi2 (h : ∀ ab a0 a1, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1] (s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 2 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab a0 a1 hab
theorem irFnOkAlloca_abi3 (h : ∀ ab a0 a1 a2, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2] (s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 3 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab a0 a1 a2 hab
theorem irFnOkAlloca_abi4 (h : ∀ ab a0 a1 a2 a3, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 4 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab a0 a1 a2 a3 hab
theorem irFnOkAlloca_abi5 (h : ∀ ab a0 a1 a2 a3 a4, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 5 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 hab
theorem irFnOkAlloca_abi6 (h : ∀ ab a0 a1 a2 a3 a4 a5, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 6 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 hab
theorem irFnOkAlloca_abi7 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 7 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkAlloca_abi8 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6 a7, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpec 8 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 a7 hab

private theorem irFnOkWithCtx_abi_general {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} {argCount : Nat}
    (h : ∀ ab (args : List Val), inv ab →
      args.length = argCount → (∀ v ∈ args, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab (fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry args (ctx ∗ s.pre (regsOfArgs args) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPost s args retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPost s args retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec argCount retCount s) := fun ab args hab => by
  cases hp : packArgsAux {} 0 argCount args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      ((ctx ∗ Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ s.pre) ∗ allocasUninit ab fn.allocas 0) _
    rw [hp]
    change IRReaches fn callees ab _ fn.entry args ((ctx ∗ ⌜False⌝) ∗ allocasUninit ab fn.allocas 0) _
    exact IRReaches.conseq (Entails.of_eq (by sep_perm))
      (IRReaches.pure_left (P := ctx ∗ allocasUninit ab fn.allocas 0) False.elim)
  | some rb =>
    obtain ⟨hl, hall⟩ := packArgsAux_eq_some hp
    change IRReaches fn callees ab _ fn.entry args
      ((ctx ∗ Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ s.pre) ∗ allocasUninit ab fn.allocas 0) _
    rw [hp]
    change IRReaches fn callees ab _ fn.entry args ((ctx ∗ s.pre rb) ∗ allocasUninit ab fn.allocas 0) _
    have hregs : rb = regsOfArgs args := by rw [regsOfArgs_eq_packArgsAux, hl, hp]; rfl
    rw [hregs]
    exact IRReaches.conseq (Entails.of_eq (by sep_perm)) (h ab args hab hl hall)

theorem irFnOkWithCtx_abi0 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [] (ctx ∗ s.pre {} ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 0 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl _ => unpackArgs0 hl ▸ h ab hab
theorem irFnOkWithCtx_abi1 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0] (ctx ∗ s.pre { x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 1 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab a0 hab
theorem irFnOkWithCtx_abi2 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1] (ctx ∗ s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 2 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab a0 a1 hab
theorem irFnOkWithCtx_abi3 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 3 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab a0 a1 a2 hab
theorem irFnOkWithCtx_abi4 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 4 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab a0 a1 a2 a3 hab
theorem irFnOkWithCtx_abi5 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 5 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 hab
theorem irFnOkWithCtx_abi6 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 6 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 hab
theorem irFnOkWithCtx_abi7 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 7 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkWithCtx_abi8 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5 a6 a7, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpec 8 retCount s) :=
  irFnOkWithCtx_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 a7 hab

theorem irFnOkAllocaCtx_abi0 {ctx : SepProp} (h : ∀ ab, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [] (ctx ∗ s.pre {} ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 0 retCount s) := irFnOkWithCtx_abi0 h
theorem irFnOkAllocaCtx_abi1 {ctx : SepProp} (h : ∀ ab a0, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0] (ctx ∗ s.pre { x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 1 retCount s) := irFnOkWithCtx_abi1 h
theorem irFnOkAllocaCtx_abi2 {ctx : SepProp} (h : ∀ ab a0 a1, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1] (ctx ∗ s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 2 retCount s) := irFnOkWithCtx_abi2 h
theorem irFnOkAllocaCtx_abi3 {ctx : SepProp} (h : ∀ ab a0 a1 a2, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 3 retCount s) := irFnOkWithCtx_abi3 h
theorem irFnOkAllocaCtx_abi4 {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 4 retCount s) := irFnOkWithCtx_abi4 h
theorem irFnOkAllocaCtx_abi5 {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 5 retCount s) := irFnOkWithCtx_abi5 h
theorem irFnOkAllocaCtx_abi6 {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 6 retCount s) := irFnOkWithCtx_abi6 h
theorem irFnOkAllocaCtx_abi7 {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 7 retCount s) := irFnOkWithCtx_abi7 h
theorem irFnOkAllocaCtx_abi8 {ctx : SepProp} (h : ∀ ab a0 a1 a2 a3 a4 a5 a6 a7, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (ctx ∗ s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpec 8 retCount s) := irFnOkWithCtx_abi8 h
end EntryUnpack

/-- Drop the trivial `allocasUninit ab [] 0 = emp` factor when `fn.allocas = []`. -/
theorem irReaches_noAllocas {fn : IRFn} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {post : List Val → SepProp} {bid : BlockId} {args : List Val} {P : SepProp}
    (hno : fn.allocas = [] := by rfl) (h : IRReaches fn callees ab post bid args P) :
    IRReaches fn callees ab (fun rv => post rv ∗ allocasUninit ab fn.allocas 0) bid args (P ∗ allocasUninit ab fn.allocas 0) := by
  rw [hno, show allocasUninit ab [] 0 = emp from rfl, sepConj_emp]
  exact IRReaches.mono_post (fun _ => Entails.of_eq (sepConj_emp _).symm) h
theorem fnAbiBridge_of_only {hints : FnHints} {entryBin : FnBlockInHint} {abiSpec : AbiSpec}
    {argCount retCount : Nat} {flavor : AbiFlavor}
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hret : retCount ≤ 2 := by decide) :
    FnAbiBridge hints entryBin (abiCallSpec argCount retCount abiSpec) abiSpec flavor := by
  refine ⟨hstack, fun rb0 => ?_, fun rb0 rb' args retVals _ hargs hretM => ?_⟩
  · refine Entails.trans ?_ (sepExists_intro _ (readCallArgVals rb0 argCount))
    refine sepPure_intro (by rw [hlocs]; exact valsMatchEntryLocs_self argCount rb0) ?_
    change abiSpec.pre rb0 ⊢ abiCallPre abiSpec argCount (readCallArgVals rb0 argCount)
    rw [abiCallPre_read, honly.pre_eq]; exact Entails.rfl
  · rw [hlocs] at hargs; rw [hrets] at hretM; rw [valsMatchEntryLocs_eq hargs]
    rcases valsMatchRetLocs_eq_or_len_gt hret hretM with rfl | hgt
    · change abiCallPost abiSpec (readCallArgVals rb0 argCount) retCount (readCallRetVals rb' retCount) ⊢ abiSpec.post rb0 rb'
      rw [abiCallPost_read hret, honly.post_eq]; exact Entails.rfl
    · change abiCallPost abiSpec (readCallArgVals rb0 argCount) retCount retVals ⊢ abiSpec.post rb0 rb'
      rcases ret_len_gt_false hret hgt with ⟨rfl, _, _, rfl⟩ | ⟨rfl, a, _, _, rfl⟩ | ⟨rfl, a, b, _, _, rfl⟩
      · exact pure_elim False.elim
      · cases a <;> exact pure_elim False.elim
      · cases a <;> first | exact pure_elim False.elim | (cases b <;> exact pure_elim False.elim)
theorem fnAbiBridge_of_only_addr {hints : FnHints} {entryBin : FnBlockInHint} {abiSpec : AbiSpec}
    {argCount retCount : Nat} {flavor : AbiFlavor}
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hret : retCount ≤ 2 := by decide)
    (hretV : hints.retVRegs = [] := by rfl) :
    FnAbiBridge hints entryBin (abiCallSpecAddr argCount retCount abiSpec) abiSpec flavor := by
  refine ⟨hstack, fun rb0 => ?_, fun rb0 rb' args retVals _ hargs hretM => ?_⟩
  · refine Entails.trans ?_ (sepExists_intro _ (readCallArgVals rb0 argCount))
    refine sepPure_intro (by rw [hlocs]; exact valsMatchEntryLocs_self argCount rb0) ?_
    change abiSpec.pre rb0 ⊢ abiCallPre abiSpec argCount (readCallArgVals rb0 argCount)
    rw [abiCallPre_read, honly.pre_eq]; exact Entails.rfl
  · rw [hlocs] at hargs; rw [hrets, hretV] at hretM; rw [valsMatchEntryLocs_eq hargs, valsMatchRetRegs_eq hret hretM]
    change abiCallPostAddr abiSpec argCount retCount (readCallArgVals rb0 argCount) (readCallRetVals rb' retCount) ⊢ abiSpec.post rb0 rb'
    have hbeq : ((readCallArgVals rb0 argCount).length == argCount) = true := by
      rw [readCallArgVals_length]
      exact beq_self_eq_true argCount
    unfold abiCallPostAddr
    rw [ite_eq_left hbeq]
    rw [← honly.post_eq rb0 rb']
    match retCount with | 0 | 1 | 2 => exact Entails.rfl | _ + 3 => omega
theorem irFnOkWith_abiCallSpec_ctx
    {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} {fn : IRFn} {callees : CalleeEnv}
    {argCount retCount : Nat} {abiSpec : AbiSpec}
    (hok : IRFnOkWithCtx inv ctx fn callees (abiCallSpec argCount retCount abiSpec)) :
    IRFnOkWith inv fn callees
      (abiCallSpec argCount retCount
        { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }) := by
  intro ab args hab
  have h := hok ab args hab
  cases hp : packArgsAux {} 0 argCount args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ (fun rb => ctx ∗ abiSpec.pre rb) ∗ _) _
    rw [hp]; exact IRReaches.pure_left False.elim
  | some _ =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ (fun rb => ctx ∗ abiSpec.pre rb) ∗ _) _
    change IRReaches fn callees ab _ fn.entry args
      ((ctx ∗ Option.elim (packArgsAux {} 0 argCount args) ⌜False⌝ abiSpec.pre) ∗ _) _ at h
    rw [hp] at h ⊢
    exact h
private theorem irFnOkAlloca_abiCallSpec_ctx
    {ctx : SepProp} {fn : IRFn} {callees : CalleeEnv} {argCount retCount : Nat} {abiSpec : AbiSpec}
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) :
    IRFnOkAlloca fn callees
      (abiCallSpec argCount retCount
        { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }) :=
  irFnOkWith_abiCallSpec_ctx hok
section SoundWrappers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
  (argCount retCount : Nat) {entryBin : FnBlockInHint} {flavor : AbiFlavor}
theorem liftFnAtom_abi_sound (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr
theorem liftFnAtom_abi_sound_withMaxCalleeStack (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hcallAddr
theorem liftFnAtom_abi_sound_alloca (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr
theorem liftFnAtom_abi_sound_alloca_bounds (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hnonnull hcallAddr
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
/-- Alias for `liftFnAtom_abi_sound_withMaxCalleeStack_alloca`. -/
theorem liftFnAtom_abi_sound_alloca_withMaxCalleeStack (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_withMaxCalleeStack_alloca atom m hints fn callees abiSpec argCount retCount mcs
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
/-- Persistent-context variant of `liftFnAtom_abi_sound_alloca` duplicating `ctx` into the
    `LowIR` precondition via `abiCallOk_conseq_ctx`. -/
theorem liftFnAtom_abi_sound_alloca_ctx (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sound_alloca atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      ⟨fun rb => congrArg (ctx ∗ ·) (honly.pre_eq rb), honly.post_eq⟩
      hcallees (irFnOkAlloca_abiCallSpec_ctx hok) hret halign hnonnull hcallAddr)
/-- Persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_ctx`. -/
theorem liftFnAtom_abi_sound_alloca_withMaxCalleeStack_ctx (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_ctx atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
/-- Alias for `liftFnAtom_abi_sound_alloca_withMaxCalleeStack_ctx`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_ctx (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_withMaxCalleeStack_ctx atom m hints fn callees abiSpec argCount retCount mcs
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec) (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr
/-- Persistent-context variant of `liftFnAtom_abi_sound_alloca_bounds` duplicating `ctx` into the
    `LowIR` precondition via `abiCallOk_conseq_ctx`. -/
theorem liftFnAtom_abi_sound_alloca_bounds_ctx (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sound_alloca_bounds atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      (honly.frame_pre ctx)
      hcallees (irFnOkWith_abiCallSpec_ctx hok) hret hnonnull hcallAddr)
/-- Persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_bounds_ctx`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_ctx atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_abi_sound` accepting `CalleeAbiEnvTail` so `.jump26`
    tail callees only need `callee.stackNeed ≤ hints.layout.frameSize + hints.layout.maxCalleeStack`. -/
theorem liftFnAtom_abi_sound_tail (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_abi_sound_withMaxCalleeStack`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_tail (mcs : Nat) (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true) (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount) (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx mcs (hints.layout.frameSize + mcs) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_tail atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hcallAddr
/-- Multi-entry variant of `liftFnAtom_abi_sound` concluding `AbiCallOk` at `pl.atomAddr atom.id + m.entryOff`. -/
theorem liftFnAtom_abi_sound_at (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_at atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Tail-call-aware multi-entry variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_tail_at (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_at atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

end SoundWrappers
theorem sepPure_frame_intro {P Q R : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q ∗ R) : P ⊢ (⌜φ⌝ ∗ Q) ∗ R :=
  Entails.trans h (sepConj_mono_left R (sepPure_intro hφ Entails.rfl))
theorem packArgsAux_0 (rb : MachineRegs) : packArgsAux rb 0 0 [] = some rb := rfl
theorem packArgsAux_1 (rb : MachineRegs) (a0) : packArgsAux rb 0 1 [.i64 a0] = some { rb with x0 := a0 } := packArgsAux_p1 rb a0
theorem packArgsAux_2 (rb : MachineRegs) (a0 a1) : packArgsAux rb 0 2 [.i64 a0, .i64 a1] = some { rb with x0 := a0, x1 := a1 } := packArgsAux_p2 rb a0 a1
theorem packArgsAux_3 (rb : MachineRegs) (a0 a1 a2) : packArgsAux rb 0 3 [.i64 a0, .i64 a1, .i64 a2] = some { rb with x0 := a0, x1 := a1, x2 := a2 } := packArgsAux_p3 rb a0 a1 a2
theorem packArgsAux_4 (rb : MachineRegs) (a0 a1 a2 a3) : packArgsAux rb 0 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := packArgsAux_p4 rb a0 a1 a2 a3
theorem packArgsAux_5 (rb : MachineRegs) (a0 a1 a2 a3 a4) : packArgsAux rb 0 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := packArgsAux_p5 rb a0 a1 a2 a3 a4
theorem packArgsAux_6 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5) : packArgsAux rb 0 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := packArgsAux_p6 rb a0 a1 a2 a3 a4 a5
theorem packArgsAux_7 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5 a6) : packArgsAux rb 0 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := packArgsAux_p7 rb a0 a1 a2 a3 a4 a5 a6
theorem packArgsAux_8 (rb : MachineRegs) (a0 a1 a2 a3 a4 a5 a6 a7) : packArgsAux rb 0 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = some { rb with x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := packArgsAux_p8 rb a0 a1 a2 a3 a4 a5 a6 a7
@[simp] theorem readCallArgVals_0 (rb : MachineRegs) : readCallArgVals rb 0 = [] := rfl
@[simp] theorem readCallArgVals_1 (rb : MachineRegs) : readCallArgVals rb 1 = [.i64 rb.x0] := rfl
@[simp] theorem readCallArgVals_2 (rb : MachineRegs) : readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] := rfl
@[simp] theorem readCallArgVals_3 (rb : MachineRegs) : readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] := rfl
@[simp] theorem readCallArgVals_4 (rb : MachineRegs) : readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
@[simp] theorem readCallArgVals_5 (rb : MachineRegs) : readCallArgVals rb 5 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4] := rfl
@[simp] theorem readCallArgVals_6 (rb : MachineRegs) : readCallArgVals rb 6 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5] := rfl
@[simp] theorem readCallArgVals_7 (rb : MachineRegs) : readCallArgVals rb 7 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6] := rfl
@[simp] theorem readCallArgVals_8 (rb : MachineRegs) : readCallArgVals rb 8 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6, .i64 rb.x7] := rfl
theorem regsOfArgs_0 : regsOfArgs [] = {} := rfl
theorem regsOfArgs_1 (a0) : regsOfArgs [.i64 a0] = { x0 := a0 } := rfl
theorem regsOfArgs_2 (a0 a1) : regsOfArgs [.i64 a0, .i64 a1] = { x0 := a0, x1 := a1 } := rfl
theorem regsOfArgs_3 (a0 a1 a2) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2] = { x0 := a0, x1 := a1, x2 := a2 } := rfl
theorem regsOfArgs_4 (a0 a1 a2 a3) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3] = { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := rfl
theorem regsOfArgs_5 (a0 a1 a2 a3 a4) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := rfl
theorem regsOfArgs_6 (a0 a1 a2 a3 a4 a5) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := rfl
theorem regsOfArgs_7 (a0 a1 a2 a3 a4 a5 a6) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := rfl
theorem regsOfArgs_8 (a0 a1 a2 a3 a4 a5 a6 a7) : regsOfArgs [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := rfl
@[simp] theorem abiCallPre_0 (s) : abiCallPre s 0 [] = s.pre {} := rfl
@[simp] theorem abiCallPre_1 (s a0) : abiCallPre s 1 [.i64 a0] = s.pre { x0 := a0 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p1 {} a0)
@[simp] theorem abiCallPre_2 (s a0 a1) : abiCallPre s 2 [.i64 a0, .i64 a1] = s.pre { x0 := a0, x1 := a1 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p2 {} a0 a1)
@[simp] theorem abiCallPre_3 (s a0 a1 a2) : abiCallPre s 3 [.i64 a0, .i64 a1, .i64 a2] = s.pre { x0 := a0, x1 := a1, x2 := a2 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p3 {} a0 a1 a2)
@[simp] theorem abiCallPre_4 (s a0 a1 a2 a3) : abiCallPre s 4 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] = s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p4 {} a0 a1 a2 a3)
@[simp] theorem abiCallPre_5 (s a0 a1 a2 a3 a4) : abiCallPre s 5 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p5 {} a0 a1 a2 a3 a4)
@[simp] theorem abiCallPre_6 (s a0 a1 a2 a3 a4 a5) : abiCallPre s 6 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p6 {} a0 a1 a2 a3 a4 a5)
@[simp] theorem abiCallPre_7 (s a0 a1 a2 a3 a4 a5 a6) : abiCallPre s 7 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p7 {} a0 a1 a2 a3 a4 a5 a6)
@[simp] theorem abiCallPre_8 (s a0 a1 a2 a3 a4 a5 a6 a7) : abiCallPre s 8 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsAux_p8 {} a0 a1 a2 a3 a4 a5 a6 a7)
@[simp] theorem abiCallPost_0 (s : AbiSpec) (args : List Val) :
    abiCallPost s args 0 [] = s.post (regsOfArgs args) {} := rfl
theorem abiCallPost_0_nil (s : AbiSpec) (args : List Val) :
    abiCallPost s args 0 [] = s.post (regsOfArgs args) {} := rfl
@[simp] theorem abiCallPost_1 (s : AbiSpec) (args : List Val) (r0 : BitVec 64) :
    abiCallPost s args 1 [.i64 r0] = s.post (regsOfArgs args) { x0 := r0 } := rfl
@[simp] theorem abiCallPost_2 (s : AbiSpec) (args : List Val) (r0 r1 : BitVec 64) :
    abiCallPost s args 2 [.i64 r0, .i64 r1] = s.post (regsOfArgs args) { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_0_0 (s) : abiCallPostAddr s 0 0 [] [] = s.post {} {} := rfl
@[simp] theorem abiCallPostAddr_0_1 (s r0) : abiCallPostAddr s 0 1 [] [.i64 r0] = s.post {} { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_0_2 (s r0 r1) : abiCallPostAddr s 0 2 [] [.i64 r0, .i64 r1] = s.post {} { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_1_0 (s a0) : abiCallPostAddr s 1 0 [.i64 a0] [] = s.post { x0 := a0 } {} := rfl
@[simp] theorem abiCallPostAddr_1_1 (s a0 r0) : abiCallPostAddr s 1 1 [.i64 a0] [.i64 r0] = s.post { x0 := a0 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_1_2 (s a0 r0 r1) : abiCallPostAddr s 1 2 [.i64 a0] [.i64 r0, .i64 r1] = s.post { x0 := a0 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_2_0 (s a0 a1) : abiCallPostAddr s 2 0 [.i64 a0, .i64 a1] [] = s.post { x0 := a0, x1 := a1 } {} := rfl
@[simp] theorem abiCallPostAddr_2_1 (s a0 a1 r0) : abiCallPostAddr s 2 1 [.i64 a0, .i64 a1] [.i64 r0] = s.post { x0 := a0, x1 := a1 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_2_2 (s a0 a1 r0 r1) : abiCallPostAddr s 2 2 [.i64 a0, .i64 a1] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_3_0 (s a0 a1 a2) : abiCallPostAddr s 3 0 [.i64 a0, .i64 a1, .i64 a2] [] = s.post { x0 := a0, x1 := a1, x2 := a2 } {} := rfl
@[simp] theorem abiCallPostAddr_3_1 (s a0 a1 a2 r0) : abiCallPostAddr s 3 1 [.i64 a0, .i64 a1, .i64 a2] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_3_2 (s a0 a1 a2 r0 r1) : abiCallPostAddr s 3 2 [.i64 a0, .i64 a1, .i64 a2] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_4_0 (s a0 a1 a2 a3) : abiCallPostAddr s 4 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] [] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } {} := rfl
@[simp] theorem abiCallPostAddr_4_1 (s a0 a1 a2 a3 r0) : abiCallPostAddr s 4 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_4_2 (s a0 a1 a2 a3 r0 r1) : abiCallPostAddr s 4 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a3] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_5_0 (s a0 a1 a2 a3 a4) : abiCallPostAddr s 5 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } {} := rfl
@[simp] theorem abiCallPostAddr_5_1 (s a0 a1 a2 a3 a4 r0) : abiCallPostAddr s 5 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_5_2 (s a0 a1 a2 a3 a4 r0 r1) : abiCallPostAddr s 5 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_6_0 (s a0 a1 a2 a3 a4 a5) : abiCallPostAddr s 6 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {} := rfl
@[simp] theorem abiCallPostAddr_6_1 (s a0 a1 a2 a3 a4 a5 r0) : abiCallPostAddr s 6 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_6_2 (s a0 a1 a2 a3 a4 a5 r0 r1) : abiCallPostAddr s 6 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_7_0 (s a0 a1 a2 a3 a4 a5 a6) : abiCallPostAddr s 7 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } {} := rfl
@[simp] theorem abiCallPostAddr_7_1 (s a0 a1 a2 a3 a4 a5 a6 r0) : abiCallPostAddr s 7 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_7_2 (s a0 a1 a2 a3 a4 a5 a6 r0 r1) : abiCallPostAddr s 7 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddr_8_0 (s a0 a1 a2 a3 a4 a5 a6 a7) : abiCallPostAddr s 8 0 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } {} := rfl
@[simp] theorem abiCallPostAddr_8_1 (s a0 a1 a2 a3 a4 a5 a6 a7 r0) : abiCallPostAddr s 8 1 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [.i64 r0] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddr_8_2 (s a0 a1 a2 a3 a4 a5 a6 a7 r0 r1) : abiCallPostAddr s 8 2 [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [.i64 r0, .i64 r1] = s.post { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } { x0 := r0, x1 := r1 } := rfl

/-! ## 5. Indirect Result (`x8` `sret`) ABI Bridge (`[x8, x0..x{n-1}]`) -/

@[expose] def abiEntryLocsSret (n : Nat) : List (Loc × Ty) := (.gpr 8#5, .i64) :: abiEntryLocs n
@[expose] def readCallArgValsSret (rb : MachineRegs) (n : Nat) : List Val := .i64 rb.x8 :: readCallArgVals rb n
@[expose] def packArgsSret (n : Nat) : List Val → Option MachineRegs
  | .i64 sret :: rest => packArgsAux { x8 := sret } 0 n rest | _ => none
@[expose] def regsOfArgsSret : List Val → MachineRegs
  | [.i64 sret] => { x8 := sret }
  | [.i64 sret, .i64 a0] => { x8 := sret, x0 := a0 }
  | [.i64 sret, .i64 a0, .i64 a1] => { x8 := sret, x0 := a0, x1 := a1 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2] => { x8 := sret, x0 := a0, x1 := a1, x2 := a2 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] =>
      { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] =>
      { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] =>
      { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] =>
      { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 }
  | [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] =>
      { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 }
  | .i64 sret :: rest => (packArgsAux { x8 := sret } 0 rest.length rest).getD {}
  | _ => {}
theorem regsOfArgsSret_eq_packArgsAux (sret : BitVec 64) : ∀ rest : List Val,
    regsOfArgsSret (.i64 sret :: rest) = (packArgsAux { x8 := sret } 0 rest.length rest).getD {}
  | [] => rfl
  | [.i64 a0] => congrArg (Option.getD · {}) (packArgsAux_p1 { x8 := sret } a0).symm
  | [.i64 a0, .i64 a1] => congrArg (Option.getD · {}) (packArgsAux_p2 { x8 := sret } a0 a1).symm
  | [.i64 a0, .i64 a1, .i64 a2] => congrArg (Option.getD · {}) (packArgsAux_p3 { x8 := sret } a0 a1 a2).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3] => congrArg (Option.getD · {}) (packArgsAux_p4 { x8 := sret } a0 a1 a2 a3).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] => congrArg (Option.getD · {}) (packArgsAux_p5 { x8 := sret } a0 a1 a2 a3 a4).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] => congrArg (Option.getD · {}) (packArgsAux_p6 { x8 := sret } a0 a1 a2 a3 a4 a5).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] => congrArg (Option.getD · {}) (packArgsAux_p7 { x8 := sret } a0 a1 a2 a3 a4 a5 a6).symm
  | [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] => congrArg (Option.getD · {}) (packArgsAux_p8 { x8 := sret } a0 a1 a2 a3 a4 a5 a6 a7).symm
  | .i32 _ :: _ | .v128 _ :: _ | .flags _ :: _
  | .i64 _ :: .i32 _ :: _ | .i64 _ :: .v128 _ :: _ | .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i32 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .v128 _ :: _ | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .flags _ :: _
  | .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: .i64 _ :: _ :: _ => rfl
@[expose] def abiCallPreSret (s : AbiSpec) (argCount : Nat) (args : List Val) : SepProp :=
  Option.elim (packArgsSret argCount args) ⌜False⌝ s.pre
@[expose] def abiCallPostSret (s : AbiSpec) (args : List Val) : Nat → List Val → SepProp
  | 0, [] => s.post (regsOfArgsSret args) {} | 1, [.i64 r0] => s.post (regsOfArgsSret args) { x0 := r0 }
  | 2, [.i64 r0, .i64 r1] => s.post (regsOfArgsSret args) { x0 := r0, x1 := r1 } | _, _ => ⌜False⌝
/-- Lift a `AtomSep.AbiSpec` with `x8` indirect result pointer (`[x8, x0..x{argCount-1}]`, `0..2` `i64` rets). -/
@[expose] def abiCallSpecSret (argCount retCount : Nat) (s : AbiSpec) : IRCallSpec :=
  { pre := abiCallPreSret s argCount, post := fun args rv => abiCallPostSret s args retCount rv }
/-- Return-arity-polymorphic `x8`-`sret` postcondition adapter for indirect calls (`BLR`),
    matching `abiCallPostSret` identically when `args.length = argCount + 1` and `rv.length = retCount`. -/
@[expose] def abiCallPostAddrSret (s : AbiSpec) (argCount retCount : Nat) (args rv : List Val) : SepProp :=
  if args.length == argCount + 1 then
    match retCount, rv with
    | 0, _ => s.post (regsOfArgsSret args) {}
    | 1, .i64 r0 :: _ => s.post (regsOfArgsSret args) { x0 := r0 }
    | 1, [] => ∃ₛ r0 : BitVec 64, s.post (regsOfArgsSret args) { x0 := r0 }
    | 2, [.i64 r0, .i64 r1] => s.post (regsOfArgsSret args) { x0 := r0, x1 := r1 }
    | 2, [.i64 r0] => ∃ₛ r1 : BitVec 64, s.post (regsOfArgsSret args) { x0 := r0, x1 := r1 }
    | 2, [] => ∃ₛ r0 : BitVec 64, ∃ₛ r1 : BitVec 64, s.post (regsOfArgsSret args) { x0 := r0, x1 := r1 }
    | _, _ => ⌜True⌝
  else ⌜True⌝
/-- Lift an `x8`-`sret` `AtomSep.AbiSpec` (`[x8, x0..x{argCount-1}]`, `0..2` `i64` rets) into an
    `IRCallSpec` suitable for `CalleeEnv.hasCallAddr` and `calleeAddrOk_abiSret` / `calleeAddrOk_abi_by`. -/
@[expose] def abiCallSpecAddrSret (argCount retCount : Nat) (s : AbiSpec) : IRCallSpec :=
  { pre := abiCallPreSret s argCount,
    post := fun args rv => abiCallPostAddrSret s argCount retCount args rv,
    isSret := true }
theorem packArgsSret_0 (sret) : packArgsSret 0 [.i64 sret] = some { x8 := sret } := rfl
theorem packArgsSret_1 (sret a0) : packArgsSret 1 [.i64 sret, .i64 a0] = some { x8 := sret, x0 := a0 } := packArgsAux_p1 { x8 := sret } a0
theorem packArgsSret_2 (sret a0 a1) : packArgsSret 2 [.i64 sret, .i64 a0, .i64 a1] = some { x8 := sret, x0 := a0, x1 := a1 } := packArgsAux_p2 { x8 := sret } a0 a1
theorem packArgsSret_3 (sret a0 a1 a2) : packArgsSret 3 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } := packArgsAux_p3 { x8 := sret } a0 a1 a2
theorem packArgsSret_4 (sret a0 a1 a2 a3) : packArgsSret 4 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := packArgsAux_p4 { x8 := sret } a0 a1 a2 a3
theorem packArgsSret_5 (sret a0 a1 a2 a3 a4) : packArgsSret 5 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := packArgsAux_p5 { x8 := sret } a0 a1 a2 a3 a4
theorem packArgsSret_6 (sret a0 a1 a2 a3 a4 a5) : packArgsSret 6 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := packArgsAux_p6 { x8 := sret } a0 a1 a2 a3 a4 a5
theorem packArgsSret_7 (sret a0 a1 a2 a3 a4 a5 a6) : packArgsSret 7 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := packArgsAux_p7 { x8 := sret } a0 a1 a2 a3 a4 a5 a6
theorem packArgsSret_8 (sret a0 a1 a2 a3 a4 a5 a6 a7) : packArgsSret 8 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = some { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := packArgsAux_p8 { x8 := sret } a0 a1 a2 a3 a4 a5 a6 a7
theorem readCallArgValsSret_0 (rb : MachineRegs) : readCallArgValsSret rb 0 = [.i64 rb.x8] := rfl
theorem readCallArgValsSret_1 (rb : MachineRegs) : readCallArgValsSret rb 1 = [.i64 rb.x8, .i64 rb.x0] := rfl
theorem readCallArgValsSret_2 (rb : MachineRegs) : readCallArgValsSret rb 2 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1] := rfl
theorem readCallArgValsSret_3 (rb : MachineRegs) : readCallArgValsSret rb 3 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2] := rfl
theorem readCallArgValsSret_4 (rb : MachineRegs) : readCallArgValsSret rb 4 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] := rfl
theorem readCallArgValsSret_5 (rb : MachineRegs) : readCallArgValsSret rb 5 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4] := rfl
theorem readCallArgValsSret_6 (rb : MachineRegs) : readCallArgValsSret rb 6 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5] := rfl
theorem readCallArgValsSret_7 (rb : MachineRegs) : readCallArgValsSret rb 7 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6] := rfl
theorem readCallArgValsSret_8 (rb : MachineRegs) : readCallArgValsSret rb 8 = [.i64 rb.x8, .i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3, .i64 rb.x4, .i64 rb.x5, .i64 rb.x6, .i64 rb.x7] := rfl
theorem regsOfArgsSret_0 (sret) : regsOfArgsSret [.i64 sret] = { x8 := sret } := rfl
theorem regsOfArgsSret_1 (sret a0) : regsOfArgsSret [.i64 sret, .i64 a0] = { x8 := sret, x0 := a0 } := rfl
theorem regsOfArgsSret_2 (sret a0 a1) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1] = { x8 := sret, x0 := a0, x1 := a1 } := rfl
theorem regsOfArgsSret_3 (sret a0 a1 a2) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } := rfl
theorem regsOfArgsSret_4 (sret a0 a1 a2 a3) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := rfl
theorem regsOfArgsSret_5 (sret a0 a1 a2 a3 a4) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := rfl
theorem regsOfArgsSret_6 (sret a0 a1 a2 a3 a4 a5) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := rfl
theorem regsOfArgsSret_7 (sret a0 a1 a2 a3 a4 a5 a6) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := rfl
theorem regsOfArgsSret_8 (sret a0 a1 a2 a3 a4 a5 a6 a7) : regsOfArgsSret [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := rfl
theorem abiCallPreSret_0 (s sret) : abiCallPreSret s 0 [.i64 sret] = s.pre { x8 := sret } := rfl
theorem abiCallPreSret_1 (s sret a0) : abiCallPreSret s 1 [.i64 sret, .i64 a0] = s.pre { x8 := sret, x0 := a0 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_1 sret a0)
theorem abiCallPreSret_2 (s sret a0 a1) : abiCallPreSret s 2 [.i64 sret, .i64 a0, .i64 a1] = s.pre { x8 := sret, x0 := a0, x1 := a1 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_2 sret a0 a1)
theorem abiCallPreSret_3 (s sret a0 a1 a2) : abiCallPreSret s 3 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_3 sret a0 a1 a2)
theorem abiCallPreSret_4 (s sret a0 a1 a2 a3) : abiCallPreSret s 4 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_4 sret a0 a1 a2 a3)
theorem abiCallPreSret_5 (s sret a0 a1 a2 a3 a4) : abiCallPreSret s 5 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_5 sret a0 a1 a2 a3 a4)
theorem abiCallPreSret_6 (s sret a0 a1 a2 a3 a4 a5) : abiCallPreSret s 6 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_6 sret a0 a1 a2 a3 a4 a5)
theorem abiCallPreSret_7 (s sret a0 a1 a2 a3 a4 a5 a6) : abiCallPreSret s 7 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_7 sret a0 a1 a2 a3 a4 a5 a6)
theorem abiCallPreSret_8 (s sret a0 a1 a2 a3 a4 a5 a6 a7) : abiCallPreSret s 8 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] = s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } := congrArg (Option.elim · ⌜False⌝ s.pre) (packArgsSret_8 sret a0 a1 a2 a3 a4 a5 a6 a7)
@[simp] theorem abiCallPostSret_0 (s : AbiSpec) (args : List Val) :
    abiCallPostSret s args 0 [] = s.post (regsOfArgsSret args) {} := rfl
theorem abiCallPostSret_0_nil (s : AbiSpec) (args : List Val) :
    abiCallPostSret s args 0 [] = s.post (regsOfArgsSret args) {} := rfl
@[simp] theorem abiCallPostSret_1 (s : AbiSpec) (args : List Val) (r0 : BitVec 64) :
    abiCallPostSret s args 1 [.i64 r0] = s.post (regsOfArgsSret args) { x0 := r0 } := rfl
@[simp] theorem abiCallPostSret_2 (s : AbiSpec) (args : List Val) (r0 r1 : BitVec 64) :
    abiCallPostSret s args 2 [.i64 r0, .i64 r1] = s.post (regsOfArgsSret args) { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_0_0 (s sret) : abiCallPostAddrSret s 0 0 [.i64 sret] [] = s.post { x8 := sret } {} := rfl
@[simp] theorem abiCallPostAddrSret_0_1 (s sret r0) : abiCallPostAddrSret s 0 1 [.i64 sret] [.i64 r0] = s.post { x8 := sret } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_0_2 (s sret r0 r1) : abiCallPostAddrSret s 0 2 [.i64 sret] [.i64 r0, .i64 r1] = s.post { x8 := sret } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_1_0 (s sret a0) : abiCallPostAddrSret s 1 0 [.i64 sret, .i64 a0] [] = s.post { x8 := sret, x0 := a0 } {} := rfl
@[simp] theorem abiCallPostAddrSret_1_1 (s sret a0 r0) : abiCallPostAddrSret s 1 1 [.i64 sret, .i64 a0] [.i64 r0] = s.post { x8 := sret, x0 := a0 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_1_2 (s sret a0 r0 r1) : abiCallPostAddrSret s 1 2 [.i64 sret, .i64 a0] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_2_0 (s sret a0 a1) : abiCallPostAddrSret s 2 0 [.i64 sret, .i64 a0, .i64 a1] [] = s.post { x8 := sret, x0 := a0, x1 := a1 } {} := rfl
@[simp] theorem abiCallPostAddrSret_2_1 (s sret a0 a1 r0) : abiCallPostAddrSret s 2 1 [.i64 sret, .i64 a0, .i64 a1] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_2_2 (s sret a0 a1 r0 r1) : abiCallPostAddrSret s 2 2 [.i64 sret, .i64 a0, .i64 a1] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_3_0 (s sret a0 a1 a2) : abiCallPostAddrSret s 3 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } {} := rfl
@[simp] theorem abiCallPostAddrSret_3_1 (s sret a0 a1 a2 r0) : abiCallPostAddrSret s 3 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_3_2 (s sret a0 a1 a2 r0 r1) : abiCallPostAddrSret s 3 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_4_0 (s sret a0 a1 a2 a3) : abiCallPostAddrSret s 4 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } {} := rfl
@[simp] theorem abiCallPostAddrSret_4_1 (s sret a0 a1 a2 a3 r0) : abiCallPostAddrSret s 4 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_4_2 (s sret a0 a1 a2 a3 r0 r1) : abiCallPostAddrSret s 4 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_5_0 (s sret a0 a1 a2 a3 a4) : abiCallPostAddrSret s 5 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } {} := rfl
@[simp] theorem abiCallPostAddrSret_5_1 (s sret a0 a1 a2 a3 a4 r0) : abiCallPostAddrSret s 5 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_5_2 (s sret a0 a1 a2 a3 a4 r0 r1) : abiCallPostAddrSret s 5 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_6_0 (s sret a0 a1 a2 a3 a4 a5) : abiCallPostAddrSret s 6 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } {} := rfl
@[simp] theorem abiCallPostAddrSret_6_1 (s sret a0 a1 a2 a3 a4 a5 r0) : abiCallPostAddrSret s 6 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_6_2 (s sret a0 a1 a2 a3 a4 a5 r0 r1) : abiCallPostAddrSret s 6 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_7_0 (s sret a0 a1 a2 a3 a4 a5 a6) : abiCallPostAddrSret s 7 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } {} := rfl
@[simp] theorem abiCallPostAddrSret_7_1 (s sret a0 a1 a2 a3 a4 a5 a6 r0) : abiCallPostAddrSret s 7 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_7_2 (s sret a0 a1 a2 a3 a4 a5 a6 r0 r1) : abiCallPostAddrSret s 7 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } { x0 := r0, x1 := r1 } := rfl
@[simp] theorem abiCallPostAddrSret_8_0 (s sret a0 a1 a2 a3 a4 a5 a6 a7) : abiCallPostAddrSret s 8 0 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } {} := rfl
@[simp] theorem abiCallPostAddrSret_8_1 (s sret a0 a1 a2 a3 a4 a5 a6 a7 r0) : abiCallPostAddrSret s 8 1 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [.i64 r0] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } { x0 := r0 } := rfl
@[simp] theorem abiCallPostAddrSret_8_2 (s sret a0 a1 a2 a3 a4 a5 a6 a7 r0 r1) : abiCallPostAddrSret s 8 2 [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] [.i64 r0, .i64 r1] = s.post { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } { x0 := r0, x1 := r1 } := rfl
macro "ir_abi_simp" : tactic => `(tactic| (
  try dsimp only [envGetList, envGet]
  simp only [abiCallSpec, abiCallSpecAddr, abiCallSpecAddrSret, abiCallSpecSret,
    abiCallPost_0, abiCallPost_1, abiCallPost_2,
    abiCallPostSret_0, abiCallPostSret_1, abiCallPostSret_2,
    abiCallPost, abiCallPostSret,
    abiCallPre_0, abiCallPre_1, abiCallPre_2, abiCallPre_3, abiCallPre_4,
    abiCallPre_5, abiCallPre_6, abiCallPre_7, abiCallPre_8,
    abiCallPreSret_0, abiCallPreSret_1, abiCallPreSret_2, abiCallPreSret_3, abiCallPreSret_4,
    abiCallPreSret_5, abiCallPreSret_6, abiCallPreSret_7, abiCallPreSret_8,
    abiCallPostAddr_0_0, abiCallPostAddr_0_1, abiCallPostAddr_0_2,
    abiCallPostAddr_1_0, abiCallPostAddr_1_1, abiCallPostAddr_1_2,
    abiCallPostAddr_2_0, abiCallPostAddr_2_1, abiCallPostAddr_2_2,
    abiCallPostAddr_3_0, abiCallPostAddr_3_1, abiCallPostAddr_3_2,
    abiCallPostAddr_4_0, abiCallPostAddr_4_1, abiCallPostAddr_4_2,
    abiCallPostAddr_5_0, abiCallPostAddr_5_1, abiCallPostAddr_5_2,
    abiCallPostAddr_6_0, abiCallPostAddr_6_1, abiCallPostAddr_6_2,
    abiCallPostAddr_7_0, abiCallPostAddr_7_1, abiCallPostAddr_7_2,
    abiCallPostAddr_8_0, abiCallPostAddr_8_1, abiCallPostAddr_8_2,
    abiCallPostAddrSret_0_0, abiCallPostAddrSret_0_1, abiCallPostAddrSret_0_2,
    abiCallPostAddrSret_1_0, abiCallPostAddrSret_1_1, abiCallPostAddrSret_1_2,
    abiCallPostAddrSret_2_0, abiCallPostAddrSret_2_1, abiCallPostAddrSret_2_2,
    abiCallPostAddrSret_3_0, abiCallPostAddrSret_3_1, abiCallPostAddrSret_3_2,
    abiCallPostAddrSret_4_0, abiCallPostAddrSret_4_1, abiCallPostAddrSret_4_2,
    abiCallPostAddrSret_5_0, abiCallPostAddrSret_5_1, abiCallPostAddrSret_5_2,
    abiCallPostAddrSret_6_0, abiCallPostAddrSret_6_1, abiCallPostAddrSret_6_2,
    abiCallPostAddrSret_7_0, abiCallPostAddrSret_7_1, abiCallPostAddrSret_7_2,
    abiCallPostAddrSret_8_0, abiCallPostAddrSret_8_1, abiCallPostAddrSret_8_2,
    regsOfArgs_0, regsOfArgs_1, regsOfArgs_2, regsOfArgs_3, regsOfArgs_4,
    regsOfArgs_5, regsOfArgs_6, regsOfArgs_7, regsOfArgs_8,
    regsOfArgsSret_0, regsOfArgsSret_1, regsOfArgsSret_2, regsOfArgsSret_3, regsOfArgsSret_4,
    regsOfArgsSret_5, regsOfArgsSret_6, regsOfArgsSret_7, regsOfArgsSret_8]))
theorem valsMatchCallArgsSret_eq {rb : MachineRegs} {n : Nat} {args : List Val}
    (h : valsMatchCallArgsSret rb n args) : args = readCallArgValsSret rb n := by
  rcases h with ⟨rest, rfl, hrest⟩
  rw [valsMatchCallArgs_eq hrest]; rfl
theorem valsMatchEntryLocs_sret_self (n : Nat) (rb : MachineRegs) :
    valsMatchEntryLocs rb (abiEntryLocsSret n) (readCallArgValsSret rb n) :=
  ⟨rfl, valsMatchEntryLocs_self n rb⟩
theorem valsMatchEntryLocs_sret_eq {rb : MachineRegs} {n : Nat} {args : List Val}
    (h : valsMatchEntryLocs rb (abiEntryLocsSret n) args) : args = readCallArgValsSret rb n := by
  cases args with
  | nil => exact False.elim h
  | cons v rest =>
    cases v with
    | i64 _ => rcases h with ⟨hv, hrest⟩; rw [← hv, valsMatchEntryLocs_eq hrest]; rfl
    | i32 _ | v128 _ | flags _ => exact False.elim h
/-- Witness that `s` inspects only `x8`, `x0..x(argCount-1)`, and `x0..x(retCount-1)`; `{}` discharges standard specs. -/
structure OnlyArgsRetsSret (argCount retCount : Nat) (s : AbiSpec) : Prop where
  pre_eq : ∀ rb : MachineRegs, s.pre (regsOfArgsSret (readCallArgValsSret rb argCount)) = s.pre rb :=
    by intro rb; first | rfl | (cases rb; rfl)
  post_eq : ∀ rb rb' : MachineRegs,
    s.post (regsOfArgsSret (readCallArgValsSret rb argCount)) (regsOfRets (readCallRetVals rb' retCount)) =
      s.post rb rb' :=
    by intro rb rb'; first | rfl | (cases rb; rfl) | (cases rb'; rfl) | (cases rb; cases rb'; rfl)

theorem regsOfArgsSret_readCallArgValsSret_0 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 0) = { x8 := rb.x8 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_1 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 1) = { x8 := rb.x8, x0 := rb.x0 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_2 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 2) = { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_3 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 3) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_4 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 4) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_5 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 5) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_6 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 6) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_7 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 7) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6 } := rfl
theorem regsOfArgsSret_readCallArgValsSret_8 (rb : MachineRegs) :
    regsOfArgsSret (readCallArgValsSret rb 8) =
      { x8 := rb.x8, x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3, x4 := rb.x4, x5 := rb.x5, x6 := rb.x6, x7 := rb.x7 } := rfl

theorem regsOfArgsSret_readCallArgValsSret_x8 (rb : MachineRegs) {n : Nat} (hn : n ≤ 8) :
    (regsOfArgsSret (readCallArgValsSret rb n)).x8 = rb.x8 := by
  match n with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl | _ + 9 => omega

theorem regsOfArgsSret_readCallArgValsSret_eq (rb : MachineRegs) {n i : Nat} (hi : i < n) (hn : n ≤ 8) :
    (regsOfArgsSret (readCallArgValsSret rb n)).readReg64 (.gpr (BitVec.ofNat 5 i)) =
      rb.readReg64 (.gpr (BitVec.ofNat 5 i)) := by
  match n with
  | 0 => exact absurd hi (Nat.not_lt_zero _)
  | 1 => match i with | 0 => rfl | _ + 1 => omega
  | 2 => match i with | 0 | 1 => rfl | _ + 2 => omega
  | 3 => match i with | 0 | 1 | 2 => rfl | _ + 3 => omega
  | 4 => match i with | 0 | 1 | 2 | 3 => rfl | _ + 4 => omega
  | 5 => match i with | 0 | 1 | 2 | 3 | 4 => rfl | _ + 5 => omega
  | 6 => match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
  | 7 => match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | _ + 7 => omega
  | 8 => match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  | _ + 9 => omega

theorem readCallArgValsSret_regsOfArgsSret_readCallArgValsSret (rb : MachineRegs) {n₁ n₂ : Nat}
    (hle : n₁ ≤ n₂) (hn₂ : n₂ ≤ 8) :
    readCallArgValsSret (regsOfArgsSret (readCallArgValsSret rb n₂)) n₁ = readCallArgValsSret rb n₁ := by
  change Val.i64 (regsOfArgsSret (readCallArgValsSret rb n₂)).x8 ::
      (List.range n₁).map (fun i => Val.i64 ((regsOfArgsSret (readCallArgValsSret rb n₂)).readReg64 (.gpr (BitVec.ofNat 5 i)))) =
    Val.i64 rb.x8 :: (List.range n₁).map (fun i => Val.i64 (rb.readReg64 (.gpr (BitVec.ofNat 5 i))))
  rw [regsOfArgsSret_readCallArgValsSret_x8 rb hn₂]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [regsOfArgsSret_readCallArgValsSret_eq rb (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hle) hn₂]

/-- Constant `AbiSpec` whose `pre`/`post` ignore registers satisfies `OnlyArgsRetsSret` for any `(n, r)`. -/
theorem OnlyArgsRetsSret.of_const {n r k : Nat} {P Q : SepProp} :
    OnlyArgsRetsSret n r { pre := fun _ => P, post := fun _ _ => Q, stackNeed := k } :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

/-- Frame a register-independent resource `P` onto the left of `s.pre`. -/
theorem OnlyArgsRetsSret.frame_pre {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (P : SepProp) :
    OnlyArgsRetsSret n r { s with pre := fun rb => P ∗ s.pre rb } :=
  ⟨fun rb => congrArg (P ∗ ·) (h.pre_eq rb), h.post_eq⟩

/-- Frame a register-independent resource `P` onto the right of `s.pre`. -/
theorem OnlyArgsRetsSret.frame_pre_right {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (P : SepProp) :
    OnlyArgsRetsSret n r { s with pre := fun rb => s.pre rb ∗ P } :=
  ⟨fun rb => congrArg (· ∗ P) (h.pre_eq rb), h.post_eq⟩

/-- Frame a register-independent resource `Q` onto the left of `s.post`. -/
theorem OnlyArgsRetsSret.frame_post {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (Q : SepProp) :
    OnlyArgsRetsSret n r { s with post := fun rb rb' => Q ∗ s.post rb rb' } :=
  ⟨h.pre_eq, fun rb rb' => congrArg (Q ∗ ·) (h.post_eq rb rb')⟩

/-- Frame a register-independent resource `Q` onto the right of `s.post`. -/
theorem OnlyArgsRetsSret.frame_post_right {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (Q : SepProp) :
    OnlyArgsRetsSret n r { s with post := fun rb rb' => s.post rb rb' ∗ Q } :=
  ⟨h.pre_eq, fun rb rb' => congrArg (· ∗ Q) (h.post_eq rb rb')⟩

/-- Frame a register-independent invariant `F` onto both `s.pre` and `s.post` (`s.frame F`). -/
theorem OnlyArgsRetsSret.frame {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (F : SepProp) :
    OnlyArgsRetsSret n r (s.frame F) :=
  ⟨fun rb => congrArg (· ∗ F) (h.pre_eq rb), fun rb rb' => congrArg (· ∗ F) (h.post_eq rb rb')⟩

/-- Changing `stackNeed` preserves `OnlyArgsRetsSret`. -/
theorem OnlyArgsRetsSret.withStackNeed {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s) (k : Nat) :
    OnlyArgsRetsSret n r { s with stackNeed := k } :=
  ⟨h.pre_eq, h.post_eq⟩

/-- Monotonicity of `OnlyArgsRetsSret`: a spec depending only on `x8` + `(n₁, r₁)` registers also
    depends only on `x8` + any larger `(n₂, r₂)` window (`n₁ ≤ n₂ ≤ 8`, `r₁ ≤ r₂ ≤ 2`). -/
theorem OnlyArgsRetsSret.weaken {n₁ n₂ r₁ r₂ : Nat} {s : AbiSpec}
    (h : OnlyArgsRetsSret n₁ r₁ s) (hn : n₁ ≤ n₂ := by omega) (hn₂ : n₂ ≤ 8 := by decide)
    (hr : r₁ ≤ r₂ := by omega) (hr₂ : r₂ ≤ 2 := by decide) :
    OnlyArgsRetsSret n₂ r₂ s :=
  ⟨fun rb => by
     rw [← h.pre_eq (regsOfArgsSret (readCallArgValsSret rb n₂)),
       readCallArgValsSret_regsOfArgsSret_readCallArgValsSret rb hn hn₂, h.pre_eq rb],
   fun rb rb' => by
     rw [← h.post_eq (regsOfArgsSret (readCallArgValsSret rb n₂)) (regsOfRets (readCallRetVals rb' r₂)),
       readCallArgValsSret_regsOfArgsSret_readCallArgValsSret rb hn hn₂,
       readCallRetVals_regsOfRets_readCallRetVals rb' hr hr₂, h.post_eq rb rb']⟩

/-- Construct `OnlyArgsRetsSret` from pointwise register-equality hypotheses, avoiding manual
    `regsOfArgsSret` / `readCallArgValsSret` unfolding on specs wrapping non-`@[expose]` definitions. -/
theorem OnlyArgsRetsSret.of_regs_eq {n r : Nat} {s : AbiSpec}
    (hpre : ∀ rb₁ rb₂ : MachineRegs,
      rb₁.x8 = rb₂.x8 →
      (∀ i < n, rb₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = rb₂.readReg64 (.gpr (BitVec.ofNat 5 i))) →
      s.pre rb₁ = s.pre rb₂)
    (hpost : ∀ rb₁ rb₂ rb₁' rb₂' : MachineRegs,
      rb₁.x8 = rb₂.x8 →
      (∀ i < n, rb₁.readReg64 (.gpr (BitVec.ofNat 5 i)) = rb₂.readReg64 (.gpr (BitVec.ofNat 5 i))) →
      (∀ j < r, rb₁'.readReg64 (.gpr (BitVec.ofNat 5 j)) = rb₂'.readReg64 (.gpr (BitVec.ofNat 5 j))) →
      s.post rb₁ rb₁' = s.post rb₂ rb₂')
    (hn : n ≤ 8 := by decide) (hr : r ≤ 2 := by decide) :
    OnlyArgsRetsSret n r s :=
  ⟨fun rb => hpre _ rb (regsOfArgsSret_readCallArgValsSret_x8 rb hn)
     (fun _ hi => regsOfArgsSret_readCallArgValsSret_eq rb hi hn),
   fun rb rb' => hpost _ rb _ rb' (regsOfArgsSret_readCallArgValsSret_x8 rb hn)
     (fun _ hi => regsOfArgsSret_readCallArgValsSret_eq rb hi hn)
     (fun _ hj => regsOfRets_readCallRetVals_eq rb' hj hr)⟩
private theorem onlyArgsRetsSret_frame {n r : Nat} {s : AbiSpec} (h : OnlyArgsRetsSret n r s)
    (upd : MachineRegs → BitVec 64 → MachineRegs)
    (hargs : ∀ rb v, readCallArgValsSret (upd rb v) n = readCallArgValsSret rb n) :
    (∀ rb v, s.pre (upd rb v) = s.pre rb) ∧ (∀ rb rb' v, s.post (upd rb v) rb' = s.post rb rb') :=
  ⟨fun rb v => by rw [← h.pre_eq (upd rb v), hargs, h.pre_eq],
   fun rb rb' v => by rw [← h.post_eq (upd rb v) rb', hargs, h.post_eq]⟩
theorem OnlyArgsRetsSret.frameX30 {n r : Nat} {s : AbiSpec} (hn : n ≤ 8) (h : OnlyArgsRetsSret n r s) : s.FrameX30 :=
  onlyArgsRetsSret_frame h (fun rb v => { rb with x30 := v }) fun rb v =>
    congrArg (Val.i64 rb.x8 :: ·) (readCallArgVals_upd_x30 rb v hn)
theorem OnlyArgsRetsSret.frameX16 {n r : Nat} {s : AbiSpec} (hn : n ≤ 8) (h : OnlyArgsRetsSret n r s) : s.FrameX16 :=
  onlyArgsRetsSret_frame h (fun rb v => { rb with x16 := v }) fun rb v =>
    congrArg (Val.i64 rb.x8 :: ·) (readCallArgVals_upd_x16 rb v hn)
private theorem abiCallPreSret_read (n : Nat) (s : AbiSpec) (rb : MachineRegs) :
    abiCallPreSret s n (readCallArgValsSret rb n) = s.pre (regsOfArgsSret (readCallArgValsSret rb n)) := by
  obtain ⟨out, hout⟩ := packArgsAux_read0 rb n { x8 := rb.x8 }
  change Option.elim (packArgsAux { x8 := rb.x8 } 0 n (readCallArgVals rb n)) ⌜False⌝ s.pre = _
  rw [readCallArgValsSret, regsOfArgsSret_eq_packArgsAux, readCallArgVals_length, hout]; rfl
private theorem abiCallPostSret_read {r : Nat} (hr : r ≤ 2) (s : AbiSpec) (args : List Val) (rb' : MachineRegs) :
    abiCallPostSret s args r (readCallRetVals rb' r) = s.post (regsOfArgsSret args) (regsOfRets (readCallRetVals rb' r)) := by
  match r with | 0 | 1 | 2 => rfl | _ + 3 => omega
theorem abiCallPreSret_entails_of_only {n r : Nat} {s : AbiSpec} (honly : OnlyArgsRetsSret n r s)
    {rb : MachineRegs} {args : List Val} (hargs : valsMatchCallArgsSret rb n args) :
    (abiCallSpecSret n r s).pre args ⊢ s.pre rb := by
  rw [valsMatchCallArgsSret_eq hargs]; change abiCallPreSret s n (readCallArgValsSret rb n) ⊢ s.pre rb
  rw [abiCallPreSret_read, honly.pre_eq]; exact Entails.rfl
theorem abiCallPostSret_entails_of_only {n r : Nat} {s : AbiSpec} (hr : r ≤ 2) (honly : OnlyArgsRetsSret n r s)
    {rb rb' : MachineRegs} {args : List Val} (hargs : valsMatchCallArgsSret rb n args) :
    s.post rb rb' ⊢ (abiCallSpecSret n r s).post args (readCallRetVals rb' r) := by
  rw [valsMatchCallArgsSret_eq hargs]
  change s.post rb rb' ⊢ abiCallPostSret s (readCallArgValsSret rb n) r (readCallRetVals rb' r)
  rw [abiCallPostSret_read hr, honly.post_eq]; exact Entails.rfl
private theorem packArgsSret_none_of_len_ne {n : Nat} {args : List Val}
    (h : args.length ≠ n + 1) : packArgsSret n args = none := by
  cases args with
  | nil => rfl
  | cons v rest =>
    cases v with
    | i64 sret =>
      have hrest : rest.length ≠ n := by simpa using h
      exact packArgsAux_none_of_len_ne hrest
    | i32 _ | v128 _ | flags _ => rfl
private theorem abiCallPostAddrSret_entails_of_only {n r rc : Nat} {s : AbiSpec}
    (hr : r ≤ 2) (hrc : rc ≤ 2) (honly : OnlyArgsRetsSret n r s)
    {rb rb' : MachineRegs} {args : List Val}
    (hargs : valsMatchCallArgsSret rb n args) :
    s.post rb rb' ⊢ abiCallPostAddrSret s n r args (readCallRetVals rb' rc) := by
  have heq := valsMatchCallArgsSret_eq hargs
  subst heq
  have hbeq : ((readCallArgValsSret rb n).length == n + 1) = true := by
    rw [show (readCallArgValsSret rb n).length = n + 1 by simp [readCallArgValsSret, readCallArgVals]]
    exact beq_self_eq_true (n + 1)
  unfold abiCallPostAddrSret
  rw [ite_eq_left hbeq]
  rw [← honly.post_eq rb rb']
  match r, rc with
  | 0, 0 | 0, 1 | 0, 2 => exact Entails.rfl
  | 1, 0 => exact sepExists_intro (fun r0 => s.post (regsOfArgsSret (readCallArgValsSret rb n)) { x0 := r0 }) rb'.x0
  | 1, 1 | 1, 2 => exact Entails.rfl
  | 2, 0 =>
    refine Entails.trans
      (sepExists_intro (fun r1 => s.post (regsOfArgsSret (readCallArgValsSret rb n)) { x0 := rb'.x0, x1 := r1 }) rb'.x1) ?_
    exact sepExists_intro (fun r0 => ∃ₛ r1, s.post (regsOfArgsSret (readCallArgValsSret rb n)) { x0 := r0, x1 := r1 }) rb'.x0
  | 2, 1 => exact sepExists_intro (fun r1 => s.post (regsOfArgsSret (readCallArgValsSret rb n)) { x0 := rb'.x0, x1 := r1 }) rb'.x1
  | 2, 2 => exact Entails.rfl
  | _ + 3, _ => omega
  | _, _ + 3 => omega

section SretCalleeBuilders
variable {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
  {ctx : SepProp} {maxCalleeStack : Nat} {symSigs : List (TargetRef × Nat × Nat)}
  {sretSyms : List SymId} {flavor : AbiFlavor}
/-- Discharge `CalleeAddrOk` for `x8`-`sret` indirect callees wrapped in `abiCallSpecAddrSret`. -/
theorem calleeAddrOk_abiSret {addrSpecs : BitVec 64 → IRCallSpec → Prop}
    (hok : ∀ (target : BitVec 64) (irSpec : IRCallSpec),
      addrSpecs target irSpec →
      ∃ (argCount retCount : Nat) (abiSpec : AbiSpec),
        argCount ≤ 8 ∧ retCount ≤ 2 ∧
        irSpec = abiCallSpecAddrSret argCount retCount abiSpec ∧
        OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit target ctx abiSpec flavor) :
    CalleeAddrOk onExit ctx maxCalleeStack addrSpecs flavor := by
  intro target ac rc irSpec haddr _ hrc
  obtain ⟨n, r, abiSpec, hn8, hr2, rfl, honly, hstack, habi⟩ := hok target irSpec haddr
  refine ⟨abiSpec, honly.frameX30 hn8, hstack, habi, ?_, ?_, fun h => by simp [abiCallSpecAddrSret] at h⟩
  · intro rb argVals hargs
    by_cases heq : ac = n
    · subst heq; exact abiCallPreSret_entails_of_only honly hargs
    · have hlen : argVals.length ≠ n + 1 := by
        rw [valsMatchCallArgsSret_eq hargs]; simp [readCallArgValsSret, readCallArgVals, heq]
      change Option.elim (packArgsSret n argVals) ⌜False⌝ abiSpec.pre ⊢ abiSpec.pre rb
      rw [packArgsSret_none_of_len_ne hlen]
      exact pure_elim False.elim
  · intro rb rb' argVals hargs _
    by_cases heq : ac = n
    · subst heq; exact abiCallPostAddrSret_entails_of_only hr2 hrc honly hargs
    · have hlen : (argVals.length == n + 1) = false := by
        rw [valsMatchCallArgsSret_eq hargs]; simp [readCallArgValsSret, readCallArgVals, heq]
      change abiSpec.post rb rb' ⊢ abiCallPostAddrSret abiSpec n r argVals (readCallRetVals rb' rc)
      unfold abiCallPostAddrSret
      rw [hlen]
      exact pure_intro trivial
/-- Discharge `CalleeAddrOk` for mixed standard (`abiCallSpecAddr`) and `x8`-`sret`
    (`abiCallSpecAddrSret`) indirect callees in a single `CalleeEnv.hasCallAddr`. -/
theorem calleeAddrOk_abi_by {addrSpecs : BitVec 64 → IRCallSpec → Prop}
    (hok : ∀ (target : BitVec 64) (irSpec : IRCallSpec),
      addrSpecs target irSpec →
      (∃ (argCount retCount : Nat) (abiSpec : AbiSpec),
        argCount ≤ 8 ∧ retCount ≤ 2 ∧
        irSpec = abiCallSpecAddr argCount retCount abiSpec ∧
        OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit target ctx abiSpec flavor) ∨
      (∃ (argCount retCount : Nat) (abiSpec : AbiSpec),
        argCount ≤ 8 ∧ retCount ≤ 2 ∧
        irSpec = abiCallSpecAddrSret argCount retCount abiSpec ∧
        OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit target ctx abiSpec flavor)) :
    CalleeAddrOk onExit ctx maxCalleeStack addrSpecs flavor := by
  intro target ac rc irSpec haddr harg hret
  rcases hok target irSpec haddr with hstd | hsret
  · exact calleeAddrOk_abi (addrSpecs := fun t s => t = target ∧ s = irSpec)
      (fun _ _ ⟨ht, hs⟩ => by subst ht; subst hs; exact hstd) target ac rc irSpec ⟨rfl, rfl⟩ harg hret
  · exact calleeAddrOk_abiSret (addrSpecs := fun t s => t = target ∧ s = irSpec)
      (fun _ _ ⟨ht, hs⟩ => by subst ht; subst hs; exact hsret) target ac rc irSpec ⟨rfl, rfl⟩ harg hret
theorem calleeEntryOk_abi_sret_atTargetAddend {symId : SymId} {sigTarget : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (sigTarget, argCount, retCount))
    (hok : ∀ off target addend irSpec,
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor)
    (hself : ∀ off irSpec, sigTarget = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget sigTarget = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor := by
  have hmk : ∀ (addr : BitVec 64) (irSpec : IRCallSpec) (abiSpec : AbiSpec),
      irSpec = abiCallSpecSret argCount retCount abiSpec →
      OnlyArgsRetsSret argCount retCount abiSpec →
      abiSpec.stackNeed ≤ maxCalleeStack →
      AbiCallOk onExit addr ctx abiSpec flavor →
      ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit addr ctx abiSpec flavor ∧
        (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
    intro addr irSpec abiSpec heq honly hstack habi
    subst heq
    exact ⟨abiSpec, honly.frameX30 harg, hstack, habi,
      fun _ _ h => abiCallPreSret_entails_of_only honly (by rw [valsMatchCallArgsBy, hsret] at h; exact h),
      fun _ _ _ h _ => abiCallPostSret_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hsret] at h; exact h)⟩
  intro off tgt ac rc irSpec hP hsig' hrel _ _
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
  cases sigTarget with
  | sym name weak =>
    obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
      hok off (.sym name weak) 0 irSpec rfl rfl hrel hP
    exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
      (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with hrel | hnone
        · rcases hrel with ⟨r, hr, hk, ha, ht⟩
          rw [hr]
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hok off (.atom id 0) 0 irSpec (effectiveCallTarget_atom_zero id) rfl ⟨r, hr, hk, ha, ht⟩ hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
            (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
        · rw [hnone]
          have hid' : id = atom.id := beq_iff_eq.mp hid
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hself off irSpec (by rw [hid']) hnone hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
          hok off (.atom id 0) 0 irSpec (effectiveCallTarget_atom_zero id) rfl hrel hP
        exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
          (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
    | succ k =>
      dsimp only at hrel ⊢
      rcases hrel with ⟨r, hr, hk, hva, heff⟩
      rw [hr]
      obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
        hok off r.target r.addend irSpec heff hva ⟨r, hr, hk, rfl, rfl⟩ hP
      exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
theorem calleeEntryOk_abi_sret_atTarget {symId : SymId} {target : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hok : ∀ off irSpec,
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTarget atom.id off target) ctx abiSpec flavor)
    (hself : ∀ off irSpec, target = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_atTargetAddend hsig
    (fun off tgt addend irSpec heff hva hreloc hP => by
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok off irSpec hreloc hP
      exact ⟨abiSpec, h1, h2, h3, (callTargetAddend_zero pl atom.id off _).symm ▸ habi⟩)
    hself harg hret hndef hsret
theorem calleeEntryOk_abi_sret_target {symId : SymId} {target : TargetRef} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = target → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_atTarget hsig
    (fun _ irSpec hreloc hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [callTarget_eq_targetBase_of_noVeneers hnoVen hreloc]; exact habi⟩)
    (fun _ irSpec htgt _ hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [htgt] at habi; simpa [LinkPlacement.targetBase] using habi⟩)
    harg hret hndef hsret hz
theorem calleeEntryOk_abi_sret {symId : SymId} {symName : String} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_target hsig hnoVen hok harg hret rfl hsret rfl
theorem calleeEntryOk_abi_sret_atom {symId : SymId} {calleeId : AtomId} {argCount retCount : Nat}
    {P : IRCallSpec → Prop} (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_target hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hsret rfl
/-- Offset-list-filtered variant of `calleeEntryOk_abi_sret_target`. -/
theorem calleeEntryOk_abi_sret_target_atOffsets {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = target →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_target hsig (fun r hr hkind htgt => hnoVen r.offset (hrelocs r hr hkind htgt))
    hok harg hret hndef hsret hz
/-- Offset-list-filtered variant of `calleeEntryOk_abi_sret` for `.sym symName false` callees. -/
theorem calleeEntryOk_abi_sret_atOffsets {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .sym symName false →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_target_atOffsets offs hsig hnoVen hok hrelocs harg hret rfl hsret rfl
/-- Offset-list-filtered variant of `calleeEntryOk_abi_sret_atom` for `.atom calleeId 0` callees. -/
theorem calleeEntryOk_abi_sret_atom_atOffsets {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, (r.kind = .call26 ∨ r.kind = .jump26) → r.target = .atom calleeId 0 →
      r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor :=
  calleeEntryOk_abi_sret_target_atOffsets offs hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    hrelocs harg hret rfl hsret rfl
end SretCalleeBuilders

section SretEntryUnpack
variable {fn : IRFn} {callees : CalleeEnv} {s : AbiSpec} {retCount : Nat}

private theorem irFnOkWith_abiSret_general {inv : (AllocaId → BitVec 64) → Prop} {argCount : Nat}
    (h : ∀ ab (sret : BitVec 64) (rest : List Val), inv ab → rest.length = argCount →
      (∀ v ∈ rest, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry (.i64 sret :: rest)
        (s.pre (regsOfArgsSret (.i64 sret :: rest)) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPostSret s (.i64 sret :: rest) retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret argCount retCount s) := fun ab args hinv => by
  cases args with
  | nil =>
    change IRReaches fn callees ab _ fn.entry [] (⌜False⌝ ∗ _) _
    exact IRReaches.pure_left False.elim
  | cons v rest =>
    cases v with
    | i64 sret =>
      cases hp : packArgsAux { x8 := sret } 0 argCount rest with
      | none =>
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest)
          (Option.elim (packArgsAux { x8 := sret } 0 argCount rest) ⌜False⌝ s.pre ∗ _) _
        rw [hp]; exact IRReaches.pure_left False.elim
      | some rb =>
        obtain ⟨hl, hall⟩ := packArgsAux_eq_some hp
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest)
          (Option.elim (packArgsAux { x8 := sret } 0 argCount rest) ⌜False⌝ s.pre ∗ _) _
        rw [hp]
        have hregs : rb = regsOfArgsSret (.i64 sret :: rest) := by
          rw [regsOfArgsSret_eq_packArgsAux, hl, hp]; rfl
        rw [hregs]
        exact h ab sret rest hinv hl hall
    | i32 _ | v128 _ | flags _ =>
      change IRReaches fn callees ab _ fn.entry (_ :: rest) (⌜False⌝ ∗ _) _
      exact IRReaches.pure_left False.elim

private theorem irFnOk_abiSret_general {argCount : Nat}
    (h : ∀ ab (sret : BitVec 64) (rest : List Val), rest.length = argCount →
      (∀ v ∈ rest, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry (.i64 sret :: rest)
        (s.pre (regsOfArgsSret (.i64 sret :: rest)) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPostSret s (.i64 sret :: rest) retCount)) :
    IRFnOk fn callees (abiCallSpecSret argCount retCount s) := fun ab args =>
  irFnOkWith_abiSret_general (inv := fun _ => True) (fun ab sret rest _ hl hall => h ab sret rest hl hall) ab args trivial

theorem irFnOk_abiSret0 (h : ∀ ab sret, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret] (s.pre { x8 := sret } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 0 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl _ => unpackArgs0 hl ▸ h ab sret
theorem irFnOk_abiSret1 (h : ∀ ab sret a0, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0] (s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 1 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab sret a0
theorem irFnOk_abiSret2 (h : ∀ ab sret a0 a1, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1] (s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 2 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab sret a0 a1
theorem irFnOk_abiSret3 (h : ∀ ab sret a0 a1 a2, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 3 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab sret a0 a1 a2
theorem irFnOk_abiSret4 (h : ∀ ab sret a0 a1 a2 a3, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 4 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab sret a0 a1 a2 a3
theorem irFnOk_abiSret5 (h : ∀ ab sret a0 a1 a2 a3 a4, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 5 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4
theorem irFnOk_abiSret6 (h : ∀ ab sret a0 a1 a2 a3 a4 a5, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 6 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5
theorem irFnOk_abiSret7 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 7 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6
theorem irFnOk_abiSret8 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6 a7, IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOk fn callees (abiCallSpecSret 8 retCount s) :=
  irFnOk_abiSret_general fun ab sret _ hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 a7

theorem irFnOkAlloca_abiSret0 (h : ∀ ab sret, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret] (s.pre { x8 := sret } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 0 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl _ => unpackArgs0 hl ▸ h ab sret hab
theorem irFnOkAlloca_abiSret1 (h : ∀ ab sret a0, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0] (s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 1 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab sret a0 hab
theorem irFnOkAlloca_abiSret2 (h : ∀ ab sret a0 a1, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1] (s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 2 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab sret a0 a1 hab
theorem irFnOkAlloca_abiSret3 (h : ∀ ab sret a0 a1 a2, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 3 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab sret a0 a1 a2 hab
theorem irFnOkAlloca_abiSret4 (h : ∀ ab sret a0 a1 a2 a3, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 4 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 hab
theorem irFnOkAlloca_abiSret5 (h : ∀ ab sret a0 a1 a2 a3 a4, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 5 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 hab
theorem irFnOkAlloca_abiSret6 (h : ∀ ab sret a0 a1 a2 a3 a4 a5, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 6 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 hab
theorem irFnOkAlloca_abiSret7 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 7 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkAlloca_abiSret8 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6 a7, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkAlloca fn callees (abiCallSpecSret 8 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 a7 hab

private theorem irFnOkWithCtx_abiSret_general {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} {argCount : Nat}
    (h : ∀ ab (sret : BitVec 64) (rest : List Val), inv ab → rest.length = argCount →
      (∀ v ∈ rest, ∃ x : BitVec 64, v = .i64 x) →
      IRReaches fn callees ab
        (fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab fn.allocas 0)
        fn.entry (.i64 sret :: rest)
        (ctx ∗ s.pre (regsOfArgsSret (.i64 sret :: rest)) ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => abiCallPostSret s (.i64 sret :: rest) retCount rv ∗ allocasUninit ab [] 0
          | _ => abiCallPostSret s (.i64 sret :: rest) retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret argCount retCount s) := fun ab args hab => by
  cases args with
  | nil =>
    change IRReaches fn callees ab _ fn.entry [] ((ctx ∗ ⌜False⌝) ∗ allocasUninit ab fn.allocas 0) _
    exact IRReaches.conseq (Entails.of_eq (by sep_perm))
      (IRReaches.pure_left (P := ctx ∗ allocasUninit ab fn.allocas 0) False.elim)
  | cons v rest =>
    cases v with
    | i64 sret =>
      cases hp : packArgsAux { x8 := sret } 0 argCount rest with
      | none =>
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest)
          ((ctx ∗ Option.elim (packArgsAux { x8 := sret } 0 argCount rest) ⌜False⌝ s.pre) ∗ allocasUninit ab fn.allocas 0) _
        rw [hp]
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest) ((ctx ∗ ⌜False⌝) ∗ allocasUninit ab fn.allocas 0) _
        exact IRReaches.conseq (Entails.of_eq (by sep_perm))
          (IRReaches.pure_left (P := ctx ∗ allocasUninit ab fn.allocas 0) False.elim)
      | some rb =>
        obtain ⟨hl, hall⟩ := packArgsAux_eq_some hp
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest)
          ((ctx ∗ Option.elim (packArgsAux { x8 := sret } 0 argCount rest) ⌜False⌝ s.pre) ∗ allocasUninit ab fn.allocas 0) _
        rw [hp]
        change IRReaches fn callees ab _ fn.entry (.i64 sret :: rest) ((ctx ∗ s.pre rb) ∗ allocasUninit ab fn.allocas 0) _
        have hregs : rb = regsOfArgsSret (.i64 sret :: rest) := by
          rw [regsOfArgsSret_eq_packArgsAux, hl, hp]; rfl
        rw [hregs]
        exact IRReaches.conseq (Entails.of_eq (by sep_perm)) (h ab sret rest hab hl hall)
    | i32 _ | v128 _ | flags _ =>
      change IRReaches fn callees ab _ fn.entry (_ :: rest) ((ctx ∗ ⌜False⌝) ∗ allocasUninit ab fn.allocas 0) _
      exact IRReaches.conseq (Entails.of_eq (by sep_perm))
        (IRReaches.pure_left (P := ctx ∗ allocasUninit ab fn.allocas 0) False.elim)

theorem irFnOkWithCtx_abiSret0 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret] (ctx ∗ s.pre { x8 := sret } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 0 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl _ => unpackArgs0 hl ▸ h ab sret hab
theorem irFnOkWithCtx_abiSret1 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0] (ctx ∗ s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 1 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab sret a0 hab
theorem irFnOkWithCtx_abiSret2 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 2 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab sret a0 a1 hab
theorem irFnOkWithCtx_abiSret3 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 3 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab sret a0 a1 a2 hab
theorem irFnOkWithCtx_abiSret4 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 4 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 hab
theorem irFnOkWithCtx_abiSret5 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 5 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 hab
theorem irFnOkWithCtx_abiSret6 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4 a5, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 6 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 hab
theorem irFnOkWithCtx_abiSret7 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 7 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkWithCtx_abiSret8 {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6 a7, inv ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret 8 retCount s) :=
  irFnOkWithCtx_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 a7 hab

theorem irFnOkAllocaCtx_abiSret0 {ctx : SepProp} (h : ∀ ab sret, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret] (ctx ∗ s.pre { x8 := sret } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 0 retCount s) := irFnOkWithCtx_abiSret0 h
theorem irFnOkAllocaCtx_abiSret1 {ctx : SepProp} (h : ∀ ab sret a0, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0] (ctx ∗ s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 1 retCount s) := irFnOkWithCtx_abiSret1 h
theorem irFnOkAllocaCtx_abiSret2 {ctx : SepProp} (h : ∀ ab sret a0 a1, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 2 retCount s) := irFnOkWithCtx_abiSret2 h
theorem irFnOkAllocaCtx_abiSret3 {ctx : SepProp} (h : ∀ ab sret a0 a1 a2, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 3 retCount s) := irFnOkWithCtx_abiSret3 h
theorem irFnOkAllocaCtx_abiSret4 {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 4 retCount s) := irFnOkWithCtx_abiSret4 h
theorem irFnOkAllocaCtx_abiSret5 {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 5 retCount s) := irFnOkWithCtx_abiSret5 h
theorem irFnOkAllocaCtx_abiSret6 {ctx : SepProp} (h : ∀ ab sret a0 a1 a2 a3 a4 a5, AllocaBaseOk fn.allocas ab →
      IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (ctx ∗ s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret 6 retCount s) := irFnOkWithCtx_abiSret6 h
end SretEntryUnpack

theorem fnAbiBridge_of_only_sret {hints : FnHints} {entryBin : FnBlockInHint} {abiSpec : AbiSpec}
    {argCount retCount : Nat} {flavor : AbiFlavor}
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec) (hret : retCount ≤ 2 := by decide) :
    FnAbiBridge hints entryBin (abiCallSpecSret argCount retCount abiSpec) abiSpec flavor := by
  refine ⟨hstack, fun rb0 => ?_, fun rb0 rb' args retVals _ hargs hretM => ?_⟩
  · refine Entails.trans ?_ (sepExists_intro _ (readCallArgValsSret rb0 argCount))
    refine sepPure_intro (by rw [hlocs]; exact valsMatchEntryLocs_sret_self argCount rb0) ?_
    change abiSpec.pre rb0 ⊢ abiCallPreSret abiSpec argCount (readCallArgValsSret rb0 argCount)
    rw [abiCallPreSret_read, honly.pre_eq]; exact Entails.rfl
  · rw [hlocs] at hargs; rw [hrets] at hretM; rw [valsMatchEntryLocs_sret_eq hargs]
    rcases valsMatchRetLocs_eq_or_len_gt hret hretM with rfl | hgt
    · change abiCallPostSret abiSpec (readCallArgValsSret rb0 argCount) retCount (readCallRetVals rb' retCount) ⊢ abiSpec.post rb0 rb'
      rw [abiCallPostSret_read hret, honly.post_eq]; exact Entails.rfl
    · change abiCallPostSret abiSpec (readCallArgValsSret rb0 argCount) retCount retVals ⊢ abiSpec.post rb0 rb'
      rcases ret_len_gt_false hret hgt with ⟨rfl, _, _, rfl⟩ | ⟨rfl, a, _, _, rfl⟩ | ⟨rfl, a, b, _, _, rfl⟩
      · exact pure_elim False.elim
      · cases a <;> exact pure_elim False.elim
      · cases a <;> first | exact pure_elim False.elim | (cases b <;> exact pure_elim False.elim)
theorem liftFnAtom_abi_sret_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hcallAddr
theorem liftFnAtom_abi_sret_sound_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr
theorem liftFnAtom_abi_sret_sound_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hnonnull hcallAddr
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hcallAddr
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

theorem irFnOkWith_abiCallSpecSret_ctx
    {inv : (AllocaId → BitVec 64) → Prop} {ctx : SepProp} {fn : IRFn} {callees : CalleeEnv}
    {argCount retCount : Nat} {abiSpec : AbiSpec}
    (hok : IRFnOkWithCtx inv ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) :
    IRFnOkWith inv fn callees
      (abiCallSpecSret argCount retCount
        { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }) := by
  intro ab args hab
  have h := hok ab args hab
  cases hp : packArgsSret argCount args with
  | none =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsSret argCount args) ⌜False⌝ (fun rb => ctx ∗ abiSpec.pre rb) ∗ _) _
    rw [hp]; exact IRReaches.pure_left False.elim
  | some _ =>
    change IRReaches fn callees ab _ fn.entry args
      (Option.elim (packArgsSret argCount args) ⌜False⌝ (fun rb => ctx ∗ abiSpec.pre rb) ∗ _) _
    change IRReaches fn callees ab _ fn.entry args
      ((ctx ∗ Option.elim (packArgsSret argCount args) ⌜False⌝ abiSpec.pre) ∗ _) _ at h
    rw [hp] at h ⊢
    exact h
private theorem irFnOkAlloca_abiCallSpecSret_ctx
    {ctx : SepProp} {fn : IRFn} {callees : CalleeEnv} {argCount retCount : Nat} {abiSpec : AbiSpec}
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) :
    IRFnOkAlloca fn callees
      (abiCallSpecSret argCount retCount
        { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }) :=
  irFnOkWith_abiCallSpecSret_ctx hok
/-- Persistent-context variant of `liftFnAtom_abi_sret_sound_alloca` duplicating `ctx` into the
    `LowIR` precondition via `abiCallOk_conseq_ctx`. -/
theorem liftFnAtom_abi_sret_sound_alloca_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sret_sound_alloca atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      ⟨fun rb => congrArg (ctx ∗ ·) (honly.pre_eq rb), honly.post_eq⟩
      hcallees (irFnOkAlloca_abiCallSpecSret_ctx hok) hret halign hnonnull hcallAddr)
/-- Persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_ctx`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_ctx atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret halign hnonnull hcallAddr
/-- Persistent-context variant of `liftFnAtom_abi_sret_sound_alloca_bounds` duplicating `ctx` into the
    `LowIR` precondition via `abiCallOk_conseq_ctx`. -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sret_sound_alloca_bounds atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      (honly.frame_pre ctx)
      hcallees (irFnOkWith_abiCallSpecSret_ctx hok) hret hnonnull hcallAddr)
/-- Persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_bounds_ctx`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_ctx atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-! ## 6. General Mixed GPR (`x0..x8`) & FP/SIMD (`v0..v7`) Entry-Location ABI Bridge -/

/-- Whether every entry location in `locs` is either a GPR `.i64` or an FP/SIMD VReg `.v128`. -/
@[expose] def allValidEntryLocs : List (Loc × Ty) → Bool
  | [] => true
  | (.gpr _, .i64) :: rest => allValidEntryLocs rest
  | (.vreg _, .v128) :: rest => allValidEntryLocs rest
  | _ :: _ => false

/-- Boolean equality on `Loc` for decidable duplicate-free entry location checks. -/
@[expose] def locBeq : Loc → Loc → Bool
  | .gpr i, .gpr j => i == j
  | .slot i, .slot j => i == j
  | .vreg i, .vreg j => i == j
  | .stackArg i, .stackArg j => i == j
  | _, _ => false

/-- Whether `locs` consists of pairwise-distinct valid entry locations: GPR `.i64` with
    `i.toNat < 31` (excluding `xzr`) or FP/SIMD VReg `.v128` with `i.toNat ≤ 7`. -/
@[expose] def validUniqueEntryLocs : List (Loc × Ty) → Bool
  | [] => true
  | (loc, ty) :: rest =>
      let validHead := match loc, ty with
        | .gpr i, .i64 => decide (i.toNat < 31)
        | .vreg i, .v128 => decide (i.toNat ≤ 7)
        | _, _ => false
      validHead && !(rest.any fun p => locBeq loc p.1) && validUniqueEntryLocs rest

private theorem validUniqueEntryLocs_toValid_aux : ∀ (locs : List (Loc × Ty)),
    validUniqueEntryLocs locs = true → allValidEntryLocs locs = true
  | [], _ => rfl
  | (.gpr _, .i64) :: rest, h => validUniqueEntryLocs_toValid_aux rest (Bool.and_eq_true _ _ |>.mp h).2
  | (.vreg _, .v128) :: rest, h => validUniqueEntryLocs_toValid_aux rest (Bool.and_eq_true _ _ |>.mp h).2
  | (.slot _, _) :: _, h | (.stackArg _, _) :: _, h
  | (.gpr _, .i32) :: _, h | (.gpr _, .v128) :: _, h | (.gpr _, .flags) :: _, h
  | (.vreg _, .i32) :: _, h | (.vreg _, .i64) :: _, h | (.vreg _, .flags) :: _, h => by cases h

theorem validUniqueEntryLocs_toValid {locs : List (Loc × Ty)}
    (h : validUniqueEntryLocs locs = true) : allValidEntryLocs locs = true :=
  validUniqueEntryLocs_toValid_aux locs h

/-- Read concrete entry `Val`s from `rb` matching `locs` (GPR `.i64` and FP/SIMD `.v128`). -/
@[expose] def readEntryLocVals (rb : MachineRegs) : List (Loc × Ty) → List Val
  | [] => []
  | (.gpr idx, .i64) :: rest => .i64 (rb.readReg64 (.gpr idx)) :: readEntryLocVals rb rest
  | (.vreg idx, .v128) :: rest => .v128 (rb.readVReg128 idx) :: readEntryLocVals rb rest
  | _ :: rest => readEntryLocVals rb rest

/-- Pack concrete entry `Val`s into a `MachineRegs` according to `locs`. -/
@[expose] def packEntryLocVals (rb : MachineRegs) : List (Loc × Ty) → List Val → Option MachineRegs
  | [], [] => some rb
  | (.gpr idx, .i64) :: rest, .i64 v :: vrest =>
      packEntryLocVals (rb.writeReg64 (.gpr idx) v) rest vrest
  | (.vreg idx, .v128) :: rest, .v128 v :: vrest =>
      packEntryLocVals (rb.writeVReg128 idx v) rest vrest
  | _, _ => none

@[expose] def regsOfEntryLocVals (locs : List (Loc × Ty)) (args : List Val) : MachineRegs :=
  (packEntryLocVals {} locs args).getD {}

@[expose] def abiCallPreLocs (s : AbiSpec) (locs : List (Loc × Ty)) (args : List Val) : SepProp :=
  Option.elim (packEntryLocVals {} locs args) ⌜False⌝ s.pre

@[expose] def abiCallPostLocs (s : AbiSpec) (locs : List (Loc × Ty)) (args : List Val) :
    Nat → List Val → SepProp
  | 0, [] => s.post (regsOfEntryLocVals locs args) {}
  | 1, [.i64 r0] => s.post (regsOfEntryLocVals locs args) { x0 := r0 }
  | 2, [.i64 r0, .i64 r1] => s.post (regsOfEntryLocVals locs args) { x0 := r0, x1 := r1 }
  | _, _ => ⌜False⌝

/-- Lift a `AtomSep.AbiSpec` with arbitrary GPR (`x0..x8`) and FP/SIMD (`v0..v7`) entry locations
    into `IRCallSpec`. -/
@[expose] def abiCallSpecLocs (locs : List (Loc × Ty)) (retCount : Nat) (s : AbiSpec) : IRCallSpec :=
  { pre := abiCallPreLocs s locs, post := fun args rv => abiCallPostLocs s locs args retCount rv }

private theorem valsMatchEntryLocs_read_self_aux (rb : MachineRegs) :
    ∀ (locs : List (Loc × Ty)), allValidEntryLocs locs = true →
      valsMatchEntryLocs rb locs (readEntryLocVals rb locs)
  | [], _ => trivial
  | (.gpr _, .i64) :: rest, h => ⟨rfl, valsMatchEntryLocs_read_self_aux rb rest h⟩
  | (.vreg _, .v128) :: rest, h => ⟨rfl, valsMatchEntryLocs_read_self_aux rb rest h⟩
  | (.slot _, _) :: _, h | (.stackArg _, _) :: _, h
  | (.gpr _, .i32) :: _, h | (.gpr _, .v128) :: _, h | (.gpr _, .flags) :: _, h
  | (.vreg _, .i32) :: _, h | (.vreg _, .i64) :: _, h | (.vreg _, .flags) :: _, h => by cases h

theorem valsMatchEntryLocs_read_self {locs : List (Loc × Ty)} (hvalid : allValidEntryLocs locs = true)
    (rb : MachineRegs) :
    valsMatchEntryLocs rb locs (readEntryLocVals rb locs) :=
  valsMatchEntryLocs_read_self_aux rb locs hvalid

theorem valsMatchEntryLocs_read_eq {rb : MachineRegs} :
    ∀ {locs : List (Loc × Ty)} {args : List Val},
      valsMatchEntryLocs rb locs args → args = readEntryLocVals rb locs
  | [], [], _ => rfl
  | (.gpr _, .i64) :: rest, .i64 _ :: vrest, ⟨hv, hr⟩ => by
      rw [← hv, valsMatchEntryLocs_read_eq hr]; rfl
  | (.vreg _, .v128) :: rest, .v128 _ :: vrest, ⟨hv, hr⟩ => by
      rw [← hv, valsMatchEntryLocs_read_eq hr]; rfl
  | [], _ :: _, h => False.elim h
  | (.slot _, _) :: _, _, h => False.elim h
  | (.stackArg _, _) :: _, _, h => False.elim h
  | (.gpr _, .i32) :: _, _, h | (.gpr _, .v128) :: _, _, h | (.gpr _, .flags) :: _, _, h => False.elim h
  | (.gpr _, .i64) :: _, [], h | (.gpr _, .i64) :: _, .i32 _ :: _, h
  | (.gpr _, .i64) :: _, .v128 _ :: _, h | (.gpr _, .i64) :: _, .flags _ :: _, h => False.elim h
  | (.vreg _, .i32) :: _, _, h | (.vreg _, .i64) :: _, _, h | (.vreg _, .flags) :: _, _, h => False.elim h
  | (.vreg _, .v128) :: _, [], h | (.vreg _, .v128) :: _, .i32 _ :: _, h
  | (.vreg _, .v128) :: _, .i64 _ :: _, h | (.vreg _, .v128) :: _, .flags _ :: _, h => False.elim h

private theorem packEntryLocVals_read_aux (rb0 : MachineRegs) :
    ∀ (locs : List (Loc × Ty)), allValidEntryLocs locs = true →
      ∀ rb : MachineRegs, ∃ out, packEntryLocVals rb locs (readEntryLocVals rb0 locs) = some out
  | [], _, rb => ⟨rb, rfl⟩
  | (.gpr _, .i64) :: rest, h, _ => packEntryLocVals_read_aux rb0 rest h _
  | (.vreg _, .v128) :: rest, h, _ => packEntryLocVals_read_aux rb0 rest h _
  | (.slot _, _) :: _, h, _ | (.stackArg _, _) :: _, h, _
  | (.gpr _, .i32) :: _, h, _ | (.gpr _, .v128) :: _, h, _ | (.gpr _, .flags) :: _, h, _
  | (.vreg _, .i32) :: _, h, _ | (.vreg _, .i64) :: _, h, _ | (.vreg _, .flags) :: _, h, _ => by cases h

private theorem packEntryLocVals_read {locs : List (Loc × Ty)} (hvalid : allValidEntryLocs locs = true)
    (rb0 : MachineRegs) :
    ∀ rb : MachineRegs, ∃ out, packEntryLocVals rb locs (readEntryLocVals rb0 locs) = some out :=
  packEntryLocVals_read_aux rb0 locs hvalid

private theorem simdRegs_ofVRegFile_toVRegFile (sr : SimdRegs) :
    SimdRegs.ofVRegFile sr.toVRegFile = sr := by
  cases sr; rfl

private theorem simdRegs_read_write_ne (sr : SimdRegs) {i j : BitVec 5} (hne : j ≠ i)
    (v : BitVec 128) :
    (sr.write j v).read i = sr.read i := by
  have h1 : sr.write j v = SimdRegs.ofVRegFile (sr.toVRegFile.write j v) := by
    rw [SimdRegs.ofVRegFile_write, simdRegs_ofVRegFile_toVRegFile]
  rw [h1, SimdRegs.read_ofVRegFile]
  simp only [VRegFile.read, VRegFile.write, SimdRegs.toVRegFile]
  exact ite_eq_right (Ne.symm hne)

private theorem readReg64_writeVReg128 (rb : MachineRegs) (j i : BitVec 5) (v : BitVec 128) :
    (rb.writeVReg128 j v).readReg64 (.gpr i) = rb.readReg64 (.gpr i) := by
  cases i using fin32_elim <;> rfl

private theorem readVReg128_writeReg64 (rb : MachineRegs) (j i : BitVec 5) (v : BitVec 64) :
    (rb.writeReg64 (.gpr j) v).readVReg128 i = rb.readVReg128 i := by
  cases j using fin32_elim <;> rfl

private theorem packEntryLocVals_preserves_gpr :
    ∀ {locs : List (Loc × Ty)} {rb0 rb : MachineRegs} {args : List Val} {i : BitVec 5},
      (locs.any fun p => locBeq (.gpr i) p.1) = false →
      packEntryLocVals rb0 locs args = some rb →
      rb.readReg64 (.gpr i) = rb0.readReg64 (.gpr i)
  | [], _, _, [], _, _, hp => Option.some.inj hp ▸ rfl
  | [], _, _, _ :: _, _, _, hp => by cases hp
  | (.gpr j, .i64) :: _, rb0, _, .i64 v :: _, i, hnot, hp => by
      have ⟨hne, hrest⟩ := Bool.or_eq_false_iff.mp hnot
      rw [packEntryLocVals_preserves_gpr hrest hp]
      exact readGpr_writeGpr_ne rb0 j i v (Ne.symm (beq_eq_false_iff_ne.mp hne))
  | (.vreg _, .v128) :: rest, _, _, .v128 _ :: _, _, hnot, hp => by
      rw [packEntryLocVals_preserves_gpr (locs := rest) hnot hp, readReg64_writeVReg128]
  | (.slot _, _) :: _, _, _, _, _, _, hp
  | (.stackArg _, _) :: _, _, _, _, _, _, hp
  | (.gpr _, .i32) :: _, _, _, _, _, _, hp | (.gpr _, .v128) :: _, _, _, _, _, _, hp
  | (.gpr _, .flags) :: _, _, _, _, _, _, hp
  | (.gpr _, .i64) :: _, _, _, [], _, _, hp | (.gpr _, .i64) :: _, _, _, .i32 _ :: _, _, _, hp
  | (.gpr _, .i64) :: _, _, _, .v128 _ :: _, _, _, hp | (.gpr _, .i64) :: _, _, _, .flags _ :: _, _, _, hp
  | (.vreg _, .i32) :: _, _, _, _, _, _, hp | (.vreg _, .i64) :: _, _, _, _, _, _, hp
  | (.vreg _, .flags) :: _, _, _, _, _, _, hp
  | (.vreg _, .v128) :: _, _, _, [], _, _, hp | (.vreg _, .v128) :: _, _, _, .i32 _ :: _, _, _, hp
  | (.vreg _, .v128) :: _, _, _, .i64 _ :: _, _, _, hp | (.vreg _, .v128) :: _, _, _, .flags _ :: _, _, _, hp => by
      cases hp

private theorem packEntryLocVals_preserves_vreg :
    ∀ {locs : List (Loc × Ty)} {rb0 rb : MachineRegs} {args : List Val} {i : BitVec 5},
      (locs.any fun p => locBeq (.vreg i) p.1) = false →
      packEntryLocVals rb0 locs args = some rb →
      rb.readVReg128 i = rb0.readVReg128 i
  | [], _, _, [], _, _, hp => Option.some.inj hp ▸ rfl
  | [], _, _, _ :: _, _, _, hp => by cases hp
  | (.gpr _, .i64) :: rest, _, _, .i64 _ :: _, _, hnot, hp => by
      rw [packEntryLocVals_preserves_vreg (locs := rest) hnot hp, readVReg128_writeReg64]
  | (.vreg _, .v128) :: _, rb0, _, .v128 v :: _, _, hnot, hp => by
      have ⟨hne, hrest⟩ := Bool.or_eq_false_iff.mp hnot
      rw [packEntryLocVals_preserves_vreg hrest hp]
      exact simdRegs_read_write_ne rb0.simd (Ne.symm (beq_eq_false_iff_ne.mp hne)) v
  | (.slot _, _) :: _, _, _, _, _, _, hp
  | (.stackArg _, _) :: _, _, _, _, _, _, hp
  | (.gpr _, .i32) :: _, _, _, _, _, _, hp | (.gpr _, .v128) :: _, _, _, _, _, _, hp
  | (.gpr _, .flags) :: _, _, _, _, _, _, hp
  | (.gpr _, .i64) :: _, _, _, [], _, _, hp | (.gpr _, .i64) :: _, _, _, .i32 _ :: _, _, _, hp
  | (.gpr _, .i64) :: _, _, _, .v128 _ :: _, _, _, hp | (.gpr _, .i64) :: _, _, _, .flags _ :: _, _, _, hp
  | (.vreg _, .i32) :: _, _, _, _, _, _, hp | (.vreg _, .i64) :: _, _, _, _, _, _, hp
  | (.vreg _, .flags) :: _, _, _, _, _, _, hp
  | (.vreg _, .v128) :: _, _, _, [], _, _, hp | (.vreg _, .v128) :: _, _, _, .i32 _ :: _, _, _, hp
  | (.vreg _, .v128) :: _, _, _, .i64 _ :: _, _, _, hp | (.vreg _, .v128) :: _, _, _, .flags _ :: _, _, _, hp => by
      cases hp

/-- Inverse law for `packEntryLocVals`: packing `args` into pairwise-distinct valid entry locations
    recovers `args` when read back via `readEntryLocVals`. -/
theorem packEntryLocVals_readEntryLocVals_inv :
    ∀ {locs : List (Loc × Ty)} {rb0 rb : MachineRegs} {args : List Val},
      validUniqueEntryLocs locs = true →
      packEntryLocVals rb0 locs args = some rb →
      args = readEntryLocVals rb locs
  | [], _, _, [], _, _ => rfl
  | [], _, _, _ :: _, _, hp => by cases hp
  | (.gpr i, .i64) :: _, rb0, rb, .i64 v :: _, hvalid, hp => by
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hvalid
      have ⟨hlt, hnot⟩ := Bool.and_eq_true _ _ |>.mp h1
      have hrest := packEntryLocVals_readEntryLocVals_inv h2 hp
      have hread : rb.readReg64 (.gpr i) = v := by
        rw [packEntryLocVals_preserves_gpr (Bool.not_eq_true' _ |>.mp hnot) hp]
        exact readGpr_writeGpr_same rb0 i v (of_decide_eq_true hlt)
      change Val.i64 v :: _ = Val.i64 (rb.readReg64 (.gpr i)) :: _
      rw [hread, ← hrest]
  | (.vreg i, .v128) :: _, rb0, rb, .v128 v :: _, hvalid, hp => by
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hvalid
      have ⟨_, hnot⟩ := Bool.and_eq_true _ _ |>.mp h1
      have hrest := packEntryLocVals_readEntryLocVals_inv h2 hp
      have hread : rb.readVReg128 i = v := by
        rw [packEntryLocVals_preserves_vreg (Bool.not_eq_true' _ |>.mp hnot) hp]
        exact SimdRegs.read_write_self rb0.simd i v
      change Val.v128 v :: _ = Val.v128 (rb.readVReg128 i) :: _
      rw [hread, ← hrest]
  | (.slot _, _) :: _, _, _, _, hvalid, _
  | (.stackArg _, _) :: _, _, _, _, hvalid, _
  | (.gpr _, .i32) :: _, _, _, _, hvalid, _ | (.gpr _, .v128) :: _, _, _, _, hvalid, _
  | (.gpr _, .flags) :: _, _, _, _, hvalid, _
  | (.vreg _, .i32) :: _, _, _, _, hvalid, _ | (.vreg _, .i64) :: _, _, _, _, hvalid, _
  | (.vreg _, .flags) :: _, _, _, _, hvalid, _ => by cases hvalid
  | (.gpr _, .i64) :: _, _, _, [], _, hp | (.gpr _, .i64) :: _, _, _, .i32 _ :: _, _, hp
  | (.gpr _, .i64) :: _, _, _, .v128 _ :: _, _, hp | (.gpr _, .i64) :: _, _, _, .flags _ :: _, _, hp
  | (.vreg _, .v128) :: _, _, _, [], _, hp | (.vreg _, .v128) :: _, _, _, .i32 _ :: _, _, hp
  | (.vreg _, .v128) :: _, _, _, .i64 _ :: _, _, hp | (.vreg _, .v128) :: _, _, _, .flags _ :: _, _, hp => by
      cases hp

private theorem abiCallPreLocs_read {locs : List (Loc × Ty)} (hvalid : allValidEntryLocs locs = true)
    (s : AbiSpec) (rb : MachineRegs) :
    abiCallPreLocs s locs (readEntryLocVals rb locs) = s.pre (regsOfEntryLocVals locs (readEntryLocVals rb locs)) := by
  obtain ⟨out, hout⟩ := packEntryLocVals_read hvalid rb {}
  rw [abiCallPreLocs, regsOfEntryLocVals, hout]; rfl

private theorem abiCallPostLocs_read {r : Nat} (hr : r ≤ 2) (s : AbiSpec) (locs : List (Loc × Ty))
    (args : List Val) (rb' : MachineRegs) :
    abiCallPostLocs s locs args r (readCallRetVals rb' r) =
      s.post (regsOfEntryLocVals locs args) (regsOfRets (readCallRetVals rb' r)) := by
  match r with | 0 | 1 | 2 => rfl | _ + 3 => omega

/-- Witness that `s` inspects only the entry locations `locs` (including FP/SIMD `v0..v7`) and
    `x0..x(retCount-1)`. -/
structure OnlyEntryLocsRets (locs : List (Loc × Ty)) (retCount : Nat) (s : AbiSpec) : Prop where
  pre_eq : ∀ rb : MachineRegs, s.pre (regsOfEntryLocVals locs (readEntryLocVals rb locs)) = s.pre rb := by
    intro _; rfl
  post_eq : ∀ rb rb' : MachineRegs,
    s.post (regsOfEntryLocVals locs (readEntryLocVals rb locs)) (regsOfRets (readCallRetVals rb' retCount)) =
      s.post rb rb' := by intro _ _; rfl

theorem fnAbiBridge_of_only_locs {hints : FnHints} {entryBin : FnBlockInHint} {abiSpec : AbiSpec}
    {locs : List (Loc × Ty)} {retCount : Nat} {flavor : AbiFlavor}
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec) (hret : retCount ≤ 2 := by decide) :
    FnAbiBridge hints entryBin (abiCallSpecLocs locs retCount abiSpec) abiSpec flavor := by
  refine ⟨hstack, fun rb0 => ?_, fun rb0 rb' args retVals _ hargs hretM => ?_⟩
  · refine Entails.trans ?_ (sepExists_intro _ (readEntryLocVals rb0 locs))
    refine sepPure_intro (by rw [hlocs]; exact valsMatchEntryLocs_read_self hvalid rb0) ?_
    change abiSpec.pre rb0 ⊢ abiCallPreLocs abiSpec locs (readEntryLocVals rb0 locs)
    rw [abiCallPreLocs_read hvalid, honly.pre_eq]; exact Entails.rfl
  · rw [hlocs] at hargs; rw [hrets] at hretM
    rw [valsMatchEntryLocs_read_eq hargs]
    rcases valsMatchRetLocs_eq_or_len_gt hret hretM with rfl | hgt
    · change abiCallPostLocs abiSpec locs (readEntryLocVals rb0 locs) retCount (readCallRetVals rb' retCount) ⊢
        abiSpec.post rb0 rb'
      rw [abiCallPostLocs_read hret, honly.post_eq]; exact Entails.rfl
    · change abiCallPostLocs abiSpec locs (readEntryLocVals rb0 locs) retCount retVals ⊢ abiSpec.post rb0 rb'
      rcases ret_len_gt_false hret hgt with ⟨rfl, _, _, rfl⟩ | ⟨rfl, a, _, _, rfl⟩ | ⟨rfl, a, b, _, _, rfl⟩
      · exact pure_elim False.elim
      · cases a <;> exact pure_elim False.elim
      · cases a <;> first | exact pure_elim False.elim | (cases b <;> exact pure_elim False.elim)

theorem liftFnAtom_abi_locs_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound atom m hints fn callees (abiCallSpecLocs locs retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_locs hlocs hvalid hrets hstack honly hret) hok hcallAddr

theorem liftFnAtom_abi_locs_sound_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca atom m hints fn callees (abiCallSpecLocs locs retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_locs hlocs hvalid hrets hstack honly hret) hok halign hnonnull hcallAddr

theorem liftFnAtom_abi_locs_sound_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds atom m hints fn callees (abiCallSpecLocs locs retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_locs hlocs hvalid hrets hstack honly hret) hok hnonnull hcallAddr

theorem liftFnAtom_abi_locs_sound_withMaxCalleeStack
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_locs_sound atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec locs retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hvalid hrets hstack honly hcallees hok hret hcallAddr

theorem liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_locs_sound_alloca atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec locs retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hvalid hrets hstack honly hcallees hok hret halign hnonnull hcallAddr

theorem liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca_bounds
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecLocs locs retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_locs_sound_alloca_bounds atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec locs retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hvalid hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-! ## 7. `abiCallPreLocs` / `abiCallPostLocs` Unfolding & Projection Lemmas -/

theorem packEntryLocVals_nil (rb : MachineRegs) : packEntryLocVals rb [] [] = some rb := rfl
theorem packEntryLocVals_cons_gpr (rb : MachineRegs) (idx : BitVec 5) (rest : List (Loc × Ty))
    (v : BitVec 64) (vrest : List Val) :
    packEntryLocVals rb ((.gpr idx, .i64) :: rest) (.i64 v :: vrest) =
      packEntryLocVals (rb.writeReg64 (.gpr idx) v) rest vrest := rfl
theorem packEntryLocVals_cons_vreg (rb : MachineRegs) (idx : BitVec 5) (rest : List (Loc × Ty))
    (v : BitVec 128) (vrest : List Val) :
    packEntryLocVals rb ((.vreg idx, .v128) :: rest) (.v128 v :: vrest) =
      packEntryLocVals (rb.writeVReg128 idx v) rest vrest := rfl

private theorem packEntryLocVals_range_aux :
    ∀ (n i : Nat) (rb : MachineRegs) (args : List Val),
      packEntryLocVals rb ((List.range n).map fun k => (.gpr (BitVec.ofNat 5 (i + k)), .i64)) args =
        packArgsAux rb i n args
  | 0, _, _, [] => rfl
  | 0, _, _, _ :: _ => rfl
  | _ + 1, _, _, [] => by rw [List.range_succ_eq_map, List.map_cons]; rfl
  | n + 1, i, rb, .i64 v :: rest => by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      have hmap : ((fun k => (Loc.gpr (BitVec.ofNat 5 (i + k)), Ty.i64)) ∘ Nat.succ) =
          (fun k => (Loc.gpr (BitVec.ofNat 5 (i + 1 + k)), Ty.i64)) := by
        funext k; dsimp only [Function.comp_def]; rw [Nat.add_assoc, Nat.add_comm 1 k]
      rw [hmap, Nat.add_zero]
      exact packEntryLocVals_range_aux n (i + 1) (rb.writeReg64 (.gpr (BitVec.ofNat 5 i)) v) rest
  | _ + 1, _, _, .i32 _ :: _ => by rw [List.range_succ_eq_map, List.map_cons]; rfl
  | _ + 1, _, _, .v128 _ :: _ => by rw [List.range_succ_eq_map, List.map_cons]; rfl
  | _ + 1, _, _, .flags _ :: _ => by rw [List.range_succ_eq_map, List.map_cons]; rfl

theorem packEntryLocVals_abiEntryLocs (rb : MachineRegs) (n : Nat) (args : List Val) :
    packEntryLocVals rb (abiEntryLocs n) args = packArgsAux rb 0 n args := by
  simpa [abiEntryLocs] using packEntryLocVals_range_aux n 0 rb args

theorem packEntryLocVals_sret (n : Nat) (args : List Val) :
    packEntryLocVals {} (abiEntryLocsSret n) args = packArgsSret n args := by
  cases args with
  | nil => rfl
  | cons v rest =>
    cases v with
    | i64 sret =>
      dsimp only [abiEntryLocsSret, packEntryLocVals, packArgsSret]
      exact packEntryLocVals_abiEntryLocs { x8 := sret } n rest
    | i32 _ | v128 _ | flags _ => rfl

theorem regsOfEntryLocVals_nil : regsOfEntryLocVals [] [] = {} := rfl
theorem regsOfEntryLocVals_of_pack {locs : List (Loc × Ty)} {args : List Val} {rb : MachineRegs}
    (hp : packEntryLocVals {} locs args = some rb) :
    regsOfEntryLocVals locs args = rb := by
  rw [regsOfEntryLocVals, hp]; rfl
theorem regsOfEntryLocVals_abiEntryLocs {n : Nat} {args : List Val} (hlen : args.length = n) :
    regsOfEntryLocVals (abiEntryLocs n) args = regsOfArgs args := by
  rw [regsOfArgs_eq_packArgsAux]
  simp only [regsOfEntryLocVals, packEntryLocVals_abiEntryLocs, hlen]
theorem regsOfEntryLocVals_sret {n : Nat} {args : List Val} (hlen : args.length = n + 1) :
    regsOfEntryLocVals (abiEntryLocsSret n) args = regsOfArgsSret args := by
  cases args with
  | nil => cases hlen
  | cons v rest =>
    have hrlen : rest.length = n := Nat.succ.inj hlen
    cases v with
    | i64 sret =>
      rw [regsOfArgsSret_eq_packArgsAux, regsOfEntryLocVals, packEntryLocVals_sret, packArgsSret, hrlen]
    | i32 _ | v128 _ | flags _ =>
      rw [regsOfEntryLocVals, packEntryLocVals_sret]; rfl

theorem abiCallPreLocs_nil (s : AbiSpec) : abiCallPreLocs s [] [] = s.pre {} := rfl
theorem abiCallPreLocs_cons (s : AbiSpec) (loc : Loc) (ty : Ty) (rest : List (Loc × Ty))
    (v : Val) (vrest : List Val) :
    abiCallPreLocs s ((loc, ty) :: rest) (v :: vrest) =
      Option.elim (packEntryLocVals {} ((loc, ty) :: rest) (v :: vrest)) ⌜False⌝ s.pre := rfl
theorem abiCallPreLocs_cons_gpr (s : AbiSpec) (idx : BitVec 5) (rest : List (Loc × Ty))
    (v : BitVec 64) (vrest : List Val) :
    abiCallPreLocs s ((.gpr idx, .i64) :: rest) (.i64 v :: vrest) =
      Option.elim (packEntryLocVals (({} : MachineRegs).writeReg64 (.gpr idx) v) rest vrest) ⌜False⌝ s.pre := rfl
theorem abiCallPreLocs_cons_vreg (s : AbiSpec) (idx : BitVec 5) (rest : List (Loc × Ty))
    (v : BitVec 128) (vrest : List Val) :
    abiCallPreLocs s ((.vreg idx, .v128) :: rest) (.v128 v :: vrest) =
      Option.elim (packEntryLocVals (({} : MachineRegs).writeVReg128 idx v) rest vrest) ⌜False⌝ s.pre := rfl
theorem abiCallPreLocs_of_pack {s : AbiSpec} {locs : List (Loc × Ty)} {args : List Val} {rb : MachineRegs}
    (hp : packEntryLocVals {} locs args = some rb) :
    abiCallPreLocs s locs args = s.pre rb := by
  rw [abiCallPreLocs, hp]; rfl
theorem abiCallPreLocs_abiEntryLocs (s : AbiSpec) (n : Nat) (args : List Val) :
    abiCallPreLocs s (abiEntryLocs n) args = abiCallPre s n args := by
  simp only [abiCallPreLocs, abiCallPre, packEntryLocVals_abiEntryLocs]
theorem abiCallPreLocs_sret (s : AbiSpec) (n : Nat) (args : List Val) :
    abiCallPreLocs s (abiEntryLocsSret n) args = abiCallPreSret s n args := by
  simp only [abiCallPreLocs, abiCallPreSret, packEntryLocVals_sret]

@[simp] theorem abiCallPostLocs_0 (s : AbiSpec) (locs : List (Loc × Ty)) (args : List Val) :
    abiCallPostLocs s locs args 0 [] = s.post (regsOfEntryLocVals locs args) {} := rfl
@[simp] theorem abiCallPostLocs_1 (s : AbiSpec) (locs : List (Loc × Ty)) (args : List Val) (r0 : BitVec 64) :
    abiCallPostLocs s locs args 1 [.i64 r0] = s.post (regsOfEntryLocVals locs args) { x0 := r0 } := rfl
@[simp] theorem abiCallPostLocs_2 (s : AbiSpec) (locs : List (Loc × Ty)) (args : List Val) (r0 r1 : BitVec 64) :
    abiCallPostLocs s locs args 2 [.i64 r0, .i64 r1] = s.post (regsOfEntryLocVals locs args) { x0 := r0, x1 := r1 } := rfl
theorem abiCallPostLocs_nil (s : AbiSpec) (r : Nat) (rv : List Val) :
    abiCallPostLocs s [] [] r rv = abiCallPost s [] r rv := by
  cases r with
  | zero => cases rv <;> rfl
  | succ r1 =>
    cases r1 with
    | zero =>
      cases rv with
      | nil => rfl
      | cons v rest => cases v <;> cases rest <;> rfl
    | succ r2 =>
      cases r2 with
      | zero =>
        cases rv with
        | nil => rfl
        | cons v1 r1 =>
          cases v1 <;> cases r1 with
          | nil => rfl
          | cons v2 r2 => cases v2 <;> cases r2 <;> rfl
      | succ _ => rfl
theorem abiCallPostLocs_cons (s : AbiSpec) (loc : Loc) (ty : Ty) (rest : List (Loc × Ty))
    (v : Val) (vrest : List Val) (r : Nat) (rv : List Val) :
    abiCallPostLocs s ((loc, ty) :: rest) (v :: vrest) r rv =
      match r, rv with
      | 0, [] => s.post (regsOfEntryLocVals ((loc, ty) :: rest) (v :: vrest)) {}
      | 1, [.i64 r0] => s.post (regsOfEntryLocVals ((loc, ty) :: rest) (v :: vrest)) { x0 := r0 }
      | 2, [.i64 r0, .i64 r1] => s.post (regsOfEntryLocVals ((loc, ty) :: rest) (v :: vrest)) { x0 := r0, x1 := r1 }
      | _, _ => ⌜False⌝ := by
  cases r <;> rfl
theorem abiCallPostLocs_abiEntryLocs (s : AbiSpec) {n : Nat} (r : Nat) {args : List Val} (rv : List Val)
    (hlen : args.length = n) :
    abiCallPostLocs s (abiEntryLocs n) args r rv = abiCallPost s args r rv := by
  unfold abiCallPostLocs abiCallPost; rw [regsOfEntryLocVals_abiEntryLocs hlen]
theorem abiCallPostLocs_sret (s : AbiSpec) {n : Nat} (r : Nat) {args : List Val} (rv : List Val)
    (hlen : args.length = n + 1) :
    abiCallPostLocs s (abiEntryLocsSret n) args r rv = abiCallPostSret s args r rv := by
  unfold abiCallPostLocs abiCallPostSret; rw [regsOfEntryLocVals_sret hlen]

/-! ## Exact Mod-16 Per-Alloca `AbiBridge` Soundness & Polymorphic `IRFnOkWith` Intro Rules -/

section Mod16AndPolyIntro

variable {fn : IRFn} {callees : CalleeEnv} {retCount : Nat} {s : AbiSpec}
  {inv : (AllocaId → BitVec 64) → Prop}

theorem irFnOkWith_abi0 (h : ∀ ab, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [] (s.pre {} ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 0 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl _ => unpackArgs0 hl ▸ h ab hab
theorem irFnOkWith_abi1 (h : ∀ ab a0, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0] (s.pre { x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 1 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab a0 hab
theorem irFnOkWith_abi2 (h : ∀ ab a0 a1, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1] (s.pre { x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 2 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab a0 a1 hab
theorem irFnOkWith_abi3 (h : ∀ ab a0 a1 a2, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2] (s.pre { x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 3 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab a0 a1 a2 hab
theorem irFnOkWith_abi4 (h : ∀ ab a0 a1 a2 a3, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 4 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab a0 a1 a2 a3 hab
theorem irFnOkWith_abi5 (h : ∀ ab a0 a1 a2 a3 a4, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 5 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 hab
theorem irFnOkWith_abi6 (h : ∀ ab a0 a1 a2 a3 a4 a5, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 6 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 hab
theorem irFnOkWith_abi7 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 7 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkWith_abi8 (h : ∀ ab a0 a1 a2 a3 a4 a5 a6 a7, inv ab → IRReaches fn callees ab (fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPost s [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpec 8 retCount s) :=
  irFnOkWith_abi_general fun ab _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab a0 a1 a2 a3 a4 a5 a6 a7 hab

theorem irFnOkWith_abiSret0 (h : ∀ ab sret, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret] (s.pre { x8 := sret } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 0 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl _ => unpackArgs0 hl ▸ h ab sret hab
theorem irFnOkWith_abiSret1 (h : ∀ ab sret a0, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0] (s.pre { x8 := sret, x0 := a0 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 1 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, h0⟩ := unpackArgs1 hl ha; h0 ▸ h ab sret a0 hab
theorem irFnOkWith_abiSret2 (h : ∀ ab sret a0 a1, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1] (s.pre { x8 := sret, x0 := a0, x1 := a1 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 2 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, h0⟩ := unpackArgs2 hl ha; h0 ▸ h ab sret a0 a1 hab
theorem irFnOkWith_abiSret3 (h : ∀ ab sret a0 a1 a2, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 3 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, h0⟩ := unpackArgs3 hl ha; h0 ▸ h ab sret a0 a1 a2 hab
theorem irFnOkWith_abiSret4 (h : ∀ ab sret a0 a1 a2 a3, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 4 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, h0⟩ := unpackArgs4 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 hab
theorem irFnOkWith_abiSret5 (h : ∀ ab sret a0 a1 a2 a3 a4, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 5 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, h0⟩ := unpackArgs5 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 hab
theorem irFnOkWith_abiSret6 (h : ∀ ab sret a0 a1 a2 a3 a4 a5, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 6 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, h0⟩ := unpackArgs6 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 hab
theorem irFnOkWith_abiSret7 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 7 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, h0⟩ := unpackArgs7 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 hab
theorem irFnOkWith_abiSret8 (h : ∀ ab sret a0 a1 a2 a3 a4 a5 a6 a7, inv ab → IRReaches fn callees ab (fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab fn.allocas 0)
      fn.entry [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] (s.pre { x8 := sret, x0 := a0, x1 := a1, x2 := a2, x3 := a3, x4 := a4, x5 := a5, x6 := a6, x7 := a7 } ∗ allocasUninit ab fn.allocas 0)
      (tailPost := match fn.allocas with | [] => fun rv => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount rv ∗ allocasUninit ab [] 0 | _ => abiCallPostSret s [.i64 sret, .i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5, .i64 a6, .i64 a7] retCount)) :
    IRFnOkWith inv fn callees (abiCallSpecSret 8 retCount s) :=
  irFnOkWith_abiSret_general fun ab sret _ hab hl ha => let ⟨a0, a1, a2, a3, a4, a5, a6, a7, h0⟩ := unpackArgs8 hl ha; h0 ▸ h ab sret a0 a1 a2 a3 a4 a5 a6 a7 hab

end Mod16AndPolyIntro

/-- Exact mod-16 per-alloca `AbiBridge` soundness (`AllocaBaseBoundsMod16Ok`). -/
theorem liftFnAtom_abi_sound_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide) (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_mod16 atom m hints fn callees (abiCallSpec argCount retCount abiSpec)
    abiSpec entryBin hctx hdec hall64 hentryBin hcallees
    (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Symbolic `maxCalleeStack`-overriding exact mod-16 per-alloca `AbiBridge` soundness. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount mcs : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_mod16 atom m
    { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx
    (checkFnDecompiled_withMaxCalleeStack mcs hdec) (allBlockIn64_withMaxCalleeStack mcs hall64)
    hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Exact mod-16 per-alloca `x8`-`sret` `AbiBridge` soundness (`AllocaBaseBoundsMod16Ok`). -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide) (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_mod16 atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec)
    abiSpec entryBin hctx hdec hall64 hentryBin hcallees
    (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Symbolic `maxCalleeStack`-overriding exact mod-16 per-alloca `x8`-`sret` `AbiBridge` soundness. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount mcs : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_mod16 atom m
    { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx
    (checkFnDecompiled_withMaxCalleeStack mcs hdec) (allBlockIn64_withMaxCalleeStack mcs hall64)
    hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Exact mod-16 per-alloca general entry-location `AbiBridge` soundness (`AllocaBaseBoundsMod16Ok`). -/
theorem liftFnAtom_abi_locs_sound_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpecLocs locs retCount abiSpec))
    (hret : retCount ≤ 2 := by decide) (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_mod16 atom m hints fn callees (abiCallSpecLocs locs retCount abiSpec)
    abiSpec entryBin hctx hdec hall64 hentryBin hcallees
    (fnAbiBridge_of_only_locs hlocs hvalid hrets hstack honly hret) hok hnonnull hcallAddr

/-- Symbolic `maxCalleeStack`-overriding exact mod-16 per-alloca general entry-location `AbiBridge` soundness. -/
theorem liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca_bounds_mod16
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec) (locs : List (Loc × Ty)) (retCount : Nat) {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs) (hvalid : allValidEntryLocs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyEntryLocsRets locs retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees (abiCallSpecLocs locs retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_locs_sound_alloca_bounds_mod16 atom m
    { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec locs retCount hctx
    (checkFnDecompiled_withMaxCalleeStack mcs hdec) (allBlockIn64_withMaxCalleeStack mcs hall64)
    hentryBin hlocs hvalid hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-! ## 8. Incoming Caller Stack Arguments ABI Bridge (`>8` GPRs / `Loc.stackArg`) -/

/-- Standard AAPCS64 entry location list for `regCount` GPR arguments (`x0..x{regCount-1}`)
    followed by `stackCount` 8-byte caller stack argument slots (`[sp + 0 .. sp + 8*stackCount)`). -/
@[expose] def abiEntryLocsStack (regCount stackCount : Nat) : List (Loc × Ty) :=
  abiEntryLocs regCount ++ (List.range stackCount).map fun i => (.stackArg i, .i64)

/-- Whether every entry location in `locs` is a GPR `.i64`, an FP/SIMD VReg `.v128`, or an
    incoming caller stack argument `.stackArg sidx` `.i64` with `sidx < numStackArgs`. -/
@[expose] def allValidEntryLocsStack (numStackArgs : Nat) : List (Loc × Ty) → Bool
  | [] => true
  | (.gpr _, .i64) :: rest => allValidEntryLocsStack numStackArgs rest
  | (.vreg _, .v128) :: rest => allValidEntryLocsStack numStackArgs rest
  | (.stackArg sidx, .i64) :: rest =>
      decide (sidx < numStackArgs) && allValidEntryLocsStack numStackArgs rest
  | _ :: _ => false

/-- Read concrete entry `Val`s from `(rb, stackVals)` matching `locs`. -/
@[expose] def readEntryLocValsStack (rb : MachineRegs) (stackVals : List (BitVec 64)) :
    List (Loc × Ty) → List Val
  | [] => []
  | (.gpr idx, .i64) :: rest => .i64 (rb.readReg64 (.gpr idx)) :: readEntryLocValsStack rb stackVals rest
  | (.vreg idx, .v128) :: rest => .v128 (rb.readVReg128 idx) :: readEntryLocValsStack rb stackVals rest
  | (.stackArg sidx, .i64) :: rest =>
      .i64 ((stackVals[sidx]?).getD 0#64) :: readEntryLocValsStack rb stackVals rest
  | _ :: rest => readEntryLocValsStack rb stackVals rest

@[simp] theorem stackArgsOwn_singleton (sp : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    stackArgsOwn sp dq [v] = ptsToU64 sp dq v := by
  simp [stackArgsOwn, stackArgsOwnAux, sepConj_emp]

theorem stackArgsOwn_pair (sp : BitVec 64) (dq : Dfrac) (v0 v1 : BitVec 64) :
    stackArgsOwn sp dq [v0, v1] = ptsToU64 sp dq v0 ∗ ptsToU64 (sp + 8#64) dq v1 := by
  simp [stackArgsOwn, stackArgsOwnAux, sepConj_emp]

private theorem valsMatchEntryLocsStack_read_self_aux (rb : MachineRegs) (stackVals : List (BitVec 64)) :
    ∀ (locs : List (Loc × Ty)), allValidEntryLocsStack stackVals.length locs = true →
      valsMatchEntryLocsStack rb stackVals locs (readEntryLocValsStack rb stackVals locs)
  | [], _ => trivial
  | (.gpr _, .i64) :: rest, h => ⟨rfl, valsMatchEntryLocsStack_read_self_aux rb stackVals rest h⟩
  | (.vreg _, .v128) :: rest, h => ⟨rfl, valsMatchEntryLocsStack_read_self_aux rb stackVals rest h⟩
  | (.stackArg sidx, .i64) :: rest, h => by
      have ⟨hlt, hrest⟩ := Bool.and_eq_true _ _ |>.mp h
      exact ⟨by rw [List.getElem?_eq_getElem (of_decide_eq_true hlt)]; rfl,
        valsMatchEntryLocsStack_read_self_aux rb stackVals rest hrest⟩
  | (.slot _, _) :: _, h
  | (.gpr _, .i32) :: _, h | (.gpr _, .v128) :: _, h | (.gpr _, .flags) :: _, h
  | (.vreg _, .i32) :: _, h | (.vreg _, .i64) :: _, h | (.vreg _, .flags) :: _, h
  | (.stackArg _, .i32) :: _, h | (.stackArg _, .v128) :: _, h | (.stackArg _, .flags) :: _, h => by cases h

theorem valsMatchEntryLocsStack_read_self {locs : List (Loc × Ty)} {stackVals : List (BitVec 64)}
    (hvalid : allValidEntryLocsStack stackVals.length locs = true) (rb : MachineRegs) :
    valsMatchEntryLocsStack rb stackVals locs (readEntryLocValsStack rb stackVals locs) :=
  valsMatchEntryLocsStack_read_self_aux rb stackVals locs hvalid

theorem valsMatchEntryLocsStack_read_eq {rb : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {args : List Val},
      valsMatchEntryLocsStack rb stackVals locs args →
      args = readEntryLocValsStack rb stackVals locs
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | (loc, ty) :: _, [], h => by
      cases loc <;> cases ty <;> exact False.elim h
  | (loc, ty) :: rest, v :: vrest, h => by
      cases loc <;> cases ty <;> cases v <;> try exact False.elim h
      · dsimp only [valsMatchEntryLocsStack, readEntryLocValsStack] at h ⊢
        rw [← h.1, valsMatchEntryLocsStack_read_eq h.2]
      · dsimp only [valsMatchEntryLocsStack, readEntryLocValsStack] at h ⊢
        rw [← h.1, valsMatchEntryLocsStack_read_eq h.2]
      · dsimp only [valsMatchEntryLocsStack, readEntryLocValsStack] at h ⊢
        rw [h.1, valsMatchEntryLocsStack_read_eq h.2]; rfl

private theorem readEntryLocValsStack_append (rb : MachineRegs) (stackVals : List (BitVec 64)) :
    ∀ (l1 l2 : List (Loc × Ty)),
      readEntryLocValsStack rb stackVals (l1 ++ l2) =
        readEntryLocValsStack rb stackVals l1 ++ readEntryLocValsStack rb stackVals l2
  | [], _ => rfl
  | (.gpr _, .i64) :: rest, l2 =>
      congrArg (_ :: ·) (readEntryLocValsStack_append rb stackVals rest l2)
  | (.vreg _, .v128) :: rest, l2 =>
      congrArg (_ :: ·) (readEntryLocValsStack_append rb stackVals rest l2)
  | (.stackArg _, .i64) :: rest, l2 =>
      congrArg (_ :: ·) (readEntryLocValsStack_append rb stackVals rest l2)
  | (.slot _, _) :: rest, l2
  | (.gpr _, .i32) :: rest, l2 | (.gpr _, .v128) :: rest, l2 | (.gpr _, .flags) :: rest, l2
  | (.vreg _, .i32) :: rest, l2 | (.vreg _, .i64) :: rest, l2 | (.vreg _, .flags) :: rest, l2
  | (.stackArg _, .i32) :: rest, l2 | (.stackArg _, .v128) :: rest, l2 | (.stackArg _, .flags) :: rest, l2 =>
      readEntryLocValsStack_append rb stackVals rest l2

private theorem readEntryLocValsStack_gpr_map (rb : MachineRegs) (stackVals : List (BitVec 64)) :
    ∀ (idxs : List Nat),
      readEntryLocValsStack rb stackVals (idxs.map fun i => (.gpr (BitVec.ofNat 5 i), .i64)) =
        idxs.map fun i => .i64 (rb.readReg64 (.gpr (BitVec.ofNat 5 i)))
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (readEntryLocValsStack_gpr_map rb stackVals rest)

private theorem readEntryLocValsStack_stack_map (rb : MachineRegs) (stackVals : List (BitVec 64)) :
    ∀ (idxs : List Nat),
      readEntryLocValsStack rb stackVals (idxs.map fun i => (.stackArg i, .i64)) =
        idxs.map fun i => .i64 ((stackVals[i]?).getD 0#64)
  | [] => rfl
  | _ :: rest => congrArg (_ :: ·) (readEntryLocValsStack_stack_map rb stackVals rest)

theorem readEntryLocValsStack_abiEntryLocsStack (rb : MachineRegs) (regCount : Nat)
    (stackVals : List (BitVec 64)) :
    readEntryLocValsStack rb stackVals (abiEntryLocsStack regCount stackVals.length) =
      readCallArgVals rb regCount ++ stackVals.map .i64 := by
  simp only [abiEntryLocsStack, abiEntryLocs, readCallArgVals, readEntryLocValsStack_append,
    readEntryLocValsStack_gpr_map, readEntryLocValsStack_stack_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hlt : i < stackVals.length := by simpa using hi1
    simp [List.getElem?_eq_getElem hlt]

/-- Build a `FnAbiBridgeStack` for fixed `(dq, stackVals)` caller stack arguments. -/
theorem fnAbiBridgeStack_of_fixed {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {abiSpec : AbiSpec} {locs : List (Loc × Ty)} {retCount : Nat}
    {flavor : AbiFlavor} (dq : Dfrac) (stackVals : List (BitVec 64))
    (hlocs : entryBin.ssaLocs = locs)
    (hvalid : allValidEntryLocsStack stackVals.length locs = true := by first | rfl | decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack :=
      by first | (dsimp only; omega) | decide | rfl)
    (hpre : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre (readEntryLocValsStack rb0 stackVals locs))
    (hpost : ∀ rb0 rb' : MachineRegs,
      CalleeSavedPreservedFor flavor rb0 rb' →
      stackArgsOwn rb0.sp dq stackVals ∗
        irSpec.post (readEntryLocValsStack rb0 stackVals locs) (readCallRetVals rb' retCount) ⊢
        abiSpec.post rb0 rb')
    (hret : retCount ≤ 2 := by decide)
    (hretV : hints.retVRegs = [] := by rfl) :
    FnAbiBridgeStack hints entryBin irSpec abiSpec flavor := by
  refine ⟨hstack, fun rb0 => Entails.trans (hpre rb0) ?_⟩
  let args0 := readEntryLocValsStack rb0 stackVals locs
  let Φ : Dfrac → List (BitVec 64) → List Val → SepProp := fun d sv args =>
    ⌜valsMatchEntryLocsStack rb0 sv entryBin.ssaLocs args ∧
      (∀ (rb' : MachineRegs) (retVals : List Val),
        CalleeSavedPreservedFor flavor rb0 rb' →
        valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
        stackArgsOwn rb0.sp d sv ∗ irSpec.post args retVals ⊢ abiSpec.post rb0 rb')⌝ ∗
    stackArgsOwn rb0.sp d sv ∗ irSpec.pre args
  refine Entails.trans ?_ (sepExists_intro (fun d => ∃ₛ sv, ∃ₛ args, Φ d sv args) dq)
  refine Entails.trans ?_ (sepExists_intro (fun sv => ∃ₛ args, Φ dq sv args) stackVals)
  refine Entails.trans ?_ (sepExists_intro (fun args => Φ dq stackVals args) args0)
  dsimp only [Φ]
  refine pure_sepConj_intro_left ⟨?_, fun rb' retVals hcs hretM => ?_⟩ Entails.rfl
  · rw [hlocs]; exact valsMatchEntryLocsStack_read_self hvalid rb0
  · rw [hrets, hretV] at hretM
    rw [valsMatchRetRegs_eq hret hretM]
    exact hpost rb0 rb' hcs

/-- Canonical `AbiSpec` packaging an `IRCallSpec` over `locs` with `numStackArgs` incoming caller
    stack arguments (`stackArgsOwn rb.sp dq stackVals`). -/
@[expose] def abiSpecOfIrStack (stackNeed : Nat) (locs : List (Loc × Ty))
    (numStackArgs retCount : Nat) (dq : Dfrac) (irSpec : IRCallSpec) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ∃ₛ (stackVals : List (BitVec 64)),
      ⌜stackVals.length = numStackArgs⌝ ∗
      stackArgsOwn rb.sp dq stackVals ∗
      irSpec.pre (readEntryLocValsStack rb stackVals locs)
  post := fun rb rb' =>
    ∃ₛ (stackVals : List (BitVec 64)),
      ⌜stackVals.length = numStackArgs⌝ ∗
      stackArgsOwn rb.sp dq stackVals ∗
      irSpec.post (readEntryLocValsStack rb stackVals locs) (readCallRetVals rb' retCount)

theorem fnAbiBridgeStack_of_ir {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {locs : List (Loc × Ty)} {numStackArgs retCount stackNeed : Nat}
    {dq : Dfrac} {flavor : AbiFlavor}
    (hlocs : entryBin.ssaLocs = locs)
    (hvalid : allValidEntryLocsStack numStackArgs locs = true := by decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack :=
      by first | (dsimp only; omega) | decide | rfl)
    (hret : retCount ≤ 2 := by decide)
    (hretV : hints.retVRegs = [] := by rfl) :
    FnAbiBridgeStack hints entryBin irSpec
      (abiSpecOfIrStack stackNeed locs numStackArgs retCount dq irSpec) flavor := by
  refine ⟨hstack, fun rb0 => ?_⟩
  dsimp only [abiSpecOfIrStack]
  let Φ : Dfrac → List (BitVec 64) → List Val → SepProp := fun d sv args =>
    ⌜valsMatchEntryLocsStack rb0 sv entryBin.ssaLocs args ∧
      (∀ (rb' : MachineRegs) (retVals : List Val),
        CalleeSavedPreservedFor flavor rb0 rb' →
        valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
        stackArgsOwn rb0.sp d sv ∗ irSpec.post args retVals ⊢
          ∃ₛ (stackVals : List (BitVec 64)),
            ⌜stackVals.length = numStackArgs⌝ ∗
            stackArgsOwn rb0.sp dq stackVals ∗
            irSpec.post (readEntryLocValsStack rb0 stackVals locs) (readCallRetVals rb' retCount))⌝ ∗
    stackArgsOwn rb0.sp d sv ∗ irSpec.pre args
  refine Entails.trans ?_ (sepExists_intro (fun d => ∃ₛ sv, ∃ₛ args, Φ d sv args) dq)
  refine sepExists_mono fun stackVals => ?_
  refine pure_sepConj_elim_left fun hlen => ?_
  refine Entails.trans ?_
    (sepExists_intro (fun args => Φ dq stackVals args) (readEntryLocValsStack rb0 stackVals locs))
  dsimp only [Φ]
  refine pure_sepConj_intro_left ⟨?_, fun rb' retVals _ hretM => ?_⟩ Entails.rfl
  · rw [hlocs]; exact valsMatchEntryLocsStack_read_self (hlen ▸ hvalid) rb0
  · rw [hrets, hretV] at hretM
    rw [valsMatchRetRegs_eq hret hretM]
    refine Entails.trans ?_
      (sepExists_intro (fun sv => ⌜sv.length = numStackArgs⌝ ∗
        stackArgsOwn rb0.sp dq sv ∗
        irSpec.post (readEntryLocValsStack rb0 sv locs) (readCallRetVals rb' retCount)) stackVals)
    exact pure_sepConj_intro_left hlen Entails.rfl

/-- One-shot `AbiCallOk` soundness wrapper for functions with incoming caller stack arguments
    and fixed `(dq, stackVals)` in `abiSpec`. -/
theorem liftFnAtom_abi_stack_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) (dq : Dfrac) (stackVals : List (BitVec 64))
    {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs)
    (hvalid : allValidEntryLocsStack stackVals.length locs = true := by first | rfl | decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack :=
      by first | (dsimp only; omega) | decide | rfl)
    (hpre : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre (readEntryLocValsStack rb0 stackVals locs))
    (hpost : ∀ rb0 rb' : MachineRegs,
      CalleeSavedPreservedFor flavor rb0 rb' →
      stackArgsOwn rb0.sp dq stackVals ∗
        irSpec.post (readEntryLocValsStack rb0 stackVals locs) (readCallRetVals rb' retCount) ⊢
        abiSpec.post rb0 rb')
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees irSpec)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hretV : hints.retVRegs = [] := by rfl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_stack atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees
    (fnAbiBridgeStack_of_fixed dq stackVals hlocs hvalid hrets hstack hpre hpost hret hretV)
    hok hcallAddr

/-- Stack-alloca-aware variant of `liftFnAtom_abi_stack_sound`. -/
theorem liftFnAtom_abi_stack_sound_alloca
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) (dq : Dfrac) (stackVals : List (BitVec 64))
    {entryBin : FnBlockInHint}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs)
    (hvalid : allValidEntryLocsStack stackVals.length locs = true := by first | rfl | decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack :=
      by first | (dsimp only; omega) | decide | rfl)
    (hpre : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre (readEntryLocValsStack rb0 stackVals locs))
    (hpost : ∀ rb0 rb' : MachineRegs,
      CalleeSavedPreservedFor flavor rb0 rb' →
      stackArgsOwn rb0.sp dq stackVals ∗
        irSpec.post (readEntryLocValsStack rb0 stackVals locs) (readCallRetVals rb' retCount) ⊢
        abiSpec.post rb0 rb')
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees irSpec)
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hretV : hints.retVRegs = [] := by rfl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_stack atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees
    (fnAbiBridgeStack_of_fixed dq stackVals hlocs hvalid hrets hstack hpre hpost hret hretV)
    hok halign hnonnull hcallAddr

/-- Symbolic `maxCalleeStack` variant of `liftFnAtom_abi_stack_sound`. -/
theorem liftFnAtom_abi_stack_sound_withMaxCalleeStack
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (locs : List (Loc × Ty)) (retCount : Nat) (dq : Dfrac) (stackVals : List (BitVec 64))
    {entryBin : FnBlockInHint} (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = locs)
    (hvalid : allValidEntryLocsStack stackVals.length locs = true := by first | rfl | decide)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs :=
      by first | (dsimp only; omega) | decide | rfl)
    (hpre : ∀ rb0 : MachineRegs,
      abiSpec.pre rb0 ⊢
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre (readEntryLocValsStack rb0 stackVals locs))
    (hpost : ∀ rb0 rb' : MachineRegs,
      CalleeSavedPreservedFor flavor rb0 rb' →
      stackArgsOwn rb0.sp dq stackVals ∗
        irSpec.post (readEntryLocValsStack rb0 stackVals locs) (readCallRetVals rb' retCount) ⊢
        abiSpec.post rb0 rb')
    (hcallees : CalleeAbiEnv onExit atom pl ctx mcs m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees irSpec)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hretV : hints.retVRegs = [] := by rfl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_stack_sound atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees irSpec abiSpec locs retCount dq stackVals
    hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hvalid hrets hstack hpre hpost
    hcallees hok hret hcallAddr hretV

/-- Unpack `n` `i64` values from `args : List Val`, returning `none` on wrong length or non-`i64` elements. -/
@[expose] def unpackI64Args : Nat → List Val → Option (List (BitVec 64))
  | 0, [] => some []
  | n + 1, .i64 x :: rest => (unpackI64Args n rest).map (x :: ·)
  | _, _ => none

@[simp] theorem unpackI64Args_map_i64 :
    ∀ (xs : List (BitVec 64)), unpackI64Args xs.length (xs.map .i64) = some xs
  | [] => rfl
  | x :: rest => by
      change (unpackI64Args rest.length (rest.map .i64)).map (x :: ·) = some (x :: rest)
      rw [unpackI64Args_map_i64 rest]; rfl

private theorem unpackI64Args_eq_some :
    ∀ {n : Nat} {args : List Val} {xs : List (BitVec 64)},
      unpackI64Args n args = some xs → xs.length = n ∧ args = xs.map .i64
  | 0, [], _, h => Option.some.inj h ▸ ⟨rfl, rfl⟩
  | 0, _ :: _, _, h | _ + 1, [], _, h => by cases h
  | _ + 1, .i64 _ :: _, _, h => by
      obtain ⟨ys, hys, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl, heq⟩ := unpackI64Args_eq_some hys
      exact ⟨congrArg Nat.succ hl, congrArg (_ :: ·) heq⟩
  | _ + 1, .i32 _ :: _, _, h | _ + 1, .v128 _ :: _, _, h | _ + 1, .flags _ :: _, _, h => by cases h

/-- Build an `IRCallSpec` over `argCount` `i64` entry arguments (e.g., `8` GPRs + `k` caller stack
    slots) and `retCount` `i64` return values without `4^N` `Val` case-splitting. -/
@[expose] def irCallSpecI64 (argCount retCount : Nat)
    (pre : List (BitVec 64) → SepProp)
    (post : List (BitVec 64) → List (BitVec 64) → SepProp) : IRCallSpec where
  pre := fun args => Option.elim (unpackI64Args argCount args) ⌜False⌝ pre
  post := fun args rv =>
    match unpackI64Args argCount args, unpackI64Args retCount rv with
    | some xs, some rs => post xs rs
    | _, _ => ⌜False⌝

/-- Linear `O(N)` `IRFnOkWith` unpacker for `irCallSpecI64` (avoids exponential `Val` branching on `>8`-arg functions). -/
theorem irFnOkWith_i64Args {inv : (AllocaId → BitVec 64) → Prop} {fn : IRFn} {callees : CalleeEnv}
    {argCount retCount : Nat}
    {pre : List (BitVec 64) → SepProp}
    {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    (h : ∀ ab (xs : List (BitVec 64)), inv ab → xs.length = argCount →
      IRReaches fn callees ab
        (fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry (xs.map .i64)
        (pre xs ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
              allocasUninit ab [] 0
          | _ => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64))) :
    IRFnOkWith inv fn callees (irCallSpecI64 argCount retCount pre post) := fun ab args hinv => by
  cases hu : unpackI64Args argCount args with
  | none =>
      change IRReaches fn callees ab _ fn.entry args
        (Option.elim (unpackI64Args argCount args) ⌜False⌝ pre ∗ _) _
      rw [hu]; exact IRReaches.pure_left False.elim
  | some xs =>
      obtain ⟨hlen, rfl⟩ := unpackI64Args_eq_some hu
      change IRReaches fn callees ab _ fn.entry (xs.map .i64)
        (Option.elim (unpackI64Args argCount (xs.map .i64)) ⌜False⌝ pre ∗ _) _
      rw [hu]
      exact h ab xs hinv hlen

theorem irFnOk_i64Args {fn : IRFn} {callees : CalleeEnv} {argCount retCount : Nat}
    {pre : List (BitVec 64) → SepProp}
    {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    (h : ∀ ab (xs : List (BitVec 64)), xs.length = argCount →
      IRReaches fn callees ab
        (fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry (xs.map .i64)
        (pre xs ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
              allocasUninit ab [] 0
          | _ => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64))) :
    IRFnOk fn callees (irCallSpecI64 argCount retCount pre post) := fun ab args =>
  irFnOkWith_i64Args (inv := fun _ => True) (fun ab xs _ hlen => h ab xs hlen) ab args trivial

theorem irFnOkAlloca_i64Args {fn : IRFn} {callees : CalleeEnv} {argCount retCount : Nat}
    {pre : List (BitVec 64) → SepProp}
    {post : List (BitVec 64) → List (BitVec 64) → SepProp}
    (h : ∀ ab (xs : List (BitVec 64)), AllocaBaseOk fn.allocas ab → xs.length = argCount →
      IRReaches fn callees ab
        (fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
          allocasUninit ab fn.allocas 0)
        fn.entry (xs.map .i64)
        (pre xs ∗ allocasUninit ab fn.allocas 0)
        (tailPost := match fn.allocas with
          | [] => fun rv => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64) rv ∗
              allocasUninit ab [] 0
          | _ => (irCallSpecI64 argCount retCount pre post).post (xs.map .i64))) :
    IRFnOkAlloca fn callees (irCallSpecI64 argCount retCount pre post) :=
  irFnOkWith_i64Args h

theorem unpackI64Args_readEntryLocValsStack_abi (rb : MachineRegs) (regCount : Nat)
    (stackVals : List (BitVec 64)) :
    unpackI64Args (regCount + stackVals.length)
      (readEntryLocValsStack rb stackVals (abiEntryLocsStack regCount stackVals.length)) =
    some ((List.range regCount).map (fun i => rb.readReg64 (.gpr (BitVec.ofNat 5 i))) ++ stackVals) := by
  let xs := (List.range regCount).map (fun i => rb.readReg64 (.gpr (BitVec.ofNat 5 i))) ++ stackVals
  have hmap : readCallArgVals rb regCount ++ stackVals.map .i64 = xs.map .i64 := by
    simp [xs, readCallArgVals, List.map_append, List.map_map, Function.comp_def]
  have hlen : regCount + stackVals.length = xs.length := by simp [xs]
  rw [readEntryLocValsStack_abiEntryLocsStack, hmap, hlen, unpackI64Args_map_i64]

@[simp] theorem unpackI64Args_readEntryLocValsStack_abi8 (rb : MachineRegs)
    (stackVals : List (BitVec 64)) :
    unpackI64Args (8 + stackVals.length)
      (readEntryLocValsStack rb stackVals (abiEntryLocsStack 8 stackVals.length)) =
    some ([rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7] ++ stackVals) := by
  have h8 : (List.range 8).map (fun i => rb.readReg64 (.gpr (BitVec.ofNat 5 i))) =
      [rb.x0, rb.x1, rb.x2, rb.x3, rb.x4, rb.x5, rb.x6, rb.x7] := rfl
  simpa [h8] using unpackI64Args_readEntryLocValsStack_abi rb 8 stackVals

@[simp] theorem unpackI64Args_readCallRetVals_0 (rb : MachineRegs) :
    unpackI64Args 0 (readCallRetVals rb 0) = some [] := rfl

@[simp] theorem unpackI64Args_readCallRetVals_1 (rb : MachineRegs) :
    unpackI64Args 1 (readCallRetVals rb 1) = some [rb.x0] := rfl

@[simp] theorem unpackI64Args_readCallRetVals_2 (rb : MachineRegs) :
    unpackI64Args 2 (readCallRetVals rb 2) = some [rb.x0, rb.x1] := rfl

/-! ## 9. Live-Site-Gated (`CalleeEntryOkOn` / `CalleeEntryOkTailOn`) & Dead-Block-Exempt Bridges -/

theorem callTarget_eq_targetBase_of_noVeneersOn {atom : CodeAtom} {pl : LinkPlacement}
    {liveOff : Nat → Prop} {off : Nat} {target : TargetRef}
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = target → pl.veneerAt atom.id r.offset = none)
    (hlive : liveOff off)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
      r.addend = 0 ∧ r.target = target) :
    pl.callTarget atom.id off target = pl.targetBase target := by
  rcases hreloc with ⟨r, hr, hkind, _, htgt⟩; unfold relocSiteAt at hr
  have hoff : r.offset = off := relocSiteAt_offset hr
  rw [← hoff] at hlive ⊢
  simp [LinkPlacement.callTarget, hnoVen r (List.mem_of_find?_eq_some hr) hlive hkind htgt]

section CalleeBuildersOn
variable {onExit : ProcessOutcome → Prop} {atom : CodeAtom} {pl : LinkPlacement}
  {ctx : SepProp} {maxCalleeStack : Nat} {symSigs : List (TargetRef × Nat × Nat)}
  {sretSyms : List SymId} {flavor : AbiFlavor}

/-- Live-site-gated variant of `CalleeEntryOk`: relocation-backed `.call26`/`.jump26` sites are only
    checked at offsets satisfying `liveOff off`, exempting calls inside dead/unreachable blocks. -/
@[expose] def CalleeEntryOkOn (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (symId : SymId) (P : IRCallSpec → Prop) (liveOff : Nat → Prop)
    (sretSyms : List SymId := []) (flavor : AbiFlavor := .sysv) : Prop :=
  ∀ (off : Nat) (target : TargetRef) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (target, argCount, retCount) →
    (match target with
     | .atom id 0 =>
         if id == atom.id then
           (liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) ∨
           relocSiteAt atom.relocs off = none
         else
           liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0
     | .atom id (k + 1) =>
         liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
           validCallAddend r.target r.addend = true ∧ effectiveCallTarget r.target r.addend = .atom id (k + 1)
     | .sym name weak =>
         liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .sym name weak) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit
        (match target with
         | .atom id 0 =>
             if id == atom.id then
               match relocSiteAt atom.relocs off with
               | some _ => pl.callTarget atom.id off target
               | none => pl.atomAddr atom.id
             else pl.callTarget atom.id off target
         | .atom _ (_ + 1) =>
             match relocSiteAt atom.relocs off with
             | some r => pl.callTargetAddend atom.id off r.target r.addend
             | none => pl.targetBase target
         | .sym _ _ => pl.callTarget atom.id off target)
        ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))

/-- Lift any unconditional `CalleeEntryOk` into `CalleeEntryOkOn` for any `liveOff`. -/
theorem CalleeEntryOk.toOn {symId : SymId} {P : IRCallSpec → Prop} (liveOff : Nat → Prop)
    (h : CalleeEntryOk onExit atom pl ctx maxCalleeStack symSigs symId P sretSyms flavor) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor := by
  intro off target ac rc irSpec hP hsig hrel harg hret
  apply h off target ac rc irSpec hP hsig _ harg hret
  cases target with
  | sym name weak => exact hrel.2
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with ⟨_, hr⟩ | hnone
        · exact Or.inl hr
        · exact Or.inr hnone
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        exact hrel.2
    | succ k => exact hrel.2

/-- Restrict `liveOff` on a `CalleeEntryOkOn`. -/
theorem CalleeEntryOkOn.mono_liveOff {symId : SymId} {P : IRCallSpec → Prop}
    {liveOff1 liveOff2 : Nat → Prop} (hmono : ∀ off, liveOff2 off → liveOff1 off)
    (h : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff1 sretSyms flavor) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff2 sretSyms flavor := by
  intro off target ac rc irSpec hP hsig hrel harg hret
  apply h off target ac rc irSpec hP hsig _ harg hret
  cases target with
  | sym name weak => exact ⟨hmono off hrel.1, hrel.2⟩
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with ⟨hl, hr⟩ | hnone
        · exact Or.inl ⟨hmono off hl, hr⟩
        · exact Or.inr hnone
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        exact ⟨hmono off hrel.1, hrel.2⟩
    | succ k => exact ⟨hmono off hrel.1, hrel.2⟩

/-- Data-symbol entry for `CalleeAbiEnvOn`. -/
theorem calleeEntryOkOn_data {symId : SymId} {liveOff : Nat → Prop} :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId (fun _ => False) liveOff sretSyms flavor :=
  fun _ _ _ _ _ h => False.elim h

/-- Discharge `CalleeEntryOkOn` with zero veneer obligations whenever every spec matching `P`
    has a `False` precondition. -/
theorem calleeEntryOkOn_falsePre {symId : SymId} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hfalse : ∀ irSpec, P irSpec → ∀ args, irSpec.pre args ⊢ ⌜False⌝)
    (hndef : ∀ target ac rc, symSigs[symId]? = some (target, ac, rc) →
      pl.isUndefWeakTarget target = false := by
        intro target _ _ h
        first
        | (cases h; rfl)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; rfl)) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  (calleeEntryOk_falsePre hfalse hndef).toOn liveOff

theorem calleeEntryOkOn_abi_atTargetAddend {symId : SymId} {sigTarget : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (sigTarget, argCount, retCount))
    (hok : ∀ off target addend irSpec,
      liveOff off →
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor)
    (hself : ∀ off irSpec, sigTarget = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget sigTarget = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor := by
  have hmk : ∀ (addr : BitVec 64) (irSpec : IRCallSpec) (abiSpec : AbiSpec),
      irSpec = abiCallSpec argCount retCount abiSpec →
      OnlyArgsRets argCount retCount abiSpec →
      abiSpec.stackNeed ≤ maxCalleeStack →
      AbiCallOk onExit addr ctx abiSpec flavor →
      ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit addr ctx abiSpec flavor ∧
        (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
    intro addr irSpec abiSpec heq honly hstack habi
    subst heq
    exact ⟨abiSpec, honly.frameX30 harg, hstack, habi,
      fun _ _ h => abiCallPre_entails_of_only honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h),
      fun _ _ _ h _ => abiCallPost_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h)⟩
  intro off tgt ac rc irSpec hP hsig' hrel _ _
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
  cases sigTarget with
  | sym name weak =>
    obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
      hok off (.sym name weak) 0 irSpec hrel.1 rfl rfl hrel.2 hP
    exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
      (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with ⟨hlive, hrel⟩ | hnone
        · rcases hrel with ⟨r, hr, hk, ha, ht⟩
          rw [hr]
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hok off (.atom id 0) 0 irSpec hlive (effectiveCallTarget_atom_zero id) rfl ⟨r, hr, hk, ha, ht⟩ hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
            (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
        · rw [hnone]
          have hid' : id = atom.id := beq_iff_eq.mp hid
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hself off irSpec (by rw [hid']) hnone hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
          hok off (.atom id 0) 0 irSpec hrel.1 (effectiveCallTarget_atom_zero id) rfl hrel.2 hP
        exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
          (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
    | succ k =>
      dsimp only at hrel ⊢
      rcases hrel with ⟨hlive, r, hr, hk, hva, heff⟩
      rw [hr]
      obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
        hok off r.target r.addend irSpec hlive heff hva ⟨r, hr, hk, rfl, rfl⟩ hP
      exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩

theorem calleeEntryOkOn_abi_atTarget {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hok : ∀ off irSpec, liveOff off →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTarget atom.id off target) ctx abiSpec flavor)
    (hself : ∀ off irSpec, target = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_atTargetAddend hsig
    (fun off tgt addend irSpec hlive heff hva hreloc hP => by
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok off irSpec hlive hreloc hP
      exact ⟨abiSpec, h1, h2, h3, (callTargetAddend_zero pl atom.id off _).symm ▸ habi⟩)
    hself harg hret hndef hnotSret

theorem calleeEntryOkOn_abi_target {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = target → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_atTarget hsig
    (fun _ irSpec hlive hreloc hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [callTarget_eq_targetBase_of_noVeneersOn hnoVen hlive hreloc]; exact habi⟩)
    (fun _ irSpec htgt _ hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [htgt] at habi; simpa [LinkPlacement.targetBase] using habi⟩)
    harg hret hndef hnotSret hz

/-- Live-site-gated variant of `calleeEntryOk_abi`: only checks veneer absence at `liveOff` sites. -/
theorem calleeEntryOkOn_abi {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_target hsig hnoVen hok harg hret rfl hnotSret rfl

/-- Live-site-gated variant of `calleeEntryOk_abi_atom`. -/
theorem calleeEntryOkOn_abi_atom {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_target hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hnotSret rfl

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi_target`: `by decide` skips dead offsets
    outside `liveOffs`. -/
theorem calleeEntryOkOn_abi_target_atOffsets {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = target → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_target hsig
    (fun r hr hlive hkind htgt => hnoVen r.offset (hrelocs r hr hlive hkind htgt))
    hok harg hret hndef hnotSret hz

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi` for `.sym symName false` callees:
    only requires `pl.veneerAt` absence at live offsets in `liveOffs`. -/
theorem calleeEntryOkOn_abi_atOffsets {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym symName false → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_target_atOffsets offs hsig hnoVen hok hrelocs harg hret rfl hnotSret rfl

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi_atom` for `.atom calleeId 0` callees. -/
theorem calleeEntryOkOn_abi_atom_atOffsets {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom calleeId 0 → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_target_atOffsets offs hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    hrelocs harg hret rfl hnotSret rfl

theorem calleeEntryOkOn_abi_sret_atTargetAddend {symId : SymId} {sigTarget : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (sigTarget, argCount, retCount))
    (hok : ∀ off target addend irSpec,
      liveOff off →
      effectiveCallTarget target addend = sigTarget →
      validCallAddend target addend = true →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor)
    (hself : ∀ off irSpec, sigTarget = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget sigTarget = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor := by
  have hmk : ∀ (addr : BitVec 64) (irSpec : IRCallSpec) (abiSpec : AbiSpec),
      irSpec = abiCallSpecSret argCount retCount abiSpec →
      OnlyArgsRetsSret argCount retCount abiSpec →
      abiSpec.stackNeed ≤ maxCalleeStack →
      AbiCallOk onExit addr ctx abiSpec flavor →
      ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
        AbiCallOk onExit addr ctx abiSpec flavor ∧
        (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
        (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
          abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)) := by
    intro addr irSpec abiSpec heq honly hstack habi
    subst heq
    exact ⟨abiSpec, honly.frameX30 harg, hstack, habi,
      fun _ _ h => abiCallPreSret_entails_of_only honly (by rw [valsMatchCallArgsBy, hsret] at h; exact h),
      fun _ _ _ h _ => abiCallPostSret_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hsret] at h; exact h)⟩
  intro off tgt ac rc irSpec hP hsig' hrel _ _
  rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
  cases sigTarget with
  | sym name weak =>
    obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
      hok off (.sym name weak) 0 irSpec hrel.1 rfl rfl hrel.2 hP
    exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
      (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
  | atom id secOff =>
    cases secOff with
    | zero =>
      dsimp only at hrel ⊢
      by_cases hid : (id == atom.id) = true
      · rw [hid] at hrel ⊢; simp only [↓reduceIte] at hrel ⊢
        rcases hrel with ⟨hlive, hrel⟩ | hnone
        · rcases hrel with ⟨r, hr, hk, ha, ht⟩
          rw [hr]
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hok off (.atom id 0) 0 irSpec hlive (effectiveCallTarget_atom_zero id) rfl ⟨r, hr, hk, ha, ht⟩ hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
            (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
        · rw [hnone]
          have hid' : id = atom.id := beq_iff_eq.mp hid
          obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
            hself off irSpec (by rw [hid']) hnone hP
          exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩
      · rw [Bool.eq_false_iff.mpr hid] at hrel ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hrel ⊢
        obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
          hok off (.atom id 0) 0 irSpec hrel.1 (effectiveCallTarget_atom_zero id) rfl hrel.2 hP
        exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack
          (callTargetAddend_zero pl atom.id off _ ▸ habi)⟩
    | succ k =>
      dsimp only at hrel ⊢
      rcases hrel with ⟨hlive, r, hr, hk, hva, heff⟩
      rw [hr]
      obtain ⟨abiSpec, heq, honly, hstack, habi⟩ :=
        hok off r.target r.addend irSpec hlive heff hva ⟨r, hr, hk, rfl, rfl⟩ hP
      exact ⟨hndef, hmk _ irSpec abiSpec heq honly hstack habi⟩

theorem calleeEntryOkOn_abi_sret_atTarget {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hok : ∀ off irSpec, liveOff off →
      (∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = target) →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.callTarget atom.id off target) ctx abiSpec flavor)
    (hself : ∀ off irSpec, target = .atom atom.id 0 → relocSiteAt atom.relocs off = none →
      P irSpec → ∃ abiSpec : AbiSpec,
        irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
        abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_sret_atTargetAddend hsig
    (fun off tgt addend irSpec hlive heff hva hreloc hP => by
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok off irSpec hlive hreloc hP
      exact ⟨abiSpec, h1, h2, h3, (callTargetAddend_zero pl atom.id off _).symm ▸ habi⟩)
    hself harg hret hndef hsret

theorem calleeEntryOkOn_abi_sret_target {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = target → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_sret_atTarget hsig
    (fun _ irSpec hlive hreloc hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [callTarget_eq_targetBase_of_noVeneersOn hnoVen hlive hreloc]; exact habi⟩)
    (fun _ irSpec htgt _ hP => by
      obtain ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP
      exact ⟨abiSpec, h1, h2, h3, by rw [htgt] at habi; simpa [LinkPlacement.targetBase] using habi⟩)
    harg hret hndef hsret hz

/-- Live-site-gated variant of `calleeEntryOk_abi_sret`. -/
theorem calleeEntryOkOn_abi_sret {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_sret_target hsig hnoVen hok harg hret rfl hsret rfl

/-- Live-site-gated variant of `calleeEntryOk_abi_sret_atom`. -/
theorem calleeEntryOkOn_abi_sret_atom {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkOn_abi_sret_target hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hsret rfl

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi_sret_target`. -/
theorem calleeEntryOkOn_abi_sret_target_atOffsets {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = target → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hsret : sretSyms.contains symId = true := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_sret_target hsig
    (fun r hr hlive hkind htgt => hnoVen r.offset (hrelocs r hr hlive hkind htgt))
    hok harg hret hndef hsret hz

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi_sret` for `.sym symName false` callees. -/
theorem calleeEntryOkOn_abi_sret_atOffsets {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .sym symName false → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_sret_target_atOffsets offs hsig hnoVen hok hrelocs harg hret rfl hsret rfl

/-- Live-offset-filtered variant of `calleeEntryOkOn_abi_sret_atom` for `.atom calleeId 0` callees. -/
theorem calleeEntryOkOn_abi_sret_atom_atOffsets {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpecSret argCount retCount abiSpec ∧ OnlyArgsRetsSret argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ maxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → (r.kind = .call26 ∨ r.kind = .jump26) →
      r.target = .atom calleeId 0 → r.offset ∈ offs := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hsret : sretSyms.contains symId = true := by decide) :
    CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkOn_abi_sret_target_atOffsets offs hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    hrelocs harg hret rfl hsret rfl

private theorem calleeEntryOkOn_call26 {symId : SymId} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (h : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor)
    {off : Nat} {sigTarget tgt : TargetRef} {addend : Int} {ac rc : Nat} {irSpec : IRCallSpec}
    (hlive : liveOff off) (hP : P irSpec) (hsig : symSigs[symId]? = some (sigTarget, ac, rc))
    (heff : effectiveCallTarget tgt addend = sigTarget)
    (hva : validCallAddend tgt addend = true)
    (hreloc : ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = addend ∧ r.target = tgt)
    (harg : ac ≤ 8) (hret : rc ≤ 2) :
    pl.isUndefWeakTarget tgt = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off tgt addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' rc)) := by
  cases sigTarget with
  | sym name weak =>
    obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva rfl
    have hres := h off (.sym name weak) ac rc irSpec hP hsig ⟨hlive, hreloc⟩ harg hret
    rw [callTargetAddend_zero]; exact hres
  | atom id secOff =>
    cases secOff with
    | zero =>
      obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva rfl
      rcases hreloc with ⟨r, hr, hk, ha, ht⟩
      have harg_rel : (if id == atom.id then
            (liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) ∨
            relocSiteAt atom.relocs off = none
          else
            liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧ r.addend = 0 ∧ r.target = .atom id 0) := by
        split
        · exact Or.inl ⟨hlive, r, hr, hk, ha, ht⟩
        · exact ⟨hlive, r, hr, hk, ha, ht⟩
      have hres := h off (.atom id 0) ac rc irSpec hP hsig harg_rel harg hret
      have haddr : (if (id == atom.id) = true then
          match relocSiteAt atom.relocs off with | some _ => pl.callTarget atom.id off (.atom id 0) | none => pl.atomAddr atom.id
          else pl.callTarget atom.id off (.atom id 0)) = pl.callTargetAddend atom.id off (.atom id 0) 0 := by
        rw [hr, callTargetAddend_zero]; split <;> rfl
      exact haddr ▸ hres
    | succ k =>
      rcases hreloc with ⟨r, hr, hk, ha, ht⟩
      have harg_rel : liveOff off ∧ ∃ r, relocSiteAt atom.relocs off = some r ∧ (r.kind = .call26 ∨ r.kind = .jump26) ∧
          validCallAddend r.target r.addend = true ∧ effectiveCallTarget r.target r.addend = .atom id (k + 1) :=
        ⟨hlive, r, hr, hk, by rwa [ht, ha], by rwa [ht, ha]⟩
      have hres := h off (.atom id (k + 1)) ac rc irSpec hP hsig harg_rel harg hret
      have haddr : (match relocSiteAt atom.relocs off with
          | some r => pl.callTargetAddend atom.id off r.target r.addend
          | none => pl.targetBase (.atom id (k + 1))) = pl.callTargetAddend atom.id off tgt addend := by
        rw [hr]; change pl.callTargetAddend atom.id off r.target r.addend = _; rw [ht, ha]
      exact ⟨isUndefWeakTarget_of_effective heff hva hres.1, haddr ▸ hres.2⟩

private theorem calleeEntryOkOn_selfCall {symId : SymId} {P : IRCallSpec → Prop} {liveOff : Nat → Prop}
    (h : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor)
    {off : Nat} {ac rc : Nat} {irSpec : IRCallSpec}
    (hP : P irSpec) (hsig : symSigs[symId]? = some (.atom atom.id 0, ac, rc))
    (hnone : relocSiteAt atom.relocs off = none)
    (harg : ac ≤ 8) (hret : rc ≤ 2) :
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb ac argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' rc)) := by
  have hid : (atom.id == atom.id) = true := beq_self_eq_true atom.id
  have hres := h off (.atom atom.id 0) ac rc irSpec hP hsig
    (by simp only [hid, ↓reduceIte]; exact Or.inr hnone) harg hret
  simp only [hid, ↓reduceIte, hnone] at hres
  exact hres.2

theorem calleeAbiEnvOn_ofList {specs : List (IRCallSpec → Prop)} {liveOff : Nat → Prop}
    (hall : ∀ i P, specs[i]? = some P →
      CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs i P liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hlive hcall hsig heff hva hreloc harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOkOn_call26 (hall symId P hget) hlive hP hsig heff hva hreloc harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOkOn_selfCall (hall symId P hget) hP hsig hnone harg hret,
   fun _ _ h => h⟩

theorem calleeAbiEnvOn_ofListWithAddr {specs : List (IRCallSpec → Prop)}
    {addrSpecs : BitVec 64 → IRCallSpec → Prop} {liveOff : Nat → Prop}
    (hall : ∀ i P, specs[i]? = some P →
      CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs i P liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfListWithAddr pl symSigs specs addrSpecs) liveOff sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hlive hcall hsig heff hva hreloc harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOkOn_call26 (hall symId P hget) hlive hP hsig heff hva hreloc harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
    obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
    exact calleeEntryOkOn_selfCall (hall symId P hget) hP hsig hnone harg hret,
   fun _ _ h => h⟩

/-- Positional list of `CalleeEntryOkOn` obligations aligned 1-to-1 with `specs` starting at `base`. -/
@[expose] def CalleeEntriesOkOn (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (liveOff : Nat → Prop) (sretSyms : List SymId) (flavor : AbiFlavor) (base : Nat) :
    List (IRCallSpec → Prop) → Prop
  | [] => True
  | P :: rest =>
      CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs base P liveOff sretSyms flavor ∧
      CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor (base + 1) rest

theorem calleeEntriesOkOn_nil {liveOff : Nat → Prop} {base : Nat} :
    CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor base [] := trivial

theorem calleeEntriesOkOn_cons {liveOff : Nat → Prop} {base : Nat}
    {P : IRCallSpec → Prop} {rest : List (IRCallSpec → Prop)}
    (h : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs base P liveOff sretSyms flavor)
    (hrest : CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor (base + 1) rest) :
    CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor base (P :: rest) :=
  ⟨h, hrest⟩

private theorem calleeEntriesOkOn_getElem? {specs : List (IRCallSpec → Prop)} {liveOff : Nat → Prop} :
    ∀ {base i : Nat} {P : IRCallSpec → Prop},
      CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor base specs →
      specs[i]? = some P →
      CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs (base + i) P liveOff sretSyms flavor := by
  induction specs with
  | nil => intro _ _ _ _ h; cases h
  | cons Q rest ih =>
      intro base i P ⟨hQ, hrest⟩ hget
      cases i with
      | zero => cases hget; exact hQ
      | succ j =>
          have h := ih hrest hget
          rwa [show base + (j + 1) = (base + 1) + j by omega]

theorem calleeAbiEnvOn_ofEntries {specs : List (IRCallSpec → Prop)} {liveOff : Nat → Prop}
    (h : CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor 0 specs) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofList fun i P hget => by simpa using calleeEntriesOkOn_getElem? h hget

/-- Build a `CalleeAbiEnvOn` (e.g. with `liveOff := (· ∈ liveOffs)`) from positional
    `CalleeEntriesOkOn` obligations. -/
theorem calleeAbiEnvOn_of_entries {specs : List (IRCallSpec → Prop)} {liveOff : Nat → Prop}
    (h : CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor 0 specs) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofEntries h

theorem calleeAbiEnvOnWithAddr_ofEntries {specs : List (IRCallSpec → Prop)}
    {addrSpecs : BitVec 64 → IRCallSpec → Prop} {liveOff : Nat → Prop}
    (h : CalleeEntriesOkOn onExit atom pl ctx maxCalleeStack symSigs liveOff sretSyms flavor 0 specs) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs
      (calleeEnvOfListWithAddr pl symSigs specs addrSpecs) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofListWithAddr fun i P hget => by simpa using calleeEntriesOkOn_getElem? h hget

theorem calleeAbiEnvOn_empty {liveOff : Nat → Prop} :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs (calleeEnvEmpty pl symSigs) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofList fun _ _ h => by cases h

theorem calleeAbiEnvOn_1 {P0} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 0 P0 liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0]) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofEntries ⟨h0, trivial⟩

theorem calleeAbiEnvOn_2 {P0 P1} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 1 P1 liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1]) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofEntries ⟨h0, h1, trivial⟩

theorem calleeAbiEnvOn_3 {P0 P1 P2} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 1 P1 liveOff sretSyms flavor)
    (h2 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 2 P2 liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2]) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofEntries ⟨h0, h1, h2, trivial⟩

theorem calleeAbiEnvOn_4 {P0 P1 P2 P3} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 1 P1 liveOff sretSyms flavor)
    (h2 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 2 P2 liveOff sretSyms flavor)
    (h3 : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs 3 P3 liveOff sretSyms flavor) :
    CalleeAbiEnvOn onExit atom pl ctx maxCalleeStack symSigs (calleeEnvOfList pl symSigs [P0, P1, P2, P3]) liveOff sretSyms flavor :=
  calleeAbiEnvOn_ofEntries ⟨h0, h1, h2, h3, trivial⟩

/-- Live-site-gated tail-call-aware per-entry contract for `CalleeAbiEnvTailOn`. -/
@[expose] def CalleeEntryOkTailOn (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack tailMaxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (symId : SymId) (P : IRCallSpec → Prop) (liveOff : Nat → Prop)
    (sretSyms : List SymId := []) (flavor : AbiFlavor := .sysv) : Prop :=
  (∀ (off : Nat) (sigTarget target : TargetRef) (addend : Int) (argCount retCount : Nat) (irSpec : IRCallSpec),
    liveOff off →
    P irSpec → symSigs[symId]? = some (sigTarget, argCount, retCount) →
    effectiveCallTarget target addend = sigTarget →
    validCallAddend target addend = true →
    (∃ r, relocSiteAt atom.relocs off = some r ∧ r.kind = .call26 ∧ r.addend = addend ∧ r.target = target) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (sigTarget target : TargetRef) (addend : Int) (argCount retCount : Nat) (irSpec : IRCallSpec),
    liveOff off →
    P irSpec → symSigs[symId]? = some (sigTarget, argCount, retCount) →
    effectiveCallTarget target addend = sigTarget →
    validCallAddend target addend = true →
    (∃ r, relocSiteAt atom.relocs off = some r ∧ r.kind = .jump26 ∧ r.addend = addend ∧ r.target = target) →
    argCount ≤ 8 → retCount ≤ 2 →
    pl.isUndefWeakTarget target = false ∧
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
      AbiCallOk onExit (pl.callTargetAddend atom.id off target addend) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
    relocSiteAt atom.relocs off = none →
    off % 4 = 0 → off + 4 ≤ atom.bytes.length →
    (∃ imm, Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm)) →
    argCount ≤ 8 → retCount ≤ 2 →
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ maxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount))) ∧
  (∀ (off : Nat) (argCount retCount : Nat) (irSpec : IRCallSpec),
    P irSpec → symSigs[symId]? = some (.atom atom.id 0, argCount, retCount) →
    relocSiteAt atom.relocs off = none →
    argCount ≤ 8 → retCount ≤ 2 →
    ∃ abiSpec : AbiSpec, abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ tailMaxCalleeStack ∧
      AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor ∧
      (∀ rb argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → irSpec.pre argVals ⊢ abiSpec.pre rb) ∧
      (∀ rb rb' argVals, valsMatchCallArgsBy (sretSyms.contains symId) rb argCount argVals → CalleeSavedPreservedFor flavor rb rb' →
        abiSpec.post rb rb' ⊢ irSpec.post argVals (readCallRetVals rb' retCount)))

/-- Lift any unconditional `CalleeEntryOkTail` into `CalleeEntryOkTailOn` for any `liveOff`. -/
theorem CalleeEntryOkTail.toOn {symId : SymId} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    (liveOff : Nat → Prop)
    (h : CalleeEntryOkTail onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P sretSyms flavor) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  ⟨fun off sigTgt tgt addend ac rc irSpec _ => h.1 off sigTgt tgt addend ac rc irSpec,
   fun off sigTgt tgt addend ac rc irSpec _ => h.2.1 off sigTgt tgt addend ac rc irSpec,
   h.2.2.1, h.2.2.2⟩

/-- Lift `CalleeEntryOkOn` into `CalleeEntryOkTailOn` when `maxCalleeStack ≤ tailMaxCalleeStack`. -/
theorem CalleeEntryOkOn.toTail {symId : SymId} {P : IRCallSpec → Prop}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (hle : maxCalleeStack ≤ tailMaxCalleeStack)
    (h : CalleeEntryOkOn onExit atom pl ctx maxCalleeStack symSigs symId P liveOff sretSyms flavor) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  ⟨fun _ _ _ _ _ _ _ hlive hP hsig heff hva hrel harg hret => by
     rcases hrel with ⟨r, hr, hk, ha, ht⟩
     exact calleeEntryOkOn_call26 h hlive hP hsig heff hva ⟨r, hr, Or.inl hk, ha, ht⟩ harg hret,
   fun _ _ _ _ _ _ _ hlive hP hsig heff hva hrel harg hret => by
     rcases hrel with ⟨r, hr, hk, ha, ht⟩
     obtain ⟨hndef, abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
       calleeEntryOkOn_call26 h hlive hP hsig heff hva ⟨r, hr, Or.inr hk, ha, ht⟩ harg hret
     exact ⟨hndef, abiSpec, hx30, Nat.le_trans hneed hle, hok, hpre, hpost⟩,
   fun _ _ _ _ hP hsig hnone _ _ _ harg hret =>
     calleeEntryOkOn_selfCall h hP hsig hnone harg hret,
   fun _ _ _ _ hP hsig hnone harg hret => by
     obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
       calleeEntryOkOn_selfCall h hP hsig hnone harg hret
     exact ⟨abiSpec, hx30, Nat.le_trans hneed hle, hok, hpre, hpost⟩⟩

/-- Restrict `liveOff` on a `CalleeEntryOkTailOn`. -/
theorem CalleeEntryOkTailOn.mono_liveOff {symId : SymId} {P : IRCallSpec → Prop}
    {tailMaxCalleeStack : Nat} {liveOff1 liveOff2 : Nat → Prop}
    (hmono : ∀ off, liveOff2 off → liveOff1 off)
    (h : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff1 sretSyms flavor) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff2 sretSyms flavor :=
  ⟨fun off sigTgt tgt addend ac rc irSpec hl => h.1 off sigTgt tgt addend ac rc irSpec (hmono off hl),
   fun off sigTgt tgt addend ac rc irSpec hl => h.2.1 off sigTgt tgt addend ac rc irSpec (hmono off hl),
   h.2.2.1, h.2.2.2⟩

/-- Data-symbol entry for `CalleeAbiEnvTailOn`. -/
theorem calleeEntryOkTailOn_data {symId : SymId} {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop} :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId (fun _ => False) liveOff sretSyms flavor :=
  ⟨fun _ _ _ _ _ _ _ _ h => False.elim h, fun _ _ _ _ _ _ _ _ h => False.elim h,
   fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩

/-- Discharge `CalleeEntryOkTailOn` with zero veneer obligations whenever every spec matching `P`
    has a `False` precondition. -/
theorem calleeEntryOkTailOn_falsePre {symId : SymId} {P : IRCallSpec → Prop}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (hfalse : ∀ irSpec, P irSpec → ∀ args, irSpec.pre args ⊢ ⌜False⌝)
    (hndef : ∀ target ac rc, symSigs[symId]? = some (target, ac, rc) →
      pl.isUndefWeakTarget target = false := by
        intro target _ _ h
        first
        | (cases h; rfl)
        | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; rfl)) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  (calleeEntryOkTail_falsePre hfalse hndef).toOn liveOff

/-- Live-site-gated tail-only `.jump26` callee entry. -/
theorem calleeEntryOkTailOn_abi_target {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoCall26 : ∀ r ∈ atom.relocs, liveOff r.offset → r.target = target → r.kind ≠ .call26)
    (hnoSelf : target ≠ .atom atom.id 0 := by decide)
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → r.kind = .jump26 → r.target = target →
      pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor := by
  refine ⟨fun off stgt tgt addend ac rc irSpec hlive _ hsig' heff hva hrel _ _ => ?_,
    fun off stgt tgt addend ac rc irSpec hlive hP hsig' heff hva hrel _ _ => ?_,
    fun _ _ _ _ _ hsig' _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ hsig' _ _ _ => ?_⟩
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
    rcases hrel with ⟨r, hr, hk, _, ht⟩
    have hoff : r.offset = off := relocSiteAt_offset hr
    exact False.elim (hnoCall26 r (List.mem_of_find?_eq_some hr) (hoff ▸ hlive) ht hk)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'; rcases hsig' with ⟨rfl, rfl, rfl⟩
    obtain ⟨ht_eq, rfl⟩ := effectiveCallTarget_eq_of_zero heff hva hz
    subst tgt
    obtain ⟨abiSpec, rfl, honly, hstack, habi⟩ := hok irSpec hP
    rcases hrel with ⟨r, hr, hk, _, ht⟩
    have hoff : r.offset = off := relocSiteAt_offset hr
    have hct : pl.callTargetAddend atom.id off target 0 = pl.targetBase target := by
      rw [← hoff] at hlive ⊢
      simp [LinkPlacement.callTargetAddend, LinkPlacement.resolveTarget,
        hnoVen r (List.mem_of_find?_eq_some hr) hlive hk ht]
    refine ⟨hndef, abiSpec, honly.frameX30 harg, hstack, by rwa [hct],
      fun _ _ h => abiCallPre_entails_of_only honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h),
      fun _ _ _ h _ => abiCallPost_entails_of_only hret honly (by rw [valsMatchCallArgsBy, hnotSret] at h; exact h)⟩
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
    exact False.elim (hnoSelf hsig'.1)
  · rw [hsig] at hsig'; simp only [Option.some.injEq, Prod.mk.injEq] at hsig'
    exact False.elim (hnoSelf hsig'.1)

/-- Live-site-gated tail-only `.jump26` `.sym` callee entry. -/
theorem calleeEntryOkTailOn_abi {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → r.kind = .jump26 →
      r.target = .sym symName false → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hnoCall26 : ∀ r ∈ atom.relocs, liveOff r.offset → r.target = .sym symName false → r.kind ≠ .call26)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkTailOn_abi_target hsig hnoCall26 (by intro h; cases h) hnoVen hok harg hret rfl hnotSret rfl

/-- Live-site-gated tail-only `.jump26` `.atom` callee entry. -/
theorem calleeEntryOkTailOn_abi_atom {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOff : Nat → Prop}
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ r ∈ atom.relocs, liveOff r.offset → r.kind = .jump26 →
      r.target = .atom calleeId 0 → pl.veneerAt atom.id r.offset = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hnoCall26 : ∀ r ∈ atom.relocs, liveOff r.offset → r.target = .atom calleeId 0 → r.kind ≠ .call26)
    (hnoSelf : TargetRef.atom calleeId 0 ≠ .atom atom.id 0 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P liveOff sretSyms flavor :=
  calleeEntryOkTailOn_abi_target hsig hnoCall26 hnoSelf hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    harg hret rfl hnotSret rfl

/-- Live-offset-filtered variant of `calleeEntryOkTailOn_abi_target`. -/
theorem calleeEntryOkTailOn_abi_target_atOffsets {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (target, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.targetBase target) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.kind = .jump26 →
      r.target = target → r.offset ∈ offs := by decide)
    (hnoCall26 : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.target = target → r.kind ≠ .call26 := by decide)
    (hnoSelf : target ≠ .atom atom.id 0 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hndef : pl.isUndefWeakTarget target = false := by first | rfl | decide)
    (hnotSret : sretSyms.contains symId = false := by decide)
    (hz : isZeroOffTarget target = true := by rfl) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P
      (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkTailOn_abi_target hsig hnoCall26 hnoSelf
    (fun r hr hlive hkind htgt => hnoVen r.offset (hrelocs r hr hlive hkind htgt))
    hok harg hret hndef hnotSret hz

/-- Live-offset-filtered variant of `calleeEntryOkTailOn_abi` for `.sym symName false` tail callees. -/
theorem calleeEntryOkTailOn_abi_atOffsets {symId : SymId} {symName : String}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.sym symName false, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.symAddr symName) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.kind = .jump26 →
      r.target = .sym symName false → r.offset ∈ offs := by decide)
    (hnoCall26 : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.target = .sym symName false → r.kind ≠ .call26 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P
      (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkTailOn_abi_target_atOffsets offs hsig hnoVen hok hrelocs hnoCall26
    (by intro h; cases h) harg hret rfl hnotSret rfl

/-- Live-offset-filtered variant of `calleeEntryOkTailOn_abi_atom` for `.atom calleeId 0` tail callees. -/
theorem calleeEntryOkTailOn_abi_atom_atOffsets {symId : SymId} {calleeId : AtomId}
    {argCount retCount : Nat} {P : IRCallSpec → Prop} {tailMaxCalleeStack : Nat}
    {liveOffs : List Nat} (offs : List Nat)
    (hsig : symSigs[symId]? = some (.atom calleeId 0, argCount, retCount))
    (hnoVen : ∀ off ∈ offs, pl.veneerAt atom.id off = none)
    (hok : ∀ irSpec, P irSpec → ∃ abiSpec : AbiSpec,
      irSpec = abiCallSpec argCount retCount abiSpec ∧ OnlyArgsRets argCount retCount abiSpec ∧
      abiSpec.stackNeed ≤ tailMaxCalleeStack ∧ AbiCallOk onExit (pl.atomAddr calleeId) ctx abiSpec flavor)
    (hrelocs : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.kind = .jump26 →
      r.target = .atom calleeId 0 → r.offset ∈ offs := by decide)
    (hnoCall26 : ∀ r ∈ atom.relocs, r.offset ∈ liveOffs → r.target = .atom calleeId 0 → r.kind ≠ .call26 := by decide)
    (hnoSelf : TargetRef.atom calleeId 0 ≠ .atom atom.id 0 := by decide)
    (harg : argCount ≤ 8 := by decide) (hret : retCount ≤ 2 := by decide)
    (hnotSret : sretSyms.contains symId = false := by decide) :
    CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs symId P
      (· ∈ liveOffs) sretSyms flavor :=
  calleeEntryOkTailOn_abi_target_atOffsets offs hsig hnoVen
    (fun irSpec hP => let ⟨abiSpec, h1, h2, h3, habi⟩ := hok irSpec hP; ⟨abiSpec, h1, h2, h3, (targetBase_atom_zero pl calleeId).symm ▸ habi⟩)
    hrelocs hnoCall26 hnoSelf harg hret rfl hnotSret rfl

theorem calleeAbiEnvTailOn_ofList {specs : List (IRCallSpec → Prop)}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (hall : ∀ i P, specs[i]? = some P →
      CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs i P liveOff sretSyms flavor) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  ⟨fun off symId sigTgt tgt addend ac rc irSpec hlive hcall hsig heff hva hrel harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).1 off sigTgt tgt addend ac rc irSpec hlive hP hsig heff hva hrel harg hret,
   fun off symId sigTgt tgt addend ac rc irSpec hlive hcall hsig heff hva hrel harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.1 off sigTgt tgt addend ac rc irSpec hlive hP hsig heff hva hrel harg hret,
   fun _ _ _ _ hsig => symAddrOfSigs_eq hsig,
   fun off symId ac rc irSpec hcall hsig hnone halign hbound hbl harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.2.1 off ac rc irSpec hP hsig hnone halign hbound hbl harg hret,
   fun off symId ac rc irSpec hcall hsig hnone harg hret => by
     obtain ⟨P, hget, hP⟩ := calleePredAt_eq_some hcall
     exact (hall symId P hget).2.2.2 off ac rc irSpec hP hsig hnone harg hret⟩

/-- Positional list of `CalleeEntryOkTailOn` obligations aligned 1-to-1 with `specs` starting at `base`. -/
@[expose] def CalleeEntriesOkTailOn (onExit : ProcessOutcome → Prop) (atom : CodeAtom) (pl : LinkPlacement)
    (ctx : SepProp) (maxCalleeStack tailMaxCalleeStack : Nat) (symSigs : List (TargetRef × Nat × Nat))
    (liveOff : Nat → Prop) (sretSyms : List SymId) (flavor : AbiFlavor) (base : Nat) :
    List (IRCallSpec → Prop) → Prop
  | [] => True
  | P :: rest =>
      CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs base P liveOff sretSyms flavor ∧
      CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor (base + 1) rest

theorem calleeEntriesOkTailOn_nil {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop} {base : Nat} :
    CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor base [] :=
  trivial

theorem calleeEntriesOkTailOn_cons {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop} {base : Nat}
    {P : IRCallSpec → Prop} {rest : List (IRCallSpec → Prop)}
    (h : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs base P liveOff sretSyms flavor)
    (hrest : CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor (base + 1) rest) :
    CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor base (P :: rest) :=
  ⟨h, hrest⟩

private theorem calleeEntriesOkTailOn_getElem? {specs : List (IRCallSpec → Prop)}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop} :
    ∀ {base i : Nat} {P : IRCallSpec → Prop},
      CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor base specs →
      specs[i]? = some P →
      CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs (base + i) P liveOff sretSyms flavor := by
  induction specs with
  | nil => intro _ _ _ _ h; cases h
  | cons Q rest ih =>
      intro base i P ⟨hQ, hrest⟩ hget
      cases i with
      | zero => cases hget; exact hQ
      | succ j =>
          have h := ih hrest hget
          rwa [show base + (j + 1) = (base + 1) + j by omega]

theorem calleeAbiEnvTailOn_ofEntries {specs : List (IRCallSpec → Prop)}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h : CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor 0 specs) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofList fun i P hget => by simpa using calleeEntriesOkTailOn_getElem? h hget

/-- Build a `CalleeAbiEnvTailOn` (e.g. with `liveOff := (· ∈ liveOffs)`) from positional
    `CalleeEntriesOkTailOn` obligations. -/
theorem calleeAbiEnvTailOn_of_entries {specs : List (IRCallSpec → Prop)}
    {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h : CalleeEntriesOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs liveOff sretSyms flavor 0 specs) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs specs) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofEntries h

theorem calleeAbiEnvTailOn_empty {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop} :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvEmpty pl symSigs) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofList fun _ _ h => by cases h

theorem calleeAbiEnvTailOn_1 {P0} {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 liveOff sretSyms flavor) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0]) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofEntries ⟨h0, trivial⟩

theorem calleeAbiEnvTailOn_2 {P0 P1} {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 liveOff sretSyms flavor) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1]) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofEntries ⟨h0, h1, trivial⟩

theorem calleeAbiEnvTailOn_3 {P0 P1 P2} {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 liveOff sretSyms flavor)
    (h2 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 2 P2 liveOff sretSyms flavor) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1, P2]) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofEntries ⟨h0, h1, h2, trivial⟩

theorem calleeAbiEnvTailOn_4 {P0 P1 P2 P3} {tailMaxCalleeStack : Nat} {liveOff : Nat → Prop}
    (h0 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 0 P0 liveOff sretSyms flavor)
    (h1 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 1 P1 liveOff sretSyms flavor)
    (h2 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 2 P2 liveOff sretSyms flavor)
    (h3 : CalleeEntryOkTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs 3 P3 liveOff sretSyms flavor) :
    CalleeAbiEnvTailOn onExit atom pl ctx maxCalleeStack tailMaxCalleeStack symSigs
      (calleeEnvOfList pl symSigs [P0, P1, P2, P3]) liveOff sretSyms flavor :=
  calleeAbiEnvTailOn_ofEntries ⟨h0, h1, h2, h3, trivial⟩

end CalleeBuildersOn

/-- Build a `CalleeAbiEnvOn` for an arbitrary-length `calleeEnvOfList` from positional
    `CalleeEntryOkOn` witnesses `[h0, h1, ...]`. -/
syntax "callee_abi_env_on" "[" term,* "]" : term
/-- Build a `CalleeAbiEnvTailOn` for an arbitrary-length `calleeEnvOfList` from positional
    `CalleeEntryOkTailOn` witnesses `[h0, h1, ...]`. -/
syntax "callee_abi_env_tail_on" "[" term,* "]" : term

macro_rules
  | `(callee_abi_env_on [$hs:term,*]) => do
      let chain ← hs.getElems.toList.foldrM
        (fun h acc => `(VDec.Lift.calleeEntriesOkOn_cons $h $acc))
        (← `(VDec.Lift.calleeEntriesOkOn_nil))
      `(VDec.Lift.calleeAbiEnvOn_of_entries $chain)
  | `(callee_abi_env_tail_on [$hs:term,*]) => do
      let chain ← hs.getElems.toList.foldrM
        (fun h acc => `(VDec.Lift.calleeEntriesOkTailOn_cons $h $acc))
        (← `(VDec.Lift.calleeEntriesOkTailOn_nil))
      `(VDec.Lift.calleeAbiEnvTailOn_of_entries $chain)

/-! ### Live-Site-Gated (`*_on`) & Dead-Block-Exempt (`*_deadBlocks`) ABI Soundness Bridges -/

section SoundWrappersOn
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (callees : CalleeEnv) (abiSpec : AbiSpec)
  (argCount retCount : Nat) {entryBin : FnBlockInHint} {flavor : AbiFlavor}

/-- Live-site-gated variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Live-site-gated variant of `liftFnAtom_abi_sound_alloca`. -/
theorem liftFnAtom_abi_sound_alloca_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

/-- Live-site-gated variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_alloca_bounds_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Live-site-gated persistent-context variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_alloca_bounds_ctx_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sound_alloca_bounds_on atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      (honly.frame_pre ctx) hcallees (irFnOkWith_abiCallSpec_ctx hok) hret hnonnull hcallAddr)

/-- Live-site-gated `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_on (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_on atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Live-site-gated persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx_on (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_ctx_on atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Live-site-gated variant of `liftFnAtom_abi_sret_sound`. -/
theorem liftFnAtom_abi_sret_sound_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_on atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hcallAddr

/-- Live-site-gated variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_on atom m hints fn callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Live-site-gated persistent-context variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_ctx_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  abiCallOk_conseq_ctx
    (spec := { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post })
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl)
    (liftFnAtom_abi_sret_sound_alloca_bounds_on atom m hints fn callees
      { stackNeed := abiSpec.stackNeed, pre := fun rb => ctx ∗ abiSpec.pre rb, post := abiSpec.post }
      argCount retCount hctx hdec hall64 hentryBin hlocs hrets hstack
      (honly.frame_pre ctx) hcallees (irFnOkWith_abiCallSpecSret_ctx hok) hret hnonnull hcallAddr)

/-- Live-site-gated `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_on (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_on atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Live-site-gated persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx_on (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx fn callees (abiCallSpecSret argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_ctx_on atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Live-site-gated variant of `liftFnAtom_abi_sound_tail`. -/
theorem liftFnAtom_abi_sound_tail_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Live-site-gated tail-call-aware variant of `liftFnAtom_abi_sound_alloca`. -/
theorem liftFnAtom_abi_sound_alloca_tail_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

/-- Live-site-gated GOT-aware variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_got_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_got_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Live-site-gated stack-alloca-aware GOT variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_alloca_got_on (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca fn callees (abiCallSpec argCount retCount abiSpec)) (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_got_on atom m hints fn callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

end SoundWrappersOn

section SoundWrappersDeadBlocks
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (deadBids : List BlockId)
  (callees : CalleeEnv) (abiSpec : AbiSpec) (argCount retCount : Nat)
  {entryBin : FnBlockInHint} {flavor : AbiFlavor}

/-- Dead-block-exempt variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_abi_sound_alloca`. -/
theorem liftFnAtom_abi_sound_alloca_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_alloca_bounds_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Dead-block-exempt persistent-context variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_alloca_bounds_ctx_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_ctx_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees abiSpec argCount retCount hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_deadBlocks (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_deadBlocks atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn deadBids callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_ctx_deadBlocks (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sound_alloca_bounds_ctx_deadBlocks atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn deadBids callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_abi_sret_sound`. -/
theorem liftFnAtom_abi_sret_sound_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_deadBlocks atom m hints fn deadBids callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_deadBlocks atom m hints fn deadBids callees (abiCallSpecSret argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only_sret hlocs hrets hstack honly hret) hok hnonnull hcallAddr

/-- Dead-block-exempt persistent-context variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_alloca_bounds_ctx_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx (fn.markDeadBlocks deadBids) callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_ctx_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees abiSpec argCount retCount hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_deadBlocks (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_deadBlocks atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn deadBids callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt persistent-context `maxCalleeStack`-overriding variant of `liftFnAtom_abi_sret_sound_alloca_bounds`. -/
theorem liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_ctx_deadBlocks (mcs : Nat)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl) (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocsSret argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + mcs := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRetsSret argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx mcs m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAllocaBoundsCtx ctx (fn.markDeadBlocks deadBids) callees (abiCallSpecSret argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := mcs } : FrameLayout).allAllocasNonNull = true :=
      by first
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega)
        | decide)
    (hcallAddr : CalleeAddrOk onExit ctx mcs callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_abi_sret_sound_alloca_bounds_ctx_deadBlocks atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    fn deadBids callees abiSpec argCount retCount hctx (checkFnDecompiled_withMaxCalleeStack mcs hdec)
    (allBlockIn64_withMaxCalleeStack mcs hall64) hentryBin hlocs hrets hstack honly hcallees hok hret hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_abi_sound_tail`. -/
theorem liftFnAtom_abi_sound_tail_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Dead-block-exempt tail-call-aware variant of `liftFnAtom_abi_sound_alloca`. -/
theorem liftFnAtom_abi_sound_alloca_tail_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

/-- Dead-block-exempt GOT-aware variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_got_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_got_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok hcallAddr

/-- Dead-block-exempt stack-alloca-aware GOT variant of `liftFnAtom_abi_sound`. -/
theorem liftFnAtom_abi_sound_alloca_got_deadBlocks (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true) (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount) (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees (abiCallSpec argCount retCount abiSpec))
    (hret : retCount ≤ 2 := by decide)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_got_deadBlocks atom m hints fn deadBids callees (abiCallSpec argCount retCount abiSpec) abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees (fnAbiBridge_of_only hlocs hrets hstack honly hret) hok halign hnonnull hcallAddr

end SoundWrappersDeadBlocks

end VDec.Lift
