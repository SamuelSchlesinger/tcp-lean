/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import VerifiedLibraries.MuslRust.Proofs.Contracts
meta import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
meta import VerifiedLibraries.MuslRust.Proofs.Pure.Mem

/-!
# `memset` (`MuslRust` AArch64 `src/string/aarch64/memset.S` Proof)

Verifies `memsetAtom` (`260` B, `stackNeed := 0`) across all size paths (`n = 0`, `1 ≤ n ≤ 3`,
`4 ≤ n ≤ 7`, `8 ≤ n ≤ 15`, `16 ≤ n ≤ 31`, `32 ≤ n ≤ 63`, `64 ≤ n ≤ 96`, and `n ≥ 97` including
both the `val == 0 ∧ n ≥ 160` `DCZID_EL0` + `64`-byte `dc zva` loop and the 16-byte-aligned
`stp q0, q0` loop) against `memsetUninitSpec` and `memsetSpec`, and registers `@[fn_spec "memset"]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust.MemsetTac

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust
open VerifiedLibraries.MuslRust.Pure

/-! ## 1. Parameterized Destination Fill Prefix (`FillPrefix`) & Store Steppers -/

/-- Destination sub-buffer `[dst, dst + m)` whose first `k` bytes (`k ≤ m`) hold
    `List.replicate k b` and whose remaining `m - k` bytes are `ptsToUninit`. -/
@[expose] def FillPrefix (dst : BitVec 64) (b : BitVec 8) (m k : Nat) : SepProp :=
  ptsTo dst .full (List.replicate k b) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)

theorem fillPrefix_zero (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    ptsToUninit dst m = FillPrefix dst b m 0 := by
  unfold FillPrefix
  simp only [List.replicate_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem fillPrefix_full (dst : BitVec 64) (b : BitVec 8) (m : Nat) :
    FillPrefix dst b m m = ptsTo dst .full (List.replicate m b) := by
  unfold FillPrefix
  simp only [Nat.sub_self, ptsToUninit_zero, sepConj_emp]

/-- Unified destination fill step over `FillPrefix dst b m k`: writing `newBs = List.replicate W b`
    at `addr = dst + BitVec.ofNat 64 offSlice` with `offSlice ≤ k` and `offSlice + W ≤ m`
    advances `k` to `Nat.max k (offSlice + W)`. -/
private theorem step_atom_fill_chunk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement} {off : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc dst addr : BitVec 64}
    {b : BitVec 8} {newBs : List (BitVec 8)} {m k offSlice W : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : ObjLink.relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hnew : newBs = List.replicate W b)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ FillPrefix dst b m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ FillPrefix dst b m k ∗ R) post := by
  have hnew_len : newBs.length = W := by rw [hnew, List.length_replicate]
  by_cases hinside : offSlice + W ≤ k
  · have hmax : max k (offSlice + W) = k := by omega
    unfold FillPrefix
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsTo dst .full (List.replicate k b) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 k) (m - k) ∗ R)) (by sep_cancel) ?_
    have hslice_bnd : offSlice + newBs.length ≤ (List.replicate k b).length := by
      rw [hnew_len, List.length_replicate]; exact hinside
    refine step_atom_memWrite_slice_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hslice_bnd ?_
    rw [hnew, writeSlice_replicate_eq b hinside]
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold FillPrefix; sep_cancel
  · have hk_lt : k ≤ offSlice + W := by omega
    have hmax : max k (offSlice + W) = offSlice + W := by omega
    have hcarve :
        (ctx ∗ regsOwn rb ∗ FillPrefix dst b m k ∗ R) ⊢
        |==> (ctx ∗ regsOwn rb ∗
          ptsTo dst .full (List.replicate offSlice b) ∗
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R) := by
      unfold FillPrefix
      have htake_rep : (List.replicate k b).take offSlice = List.replicate offSlice b := by
        rw [List.take_replicate, Nat.min_eq_left hoff_le_k]
      have hk_add : (dst + BitVec.ofNat 64 k) + BitVec.ofNat 64 ((offSlice + W) - k) =
          dst + BitVec.ofNat 64 (offSlice + W) := by
        rw [AtomSep.atomAddr_add_off_add, show k + (offSlice + W - k) = offSlice + W by omega]
      have hrem_sub : (m - k) - ((offSlice + W) - k) = m - (offSlice + W) := by omega
      have hsplit_rep :
          ptsTo dst .full (List.replicate k b) ⊢
          |==> (ptsTo dst .full ((List.replicate k b).take offSlice) ∗
                ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice)) := by
        sep_frame
      rw [← htake_rep, ← hk_add, ← hrem_sub]
      sep_frame
    have hu_merge :
        (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) =
        ptsToUninit (dst + BitVec.ofNat 64 offSlice) W := by
      symm
      conv => lhs; rw [show W = (k - offSlice) + ((offSlice + W) - k) by omega]
      rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
          show offSlice + (k - offSlice) = k by omega]
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb ∗ ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗
        (ptsTo dst .full (List.replicate offSlice b) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R))
      (Entails.trans hcarve (bupd_mono (by rw [hu_merge]; sep_cancel))) ?_
    refine step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hnew_len ?_
    have hpts_recomb :
        (ptsTo dst .full (List.replicate offSlice b) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full newBs) =
        ptsTo dst .full (List.replicate (offSlice + W) b) := by
      rw [hnew]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := List.replicate offSlice b) (bs2 := List.replicate W b)
        (by simp only [List.length_replicate]; omega)
      simp only [List.length_replicate, List.replicate_append_replicate] at happ
      exact happ.symm
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold FillPrefix; rw [← hpts_recomb]; sep_cancel

private theorem mapSimdLanes_dup_eq (b : BitVec 8) :
    (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) = dupByte128 b := by
  have h16 : (mapSimdLanes true 8 0#128 fun _ => b.zeroExtend 128) =
      Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
        let outLane := b.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold mapSimdLanes
    simp only [↓reduceIte, Nat.reduceDiv, Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]; rfl
  rw [h16]
  exact forall_bv8 (fun x =>
    Id.run (forIn (List.range' 0 16 1) 0#128 (fun i acc =>
      let outLane := x.zeroExtend 128 &&& ((1#128 <<< 8) - 1#128)
      Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) = dupByte128 x) (by decide) b

private theorem dupV0_eq (w : BitVec 64) :
    (mapSimdLanes true 8 0#128 fun _ => BitVec.zeroExtend 128 w &&& 255#128) =
      dupByte128 (w.truncate 8) := by
  simp only [zeroExtend128_and_255_eq]; exact mapSimdLanes_dup_eq (w.truncate 8)

private theorem getSimdLane_dupByte128_0 (b : BitVec 8) :
    (getSimdLane (dupByte128 b) 64 0).truncate 64 = dupByte64 b :=
  forall_bv8 (fun x => (getSimdLane (dupByte128 x) 64 0).truncate 64 = dupByte64 x) (by decide) b

theorem step_memset_store {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Instr}
    {pc nextPc dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {b : BitVec 8} {newBs : List (BitVec 8)} {m k : Nat}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memsetAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memsetAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memsetAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + m ≤ 2 ^ 64)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hnew : newBs = List.replicate W b)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb' ∗
        FillPrefix dst b m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗
        FillPrefix dst b m k ∗ R) post := by
  rw [hpc0]
  exact step_atom_fill_chunk (ctx := CodeAtomLoaded memsetAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl
    hdec hsp heval haddr hnew hdst_bound hk_le hoff_le_k hbnd hcont

theorem step_memset_store_uninit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Instr}
    {pc nextPc dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {b : BitVec 8} {newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memsetAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memsetAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memsetAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hnew : newBs = List.replicate W b)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb' ∗
        ptsTo (dst + BitVec.ofNat 64 offSlice) .full (List.replicate W b) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗
        ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗ R) post := by
  rw [hpc0]
  have hnew_len : newBs.length = W := by rw [hnew, List.length_replicate]
  refine step_atom_memWrite_uninit_exact_noReloc (ctx := CodeAtomLoaded memsetAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl
    hdec hsp heval haddr hnew_len ?_
  rw [hnew]
  exact hcont

theorem step_memset_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {b : BitVec 8} {n : Nat}
    {off : Nat} {inst : Instr} {pc : BitVec 64} {rb rb' : MachineRegs}
    (hpc0 : pc = pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memsetAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memsetAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memsetAtom.bytes off) = some inst)
    (heval : evalPureInstr? (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 off) inst rb' =
      some (rb'.x30, rb'))
    (hx30 : rb'.x30 = rb.x30)
    (hcs : CalleeSavedPreserved rb rb')
    (hcont : rb'.x0 = rb.x0) :
    Reaches onExit pc
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb' ∗
        ptsTo rb.x0 .full (List.replicate n b) ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb'', ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full (List.replicate n b) ∗ ⌜rb''.x0 = rb.x0⌝)) := by
  rw [hpc0]
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded memsetAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec heval ?_
  rw [hx30]
  refine Reaches.ret rfl hcs ?_
  rw [hcont]
  sep_frame

end VerifiedLibraries.MuslRust.MemsetTac

end

public meta section

namespace VerifiedLibraries.MuslRust.MemsetTac

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.ObjLink AtomSep.SymExecImpl VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure

def decodeMemsetAt (off : Nat) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  withStepperRecDepth do
    let atomC := mkConst ``memsetAtom
    let bytesExpr := mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomC
    let relocsExpr := mkApp (mkConst ``ObjLink.CodeAtom.relocs) atomC
    let offLit := mkNatLit off
    let hAlign ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) bv8Type bytesExpr
    let hLen260 ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 260))
      (← mkEq lenExpr (mkNatLit 260))
    let hBound260 ← mkDecideProof
      (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], mkNatLit 260])
    let hBound ← mkEqMP (← mkCongrArg (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4]])
      (← mkEqSymm hLen260)) hBound260
    let optRelTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let noneRel := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optRelTy noneRel)
      (← mkEq (mkApp2 (mkConst ``ObjLink.relocSiteAt) relocsExpr offLit) noneRel)
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr offLit
    let some wVal ← evalClosedBitVecNat? 32 w0
      | throwError "memset: failed to read word at {off}"
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wVal.toNat)
    let hw ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Type wLit) (← mkEq w0 wLit)
    let decLitCall := mkApp (mkConst ``Arm64.decode) wLit
    let decW ← whnf decLitCall
    unless decW.isAppOfArity ``Option.some 2 do
      throwError "memset: failed to decode word at {off}"
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let optInstTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
    let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstTy someInst)
      (← mkEq decLitCall someInst)
    let hDec ← mkEqTrans (← mkCongrArg (mkConst ``Arm64.decode) hw) hDecLit
    return (instExpr, hAlign, hBound, hNone, hDec)

def parseMemsetGoal (mvarId : MVarId) (off : Nat) :
    MetaM (Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do
      throwError "memset: expected Reaches goal"
    let pcOrig := gTy.getArg! 1
    let pre := (gTy.getArg! 2).cleanupAnnotations
    let pl := (pre.getArg! 0).cleanupAnnotations.getArg! 1
    let r1 := (pre.getArg! 1).cleanupAnnotations
    let rb := (r1.getArg! 0).cleanupAnnotations.getArg! 0
    let baseExpr := mkApp2 (mkConst ``ObjLink.LinkPlacement.atomAddr) pl
      (mkApp (mkConst ``ObjLink.CodeAtom.id) (mkConst ``memsetAtom))
    let targetPc ← mkAppM ``HAdd.hAdd
      #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hPc0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type targetPc)
      (← mkEq pcOrig targetPc)
    return (baseExpr, targetPc, hPc0, rb)

def applyMemsetThm (mvarId : MVarId) (thmName : Name)
    (namedArgs : Array (Name × Expr)) : MetaM (List (Name × MVarId) × MVarId) :=
  mvarId.withContext do
    let info ← getConstInfo thmName
    let us ← mkFreshLevelMVarsFor info
    let cExpr := mkConst thmName us
    let thmType := info.instantiateTypeLevelParams us
    let (xs, bis, concl) ← forallMetaTelescope thmType
    let bNames := getForallBinderNames thmType xs.size
    let goalType ← instantiateMVars (← mvarId.getType)
    unless (← isDefEq concl goalType) do
      throwError "memset `{thmName}` conclusion mismatch:\n  concl: {← instantiateMVars concl}\n  goal:  {goalType}"
    for (nm, val) in namedArgs do
      for k in [0 : bNames.size] do
        if bNames[k]! == nm && !(← xs[k]!.mvarId!.isAssigned) then
          let xTy ← instantiateMVars (← xs[k]!.mvarId!.getType)
          let valTy ← instantiateMVars (← inferType val)
          unless (← isDefEq xTy valTy) do
            throwError "memset `{thmName}` arg `{nm}` mismatch:\n  expected: {xTy}\n  got:      {valTy}"
          xs[k]!.mvarId!.assign val
          break
    let mut sideGoals : List (Name × MVarId) := []
    let mut contGoal? : Option MVarId := none
    for k in [0 : xs.size] do
      let xm := xs[k]!.mvarId!
      if !(← xm.isAssigned) then
        let bn := if k < bNames.size then bNames[k]! else Name.anonymous
        if bn == `hcont then
          xm.setKind .syntheticOpaque
          contGoal? := some xm
        else if bis[k]!.isInstImplicit then
          xm.assign (← synthInstOrSepPers (← instantiateMVars (← xm.getType)))
        else
          xm.setKind .syntheticOpaque
          sideGoals := sideGoals ++ [(bn, xm)]
    mvarId.assign (← instantiateMVars (mkAppN cExpr xs))
    let some contGoal := contGoal?
      | throwError "memset `{thmName}` missing `hcont`"
    return (sideGoals, contGoal)

def closeMemsetSideGoals (w : Nat) (sideGoals : List (Name × MVarId)) (contGoal : MVarId)
    (restGoals : List MVarId) : TacticM Unit := do
  for (bn, sg) in sideGoals do
    if !(← sg.isAssigned) then
      setGoals [sg]
      if bn == `haddr then
        evalTactic (← `(tactic| first
          | with_reducible rfl
          | simp only [AtomSep.atomAddr_add_zero, BitVec.add_zero]
          | ((with_reducible apply and_not63_eq_self); assumption)
          | ((with_reducible apply add_folded_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_assoc_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply sub_low_add_lit) <;> omega)
          | ((with_reducible apply add_sub32_add_lit) <;> omega)
          | ((with_reducible apply add_off_add_lit); omega)))
      else if bn == `hdst_bound then
        evalTactic (← `(tactic| first | assumption | omega))
      else if bn == `hnew then
        if w == 1 then
          evalTactic (← `(tactic| exact encode_fill_b8 _))
        else if w == 2 then
          evalTactic (← `(tactic| exact encode_fill_h16 _))
        else if w == 4 then
          evalTactic (← `(tactic| exact encode_fill_w32 _))
        else if w == 8 then
          evalTactic (← `(tactic| exact encode_fill_x64 _))
        else if w == 16 then
          evalTactic (← `(tactic| exact encode_fill_q128 _))
        else if w == 32 then
          evalTactic (← `(tactic| exact encode_fill_pair_q128 _))
        else
          evalTactic (← `(tactic| (apply encode_fill_dc_zva; assumption)))
      else
        evalTactic (← `(tactic| omega))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "memset: unsolved side goal `{bn}`:\n{← ppGoal sg}"
  setGoals (contGoal :: restGoals)

scoped syntax (name := memsetStoreTac) "memset_store " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memsetStoreTac]
def evalMemsetStore : Tactic
  | `(tactic| memset_store $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb) ← parseMemsetGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemsetAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memset_store: evalMemWrite? failed at {off}"
        applyMemsetThm g ``step_memset_store
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemsetSideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memsetStoreUninitTac)
  "memset_store_uninit " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memsetStoreUninitTac]
def evalMemsetStoreUninit : Tactic
  | `(tactic| memset_store_uninit $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb) ← parseMemsetGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemsetAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memset_store_uninit: evalMemWrite? failed at {off}"
        applyMemsetThm g ``step_memset_store_uninit
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemsetSideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memsetRetTac) "memset_ret " num : tactic

@[scoped tactic memsetRetTac]
def evalMemsetRet : Tactic
  | `(tactic| memset_ret $offStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let allGoals ← liftMetaM <| withStepperRecDepth do
        let (_baseExpr, _targetPc, hPc0, _rb) ← parseMemsetGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemsetAt off
        let (sgs, lastGoal) ← applyMemsetThm g ``step_memset_ret
          #[(`off, mkNatLit off), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound),
            (`hnone, hNone), (`hdec, hDec)]
        return sgs ++ [(`hx0, lastGoal)]
      for (bn, sg) in allGoals do
        if !(← sg.isAssigned) then
          setGoals [sg]
          if bn == `hcs then
            evalTactic (← `(tactic|
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          else
            evalTactic (← `(tactic| rfl))
      setGoals restGoals
  | _ => throwUnsupportedSyntax

end VerifiedLibraries.MuslRust.MemsetTac

end

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.MemsetTac
open VerifiedLibraries.MuslRust.Pure

/-! ## 2. Small & Medium Size Cases (`1 .. 96`) -/

private theorem memset_case_1_3 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n : Nat) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 3) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0x44)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := dupByte64 (rb.x1.truncate 8), x2 := BitVec.ofNat 64 n,
                          x4 := rb.x0 + BitVec.ofNat 64 n, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 0 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  memset_store 0x44 0 1
  sym_branch hbit1
  · have hn1 := tbz1_true_eq1 hn_lo hn_hi hbit1; subst hn1
    rw [show max 0 (0 + 1) = 1 from rfl, fillPrefix_full]; memset_ret 0x50
  · have _ := tbz1_false_ge2 hn_lo hn_hi hbit1
    memset_store 0x4c (n - 2) 2
    rw [show max (max 0 (0 + 1)) ((n - 2) + 2) = n by omega, fillPrefix_full]; memset_ret 0x50

private theorem memset_case_4_7 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n : Nat) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64) (hn_lo : 4 ≤ n) (hn_hi : n ≤ 7) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0x34)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := dupByte64 (rb.x1.truncate 8), x2 := BitVec.ofNat 64 n,
                          x4 := rb.x0 + BitVec.ofNat 64 n, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 0 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  memset_store 0x34 0 4; memset_store 0x38 (n - 4) 4
  rw [show max (max 0 (0 + 4)) ((n - 4) + 4) = n by omega, fillPrefix_full]; memset_ret 0x3c

private theorem memset_case_8_15 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n : Nat) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64) (hn_lo : 8 ≤ n) (hn_hi : n ≤ 15) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0x20)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := dupByte64 (rb.x1.truncate 8), x2 := BitVec.ofNat 64 n,
                          x4 := rb.x0 + BitVec.ofNat 64 n, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 0 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  memset_store 0x20 0 8; memset_store 0x24 (n - 8) 8
  rw [show max (max 0 (0 + 8)) ((n - 8) + 8) = n by omega, fillPrefix_full]; memset_ret 0x28

private theorem memset_case_16_96 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n : Nat) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64)
    (hn_lo : 16 ≤ n) (hn_hi : n ≤ 96) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0x54)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x2 := BitVec.ofNat 64 n, x4 := rb.x0 + BitVec.ofNat 64 n,
                          pstate := psInit, simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 0 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  let b := rb.x1.truncate 8
  memset_store 0x54 0 16; rw [show max 0 (0 + 16) = 16 from rfl]; sym_branch hbit6
  · have hn64 : 64 ≤ n := tbnz6_true_ge64 hn_hi hbit6
    memset_store 0x70 16 16; memset_store 0x74 32 32; memset_store 0x78 (n - 32) 32
    rw [show max (max (max 16 (16 + 16)) (32 + 32)) ((n - 32) + 32) = n by omega, fillPrefix_full]
    memset_ret 0x7c
  · have hn63 : n ≤ 63 := tbnz6_false_le63 hn_hi hbit6
    by_cases hn32 : n ≤ 31
    · memset_store 0x5c (n - 16) 16; rw [show max 16 ((n - 16) + 16) = n by omega]; sym_branch hbit5
      · rw [fillPrefix_full]; memset_ret 0x6c
      · exfalso; have := tbz5_false_ge32 hn63 hbit5; omega
    · have hge32 : 32 ≤ n := by omega
      have hsplit_tail : FillPrefix rb.x0 b n 16 =
          (FillPrefix rb.x0 b (n - 16) 16 ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 (n - 16)) 16) := by
        unfold FillPrefix
        have hrem : n - 16 = (n - 32) + 16 := by omega
        conv => lhs; arg 2; rw [hrem, ptsToUninit_add (by omega)]
        rw [AtomSep.atomAddr_add_off_add, show 16 + (n - 32) = n - 16 by omega,
            show (n - 16) - 16 = n - 32 by omega]; sep_perm
      rw [hsplit_tail]
      refine Reaches.mono_pre (P' := CodeAtomLoaded memsetAtom pl ∗ regsOwn _ ∗
        ptsToUninit (rb.x0 + BitVec.ofNat 64 (n - 16)) 16 ∗
        (FillPrefix rb.x0 b (n - 16) 16 ∗ StackBelow rb.sp 0)) (by sep_cancel) ?_
      memset_store_uninit 0x5c (n - 16) 16; sym_branch hbit5
      · exfalso; have := tbz5_true_le31 hn63 hbit5; omega
      · by_cases hge48 : 48 ≤ n
        · refine Reaches.mono_pre (P' := CodeAtomLoaded memsetAtom pl ∗ regsOwn _ ∗
            FillPrefix rb.x0 b (n - 16) 16 ∗
            (ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) ∗
              StackBelow rb.sp 0)) (by sep_cancel) ?_
          have hdst_sub : rb.x0.toNat + (n - 16) ≤ 2 ^ 64 := by omega
          memset_store 0x64 16 16; memset_store 0x68 (n - 32) 16
          rw [show max (max 16 (16 + 16)) ((n - 32) + 16) = n - 16 by omega, fillPrefix_full]
          have hcomb : (ptsTo rb.x0 .full (List.replicate (n - 16) b) ∗
              ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b)) =
              ptsTo rb.x0 .full (List.replicate n b) := by
            have happ := ptsTo_append (addr := rb.x0) (dq := .full)
              (bs1 := List.replicate (n - 16) b) (bs2 := List.replicate 16 b)
              (by simp only [List.length_replicate]; omega)
            simp only [List.length_replicate, List.replicate_append_replicate,
              show (n - 16) + 16 = n by omega] at happ; exact happ.symm
          refine Reaches.mono_pre (P' := CodeAtomLoaded memsetAtom pl ∗ regsOwn _ ∗
            ptsTo rb.x0 .full (List.replicate n b) ∗ StackBelow rb.sp 0)
            (by rw [← hcomb]; sep_cancel) ?_
          memset_ret 0x6c
        · have hle47 : n ≤ 47 := by omega
          have hrep16 : List.replicate 16 b = List.replicate (48 - n) b ++ List.replicate (n - 32) b := by
            rw [List.replicate_append_replicate, show (48 - n) + (n - 32) = 16 by omega]
          have hpts_split : ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) =
              (ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ∗
                ptsTo (rb.x0 + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) := by
            conv => lhs; rw [hrep16]
            rw [ptsTo_append (by simp only [List.length_replicate]; omega),
                List.length_replicate, AtomSep.atomAddr_add_off_add,
                show (n - 16) + (48 - n) = 32 by omega]
          have hforget :
              (CodeAtomLoaded memsetAtom pl ∗
                regsOwn { rb with x2 := BitVec.ofNat 64 n, x4 := rb.x0 + BitVec.ofNat 64 n,
                                  pstate := psInit, simd := { rb.simd with v0 := dupByte128 b } } ∗
                ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate 16 b) ∗
                (FillPrefix rb.x0 b (n - 16) 16 ∗ StackBelow rb.sp 0)) ⊢
              |==> (CodeAtomLoaded memsetAtom pl ∗
                regsOwn { rb with x2 := BitVec.ofNat 64 n, x4 := rb.x0 + BitVec.ofNat 64 n,
                                  pstate := psInit, simd := { rb.simd with v0 := dupByte128 b } } ∗
                FillPrefix rb.x0 b 32 16 ∗
                (ptsTo (rb.x0 + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b) ∗
                  StackBelow rb.sp 0)) := by
            rw [hpts_split]; unfold FillPrefix
            have hu16 : ptsToUninit (rb.x0 + BitVec.ofNat 64 16) (32 - 16) =
                (ptsToUninit (rb.x0 + BitVec.ofNat 64 16) ((n - 16) - 16) ∗
                  ptsToUninit (rb.x0 + BitVec.ofNat 64 (n - 16)) (48 - n)) := by
              conv => lhs; rw [show 32 - 16 = ((n - 16) - 16) + (48 - n) by omega]
              rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
                  show 16 + ((n - 16) - 16) = n - 16 by omega]
            rw [hu16]
            have hf : ptsTo (rb.x0 + BitVec.ofNat 64 (n - 16)) .full (List.replicate (48 - n) b) ⊢
                |==> ptsToUninit (rb.x0 + BitVec.ofNat 64 (n - 16)) (48 - n) := by
              have hlen_f : (List.replicate (48 - n) b).length = 48 - n := List.length_replicate
              conv => rhs; arg 1; rw [← hlen_f]
              sep_frame
            sep_frame
          refine Reaches.bupd_left hforget ?_
          have hdst32 : rb.x0.toNat + 32 ≤ 2 ^ 64 := by omega
          memset_store 0x64 16 16; rw [show max 16 (16 + 16) = 32 from rfl, fillPrefix_full]
          have hcomb32 : (ptsTo rb.x0 .full (List.replicate 32 b) ∗
              ptsTo (rb.x0 + BitVec.ofNat 64 32) .full (List.replicate (n - 32) b)) =
              FillPrefix rb.x0 b n n := by
            rw [fillPrefix_full]
            have happ := ptsTo_append (addr := rb.x0) (dq := .full)
              (bs1 := List.replicate 32 b) (bs2 := List.replicate (n - 32) b)
              (by simp only [List.length_replicate]; omega)
            simp only [List.length_replicate, List.replicate_append_replicate,
              show 32 + (n - 32) = n by omega] at happ; exact happ.symm
          refine Reaches.mono_pre (P' := CodeAtomLoaded memsetAtom pl ∗ regsOwn _ ∗
            FillPrefix rb.x0 b n n ∗ StackBelow rb.sp 0) (by rw [← hcomb32]; sep_cancel) ?_
          memset_store 0x68 (n - 32) 16
          rw [show max n ((n - 32) + 16) = n by omega, fillPrefix_full]; memset_ret 0x6c

/-! ## 3. Large Size Case (`97 ≤ n`): `DCZID_EL0` / `dc zva` Loop & 16-Byte-Aligned `stp q0` Loop -/

private theorem memset_regular_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (extra curOff curRem k n : Nat)
    (x1Init x5Init : BitVec 64) (psInit : PState) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64)
    (hn_lt : n < 2 ^ 64) (hk_le : k ≤ n) (hcur_le_k : curOff ≤ k)
    (hsum : curOff + 64 + curRem = n)
    (hrem_lo : extra * 64 + 1 ≤ curRem) (hrem_hi : curRem ≤ (extra + 1) * 64) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0xe8)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := x1Init, x2 := BitVec.ofNat 64 curRem,
                          x3 := rb.x0 + BitVec.ofNat 64 curOff - 32#64, x4 := rb.x0 + BitVec.ofNat 64 n,
                          x5 := x5Init, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n k ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  induction extra generalizing curOff curRem k psInit with
  | zero =>
    memset_store 0xe8 curOff 32
    memset_store 0xec (curOff + 32) 32
    sym_steps 1
    sym_branch hhi
    · exfalso
      have := hi_true_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega
    · memset_store 0xf8 (n - 64) 32
      memset_store 0xfc (n - 32) 32
      rw [show max (max (max (max k (curOff + 32)) ((curOff + 32) + 32)) ((n - 64) + 32))
            ((n - 32) + 32) = n by omega, fillPrefix_full]
      memset_ret 0x100
  | succ extra ih =>
    memset_store 0xe8 curOff 32
    memset_store 0xec (curOff + 32) 32
    sym_steps 1
    sym_branch hhi
    · have hx2_step : BitVec.ofNat 64 curRem - 64#64 = BitVec.ofNat 64 (curRem - 64) :=
        bv64_ofNat_sub (by omega)
      rw [x3_step_64_sub32, hx2_step]
      norm_regs
      exact ih (curOff + 64) (curRem - 64)
        (max (max k (curOff + 32)) ((curOff + 32) + 32))
        (subPState (BitVec.ofNat 64 curRem) 64#64)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    · exfalso
      have := hi_false_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega

private theorem memset_regular_path {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n low16 : Nat) (x1Init x5Init : BitVec 64) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64)
    (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64)
    (hlow_eq : low16 = rb.x0.toNat % 16) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0xdc)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := x1Init, x2 := BitVec.ofNat 64 n,
                          x3 := rb.x0 - BitVec.ofNat 64 low16, x4 := rb.x0 + BitVec.ofNat 64 n,
                          x5 := x5Init, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 16 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have hlow_lt : low16 < 16 := by rw [hlow_eq]; exact Nat.mod_lt _ (by decide)
  have hm_le : n + low16 ≤ 2 ^ 64 := by rw [hlow_eq]; exact len_add_mod16_le_two_pow_64 hdst_bound
  sym_steps 3
  rw [end_sub_aligned_sub_const rb.x0 (hc := show 80 ≤ n + low16 by omega),
      sub_low16_sub16_eq rb.x0 (by omega)]
  norm_regs
  let rem := n + low16 - 80
  exact memset_regular_loop ((rem - 1) / 64) (16 - low16) rem 16 n x1Init x5Init psInit rb
    hdst_bound hn_lt (by omega) (by omega) (by omega) (by omega) (by omega)

private theorem memset_dczva_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (extra curOff curRem k n : Nat)
    (x1Init x5Init : BitVec 64) (psInit : PState) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64)
    (hn_lt : n < 2 ^ 64) (hb0 : rb.x1.truncate 8 = 0#8)
    (hk_le : k ≤ n) (hcur_le_k : curOff ≤ k)
    (hcur_mod : (rb.x0.toNat + curOff) % 64 = 0)
    (hsum : curOff + 64 + curRem = n)
    (hrem_lo : extra * 64 + 1 ≤ curRem) (hrem_hi : curRem ≤ (extra + 1) * 64) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0xc0)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x1 := x1Init, x2 := BitVec.ofNat 64 curRem,
                          x3 := rb.x0 + BitVec.ofNat 64 curOff - 64#64, x4 := rb.x0 + BitVec.ofNat 64 n,
                          x5 := x5Init, pstate := psInit,
                          simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n k ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  induction extra generalizing curOff curRem k psInit with
  | zero =>
    sym_steps 1
    have hmod64 : (rb.x0 + BitVec.ofNat 64 curOff).toNat % 64 = 0 :=
      mod64_add_ofNat_of_lt hcur_mod (by omega)
    memset_store 0xc4 curOff 64
    sym_steps 1
    sym_branch hhi
    · exfalso
      have := hi_true_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega
    · memset_store 0xd0 (n - 64) 32
      memset_store 0xd4 (n - 32) 32
      rw [show max (max (max k (curOff + 64)) ((n - 64) + 32)) ((n - 32) + 32) = n by omega,
          fillPrefix_full]
      memset_ret 0xd8
  | succ extra ih =>
    sym_steps 1
    have hmod64 : (rb.x0 + BitVec.ofNat 64 curOff).toNat % 64 = 0 :=
      mod64_add_ofNat_of_lt hcur_mod (by omega)
    memset_store 0xc4 curOff 64
    sym_steps 1
    sym_branch hhi
    · have hx2_step : BitVec.ofNat 64 curRem - 64#64 = BitVec.ofNat 64 (curRem - 64) :=
        bv64_ofNat_sub (by omega)
      rw [add_curOff_eq_add64_sub64 rb.x0 curOff, hx2_step]; norm_regs
      refine Reaches.mono_pre ?_ (ih (curOff + 64) (curRem - 64) (max k (curOff + 64))
        (subPState (BitVec.ofNat 64 curRem) 64#64)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      sep_cancel
    · exfalso
      have := hi_false_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem evalPureInstr?_ccmp_w32_true (pc : BitVec 64) (rn : Reg) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs)
    (h : ConditionHolds cond rb.pstate = true) :
    evalPureInstr? pc (.condCompareImm .W32 true rn imm5 nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (subPState ((rb.readReg .W32 rn).truncate 32) (BitVec.truncate 32 (imm5.zeroExtend 64)))) := by
  dsimp only [evalPureInstr?, evalCondComparePure]; rw [h]; rfl

private theorem evalPureInstr?_ccmp_w32_false (pc : BitVec 64) (rn : Reg) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs)
    (h : ConditionHolds cond rb.pstate = false) :
    evalPureInstr? pc (.condCompareImm .W32 true rn imm5 nzcv cond) rb =
      some (pc + 4#64, rb.setPState (PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure]; rw [h]; rfl

private theorem memset_case_ge_97 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) (n : Nat) (psInit : PState)
    (hdst_bound : rb.x0.toNat + n ≤ 2 ^ 64) (hn_lo : 97 ≤ n) (hn_lt : n < 2 ^ 64) :
    Reaches onExit (pl.atomAddr memsetAtom.id + BitVec.ofNat 64 0x80)
      (CodeAtomLoaded memsetAtom pl ∗
        regsOwn { rb with x2 := BitVec.ofNat 64 n, x4 := rb.x0 + BitVec.ofNat 64 n,
                          pstate := psInit, simd := { rb.simd with v0 := dupByte128 (rb.x1.truncate 8) } } ∗
        FillPrefix rb.x0 (rb.x1.truncate 8) n 0 ∗ StackBelow rb.sp 0)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb.sp 0 ∗ (ptsTo rb.x0 .full (List.replicate n (rb.x1.truncate 8)) ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  let low16 := rb.x0.toNat % 16
  have hx3_16 : rb.x0 &&& 0xfffffffffffffff0#64 = rb.x0 - BitVec.ofNat 64 low16 := by
    rw [and_not15_eq_sub_and15, bv64_eq_ofNat_toNat (rb.x0 &&& 15#64), and_15_toNat_eq_mod]
  sym_steps 2; rw [hx3_16, and_w_255_eq_zext8]; memset_store 0x88 0 16
  rw [show max 0 (0 + 16) = 16 from rfl]; sym_steps 1
  by_cases h160 : 160 ≤ n
  · have hcs_true : ConditionHolds .CS (subPState (BitVec.ofNat 64 n) 160#64) = true := by
      rw [conditionHolds_CS_subPState]
      exact decide_eq_true (by
        rw [BitVec.le_def, show (160#64 : BitVec 64).toNat = 160 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]; exact h160)
    apply step_atom_pure_noReloc (inst := .condCompareImm .W32 true .x1 0#5 0#4 .CS) Entails.rfl
    · decide
    · exact evalPureInstr?_ccmp_w32_true _ _ _ _ _ _ hcs_true
    · rw [BitVec.add_assoc, show BitVec.ofNat 64 0x90 + 4#64 = 148#64 from rfl]; norm_regs
      sym_branch hne
      · refine Reaches.mono_pre ?_ (memset_regular_path rb n low16
          (BitVec.zeroExtend 64 (BitVec.truncate 8 rb.x1)) rb.x5
          (subPState (BitVec.zeroExtend 32 (BitVec.truncate 8 rb.x1)) 0#32)
          hdst_bound hn_lo hn_lt rfl)
        sep_cancel
      · have hb0 : rb.x1.truncate 8 = 0#8 :=
          forall_bv8 (fun x =>
            ((BitVec.truncate 32 (BitVec.zeroExtend 64 x) != 0#32) = false) → x = 0#8)
            (by decide) (rb.x1.truncate 8) (by simpa using hne)
        sym_steps 3; sym_branch hdcz
        have hlow16_lt : low16 < 16 := Nat.mod_lt _ (by decide)
        memset_store 0xa8 (16 - low16) 16; memset_store 0xac (32 - low16) 32
        let low64 := rb.x0.toNat % 64
        have hlow64_lt : low64 < 64 := Nat.mod_lt _ (by decide)
        have hlow16_le_64 : low16 ≤ low64 := by
          have : low16 = low64 % 16 := (Nat.mod_mod_of_dvd rb.x0.toNat (by decide)).symm
          rw [this]; exact Nat.mod_le _ _
        have hx3_64 : (rb.x0 - BitVec.ofNat 64 low16) &&& 0xffffffffffffffc0#64 =
            rb.x0 - BitVec.ofNat 64 low64 := by
          rw [← hx3_16, and_not15_and_not63, and_not63_eq_sub_and63,
              bv64_eq_ofNat_toNat (rb.x0 &&& 63#64), and_63_toNat_eq_mod]
        have hm64_le : n + low64 ≤ 2 ^ 64 := len_add_mod64_le_two_pow_64 hdst_bound
        sym_steps 4
        rw [hx3_64, end_sub_aligned_sub_const rb.x0 (hc := show 128 ≤ n + low64 by omega),
            sub_low64_eq_add_sub64 rb.x0 (by omega)]; norm_regs
        let rem := n + low64 - 128
        refine Reaches.mono_pre ?_ (memset_dczva_loop ((rem - 1) / 64) (64 - low64) rem
          (max (max 16 ((16 - low16) + 16)) ((32 - low16) + 32)) n
          (BitVec.zeroExtend 64 (BitVec.truncate 8 rb.x1)) 4#64
          (subPState 4#64 4#64) rb
          hdst_bound hn_lt hb0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
        sep_cancel
  · have hcs_false : ConditionHolds .CS (subPState (BitVec.ofNat 64 n) 160#64) = false := by
      rw [conditionHolds_CS_subPState]
      exact decide_eq_false (by
        rw [BitVec.le_def, show (160#64 : BitVec 64).toNat = 160 from rfl,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]; omega)
    apply step_atom_pure_noReloc (inst := .condCompareImm .W32 true .x1 0#5 0#4 .CS) Entails.rfl
    · decide
    · exact evalPureInstr?_ccmp_w32_false _ _ _ _ _ _ hcs_false
    · rw [BitVec.add_assoc, show BitVec.ofNat 64 0x90 + 4#64 = 148#64 from rfl]; norm_regs
      sym_branch hne
      refine Reaches.mono_pre ?_ (memset_regular_path rb n low16
        (BitVec.zeroExtend 64 (BitVec.truncate 8 rb.x1)) rb.x5
        (PState.ofBits4 0#4) hdst_bound hn_lo hn_lt rfl)
      sep_cancel

/-! ## 4. Top-Level `memset` Contracts & `@[fn_spec]` Registration -/

/-- `memsetAtom` satisfies `memsetUninitSpec`. -/
theorem memset_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp; dsimp only [memsetUninitSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) =
      (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗
          ptsToUninit rb.x0 rb.x2.toNat ∗ StackBelow rb.sp 0)) := by sep_perm
  rw [hpre]; refine Reaches.pure_left fun hdst_bound => ?_
  have hn_lt : rb.x2.toNat < 2 ^ 64 := rb.x2.isLt
  have hx2_eq : rb.x2 = BitVec.ofNat 64 rb.x2.toNat := bv64_eq_ofNat_toNat rb.x2
  generalize rb.x2.toNat = n at hdst_bound hn_lt hx2_eq ⊢
  rw [fillPrefix_zero rb.x0 (rb.x1.truncate 8) n]; sym_steps 3
  rw [dupV0_eq rb.x1, hx2_eq]; sym_branch hgt96
  · have hn97 : 97 ≤ n :=
      hi_true_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]) hgt96
    refine Reaches.mono_pre ?_ (memset_case_ge_97 rb n (subPState (BitVec.ofNat 64 n) 96#64) hdst_bound hn97 hn_lt)
    sep_cancel
  · have hn96 : n ≤ 96 :=
      hi_false_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]) hgt96
    sym_steps 1
    sym_branch hge16
    · have hn16 : 16 ≤ n :=
        hs_true_to_le (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]) hge16
      refine Reaches.mono_pre ?_ (memset_case_16_96 rb n (subPState (BitVec.ofNat 64 n) 16#64) hdst_bound hn16 hn96)
      sep_cancel
    · have hn15 : n ≤ 15 := by
        have := hs_false_to_lt (by decide) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_lt]) hge16
        omega
      sym_steps 1
      rw [getSimdLane_dupByte128_0]
      sym_branch htbz3
      · have hn7 : n ≤ 7 := tbz3_true_le7 hn15 htbz3
        sym_branch htbz2
        · have hn3 : n ≤ 3 := tbz2_true_le3 hn7 htbz2
          sym_branch hcbz
          · have hn0 : n = 0 := cbz_true_eq0 hn3 hcbz
            rw [hn0, fillPrefix_full]
            memset_ret 0x50
          · have hn1 : 1 ≤ n := cbz_false_ge1 hn3 hcbz
            refine Reaches.mono_pre ?_ (memset_case_1_3 rb n (subPState (BitVec.ofNat 64 n) 16#64) hdst_bound hn1 hn3)
            sep_cancel
        · have hn4 : 4 ≤ n := tbz2_false_ge4 hn7 htbz2
          refine Reaches.mono_pre ?_ (memset_case_4_7 rb n (subPState (BitVec.ofNat 64 n) 16#64) hdst_bound hn4 hn7)
          sep_cancel
      · have hn8 : 8 ≤ n := tbz3_false_ge8 hn15 htbz3
        refine Reaches.mono_pre ?_ (memset_case_8_15 rb n (subPState (BitVec.ofNat 64 n) 16#64) hdst_bound hn8 hn15)
        sep_cancel

/-- `memsetAtom` satisfies `memsetSpec oldBs`. -/
theorem memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memsetAtom.id)
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  intro rb cap hsp hcap
  dsimp only [memsetSpec]
  have hpre :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
          ptsTo rb.x0 .full oldBs)) =
      (⌜oldBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsTo rb.x0 .full oldBs)) := by
    sep_perm
  rw [hpre]
  refine Reaches.pure_left fun ⟨hlen, hbound⟩ => ?_
  have hupd :
      (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full oldBs) ⊢
      |==> (CodeAtomLoaded memsetAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (⌜rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x0 rb.x2.toNat)) := by
    rw [← hlen]
    sep_frame
  exact Reaches.bupd_left hupd (memset_uninit_atom_ok onExit pl rb cap hsp hcap)

@[fn_spec "memset"]
theorem memset_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) memsetUninitSpec := by
  rw [hsym]
  exact memset_uninit_atom_ok onExit pl

@[fn_spec "memset"]
theorem memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldBs : List (BitVec 8))
    (hsym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id) :
    AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded memsetAtom pl) (memsetSpec oldBs) := by
  rw [hsym]
  exact memset_atom_ok onExit pl oldBs

end VerifiedLibraries.MuslRust
end
