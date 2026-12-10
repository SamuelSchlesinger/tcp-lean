/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import VerifiedLibraries.Musl.Proofs.Interfaces

/-!
# Musl `memcpy` Proof (`VerifiedLibraries.Musl.Proofs.Memcpy`)

Verifies `memcpyAtom` across all five size paths (`n = 0`, `1 ≤ n ≤ 3`, `4 ≤ n ≤ 15`,
`16 ≤ n ≤ 63`, and `n ≥ 64` aligned 16-byte SIMD loop) against `memcpyUninitSpec` (for arbitrary
`dq : Dfrac`) and `memcpySpec`, and registers `@[fn_spec "memcpy"]` contracts.
-/

public section

namespace VerifiedLibraries.Musl.MemcpyTac

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Musl

/-! ## 1. Monotonic Initialized-Prefix Invariant (`DstPrefix`) & Subslice Copy Stepper -/

/-- Destination buffer `[dst, dst + srcBs.length)` whose first `k` bytes already hold
    `srcBs.take k` and whose remaining `srcBs.length - k` bytes are `ptsToUninit`. -/
def DstPrefix (dst : BitVec 64) (srcBs : List (BitVec 8)) (k : Nat) : SepProp :=
  ptsTo dst .full (srcBs.take k) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (srcBs.length - k)

theorem dstPrefix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = DstPrefix dst srcBs 0 := by
  unfold DstPrefix
  simp only [List.take_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem dstPrefix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstPrefix dst srcBs srcBs.length = ptsTo dst .full srcBs := by
  unfold DstPrefix
  simp only [List.take_length, Nat.sub_self, ptsToUninit_zero, sepConj_emp]

private theorem readSlice_take_of_le {bs : List (BitVec 8)} {k off w : Nat}
    (hkw : off + w ≤ k) :
    AtomSep.Pure.readSlice (bs.take k) off w = AtomSep.Pure.readSlice bs off w := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem writeSlice_take_readSlice_eq {bs : List (BitVec 8)} {k off w : Nat}
    (hk : k ≤ bs.length) (hkw : off + w ≤ k) :
    AtomSep.Pure.writeSlice (bs.take k) off (AtomSep.Pure.readSlice bs off w) = bs.take k := by
  have hbnd : off + w ≤ (bs.take k).length := by simp [hk]; omega
  rw [← readSlice_take_of_le hkw]
  unfold AtomSep.Pure.writeSlice
  rw [AtomSep.Pure.readSlice_length hbnd]
  exact (AtomSep.Pure.split_slice_three hbnd).symm

private theorem take_append_readSlice {bs : List (BitVec 8)} {off w : Nat} :
    bs.take off ++ AtomSep.Pure.readSlice bs off w = bs.take (off + w) :=
  (List.take_add (l := bs) (i := off) (j := w)).symm

/-- Unified destination store step over `DstPrefix dst srcBs k`: writing
    `newBs = AtomSep.Pure.readSlice srcBs offSlice W` at `addr = dst + BitVec.ofNat 64 offSlice`
    with `offSlice ≤ k` and `offSlice + W ≤ srcBs.length` advances `k` to
    `Nat.max k (offSlice + W)`. -/
private theorem step_atom_copy_chunk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement} {off : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc dst addr : BitVec 64}
    {srcBs newBs : List (BitVec 8)} {k offSlice W : Nat}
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
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hk_le : k ≤ srcBs.length)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ srcBs.length)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ DstPrefix dst srcBs (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs k ∗ R) post := by
  have hnew_len : newBs.length = W := hnew ▸ AtomSep.Pure.readSlice_length hbnd
  by_cases hinside : offSlice + W ≤ k
  · have hmax : max k (offSlice + W) = k := by omega
    unfold DstPrefix
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsTo dst .full (srcBs.take k) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 k) (srcBs.length - k) ∗ R)) (by sep_cancel) ?_
    have hslice_bnd : offSlice + newBs.length ≤ (srcBs.take k).length := by simp [hk_le]; omega
    refine step_atom_memWrite_slice_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hslice_bnd ?_
    rw [hnew, writeSlice_take_readSlice_eq hk_le hinside]
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; sep_cancel
  · have hk_lt : k ≤ offSlice + W := by omega
    have hmax : max k (offSlice + W) = offSlice + W := by omega
    have hlen64 : srcBs.length ≤ 2 ^ 64 :=
      Nat.le_trans (Nat.le_add_left srcBs.length dst.toNat) hdst_bound
    have hcarve :
        (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs k ∗ R) ⊢
        |==> (ctx ∗ regsOwn rb ∗
          ptsTo dst .full (srcBs.take offSlice) ∗
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (srcBs.length - (offSlice + W)) ∗ R) := by
      unfold DstPrefix
      have htake_take : (srcBs.take k).take offSlice = srcBs.take offSlice := by
        rw [List.take_take, Nat.min_eq_left hoff_le_k]
      have hk_add : (dst + BitVec.ofNat 64 k) + BitVec.ofNat 64 ((offSlice + W) - k) =
          dst + BitVec.ofNat 64 (offSlice + W) := by
        rw [AtomSep.atomAddr_add_off_add, show k + (offSlice + W - k) = offSlice + W by omega]
      have hrem_sub : (srcBs.length - k) - ((offSlice + W) - k) = srcBs.length - (offSlice + W) := by
        omega
      rw [← htake_take, ← hk_add, ← hrem_sub]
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
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (srcBs.length - (offSlice + W)) ∗ R))
      (Entails.trans hcarve (bupd_mono (by rw [hu_merge]; sep_cancel))) ?_
    refine step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hnew_len ?_
    have hlen_t1 : (srcBs.take offSlice).length = offSlice := by simp [Nat.le_trans hoff_le_k hk_le]
    have hpts_recomb :
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full newBs) =
        ptsTo dst .full (srcBs.take (offSlice + W)) := by
      rw [hnew]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := srcBs.take offSlice) (bs2 := AtomSep.Pure.readSlice srcBs offSlice W)
        (by rw [hlen_t1, AtomSep.Pure.readSlice_length hbnd]; omega)
      rw [hlen_t1, take_append_readSlice] at happ
      exact happ.symm
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; rw [← hpts_recomb]; sep_cancel

/-! ## 2. Symbolic-Offset `memcpyAtom` Load & Store Steppers -/

theorem encode_b8_zext {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 1 ≤ srcBs.length) :
    [(((AtomSep.Pure.readSlice srcBs offSlice 1).getD 0 0#8).zeroExtend 64).truncate 8] =
      AtomSep.Pure.readSlice srcBs offSlice 1 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 1).length = 1 :=
    AtomSep.Pure.readSlice_length hbnd
  match hxs : AtomSep.Pure.readSlice srcBs offSlice 1 with
  | [] => simp [hxs] at hlen
  | [b] => exact congrArg (· :: []) (by apply BitVec.eq_of_toNat_eq; simp)
  | _ :: _ :: _ => simp [hxs] at hlen

theorem encode_w32_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 4 ≤ srcBs.length) :
    leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 4) 0) =
      AtomSep.Pure.readSlice srcBs offSlice 4 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 4).length = 4 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem encode_w32_zext {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 4 ≤ srcBs.length) :
    leBytes32 (((word32OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 4) 0).zeroExtend 64).truncate 32) =
      AtomSep.Pure.readSlice srcBs offSlice 4 := by
  simp only [AtomSep.truncate32_zeroExtend64]
  exact encode_w32_readSlice hbnd

theorem encode_q128_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 16 ≤ srcBs.length) :
    leBytes128 (word128OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 16) 0) =
      AtomSep.Pure.readSlice srcBs offSlice 16 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem step_memcpy_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice width : Nat} {inst : Instr}
    {pc nextPc src addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, width))
    (hfin : evalMemReadFinish? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb
      (AtomSep.Pure.readSlice srcBs offSlice width) = some (nextPc, rb'))
    (haddr : addr = src + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + width ≤ srcBs.length)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗ R) post := by
  rw [hpc0]
  exact step_atom_memRead_slice_noReloc Entails.rfl hoff_align hoff_bound
    hnone (by decide) hdec hsp had haddr hbnd hfin hcont

theorem step_memcpy_store {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Instr}
    {pc nextPc src dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs newBs : List (BitVec 8)} {k : Nat}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hk_le : k ≤ srcBs.length)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ srcBs.length)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs k ∗ R) post := by
  rw [hpc0]
  refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗
    DstPrefix dst srcBs k ∗ (ptsTo src dq srcBs ∗ R)) (by sep_cancel) ?_
  refine step_atom_copy_chunk Entails.rfl hoff_align hoff_bound hnone (by decide)
    hdec hsp heval haddr hnew hdst_bound hk_le hoff_le_k hbnd ?_
  exact Reaches.mono_pre (by sep_cancel) hcont

end VerifiedLibraries.Musl.MemcpyTac

end

public meta section

namespace VerifiedLibraries.Musl.MemcpyTac

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.ObjLink AtomSep.SymExecImpl VerifiedLibraries.Musl

def decodeMemcpyAt (off : Nat) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  withStepperRecDepth do
    let atomC := mkConst ``memcpyAtom
    let bytesExpr := mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomC
    let relocsExpr := mkApp (mkConst ``ObjLink.CodeAtom.relocs) atomC
    let offLit := mkNatLit off
    let hAlign ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let hBound ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4],
      mkApp2 (mkConst ``List.length [Level.zero]) bv8Type bytesExpr])
    let optRelTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let noneRel := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optRelTy noneRel)
      (← mkEq (mkApp2 (mkConst ``ObjLink.relocSiteAt) relocsExpr offLit) noneRel)
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr offLit
    let some wVal ← evalClosedBitVecNat? 32 w0
      | throwError "memcpy: failed to read word at {off}"
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wVal.toNat)
    let hw ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Type wLit) (← mkEq w0 wLit)
    let decLitCall := mkApp (mkConst ``Arm64.decode) wLit
    let decW ← whnf decLitCall
    unless decW.isAppOfArity ``Option.some 2 do
      throwError "memcpy: failed to decode word at {off}"
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let optInstTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
    let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstTy someInst)
      (← mkEq decLitCall someInst)
    let hDec ← mkEqTrans (← mkCongrArg (mkConst ``Arm64.decode) hw) hDecLit
    return (instExpr, hAlign, hBound, hNone, hDec)

def parseMemcpyGoal (mvarId : MVarId) (off : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do
      throwError "memcpy: expected Reaches goal"
    let pcOrig := gTy.getArg! 1
    let pre := (gTy.getArg! 2).cleanupAnnotations
    let pl := (pre.getArg! 0).cleanupAnnotations.getArg! 1
    let r1 := (pre.getArg! 1).cleanupAnnotations
    let rb := (r1.getArg! 0).cleanupAnnotations.getArg! 0
    let r2 := (r1.getArg! 1).cleanupAnnotations
    let srcBs := (r2.getArg! 0).cleanupAnnotations.getArg! 2
    let baseExpr := mkApp2 (mkConst ``ObjLink.LinkPlacement.atomAddr) pl
      (mkApp (mkConst ``ObjLink.CodeAtom.id) (mkConst ``memcpyAtom))
    let targetPc ← mkAppM ``HAdd.hAdd
      #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hPc0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type targetPc)
      (← mkEq pcOrig targetPc)
    return (baseExpr, targetPc, hPc0, rb, srcBs)

def applyMemcpyThm (mvarId : MVarId) (thmName : Name)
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
      throwError "memcpy `{thmName}` conclusion mismatch:\n  concl: {← instantiateMVars concl}\n  goal:  {goalType}"
    for (nm, val) in namedArgs do
      for k in [0 : bNames.size] do
        if bNames[k]! == nm && !(← xs[k]!.mvarId!.isAssigned) then
          let xTy ← instantiateMVars (← xs[k]!.mvarId!.getType)
          let valTy ← instantiateMVars (← inferType val)
          unless (← isDefEq xTy valTy) do
            throwError "memcpy `{thmName}` arg `{nm}` mismatch:\n  expected: {xTy}\n  got:      {valTy}"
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
      | throwError "memcpy `{thmName}` missing `hcont`"
    return (sideGoals, contGoal)

def closeMemcpySideGoals (w : Nat) (sideGoals : List (Name × MVarId)) (contGoal : MVarId)
    (restGoals : List MVarId) : TacticM Unit := do
  for (bn, sg) in sideGoals do
    if !(← sg.isAssigned) then
      setGoals [sg]
      if bn == `haddr then
        evalTactic (← `(tactic| first
          | rfl
          | simp only [AtomSep.atomAddr_add_zero, BitVec.add_zero]))
      else if bn == `hdst_bound then
        evalTactic (← `(tactic| first | assumption | omega))
      else if bn == `hnew then
        if w == 1 then
          evalTactic (← `(tactic| (apply encode_b8_zext; omega)))
        else if w == 4 then
          evalTactic (← `(tactic| first
            | (apply encode_w32_zext; omega)
            | (apply encode_w32_readSlice; omega)))
        else
          evalTactic (← `(tactic| (apply encode_q128_readSlice; omega)))
      else
        evalTactic (← `(tactic| omega))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "memcpy: unsolved side goal `{bn}`:\n{← ppGoal sg}"
  setGoals (contGoal :: restGoals)

scoped syntax (name := memcpyLoadTac) "memcpy_load " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memcpyLoadTac]
def evalMemcpyLoad : Tactic
  | `(tactic| memcpy_load $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, wNat, hAd) ← evalMemReadAddrMeta? targetPc instExpr rb
          | throwError "memcpy_load: evalMemReadAddr? failed at {off}"
        unless wNat == w do
          throwError "memcpy_load: width {wNat} ≠ expected {w}"
        let rawSlice := mkApp3 (mkConst ``AtomSep.Pure.readSlice) srcBs offSliceExpr (mkNatLit w)
        let (_pcN, _rbN, hFin) ← evalMemReadFinishMeta baseExpr targetPc instExpr rb rawSlice rawSlice none off
        applyMemcpyThm g ``step_memcpy_load
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`width, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`had, hAd), (`hfin, hFin)]
      closeMemcpySideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memcpyStoreTac) "memcpy_store " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memcpyStoreTac]
def evalMemcpyStore : Tactic
  | `(tactic| memcpy_store $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memcpy_store: evalMemWrite? failed at {off}"
        applyMemcpyThm g ``step_memcpy_store
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemcpySideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

end VerifiedLibraries.Musl.MemcpyTac

end

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open MemcpyTac

/-! ## 3. Algebraic `BitVec 64` Offset Helpers & Small/Medium Size Cases (`1 .. 63`) -/

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) :
    x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

private theorem offsets_1_3_fin :
    ∀ k : Fin 4, 1 ≤ k.val →
      let n := k.val; let off1 := (BitVec.ofNat 64 n >>> 1).toNat; let off2 := n - 1
      off1 + 1 ≤ n ∧ off2 + 1 ≤ n ∧ off1 ≤ 1 ∧ off2 ≤ max 1 (off1 + 1) ∧
      max (max (max 0 (0 + 1)) (off1 + 1)) (off2 + 1) = n := by decide

private theorem offsets_4_15_fin :
    ∀ k : Fin 16, 4 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 4#64).toNat
      let off3 := n - 4; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 4 ∧ off1 + 4 ≤ n ∧ off2 ≤ max 4 (off1 + 4) ∧ off2 + 4 ≤ n ∧
      off3 ≤ max (max 4 (off1 + 4)) (off2 + 4) ∧ off3 + 4 ≤ n ∧
      max (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) (off3 + 4) = n := by
  decide

private theorem offsets_16_63_fin :
    ∀ k : Fin 64, 16 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 16#64).toNat
      let off3 := n - 16; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 16 ∧ off1 + 16 ≤ n ∧ off2 ≤ max 16 (off1 + 16) ∧ off2 + 16 ≤ n ∧
      off3 ≤ max (max 16 (off1 + 16)) (off2 + 16) ∧ off3 + 16 ≤ n ∧
      max (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) (off3 + 16) = n := by
  decide

private theorem memcpy_case_1_3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 1 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 3) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x14)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn { rb with pstate := ps } ∗ ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs 0 ∗ StackBelow rb.sp 16)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 16 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  let n := srcBs.length
  let off1 := (BitVec.ofNat 64 n >>> 1).toNat
  let off2 := n - 1
  have hfin := offsets_1_3_fin ⟨n, by omega⟩ hn_lo
  dsimp only at hfin
  rcases hfin with ⟨hoff1_bnd, hoff2_bnd, hoff1_le, hoff2_le, hmax_end⟩
  have hx9_eq : rb.x2 >>> 1 = BitVec.ofNat 64 off1 := hx2 ▸ bv64_eq_ofNat_toNat _
  have hx10_eq : rb.x2 - 1#64 = BitVec.ofNat 64 off2 := hx2 ▸ bv64_ofNat_sub hn_lo
  sym_steps 3
  simp only [ubfm_beq_self, ↓reduceIte, hx9_eq, hx10_eq]
  memcpy_load 0x20 off2 1
  memcpy_store 0x24 0 1
  memcpy_load 0x28 off1 1
  memcpy_store 0x2c off1 1
  memcpy_store 0x30 off2 1
  rw [hmax_end, dstPrefix_full]
  sym_ret

private theorem memcpy_case_4_15 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 4 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 15) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x74)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn { rb with pstate := ps } ∗ ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs 0 ∗ StackBelow rb.sp 16)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 16 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  let n := srcBs.length
  let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 4#64).toNat
  let off3 := n - 4
  let off2 := off3 - off1
  have hfin := offsets_4_15_fin ⟨n, by omega⟩ hn_lo
  dsimp only at hfin
  rcases hfin with ⟨hoff1_le3, hoff1_le4, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
  have hx8_eq : (rb.x2 >>> 1) &&& 4#64 = BitVec.ofNat 64 off1 := hx2 ▸ bv64_eq_ofNat_toNat _
  have hx10_eq : rb.x2 - 4#64 = BitVec.ofNat 64 off3 := hx2 ▸ bv64_ofNat_sub hn_lo
  have hx9_eq : BitVec.ofNat 64 off3 - BitVec.ofNat 64 off1 = BitVec.ofNat 64 off2 :=
    bv64_ofNat_sub hoff1_le3
  sym_steps 4
  simp only [ubfm_beq_self, ↓reduceIte, hx8_eq, hx10_eq]
  memcpy_store 0x84 0 4
  sym_steps 1
  rw [hx9_eq]
  memcpy_load 0x8c off1 4
  memcpy_store 0x90 off1 4
  memcpy_load 0x94 off2 4
  memcpy_load 0x98 off3 4
  memcpy_store 0x9c off2 4
  memcpy_store 0xa0 off3 4
  rw [hmax_end, dstPrefix_full]
  sym_ret

private theorem memcpy_case_16_63 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 16 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 63) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x40)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn { rb with pstate := ps } ∗ ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs 0 ∗ StackBelow rb.sp 16)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 16 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  let n := srcBs.length
  let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 16#64).toNat
  let off3 := n - 16
  let off2 := off3 - off1
  have hfin := offsets_16_63_fin ⟨n, by omega⟩ hn_lo
  dsimp only at hfin
  rcases hfin with ⟨hoff1_le3, hoff1_le16, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
  have hx8_eq : (rb.x2 >>> 1) &&& 16#64 = BitVec.ofNat 64 off1 := hx2 ▸ bv64_eq_ofNat_toNat _
  have hx9_eq : rb.x2 - 16#64 = BitVec.ofNat 64 off3 := hx2 ▸ bv64_ofNat_sub hn_lo
  have hx10_eq : BitVec.ofNat 64 off3 - BitVec.ofNat 64 off1 = BitVec.ofNat 64 off2 :=
    bv64_ofNat_sub hoff1_le3
  sym_steps 3
  simp only [ubfm_beq_self, ↓reduceIte, hx9_eq]
  memcpy_load 0x4c off3 16
  sym_steps 1
  rw [hx8_eq]
  memcpy_store 0x54 0 16
  sym_steps 1
  rw [hx10_eq]
  memcpy_load 0x5c off1 16
  memcpy_store 0x60 off1 16
  memcpy_load 0x64 off2 16
  memcpy_store 0x68 off2 16
  memcpy_store 0x6c off3 16
  rw [hmax_end, dstPrefix_full]
  sym_ret

/-! ## 4. Large Size Case (`64 ≤ n`): Aligned-Source 16-Byte Loop & Epilogue -/

private theorem and_15_toNat_lt (x : BitVec 64) : (x &&& 15#64).toNat < 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) < 16
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat (by decide)

private theorem bv64_ofNat_lsr4 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 4 = BitVec.ofNat 64 (a / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha)]

private theorem ofNat_ne_zero_of_lt {k : Nat} (hk0 : 0 < k) (hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.zero_mod] at ht
  exact Nat.ne_of_gt hk0 ht

private theorem ge64_arith {n low : Nat} (hn : 64 ≤ n) (hlow : low < 16) :
    let head := 16 - low
    let rem := n - head
    let extra := rem / 16 - 1
    head ≤ 16 ∧ head ≤ n ∧ rem / 16 = extra + 1 ∧
    head + 16 * (extra + 1) ≤ n ∧ n - 16 ≤ head + 16 * (extra + 1) :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem memcpy_loop_ge_64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (extra curOff k : Nat) (ps : PState) (v0Init : BitVec 128) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k)
    (hloop_bnd : curOff + 16 * (extra + 1) ≤ srcBs.length)
    (hcont : ∀ (k' : Nat) (ps' : PState) (v0' : BitVec 128),
      curOff + 16 * (extra + 1) ≤ k' →
      k' ≤ srcBs.length →
      Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0xe4)
        (CodeAtomLoaded memcpyAtom pl ∗
          regsOwn { rb with x8 := 0#64,
                            x9 := rb.x0 + BitVec.ofNat 64 (curOff + 16 * (extra + 1)),
                            x10 := rb.x1 + BitVec.ofNat 64 (curOff + 16 * (extra + 1)),
                            pstate := ps',
                            simd := { rb.simd with v0 := v0' } } ∗
          ptsTo rb.x1 dq srcBs ∗
          DstPrefix rb.x0 srcBs k' ∗ R)
        post) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0xd4)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x8 := BitVec.ofNat 64 (extra + 1),
                          x9 := rb.x0 + BitVec.ofNat 64 curOff,
                          x10 := rb.x1 + BitVec.ofNat 64 curOff,
                          pstate := ps,
                          simd := { rb.simd with v0 := v0Init } } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs k ∗ R)
      post := by
  have _ := hdst_bound
  induction extra generalizing curOff k ps v0Init with
  | zero =>
    memcpy_load 0xd4 curOff 16
    sym_steps 1
    memcpy_store 0xdc curOff 16
    sym_steps 1
    exact hcont (max k (curOff + 16)) (subPState 1#64 1#64)
      (word128OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0)
      (by omega) (by omega)
  | succ extra ih =>
    rw [BitVec.ofNat_add (extra + 1) 1]
    memcpy_load 0xd4 curOff 16
    sym_steps 1
    memcpy_store 0xdc curOff 16
    sym_branch hne
    · refine ih (curOff + 16) (max k (curOff + 16))
        (subPState (BitVec.ofNat 64 (extra + 1) + 1#64) 1#64)
        (word128OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0)
        (by omega) (by omega) (by omega)
        fun k' ps' v0' hk'_lo hk'_hi => ?_
      rw [show (curOff + 16) + 16 * (extra + 1) = curOff + 16 * (extra + 1 + 1) by omega]
        at hk'_lo ⊢
      exact hcont k' ps' v0' hk'_lo hk'_hi
    · exfalso
      have heq0 : BitVec.ofNat 64 (extra + 1) = 0#64 := by
        have hsub := congrArg (fun v => v - 1#64) (bne_eq_false_iff_eq.mp hne)
        simpa [BitVec.add_sub_cancel] using hsub
      exact ofNat_ne_zero_of_lt (Nat.succ_pos extra) (by omega) heq0

private theorem memcpy_case_ge_64 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hsp : rb.sp.toNat % 16 = 0)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 64 ≤ srcBs.length) (hn_lt : srcBs.length < 2 ^ 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0xa8)
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn { rb with pstate := ps } ∗ ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs 0 ∗ StackBelow rb.sp 16)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 16 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  let n := srcBs.length
  let low := (rb.x1 &&& 15#64).toNat
  let head := 16 - low
  let rem := n - head
  let extra := rem / 16 - 1
  have hlow_lt : low < 16 := and_15_toNat_lt rb.x1
  obtain ⟨hhead_le16, hhead_le_n, hiters_eq, hloop_bnd, htail_le⟩ := ge64_arith hn_lo hlow_lt
  have hhead_bv : 16#64 - (rb.x1 &&& 15#64) = BitVec.ofNat 64 head := by
    rw [bv64_eq_ofNat_toNat (rb.x1 &&& 15#64)]
    exact bv64_ofNat_sub (Nat.le_of_lt hlow_lt)
  have hrem_bv : rb.x2 - BitVec.ofNat 64 head = BitVec.ofNat 64 rem :=
    hx2 ▸ bv64_ofNat_sub hhead_le_n
  have hiters_bv : BitVec.ofNat 64 rem >>> 4 = BitVec.ofNat 64 (extra + 1) := by
    rw [bv64_ofNat_lsr4 (by omega), hiters_eq]
  sym_stack_alloc 16
  sym_steps 10
  have hm16 : BitVec.zeroExtend 64 (BitVec.truncate 32 16#64) = 16#64 := rfl
  simp only [ubfm_beq_self, ↓reduceIte, hm16, hhead_bv, hrem_bv, hiters_bv]
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memcpyAtom pl ∗
      regsOwn { rb with x8 := BitVec.ofNat 64 (extra + 1),
                        x9 := rb.x0 + BitVec.ofNat 64 head,
                        x10 := rb.x1 + BitVec.ofNat 64 head,
                        x29 := rb.sp - 16#64, sp := rb.sp - 16#64,
                        pstate := ps,
                        simd := { rb.simd with
                          v0 := word128OfBytesLE (AtomSep.Pure.readSlice srcBs 0 16) 0 } } ∗
      ptsTo rb.x1 dq srcBs ∗
      DstPrefix rb.x0 srcBs 0 ∗
      (ptsTo (rb.sp - 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        StackBelow (rb.sp - 16#64) 0))
    (by dsimp only; sep_cancel) ?_
  memcpy_store 0xd0 0 16
  let rbSaved : MachineRegs := { rb with x29 := rb.sp - 16#64, sp := rb.sp - 16#64 }
  refine memcpy_loop_ge_64 extra head (max 0 (0 + 16)) ps
    (word128OfBytesLE (AtomSep.Pure.readSlice srcBs 0 16) 0) rbSaved
    hdst_bound (by omega) (by omega) hloop_bnd
    fun k' ps' v0' hk'_lo hk'_hi => ?_
  dsimp only [rbSaved]
  have hx8_tail : rb.x2 - 16#64 = BitVec.ofNat 64 (srcBs.length - 16) :=
    hx2 ▸ bv64_ofNat_sub (by omega)
  sym_steps 1
  rw [hx8_tail]
  memcpy_load 0xe8 (srcBs.length - 16) 16
  memcpy_store 0xec (srcBs.length - 16) 16
  rw [show max k' ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
  sym_steps 1
  sym_stack_free
  sym_ret

/-! ## 5. Top-Level `memcpy` Atom & `@[fn_spec "memcpy"]` Contracts -/

private theorem hi_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = true) : c + 1 ≤ len := by
  have hlt : BitVec.ofNat 64 c < x := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt
  exact hlt

private theorem hi_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = false) : len ≤ c := by
  have hnlt : ¬ (BitVec.ofNat 64 c < x) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  exact Nat.not_lt.mp hnlt

private theorem bne_zero_to_pos {x : BitVec 64} {len : Nat}
    (hlen : len = x.toNat) (h : (x == 0#64) = false) : 1 ≤ len := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hx0 : x = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hlen, hz]; rfl)
  rw [hx0] at h
  contradiction

/-- `memcpyAtom` satisfies `memcpyUninitSpec dq srcBs`. -/
theorem memcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [memcpyUninitSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hdst_bound, _hsrc_bound⟩
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo rb.x1 dq srcBs ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ StackBelow rb.sp 16)
    (by sep_cancel) ?_
  have hx2_eq : rb.x2 = BitVec.ofNat 64 srcBs.length := hlen ▸ bv64_eq_ofNat_toNat rb.x2
  have hdst_bound' : rb.x0.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  have hn_lt : srcBs.length < 2 ^ 64 := hlen ▸ rb.x2.isLt
  sym_steps 1
  sym_branch hgt15
  · rw [← hlen, dstPrefix_zero]
    sym_steps 1
    sym_branch hgt63
    · exact memcpy_case_ge_64 rb _ hsp hx2_eq hdst_bound'
        (hi_true_to_le (by decide) hlen hgt63) hn_lt
    · exact memcpy_case_16_63 rb _ hx2_eq hdst_bound'
        (hi_true_to_le (by decide) hlen hgt15) (hi_false_to_le (by decide) hlen hgt63)
  · sym_steps 1
    sym_branch hgt3
    · rw [← hlen, dstPrefix_zero]
      exact memcpy_case_4_15 rb _ hx2_eq hdst_bound'
        (hi_true_to_le (by decide) hlen hgt3) (hi_false_to_le (by decide) hlen hgt15)
    · sym_branch hzero
      · have hx2 : rb.x2 = 0#64 := LawfulBEq.eq_of_beq hzero
        have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hx2])
        subst hnil
        rw [hx2]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, ptsToUninit_zero, ptsTo_nil]
        sym_ret
      · rw [← hlen, dstPrefix_zero]
        exact memcpy_case_1_3 rb _ hx2_eq hdst_bound'
          (bne_zero_to_pos hlen hzero) (hi_false_to_le (by decide) hlen hgt3)

/-- `memcpyAtom` satisfies `memcpySpec dq dstBs srcBs`. -/
theorem memcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memcpySpec]
  apply Reaches.assert_pure
    (φ := dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hdst_len, _⟩
  exact Reaches.bupd_left
    (Q := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜srcBs.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs))
    (by rw [← hdst_len]; sep_frame)
    (memcpy_uninit_atom_ok onExit pl dq srcBs rb cap hsp hcap)

@[fn_spec "memcpy"]
theorem memcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  rw [hsym]
  exact memcpy_uninit_atom_ok onExit pl dq srcBs

@[fn_spec "memcpy"]
theorem memcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  rw [hsym]
  exact memcpy_atom_ok onExit pl dq dstBs srcBs

end VerifiedLibraries.Musl
