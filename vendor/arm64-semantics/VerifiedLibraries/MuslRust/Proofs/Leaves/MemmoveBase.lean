/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
import VerifiedLibraries.MuslRust.Proofs.Pure.Mem
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import VerifiedLibraries.MuslRust.Proofs.Contracts
meta import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
meta import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase

/-!
# `memmove` Disjoint Loop & Stepper Infrastructure (`MemmoveBase`)

Shared load/store steppers, destination suffix invariant (`DstSuffix`), in-buffer slice states
(`FwdBufBs`, `BwdBufBs`), and verified forward (`+0x38 .. +0xb8`) and backward (`+0xbc .. +0x11c`)
disjoint execution proofs for `memmoveAtom`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.MemcpyTac

/-! ## 1. Destination Suffix (`DstSuffix`), In-Buffer Slice States & Load/Store Steppers -/

/-- Destination buffer `[dst, dst + srcBs.length)` (`rem ≤ srcBs.length`) whose first `rem` bytes
    are `ptsToUninit` and whose trailing `srcBs.length - rem` bytes hold `srcBs.drop rem`. -/
@[expose] def DstSuffix (dst : BitVec 64) (srcBs : List (BitVec 8)) (rem : Nat) : SepProp :=
  ptsToUninit dst rem ∗
    ptsTo (dst + BitVec.ofNat 64 rem) .full (srcBs.drop rem)

theorem dstSuffix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    ptsToUninit dst srcBs.length = DstSuffix dst srcBs srcBs.length := by
  unfold DstSuffix
  simp only [List.drop_length, ptsTo_nil, sepConj_emp]

theorem dstSuffix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstSuffix dst srcBs 0 = ptsTo dst .full srcBs := by
  unfold DstSuffix
  simp only [ptsToUninit_zero, AtomSep.atomAddr_add_zero, List.drop_zero, emp_sepConj]

/-- Current buffer contents after `k` forward-copied bytes (`dstOff ≤ srcOff`). -/
@[expose] def FwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff k : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k)

theorem fwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff : Nat) :
    FwdBufBs bufBs dstOff srcOff 0 = bufBs := by
  unfold FwdBufBs
  rw [readSlice_zero, writeSlice_nil]

/-- Current buffer contents with `rem` backward-copied bytes remaining (`srcOff ≤ dstOff`). -/
@[expose] def BwdBufBs (bufBs : List (BitVec 8)) (dstOff srcOff n rem : Nat) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice bufBs (dstOff + rem) (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem))

theorem bwdBufBs_full (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n n = bufBs := by
  unfold BwdBufBs
  rw [Nat.sub_self, readSlice_zero, writeSlice_nil]

theorem bwdBufBs_zero (bufBs : List (BitVec 8)) (dstOff srcOff n : Nat) :
    BwdBufBs bufBs dstOff srcOff n 0 =
      AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff n) := by
  unfold BwdBufBs
  simp only [Nat.add_zero, Nat.sub_zero]

theorem encode_b8_w32_zext {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 1 ≤ srcBs.length) :
    [((((AtomSep.Pure.readSlice srcBs offSlice 1).getD 0 0#8).zeroExtend 64).truncate 32
        |>.zeroExtend 64).truncate 8] =
      AtomSep.Pure.readSlice srcBs offSlice 1 := by
  have h1 :
      ((((AtomSep.Pure.readSlice srcBs offSlice 1).getD 0 0#8).zeroExtend 64).truncate 32
        |>.zeroExtend 64).truncate 8 =
      (((AtomSep.Pure.readSlice srcBs offSlice 1).getD 0 0#8).zeroExtend 64).truncate 8 := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [h1]
  exact encode_b8_zext hbnd

theorem step_memmove_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice width : Nat} {inst : Instr}
    {pc nextPc base addr : BitVec 64} {dq : Dfrac} {fullBs : List (BitVec 8)}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hpc : pc = pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memmoveAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memmoveAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memmoveAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, width))
    (hfin : evalMemReadFinish? (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off) inst rb
      (AtomSep.Pure.readSlice fullBs offSlice width) = some (nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + width ≤ fullBs.length)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb' ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) post := by
  rw [hpc]
  exact step_atom_memRead_slice_noReloc
    (ctx := CodeAtomLoaded memmoveAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp had haddr hbnd hfin hcont

theorem step_memmove_fwd_store_uninit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off k w : Nat} {inst : Instr}
    {pc nextPc dst addr : BitVec 64} {srcBs newBs : List (BitVec 8)}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hpc : pc = pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memmoveAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memmoveAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memmoveAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 k)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs k w)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hkw : k + w ≤ srcBs.length)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb' ∗
        DstPrefix dst srcBs srcBs.length (k + w) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstPrefix dst srcBs srcBs.length k ∗ R) post := by
  rw [hpc]
  have hnew_len : newBs.length = w := hnew ▸ AtomSep.Pure.readSlice_length hkw
  have hu_split :
      ptsToUninit (dst + BitVec.ofNat 64 k) (srcBs.length - k) =
        (ptsToUninit (dst + BitVec.ofNat 64 k) w ∗
          ptsToUninit (dst + BitVec.ofNat 64 (k + w)) (srcBs.length - (k + w))) := by
    conv => lhs; rw [show srcBs.length - k = w + (srcBs.length - (k + w)) by omega]
    rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add]
  unfold DstPrefix
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
      ptsToUninit (dst + BitVec.ofNat 64 k) w ∗
      (ptsTo dst .full (srcBs.take k) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (k + w)) (srcBs.length - (k + w)) ∗ R))
    (by rw [hu_split]; sep_perm) ?_
  refine step_atom_memWrite_uninit_exact_noReloc
    (ctx := CodeAtomLoaded memmoveAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp heval haddr hnew_len ?_
  have hlen_tk : (srcBs.take k).length = k := by simp; omega
  have hpts_merge :
      (ptsTo dst .full (srcBs.take k) ∗ ptsTo (dst + BitVec.ofNat 64 k) .full newBs) =
        ptsTo dst .full (srcBs.take (k + w)) := by
    rw [hnew]
    have happ := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := srcBs.take k) (bs2 := AtomSep.Pure.readSlice srcBs k w)
      (by rw [hlen_tk, AtomSep.Pure.readSlice_length hkw]; omega)
    rw [hlen_tk, take_append_readSlice] at happ
    exact happ.symm
  refine Reaches.mono_pre ?_ hcont
  unfold DstPrefix
  rw [← hpts_merge]
  sep_perm

theorem step_memmove_bwd_store_uninit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off remBefore remAfter w : Nat} {inst : Instr}
    {pc nextPc dst addr : BitVec 64} {srcBs newBs : List (BitVec 8)}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hpc : pc = pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memmoveAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memmoveAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memmoveAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 remAfter)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs remAfter w)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_le : remBefore ≤ srcBs.length)
    (hsub : remAfter + w = remBefore)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb' ∗
        DstSuffix dst srcBs remAfter ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstSuffix dst srcBs remBefore ∗ R) post := by
  rw [hpc]
  have hbnd_src : remAfter + w ≤ srcBs.length := by omega
  have hnew_len : newBs.length = w := hnew ▸ AtomSep.Pure.readSlice_length hbnd_src
  have hu_split :
      ptsToUninit dst remBefore =
        (ptsToUninit dst remAfter ∗ ptsToUninit (dst + BitVec.ofNat 64 remAfter) w) := by
    rw [← hsub, ptsToUninit_add (by omega)]
  unfold DstSuffix
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
      ptsToUninit (dst + BitVec.ofNat 64 remAfter) w ∗
      (ptsToUninit dst remAfter ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore) ∗ R))
    (by rw [hu_split]; sep_perm) ?_
  refine step_atom_memWrite_uninit_exact_noReloc
    (ctx := CodeAtomLoaded memmoveAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp heval haddr hnew_len ?_
  have hpts_merge :
      (ptsTo (dst + BitVec.ofNat 64 remAfter) .full newBs ∗
        ptsTo (dst + BitVec.ofNat 64 remBefore) .full (srcBs.drop remBefore)) =
      ptsTo (dst + BitVec.ofNat 64 remAfter) .full (srcBs.drop remAfter) := by
    rw [hnew]
    have hlen_w : (AtomSep.Pure.readSlice srcBs remAfter w).length = w :=
      AtomSep.Pure.readSlice_length hbnd_src
    have hlen_dr : (srcBs.drop remBefore).length = srcBs.length - remBefore := by simp
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 remAfter) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs remAfter w) (bs2 := srcBs.drop remBefore)
      (by rw [hlen_w, hlen_dr]; omega)
    have hslice_eq :
        AtomSep.Pure.readSlice srcBs remAfter w ++ srcBs.drop remBefore = srcBs.drop remAfter := by
      have h1 := readSlice_append_drop srcBs (rem := remBefore) (w := w) (by omega)
      rwa [show remBefore - w = remAfter by omega] at h1
    rw [hlen_w, AtomSep.atomAddr_add_off_add, hsub, hslice_eq] at happ
    exact happ.symm
  refine Reaches.mono_pre ?_ hcont
  unfold DstSuffix
  rw [← hpts_merge]
  sep_perm

theorem step_memmove_store_inbuf {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice : Nat} {inst : Instr}
    {pc nextPc base addr : BitVec 64} {fullBs newBs targetBs : List (BitVec 8)}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hpc : pc = pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memmoveAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memmoveAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memmoveAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + newBs.length ≤ fullBs.length)
    (htarget : AtomSep.Pure.writeSlice fullBs offSlice newBs = targetBs)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb' ∗
        ptsTo base .full targetBs ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsTo base .full fullBs ∗ R) post := by
  rw [hpc]
  refine step_atom_memWrite_slice_noReloc
    (ctx := CodeAtomLoaded memmoveAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp heval haddr hbnd ?_
  rw [htarget]
  exact hcont

end VerifiedLibraries.MuslRust

end

public meta section

namespace VerifiedLibraries.MuslRust.MemmoveTac

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.ObjLink AtomSep.SymExecImpl
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.MemcpyTac

def decodeMemmoveAt (off : Nat) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  withStepperRecDepth do
    let atomC := mkConst ``memmoveAtom
    let bytesExpr := mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomC
    let relocsExpr := mkApp (mkConst ``ObjLink.CodeAtom.relocs) atomC
    let offLit := mkNatLit off
    let hAlign ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) bv8Type bytesExpr
    let hLen296 ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 296))
      (← mkEq lenExpr (mkNatLit 296))
    let hBound296 ← mkDecideProof
      (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], mkNatLit 296])
    let hBound ← mkEqMP (← mkCongrArg (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4]])
      (← mkEqSymm hLen296)) hBound296
    let optRelTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let noneRel := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optRelTy noneRel)
      (← mkEq (mkApp2 (mkConst ``ObjLink.relocSiteAt) relocsExpr offLit) noneRel)
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr offLit
    let some wVal ← evalClosedBitVecNat? 32 w0
      | throwError "memmove: failed to read word at {off}"
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wVal.toNat)
    let hw ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Type wLit) (← mkEq w0 wLit)
    let decLitCall := mkApp (mkConst ``Arm64.decode) wLit
    let decW ← whnf decLitCall
    unless decW.isAppOfArity ``Option.some 2 do
      throwError "memmove: failed to decode word at {off}"
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let optInstTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
    let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstTy someInst)
      (← mkEq decLitCall someInst)
    let hDec ← mkEqTrans (← mkCongrArg (mkConst ``Arm64.decode) hw) hDecLit
    return (instExpr, hAlign, hBound, hNone, hDec)

def parseMemmoveGoal (mvarId : MVarId) (off : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do
      throwError "memmove: expected Reaches goal"
    let pcOrig := gTy.getArg! 1
    let pre := (gTy.getArg! 2).cleanupAnnotations
    let pl := (pre.getArg! 0).cleanupAnnotations.getArg! 1
    let r1 := (pre.getArg! 1).cleanupAnnotations
    let rb := (r1.getArg! 0).cleanupAnnotations.getArg! 0
    let r2 := (r1.getArg! 1).cleanupAnnotations
    let thirdAtom := if r2.isAppOfArity ``sepConj 2 then (r2.getArg! 0).cleanupAnnotations else r2
    let fullBs := if thirdAtom.getAppNumArgs ≥ 3 then thirdAtom.getArg! 2 else mkConst ``Unit.unit
    let baseExpr := mkApp2 (mkConst ``ObjLink.LinkPlacement.atomAddr) pl
      (mkApp (mkConst ``ObjLink.CodeAtom.id) (mkConst ``memmoveAtom))
    let targetPc ← mkAppM ``HAdd.hAdd
      #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hPc0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type targetPc)
      (← mkEq pcOrig targetPc)
    return (baseExpr, targetPc, hPc0, rb, fullBs)

def closeMemmoveSideGoals (w : Nat) (haddrStx : TSyntax `term)
    (htargetStx? : Option (TSyntax `term))
    (sideGoals : List (Name × MVarId)) (contGoal : MVarId) (restGoals : List MVarId) :
    TacticM Unit := do
  for (bn, sg) in sideGoals do
    if !(← sg.isAssigned) then
      setGoals [sg]
      if bn == `haddr then
        evalTactic (← `(tactic| exact $haddrStx))
      else if bn == `htarget then
        let some ht := htargetStx? | throwError "memmove: missing htarget"
        evalTactic (← `(tactic| exact $ht))
      else if bn == `hdst_bound then
        evalTactic (← `(tactic| first | assumption | omega))
      else if bn == `hnew then
        if w == 1 then
          evalTactic (← `(tactic| first
            | (apply encode_b8_zext; omega)
            | (apply encode_b8_w32_zext; omega)))
        else
          evalTactic (← `(tactic| (apply encode_x64_readSlice; omega)))
      else
        evalTactic (← `(tactic| first
          | rfl
          | ((try simp only [FwdBufBs, BwdBufBs, Arm64.leBytes64,
                List.length_cons, List.length_nil, AtomSep.Pure.writeSlice_length]);
              try omega)))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "memmove: unsolved side goal `{bn}`:\n{← ppGoal sg}"
  setGoals (contGoal :: restGoals)

scoped syntax (name := memmoveLoadTac)
  "memmove_load " num ppSpace term:max ppSpace num ppSpace term:max : tactic

@[scoped tactic memmoveLoadTac]
def evalMemmoveLoad : Tactic
  | `(tactic| memmove_load $offStx:num $offSliceStx:term $wStx:num $haddrStx:term) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, fullBs) ← parseMemmoveGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemmoveAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, wNat, hAd) ← evalMemReadAddrMeta? targetPc instExpr rb
          | throwError "memmove_load: evalMemReadAddr? failed at {off}"
        unless wNat == w do
          throwError "memmove_load: width {wNat} ≠ expected {w}"
        let rawSlice := mkApp3 (mkConst ``AtomSep.Pure.readSlice) fullBs offSliceExpr (mkNatLit w)
        let (_pcN, _rbN, hFin) ← evalMemReadFinishMeta baseExpr targetPc instExpr rb rawSlice rawSlice none off
        applyMemcpyThm g ``step_memmove_load
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`width, mkNatLit w), (`inst, instExpr),
            (`hpc, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`had, hAd), (`hfin, hFin)]
      closeMemmoveSideGoals w haddrStx none sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memmoveFwdStoreTac)
  "memmove_fwd_store " num ppSpace term:max ppSpace num ppSpace term:max : tactic

@[scoped tactic memmoveFwdStoreTac]
def evalMemmoveFwdStore : Tactic
  | `(tactic| memmove_fwd_store $offStx:num $kStx:term $wStx:num $haddrStx:term) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let kExpr ← elabTermEnsuringType kStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _) ← parseMemmoveGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemmoveAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memmove_fwd_store: evalMemWrite? failed at {off}"
        applyMemcpyThm g ``step_memmove_fwd_store_uninit
          #[(`off, mkNatLit off), (`k, kExpr), (`w, mkNatLit w), (`inst, instExpr),
            (`hpc, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemmoveSideGoals w haddrStx none sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memmoveBwdStoreTac)
  "memmove_bwd_store " num ppSpace term:max ppSpace term:max ppSpace num ppSpace term:max : tactic

@[scoped tactic memmoveBwdStoreTac]
def evalMemmoveBwdStore : Tactic
  | `(tactic| memmove_bwd_store $offStx:num $remBStx:term $remAStx:term $wStx:num $haddrStx:term) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let remBExpr ← elabTermEnsuringType remBStx (mkConst ``Nat)
      let remAExpr ← elabTermEnsuringType remAStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _) ← parseMemmoveGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemmoveAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memmove_bwd_store: evalMemWrite? failed at {off}"
        applyMemcpyThm g ``step_memmove_bwd_store_uninit
          #[(`off, mkNatLit off), (`remBefore, remBExpr), (`remAfter, remAExpr),
            (`w, mkNatLit w), (`inst, instExpr),
            (`hpc, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemmoveSideGoals w haddrStx none sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memmoveStoreInbufTac)
  "memmove_store_inbuf " num ppSpace term:max ppSpace term:max ppSpace term:max : tactic

@[scoped tactic memmoveStoreInbufTac]
def evalMemmoveStoreInbuf : Tactic
  | `(tactic| memmove_store_inbuf $offStx:num $offSliceStx:term $haddrStx:term $htargetStx:term) =>
    withMainContext do
      let off := offStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (w, sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _) ← parseMemmoveGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemmoveAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memmove_store_inbuf: evalMemWrite? failed at {off}"
        let (sgs, cg) ← applyMemcpyThm g ``step_memmove_store_inbuf
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`inst, instExpr),
            (`hpc, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
        return (bsLen, sgs, cg)
      closeMemmoveSideGoals w haddrStx (some htargetStx) sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

end VerifiedLibraries.MuslRust.MemmoveTac

end

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.MemcpyTac
open VerifiedLibraries.MuslRust.MemmoveTac

/-! ## 2. Disjoint Forward & Backward Execution (`+0x38 .. +0x124`) -/

theorem memmove_ret_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (_hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x120)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  sym_steps 1
  sym_ret

private theorem memmove_fwd_tail_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (tailLeft kBase idx : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hsum : kBase + idx + tailLeft = srcBs.length)
    (hx1 : rb.x1 = BitVec.ofNat 64 idx)
    (hx2 : rb.x2 = rb0.x0 + BitVec.ofNat 64 kBase)
    (hx3 : rb.x3 = BitVec.ofNat 64 (idx + tailLeft))
    (hx4 : rb.x4 = rb0.x1 + BitVec.ofNat 64 kBase)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xa4)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstPrefix rb0.x0 srcBs srcBs.length (kBase + idx) ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction tailLeft generalizing idx rb with
  | zero =>
    sym_steps 1
    sym_branch heq
    · have hk_eq : kBase + idx = srcBs.length := by omega
      rw [hk_eq, dstPrefix_full]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs)
        (by sep_cancel) ?_
      apply memmove_ret_disj rb0
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hx31 : rb.x3 = rb.x1 := by rw [hx3, hx1, Nat.add_zero]
      simp [hx31] at heq
  | succ tailLeft ih =>
    sym_steps 1
    sym_branch heq
    · exfalso
      have hne : rb.x3 ≠ rb.x1 := by
        rw [hx3, hx1]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show idx + (tailLeft + 1) < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show idx < 2 ^ 64 by omega)] at ht
        omega
      exact hne (by simpa using heq)
    · refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          ptsTo rb0.x1 dq srcBs ∗
          (DstPrefix rb0.x0 srcBs srcBs.length (kBase + idx) ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_load 0xac (kBase + idx) 1 (by rw [hx4, hx1, AtomSep.atomAddr_add_off_add])
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstPrefix rb0.x0 srcBs srcBs.length (kBase + idx) ∗
          (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_fwd_store 0xb0 (kBase + idx) 1 (by rw [hx2, hx1, AtomSep.atomAddr_add_off_add])
      sym_steps 2
      rw [show (kBase + idx) + 1 = kBase + (idx + 1) by omega]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstPrefix rb0.x0 srcBs srcBs.length (kBase + (idx + 1)) ∗
          ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
        (by sep_cancel) ?_
      apply ih (idx + 1) (by omega)
      · change rb.x1 + 1#64 = BitVec.ofNat 64 (idx + 1)
        rw [hx1, ← BitVec.ofNat_add]
      · exact hx2
      · rw [hx3, show idx + (tailLeft + 1) = (idx + 1) + tailLeft by omega]
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_fwd_words_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (wordsLeft k wIdx rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_eq : k + rem = srcBs.length)
    (hw_sum : wIdx + wordsLeft = rem / 8)
    (hx0 : rb.x0 = BitVec.ofNat 64 rem)
    (hx1 : rb.x1 = rb0.x0 + BitVec.ofNat 64 k)
    (hx3 : rb.x3 = BitVec.ofNat 64 (rem / 8))
    (hx4 : rb.x4 = rb0.x1 + BitVec.ofNat 64 k)
    (hx5 : rb.x5 = BitVec.ofNat 64 (wIdx * 8))
    (hx6 : rb.x6 = BitVec.ofNat 64 ((rem / 8) * 8))
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x84)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstPrefix rb0.x0 srcBs srcBs.length (k + wIdx * 8) ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction wordsLeft generalizing wIdx rb with
  | zero =>
    sym_steps 1
    sym_branch hne
    · exfalso
      have hx56 : rb.x5 = rb.x6 := by rw [hx5, hx6, show wIdx = rem / 8 by omega]
      simp [hx56] at hne
    · sym_steps 5
      have hw_eq : wIdx = rem / 8 := by omega
      have hrem_lt : rem < 2 ^ 64 := by omega
      have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      rw [← Nat.add_zero (k + wIdx * 8)]
      apply memmove_fwd_tail_disj (rem % 8) (k + wIdx * 8) 0 rb0 hn_lt hdst_bound
        (by rw [Nat.add_zero, hw_eq]; omega)
      · rfl
      · change rb.x1 + rb.x5 = rb0.x0 + BitVec.ofNat 64 (k + wIdx * 8)
        rw [hx1, hx5, AtomSep.atomAddr_add_off_add]
      · change rb.x0 - (rb.x3 <<< 3) = BitVec.ofNat 64 (0 + rem % 8)
        rw [hx0, hx3, sub_lsl3_div8_eq hrem_lt, Nat.zero_add]
      · change rb.x4 + rb.x5 = rb0.x1 + BitVec.ofNat 64 (k + wIdx * 8)
        rw [hx4, hx5, AtomSep.atomAddr_add_off_add]
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ wordsLeft ih =>
    sym_steps 1
    sym_branch hne
    · refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          ptsTo rb0.x1 dq srcBs ∗
          (DstPrefix rb0.x0 srcBs srcBs.length (k + wIdx * 8) ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      memmove_load 0x78 (k + wIdx * 8) 8 (by rw [hx4, hx5, AtomSep.atomAddr_add_off_add])
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstPrefix rb0.x0 srcBs srcBs.length (k + wIdx * 8) ∗
          (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_fwd_store 0x7c (k + wIdx * 8) 8 (by rw [hx1, hx5, AtomSep.atomAddr_add_off_add])
      sym_steps 1
      rw [show (k + wIdx * 8) + 8 = k + (wIdx + 1) * 8 by omega]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstPrefix rb0.x0 srcBs srcBs.length (k + (wIdx + 1) * 8) ∗
          ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
        (by sep_cancel) ?_
      apply ih (wIdx + 1) (by omega)
      · exact hx0
      · exact hx1
      · exact hx3
      · exact hx4
      · change rb.x5 + 8#64 = BitVec.ofNat 64 ((wIdx + 1) * 8)
        rw [hx5, ← BitVec.ofNat_add, show wIdx * 8 + 8 = (wIdx + 1) * 8 by omega]
      · exact hx6
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hdiv_le : (rem / 8) * 8 ≤ rem := Nat.div_mul_le_self rem 8
      have hne56 : rb.x5 ≠ rb.x6 := by
        rw [hx5, hx6]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show wIdx * 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show (rem / 8) * 8 < 2 ^ 64 by omega)] at ht
        omega
      exact hne56 (by simpa using hne)

private theorem memmove_fwd_head_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rem k : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_eq : k + rem = srcBs.length)
    (hx1 : rb.x1 = rb0.x0 + BitVec.ofNat 64 k)
    (hx2 : rb.x2 = rb0.x1 + BitVec.ofNat 64 srcBs.length)
    (hx3 : rb.x3 = rb0.x1 + BitVec.ofNat 64 srcBs.length)
    (hx4 : rb.x4 = rb0.x1 + BitVec.ofNat 64 k)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x48)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstPrefix rb0.x0 srcBs srcBs.length k ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing k rb with
  | zero =>
    sym_steps 2
    sym_branch halign
    · sym_steps 3
      have hk_eq : k = srcBs.length := by omega
      rw [← Nat.add_zero k]
      apply memmove_fwd_words_disj 0 k 0 0 rb0 hn_lt hdst_bound hrem_eq rfl
      · change rb.x2 - rb.x4 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]
      · exact hx1
      · change (rb.x2 - rb.x4) >>> 3 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]; rfl
      · exact hx4
      · exact eq_of_beq halign
      · change (rb.x2 - rb.x4) &&& 0xfffffffffffffff8#64 = 0#64
        rw [hx2, hx4, hk_eq, BitVec.sub_self]; rfl
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_steps 1
      sym_branch hdone
      · have hk_eq : k = srcBs.length := by omega
        rw [hk_eq, dstPrefix_full]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs)
          (by sep_cancel) ?_
        apply memmove_ret_disj rb0
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exfalso
        have hx43 : rb.x4 = rb.x3 := by rw [hx4, hx3, show k = srcBs.length by omega]
        simp [hx43] at hdone
  | succ rem ih =>
    sym_steps 2
    sym_branch halign
    · sym_steps 3
      have hrem_lt : rem + 1 < 2 ^ 64 := by omega
      have hx0_eq : rb.x2 - rb.x4 = BitVec.ofNat 64 (rem + 1) := by
        rw [hx2, hx4, sub_add_ofNat_eq rb0.x1 (by omega), show srcBs.length - k = rem + 1 by omega]
      rw [← Nat.add_zero k]
      apply memmove_fwd_words_disj ((rem + 1) / 8) k 0 (rem + 1) rb0 hn_lt hdst_bound hrem_eq
        (Nat.zero_add _)
      · exact hx0_eq
      · exact hx1
      · change (rb.x2 - rb.x4) >>> 3 = BitVec.ofNat 64 ((rem + 1) / 8)
        rw [hx0_eq, lsr3_ofNat_eq hrem_lt]
      · exact hx4
      · exact eq_of_beq halign
      · change (rb.x2 - rb.x4) &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 (((rem + 1) / 8) * 8)
        rw [hx0_eq, and_not7_ofNat_eq hrem_lt]
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_steps 1
      sym_branch hdone
      · exfalso
        have hne43 : rb.x4 ≠ rb.x3 := by
          rw [hx4, hx3]; intro h
          have hk_eq := (add_ofNat_eq_iff rb0.x1 (by omega) hn_lt).mp h
          omega
        exact hne43 (by simpa using hdone)
      · refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            ptsTo rb0.x1 dq srcBs ∗
            (DstPrefix rb0.x0 srcBs srcBs.length k ∗ StackBelow rb0.sp cap))
          (by sep_cancel) ?_
        memmove_load 0x5c k 1 hx4
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            DstPrefix rb0.x0 srcBs srcBs.length k ∗
            (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
          (by sep_cancel) ?_
        memmove_fwd_store 0x60 k 1 hx1
        sym_steps 1
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            DstPrefix rb0.x0 srcBs srcBs.length (k + 1) ∗
            ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
          (by sep_cancel) ?_
        apply ih (k + 1) (by omega)
        · change rb.x1 + 1#64 = rb0.x0 + BitVec.ofNat 64 (k + 1)
          rw [hx1, AtomSep.atomAddr_add_off_add]
        · exact hx2
        · exact hx3
        · change rb.x4 + 1#64 = rb0.x1 + BitVec.ofNat 64 (k + 1)
          rw [hx4, AtomSep.atomAddr_add_off_add]
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem memmove_fwd_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hx0 : rb.x0 = rb0.x0)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hx3 : rb.x3 = BitVec.ofNat 64 srcBs.length)
    (hx4 : rb.x4 = rb0.x1)
    (hx5 : rb.x5 = rb0.x1 - BitVec.ofNat 64 srcBs.length)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x38)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsToUninit rb0.x0 srcBs.length ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  rw [dstPrefix_zero rb0.x0 srcBs srcBs.length]
  sym_branch hmisalign
  · sym_steps 2
    apply memmove_fwd_tail_disj srcBs.length 0 0 rb0 hn_lt hdst_bound (Nat.zero_add _)
    · rfl
    · change rb.x0 = rb0.x0 + 0#64; rw [hx0, AtomSep.atomAddr_add_zero]
    · change rb.x3 = BitVec.ofNat 64 (0 + srcBs.length); rw [hx3, Nat.zero_add]
    · change rb.x4 = rb0.x1 + 0#64; rw [hx4, AtomSep.atomAddr_add_zero]
    · exact hx7
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · sym_steps 3
    apply memmove_fwd_head_disj srcBs.length 0 rb0 hn_lt hdst_bound (Nat.zero_add _)
    · change rb.x0 = rb0.x0 + 0#64; rw [hx0, AtomSep.atomAddr_add_zero]
    · change rb.x5 + (rb.x2 <<< 1) = rb0.x1 + BitVec.ofNat 64 srcBs.length
      rw [hx5, hx2, memmove_src_end]
    · change rb.x4 + rb.x3 = rb0.x1 + BitVec.ofNat 64 srcBs.length
      rw [hx4, hx3]
    · change rb.x4 = rb0.x1 + 0#64; rw [hx4, AtomSep.atomAddr_add_zero]
    · exact hx7
    · exact hx30
    · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_bwd_bytes_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_le : rem ≤ srcBs.length)
    (hx3 : rb.x3 = BitVec.ofNat 64 rem)
    (hx4 : rb.x4 = rb0.x1)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xc0)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstSuffix rb0.x0 srcBs rem ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing rb with
  | zero =>
    sym_branch hzero
    · rw [dstSuffix_zero]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs)
        (by sep_cancel) ?_
      apply memmove_ret_disj rb0
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso; rw [hx3] at hzero; cases hzero
  | succ rem ih =>
    sym_branch hzero
    · exfalso
      have h0 : rb.x3 = 0#64 := eq_of_beq hzero
      have ht := congrArg BitVec.toNat (hx3.symm.trans h0)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega)] at ht
      omega
    · sym_steps 1
      have hx3' : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
        rw [bv64_ofNat_sub (show 1 ≤ rem + 1 by omega), Nat.add_sub_cancel]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          ptsTo rb0.x1 dq srcBs ∗
          (DstSuffix rb0.x0 srcBs (rem + 1) ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_load 0xc8 rem 1 (by rw [hx4, hx3, hx3'])
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstSuffix rb0.x0 srcBs (rem + 1) ∗
          (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_bwd_store 0xcc (rem + 1) rem 1 (by rw [hx7, hx3, hx3'])
      sym_steps 1
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstSuffix rb0.x0 srcBs rem ∗
          ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
        (by sep_cancel) ?_
      apply ih (by omega)
      · change rb.x3 - 1#64 = BitVec.ofNat 64 rem; rw [hx3, hx3']
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem memmove_bwd_words_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (words remOrig : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_le : remOrig ≤ srcBs.length)
    (hw_le : remOrig % 8 + words * 8 ≤ remOrig)
    (hx1 : rb.x1 = BitVec.ofNat 64 (remOrig % 8 + words * 8))
    (hx2 : rb.x2 = BitVec.ofNat 64 (remOrig % 8))
    (hx3 : rb.x3 = BitVec.ofNat 64 remOrig)
    (hx4 : rb.x4 = rb0.x1)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0x10c)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstSuffix rb0.x0 srcBs (remOrig % 8 + words * 8) ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction words generalizing rb with
  | zero =>
    sym_steps 2
    sym_branch hne
    · exfalso
      have hx12 : rb.x1 = rb.x2 := by rw [hx1, hx2, Nat.zero_mul, Nat.add_zero]
      simp [hx12] at hne
    · sym_steps 2
      rw [Nat.zero_mul, Nat.add_zero]
      apply memmove_bwd_bytes_disj (remOrig % 8) rb0 hn_lt hdst_bound (by omega)
      · change rb.x3 &&& 7#64 = BitVec.ofNat 64 (remOrig % 8)
        rw [hx3, and_7_ofNat_eq]
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ words ih =>
    sym_steps 2
    sym_branch hne
    · have hx1' : BitVec.ofNat 64 (remOrig % 8 + (words + 1) * 8) - 8#64 =
          BitVec.ofNat 64 (remOrig % 8 + words * 8) := by
        rw [bv64_ofNat_sub (by omega),
            show remOrig % 8 + (words + 1) * 8 - 8 = remOrig % 8 + words * 8 by omega]
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          ptsTo rb0.x1 dq srcBs ∗
          (DstSuffix rb0.x0 srcBs (remOrig % 8 + (words + 1) * 8) ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_load 0x104 (remOrig % 8 + words * 8) 8 (by rw [hx4, hx1, hx1'])
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstSuffix rb0.x0 srcBs (remOrig % 8 + (words + 1) * 8) ∗
          (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
        (by sep_cancel) ?_
      memmove_bwd_store 0x108 (remOrig % 8 + (words + 1) * 8) (remOrig % 8 + words * 8) 8
        (by rw [hx7, hx1, hx1'])
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
          DstSuffix rb0.x0 srcBs (remOrig % 8 + words * 8) ∗
          ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
        (by sep_cancel) ?_
      apply ih (by omega)
      · change rb.x1 - 8#64 = BitVec.ofNat 64 (remOrig % 8 + words * 8)
        rw [hx1, hx1']
      · exact hx2
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exfalso
      have hne12 : rb.x1 ≠ rb.x2 := by
        rw [hx1, hx2]; intro h
        have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show remOrig % 8 + (words + 1) * 8 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show remOrig % 8 < 2 ^ 64 by omega)] at ht
        omega
      exact hne12 (by simpa using hne)

private theorem memmove_bwd_tail_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rem : Nat) (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hrem_le : rem ≤ srcBs.length)
    (hx3 : rb.x3 = BitVec.ofNat 64 rem)
    (hx4 : rb.x4 = rb0.x1)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xd4)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        DstSuffix rb0.x0 srcBs rem ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  induction rem generalizing rb with
  | zero =>
    sym_steps 3
    sym_branch halign
    · sym_steps 3
      apply memmove_bwd_words_disj 0 0 rb0 hn_lt hdst_bound hrem_le (by omega)
      · exact hx3
      · change rb.x3 &&& 7#64 = 0#64; rw [hx3]; rfl
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_branch hzero
      · rw [dstSuffix_zero]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            StackBelow rb0.sp cap ∗ ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs)
          (by sep_cancel) ?_
        apply memmove_ret_disj rb0
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exfalso; rw [hx3] at hzero; cases hzero
  | succ rem ih =>
    sym_steps 3
    sym_branch halign
    · sym_steps 3
      have hdecomp : (rem + 1) % 8 + ((rem + 1) / 8) * 8 = rem + 1 := by omega
      rw [← hdecomp]
      apply memmove_bwd_words_disj ((rem + 1) / 8) (rem + 1) rb0 hn_lt hdst_bound hrem_le (by omega)
      · change rb.x3 = _; rw [hx3, hdecomp]
      · change rb.x3 &&& 7#64 = _; rw [hx3, and_7_ofNat_eq]
      · exact hx3
      · exact hx4
      · exact hx7
      · exact hx30
      · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · sym_branch hzero
      · exfalso
        have h0 : rb.x3 = 0#64 := eq_of_beq hzero
        have ht := congrArg BitVec.toNat (hx3.symm.trans h0)
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show rem + 1 < 2 ^ 64 by omega)] at ht
        omega
      · have hx2' : BitVec.ofNat 64 (rem + 1) - 1#64 = BitVec.ofNat 64 rem := by
          rw [bv64_ofNat_sub (show 1 ≤ rem + 1 by omega), Nat.add_sub_cancel]
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            ptsTo rb0.x1 dq srcBs ∗
            (DstSuffix rb0.x0 srcBs (rem + 1) ∗ StackBelow rb0.sp cap))
          (by sep_cancel) ?_
        memmove_load 0xe8 rem 1 (by rw [hx4, hx3, hx2'])
        sym_steps 1
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            DstSuffix rb0.x0 srcBs (rem + 1) ∗
            (ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap))
          (by sep_cancel) ?_
        memmove_bwd_store 0xf0 (rem + 1) rem 1
          (by simp only [hx7, hx3, BitVec.ofNat_add, BitVec.add_sub_cancel])
        sym_steps 1
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded memmoveAtom pl ∗ regsOwn _ ∗
            DstSuffix rb0.x0 srcBs rem ∗
            ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
          (by sep_cancel) ?_
        apply ih (by omega)
        · change rb.x3 - 1#64 = BitVec.ofNat 64 rem; rw [hx3, hx2']
        · exact hx4
        · exact hx7
        · exact hx30
        · exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem memmove_bwd_disj {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {cap : Nat}
    (rb0 : MachineRegs) {rb : MachineRegs}
    (hn_lt : srcBs.length < 2 ^ 64)
    (hdst_bound : rb0.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hx3 : rb.x3 = BitVec.ofNat 64 srcBs.length)
    (hx4 : rb.x4 = rb0.x1)
    (hx7 : rb.x7 = rb0.x0) (hx30 : rb.x30 = rb0.x30)
    (hcs : CalleeSavedPreserved rb0 rb) :
    Reaches onExit (pl.atomAddr memmoveAtom.id + BitVec.ofNat 64 0xbc)
      (CodeAtomLoaded memmoveAtom pl ∗ regsOwn rb ∗
        ptsToUninit rb0.x0 srcBs.length ∗
        ptsTo rb0.x1 dq srcBs ∗ StackBelow rb0.sp cap)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp cap ∗
        (ptsTo rb0.x0 .full srcBs ∗ ptsTo rb0.x1 dq srcBs ∗ ⌜rb'.x0 = rb0.x0⌝)) := by
  rw [dstSuffix_full rb0.x0 srcBs]
  sym_branch halign
  · apply memmove_bwd_tail_disj srcBs.length rb0 hn_lt hdst_bound (Nat.le_refl _)
      hx3 hx4 hx7 hx30
    exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · apply memmove_bwd_bytes_disj srcBs.length rb0 hn_lt hdst_bound (Nat.le_refl _)
      hx3 hx4 hx7 hx30
    exact CalleeSavedPreserved.trans hcs ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end VerifiedLibraries.MuslRust

end
