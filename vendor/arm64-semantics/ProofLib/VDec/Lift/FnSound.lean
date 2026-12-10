/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnInstSound
public import ProofLib.VDec.Lift.FnEdgeSound
import ProofLib.VDec.Lift.FnTermSound

/-!
# Once-and-for-All Soundness of the Full-Function Lifter (`VDec.Lift.FnSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Main Theorem (`liftFnAtom_sound`)**:
  For ANY `CodeAtom`, `FnMachCFG`, `FnHints`, and `IRFn` satisfying
  `checkFnDecompiled atom m hints fn = true` (certified per function by `by decide +kernel`),
  any `LowIR` proof `IRFnOk fn callees irSpec` together with `CalleeAbiEnv` bridges for called
  functions directly yields a standard `AtomSep.AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec`
  over abstract `pl : LinkPlacement` with **zero per-function assembly stepping or simulation
  proofs**.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 1. Straight-Line Instruction Sequence Soundness -/

theorem liftFnInsts_delta {lay : FrameLayout} {st st' : FnLiftState} {insts : List FnMachInst}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInsts lay st insts flavor stackArgs = some st') :
    ∃ delta : List Op, st'.revOps = delta ++ st.revOps := by
  induction insts generalizing st with
  | nil => simp only [liftFnInsts, Option.some.injEq] at hlift; subst hlift; exact ⟨[], rfl⟩
  | cons mi rest ih =>
    unfold liftFnInsts at hlift
    cases h1 : liftFnInst lay st mi flavor stackArgs with
    | none => simp [h1] at hlift
    | some st1 =>
      simp only [h1, bind, Option.bind] at hlift
      obtain ⟨d1, hd1⟩ := liftFnInst_delta hvalid h1
      obtain ⟨d2, hd2⟩ := ih hlift
      exact ⟨d2 ++ d1, by rw [hd2, hd1, List.append_assoc]⟩

theorem liftFnInsts_sound_tail_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : ∀ off', off' ∈ fnMachInstsCallRelocOffsets off insts → liveOff off') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  induction insts generalizing off st delta env rb P with
  | nil =>
    simp only [liftFnInsts, Option.some.injEq] at hlift; subst hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl)
    subst hd
    simpa [fnMachInstsByteLen] using hcont env P rb hrel hwp
  | cons mi rest ih =>
    unfold checkFnMachInsts at hchk
    obtain ⟨hchk1, hchkRest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    unfold checkFnMachInstsSym at hchkSym
    obtain ⟨hchkSym1, hchkSymRest⟩ := Bool.and_eq_true _ _ |>.mp hchkSym
    unfold liftFnInsts at hlift
    cases h1 : liftFnInst lay st mi flavor with
    | none => simp [h1] at hlift
    | some st1 =>
      simp only [h1, bind, Option.bind] at hlift
      obtain ⟨d1, hd1⟩ := liftFnInst_delta hvalid h1
      obtain ⟨d2, hd2⟩ := liftFnInsts_delta hvalid hlift
      have hdeq : delta = d2 ++ d1 :=
        List.append_cancel_right (hrev.symm.trans (by rw [hd2, hd1, List.append_assoc]))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      refine liftFnInst_sound_sp_on hvalid hctx hatom_align hcallees hchk1 hchkSym1 h1 hd1 hrel hwp ?_ hcallAddr
        (fun t ht => hgot mi (List.mem_cons_self ..) t ht)
        (fun hcall => hlive off (by simp [fnMachInstsCallRelocOffsets, hcall]))
      intro env1 P1 rb1 hrel1 hwp1
      refine ih hchkRest hchkSymRest hlift hd2 hrel1 hwp1 ?_
        (fun mi' hmi' t ht => hgot mi' (List.mem_cons_of_mem _ hmi') t ht)
        (fun off' hoff' => hlive off' (by
          unfold fnMachInstsCallRelocOffsets
          cases mi.reloc.isCall26 <;> simp [hoff']))
      intro env2 P2 rb2 hrel2 hwp2
      have hoff : off + mi.byteSize + fnMachInstsByteLen rest = off + fnMachInstsByteLen (mi :: rest) := by
        dsimp only [fnMachInstsByteLen]; omega
      rw [hoff]
      exact hcont env2 P2 rb2 hrel2 hwp2

theorem liftFnInsts_sound_tail_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnInsts_sound_tail_sp_on hvalid hctx hatom_align (hcallees.toOn (fun _ => True)) hchk hchkSym
    hlift hrev hrel hwp hcont hcallAddr hgot (fun _ _ => trivial)

/-- Backwards-compatible wrapper for `liftFnInsts_sound_tail_sp` accepting `CalleeAbiEnvTail`. -/
theorem liftFnInsts_sound_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) symSigs callees sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnInsts_sound_tail_sp hvalid hctx hatom_align (hcallees.toSp _ _) hchk hchkSym hlift hrev
    hrel hwp hcont hcallAddr hgot

/-- Backwards-compatible wrapper for `liftFnInsts_sound_tail` accepting `CalleeAbiEnv`. -/
theorem liftFnInsts_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnv onExit atom pl ctx lay.maxCalleeStack symSigs callees sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnInsts_sound_tail hvalid hctx hatom_align (hcallees.toTail (Nat.le_add_left _ _))
    hchk hchkSym hlift hrev hrel hwp hcont hcallAddr
    (fun mi hmi t ht => False.elim (checkFnMachInsts_noGot hchk mi hmi t ht))

/-- Live-site-gated straight-line instruction sequence soundness with incoming caller stack arguments and SP-aware/GOT callees. -/
theorem liftFnInsts_stack_sound_tail_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : ∀ off', off' ∈ fnMachInstsCallRelocOffsets off insts → liveOff off') :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  induction insts generalizing off st delta env rb P with
  | nil =>
    simp only [liftFnInsts, Option.some.injEq] at hlift; subst hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl)
    subst hd
    simpa [fnMachInstsByteLen] using hcont env P rb hrel hsa hwp
  | cons mi rest ih =>
    unfold checkFnMachInsts at hchk
    obtain ⟨hchk1, hchkRest⟩ := Bool.and_eq_true _ _ |>.mp hchk
    unfold checkFnMachInstsSym at hchkSym
    obtain ⟨hchkSym1, hchkSymRest⟩ := Bool.and_eq_true _ _ |>.mp hchkSym
    unfold liftFnInsts at hlift
    cases h1 : liftFnInst lay st mi flavor stackArgs with
    | none => simp [h1] at hlift
    | some st1 =>
      simp only [h1, bind, Option.bind] at hlift
      obtain ⟨d1, hd1⟩ := liftFnInst_delta hvalid h1
      obtain ⟨d2, hd2⟩ := liftFnInsts_delta hvalid hlift
      have hdeq : delta = d2 ++ d1 :=
        List.append_cancel_right (hrev.symm.trans (by rw [hd2, hd1, List.append_assoc]))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      refine liftFnInst_stack_sound_sp_on hvalid hctx hatom_align hcallees hchk1 hchkSym1 h1 hd1 hrel hsa hwp ?_ hcallAddr
        (fun t ht => hgot mi (List.mem_cons_self ..) t ht)
        (fun hcall => hlive off (by simp [fnMachInstsCallRelocOffsets, hcall]))
      intro env1 P1 rb1 hrel1 hsa1 hwp1
      refine ih hchkRest hchkSymRest hlift hd2 hrel1 hsa1 hwp1 ?_
        (fun mi' hmi' t ht => hgot mi' (List.mem_cons_of_mem _ hmi') t ht)
        (fun off' hoff' => hlive off' (by
          unfold fnMachInstsCallRelocOffsets
          cases mi.reloc.isCall26 <;> simp [hoff']))
      intro env2 P2 rb2 hrel2 hsa2 hwp2
      have hoff : off + mi.byteSize + fnMachInstsByteLen rest = off + fnMachInstsByteLen (mi :: rest) := by
        dsimp only [fnMachInstsByteLen]; omega
      rw [hoff]
      exact hcont env2 P2 rb2 hrel2 hsa2 hwp2

/-- Straight-line instruction sequence soundness with incoming caller stack arguments and SP-aware/GOT callees. -/
theorem liftFnInsts_stack_sound_tail_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {insts : List FnMachInst} {off : Nat} {st st' : FnLiftState} {allowGot : Bool}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInsts atom off insts allowGot = true)
    (hchkSym : checkFnMachInstsSym symSigs insts sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInsts lay st insts flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + fnMachInstsByteLen insts))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ mi ∈ insts, ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post :=
  liftFnInsts_stack_sound_tail_sp_on hvalid hctx hatom_align (hcallees.toOn (fun _ => True))
    hchk hchkSym hlift hrev hrel hsa hwp hcont hcallAddr hgot (fun _ _ => trivial)

/-! ## 6. Function Entry Bridge & Top-Level `liftFnAtom_sound` -/

/-- Agreement between entry argument locations `ssaLocs : List (Loc × Ty)` (GPR `.i64` or
    FP/SIMD `v0..v7` `.v128`) in `rb0` and concrete `args : List Val`. -/
@[expose] def valsMatchEntryLocs (rb0 : MachineRegs) : List (Loc × Ty) → List Val → Prop
  | [], [] => True
  | (.gpr idx, .i64) :: rest, .i64 v :: vrest =>
      rb0.readReg64 (.gpr idx) = v ∧ valsMatchEntryLocs rb0 rest vrest
  | (.vreg idx, .v128) :: rest, .v128 v :: vrest =>
      rb0.readVReg128 idx = v ∧ valsMatchEntryLocs rb0 rest vrest
  | _, _ => False

/-- Agreement between entry argument locations `ssaLocs : List (Loc × Ty)` (GPR `.i64`,
    FP/SIMD `v0..v7` `.v128`, or incoming caller stack argument `.stackArg sidx` `.i64`)
    in `(rb0, stackVals)` and concrete `args : List Val`. -/
@[expose] def valsMatchEntryLocsStack (rb0 : MachineRegs) (stackVals : List (BitVec 64)) :
    List (Loc × Ty) → List Val → Prop
  | [], [] => True
  | (.gpr idx, .i64) :: rest, .i64 v :: vrest =>
      rb0.readReg64 (.gpr idx) = v ∧ valsMatchEntryLocsStack rb0 stackVals rest vrest
  | (.vreg idx, .v128) :: rest, .v128 v :: vrest =>
      rb0.readVReg128 idx = v ∧ valsMatchEntryLocsStack rb0 stackVals rest vrest
  | (.stackArg sidx, .i64) :: rest, .i64 v :: vrest =>
      stackVals[sidx]? = some v ∧ valsMatchEntryLocsStack rb0 stackVals rest vrest
  | _, _ => False

theorem valsMatchEntryLocs_imp_stack {rb0 : MachineRegs} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val},
      valsMatchEntryLocs rb0 locs vs → valsMatchEntryLocsStack rb0 [] locs vs
  | [], [] => fun _ => trivial
  | [], _ :: _ => False.elim
  | (loc, ty) :: rest, vs => fun h => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals exact ⟨h.1, valsMatchEntryLocs_imp_stack h.2⟩

private theorem valsMatchEntryLocsStack_len {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val},
      valsMatchEntryLocsStack rb0 stackVals locs vs → vs.length = locs.length
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim h
  | (loc, ty) :: rest, vs, h => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals simp [valsMatchEntryLocsStack_len h.2]

private theorem valsMatchEntryLocsStack_gpr_getElem? {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k : Nat} {idx : BitVec 5},
      valsMatchEntryLocsStack rb0 stackVals locs vs →
      locs[k]? = some (.gpr idx, .i64) →
      vs[k]? = some (.i64 (rb0.readReg64 (.gpr idx)))
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: rest, vs, k, idx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨hloc, _⟩
            cases hloc <;> simp [h.1]
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hget ⊢
            exact valsMatchEntryLocsStack_gpr_getElem? h.2 hget

private theorem valsMatchEntryLocsStack_vreg_getElem? {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k : Nat} {idx : BitVec 5},
      valsMatchEntryLocsStack rb0 stackVals locs vs →
      locs[k]? = some (.vreg idx, .v128) →
      vs[k]? = some (.v128 (rb0.readVReg128 idx))
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: rest, vs, k, idx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨hloc, _⟩
            cases hloc <;> simp [h.1]
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hget ⊢
            exact valsMatchEntryLocsStack_vreg_getElem? h.2 hget

private theorem valsMatchEntryLocsStack_stackArg_getElem? {rb0 : MachineRegs} {stackVals : List (BitVec 64)} :
    ∀ {locs : List (Loc × Ty)} {vs : List Val} {k sidx : Nat},
      valsMatchEntryLocsStack rb0 stackVals locs vs →
      locs[k]? = some (.stackArg sidx, .i64) →
      ∃ v : BitVec 64, stackVals[sidx]? = some v ∧ vs[k]? = some (.i64 v)
  | [], _, _, _, _, hget => by simp at hget
  | (loc, ty) :: rest, vs, k, sidx, h, hget => by
      cases loc <;> cases ty <;> cases vs with
      | nil => exact False.elim h
      | cons v vrest =>
        cases v <;> try exact False.elim h
        all_goals
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hget
            rcases hget with ⟨hloc, _⟩
            cases hloc <;> exact ⟨_, h.1, rfl⟩
          | succ k' =>
            simp only [List.getElem?_cons_succ] at hget ⊢
            exact valsMatchEntryLocsStack_stackArg_getElem? h.2 hget

private theorem initFnBlockState_entry_stack_sound {pl : LinkPlacement} {lay : FrameLayout}
    {entryBin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty}
    {entrySA : List (Option Nat)} {rb0 : MachineRegs} {stackVals : List (BitVec 64)}
    {entryArgs : List Val} {atomBase : BitVec 64}
    (hchk : checkEntryBin entryBin lay.numStackArgs = true)
    (hinit : initFnBlockState lay entryBin = some (st0, paramTys))
    (hsa_blk : blockStackArgs lay entryBin = some entrySA)
    (hsp_bound : lay.frameSize ≤ rb0.sp.toNat)
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hvm : valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs) :
    FnStateRel pl lay rb0 st0 entryArgs.reverse rb0 atomBase ∧
    StackArgsRel lay stackVals entrySA st0.nextId entryArgs.reverse ∧
    st0.slots = List.replicate lay.numSlots none := by
  unfold checkEntryBin at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hchk
  obtain ⟨⟨⟨⟨hsp0, hfl0⟩, hsymAll⟩, hssaAll⟩, _⟩ := hchk
  obtain ⟨hd, hvd, hspT, hspLo, hspHi, hspAl, hslLen, _, hflNext, hgprT, hvregT, hslotT⟩ :=
    initFnBlockState_spec hinit
  simp only [hfl0, Bool.false_eq_true, ↓reduceIte] at hflNext
  have hlen : entryArgs.length = entryBin.ssaLocs.length := valsMatchEntryLocsStack_len hvm
  have hslots_none : ∀ (sid : Nat) (sv : SymVal), (st0.slots[sid]?).join = some sv → False := by
    intro sid sv hs
    rcases hslotT sid sv hs with ⟨_, hmem⟩ | ⟨k, ty, _, hgetk, _, _⟩
    · have := hsymAll (.slot sid, sv) hmem; simp at this
    · have := hssaAll (.slot sid, ty) (List.mem_of_getElem? hgetk); simp at this
  have hslots_eq : st0.slots = List.replicate lay.numSlots none := by
    apply List.ext_getElem
    · simp [hslLen]
    · intro i hi1 hi2
      rw [List.getElem_replicate]
      cases hget : st0.slots[i] with
      | none => rfl
      | some sv =>
        exfalso; apply hslots_none i sv
        rw [List.getElem?_eq_getElem hi1, hget]; rfl
  have hsa_rel : StackArgsRel lay stackVals entrySA st0.nextId entryArgs.reverse := by
    obtain ⟨hlen_sa, hok_sa⟩ := blockStackArgs_spec hsa_blk
    refine ⟨hlen_sa, fun sidx id hget => ?_⟩
    obtain ⟨k, hk, hgetk, hid_eq⟩ := hok_sa sidx id hget
    subst hid_eq
    obtain ⟨v, hv_stack, hvs_k⟩ := valsMatchEntryLocsStack_stackArg_getElem? hvm hgetk
    have hrev_k := envGet_reverse_of_getElem?' entryArgs id _ hvs_k
    rw [hlen, ← hflNext.2] at hrev_k
    exact ⟨by rw [hflNext.2]; exact hk, v, hv_stack, hrev_k⟩
  refine ⟨{
    depth := hd
    vdepth := hvd
    slots_len := hslLen
    len_eq := by simp [hlen, hflNext.2]
    sp_bound := hsp_bound
    sp_align := hsp_align
    sp_eq := by rw [hspT, hsp0]; simp
    sp_range := by rw [hspT]; exact ⟨hspLo, hspHi⟩
    sp_off_align := by rw [hspT]; exact hspAl
    d_saved := SimdCalleePreservedMask.refl _ rb0
    gpr_ok := ?_
    vreg_ok := by
      intro idx id hv
      obtain ⟨k, hk, hgetk, rfl⟩ := hvregT idx id hv
      have hget_v := valsMatchEntryLocsStack_vreg_getElem? hvm hgetk
      have hrev_v := envGet_reverse_of_getElem?' entryArgs id _ hget_v
      rw [hlen, ← hflNext.2] at hrev_v
      exact ⟨by rw [hflNext.2]; exact hk, hrev_v⟩
    slots_wf := fun sid sv hs => (hslots_none sid sv hs).elim
    flags_ok := fun _ hf => by rw [hflNext.1] at hf; cases hf }, hsa_rel, hslots_eq⟩
  intro idx sv h31 hg
  rcases hgprT idx sv h31 hg with ⟨hsym_sv, hmem⟩ | ⟨k, ty, hk, hgetk, _, rfl⟩
  · have h1 := hsymAll (.gpr idx, sv) hmem
    cases sv with
    | ssa _ _ | entrySp _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at h1
    | savedCallee c =>
      have hidx : idx = c.toIdx := beq_iff_eq.mp h1
      subst hidx
      exact ⟨trivial, (CalleeReg.read_eq_readReg64 rb0 c).symm⟩
  · have h1 := hssaAll (.gpr idx, ty) (List.mem_of_getElem? hgetk)
    cases ty with
    | i32 | v128 | flags => simp at h1
    | i64 =>
      have hget_v := valsMatchEntryLocsStack_gpr_getElem? hvm hgetk
      have hrev_v := envGet_reverse_of_getElem?' entryArgs k _ hget_v
      rw [hlen, ← hflNext.2] at hrev_v
      exact ⟨by rw [hflNext.2]; exact hk, hrev_v⟩

private theorem liftFnBlocks_getElem? (flavor : AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List BasicBlock) (k : Nat) (irb : BasicBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs →
      irbs[k]? = some irb →
      ∃ mb, mbs[k]? = some mb ∧ liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs
  induction mbs generalizing idx with
  | nil =>
    intro irbs k irb h hget
    simp only [liftFnBlocks, Option.some.injEq] at h; subst h; simp at hget
  | cons mb rest ih =>
    intro irbs k irb h hget
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        simp only [hrest, Option.some.injEq] at h; subst h
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨mb, rfl, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨mb', hmb', hlb'⟩ := ih (idx + 1) irRest k' irb hrest hget
          exact ⟨mb', hmb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

private theorem liftFnBlocks_of_mach_getElem? (flavor : AbiFlavor) (m : FnMachCFG) (hints : FnHints) :
    ∀ (idx : Nat) (mbs : List FnMachBlock) (irbs : List BasicBlock) (k : Nat) (mb : FnMachBlock),
      liftFnBlocks m hints idx mbs flavor = some irbs →
      mbs[k]? = some mb →
      ∃ irb, liftFnBlock m hints (idx + k) mb flavor = some irb := by
  intro idx mbs
  induction mbs generalizing idx with
  | nil => intro _ _ _ _ hget; simp at hget
  | cons mb0 rest ih =>
    intro irbs k mb h hget
    unfold liftFnBlocks at h
    cases hb : liftFnBlock m hints idx mb0 flavor with
    | none => simp [hb] at h
    | some irb0 =>
      simp only [hb, bind, Option.bind] at h
      cases hrest : liftFnBlocks m hints (idx + 1) rest flavor with
      | none => simp [hrest] at h
      | some irRest =>
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          exact ⟨irb0, by simpa using hb⟩
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          obtain ⟨irb', hlb'⟩ := ih (idx + 1) irRest k' mb hrest hget
          exact ⟨irb', by simpa [Nat.add_assoc, Nat.add_comm 1 k'] using hlb'⟩

/-- ABI-to-IR contract bridge for a full function with stack frame and direct calls. -/
structure FnAbiBridge (hints : FnHints) (entryBin : FnBlockInHint)
    (irSpec : IRCallSpec) (abiSpec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop where
  stackEq : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack
  pre_ok : ∀ (rb0 : MachineRegs),
    abiSpec.pre rb0 ⊢
      ∃ₛ args : List Val, ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗ irSpec.pre args
  post_ok : ∀ (rb0 rb' : MachineRegs) (args retVals : List Val),
    CalleeSavedPreservedFor flavor rb0 rb' →
    valsMatchEntryLocs rb0 entryBin.ssaLocs args →
    valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
    irSpec.post args retVals ⊢ abiSpec.post rb0 rb'

/-- Entry-SP-parametric ABI-to-IR contract bridge for full functions whose contract depends on
    `rb0.sp` (e.g. incoming 9th+ AAPCS64 stack arguments at `[rb0.sp + off]` or outgoing stack
    argument slots relative to `rb0.sp - frameSize`). -/
structure FnAbiBridgeSp (hints : FnHints) (entryBin : FnBlockInHint)
    (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop where
  stackEq : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack
  pre_ok : ∀ (rb0 : MachineRegs),
    abiSpec.pre rb0 ⊢
      ∃ₛ args : List Val, ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗ (irSpec rb0.sp).pre args
  post_ok : ∀ (rb0 rb' : MachineRegs) (args retVals : List Val),
    CalleeSavedPreservedFor flavor rb0 rb' →
    valsMatchEntryLocs rb0 entryBin.ssaLocs args →
    valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
    (irSpec rb0.sp).post args retVals ⊢ abiSpec.post rb0 rb'

/-- Lift an SP-agnostic `FnAbiBridge` into `FnAbiBridgeSp`. -/
theorem FnAbiBridge.toSp {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    (h : FnAbiBridge hints entryBin irSpec abiSpec flavor) :
    FnAbiBridgeSp hints entryBin (fun _ => irSpec) abiSpec flavor :=
  ⟨h.stackEq, h.pre_ok, h.post_ok⟩

/-- ABI-to-IR contract bridge for a full function with stack frame, direct calls, and
    incoming read-only caller stack arguments `[rb0.sp + 0 .. rb0.sp + 8 * stackVals.length)`. -/
structure FnAbiBridgeStack (hints : FnHints) (entryBin : FnBlockInHint)
    (irSpec : IRCallSpec) (abiSpec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop where
  stackEq : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack
  bridge_ok : ∀ (rb0 : MachineRegs),
    abiSpec.pre rb0 ⊢
      ∃ₛ (dq : Dfrac), ∃ₛ (stackVals : List (BitVec 64)), ∃ₛ (args : List Val),
        ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args ∧
          (∀ (rb' : MachineRegs) (retVals : List Val),
            CalleeSavedPreservedFor flavor rb0 rb' →
            valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
            stackArgsOwn rb0.sp dq stackVals ∗ irSpec.post args retVals ⊢ abiSpec.post rb0 rb')⌝ ∗
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre args

/-- Unified SP-parametric and stack-argument-aware ABI-to-IR contract bridge. -/
structure FnAbiBridgeStackSp (hints : FnHints) (entryBin : FnBlockInHint)
    (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec) (flavor : AbiFlavor := .sysv) : Prop where
  stackEq : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack
  bridge_ok : ∀ (rb0 : MachineRegs),
    abiSpec.pre rb0 ⊢
      ∃ₛ (dq : Dfrac), ∃ₛ (stackVals : List (BitVec 64)), ∃ₛ (args : List Val),
        ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args ∧
          (∀ (rb' : MachineRegs) (retVals : List Val),
            CalleeSavedPreservedFor flavor rb0 rb' →
            valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
            stackArgsOwn rb0.sp dq stackVals ∗ (irSpecFn rb0.sp).post args retVals ⊢ abiSpec.post rb0 rb')⌝ ∗
        stackArgsOwn rb0.sp dq stackVals ∗ (irSpecFn rb0.sp).pre args

theorem FnAbiBridgeStack.toSp {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    (h : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor) :
    FnAbiBridgeStackSp hints entryBin (fun _ => irSpec) abiSpec flavor :=
  ⟨h.stackEq, h.bridge_ok⟩

theorem FnAbiBridgeSp.toStackSp {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpecFn : BitVec 64 → IRCallSpec} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    (h : FnAbiBridgeSp hints entryBin irSpecFn abiSpec flavor) :
    FnAbiBridgeStackSp hints entryBin irSpecFn abiSpec flavor := by
  refine ⟨h.stackEq, fun rb0 => Entails.trans (h.pre_ok rb0) ?_⟩
  let Φ : Dfrac → List (BitVec 64) → List Val → SepProp := fun dq stackVals args =>
    ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args ∧
      (∀ (rb' : MachineRegs) (retVals : List Val),
        CalleeSavedPreservedFor flavor rb0 rb' →
        valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
        stackArgsOwn rb0.sp dq stackVals ∗ (irSpecFn rb0.sp).post args retVals ⊢ abiSpec.post rb0 rb')⌝ ∗
    stackArgsOwn rb0.sp dq stackVals ∗ (irSpecFn rb0.sp).pre args
  refine Entails.trans ?_ (sepExists_intro (fun dq => ∃ₛ stackVals, ∃ₛ args, Φ dq stackVals args) Dfrac.discarded)
  refine Entails.trans ?_ (sepExists_intro (fun stackVals => ∃ₛ args, Φ Dfrac.discarded stackVals args) [])
  refine sepExists_mono fun args => ?_
  dsimp only [Φ]
  refine pure_sepConj_elim_left fun hvm => ?_
  refine pure_sepConj_intro_left ⟨valsMatchEntryLocs_imp_stack hvm, fun rb' retVals hcs hret => ?_⟩ ?_
  · rw [stackArgsOwn_nil, emp_sepConj]
    exact h.post_ok rb0 rb' args retVals hcs hvm hret
  · rw [stackArgsOwn_nil, emp_sepConj]; exact Entails.rfl

theorem FnAbiBridgeStack.of_pre_post {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack)
    (hpre : ∀ (rb0 : MachineRegs),
      abiSpec.pre rb0 ⊢
        ∃ₛ (dq : Dfrac), ∃ₛ (stackVals : List (BitVec 64)), ∃ₛ (args : List Val),
          ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args⌝ ∗
          stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre args)
    (hpost : ∀ (rb0 rb' : MachineRegs) (dq : Dfrac) (stackVals : List (BitVec 64))
        (args retVals : List Val),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      stackArgsOwn rb0.sp dq stackVals ∗ irSpec.post args retVals ⊢ abiSpec.post rb0 rb') :
    FnAbiBridgeStack hints entryBin irSpec abiSpec flavor := by
  refine ⟨hstack, fun rb0 => Entails.trans (hpre rb0) ?_⟩
  refine sepExists_mono fun dq => sepExists_mono fun stackVals => sepExists_mono fun args => ?_
  refine pure_sepConj_elim_left fun hvm => ?_
  exact pure_sepConj_intro_left ⟨hvm, fun rb' retVals hcs hret =>
    hpost rb0 rb' dq stackVals args retVals hcs hvm hret⟩ Entails.rfl

theorem FnAbiBridge.toStack {hints : FnHints} {entryBin : FnBlockInHint}
    {irSpec : IRCallSpec} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    (h : FnAbiBridge hints entryBin irSpec abiSpec flavor) :
    FnAbiBridgeStack hints entryBin irSpec abiSpec flavor := by
  refine ⟨h.stackEq, fun rb0 => Entails.trans (h.pre_ok rb0) ?_⟩
  let Φ : Dfrac → List (BitVec 64) → List Val → SepProp := fun dq stackVals args =>
    ⌜valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs args ∧
      (∀ (rb' : MachineRegs) (retVals : List Val),
        CalleeSavedPreservedFor flavor rb0 rb' →
        valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.post args retVals ⊢ abiSpec.post rb0 rb')⌝ ∗
    stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre args
  refine Entails.trans ?_ (sepExists_intro (fun dq => ∃ₛ stackVals, ∃ₛ args, Φ dq stackVals args) Dfrac.discarded)
  refine Entails.trans ?_ (sepExists_intro (fun stackVals => ∃ₛ args, Φ Dfrac.discarded stackVals args) [])
  refine sepExists_mono fun args => ?_
  dsimp only [Φ]
  refine pure_sepConj_elim_left fun hvm => ?_
  refine pure_sepConj_intro_left ⟨valsMatchEntryLocs_imp_stack hvm, fun rb' retVals hcs hret => ?_⟩ ?_
  · rw [stackArgsOwn_nil, emp_sepConj]
    exact h.post_ok rb0 rb' args retVals hcs hvm hret
  · rw [stackArgsOwn_nil, emp_sepConj]; exact Entails.rfl

private theorem wpOps_nil_unreachable_reaches
    {onExit : ProcessOutcome → Prop} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {pc : BitVec 64} {F : SepProp}
    {post : BitVec 64 → SepProp} {ops : List Op} {env : List Val} {P : SepProp}
    {k : List Val → SepProp → Prop}
    (hops : ops = [])
    (hk : ∀ e Q, k e Q → False)
    (hwp : wpOps callees allocaBase ops env P k) :
    Reaches onExit pc (F ∗ P) post := by
  induction hwp with
  | nil h => exact False.elim (hk _ _ h)
  | step _ _ _ => cases hops
  | conseq hpre _ ih =>
      exact Reaches.conseq (sepConj_mono_right F hpre) (fun _ => Entails.rfl) (ih hops hk)
  | bupd _ ih =>
      exact Reaches.bupd_left (bupd_frame_l F _) (ih hops hk)
  | @pure_left _ _ φ P0 _ _ ih =>
      refine Reaches.conseq
        (Entails.of_eq (show F ∗ (⌜φ⌝ ∗ P0) = ⌜φ⌝ ∗ (F ∗ P0) by sep_perm))
        (fun _ => Entails.rfl) ?_
      exact Reaches.pure_left fun hφ => ih hφ hops hk
  | @exists_left α _ _ f _ _ ih =>
      refine Reaches.conseq
        (Entails.of_eq (show F ∗ (∃ₛ x, f x) = ∃ₛ x, (F ∗ f x) by
          simp only [sepExists_sepConj_right]))
        (fun _ => Entails.rfl) ?_
      exact Reaches.exists_left fun x => ih x hops hk
  | @materialize_uninit _ _ R _ addr len _ ih =>
      exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
        (Reaches.materialize_uninit addr len fun bs hbs =>
          Reaches.conseq (by sep_perm) (fun _ => Entails.rfl) (ih bs hbs hops hk))

private theorem stackBelow_le_sp (sp : BitVec 64) (cap : Nat) :
    StackBelow sp cap ⊢ ⌜cap ≤ sp.toNat⌝ ∗ StackBelow sp cap := by
  unfold StackBelow
  refine pure_sepConj_elim_left fun hcap => ?_
  exact pure_sepConj_intro_left hcap (pure_sepConj_intro_left hcap Entails.rfl)

private theorem checkFnDecompiledGotAt_entry {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor} {entryBin : FnBlockInHint}
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) :
    hints.layout.checkValid = true ∧
    fn.entry = m.entry ∧
    fn.allocas = hints.layout.allocaSizes ∧
    checkEntryBin entryBin hints.layout.numStackArgs = true ∧
    ∃ entryMb stEntry entryParamTys,
      m.blocks[m.entry]? = some entryMb ∧
      entryMb.startOff = m.entryOff ∧
      initFnBlockState hints.layout entryBin = some (stEntry, entryParamTys) := by
  unfold checkFnDecompiledGotAt at hdec
  have hlift : liftFnAt m hints flavor = some fn := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hdec).2
  unfold liftFnAt at hlift
  by_cases hvalid : hints.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte, hentryBin, bind, Option.bind] at hlift
      cases hEntryMb : m.blocks[m.entry]? with
      | none => simp [hEntryMb] at hlift
      | some entryMb =>
        simp only [hEntryMb] at hlift
        by_cases hOff0 : (entryMb.startOff != m.entryOff) = true
        · simp [hOff0] at hlift
        · have hStart0 : entryMb.startOff = m.entryOff := by
            simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hOff0
          simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
          by_cases hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true
          · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            cases hirBlocks : liftFnBlocks m hints 0 m.blocks flavor with
            | none => simp [hirBlocks] at hlift
            | some irBlocks =>
              simp only [hirBlocks, Option.some.injEq] at hlift
              subst hlift
              obtain ⟨_, hlb⟩ := liftFnBlocks_of_mach_getElem? flavor m hints 0 m.blocks irBlocks m.entry entryMb hirBlocks hEntryMb
              rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
              simp only [hentryBin, bind, Option.bind] at hlb
              cases hinit : initFnBlockState hints.layout entryBin with
              | none => simp [hinit] at hlb
              | some p0 =>
                exact ⟨hvalid, rfl, rfl, hEchk, entryMb, p0.1, p0.2, rfl, hStart0, rfl⟩
          · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift

private theorem reaches_right3_exists {α : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ Φ x) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, Φ x)) post := by
  refine Reaches.conseq (Entails.of_eq (show A ∗ B ∗ C ∗ (∃ₛ x, Φ x) = ∃ₛ x, (A ∗ B ∗ C ∗ Φ x) by
    simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl) ?_
  exact Reaches.exists_left h

private theorem reaches_right3_pure {φ : Prop} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {A B C P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ P) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ P)) post := by
  refine Reaches.conseq (Entails.of_eq (show A ∗ B ∗ C ∗ (⌜φ⌝ ∗ P) = ⌜φ⌝ ∗ (A ∗ B ∗ C ∗ P) by sep_perm))
    (fun _ => Entails.rfl) ?_
  exact Reaches.pure_left h

/-- Block-level transfer from an `IRReachesExit` derivation to machine-level `Reaches` at an
    arbitrary `finalPost : BitVec 64 → SepProp`, preserving read-only incoming caller stack
    arguments `stackArgsOwn rb0.sp dq stackVals`, combining a uniform return-post finisher
    `hRetPost` (for both `ret` and tail-call exits) with an early-exit machine hook `hExitHook`
    for blocks where `exitHook` fires. -/
theorem liftFnBlock_reaches_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)}
    {irPost irTailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {finalPost : BitVec 64 → SepProp}
    {bid : BlockId} {args : List Val} {P : SepProp}
    {mb : FnMachBlock} {bin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty}
    {blockSA : List (Option Nat)} {rb : MachineRegs}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hsp_bound : hints.layout.frameSize ≤ rb0.sp.toNat)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hreach : IRReachesExit fn callees (allocaBaseOf hints.layout rb0.sp) irPost irTailPost exitHook
      bid args P)
    (hRetAlloca : ∀ (retVals : List Val),
      irPost retVals ⊢ |==>
        (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗
          (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)))
    (hRetPost : ∀ (rb' : MachineRegs) (retVals : List Val),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗
        (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ⊢
        |==> finalPost rb0.x30)
    (hExitHook : ∀ bid args P mb bin st0 paramTys blockSA rb,
      exitHook bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hmb : m.blocks[bid]? = some mb)
    (hbin : hints.blockIns[bid]? = some bin)
    (hinit : initFnBlockState hints.layout bin = some (st0, paramTys))
    (hba : blockStackArgs hints.layout bin = some blockSA)
    (hrel : FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P)
      finalPost := by
  unfold checkFnDecompiledGotAt at hdec
  obtain ⟨hchkAtom, hliftEq⟩ := Bool.and_eq_true _ _ |>.mp hdec
  have hlift : liftFnAt m hints flavor = some fn := beq_iff_eq.mp hliftEq
  unfold liftFnAt at hlift
  by_cases hvalid : hints.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte] at hlift
      cases hentryBin : hints.blockIns[m.entry]? with
      | none => simp [hentryBin] at hlift
      | some entryBin =>
        simp only [hentryBin, bind, Option.bind] at hlift
        cases hEntryMb : m.blocks[m.entry]? with
        | none => simp [hEntryMb] at hlift
        | some entryMb =>
          simp only [hEntryMb] at hlift
          by_cases hOff0 : (entryMb.startOff != m.entryOff) = true
          · simp [hOff0] at hlift
          · simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
            by_cases hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true
            · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
              cases hirBlocks : liftFnBlocks m hints 0 m.blocks flavor with
              | none => simp [hirBlocks] at hlift
              | some irBlocks =>
                simp only [hirBlocks, Option.some.injEq] at hlift
                subst hlift
                let lay := hints.layout
                let SA := stackArgsOwn rb0.sp dq stackVals
                have hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
                    ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
                      initFnBlockState lay bin = some (stTgt, paramTys) := by
                  intro bid b hb
                  obtain ⟨_, hlb⟩ := liftFnBlocks_of_mach_getElem? flavor m hints 0 m.blocks irBlocks bid b hirBlocks hb
                  rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                  cases hbin' : hints.blockIns[bid]? with
                  | none => simp [hbin'] at hlb
                  | some bin' =>
                    simp only [hbin', bind, Option.bind] at hlb
                    cases hinit' : initFnBlockState hints.layout bin' with
                    | none => simp [hinit'] at hlb
                    | some p0 => exact ⟨bin', p0.1, p0.2, rfl, hinit'⟩
                induction hreach generalizing mb bin st0 paramTys blockSA rb with
                | exit_hook hex =>
                  exact hExitHook _ _ _ mb bin st0 paramTys blockSA rb hex hmb hbin hinit hba hrel hsa
                | conseq hpre _ ih =>
                  refine Reaches.conseq (sepConj_mono_right ctx (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hpre)))))
                    (fun _ => Entails.rfl)
                    (ih hmb hbin hinit hba hrel hsa)
                | bupd hupd _ ih =>
                  refine Reaches.bupd_left
                    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hupd)))))
                      (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                        (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l SA _)))))
                        (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
                          (sepConj_mono_right _ (bupd_frame_l _ _))))
                          (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _ (bupd_frame_l _ _)))
                            (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _))))))
                    (ih hmb hbin hinit hba hrel hsa)
                | @pure_left _ args' φ P0 _ ih =>
                  refine Reaches.conseq (Entails.of_eq (show
                    ctx ∗ regsOwn rb ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                      SA ∗ (⌜φ⌝ ∗ P0) =
                    ⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                      SA ∗ P0) by sep_perm))
                    (fun _ => Entails.rfl) ?_
                  apply Reaches.pure_left; intro hφ
                  exact ih hφ hmb hbin hinit hba hrel hsa
                | @exists_left α _ args' Φ _ ih =>
                  refine Reaches.conseq (Entails.of_eq (show
                    ctx ∗ regsOwn rb ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                      SA ∗ (∃ₛ x, Φ x) =
                    ∃ₛ x, (ctx ∗ regsOwn rb ∗
                      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                      framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                      SA ∗ Φ x)
                    by simp only [sepExists_sepConj_right])) (fun _ => Entails.rfl) ?_
                  apply Reaches.exists_left; intro x
                  exact ih x hmb hbin hinit hba hrel hsa
                | @materialize_uninit _ args' R addr len _ ih =>
                  exact Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                    (Reaches.materialize_uninit addr len fun bs hbs =>
                      Reaches.conseq (by sep_perm) (fun _ => Entails.rfl)
                        (ih bs hbs hmb hbin hinit hba hrel hsa))
                | @step_block bid' args' P' irb K hgetIr hwp _ ih =>
                  obtain ⟨mb', hmb', hlb⟩ :=
                    liftFnBlocks_getElem? flavor m hints 0 m.blocks irBlocks bid' irb hirBlocks hgetIr
                  rw [hmb] at hmb'; simp only [Option.some.injEq] at hmb'; subst hmb'
                  rw [Nat.zero_add] at hlb; unfold liftFnBlock at hlb
                  have hinit' : initFnBlockState hints.layout bin = some (st0, paramTys) := hinit
                  have hba' : blockStackArgs hints.layout bin = some blockSA := hba
                  simp only [hbin, hinit', hba', bind, Option.bind] at hlb
                  by_cases hbu : mb.isUnreachable = true
                  · simp only [hbu, ↓reduceIte, Option.some.injEq] at hlb
                    subst hlb
                    unfold wpBlock at hwp; dsimp only [wpTerm] at hwp
                    exact Reaches.conseq
                      (Entails.of_eq (show
                        ctx ∗ regsOwn rb ∗
                          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                          framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                          SA ∗ P' =
                        (ctx ∗ regsOwn rb ∗
                          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                          framePrivateOwn pl lay rb0 args'.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
                          SA) ∗ P'
                        by sep_perm))
                      (fun _ => Entails.rfl)
                      (wpOps_nil_unreachable_reaches rfl (fun _ _ h => h) hwp)
                  simp only [Bool.eq_false_iff.mpr hbu, Bool.false_eq_true, ↓reduceIte] at hlb
                  cases hinsts : liftFnInsts hints.layout st0 mb.insts flavor blockSA with
                  | none => simp [hinsts] at hlb
                  | some st1 =>
                    simp only [hinsts] at hlb
                    cases hterm : liftFnTerm m hints st1 (mb.startOff + fnMachInstsByteLen mb.insts) mb.term flavor blockSA with
                    | none => simp [hterm] at hlb
                    | some p2 =>
                      rcases p2 with ⟨irTerm, st2⟩
                      simp only [hterm, Option.some.injEq] at hlb; subst hlb
                      obtain ⟨hatom_al, hchkB, hchkSymInsts⟩ := checkFnMachAtom_block hchkAtom hmb
                      have hchkTermSym := checkFnMachAtom_block_term_sym hchkAtom hmb
                      unfold checkFnMachBlock at hchkB
                      obtain ⟨hchkInsts, hchkTerm⟩ := Bool.and_eq_true _ _ |>.mp hchkB
                      have hrev0 : st0.revOps = [] := (initFnBlockState_spec hinit).2.2.2.2.2.2.2.1
                      obtain ⟨dInsts, hdInsts⟩ := liftFnInsts_delta hvalid hinsts
                      obtain ⟨dTerm, hdTerm⟩ := liftFnTerm_delta hvalid hall64 hterm
                      have hops_eq : st2.revOps.reverse = dInsts.reverse ++ dTerm.reverse := by
                        rw [hdTerm, hdInsts, hrev0, List.append_nil, List.reverse_append]
                      unfold wpBlock at hwp; dsimp only at hwp; rw [hops_eq] at hwp
                      have hbu_false : mb.isUnreachable = false := Bool.eq_false_iff.mpr hbu
                      refine liftFnInsts_stack_sound_tail_sp_on hvalid hctx hatom_al hcallees hchkInsts hchkSymInsts hinsts hdInsts
                        hrel hsa hwp ?_ hcallAddr
                        (fun mi hmi t ht => gotSlotsOk_of_mem_block_inst hgot (List.mem_of_getElem? hmb) hmi ht)
                        (fun off' hoff' => mem_liveCallOffsets_of_inst_off (List.mem_of_getElem? hmb) hbu_false hoff')
                      intro env1 Q1 rb1 hrel1 hsa1 hwp1
                      have hsa1_lt : ∀ (sidx id : Nat), (blockSA[sidx]?).join = some id → id < st1.nextId :=
                        fun sidx id hg => (hsa1.ok sidx id hg).1
                      refine liftFnTerm_stack_sound_tail_sp_on hvalid hall64 hctx hatom_al hcallees hcallAddr hchkTerm hchkTermSym
                        hsa1_lt hterm hdTerm hrel1 hwp1 hInitOfMach ?_ ?_ ?_
                        (fun t ht hcall => mem_liveCallOffsets_of_term (List.mem_of_getElem? hmb) hbu_false ht hcall)
                      · intro nextBid nextMb nextBin nextSt0 nextPT nextArgs Q2
                            hnextMb hnextBin hnextInit hnextRel hsaTrans hK2
                        obtain ⟨nextSA, hnextSA⟩ := initFnBlockState_has_blockStackArgs hnextInit
                        exact ih nextBid nextArgs Q2 hK2 hnextMb hnextBin hnextInit hnextSA hnextRel
                          (hsaTrans hsa1 nextSA hnextSA)
                      · intro retVals Q2 hcs hretMatch hpostIr
                        have hq_alloca :
                            Q2 ⊢ |==> (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                              (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) := by
                          rw [← bupd_trans]
                          exact Entails.trans hpostIr (bupd_mono (hRetAlloca retVals))
                        refine Reaches.bupd_left
                          (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA hq_alloca)))))
                            (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                              (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_l SA _)))))
                              (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1)
                                (sepConj_mono_right _ (bupd_frame_l _ _))))
                                (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb1) (bupd_frame_l _ _)))
                                  (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _)))))) ?_
                        have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
                          (env := env1) (nextId := st1.nextId) (slots := st1.slots) (atomBase := pl.atomAddr atom.id) hvalid
                        have hfree := stackBelow_free_uninit (sp := rb0.sp)
                          (rem := lay.maxCalleeStack) (frame := lay.frameSize) hsp_bound
                        rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
                        have hbupd_fin :
                            ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              SA ∗ (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                                (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ⊢
                            |==> finalPost rb0.x30 := by
                          refine Entails.trans (Entails.of_eq (show
                            ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
                              SA ∗ (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                                (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) =
                            (ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ∗
                            (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
                              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id)) by sep_perm)) ?_
                          refine Entails.trans (sepConj_mono_right _ hremerge) ?_
                          refine Entails.trans (bupd_frame_l _ _) ?_
                          rw [← bupd_trans (finalPost rb0.x30)]
                          refine bupd_mono ?_
                          refine Entails.trans (Entails.of_eq (show
                            (ctx ∗ regsOwn rb1 ∗
                              StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ∗
                            ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
                            ctx ∗ regsOwn rb1 ∗
                              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                                ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
                              SA ∗ (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals) by sep_perm)) ?_
                          rw [hfree]
                          exact Entails.trans (sepConj_elim_right ctx _)
                            (hRetPost rb1 retVals hcs hretMatch)
                        exact Reaches.bupd_left hbupd_fin
                          (Reaches.refl_post onExit rb0.x30 finalPost)
                      · intro rb' retVals Q2 hcs hretMatch hpostIr
                        have hq : Q2 ⊢ |==> (if lay.allocaSizes.isEmpty then irPost retVals else irTailPost retVals) := by
                          cases hA : hints.layout.allocaSizes with
                          | nil => simpa [lay, hA] using hpostIr
                          | cons a as => simpa [lay, hA] using hpostIr
                        refine Entails.trans (sepConj_mono_right (regsOwn rb')
                          (sepConj_mono_right _ (sepConj_mono_right SA hq))) ?_
                        refine Entails.trans (sepConj_mono_right (regsOwn rb')
                          (sepConj_mono_right _ (bupd_frame_l SA _))) ?_
                        refine Entails.trans (sepConj_mono_right (regsOwn rb') (bupd_frame_l _ _)) ?_
                        refine Entails.trans (bupd_frame_l _ _) ?_
                        rw [← bupd_trans (finalPost rb0.x30)]
                        exact bupd_mono (hRetPost rb' retVals hcs hretMatch)
            · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift

theorem liftFnBlock_reaches_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)}
    {irPost irTailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {finalPost : BitVec 64 → SepProp}
    {bid : BlockId} {args : List Val} {P : SepProp}
    {mb : FnMachBlock} {bin : FnBlockInHint} {st0 : FnLiftState} {paramTys : List Ty}
    {blockSA : List (Option Nat)} {rb : MachineRegs}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hsp_bound : hints.layout.frameSize ≤ rb0.sp.toNat)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hreach : IRReachesExit fn callees (allocaBaseOf hints.layout rb0.sp) irPost irTailPost exitHook
      bid args P)
    (hRetAlloca : ∀ (retVals : List Val),
      irPost retVals ⊢ |==>
        (allocasUninit (allocaBaseOf hints.layout rb0.sp) hints.layout.allocaSizes 0 ∗
          (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)))
    (hRetPost : ∀ (rb' : MachineRegs) (retVals : List Val),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗
        (if hints.layout.allocaSizes.isEmpty then irPost retVals else irTailPost retVals)) ⊢
        |==> finalPost rb0.x30)
    (hExitHook : ∀ bid args P mb bin st0 paramTys blockSA rb,
      exitHook bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hmb : m.blocks[bid]? = some mb)
    (hbin : hints.blockIns[bid]? = some bin)
    (hinit : initFnBlockState hints.layout bin = some (st0, paramTys))
    (hba : blockStackArgs hints.layout bin = some blockSA)
    (hrel : FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P)
      finalPost :=
  liftFnBlock_reaches_sp_on hctx hgot hdec hall64 hsp_bound (hcallees.toOn (· ∈ m.liveCallOffsets))
    hreach hRetAlloca hRetPost hExitHook hmb hbin hinit hba hrel hsa hcallAddr

private theorem liftFnAtom_reaches_from_entry_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint) (entryMb : FnMachBlock)
    (stEntry : FnLiftState) (entryParamTys : List Ty)
    (rb0 : MachineRegs) (dq : Dfrac) (stackVals : List (BitVec 64)) (entryArgs : List Val)
    (finalPost : BitVec 64 → SepProp)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hvalid : hints.layout.checkValid = true)
    (hfnEntry : fn.entry = m.entry)
    (hfnAllocas : fn.allocas = hints.layout.allocaSizes)
    (hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true)
    (hEntryMb : m.blocks[m.entry]? = some entryMb)
    (hStart0 : entryMb.startOff = m.entryOff)
    (hinitEntry : initFnBlockState hints.layout entryBin = some (stEntry, entryParamTys))
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hcap_bound : hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat)
    (hsp_bound : hints.layout.frameSize ≤ rb0.sp.toNat)
    (hEntryArgs : valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs)
    (hPostBridge : ∀ (rb' : MachineRegs) (retVals : List Val),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      stackArgsOwn rb0.sp dq stackVals ∗ irSpec.post entryArgs retVals ⊢ abiSpec.post rb0 rb')
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hinv : hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkExitWith inv exitHook fn callees irSpec)
    (hRetPost :
      (⌜rb0.x30 = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb') ⊢ |==> finalPost rb0.x30)
    (hExitHook : ∀ (bid : BlockId) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (blockSA : List (Option Nat)) (rb : MachineRegs),
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (ctx ∗ regsOwn rb0 ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.frameSize ∗
        stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre entryArgs)
      finalPost := by
  let lay := hints.layout
  let SA := stackArgsOwn rb0.sp dq stackVals
  obtain ⟨entrySA, hentrySA⟩ := initFnBlockState_has_blockStackArgs hinitEntry
  obtain ⟨hrelEntry, hsaEntry, hslotsEntry⟩ :=
    initFnBlockState_entry_stack_sound (atomBase := pl.atomAddr atom.id)
      hEchk hinitEntry hentrySA hsp_bound hsp_align hEntryArgs
  have hsplit := framePartition_split (pl := pl) (rb0 := rb0) (env := entryArgs.reverse)
    (nextId := stEntry.nextId) (atomBase := pl.atomAddr atom.id) hvalid
  rw [← hslotsEntry] at hsplit
  refine Reaches.conseq
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
      (sepConj_mono_right _ (sepConj_mono_left _ hsplit))))
      (Entails.of_eq (show
        ctx ∗ regsOwn rb0 ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
            framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id)) ∗
          (SA ∗ irSpec.pre entryArgs) =
        ctx ∗ regsOwn rb0 ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
          SA ∗ (irSpec.pre entryArgs ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) by sep_perm)))
    (fun _ => Entails.rfl) ?_
  have hva_ent :
      ctx ∗ regsOwn rb0 ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 entryArgs.reverse stEntry.nextId stEntry.slots (pl.atomAddr atom.id) ∗
        SA ∗ (irSpec.pre entryArgs ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0) ⊢
      ⌜∀ (i sz : Nat), lay.allocaSizes[i]? = some sz →
        (allocaBaseOf lay rb0.sp i).toNat + sz ≤ USER_VA_LIMIT⌝ :=
    Entails.trans (sepConj_elim_right ctx _)
      (Entails.trans (sepConj_elim_right (regsOwn rb0) _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _)
            (Entails.trans (sepConj_elim_right SA _)
              (Entails.trans (sepConj_elim_right (irSpec.pre entryArgs) _)
                (allocasUninit_va_bounds_all (fun i sz hi => frameLayout_alloca_pos hvalid hi)))))))
  refine Reaches.assert_pure hva_ent fun hva_all => ?_
  have hir0 := hok (allocaBaseOf lay rb0.sp) entryArgs (hinv hvalid hcap_bound hsp_align hva_all)
  rw [hfnEntry, hfnAllocas] at hir0
  have hrun := liftFnBlock_reaches_sp_on hctx hgot hdec hall64 hsp_bound hcallees hir0
    (fun retVals => by
      cases hA : lay.allocaSizes with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte, allocasUninit]
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _)
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (bupd_intro _))
    (fun rb' retVals hcs hretMatch => by
      have hpost_abi : SA ∗ irSpec.post entryArgs retVals ⊢ abiSpec.post rb0 rb' :=
        hPostBridge rb' retVals hcs hretMatch
      have hpost_body :
          SA ∗
            (if lay.allocaSizes.isEmpty then
                irSpec.post entryArgs retVals ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0
              else
                (match lay.allocaSizes with
                  | [] => fun rv => irSpec.post entryArgs rv ∗ allocasUninit (allocaBaseOf lay rb0.sp) [] 0
                  | _ => irSpec.post entryArgs) retVals) ⊢
          abiSpec.post rb0 rb' := by
        cases hA : lay.allocaSizes with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, allocasUninit, sepConj_emp]
          exact hpost_abi
        | cons a as =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          exact hpost_abi
      refine Entails.trans (sepConj_mono_right (regsOwn rb') (sepConj_mono_right _ hpost_body)) ?_
      refine Entails.trans ?_ hRetPost
      refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
      refine sepConj_mono (pure_intro rfl) ?_
      refine Entails.trans ?_ (sepExists_intro
        (fun rb'' => ⌜CalleeSavedPreservedFor flavor rb0 rb''⌝ ∗ regsOwn rb'' ∗
          StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.post rb0 rb'') rb')
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (sepConj_mono (pure_intro hcs) Entails.rfl))
    hExitHook
    hEntryMb hentryBin hinitEntry hentrySA hrelEntry hsaEntry hcallAddr
  rw [hStart0] at hrun
  exact hrun

/-- Stack-argument-aware entry-setup and whole-function transfer from `IRFnOkExitWith` to
    machine-level `Reaches` at an arbitrary `finalPost : BitVec 64 → SepProp` for a fixed
    16-byte-aligned entry register bank `rb0`. Handles incoming read-only caller stack arguments,
    stack-frame splitting, `alloca` VA bounds, normal/tail returns via `hRetPost`, and
    early-exit blocks via `hExitHook`. -/
theorem liftFnAtom_reaches_core_stack_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (rb0 : MachineRegs)
    (finalPost : BitVec 64 → SepProp)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStackSp hints entryBin irSpecFn abiSpec flavor)
    (hinv : hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkExitWith inv exitHook fn callees (irSpecFn rb0.sp))
    (hRetPost :
      (⌜rb0.x30 = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb') ⊢ |==> finalPost rb0.x30)
    (hExitHook : ∀ (dq : Dfrac) (stackVals : List (BitVec 64)) (entryArgs : List Val)
      (bid : BlockId) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (blockSA : List (Option Nat)) (rb : MachineRegs),
      valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.pre rb0)
      finalPost := by
  obtain ⟨hvalid, hfnEntry, hfnAllocas, hEchk, entryMb, stEntry, entryParamTys,
    hEntryMb, hStart0, hinitEntry⟩ := checkFnDecompiledGotAt_entry hdec hentryBin
  let lay := hints.layout
  let irSpec := irSpecFn rb0.sp
  -- Extract total capacity bound `frameSize + maxCalleeStack ≤ rb0.sp.toNat` and split StackBelow.
  have halloc : StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ⊢
      ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
        ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize := by
    refine Entails.trans (stackBelow_le_sp rb0.sp (lay.frameSize + lay.maxCalleeStack)) ?_
    have h := stackBelow_alloc (sp := rb0.sp)
      (cap := lay.frameSize + lay.maxCalleeStack) (frame := lay.frameSize)
      (Nat.le_add_right _ _)
    exact sepConj_mono_right _ (by simpa [Nat.add_sub_cancel_left] using h)
  refine Reaches.conseq
    (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb0)
      (sepConj_mono halloc (hbridge.bridge_ok rb0))))
    (fun _ => Entails.rfl) ?_
  apply reaches_right3_exists; intro dq
  apply reaches_right3_exists; intro stackVals
  apply reaches_right3_exists; intro entryArgs
  apply reaches_right3_pure; rintro ⟨hEntryArgs, hPostBridge⟩
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb0 ∗
      (⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
        ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
      (stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre entryArgs) =
    ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
      (⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        (ctx ∗ regsOwn rb0 ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize ∗
          stackArgsOwn rb0.sp dq stackVals ∗ irSpec.pre entryArgs))
    by sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.pure_left; intro hcap_bound
  apply Reaches.pure_left; intro hsp_bound
  exact liftFnAtom_reaches_from_entry_sp inv exitHook atom m hints fn callees irSpec abiSpec
    entryBin entryMb stEntry entryParamTys rb0 dq stackVals entryArgs finalPost
    hctx hgot hdec hall64 hentryBin hvalid hfnEntry hfnAllocas hEchk hEntryMb hStart0 hinitEntry
    hsp_align hcap_bound hsp_bound hEntryArgs hPostBridge hcallees hinv hok hRetPost
    (fun bid args P mb bin st0 paramTys blockSA rb hex hmb hbin hinit hba hrel hsa =>
      hExitHook dq stackVals entryArgs bid args P mb bin st0 paramTys blockSA rb
        hEntryArgs hcap_bound hex hmb hbin hinit hba hrel hsa)
    hcallAddr

theorem liftFnAtom_reaches_core_stack_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (rb0 : MachineRegs)
    (finalPost : BitVec 64 → SepProp)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStackSp hints entryBin irSpecFn abiSpec flavor)
    (hinv : hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkExitWith inv exitHook fn callees (irSpecFn rb0.sp))
    (hRetPost :
      (⌜rb0.x30 = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb') ⊢ |==> finalPost rb0.x30)
    (hExitHook : ∀ (dq : Dfrac) (stackVals : List (BitVec 64)) (entryArgs : List Val)
      (bid : BlockId) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (blockSA : List (Option Nat)) (rb : MachineRegs),
      valsMatchEntryLocsStack rb0 stackVals entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      blockStackArgs hints.layout bin = some blockSA →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      StackArgsRel hints.layout stackVals blockSA st0.nextId args.reverse →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P)
        finalPost)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.pre rb0)
      finalPost :=
  liftFnAtom_reaches_core_stack_sp_on inv exitHook atom m hints fn callees irSpecFn abiSpec
    entryBin rb0 finalPost hctx hgot hdec hall64 hentryBin hsp_align
    (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hinv hok hRetPost hExitHook hcallAddr

/-- Live-site-gated entry-setup and whole-function transfer from `IRFnOkExitWith` to machine-level
    `Reaches` at an arbitrary `finalPost : BitVec 64 → SepProp`. -/
theorem liftFnAtom_reaches_core_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (rb0 : MachineRegs)
    (finalPost : BitVec 64 → SepProp)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpecFn abiSpec flavor)
    (hinv : hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkExitWith inv exitHook fn callees (irSpecFn rb0.sp))
    (hRetPost :
      (⌜rb0.x30 = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb') ⊢ |==> finalPost rb0.x30)
    (hExitHook : ∀ (entryArgs : List Val) (bid : BlockId) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (rb : MachineRegs),
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        finalPost)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.pre rb0)
      finalPost := by
  obtain ⟨hvalid, hfnEntry, hfnAllocas, hEchk, entryMb, stEntry, entryParamTys,
    hEntryMb, hStart0, hinitEntry⟩ := checkFnDecompiledGotAt_entry hdec hentryBin
  let lay := hints.layout
  let irSpec := irSpecFn rb0.sp
  -- Extract total capacity bound `frameSize + maxCalleeStack ≤ rb0.sp.toNat` and split StackBelow.
  have halloc : StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ⊢
      ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
        ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize := by
    refine Entails.trans (stackBelow_le_sp rb0.sp (lay.frameSize + lay.maxCalleeStack)) ?_
    have h := stackBelow_alloc (sp := rb0.sp)
      (cap := lay.frameSize + lay.maxCalleeStack) (frame := lay.frameSize)
      (Nat.le_add_right _ _)
    exact sepConj_mono_right _ (by simpa [Nat.add_sub_cancel_left] using h)
  have hpre_eq := Entails.of_eq (show
      ctx ∗ regsOwn rb0 ∗
        (⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
          ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
        (∃ₛ args, ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗ irSpec.pre args) =
      ⌜lay.frameSize + lay.maxCalleeStack ≤ rb0.sp.toNat⌝ ∗
        ⌜lay.frameSize ≤ rb0.sp.toNat⌝ ∗
        (∃ₛ args, ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs args⌝ ∗
          (ctx ∗ regsOwn rb0 ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize ∗
            stackArgsOwn rb0.sp Dfrac.discarded [] ∗ irSpec.pre args))
      by
        simp only [stackArgsOwn_nil, emp_sepConj, sepExists_sepConj_right]
        congr 1; funext args; sep_perm)
  refine Reaches.conseq (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right _
    (sepConj_mono halloc (hbridge.pre_ok rb0)))) hpre_eq) (fun _ => Entails.rfl) ?_
  apply Reaches.pure_left; intro hcap_bound
  apply Reaches.pure_left; intro hsp_bound
  apply Reaches.exists_left; intro entryArgs
  apply Reaches.pure_left; intro hEntryArgs
  exact liftFnAtom_reaches_from_entry_sp inv exitHook atom m hints fn callees irSpec abiSpec
    entryBin entryMb stEntry entryParamTys rb0 Dfrac.discarded [] entryArgs finalPost
    hctx hgot hdec hall64 hentryBin hvalid hfnEntry hfnAllocas hEchk hEntryMb hStart0 hinitEntry
    hsp_align hcap_bound hsp_bound (valsMatchEntryLocs_imp_stack hEntryArgs)
    (fun rb' retVals hcs hret => by
      rw [stackArgsOwn_nil, emp_sepConj]
      exact hbridge.post_ok rb0 rb' entryArgs retVals hcs hEntryArgs hret)
    hcallees hinv hok hRetPost
    (fun bid args P mb bin st0 paramTys _ rb hex hmb hbin hinit _ hrel _ => by
      rw [stackArgsOwn_nil, emp_sepConj]
      exact hExitHook entryArgs bid args P mb bin st0 paramTys rb hEntryArgs hcap_bound hex hmb hbin hinit hrel)
    hcallAddr

/-- Entry-setup and whole-function transfer from `IRFnOkExitWith` to machine-level `Reaches` at an
    arbitrary `finalPost : BitVec 64 → SepProp` for a fixed 16-byte-aligned entry register bank `rb0`.
    Handles stack-frame splitting, `alloca` VA bounds, normal/tail returns via `hRetPost`, and
    early-exit blocks via `hExitHook`. -/
theorem liftFnAtom_reaches_core_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (rb0 : MachineRegs)
    (finalPost : BitVec 64 → SepProp)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hsp_align : rb0.sp.toNat % 16 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack)
      (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp
      m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpecFn abiSpec flavor)
    (hinv : hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkExitWith inv exitHook fn callees (irSpecFn rb0.sp))
    (hRetPost :
      (⌜rb0.x30 = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.post rb0 rb') ⊢ |==> finalPost rb0.x30)
    (hExitHook : ∀ (entryArgs : List Val) (bid : BlockId) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (rb : MachineRegs),
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        finalPost)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (ctx ∗ regsOwn rb0 ∗
        StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.pre rb0)
      finalPost :=
  liftFnAtom_reaches_core_sp_on inv exitHook atom m hints fn callees irSpecFn abiSpec entryBin rb0
    finalPost hctx hgot hdec hall64 hentryBin hsp_align (hcallees.toOn (· ∈ m.liveCallOffsets))
    hbridge hinv hok hRetPost hExitHook hcallAddr

private theorem liftFnAtom_sound_core_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (calleesFn : BitVec 64 → CalleeEnv) (irSpecFn : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (calleesFn sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStackSp hints entryBin irSpecFn abiSpec flavor)
    (hinv : ∀ (rb0 : MachineRegs),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv rb0.sp (allocaBaseOf hints.layout rb0.sp))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (calleesFn sp0) (irSpecFn sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (calleesFn sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp_align
  rw [hbridge.stackEq]
  exact liftFnAtom_reaches_core_stack_sp_on (inv rb0.sp) (fun _ _ _ _ _ => False)
    atom m hints fn (calleesFn rb0.sp) irSpecFn abiSpec entryBin rb0
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.post rb0 rb')
    hctx hgot hdec hall64 hentryBin hsp_align (hcallees rb0.sp) hbridge
    (hinv rb0) (hok rb0.sp).toExit
    (bupd_intro _)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => False.elim h)
    (hcallAddr rb0.sp)

private theorem liftFnAtom_sound_core_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (rb0 : MachineRegs),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkWith inv fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_core_sp (fun _ ab => inv ab) atom m hints fn (fun _ => callees) (fun _ => irSpec)
    abiSpec entryBin hctx hgot hdec hall64 hentryBin
    (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0)
    hbridge.toSp
    hinv
    (fun _ => hok) (fun _ => hcallAddr)

private theorem liftFnAtom_sound_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (rb0 : MachineRegs),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      rb0.sp.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout rb0.sp i).toNat + sz ≤ USER_VA_LIMIT) →
      inv (allocaBaseOf hints.layout rb0.sp))
    (hok : IRFnOkWith inv fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_core_stack inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees hbridge.toStack hinv hok hcallAddr

private theorem checkFnDecompiledAt_split {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor}
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true) :
    checkFnDecompiledGotAt atom m hints fn flavor = true ∧ m.hasGotRelocs = false := by
  unfold checkFnDecompiledAt at hdec
  obtain ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec
  exact ⟨Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, hlift⟩,
    checkFnMachAtom_noGot hmach⟩

private theorem liftFnTerm_withEntryOff0 (m : FnMachCFG) (hints : FnHints)
    (st : FnLiftState) (termOff : Nat) (term? : Option FnMachInst) (flavor : AbiFlavor)
    (stackArgs : List (Option Nat)) :
    liftFnTerm { m with entryOff := 0 } hints st termOff term? flavor stackArgs =
      liftFnTerm m hints st termOff term? flavor stackArgs := by
  cases term? <;> rfl

private theorem liftFnBlock_withEntryOff0 (m : FnMachCFG) (hints : FnHints)
    (bid : BlockId) (mb : FnMachBlock) (flavor : AbiFlavor) :
    liftFnBlock { m with entryOff := 0 } hints bid mb flavor =
      liftFnBlock m hints bid mb flavor := by
  simp only [liftFnBlock, liftFnTerm_withEntryOff0]

private theorem liftFnBlocks_withEntryOff0 (m : FnMachCFG) (hints : FnHints)
    (bid : BlockId) (mbs : List FnMachBlock) (flavor : AbiFlavor) :
    liftFnBlocks { m with entryOff := 0 } hints bid mbs flavor =
      liftFnBlocks m hints bid mbs flavor := by
  induction mbs generalizing bid with
  | nil => rfl
  | cons mb rest ih => simp only [liftFnBlocks, liftFnBlock_withEntryOff0, ih]

private theorem liftFnAt_withEntryOff0 (m : FnMachCFG) (hints : FnHints) (flavor : AbiFlavor) :
    liftFnAt { m with entryOff := 0 } hints flavor = liftFn m hints flavor := by
  simp only [liftFnAt, liftFn, liftFnBlocks_withEntryOff0]

private theorem checkFnMachAtom_withEntryOff0 (atom : CodeAtom) (m : FnMachCFG) (allowGot : Bool) :
    checkFnMachAtom atom { m with entryOff := 0 } allowGot = checkFnMachAtom atom m allowGot :=
  rfl

private theorem checkFnDecompiledGot_eq_zeroOff (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (flavor : AbiFlavor) :
    checkFnDecompiledGotAt atom { m with entryOff := 0 } hints fn flavor =
      checkFnDecompiledGot atom m hints fn flavor := by
  simp only [checkFnDecompiledGotAt, checkFnDecompiledGot, checkFnMachAtom_withEntryOff0,
    liftFnAt_withEntryOff0]

private theorem checkFnDecompiled_eq_zeroOff (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints)
    (fn : IRFn) (flavor : AbiFlavor) :
    checkFnDecompiledAt atom { m with entryOff := 0 } hints fn flavor =
      checkFnDecompiled atom m hints fn flavor := by
  simp only [checkFnDecompiledAt, checkFnDecompiled, checkFnMachAtom_withEntryOff0,
    liftFnAt_withEntryOff0]

private theorem checkFnDecompiledGot_zeroOff {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor}
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true) :
    checkFnDecompiledGotAt atom { m with entryOff := 0 } hints fn flavor = true := by
  rw [checkFnDecompiledGot_eq_zeroOff]; exact hdec

private theorem checkFnDecompiled_split {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor}
    (hdec : checkFnDecompiled atom m hints fn flavor = true) :
    checkFnDecompiledGotAt atom { m with entryOff := 0 } hints fn flavor = true ∧
      ({ m with entryOff := 0 } : FnMachCFG).hasGotRelocs = false :=
  checkFnDecompiledAt_split (m := { m with entryOff := 0 })
    (by rw [checkFnDecompiled_eq_zeroOff]; exact hdec)

private theorem checkFnDecompiledGotAt_allocas_eq {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints}
    {fn : IRFn} {flavor : AbiFlavor} {entryBin : FnBlockInHint}
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin) :
    fn.allocas = hints.layout.allocaSizes := by
  unfold checkFnDecompiledGotAt at hdec
  have hlift : liftFnAt m hints flavor = some fn := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp hdec).2
  unfold liftFnAt at hlift
  by_cases hvalid : hints.layout.checkValid = true
  · simp only [hvalid, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
    by_cases hlen : (hints.blockIns.length != m.blocks.length) = true
    · simp [hlen] at hlift
    · simp only [Bool.eq_false_iff.mpr hlen, Bool.false_eq_true, ↓reduceIte, hentryBin, bind, Option.bind] at hlift
      cases h2 : m.blocks[m.entry]? with
      | none => simp [h2] at hlift
      | some entryMb =>
        simp only [h2] at hlift
        by_cases hOff0 : (entryMb.startOff != m.entryOff) = true
        · simp [hOff0] at hlift
        · simp only [Bool.eq_false_iff.mpr hOff0, Bool.false_eq_true, ↓reduceIte] at hlift
          by_cases hEchk : checkEntryBin entryBin hints.layout.numStackArgs = true
          · simp only [hEchk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
            cases h3 : liftFnBlocks m hints 0 m.blocks flavor with
            | none => simp [h3] at hlift
            | some _ =>
              simp only [h3, Option.some.injEq] at hlift
              subst hlift; rfl
          · simp [Bool.eq_false_iff.mpr hEchk] at hlift
  · simp [Bool.eq_false_iff.mpr hvalid] at hlift

/-- Live-site-gated generalized soundness theorem with incoming caller stack arguments (`FnAbiBridgeStack`). -/
theorem liftFnAtom_sound_with_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ ab, AllocaBaseOk hints.layout.allocaSizes ab → inv ab)
    (hok : IRFnOkWith inv fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_core_stack inv atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun rb0 hvalid hcap hsp_align hva_all =>
      hinv (allocaBaseOf hints.layout rb0.sp) fun i sz hi =>
        let ⟨_, hnn, hal8⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
        ⟨hnn, hal8, hva_all i sz hi⟩)
    hok hcallAddr

/-- Generalized soundness theorem with incoming caller stack arguments (`FnAbiBridgeStack`). -/
theorem liftFnAtom_sound_with_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ ab, AllocaBaseOk hints.layout.allocaSizes ab → inv ab)
    (hok : IRFnOkWith inv fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_with_stack_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hinv hok halign hnonnull hcallAddr

/-- Live-site-gated generalized soundness theorem parameterized by a pure alloca-base invariant `inv`. -/
theorem liftFnAtom_sound_with_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ ab, AllocaBaseOk hints.layout.allocaSizes ab → inv ab)
    (hok : IRFnOkWith inv fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_with_stack_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hinv hok halign hnonnull hcallAddr

/-- Generalized soundness theorem parameterized by a pure alloca-base invariant `inv` implied
    by `AllocaBaseOk hints.layout.allocaSizes`. -/
theorem liftFnAtom_sound_with {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ ab, AllocaBaseOk hints.layout.allocaSizes ab → inv ab)
    (hok : IRFnOkWith inv fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_with_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hinv hok halign hnonnull hcallAddr

/-- Live-site-gated stack-alloca-aware soundness theorem with incoming caller stack arguments. -/
theorem liftFnAtom_sound_alloca_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq (checkFnDecompiled_split hdec).1 hentryBin
  exact liftFnAtom_sound_with_stack_on (AllocaBaseOk fn.allocas) atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge
    (fun ab hab => by rwa [hallocas]) hok halign hnonnull hcallAddr

/-- Stack-alloca-aware soundness theorem with incoming caller stack arguments (`FnAbiBridgeStack`). -/
theorem liftFnAtom_sound_alloca_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- Live-site-gated stack-alloca-aware soundness theorem (`liftFnAtom_sound_alloca_on`). -/
theorem liftFnAtom_sound_alloca_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hok halign hnonnull hcallAddr

/-- **Stack-Alloca-Aware Soundness Theorem (`liftFnAtom_sound_alloca`)**:
    Like `liftFnAtom_sound`, but provides `AllocaBaseOk fn.allocas allocaBase` (non-null, 8-byte
    aligned, and non-wrapping within `USER_VA_LIMIT`) to the `LowIR` proof `IRFnOkAlloca`. -/
theorem liftFnAtom_sound_alloca {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- Live-site-gated alignment-agnostic stack-alloca soundness theorem with incoming caller stack arguments. -/
theorem liftFnAtom_sound_alloca_bounds_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  obtain ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq hdecGot hentryBin
  simpa using liftFnAtom_sound_core_stack (AllocaBaseBoundsOk fn.allocas) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun rb0 hvalid hcap _ hva_all => by
      rw [hallocas]
      intro i sz hi
      let ⟨_, hnn⟩ := allocaBaseOf_nonNull hvalid hnonnull hcap hi
      exact ⟨hnn, hva_all i sz hi⟩)
    hok hcallAddr

/-- Alignment-agnostic stack-alloca soundness theorem with incoming caller stack arguments (`FnAbiBridgeStack`). -/
theorem liftFnAtom_sound_alloca_bounds_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hnonnull hcallAddr

/-- Live-site-gated alignment-agnostic stack-alloca soundness theorem (`liftFnAtom_sound_alloca_bounds_on`). -/
theorem liftFnAtom_sound_alloca_bounds_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hok hnonnull hcallAddr

/-- **Alignment-Agnostic Stack-Alloca Soundness Theorem (`liftFnAtom_sound_alloca_bounds`)**:
    Like `liftFnAtom_sound_alloca`, but provides `AllocaBaseBoundsOk fn.allocas allocaBase`
    (non-null and non-wrapping within `USER_VA_LIMIT`) without requiring `allAllocasAligned8`. -/
theorem liftFnAtom_sound_alloca_bounds {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hnonnull hcallAddr

/-- Live-site-gated soundness theorem with incoming caller stack arguments (`FnAbiBridgeStack`). -/
theorem liftFnAtom_sound_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_core_stack (fun _ => True) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- **Soundness Theorem with Incoming Caller Stack Arguments (`liftFnAtom_sound_stack`)**:
    Supports AAPCS64 functions receiving `>8` GPR incoming caller stack arguments (`Loc.stackArg`)
    via `FnAbiBridgeStack`. -/
theorem liftFnAtom_sound_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated main soundness theorem (`liftFnAtom_sound_on`). -/
theorem liftFnAtom_sound_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hok hcallAddr

/-- **Main Once-and-for-All Soundness Theorem (`liftFnAtom_sound`)**:
    Any function with stack frame, callee-saved spills/restores, escaped allocas, fallthrough
    blocks, and relocated `.call26` / `.call26Sret` direct calls whose `FnMachCFG` + `FnHints`
    lifts to `fn` and matches `atom` (certified per function by `by decide +kernel`) inherits a
    standard `AtomSep.AbiCallOk` from its `LowIR` proof `IRFnOk fn callees irSpec` and `CalleeAbiEnv`. -/
theorem liftFnAtom_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated multi-entry variant of `liftFnAtom_sound` concluding `AbiCallOk` at `pl.atomAddr atom.id + m.entryOff`. -/
theorem liftFnAtom_sound_at_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiledAt_split hdec
  liftFnAtom_sound_core (fun _ => True) atom m hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- Multi-entry variant of `liftFnAtom_sound` concluding `AbiCallOk` at `pl.atomAddr atom.id + m.entryOff`. -/
theorem liftFnAtom_sound_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_at_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated tail-call-aware multi-entry variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_tail_at_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiledAt_split hdec
  liftFnAtom_sound_core (fun _ => True) atom m hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin hcallees hbridge (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- Tail-call-aware multi-entry variant of `liftFnAtom_sound` concluding `AbiCallOk` at `pl.atomAddr atom.id + m.entryOff`. -/
theorem liftFnAtom_sound_tail_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_at_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated tail-call-aware variant of `liftFnAtom_sound_stack`. -/
theorem liftFnAtom_sound_tail_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_core_stack (fun _ => True) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin hcallees hbridge (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_sound_stack`. -/
theorem liftFnAtom_sound_tail_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated tail-call-aware variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_tail_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hok hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_sound`: accepts `CalleeAbiEnvTail` whose `.jump26` tail
    calls only require `callee.stackNeed ≤ hints.layout.frameSize + hints.layout.maxCalleeStack`
    (since `.jump26` frees `frameSize` before jumping). -/
theorem liftFnAtom_sound_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated tail-call-aware variant of `liftFnAtom_sound_alloca_stack`. -/
theorem liftFnAtom_sound_alloca_tail_stack_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  obtain ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq hdecGot hentryBin
  simpa using liftFnAtom_sound_core_stack (AllocaBaseOk fn.allocas) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin hcallees hbridge
    (fun rb0 hvalid hcap hsp_align hva_all => by
      rw [hallocas]
      intro i sz hi
      let ⟨_, hnn, hal8⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
      exact ⟨hnn, hal8, hva_all i sz hi⟩)
    hok hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_sound_alloca_stack`. -/
theorem liftFnAtom_sound_alloca_tail_stack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- Live-site-gated tail-call-aware variant of `liftFnAtom_sound_alloca`. -/
theorem liftFnAtom_sound_alloca_tail_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_stack_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge.toStack hok halign hnonnull hcallAddr

/-- Tail-call-aware variant of `liftFnAtom_sound_alloca`. -/
theorem liftFnAtom_sound_alloca_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- Live-site-gated GOT-aware variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_got_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  have hdecAt := checkFnDecompiledGot_zeroOff hdec
  simpa using liftFnAtom_sound_core (fun _ => True) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx hgot hdecAt hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- GOT-aware variant of `liftFnAtom_sound`: accepts `checkFnDecompiledGot` and a `GotSlotsOk`
    proof that `ctx` freezes every GOT slot referenced by `m`. -/
theorem liftFnAtom_sound_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_got_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated tail-call-aware GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_tail_got_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  have hdecAt := checkFnDecompiledGot_zeroOff hdec
  simpa using liftFnAtom_sound_core (fun _ => True) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx hgot hdecAt hall64 hentryBin hcallees hbridge (fun _ _ _ _ _ => trivial) hok.toWith hcallAddr

/-- Tail-call-aware GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_tail_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_got_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated stack-alloca-aware GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_alloca_got_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  have hdecAt := checkFnDecompiledGot_zeroOff hdec
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq hdecAt hentryBin
  simpa using liftFnAtom_sound_core (AllocaBaseOk fn.allocas) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx hgot hdecAt hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun rb0 hvalid hcap hsp_align hva_all => by
      rw [hallocas]
      intro i sz hi
      let ⟨_, hnn, hal8⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
      exact ⟨hnn, hal8, hva_all i sz hi⟩)
    hok hcallAddr

/-- Stack-alloca-aware GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_alloca_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_got_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- Live-site-gated tail-call-aware stack-alloca GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_alloca_tail_got_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  have hdecAt := checkFnDecompiledGot_zeroOff hdec
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq hdecAt hentryBin
  simpa using liftFnAtom_sound_core (AllocaBaseOk fn.allocas) atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx hgot hdecAt hall64 hentryBin hcallees hbridge
    (fun rb0 hvalid hcap hsp_align hva_all => by
      rw [hallocas]
      intro i sz hi
      let ⟨_, hnn, hal8⟩ := allocaBaseOf_nonNull_and_align8 hvalid halign hnonnull hcap hsp_align hi
      exact ⟨hnn, hal8, hva_all i sz hi⟩)
    hok hcallAddr

/-- Tail-call-aware stack-alloca GOT variant of `liftFnAtom_sound`. -/
theorem liftFnAtom_sound_alloca_tail_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca fn callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_got_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok halign hnonnull hcallAddr

/-- `checkFnDecompiledGotAt` is independent of `hints.layout.maxCalleeStack`. -/
theorem checkFnDecompiledGotAt_withMaxCalleeStack
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor} (mcs : Nat)
    (hchk : checkFnDecompiledGotAt atom m hints fn flavor = true) :
    checkFnDecompiledGotAt atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } } fn flavor = true := by
  let lay := hints.layout
  let lay' : FrameLayout := { lay with maxCalleeStack := mcs }
  let hints' : FnHints := { hints with layout := lay' }
  have hmatE : ∀ st off, materializeEntrySp lay' st off = materializeEntrySp lay st off := fun _ _ => rfl
  have hmat64 : ∀ st sv, materialize64 lay' st sv = materialize64 lay st sv := by
    intro st sv; cases sv <;> rfl
  have hr64 : ∀ st r, FnLiftState.readReg64 lay' st r = FnLiftState.readReg64 lay st r := by
    intro st r; cases r <;> simp [FnLiftState.readReg64, hmat64, hmatE]
  have hr64u : ∀ st r, FnLiftState.readReg64OrUndef lay' st r = FnLiftState.readReg64OrUndef lay st r := by
    intro st r; cases r <;> simp [FnLiftState.readReg64OrUndef, hmat64, hmatE]
  have hslot : ∀ rn st imm w, resolveDirectPrivateSlot lay' rn st imm w = resolveDirectPrivateSlot lay rn st imm w :=
    fun _ _ _ _ => rfl
  have hpair : ∀ rn st imm, resolveDirectPrivateSlotPair lay' rn st imm = resolveDirectPrivateSlotPair lay rn st imm :=
    fun _ _ _ => rfl
  have hsarg : ∀ rn st imm w, resolveDirectStackArg lay' rn st imm w = resolveDirectStackArg lay rn st imm w :=
    fun _ _ _ _ => rfl
  have hsapair : ∀ rn st imm, resolveDirectStackArgPair lay' rn st imm = resolveDirectStackArgPair lay rn st imm :=
    fun _ _ _ => rfl
  have haddr : ∀ st a, liftFnAddrMode lay' st a = liftFnAddrMode lay st a := by
    intro st a; cases a <;> simp [liftFnAddrMode, hr64, hmatE]
  have hsimdAddr : ∀ st rn postIdx rm step,
      liftFnSimdMemAddr lay' st rn postIdx rm step = liftFnSimdMemAddr lay st rn postIdx rm step := by
    intro st rn postIdx rm step
    simp only [liftFnSimdMemAddr, hr64]
  have hargs : ∀ i n st, liftCallArgsAux lay' i n st = liftCallArgsAux lay i n st := by
    intro i n; induction n generalizing i with
    | zero => intro _; rfl
    | succ n ih => intro st; simp [liftCallArgsAux, hr64u, ih]
  have hargsAll : ∀ (isSret : Bool) (ac vac : Nat) (st : FnLiftState),
      liftCallAllArgs lay' isSret ac vac st = liftCallAllArgs lay isSret ac vac st := by
    intro isSret ac vac st
    cases isSret <;> cases vac <;> simp only [liftCallAllArgs, hr64, hargs]
  have hprobeStep : ∀ st probeOff,
      liftStackProbeStep lay' st probeOff = liftStackProbeStep lay st probeOff := by
    intro st probeOff
    simp only [liftStackProbeStep, hslot, hmatE, FrameLayout.isInPad, lay']
    rfl
  have hprobeLoop : ∀ stepBytes k st,
      liftStackProbeLoopAux lay' stepBytes k st = liftStackProbeLoopAux lay stepBytes k st := by
    intro stepBytes k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro st; simp only [liftStackProbeLoopAux, hprobeStep, ih]
  have hinst : ∀ st mi sa, liftFnInst lay' st mi flavor sa = liftFnInst lay st mi flavor sa := by
    intro st mi sa
    unfold liftFnInst
    rcases mi with ⟨inst, rel⟩
    cases rel with
    | call26 _ _ _ _ _ _ _ _ => simp only [hargsAll, lay']
    | call26Sret _ _ _ _ _ _ _ _ => simp only [hargsAll, lay']
    | selfCall _ _ _ _ _ _ _ => simp only [hargsAll, lay']
    | stackProbeLoop _ _ _ => simp only [hprobeLoop, lay']
    | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ | selfTailCall _ _ _ _ | tailBr _ _ | adrAnchor _ | jumpTable _ => rfl
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _ => rfl
    | ldstLo12 _ _ _ _ =>
      dsimp only
      simp only [hr64]
    | blr _ _ _ _ _ _ => cases inst <;> simp only [hr64, hargsAll, lay']
    | none =>
      simp only [liftFnAddSubImmGen, liftFnAddSubShiftGen, liftFnAddSubExtGen,
        liftFnLogicalShiftGen, liftFnLdrGen, liftFnStrGen,
        liftFnLdpGen, liftFnLdpGen32, liftFnLdpGenSW, liftFnStpGen, liftFnStpGen32,
        liftFnLdrSimdGen, liftFnStrSimdGen, liftFnLdpSimdGen, liftFnStpSimdGen,
        liftFnSimdLdSt1Multi, liftFnSimdLdStMulti, liftFnSimdLd1r, liftFnSimdLd4r,
        liftFnSimdLdSt1Single, liftFnSimdLdStSingle, liftFnLoadAtomic, liftFnStoreAtomic, liftFnAtomicRmw,
        liftFnCas, liftFnStxr, liftFnExtend64, FnLiftState.readRegW,
        hmatE, hr64, hr64u, hslot, hpair, hsarg, hsapair, haddr, hsimdAddr, lay']
  have hinsts : ∀ st ms sa, liftFnInsts lay' st ms flavor sa = liftFnInsts lay st ms flavor sa := by
    intro st ms sa; induction ms generalizing st with
    | nil => rfl
    | cons mi rest ih => simp only [liftFnInsts, hinst, ih]
  have hlocs : ∀ st ls sa, liftReadLocList lay' st ls sa = liftReadLocList lay st ls sa := by
    intro st ls sa; induction ls generalizing st with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨loc, ty⟩
      cases loc <;> simp only [liftReadLocList, hmat64, ih]
  have hrets : ∀ st rs, liftFnReadRetRegs lay' st rs = liftFnReadRetRegs lay st rs := by
    intro st rs; induction rs generalizing st with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨r, ty⟩
      cases ty <;> simp only [liftFnReadRetRegs, hr64, ih]
  have hjmp : ∀ st bid sa, liftFnJumpArgs hints' st bid sa = liftFnJumpArgs hints st bid sa := by
    intro st bid sa; simp only [liftFnJumpArgs, hints', hlocs, lay]
  have hsw : ∀ anchorOff shift st cs sa,
      liftFnSwitchArmsAux m.findBlockByOff hints' anchorOff shift st cs sa =
        liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st cs sa := by
    intro anchorOff shift st cs sa
    induction cs generalizing st with
    | nil => rfl
    | cons p rest ih =>
      rcases p with ⟨k, tgtOff⟩
      simp only [liftFnSwitchArmsAux, hjmp, ih]
  have hterm : ∀ st off t? sa, liftFnTerm m hints' st off t? flavor sa = liftFnTerm m hints st off t? flavor sa := by
    intro st off t? sa
    unfold liftFnTerm
    simp only [hjmp, hsw, hrets, FnLiftState.readRegW, hr64, hargsAll, hints', lay', lay]
  have hblk : ∀ bid mb, liftFnBlock m hints' bid mb flavor = liftFnBlock m hints bid mb flavor := by
    intro bid mb
    have hinit : ∀ bin, initFnBlockState lay' bin = initFnBlockState lay bin := fun _ => rfl
    have hbsa : ∀ bin, blockStackArgs lay' bin = blockStackArgs lay bin := fun _ => rfl
    simp only [liftFnBlock, hints', hinit, hbsa, hinsts, hterm, lay]
  have hblks : ∀ bid mbs, liftFnBlocks m hints' bid mbs flavor = liftFnBlocks m hints bid mbs flavor := by
    intro bid mbs; induction mbs generalizing bid with
    | nil => rfl
    | cons mb rest ih => simp only [liftFnBlocks, hblk, ih]
  have hlift : liftFnAt m hints' flavor = liftFnAt m hints flavor := by
    have hcv : lay'.checkValid = lay.checkValid := rfl
    have hnsa : lay'.numStackArgs = lay.numStackArgs := rfl
    have hasz : lay'.allocaSizes = lay.allocaSizes := rfl
    have hrt : retTysOfHints hints' = retTysOfHints hints := rfl
    simp only [liftFnAt, hrt, hints', hcv, hnsa, hasz, hblks, lay]
  change checkFnDecompiledGotAt atom m hints' fn flavor = true
  unfold checkFnDecompiledGotAt at hchk ⊢
  rw [hlift]; exact hchk

/-- `checkFnDecompiledAt` is independent of `hints.layout.maxCalleeStack`. -/
theorem checkFnDecompiledAt_withMaxCalleeStack
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor} (mcs : Nat)
    (hchk : checkFnDecompiledAt atom m hints fn flavor = true) :
    checkFnDecompiledAt atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } } fn flavor = true := by
  obtain ⟨hgot, hno⟩ := checkFnDecompiledAt_split hchk
  have hgot' := checkFnDecompiledGotAt_withMaxCalleeStack mcs hgot
  unfold checkFnDecompiledGotAt at hgot'
  obtain ⟨hmachGot, hlift'⟩ := Bool.and_eq_true _ _ |>.mp hgot'
  unfold checkFnDecompiledAt
  exact Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_of_got_noGot hmachGot hno, hlift'⟩

/-- `checkFnDecompiledGot` is independent of `hints.layout.maxCalleeStack`. -/
theorem checkFnDecompiledGot_withMaxCalleeStack
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor} (mcs : Nat)
    (hchk : checkFnDecompiledGot atom m hints fn flavor = true) :
    checkFnDecompiledGot atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } } fn flavor = true := by
  rw [← checkFnDecompiledGot_eq_zeroOff] at hchk ⊢
  exact checkFnDecompiledGotAt_withMaxCalleeStack mcs hchk

/-- `checkFnDecompiled` is independent of `hints.layout.maxCalleeStack`, enabling a single
    `decide +kernel` certificate to instantiate `liftFnAtom_sound` with symbolic callee stack
    requirements (e.g., `192 + Nat.max m.mallocStackNeed m.freeStackNeed`). -/
theorem checkFnDecompiled_withMaxCalleeStack
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor} (mcs : Nat)
    (hchk : checkFnDecompiled atom m hints fn flavor = true) :
    checkFnDecompiled atom m { hints with layout := { hints.layout with maxCalleeStack := mcs } } fn flavor = true := by
  rw [← checkFnDecompiled_eq_zeroOff] at hchk ⊢
  exact checkFnDecompiledAt_withMaxCalleeStack mcs hchk

/-- `allBlockIn64` is preserved when changing `hints.layout.maxCalleeStack`. -/
theorem allBlockIn64_withMaxCalleeStack {hints : FnHints} (mcs : Nat)
    (h : hints.allBlockIn64 = true) :
    ({ hints with layout := { hints.layout with maxCalleeStack := mcs } } : FnHints).allBlockIn64 = true :=
  h

/-! ## Exact Per-Alloca Mod-16 Alignment Soundness (Additive) -/

/-- Frame-bottom byte offsets of all escaped `alloca` regions in order `0 .. n-1`. -/
@[expose] def allocaOffsOfRegions : List FrameRegion → List Nat
  | [] => []
  | .alloca _ off _ :: rest => off :: allocaOffsOfRegions rest
  | _ :: rest => allocaOffsOfRegions rest

/-- Convenience accessor for the list of frame-bottom alloca offsets in a `FrameLayout`. -/
@[expose] def FrameLayout.allocaOffs (lay : FrameLayout) : List Nat :=
  allocaOffsOfRegions lay.regions

private theorem checkFramePartitionAux_curOff_le {frameSize : Nat} :
    ∀ {curOff nextA nextS : Nat} {regs : List FrameRegion},
      checkFramePartitionAux frameSize curOff nextA nextS regs = true →
      curOff ≤ frameSize
  | curOff, _, _, [], h => by
      unfold checkFramePartitionAux at h; exact Nat.le_of_eq (beq_iff_eq.mp h)
  | curOff, nextA, nextS, .alloca _ _ sz :: rest, h => by
      unfold checkFramePartitionAux at h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      have := checkFramePartitionAux_curOff_le h.2; omega
  | curOff, nextA, nextS, .slot _ _ w :: rest, h => by
      unfold checkFramePartitionAux at h
      simp only [Bool.and_eq_true] at h
      have := checkFramePartitionAux_curOff_le h.2; omega
  | curOff, nextA, nextS, .pad _ sz :: rest, h => by
      unfold checkFramePartitionAux at h
      simp only [Bool.and_eq_true] at h
      have := checkFramePartitionAux_curOff_le h.2; omega

private theorem allocaOffsOfRegions_getElem?_region {frameSize : Nat} :
    ∀ {curOff nextA nextS : Nat} {regs : List FrameRegion} {i off : Nat},
      checkFramePartitionAux frameSize curOff nextA nextS regs = true →
      (allocaOffsOfRegions regs)[i]? = some off →
      ∃ pre post sz, regs = pre ++ .alloca (nextA + i) off sz :: post ∧
        0 < sz ∧ off + sz ≤ frameSize
  | _, _, _, [], _, _, _, hi => by simp [allocaOffsOfRegions] at hi
  | curOff, nextA, nextS, .alloca id off0 sz0 :: rest, i, off, hpart, hi => by
      unfold checkFramePartitionAux at hpart
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpart
      obtain ⟨⟨⟨hid, hoff0⟩, hpos⟩, hrest⟩ := hpart
      cases i with
      | zero =>
          simp only [allocaOffsOfRegions, List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi; subst hid; subst hoff0
          have hle := checkFramePartitionAux_curOff_le hrest
          exact ⟨[], rest, sz0, by simp, hpos, hle⟩
      | succ i' =>
          simp only [allocaOffsOfRegions, List.getElem?_cons_succ] at hi
          obtain ⟨pre, post, sz, hregs, hpos', hle'⟩ := allocaOffsOfRegions_getElem?_region hrest hi
          refine ⟨.alloca id off0 sz0 :: pre, post, sz, ?_, hpos', hle'⟩
          rw [hregs]
          simp only [List.cons_append, Nat.add_assoc, Nat.add_comm 1 i']
  | curOff, nextA, nextS, .slot id off0 w :: rest, i, off, hpart, hi => by
      unfold checkFramePartitionAux at hpart
      simp only [Bool.and_eq_true] at hpart
      simp only [allocaOffsOfRegions] at hi
      obtain ⟨pre, post, sz, hregs, hpos, hle⟩ := allocaOffsOfRegions_getElem?_region hpart.2 hi
      exact ⟨.slot id off0 w :: pre, post, sz, by rw [hregs]; rfl, hpos, hle⟩
  | curOff, nextA, nextS, .pad off0 sz0 :: rest, i, off, hpart, hi => by
      unfold checkFramePartitionAux at hpart
      simp only [Bool.and_eq_true] at hpart
      simp only [allocaOffsOfRegions] at hi
      obtain ⟨pre, post, sz, hregs, hpos, hle⟩ := allocaOffsOfRegions_getElem?_region hpart.2 hi
      exact ⟨.pad off0 sz0 :: pre, post, sz, by rw [hregs]; rfl, hpos, hle⟩

/-- Exact mod-16 alignment of every escaped alloca base address in a valid `FrameLayout`:
    since `sp0.toNat % 16 = 0` and `lay.frameSize % 16 = 0`, every `.alloca i off sz` satisfies
    `(allocaBaseOf lay sp0 i).toNat % 16 = off % 16` without any global `allAllocasAligned8` flag. -/
theorem allocaBaseOf_mod16 {lay : FrameLayout} {sp0 : BitVec 64}
    (hvalid : lay.checkValid = true)
    (hcap : lay.frameSize ≤ sp0.toNat)
    (hsp_align : sp0.toNat % 16 = 0) :
    AllocaBaseMod16Ok lay.allocaOffs (allocaBaseOf lay sp0) := by
  unfold FrameLayout.checkValid at hvalid
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hvalid
  obtain ⟨⟨⟨⟨hfs_align, _⟩, _⟩, _⟩, hpart⟩ := hvalid
  intro i off hi
  obtain ⟨pre, post, sz, hregs, _, hle⟩ := allocaOffsOfRegions_getElem?_region hpart hi
  simp only [Nat.zero_add] at hregs
  have hbase := allocaBaseOf_eq_of_region (sp0 := sp0) hregs hpart
  have hsp_lt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hfs_lt : lay.frameSize < 2 ^ 64 := by omega
  have hoff_lt : off < 2 ^ 64 := by omega
  have hsub_toNat : (sp0 - BitVec.ofNat 64 lay.frameSize).toNat = sp0.toNat - lay.frameSize := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfs_lt]
    have heq : 2 ^ 64 - lay.frameSize + sp0.toNat = (sp0.toNat - lay.frameSize) + 1 * 2 ^ 64 := by omega
    rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hbase_toNat : (allocaBaseOf lay sp0 i).toNat = sp0.toNat - lay.frameSize + off := by
    rw [hbase, BitVec.toNat_add, hsub_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
        Nat.mod_eq_of_lt (by omega)]
  rw [hbase_toNat]
  omega

/-- Live-site-gated mod-16 per-alloca bounds soundness theorem (`liftFnAtom_sound_alloca_bounds_mod16_on`). -/
theorem liftFnAtom_sound_alloca_bounds_mod16_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  obtain ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  have hallocas : fn.allocas = hints.layout.allocaSizes :=
    checkFnDecompiledGotAt_allocas_eq hdecGot hentryBin
  simpa using liftFnAtom_sound_core (AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs)
    atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun rb0 hvalid hcap hsp_align hva_all => by
      refine ⟨?_, allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_align⟩
      rw [hallocas]
      intro i sz hi
      let ⟨_, hnn⟩ := allocaBaseOf_nonNull hvalid hnonnull hcap hi
      exact ⟨hnn, hva_all i sz hi⟩)
    hok hcallAddr

/-- **Exact Mod-16 Per-Alloca Stack-Alloca Soundness (`liftFnAtom_sound_alloca_bounds_mod16`)**:
    Supplies `AllocaBaseBoundsMod16Ok fn.allocas hints.layout.allocaOffs ab` (non-null,
    `USER_VA_LIMIT` bounds, and exact per-alloca `(ab i).toNat % 16 = off % 16`) without requiring
    a global `allAllocasAligned8` boolean. -/
theorem liftFnAtom_sound_alloca_bounds_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs fn callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_mod16_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hnonnull hcallAddr

/-- Live-site-gated unconditional mod-16 per-alloca soundness theorem (`liftFnAtom_sound_alloca_mod16_on`). -/
theorem liftFnAtom_sound_alloca_mod16_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkWith (AllocaBaseMod16Ok hints.layout.allocaOffs) fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  obtain ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_core (AllocaBaseMod16Ok hints.layout.allocaOffs)
    atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin (hcallees.toTail (Nat.le_add_left _ _)) hbridge
    (fun rb0 hvalid hcap hsp_align _ =>
      allocaBaseOf_mod16 hvalid (Nat.le_trans (Nat.le_add_right _ _) hcap) hsp_align)
    hok hcallAddr

/-- **Unconditional Mod-16 Per-Alloca Soundness (`liftFnAtom_sound_alloca_mod16`)**:
    Supplies `AllocaBaseMod16Ok hints.layout.allocaOffs ab` without even requiring
    `allAllocasNonNull = true` (works on leaf functions with `maxCalleeStack = 0` and `.alloca 0 0 sz`). -/
theorem liftFnAtom_sound_alloca_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkWith (AllocaBaseMod16Ok hints.layout.allocaOffs) fn callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_mod16_on atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (hcallees.toOn (· ∈ m.liveCallOffsets)) hbridge hok hcallAddr

/-- Live-site-gated SP- and alloca-layout-aware soundness theorem (`liftFnAtom_sound_tail_gotAt_sp_on`). -/
theorem liftFnAtom_sound_tail_gotAt_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_core_sp inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin hcallees hbridge.toStackSp (fun rb0 => hinv rb0.sp) hok hcallAddr

/-- **SP- and Alloca-Layout-Aware Soundness Theorem (`liftFnAtom_sound_tail_gotAt_sp`)**:
    General GOT- and alternate-entry-aware variant parameterized by entry `sp0 := rb0.sp`.
    Exposes the exact `allocaBase = allocaBaseOf hints.layout sp0` (supporting arbitrary non-zero
    per-alloca frame offsets), `hints.layout.checkValid = true`, stack capacity and mod-16
    alignment bounds, per-alloca `USER_VA_LIMIT` bounds, and call-site `rb.sp` equalities
    (`sp0 - frameSize` for non-tail calls, `sp0` for post-epilogue tail calls) via
    `CalleeAbiEnvTailSp` and `FnAbiBridgeSp`. -/
theorem liftFnAtom_sound_tail_gotAt_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_gotAt_sp_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hgot hdec hall64 hentryBin (fun sp0 => (hcallees sp0).toOn (· ∈ m.liveCallOffsets))
    hbridge hinv hok hcallAddr

/-- Live-site-gated entry-SP-aware tail-call soundness theorem (`liftFnAtom_sound_tail_sp_on`). -/
theorem liftFnAtom_sound_tail_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_core_sp inv atom { m with entryOff := 0 } hints fn callees irSpec
    abiSpec entryBin hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin
    hcallees hbridge.toStackSp (fun rb0 => hinv rb0.sp) hok hcallAddr

/-- **Entry-SP-Aware Tail-Call Soundness Theorem (`liftFnAtom_sound_tail_sp`)**:
    Like `liftFnAtom_sound_tail_gotAt_sp`, specialized to `checkFnDecompiled` (no GOT relocs,
    `entryOff = 0`). -/
theorem liftFnAtom_sound_tail_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_sp_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin (fun sp0 => (hcallees sp0).toOn (· ∈ m.liveCallOffsets))
    hbridge hinv hok hcallAddr

/-- Live-site-gated entry-SP-aware soundness theorem (`liftFnAtom_sound_sp_on`). -/
theorem liftFnAtom_sound_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_sp_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin
    (fun sp0 => (hcallees sp0).mono_tailStack (Nat.le_add_left _ _))
    hbridge hinv hok hcallAddr

/-- **Entry-SP-Aware Soundness Theorem (`liftFnAtom_sound_sp`)**:
    Accepts `CalleeAbiEnvSp` (uniform `maxCalleeStack` bound) and exposes `allocaBaseOf hints.layout sp0`,
    stack/alloca validity bounds, and call-site `rb.sp` equalities (`sp0 - frameSize` for non-tail
    calls, `sp0` for post-epilogue tail calls) for reasoning about 9th+ AAPCS64 stack arguments. -/
theorem liftFnAtom_sound_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSp onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) fn (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_sp_on inv atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin
    (fun sp0 => (hcallees sp0).toOn (· ∈ m.liveCallOffsets))
    hbridge hinv hok hcallAddr

/-! ## Exit-Hook & Stuck-PC Soundness Corollaries -/

/-- Live-site-gated GOT-, tail-call-, and entry-SP-aware exit-hook soundness theorem. -/
theorem liftFnAtom_sound_exit_hook_tail_gotAt_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hExitHook : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
            abiSpec.post rb0 rb'))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp_align
  rw [hbridge.stackEq]
  exact liftFnAtom_reaches_core_sp_on (inv rb0.sp) (exitHook rb0.sp)
    atom m hints fn (callees rb0.sp) irSpec abiSpec entryBin rb0
    (fun pc' => ⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.post rb0 rb')
    hctx hgot hdec hall64 hentryBin hsp_align (hcallees rb0.sp) hbridge
    (hinv rb0.sp) (hok rb0.sp)
    (bupd_intro _)
    (fun entryArgs bid args P mb bin st0 paramTys rb hEntryArgs hcap hex hmb hbin hinit hrel =>
      hExitHook rb0 entryArgs bid args P mb bin st0 paramTys rb hsp_align hEntryArgs hcap hex hmb hbin hinit hrel)
    (hcallAddr rb0.sp)

/-- **GOT-, Tail-Call-, and Entry-SP-Aware Exit-Hook Soundness (`liftFnAtom_sound_exit_hook_tail_gotAt_sp`)**:
    Concludes a standard `AtomSep.AbiCallOk` from an `IRFnOkExitWith` derivation paired with a
    machine-level `Reaches` continuation `hExitHook` at every block where `exitHook` fires
    (for diverging, aborting, syscall, or custom-assembly exit blocks). -/
theorem liftFnAtom_sound_exit_hook_tail_gotAt_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hExitHook : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
            abiSpec.post rb0 rb'))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_exit_hook_tail_gotAt_sp_on inv exitHook atom m hints fn callees irSpec abiSpec
    entryBin hctx hgot hdec hall64 hentryBin (fun sp0 => (hcallees sp0).toOn (· ∈ m.liveCallOffsets))
    hbridge hinv hok hExitHook hcallAddr

/-- **Entry-SP-Aware Exit-Hook Soundness (`liftFnAtom_sound_exit_hook_sp`)**:
    Concludes `AbiCallOk` at `pl.atomAddr atom.id` (entry offset `0`, no GOT relocations) from
    `IRFnOkExitWith` plus a machine-level exit-hook proof `hExitHook`. -/
theorem liftFnAtom_sound_exit_hook_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSp onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hExitHook : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
            abiSpec.post rb0 rb'))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_exit_hook_tail_gotAt_sp inv exitHook
    atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin
    (fun sp0 => (hcallees sp0).mono_tailStack (Nat.le_add_left _ _))
    hbridge hinv hok hExitHook hcallAddr

/-- **Exit-Hook Soundness (`liftFnAtom_sound_exit_hook`)**:
    SP-agnostic variant of `liftFnAtom_sound_exit_hook_sp` taking `CalleeAbiEnv`, `FnAbiBridge`,
    and `IRFnOkExit` to conclude `AtomSep.AbiCallOk` at `pl.atomAddr atom.id`. -/
theorem liftFnAtom_sound_exit_hook {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkExit exitHook fn callees irSpec)
    (hExitHook : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff)
        (ctx ∗ regsOwn rb ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
            abiSpec.post rb0 rb'))
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_exit_hook_sp (fun _ _ => True) (fun _ => exitHook)
    atom m hints fn (fun _ => callees) (fun _ => irSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin
    (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0)
    hbridge.toSp
    (fun _ _ _ _ _ => trivial)
    (fun _ => hok.toWith)
    hExitHook (fun _ => hcallAddr)

/-- Live-site-gated GOT-, tail-call-, and entry-SP-aware return-or-stuck soundness theorem. -/
theorem liftFnAtom_sound_or_stuck_tail_gotAt_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') := by
  intro rb0 hsp_align
  let finalPost : BitVec 64 → SepProp := fun pc' =>
    (⌜pc' = rb0.x30⌝ ∗
      ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        abiSpec.post rb0 rb')
    ∨ₛ stuckPost rb0 pc'
  exact liftFnAtom_reaches_core_sp_on (inv rb0.sp) (exitHook rb0.sp)
    atom m hints fn (callees rb0.sp) irSpec abiSpec entryBin rb0 finalPost
    hctx hgot hdec hall64 hentryBin hsp_align (hcallees rb0.sp) hbridge
    (hinv rb0.sp) (hok rb0.sp)
    (Entails.trans (sepOr_intro_left _ _) (bupd_intro _))
    (fun entryArgs bid args P mb bin st0 paramTys rb hEntryArgs hcap hex hmb hbin hinit hrel =>
      Reaches.bupd_left
        (Entails.trans
          (hStuck rb0 entryArgs bid args P mb bin st0 paramTys rb hsp_align hEntryArgs hcap hex hmb hbin hinit hrel)
          (bupd_mono (sepOr_intro_right _ _)))
        (Reaches.refl_post onExit (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff) finalPost))
    (hcallAddr rb0.sp)

/-- **GOT-, Tail-Call-, and Entry-SP-Aware Return-or-Stuck Soundness (`liftFnAtom_sound_or_stuck_tail_gotAt_sp`)**:
    From `IRFnOkExitWith` and a stuck-PC view shift `hStuck` at every `exitHook` block, concludes
    that execution either returns cleanly to `rb0.x30` satisfying the standard ABI return
    postcondition or stops at a stuck PC satisfying `stuckPost rb0 pc'`. -/
theorem liftFnAtom_sound_or_stuck_tail_gotAt_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') :=
  liftFnAtom_sound_or_stuck_tail_gotAt_sp_on inv exitHook stuckPost atom m hints fn callees irSpec
    abiSpec entryBin hctx hgot hdec hall64 hentryBin
    (fun sp0 => (hcallees sp0).toOn (· ∈ m.liveCallOffsets)) hbridge hinv hok hStuck hcallAddr

/-- **Entry-SP-Aware Return-or-Stuck Soundness (`liftFnAtom_sound_or_stuck_sp`)**:
    Specialization of `liftFnAtom_sound_or_stuck_tail_gotAt_sp` to entry offset `0` and no GOT
    relocations (`checkFnDecompiled` + `CalleeAbiEnvSp`). -/
theorem liftFnAtom_sound_or_stuck_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSp onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') := by
  let ⟨hdecGot, hnoGot⟩ := checkFnDecompiled_split hdec
  simpa using liftFnAtom_sound_or_stuck_tail_gotAt_sp inv exitHook stuckPost
    atom { m with entryOff := 0 } hints fn callees irSpec abiSpec entryBin
    hctx (gotSlotsOk_of_noGot hnoGot) hdecGot hall64 hentryBin
    (fun sp0 => (hcallees sp0).mono_tailStack (Nat.le_add_left _ _))
    hbridge hinv hok hStuck hcallAddr

/-- **Return-or-Stuck Soundness (`liftFnAtom_sound_or_stuck`)**:
    SP-agnostic variant of `liftFnAtom_sound_or_stuck_sp` taking `CalleeAbiEnv`, `FnAbiBridge`,
    and `IRFnOkExit`. -/
theorem liftFnAtom_sound_or_stuck {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkExit exitHook fn callees irSpec)
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') :=
  liftFnAtom_sound_or_stuck_sp (fun _ _ => True) (fun _ => exitHook) stuckPost
    atom m hints fn (fun _ => callees) (fun _ => irSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin
    (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0)
    hbridge.toSp
    (fun _ _ _ _ _ => trivial)
    (fun _ => hok.toWith)
    hStuck (fun _ => hcallAddr)

/-- Lift an exact-stack return-or-stuck `Reaches` theorem (`need`) to any caller stack capacity
    `cap ≥ need` by framing the lower unused stack slice `[rb0.sp - cap, rb0.sp - need)`
    (re-merged on the return branch and dropped affinely on the stuck branch). -/
theorem reaches_or_stuck_of_exact_stack {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {abiSpec : AbiSpec} {flavor : AbiFlavor}
    {stuckPost : MachineRegs → BitVec 64 → SepProp} {need : Nat}
    (hexact : ∀ rb0 : MachineRegs,
      rb0.sp.toNat % 16 = 0 →
      Reaches onExit entry
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp need ∗ abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp need ∗ abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc')) :
    ∀ (rb0 : MachineRegs) (cap : Nat),
      rb0.sp.toNat % 16 = 0 →
      need ≤ cap →
      Reaches onExit entry
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗ abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') := by
  intro rb0 cap hsp hle
  let lower := ⌜cap ≤ rb0.sp.toNat⌝ ∗ ptsToUninit (rb0.sp - BitVec.ofNat 64 cap) (cap - need)
  have hpre :
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ abiSpec.pre rb0) =
        ((ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp need ∗ abiSpec.pre rb0) ∗ lower) := by
    rw [stackBelow_split_bottom hle]
    dsimp only [lower]
    sep_perm
  rw [hpre]
  refine Reaches.mono_post ?_ (Reaches.frame lower (hexact rb0 hsp))
  intro pc'
  rw [sepOr_sepConj_left]
  refine sepOr_elim ?_ ?_
  · refine Entails.trans ?_ (sepOr_intro_left _ _)
    rw [sepConj_assoc, sepExists_sepConj_left]
    refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
    have hpost :
        ((⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp need ∗ abiSpec.post rb0 rb') ∗ lower) =
          (⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗ abiSpec.post rb0 rb') := by
      rw [stackBelow_split_bottom hle]
      dsimp only [lower]
      sep_perm
    exact Entails.of_eq hpost
  · exact Entails.trans (sepConj_elim_left _ _) (sepOr_intro_right _ _)

/-- **Arbitrary-Capacity Entry-SP-Aware Return-or-Stuck Soundness (`liftFnAtom_sound_or_stuck_cap_sp`)**:
    Like `liftFnAtom_sound_or_stuck_sp`, quantified over any caller stack capacity
    `cap ≥ hints.layout.frameSize + hints.layout.maxCalleeStack`. -/
theorem liftFnAtom_sound_or_stuck_cap_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSp onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs) (cap : Nat),
      rb0.sp.toNat % 16 = 0 →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ cap →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗ abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') :=
  reaches_or_stuck_of_exact_stack
    (liftFnAtom_sound_or_stuck_sp inv exitHook stuckPost atom m hints fn callees irSpec abiSpec
      entryBin hctx hdec hall64 hentryBin hcallees hbridge hinv hok hStuck hcallAddr)

/-- **Arbitrary-Capacity Return-or-Stuck Soundness (`liftFnAtom_sound_or_stuck_cap`)**:
    SP-agnostic variant of `liftFnAtom_sound_or_stuck_cap_sp` quantified over any caller stack
    capacity `cap ≥ hints.layout.frameSize + hints.layout.maxCalleeStack`. -/
theorem liftFnAtom_sound_or_stuck_cap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckPost : MachineRegs → BitVec 64 → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkExit exitHook fn callees irSpec)
    (hStuck : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (bid : BlockId) (args : List Val)
      (P : SepProp) (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState)
      (paramTys : List Ty) (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs bid args P →
      m.blocks[bid]? = some mb →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckPost rb0 (pl.atomAddr atom.id + BitVec.ofNat 64 mb.startOff))
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs) (cap : Nat),
      rb0.sp.toNat % 16 = 0 →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ cap →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗ abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗ abiSpec.post rb0 rb')
          ∨ₛ stuckPost rb0 pc') :=
  reaches_or_stuck_of_exact_stack
    (liftFnAtom_sound_or_stuck exitHook stuckPost atom m hints fn callees irSpec abiSpec
      entryBin hctx hdec hall64 hentryBin hcallees hbridge hok hStuck hcallAddr)

/-- **Single-Block Stuck-PC Helper (`liftFnAtom_sound_or_stuckAt_sp`)**:
    Convenience specialization of `liftFnAtom_sound_or_stuck_sp` when `exitHook` only fires at a
    specific block `stuckBid` whose machine offset is `stuckOff`
    (`(m.blocks[stuckBid]?.map (·.startOff)) = some stuckOff`). -/
theorem liftFnAtom_sound_or_stuckAt_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (exitHook : BitVec 64 → (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckBid : BlockId) (stuckOff : Nat)
    (stuckBody : MachineRegs → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hStuckBlock : (m.blocks[stuckBid]?.map (·.startOff)) = some stuckOff)
    (hHookBid : ∀ sp0 ab entryArgs bid args P,
      exitHook sp0 ab entryArgs bid args P → bid = stuckBid)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSp onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64),
      IRFnOkExitWith (inv sp0) (exitHook sp0) fn (callees sp0) (irSpec sp0))
    (hStuckBody : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook rb0.sp (allocaBaseOf hints.layout rb0.sp) entryArgs stuckBid args P →
      m.blocks[stuckBid]? = some mb →
      hints.blockIns[stuckBid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckBody rb0)
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ (⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 stuckOff⌝ ∗ stuckBody rb0)) :=
  liftFnAtom_sound_or_stuck_sp inv exitHook
    (fun rb0 pc' => ⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 stuckOff⌝ ∗ stuckBody rb0)
    atom m hints fn callees irSpec abiSpec entryBin
    hctx hdec hall64 hentryBin hcallees hbridge hinv hok
    (fun rb0 entryArgs bid args P mb bin st0 paramTys rb hsp hEntryArgs hcap hex hmb hbin hinit hrel => by
      have hbid : bid = stuckBid := hHookBid _ _ _ _ _ _ hex
      subst hbid
      have hoff : mb.startOff = stuckOff := by
        rw [hmb] at hStuckBlock
        simpa using hStuckBlock
      rw [hoff]
      exact Entails.trans
        (hStuckBody rb0 entryArgs args P mb bin st0 paramTys rb hsp hEntryArgs hcap hex hmb hbin hinit hrel)
        (bupd_mono (pure_sepConj_intro_left rfl Entails.rfl)))
    hcallAddr

/-- **SP-Agnostic Single-Block Stuck-PC Helper (`liftFnAtom_sound_or_stuckAt`)**:
    SP-agnostic variant of `liftFnAtom_sound_or_stuckAt_sp`. -/
theorem liftFnAtom_sound_or_stuckAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (exitHook : (AllocaId → BitVec 64) → List Val → BlockId → List Val → SepProp → Prop)
    (stuckBid : BlockId) (stuckOff : Nat)
    (stuckBody : MachineRegs → SepProp)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hStuckBlock : (m.blocks[stuckBid]?.map (·.startOff)) = some stuckOff)
    (hHookBid : ∀ ab entryArgs bid args P,
      exitHook ab entryArgs bid args P → bid = stuckBid)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkExit exitHook fn callees irSpec)
    (hStuckBody : ∀ (rb0 : MachineRegs) (entryArgs : List Val) (args : List Val) (P : SepProp)
      (mb : FnMachBlock) (bin : FnBlockInHint) (st0 : FnLiftState) (paramTys : List Ty)
      (rb : MachineRegs),
      rb0.sp.toNat % 16 = 0 →
      valsMatchEntryLocs rb0 entryBin.ssaLocs entryArgs →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ rb0.sp.toNat →
      exitHook (allocaBaseOf hints.layout rb0.sp) entryArgs stuckBid args P →
      m.blocks[stuckBid]? = some mb →
      hints.blockIns[stuckBid]? = some bin →
      initFnBlockState hints.layout bin = some (st0, paramTys) →
      FnStateRel pl hints.layout rb0 st0 args.reverse rb (pl.atomAddr atom.id) →
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 args.reverse st0.nextId st0.slots (pl.atomAddr atom.id) ∗ P) ⊢
        |==> stuckBody rb0)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    ∀ (rb0 : MachineRegs), rb0.sp.toNat % 16 = 0 →
      Reaches onExit (pl.atomAddr atom.id)
        (ctx ∗ regsOwn rb0 ∗
          StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
          abiSpec.pre rb0)
        (fun pc' =>
          (⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreservedFor flavor rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
              abiSpec.post rb0 rb')
          ∨ₛ (⌜pc' = pl.atomAddr atom.id + BitVec.ofNat 64 stuckOff⌝ ∗ stuckBody rb0)) :=
  liftFnAtom_sound_or_stuckAt_sp (fun _ _ => True) (fun _ => exitHook) stuckBid stuckOff stuckBody
    atom m hints fn (fun _ => callees) (fun _ => irSpec) abiSpec entryBin
    hctx hdec hall64 hentryBin hStuckBlock (fun _ => hHookBid)
    (fun sp0 => hcallees.toSp (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0)
    hbridge.toSp
    (fun _ _ _ _ _ => trivial)
    (fun _ => hok.toWith)
    hStuckBody (fun _ => hcallAddr)

/-! ## Dead-Block Exemption Soundness Corollaries (`*_deadBlocks`) -/

/-- Dead-block-exempt variant of `liftFnAtom_sound`: marks `deadBids` unreachable using the
    original certificate `hdec`, requires `IRFnOk` on `fn.markDeadBlocks deadBids`, and only
    requires `.call26`/`.jump26` callee contracts at offsets in `(m.markDeadBlocks deadBids).liveCallOffsets`. -/
theorem liftFnAtom_sound_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_stack`. -/
theorem liftFnAtom_sound_stack_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_stack_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca`. -/
theorem liftFnAtom_sound_alloca_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_stack`. -/
theorem liftFnAtom_sound_alloca_stack_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_stack_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_bounds`. -/
theorem liftFnAtom_sound_alloca_bounds_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_bounds_stack`. -/
theorem liftFnAtom_sound_alloca_bounds_stack_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBounds (fn.markDeadBlocks deadBids) callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_stack_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_bounds_mod16`. -/
theorem liftFnAtom_sound_alloca_bounds_mod16_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAllocaBoundsMod16 hints.layout.allocaOffs (fn.markDeadBlocks deadBids) callees irSpec)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_bounds_mod16_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_mod16`. -/
theorem liftFnAtom_sound_alloca_mod16_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkWith (AllocaBaseMod16Ok hints.layout.allocaOffs) (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_mod16_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_at`. -/
theorem liftFnAtom_sound_at_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_at_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiledAt_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail_at`. -/
theorem liftFnAtom_sound_tail_at_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiledAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_at_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiledAt_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail_stack`. -/
theorem liftFnAtom_sound_tail_stack_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_stack_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail`. -/
theorem liftFnAtom_sound_tail_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_tail_stack`. -/
theorem liftFnAtom_sound_alloca_tail_stack_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeStack hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_stack_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_tail`. -/
theorem liftFnAtom_sound_alloca_tail_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hok halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_got`. -/
theorem liftFnAtom_sound_got_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_got_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (hgot.markDeadBlocks deadBids)
    (checkFnDecompiledGot_markDeadBlocks deadBids hdec) hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail_got`. -/
theorem liftFnAtom_sound_tail_got_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOk (fn.markDeadBlocks deadBids) callees irSpec)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_got_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (hgot.markDeadBlocks deadBids)
    (checkFnDecompiledGot_markDeadBlocks deadBids hdec) hall64 hentryBin hcallees hbridge hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_got`. -/
theorem liftFnAtom_sound_alloca_got_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvOn onExit atom pl ctx hints.layout.maxCalleeStack
      m.symSigs callees (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_got_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (hgot.markDeadBlocks deadBids)
    (checkFnDecompiledGot_markDeadBlocks deadBids hdec) hall64 hentryBin hcallees hbridge hok
    halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_alloca_tail_got`. -/
theorem liftFnAtom_sound_alloca_tail_got_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : CalleeEnv) (irSpec : IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : CalleeAbiEnvTailOn onExit atom pl ctx hints.layout.maxCalleeStack
      (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees
      (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridge hints entryBin irSpec abiSpec flavor)
    (hok : IRFnOkAlloca (fn.markDeadBlocks deadBids) callees irSpec)
    (halign : hints.layout.allAllocasAligned8 = true := by decide)
    (hnonnull : hints.layout.allAllocasNonNull = true := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_alloca_tail_got_on atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (hgot.markDeadBlocks deadBids)
    (checkFnDecompiledGot_markDeadBlocks deadBids hdec) hall64 hentryBin hcallees hbridge hok
    halign hnonnull hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail_gotAt_sp`. -/
theorem liftFnAtom_sound_tail_gotAt_sp_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : GotSlotsOk m pl ctx)
    (hdec : checkFnDecompiledGotAt atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) (fn.markDeadBlocks deadBids) (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_gotAt_sp_on inv atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (hgot.markDeadBlocks deadBids)
    (checkFnDecompiledGotAt_markDeadBlocks deadBids hdec) hall64 hentryBin hcallees hbridge hinv hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_tail_sp`. -/
theorem liftFnAtom_sound_tail_sp_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (hints.layout.frameSize + hints.layout.maxCalleeStack)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) (fn.markDeadBlocks deadBids) (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_tail_sp_on inv atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hinv hok hcallAddr

/-- Dead-block-exempt variant of `liftFnAtom_sound_sp`. -/
theorem liftFnAtom_sound_sp_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {flavor : AbiFlavor}
    (inv : BitVec 64 → (AllocaId → BitVec 64) → Prop)
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (deadBids : List BlockId)
    (callees : BitVec 64 → CalleeEnv) (irSpec : BitVec 64 → IRCallSpec) (abiSpec : AbiSpec)
    (entryBin : FnBlockInHint)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hcallees : ∀ (sp0 : BitVec 64),
      CalleeAbiEnvSpOn onExit atom pl ctx hints.layout.maxCalleeStack
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (callees sp0) (· ∈ (m.markDeadBlocks deadBids).liveCallOffsets) m.sretSyms flavor m.symSimdSigs)
    (hbridge : FnAbiBridgeSp hints entryBin irSpec abiSpec flavor)
    (hinv : ∀ (sp0 : BitVec 64),
      hints.layout.checkValid = true →
      hints.layout.frameSize + hints.layout.maxCalleeStack ≤ sp0.toNat →
      sp0.toNat % 16 = 0 →
      (∀ (i sz : Nat), hints.layout.allocaSizes[i]? = some sz →
        (allocaBaseOf hints.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
      inv sp0 (allocaBaseOf hints.layout sp0))
    (hok : ∀ (sp0 : BitVec 64), IRFnOkWith (inv sp0) (fn.markDeadBlocks deadBids) (callees sp0) (irSpec sp0))
    (hcallAddr : ∀ (sp0 : BitVec 64),
      CalleeAddrOk onExit ctx hints.layout.maxCalleeStack (callees sp0).hasCallAddr flavor :=
      by intro _ _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec flavor :=
  liftFnAtom_sound_sp_on inv atom (m.markDeadBlocks deadBids) hints (fn.markDeadBlocks deadBids)
    callees irSpec abiSpec entryBin hctx (checkFnDecompiled_markDeadBlocks deadBids hdec)
    hall64 hentryBin hcallees hbridge hinv hok hcallAddr

end VDec.Lift
