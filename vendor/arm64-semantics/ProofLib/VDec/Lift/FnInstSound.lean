/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnFrameMemSound
public import ProofLib.VDec.Lift.FnInstDelta
import ProofLib.VDec.Lift.FnAtomicSound
import ProofLib.VDec.Lift.FnEdgeSound
import ProofLib.VDec.Lift.FnSimdMemSound
import ProofLib.VDec.Lift.FnStackProbeSound
import ProofLib.VDec.Lift.LeafAluSound
import ProofLib.Pure.Align

/-!
# Function-Level Relocated Call/ADRP Soundness & Instruction Dispatcher (`VDec.Lift.FnInstSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - `liftFnInst_sound`: complete single-instruction forward simulation for `FnMachInst`
    (pure ALU, symbolic `sp`/`mov`, SIMD/NEON, private slot `ldr`/`str`/`stp`/`ldp`,
    general `ldr`/`str`/`ldp`/`stp`, `.adrpAdd`, and `.call26` via `CalleeAbiEnv`).
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 1. Relocated Symbol Addressing (`adrpAdd`) & Direct Call (`.call26`) Soundness -/

private theorem atomOff_add8 (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off) + 8#64 = base + BitVec.ofNat 64 (off + 8) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem liftFnInst_adrpAdd_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {addend : Int} {rd : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .adrpAdd symId target addend rd } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .adrpAdd symId target addend rd } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .adrpAdd symId target addend rd } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, rdBits, r, hpair, hrd_eq, hrtgt, hradd⟩ := checkFnMachInst_adrpAdd_spec hchk
  have hsym_sig : symSigs[symId]? = some (target, 0, 0) := by
    simpa [checkFnMachInstSym] using hchkSym
  have hsym_addr : callees.symAddr symId = pl.targetBase target :=
    hcallees.symAddr_ok symId target 0 0 hsym_sig
  unfold liftFnInst at hlift; dsimp only at hlift
  obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
  have pr := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
  obtain ⟨env1, hrel1, hpres1, ⟨hv1, hval1⟩, hwp1⟩ :=
    fnPureRun_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hval_res : envGet env1 (toDeBruijn (st.emit0 (.symAddr symId addend)).2.nextId
      (st.emit0 (.symAddr symId addend)).1) = .i64 (pl.resolveTarget r.target r.addend) := by
    rw [hval1]
    dsimp only [evalPureOp]
    rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
  have hrel' := fnWriteGpr_stateRel (v := pl.resolveTarget r.target r.addend) hrel1 hlift hv1
    (by simpa [symValDenotes64] using hval_res)
  have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) := by
    rw [hn, hsl]; dsimp only [FnLiftState.emit0, FnLiftState.pushOp]
    exact framePrivateOwn_mono_env hpres1 hrel.slots_wf
  refine step_atom_adrpAdd hctx hpair hatom_align ?_
  rw [atomOff_add8, hrd_eq]
  have hent : ctx ∗ regsOwn (rb.writeReg64 rd (pl.resolveTarget r.target r.addend)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn (rb.writeReg64 rd (pl.resolveTarget r.target r.addend)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P :=
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
  exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)

private theorem fnReadGpr_spec {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {rb : MachineRegs} {r : Reg} {sv : SymVal}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (h : st.readGpr r = some sv) :
    r ≠ .sp ∧ symValWf st.nextId sv ∧ symValDenotes64 pl rb0 env st.nextId sv (rb.readReg64 r) atomBase := by
  cases r with
  | sp | xzr => simp [FnLiftState.readGpr] at h
  | gpr idx =>
    unfold FnLiftState.readGpr at h
    by_cases hlt : idx.toNat < 31
    · simp only [decide_eq_true hlt, ↓reduceIte] at h
      exact ⟨(by intro hc; cases hc), hrel.gpr_ok idx sv hlt h⟩
    · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem decodeLo12MemWord?_ldr_target {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {rw : RegWidth} {mw : MemWidth} {signed : Bool} {rt rn : Reg}
    (h : AtomSep.decodeLo12MemWord? scale w0 0#64 = some (.ldr rw mw signed rt (.Offset rn 0#64))) :
    AtomSep.decodeLo12MemWord? scale w0 target =
      some (.ldr rw mw signed rt (.Offset rn (target &&& 0xfff#64))) := by
  unfold AtomSep.decodeLo12MemWord? at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i h39
    simp only [h39, ↓reduceIte]
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      have hsc_lt : scale < 4 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [← hcond.1]; exact ((w0 &&& 0xffc00000#32).extractLsb' 30 2).isLt
      have hopc_lt : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat < 4 :=
        ((w0 &&& 0xffc00000#32).extractLsb' 22 2).isLt
      rcases scale with _ | _ | _ | _ | _ <;> try omega
      all_goals
        match h_opc : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
        | 0 | 1 | 2 | 3 =>
          rw [h_opc] at h
          simp only [Arm64.mkLoadStoreInst] at h ⊢
          cases h <;> rfl
        | n + 4 => omega
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · cases h

private theorem decodeLo12MemWord?_str_target {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {mw : MemWidth} {rt rn : Reg}
    (h : AtomSep.decodeLo12MemWord? scale w0 0#64 = some (.str mw rt (.Offset rn 0#64))) :
    AtomSep.decodeLo12MemWord? scale w0 target =
      some (.str mw rt (.Offset rn (target &&& 0xfff#64))) := by
  unfold AtomSep.decodeLo12MemWord? at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i h39
    simp only [h39, ↓reduceIte]
    split at h
    · rename_i hcond
      simp only [hcond, ↓reduceIte]
      have hsc_lt : scale < 4 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [← hcond.1]; exact ((w0 &&& 0xffc00000#32).extractLsb' 30 2).isLt
      have hopc_lt : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat < 4 :=
        ((w0 &&& 0xffc00000#32).extractLsb' 22 2).isLt
      rcases scale with _ | _ | _ | _ | _ <;> try omega
      all_goals
        match h_opc : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
        | 0 | 1 | 2 | 3 =>
          rw [h_opc] at h
          simp only [Arm64.mkLoadStoreInst] at h ⊢
          cases h <;> rfl
        | n + 4 => omega
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h
    · cases h

private theorem decodeLo12MemWord?_ldrSimd_target {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {sz : SimdMemSize} {vt : VReg} {rn : Reg}
    (h : AtomSep.decodeLo12MemWord? scale w0 0#64 = some (.ldrSimd sz vt (.Offset rn 0#64))) :
    AtomSep.decodeLo12MemWord? scale w0 target =
      some (.ldrSimd sz vt (.Offset rn (target &&& 0xfff#64))) := by
  unfold AtomSep.decodeLo12MemWord? at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i h39
    split at h
    · rename_i hcond
      have hsc_lt : scale < 4 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [← hcond.1]; exact ((w0 &&& 0xffc00000#32).extractLsb' 30 2).isLt
      have hopc_lt : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat < 4 :=
        ((w0 &&& 0xffc00000#32).extractLsb' 22 2).isLt
      rcases scale with _ | _ | _ | _ | _ <;> try omega
      all_goals
        match h_opc : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
        | 0 | 1 | 2 | 3 => rw [h_opc] at h; simp only [Arm64.mkLoadStoreInst] at h; cases h
        | n + 4 => omega
    · cases h
  · rename_i hnot39
    simp only [hnot39]
    split at h
    · rename_i h3d
      simp only [h3d, ↓reduceIte]
      split at h
      · split at h
        · rename_i hsc
          simp only [hsc, ↓reduceIte]
          split at h
          · rename_i his
            simp only [his, ↓reduceIte]
            cases h; rfl
          · cases h
        · cases h
      · cases h
    · cases h

private theorem decodeLo12MemWord?_strSimd_target {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {sz : SimdMemSize} {vt : VReg} {rn : Reg}
    (h : AtomSep.decodeLo12MemWord? scale w0 0#64 = some (.strSimd sz vt (.Offset rn 0#64))) :
    AtomSep.decodeLo12MemWord? scale w0 target =
      some (.strSimd sz vt (.Offset rn (target &&& 0xfff#64))) := by
  unfold AtomSep.decodeLo12MemWord? at h ⊢
  dsimp only at h ⊢
  split at h
  · rename_i h39
    split at h
    · rename_i hcond
      have hsc_lt : scale < 4 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rw [← hcond.1]; exact ((w0 &&& 0xffc00000#32).extractLsb' 30 2).isLt
      have hopc_lt : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat < 4 :=
        ((w0 &&& 0xffc00000#32).extractLsb' 22 2).isLt
      rcases scale with _ | _ | _ | _ | _ <;> try omega
      all_goals
        match h_opc : ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
        | 0 | 1 | 2 | 3 => rw [h_opc] at h; simp only [Arm64.mkLoadStoreInst] at h; cases h
        | n + 4 => omega
    · cases h
  · rename_i hnot39
    simp only [hnot39]
    split at h
    · rename_i h3d
      simp only [h3d, ↓reduceIte]
      split at h
      · split at h
        · rename_i hsc
          simp only [hsc, ↓reduceIte]
          split at h
          · cases h
          · rename_i his
            simp only [his]
            cases h; rfl
        · cases h
      · cases h
    · cases h

private theorem encodeStoreVal_eq_encodeMemSizedPure_sub'' (sz : MemWidth) (v : BitVec 64)
    (h : sz ≠ .X64) :
    encodeStoreVal sz (.i32 (v.truncate 32)) = encodeMemSizedPure sz v := by
  cases sz with
  | X64 => exact absurd rfl h
  | W32 => rfl
  | H16 =>
    simp only [encodeStoreVal, encodeMemSizedPure, Val.as32, BitVec.truncate_eq_setWidth]
    congr 1; exact BitVec.setWidth_setWidth_of_le v (by decide : 16 ≤ 32)
  | B8 =>
    simp only [encodeStoreVal, encodeMemSizedPure, Val.as32, BitVec.truncate_eq_setWidth]
    congr 1; exact BitVec.setWidth_setWidth_of_le v (by decide : 8 ≤ 32)

private theorem encodeStoreVal_length'' (sz : MemWidth) (v : Val) :
    (encodeStoreVal sz v).length = sz.bytes := by
  cases sz <;> simp [encodeStoreVal, MemWidth.bytes, Arm64.leBytes16, Arm64.leBytes32, Arm64.leBytes64]

private theorem decodeLoadVal_eq_decodeMemSizedPure'' (rw : RegWidth) (sz : MemWidth) (signed : Bool)
    (bs : List (BitVec 8)) :
    let out64 := rw == .W64
    let raw := decodeMemSizedPure sz signed bs 0
    match rw with
    | .W64 => decodeLoadVal sz signed out64 bs = .i64 raw
    | .W32 => decodeLoadVal sz signed out64 bs = .i32 (raw.truncate 32) := by
  have hbeq64 : (RegWidth.W64 == .W64) = true := rfl
  have hbeq32 : (RegWidth.W32 == .W64) = false := rfl
  cases rw <;> cases sz <;> cases signed
  all_goals
    dsimp only
    try rw [hbeq64]
    try rw [hbeq32]
    dsimp only [decodeLoadVal, decodeMemSizedPure]
    try rfl
  all_goals
    have hhead : bs.headD 0#8 = bs.getD 0 0#8 := by cases bs <;> rfl
    try rw [hhead]
    try rfl
  all_goals
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi64 : i < 64 := by omega
    simp [BitVec.truncate_eq_setWidth, BitVec.getElem_signExtend, hi, hi64]

private theorem liftFnInst_adrpPage_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {addend : Int} {rd : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .adrpPage symId target addend rd } allowGot = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .adrpPage symId target addend rd } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, r, hreloc, hrkind, hrtgt, hradd, hstand, hw0, hrd_eq, _⟩ :=
    checkFnMachInst_adrpPage_spec hchk
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
    subst hd
    have hrel' := fnWriteGpr_stateRel
      (v := Arm64.Obj.pageOf (pl.resolveTarget r.target r.addend))
      hrel hlift trivial (by simp [symValDenotes64, hrtgt, hradd])
    refine step_atom_single_adrp hctx hreloc hrkind hstand hw0 hatom_align ?_
    rw [atomOff_add4, hrd_eq, ← hn, ← hsl]
    exact hcont env P _ hrel' hwp
  · cases hlift

private theorem liftFnInst_adrAnchor_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {anchorOff : Nat}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .adrAnchor anchorOff } allowGot = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .adrAnchor anchorOff } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨ha, hb, hnone, hdec, rd, imm, hinst_eq, htarget, _, _⟩ :=
    checkFnMachInst_adrAnchor_spec hchk
  subst hinst_eq
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
    subst hd
    have hpc_eq : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm =
        pl.atomAddr atom.id + BitVec.ofNat 64 anchorOff := by
      rw [BitVec.add_assoc, htarget]
    have hrel' := fnWriteGpr_stateRel
      (v := (pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm)
      hrel hlift trivial (by dsimp only [symValDenotes64]; exact hpc_eq)
    have heval : evalPureInstr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.adr false rd imm) rb =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
              rb.writeReg64 rd ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm)) := by
      dsimp only [evalPureInstr?, evalAdrPure]
      rw [atomOff_add4]; simp only [Bool.false_eq_true, ↓reduceIte]
    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec heval ?_
    rw [← hn, ← hsl]
    exact hcont env P _ hrel' hwp
  · cases hlift

private theorem liftFnInst_addLo12_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {addend : Int} {rd rn : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .addLo12 symId target addend rd rn } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .addLo12 symId target addend rd rn } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .addLo12 symId target addend rd rn } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, r, hreloc, hrkind, hrtgt, hradd, hstand, hw0, hrd_eq, hrn_eq, _, _⟩ :=
    checkFnMachInst_addLo12_spec hchk
  have hsym_sig : symSigs[symId]? = some (target, 0, 0) := by
    simpa [checkFnMachInstSym] using hchkSym
  have hsym_addr : callees.symAddr symId = pl.targetBase target :=
    hcallees.symAddr_ok symId target 0 0 hsym_sig
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
    obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
    dsimp only [symValDenotes64] at hrn_val
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
    have pr := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
    obtain ⟨env1, hrel1, hpres1, ⟨hv1, hval1⟩, hwp1⟩ :=
      fnPureRun_exec pr (hrev.symm.trans hwr).symm hrel hwp
    have hval_res : envGet env1 (toDeBruijn (st.emit0 (.symAddr symId addend)).2.nextId
        (st.emit0 (.symAddr symId addend)).1) = .i64 (pl.resolveTarget r.target r.addend) := by
      rw [hval1]
      dsimp only [evalPureOp]
      rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
    have hsum : rb.readReg64 rn + Arm64.Obj.lo12Of (pl.resolveTarget r.target r.addend) =
        pl.resolveTarget r.target r.addend := by
      rw [hrn_val, ← hrtgt, ← hradd, AtomSep.Pure.pageOf_add_lo12Of]
    have hrel' := fnWriteGpr_stateRel (v := pl.resolveTarget r.target r.addend) hrel1 hlift hv1
      (by simpa [symValDenotes64] using hval_res)
    have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hn, hsl]; dsimp only [FnLiftState.emit0, FnLiftState.pushOp]
      exact framePrivateOwn_mono_env hpres1 hrel.slots_wf
    refine step_atom_single_addLo12 hctx hreloc hrkind hstand hw0 hatom_align ?_
    rw [atomOff_add4, hrd_eq, hrn_eq, hsum]
    have hent : ctx ∗ regsOwn (rb.writeReg64 rd (pl.resolveTarget r.target r.addend)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
        ctx ∗ regsOwn (rb.writeReg64 rd (pl.resolveTarget r.target r.addend)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P :=
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
    exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)
  · cases hlift

private theorem liftFnInst_gotPair_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {symSimdSigs : List (SymId × Nat × Nat)}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {rd : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl target)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .gotPair symId target rd } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .gotPair symId target rd } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .gotPair symId target rd } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 8))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, rdBits, r, hpair, hrd_eq, hrtgt, _⟩ := checkFnMachInst_gotPair_spec hchk
  have hsym_addr : callees.symAddr symId = pl.targetBase target := by
    unfold checkFnMachInstSym at hchkSym
    cases hget : symSigs[symId]? with
    | none => simp [hget] at hchkSym
    | some triple =>
      rcases triple with ⟨t, ac, rc⟩
      simp only [hget, beq_iff_eq] at hchkSym
      subst hchkSym
      exact hcallees.symAddr_ok symId t ac rc hget
  unfold liftFnInst at hlift; dsimp only at hlift
  obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
  have pr := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId 0)
  obtain ⟨env1, hrel1, hpres1, ⟨hv1, hval1⟩, hwp1⟩ :=
    fnPureRun_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hval_res : envGet env1 (toDeBruijn (st.emit0 (.symAddr symId 0)).2.nextId
      (st.emit0 (.symAddr symId 0)).1) = .i64 (pl.targetBase r.target) := by
    rw [hval1]
    dsimp only [evalPureOp]
    rw [hsym_addr, hrtgt]
    simp
  have hrel' := fnWriteGpr_stateRel (v := pl.targetBase r.target) hrel1 hlift hv1
    (by simpa [symValDenotes64] using hval_res)
  have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) := by
    rw [hn, hsl]; dsimp only [FnLiftState.emit0, FnLiftState.pushOp]
    exact framePrivateOwn_mono_env hpres1 hrel.slots_wf
  refine step_atom_gotPair hctx (hrtgt.symm ▸ hgot) hpair hatom_align ?_
  rw [atomOff_add8, hrd_eq]
  have hent : ctx ∗ regsOwn (rb.writeReg64 rd (pl.targetBase r.target)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn (rb.writeReg64 rd (pl.targetBase r.target)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P :=
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
  exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)

private theorem liftFnInst_adrGotPage_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {rd : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .adrGotPage symId target rd } allowGot = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .adrGotPage symId target rd } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, r, hreloc, hrkind, hrtgt, _, hstand, hw0, hrd_eq, _⟩ :=
    checkFnMachInst_adrGotPage_spec hchk
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
    have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
    subst hd
    have hrel' := fnWriteGpr_stateRel
      (v := Arm64.Obj.pageOf (pl.gotSlot r.target))
      hrel hlift trivial (by simp [symValDenotes64, hrtgt])
    refine step_atom_single_adrpGot hctx hreloc hrkind hstand hw0 hatom_align ?_
    rw [atomOff_add4, hrd_eq, ← hn, ← hsl]
    exact hcont env P _ hrel' hwp
  · cases hlift

private theorem liftFnInst_ld64GotLo12_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {symSimdSigs : List (SymId × Nat × Nat)}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {rt rn : Reg}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl target)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .ld64GotLo12 symId target rt rn } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .ld64GotLo12 symId target rt rn } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .ld64GotLo12 symId target rt rn } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, r, hreloc, hrkind, hrtgt, _, hstand, hw0, hrt_eq, hrn_eq, _, hrn_ne_sp⟩ :=
    checkFnMachInst_ld64GotLo12_spec hchk
  have hsym_addr : callees.symAddr symId = pl.targetBase target := by
    unfold checkFnMachInstSym at hchkSym
    cases hget : symSigs[symId]? with
    | none => simp [hget] at hchkSym
    | some triple =>
      rcases triple with ⟨t, ac, rc⟩
      simp only [hget, beq_iff_eq] at hchkSym
      subst hchkSym
      exact hcallees.symAddr_ok symId t ac rc hget
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hrn_page : st.readGpr rn = some (.gotPage symId target) := hcond.2
    obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
    dsimp only [symValDenotes64] at hrn_val
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
    have pr := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId 0)
    obtain ⟨env1, hrel1, hpres1, ⟨hv1, hval1⟩, hwp1⟩ :=
      fnPureRun_exec pr (hrev.symm.trans hwr).symm hrel hwp
    have hval_res : envGet env1 (toDeBruijn (st.emit0 (.symAddr symId 0)).2.nextId
        (st.emit0 (.symAddr symId 0)).1) = .i64 (pl.targetBase r.target) := by
      rw [hval1]
      dsimp only [evalPureOp]
      rw [hsym_addr, hrtgt]
      simp
    have hrel' := fnWriteGpr_stateRel (v := pl.targetBase r.target) hrel1 hlift hv1
      (by simpa [symValDenotes64] using hval_res)
    have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) := by
      rw [hn, hsl]; dsimp only [FnLiftState.emit0, FnLiftState.pushOp]
      exact framePrivateOwn_mono_env hpres1 hrel.slots_wf
    refine step_atom_single_gotLdr hctx (hrtgt.symm ▸ hgot) hreloc hrkind hstand hw0
      (by rwa [hrn_eq]) (by rw [hrn_eq, hrn_val, hrtgt]) hatom_align ?_
    rw [atomOff_add4, hrt_eq]
    have hent : ctx ∗ regsOwn (rb.writeReg64 rt (pl.targetBase r.target)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
        ctx ∗ regsOwn (rb.writeReg64 rt (pl.targetBase r.target)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P :=
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
    exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)
  · cases hlift

private theorem liftFnInst_ldstLo12_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {addend : Int}
    {kind : Arm64.Obj.RelocKind} {symSimdSigs : List (SymId × Nat × Nat)}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .ldstLo12 symId target addend kind } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .ldstLo12 symId target addend kind } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .ldstLo12 symId target addend kind } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, _, scale, r, hscale, hreloc, hrkind, hrtgt, hradd, hstand, hdec0, hlo12⟩ :=
    checkFnMachInst_ldstLo12_spec hchk
  have hsym_sig : symSigs[symId]? = some (target, 0, 0) := by
    simpa [checkFnMachInstSym] using hchkSym
  have hsym_addr : callees.symAddr symId = pl.targetBase target :=
    hcallees.symAddr_ok symId target 0 0 hsym_sig
  let t : BitVec 64 := pl.resolveTarget r.target r.addend
  unfold liftFnInst at hlift; dsimp only at hlift
  split at hlift
  · next rw mw signed rt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]
        exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      let out64 : Bool := rw == .W64
      let loadOp : Op := .load mw signed out64 (toDeBruijn st1.nextId addrId)
      let st2 := (st1.pushOp loadOp).2
      obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hlift
      have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
      have hdeq : delta = [loadOp] ++ pr1.delta :=
        List.append_cancel_right (hrev.symm.trans (by
          rw [hwr]; dsimp only [FnLiftState.pushOp]; rw [pr1.revOps_eq]; rfl))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      obtain ⟨env1, hrel1, hpres01, ⟨haddr_lt, haddr_val⟩, hwp1⟩ :=
        fnPureRun_exec pr1 pr1.revOps_eq hrel hwp
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
      refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
      have haddr_t : envGet env1 (toDeBruijn st1.nextId addrId) = .i64 t := by
        rw [haddr_val]; dsimp only [evalPureOp, t]
        rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
      dsimp only [wpOpStep, loadOp] at hwp1
      rw [haddr_t] at hwp1
      dsimp only [Val.as64] at hwp1
      rcases hwp1 with ⟨dq, bs, R, hlen, hent, hwp2⟩
      let env2 := decodeLoadVal mw signed out64 bs :: env1
      have hrel2 : FnStateRel pl lay rb0 st2 env2 rb (pl.atomAddr atom.id) := fnStateRel_pushOp hrel1 loadOp _
      have hdec_eq := decodeLoadVal_eq_decodeMemSizedPure'' rw mw signed bs
      have hval_at : envGet env2 (toDeBruijn st2.nextId st1.nextId) = decodeLoadVal mw signed out64 bs :=
        envGet_cons_zero _ _ _
      have hrel' := fnStateRel_writeGprW (val64 := decodeMemSizedPure mw signed bs 0) hrel2 hlift
        (by dsimp only [st2, st1, FnLiftState.pushOp, FnLiftState.emit0]; omega)
        (by cases rw <;> (dsimp only [FnLiftState.pushOp]; rw [hval_at]; exact hdec_eq))
      have hpres02 : ∀ id, id < st.nextId →
          envGet env2 (toDeBruijn st'.nextId id) = envGet env (toDeBruijn st.nextId id) := by
        intro id hid
        rw [hn]
        have hid1 : id < st1.nextId := Nat.lt_of_lt_of_le hid pr1.nextId_le
        exact (envGet_cons_succ _ env1 st1.nextId id hid1).trans (hpres01 id hid)
      have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) := by
        rw [hsl]; dsimp only [st2, st1, FnLiftState.pushOp, FnLiftState.emit0]
        exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
      have hsp_ok : checkMemSPAligned (.ldr rw mw signed rt (.Offset rn (t &&& 0xfff#64))) rb = true :=
        fnStateRel_checkAddrSPAligned hrel _
      have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldr rw mw signed rt (.Offset rn (t &&& 0xfff#64))) rb = some (t, mw.bytes) := by
        simp [evalMemReadAddr?, evalAddrModePure, hea_eq]
      have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldr rw mw signed rt (.Offset rn (t &&& 0xfff#64))) rb bs =
          some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
            rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) := by
        dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure]
        rw [atomOff_add4]
      have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
          ctx ∗ regsOwn rb ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) := by
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono hpriv_mono hent)))) ?_
        exact Entails.of_eq (by sep_perm)
      refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
      refine step_atom_ldstLo12_memRead hctx hreloc (by rw [hrkind]; exact hscale) hatom_align
        (decodeLo12MemWord?_ldr_target hlo12) hsp_ok had hlen hfin ?_
      refine Reaches.conseq (Entails.of_eq (show
        ctx ∗ regsOwn (rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn (rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ (ptsTo t dq bs ∗ R)
        by sep_perm)) (fun _ => Entails.rfl) ?_
      exact hcont env2 (ptsTo t dq bs ∗ R) _ hrel' hwp2
    · cases hlift
  · next mw rt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]
        exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
      have hstr_core : ∀ (valId : Nat) (st2 : FnLiftState),
          FnPureRun pl lay callees rb0 st1 st2 rb (fun env2 =>
            valId < st2.nextId ∧
            encodeStoreVal mw (envGet env2 (toDeBruijn st2.nextId valId)) =
              encodeMemSizedPure mw (rb.readReg64 rt)) →
          some (st2.pushEffect (.store mw (toDeBruijn st2.nextId addrId) (toDeBruijn st2.nextId valId))) =
            some st' →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
        intro valId st2 prV hfin_str
        simp only [Option.some.injEq] at hfin_str; subst hfin_str
        have prAV := pr1.bind prV
        let storeOp : Op := .store mw (toDeBruijn st2.nextId addrId) (toDeBruijn st2.nextId valId)
        have hdeq : delta = [storeOp] ++ prAV.delta :=
          List.append_cancel_right (hrev.symm.trans (by
            dsimp only [FnLiftState.pushEffect]; rw [prAV.revOps_eq]; rfl))
        subst hdeq
        rw [List.reverse_append, List.append_assoc] at hwp
        obtain ⟨env2, hrel2, hpres02, ⟨⟨env1, ⟨haddr_lt, haddr_val⟩, hpres12⟩, ⟨_, hbytes_eq⟩⟩, hwp2⟩ :=
          fnPureRun_exec prAV prAV.revOps_eq hrel hwp
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp2
        refine wpOps_step_reaches4 hwp2 fun P hwp2 => ?_
        have haddr_e2 : envGet env2 (toDeBruijn st2.nextId addrId) = .i64 t := by
          rw [hpres12 addrId haddr_lt, haddr_val]; dsimp only [evalPureOp, t]
          rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
        dsimp only [wpOpStep, storeOp] at hwp2
        rw [haddr_e2, hbytes_eq] at hwp2
        dsimp only [Val.as64] at hwp2
        rcases hwp2 with ⟨R, hpre, hwp3⟩
        have hrel' : FnStateRel pl lay rb0 (st2.pushEffect storeOp) env2 rb (pl.atomAddr atom.id) :=
          ⟨hrel2.depth, hrel2.vdepth, hrel2.slots_len, hrel2.len_eq, hrel2.sp_bound, hrel2.sp_align,
           hrel2.sp_eq, hrel2.sp_range, hrel2.sp_off_align, hrel2.d_saved,
           hrel2.gpr_ok, hrel2.vreg_ok, hrel2.slots_wf, hrel2.flags_ok⟩
        have hlen_new : (encodeMemSizedPure mw (rb.readReg64 rt)).length = mw.bytes := by
          rw [← hbytes_eq]; exact encodeStoreVal_length'' mw _
        have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
            framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
          rw [prAV.slots_eq]
          exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
        have hsp_ok : checkMemSPAligned (.str mw rt (.Offset rn (t &&& 0xfff#64))) rb = true :=
          fnStateRel_checkAddrSPAligned hrel _
        have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (.str mw rt (.Offset rn (t &&& 0xfff#64))) rb =
            some (t, encodeMemSizedPure mw (rb.readReg64 rt),
              pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
          dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure]
          rw [hea_eq, atomOff_add4]
        rcases hpre with huninit | ⟨oldBs, hold_len, hinit⟩
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsToUninit t (encodeMemSizedPure mw (rb.readReg64 rt)).length ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) := by
            rw [hlen_new]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono huninit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_uninit hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_str_target hlo12) hsp_ok heval ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (encodeMemSizedPure mw (rb.readReg64 rt)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (encodeMemSizedPure mw (rb.readReg64 rt)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env2 _ rb hrel' hwp3
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsTo t .full oldBs ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) := by
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono hinit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_ptsTo hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_str_target hlo12) hsp_ok heval (hold_len.trans hlen_new.symm) ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (encodeMemSizedPure mw (rb.readReg64 rt)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (encodeMemSizedPure mw (rb.readReg64 rt)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env2 _ rb hrel' hwp3
      cases mw with
      | X64 =>
        cases hr : st1.readReg64 lay rt with
        | none => simp [st1, hr] at hlift
        | some p2 =>
          rcases p2 with ⟨valId, st2⟩
          simp only [st1, hr, bind, Option.bind] at hlift
          exact hstr_core valId st2
            ((fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hr).map
              fun env2 ⟨hlt, hv⟩ => ⟨hlt, by rw [hv]; rfl⟩)
            hlift
      | W32 | H16 | B8 =>
        cases hr : st1.readReg32 rt with
        | none => simp [st1, hr] at hlift
        | some p2 =>
          rcases p2 with ⟨valId, st2⟩
          simp only [st1, hr, bind, Option.bind] at hlift
          exact hstr_core valId st2
            ((fnReadReg32_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) hr).map
              fun env2 ⟨hlt, hv⟩ => ⟨hlt, by rw [hv]; exact encodeStoreVal_eq_encodeMemSizedPure_sub'' _ _ (by decide)⟩)
            hlift
    · cases hlift
  · next vt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]; exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      let loadOp : Op := .loadQ (toDeBruijn st1.nextId addrId)
      let st2 := (st1.pushOp loadOp).2
      obtain ⟨hwr, hn, hsl, _, _, _⟩ := fnWriteVreg_meta hlift
      have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
      have hdeq : delta = [loadOp] ++ pr1.delta :=
        List.append_cancel_right (hrev.symm.trans (by
          rw [hwr]; dsimp only [FnLiftState.pushOp]; rw [pr1.revOps_eq]; rfl))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      obtain ⟨env1, hrel1, hpres01, ⟨_, haddr_val⟩, hwp1⟩ :=
        fnPureRun_exec pr1 pr1.revOps_eq hrel hwp
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
      refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
      have haddr_t : envGet env1 (toDeBruijn st1.nextId addrId) = .i64 t := by
        rw [haddr_val]; dsimp only [evalPureOp, t]
        rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
      dsimp only [wpOpStep, loadOp] at hwp1
      rw [haddr_t] at hwp1; dsimp only [Val.as64] at hwp1
      rcases hwp1 with ⟨dq, bs, R, hlen, hent, hwp2⟩
      let env2 := Val.v128 (Arm64.word128OfBytesLE bs 0) :: env1
      have hrel2 : FnStateRel pl lay rb0 st2 env2 rb (pl.atomAddr atom.id) := fnStateRel_pushOp hrel1 loadOp _
      have hrel' := fnWriteVreg_stateRel (val := Arm64.word128OfBytesLE bs 0) hrel2 hlift
        (by dsimp only [st2, st1, FnLiftState.pushOp]; omega)
        (by dsimp only [st2, FnLiftState.pushOp, env2]; exact envGet_cons_zero _ _ _)
      have hpres02 : ∀ id, id < st.nextId →
          envGet env2 (toDeBruijn st'.nextId id) = envGet env (toDeBruijn st.nextId id) := by
        intro id hid; rw [hn]
        exact (envGet_cons_succ _ env1 st1.nextId id (Nat.lt_of_lt_of_le hid pr1.nextId_le)).trans (hpres01 id hid)
      have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) := by
        rw [hsl]; dsimp only [st2, st1, FnLiftState.pushOp, FnLiftState.emit0]
        exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
      have hsp_ok : checkMemSPAligned (.ldrSimd .Q128 vt (.Offset rn (t &&& 0xfff#64))) rb = true :=
        fnStateRel_checkAddrSPAligned hrel _
      have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldrSimd .Q128 vt (.Offset rn (t &&& 0xfff#64))) rb = some (t, 16) := by
        simp [evalMemReadAddr?, evalAddrModePure, hea_eq, SimdMemSize.bytes]
      have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldrSimd .Q128 vt (.Offset rn (t &&& 0xfff#64))) rb bs =
          some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
            rb.writeVReg128 vt (Arm64.word128OfBytesLE bs 0)) := by
        dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeSimdSizedPure]
        rw [atomOff_add4]
      have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
          ctx ∗ regsOwn rb ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) := by
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono hpriv_mono hent)))) ?_
        exact Entails.of_eq (by sep_perm)
      refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
      refine step_atom_ldstLo12_memRead hctx hreloc (by rw [hrkind]; exact hscale) hatom_align
        (decodeLo12MemWord?_ldrSimd_target hlo12) hsp_ok had hlen hfin ?_
      refine Reaches.conseq (Entails.of_eq (show
        ctx ∗ regsOwn (rb.writeVReg128 vt (Arm64.word128OfBytesLE bs 0)) ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn (rb.writeVReg128 vt (Arm64.word128OfBytesLE bs 0)) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ (ptsTo t dq bs ∗ R)
        by sep_perm)) (fun _ => Entails.rfl) ?_
      exact hcont env2 (ptsTo t dq bs ∗ R) _ hrel' hwp2
    · cases hlift
  · next vt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]; exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      let loadOp : Op := .loadD (toDeBruijn st1.nextId addrId)
      let st2 := (st1.pushOp loadOp).2
      obtain ⟨hwr, hn, hsl, _, _, _⟩ := fnWriteVreg_meta hlift
      have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
      have hdeq : delta = [loadOp] ++ pr1.delta :=
        List.append_cancel_right (hrev.symm.trans (by
          rw [hwr]; dsimp only [FnLiftState.pushOp]; rw [pr1.revOps_eq]; rfl))
      subst hdeq
      rw [List.reverse_append, List.append_assoc] at hwp
      obtain ⟨env1, hrel1, hpres01, ⟨_, haddr_val⟩, hwp1⟩ :=
        fnPureRun_exec pr1 pr1.revOps_eq hrel hwp
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
      refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
      have haddr_t : envGet env1 (toDeBruijn st1.nextId addrId) = .i64 t := by
        rw [haddr_val]; dsimp only [evalPureOp, t]
        rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
      dsimp only [wpOpStep, loadOp] at hwp1
      rw [haddr_t] at hwp1; dsimp only [Val.as64] at hwp1
      rcases hwp1 with ⟨dq, bs, R, hlen, hent, hwp2⟩
      let env2 := Val.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env1
      have hrel2 : FnStateRel pl lay rb0 st2 env2 rb (pl.atomAddr atom.id) := fnStateRel_pushOp hrel1 loadOp _
      have hrel' := fnWriteVreg_stateRel (val := (Arm64.word64OfBytesLE bs 0).zeroExtend 128) hrel2 hlift
        (by dsimp only [st2, st1, FnLiftState.pushOp]; omega)
        (by dsimp only [st2, FnLiftState.pushOp, env2]; exact envGet_cons_zero _ _ _)
      have hpres02 : ∀ id, id < st.nextId →
          envGet env2 (toDeBruijn st'.nextId id) = envGet env (toDeBruijn st.nextId id) := by
        intro id hid; rw [hn]
        exact (envGet_cons_succ _ env1 st1.nextId id (Nat.lt_of_lt_of_le hid pr1.nextId_le)).trans (hpres01 id hid)
      have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) := by
        rw [hsl]; dsimp only [st2, st1, FnLiftState.pushOp, FnLiftState.emit0]
        exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
      have hsp_ok : checkMemSPAligned (.ldrSimd .D64 vt (.Offset rn (t &&& 0xfff#64))) rb = true :=
        fnStateRel_checkAddrSPAligned hrel _
      have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldrSimd .D64 vt (.Offset rn (t &&& 0xfff#64))) rb = some (t, 8) := by
        simp [evalMemReadAddr?, evalAddrModePure, hea_eq, SimdMemSize.bytes]
      have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldrSimd .D64 vt (.Offset rn (t &&& 0xfff#64))) rb bs =
          some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
            rb.writeVReg128 vt ((Arm64.word64OfBytesLE bs 0).zeroExtend 128)) := by
        dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure, decodeSimdSizedPure]
        rw [atomOff_add4]
      have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
          ctx ∗ regsOwn rb ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) := by
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono hpriv_mono hent)))) ?_
        exact Entails.of_eq (by sep_perm)
      refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
      refine step_atom_ldstLo12_memRead hctx hreloc (by rw [hrkind]; exact hscale) hatom_align
        (decodeLo12MemWord?_ldrSimd_target hlo12) hsp_ok had hlen hfin ?_
      refine Reaches.conseq (Entails.of_eq (show
        ctx ∗ regsOwn (rb.writeVReg128 vt ((Arm64.word64OfBytesLE bs 0).zeroExtend 128)) ∗ ptsTo t dq bs ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ R) =
        ctx ∗ regsOwn (rb.writeVReg128 vt ((Arm64.word64OfBytesLE bs 0).zeroExtend 128)) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots (pl.atomAddr atom.id) ∗ (ptsTo t dq bs ∗ R)
        by sep_perm)) (fun _ => Entails.rfl) ?_
      exact hcont env2 (ptsTo t dq bs ∗ R) _ hrel' hwp2
    · cases hlift
  · next vt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]; exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      cases hv : st1.readVreg vt with
      | none => simp [st1, hv] at hlift
      | some valId =>
        simp only [st1, hv, bind, Option.bind, Option.some.injEq] at hlift; subst hlift
        have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
        let storeOp : Op := .storeQ (toDeBruijn st1.nextId addrId) (toDeBruijn st1.nextId valId)
        have hdeq : delta = [storeOp] ++ pr1.delta :=
          List.append_cancel_right (hrev.symm.trans (by
            dsimp only [FnLiftState.pushEffect]; rw [pr1.revOps_eq]; rfl))
        subst hdeq
        rw [List.reverse_append, List.append_assoc] at hwp
        obtain ⟨env1, hrel1, hpres01, ⟨_, haddr_val⟩, hwp1⟩ :=
          fnPureRun_exec pr1 pr1.revOps_eq hrel hwp
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
        refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
        have haddr_t : envGet env1 (toDeBruijn st1.nextId addrId) = .i64 t := by
          rw [haddr_val]; dsimp only [evalPureOp, t]
          rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
        have hval_e1 : envGet env1 (toDeBruijn st1.nextId valId) = .v128 (rb.readVReg128 vt) :=
          (hrel1.vreg_ok vt valId hv).2
        dsimp only [wpOpStep, storeOp] at hwp1
        rw [haddr_t, hval_e1] at hwp1; dsimp only [Val.as64, Val.as128] at hwp1
        rcases hwp1 with ⟨R, hpre, hwp2⟩
        have hrel' : FnStateRel pl lay rb0 (st1.pushEffect storeOp) env1 rb (pl.atomAddr atom.id) :=
          ⟨hrel1.depth, hrel1.vdepth, hrel1.slots_len, hrel1.len_eq, hrel1.sp_bound, hrel1.sp_align,
           hrel1.sp_eq, hrel1.sp_range, hrel1.sp_off_align, hrel1.d_saved,
           hrel1.gpr_ok, hrel1.vreg_ok, hrel1.slots_wf, hrel1.flags_ok⟩
        have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
            framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
          rw [pr1.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
        have hsp_ok : checkMemSPAligned (.strSimd .Q128 vt (.Offset rn (t &&& 0xfff#64))) rb = true :=
          fnStateRel_checkAddrSPAligned hrel _
        have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (.strSimd .Q128 vt (.Offset rn (t &&& 0xfff#64))) rb =
            some (t, leBytes128 (rb.readVReg128 vt),
              pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
          dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeSimdSizedPure]
          rw [hea_eq, atomOff_add4]
        rcases hpre with huninit | ⟨oldBs, hold_len, hinit⟩
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsToUninit t (leBytes128 (rb.readVReg128 vt)).length ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
            rw [length_leBytes128]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono huninit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_uninit hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_strSimd_target hlo12) hsp_ok heval ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (leBytes128 (rb.readVReg128 vt)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (leBytes128 (rb.readVReg128 vt)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env1 _ rb hrel' hwp2
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsTo t .full oldBs ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono hinit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_ptsTo hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_strSimd_target hlo12) hsp_ok heval
            (hold_len.trans (length_leBytes128 _).symm) ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (leBytes128 (rb.readVReg128 vt)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (leBytes128 (rb.readVReg128 vt)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env1 _ rb hrel' hwp2
    · cases hlift
  · next vt rn =>
    split at hlift
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hrn_page : st.readGpr rn = some (.symPage symId target addend) := hcond.2
      obtain ⟨_, _, hrn_val⟩ := fnReadGpr_spec hrel hrn_page
      dsimp only [symValDenotes64] at hrn_val
      have hea_eq : rb.readReg64 rn + (t &&& 0xfff#64) = t := by
        rw [hrn_val, ← hrtgt, ← hradd]; exact AtomSep.Pure.pageOf_add_lo12Of t
      let st1 := (st.emit0 (.symAddr symId addend)).2
      let addrId := (st.emit0 (.symAddr symId addend)).1
      cases hv : st1.readVreg vt with
      | none => simp [st1, hv] at hlift
      | some valId =>
        simp only [st1, hv, bind, Option.bind, Option.some.injEq] at hlift; subst hlift
        have pr1 := fnEmit0_run (pl := pl) lay callees rb0 st rb (.symAddr symId addend)
        let storeOp : Op := .storeD (toDeBruijn st1.nextId addrId) (toDeBruijn st1.nextId valId)
        have hdeq : delta = [storeOp] ++ pr1.delta :=
          List.append_cancel_right (hrev.symm.trans (by
            dsimp only [FnLiftState.pushEffect]; rw [pr1.revOps_eq]; rfl))
        subst hdeq
        rw [List.reverse_append, List.append_assoc] at hwp
        obtain ⟨env1, hrel1, hpres01, ⟨_, haddr_val⟩, hwp1⟩ :=
          fnPureRun_exec pr1 pr1.revOps_eq hrel hwp
        dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
        refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
        have haddr_t : envGet env1 (toDeBruijn st1.nextId addrId) = .i64 t := by
          rw [haddr_val]; dsimp only [evalPureOp, t]
          rw [hsym_addr, hrtgt, hradd, LinkPlacement.resolveTarget]
        have hval_e1 : envGet env1 (toDeBruijn st1.nextId valId) = .v128 (rb.readVReg128 vt) :=
          (hrel1.vreg_ok vt valId hv).2
        dsimp only [wpOpStep, storeOp] at hwp1
        rw [haddr_t, hval_e1] at hwp1; dsimp only [Val.as64, Val.as128] at hwp1
        rcases hwp1 with ⟨R, hpre, hwp2⟩
        have hrel' : FnStateRel pl lay rb0 (st1.pushEffect storeOp) env1 rb (pl.atomAddr atom.id) :=
          ⟨hrel1.depth, hrel1.vdepth, hrel1.slots_len, hrel1.len_eq, hrel1.sp_bound, hrel1.sp_align,
           hrel1.sp_eq, hrel1.sp_range, hrel1.sp_off_align, hrel1.d_saved,
           hrel1.gpr_ok, hrel1.vreg_ok, hrel1.slots_wf, hrel1.flags_ok⟩
        have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
            framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
          rw [pr1.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
        have hsp_ok : checkMemSPAligned (.strSimd .D64 vt (.Offset rn (t &&& 0xfff#64))) rb = true :=
          fnStateRel_checkAddrSPAligned hrel _
        have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (.strSimd .D64 vt (.Offset rn (t &&& 0xfff#64))) rb =
            some (t, leBytes64 ((rb.readVReg128 vt).truncate 64),
              pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
          dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeSimdSizedPure]
          rw [hea_eq, atomOff_add4]
        rcases hpre with huninit | ⟨oldBs, hold_len, hinit⟩
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsToUninit t (leBytes64 ((rb.readVReg128 vt).truncate 64)).length ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
            rw [length_leBytes64]
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono huninit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_uninit hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_strSimd_target hlo12) hsp_ok heval ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (leBytes64 ((rb.readVReg128 vt).truncate 64)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (leBytes64 ((rb.readVReg128 vt).truncate 64)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env1 _ rb hrel' hwp2
        · have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
              ctx ∗ regsOwn rb ∗ ptsTo t .full oldBs ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
            refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono hpriv_mono hinit)))) ?_
            exact Entails.of_eq (by sep_perm)
          refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
          refine step_atom_ldstLo12_memWrite_ptsTo hctx hreloc (by rw [hrkind]; exact hscale)
            hatom_align (decodeLo12MemWord?_strSimd_target hlo12) hsp_ok heval
            (hold_len.trans (length_leBytes64 _).symm) ?_
          refine Reaches.conseq (Entails.of_eq (show
            ctx ∗ regsOwn rb ∗ ptsTo t .full (leBytes64 ((rb.readVReg128 vt).truncate 64)) ∗
              (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
            ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗
              (ptsTo t .full (leBytes64 ((rb.readVReg128 vt).truncate 64)) ∗ R)
            by sep_perm)) (fun _ => Entails.rfl) ?_
          exact hcont env1 _ rb hrel' hwp2
    · cases hlift
  · cases hlift

private theorem fnWriteVreg_stateRel_same {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {st st' : FnLiftState} {env : List Val} {rb : MachineRegs}
    {vd : VReg} {id : Nat} {atomBase : BitVec 64}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hw : st.writeVreg vd id = some st')
    (hlt : id < st.nextId)
    (hget : envGet env (toDeBruijn st.nextId id) = .v128 (rb.readVReg128 vd)) :
    FnStateRel pl lay rb0 st' env rb atomBase := by
  have hr := fnWriteVreg_stateRel (val := rb.readVReg128 vd) hrel hw hlt hget
  refine ⟨hr.depth, hr.vdepth, hr.slots_len, hr.len_eq, hr.sp_bound, hr.sp_align,
    hr.sp_eq, hr.sp_range, hr.sp_off_align, ?_, ?_, ?_, hr.slots_wf, hr.flags_ok⟩
  · intro c hc
    have h1 := hr.d_saved c hc
    have hite : (if c.toIdx = vd then rb.readVReg128 vd else rb.readVReg128 c.toIdx) =
        rb.readVReg128 c.toIdx := by split <;> simp_all
    rwa [SimdCalleeReg.read_eq_readVReg128, MachineRegs.readVReg128, MachineRegs.writeVReg128,
      SimdRegs.read_write, ← MachineRegs.readVReg128, hite,
      ← SimdCalleeReg.read_eq_readVReg128] at h1
  · intro idx sv hi hg
    have h1 := hr.gpr_ok idx sv hi hg
    have hread : (rb.writeVReg128 vd (rb.readVReg128 vd)).readReg64 (.gpr idx) = rb.readReg64 (.gpr idx) := by
      cases idx using fin32_elim <;> rfl
    rwa [hread] at h1
  · intro idx id' hg
    have h1 := hr.vreg_ok idx id' hg
    have hite : (if idx = vd then rb.readVReg128 vd else rb.readVReg128 idx) =
        rb.readVReg128 idx := by split <;> simp_all
    rwa [MachineRegs.readVReg128, MachineRegs.writeVReg128, SimdRegs.read_write,
      ← MachineRegs.readVReg128, hite] at h1

private theorem envGet_append_right : ∀ (xs ys : List Val) (i : Nat), xs.length ≤ i →
    envGet (xs ++ ys) i = envGet ys (i - xs.length)
  | [], _, _, _ => by simp
  | x :: xs, ys, 0, hi => by simp at hi
  | x :: xs, ys, i + 1, hi => by
      dsimp only [List.cons_append, envGet, List.length_cons]
      have : i + 1 - (xs.length + 1) = i - xs.length := by omega
      rw [this]
      exact envGet_append_right xs ys i (by simpa using hi)

private theorem envGet_reverse_append_idx (xs : List Val) :
    ∀ (ys : List Val) (j : Nat) (hj : j < xs.length),
      envGet (xs.reverse ++ ys) (xs.length - 1 - j) = xs[j] := by
  induction xs with
  | nil => intro _ _ hj; simp at hj
  | cons x xs ih =>
    intro ys j hj
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    cases j with
    | zero =>
      have hlen : xs.reverse.length = xs.length := List.length_reverse
      have heq : (x :: xs).length - 1 - 0 = xs.reverse.length := by simp [hlen]
      rw [heq, envGet_append_right xs.reverse (x :: ys) xs.reverse.length (Nat.le_refl _)]
      simp [envGet]
    | succ j' =>
      have hj' : j' < xs.length := by simpa using hj
      have heq : (x :: xs).length - 1 - (j' + 1) = xs.length - 1 - j' := by simp; omega
      rw [heq]
      exact ih (x :: ys) j' hj'

private theorem readCallVRetValsAux_getElem (rb' : MachineRegs) :
    ∀ (i n k : Nat) (hk : k < n),
      (readCallVRetValsAux rb' i n)[k]'(by rw [length_readCallVRetValsAux]; exact hk) =
        .v128 (rb'.readVReg128 (BitVec.ofNat 5 (i + k)))
  | _, 0, _, hk => by omega
  | i, n + 1, 0, _ => by rfl
  | i, n + 1, k + 1, hk => by
      have hk' : k < n := by omega
      have hih := readCallVRetValsAux_getElem rb' (i + 1) n k hk'
      have hadd : i + 1 + k = i + (k + 1) := by omega
      simpa [readCallVRetValsAux, hadd] using hih

private theorem readCallRetValsAll_length {rb' : MachineRegs} {rc vrc : Nat} (hrc : rc ≤ 2) :
    (readCallRetValsAll rb' rc vrc).length = rc + vrc := by
  cases vrc with
  | zero => simpa [readCallRetValsAll] using readCallRetVals_length hrc
  | succ k => simp [readCallRetValsAll, readCallRetVals_length hrc, length_readCallVRetValsAux]

private theorem readCallRetValsAll_getElem_left {rb' : MachineRegs} {rc vrc j : Nat}
    (hrc : rc ≤ 2) (hj : j < rc) :
    (readCallRetValsAll rb' rc vrc)[j]'(by rw [readCallRetValsAll_length hrc]; omega) =
      (readCallRetVals rb' rc)[j]'(by rw [readCallRetVals_length hrc]; exact hj) := by
  cases vrc with
  | zero => rfl
  | succ k =>
    exact List.getElem_append_left (by rw [readCallRetVals_length hrc]; exact hj)

private theorem readCallRetValsAll_getElem_right {rb' : MachineRegs} {rc vrc m : Nat}
    (hrc : rc ≤ 2) (hm : m < vrc) :
    (readCallRetValsAll rb' rc vrc)[rc + m]'(by rw [readCallRetValsAll_length hrc]; omega) =
      .v128 (rb'.readVReg128 (BitVec.ofNat 5 m)) := by
  cases vrc with
  | zero => omega
  | succ k =>
    have hright := List.getElem_append_right (as := readCallRetVals rb' rc)
      (bs := readCallVRetValsAux rb' 0 (k + 1)) (i := rc + m)
      (h₂ := by rw [List.length_append, readCallRetVals_length hrc, length_readCallVRetValsAux]; omega)
      (by rw [readCallRetVals_length hrc]; omega)
    have hsub : rc + m - (readCallRetVals rb' rc).length = m := by
      rw [readCallRetVals_length hrc]; omega
    exact hright.trans (by
      simpa [hsub] using readCallVRetValsAux_getElem rb' 0 (k + 1) m hm)

private theorem bindCallVRetRegsAux_meta :
    ∀ {i base n : Nat} {st st' : FnLiftState},
      bindCallVRetRegsAux i base n st = some st' →
      st'.revOps = st.revOps ∧ st'.nextId = st.nextId ∧ st'.slots = st.slots
  | _, _, 0, _, _, h => by
      simp only [bindCallVRetRegsAux, Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl⟩
  | i, base, n + 1, st, st', h => by
      unfold bindCallVRetRegsAux at h
      cases hw : st.writeVreg (BitVec.ofNat 5 i) base with
      | none => simp [hw, bind, Option.bind] at h
      | some st1 =>
        simp only [hw, bind, Option.bind] at h
        obtain ⟨h1, h2, h3, _, _, _⟩ := fnWriteVreg_meta hw
        obtain ⟨h1', h2', h3'⟩ := bindCallVRetRegsAux_meta h
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3⟩

private theorem bindCallRetRegs_meta {st st' : FnLiftState} {retBase retCount vretCount : Nat}
    (h : bindCallRetRegs st retBase retCount vretCount = some st') :
    st'.revOps = st.revOps ∧ st'.nextId = st.nextId ∧ st'.slots = st.slots := by
  cases vretCount with
  | zero =>
    rcases retCount with _ | _ | _ | _
    · simp only [bindCallRetRegs, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩
    · unfold bindCallRetRegs at h
      obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta h
      exact ⟨h1, h2, h3⟩
    · unfold bindCallRetRegs at h
      cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none =>
        have hl : (st.writeGpr (.gpr 0#5) (.ssa retBase .i64)).bind (fun st1 =>
            st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)) = some st' := h
        rw [hw0] at hl; cases hl
      | some st1 =>
        have hl : (st.writeGpr (.gpr 0#5) (.ssa retBase .i64)).bind (fun st1 =>
            st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)) = some st' := h
        rw [hw0] at hl; dsimp only [Option.bind] at hl
        obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta hl
        obtain ⟨h1', h2', h3', _, _⟩ := fnWriteGpr_meta hw0
        exact ⟨h1.trans h1', h2.trans h2', h3.trans h3'⟩
    · cases h
  | succ k =>
    unfold bindCallRetRegs at h
    rcases retCount with _ | _ | _ | _
    · dsimp only [bind, Option.bind] at h
      exact bindCallVRetRegsAux_meta h
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0, bind, Option.bind] at h
      | some st1 =>
        simp only [hw0, bind, Option.bind] at h
        obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta hw0
        obtain ⟨h1', h2', h3'⟩ := bindCallVRetRegsAux_meta h
        exact ⟨h1'.trans h1, h2'.trans h2, h3'.trans h3⟩
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0, bind, Option.bind] at h
      | some st1 =>
        simp only [hw0, bind, Option.bind] at h
        cases hw1 : st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) with
        | none => simp [hw1] at h
        | some st2 =>
          simp only [hw1] at h
          obtain ⟨h1, h2, h3, _, _⟩ := fnWriteGpr_meta hw0
          obtain ⟨h1', h2', h3', _, _⟩ := fnWriteGpr_meta hw1
          obtain ⟨h1'', h2'', h3''⟩ := bindCallVRetRegsAux_meta h
          exact ⟨h1''.trans (h1'.trans h1), h2''.trans (h2'.trans h2), h3''.trans (h3'.trans h3)⟩
    · cases h

private theorem bindCallVRetRegsAux_stateRel {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {rb' : MachineRegs} {atomBase : BitVec 64} :
    ∀ {i base n : Nat} {st st' : FnLiftState},
      FnStateRel pl lay rb0 st env rb' atomBase →
      bindCallVRetRegsAux i base n st = some st' →
      base + n ≤ st.nextId →
      (∀ k, k < n →
        envGet env (toDeBruijn st.nextId (base + k)) =
          .v128 (rb'.readVReg128 (BitVec.ofNat 5 (i + k)))) →
      FnStateRel pl lay rb0 st' env rb' atomBase
  | _, _, 0, _, _, hrel, h, _, _ => by
      simp only [bindCallVRetRegsAux, Option.some.injEq] at h
      subst h; exact hrel
  | i, base, n + 1, st, st', hrel, h, hle, hget => by
      unfold bindCallVRetRegsAux at h
      cases hw : st.writeVreg (BitVec.ofNat 5 i) base with
      | none => simp [hw, bind, Option.bind] at h
      | some st1 =>
        simp only [hw, bind, Option.bind] at h
        obtain ⟨_, hn1, _, _, _, _⟩ := fnWriteVreg_meta hw
        have hrel1 := fnWriteVreg_stateRel_same hrel hw (by omega) (by simpa using hget 0 (by omega))
        refine bindCallVRetRegsAux_stateRel hrel1 h (by omega) fun k hk => ?_
        rw [hn1]
        have h1 : base + 1 + k = base + (k + 1) := by omega
        have h2 : i + 1 + k = i + (k + 1) := by omega
        rw [h1, h2]
        exact hget (k + 1) (by omega)

private theorem bindCallRetRegs_stateRel {pl : LinkPlacement} {lay : FrameLayout}
    {rb0 : MachineRegs} {env : List Val} {rb' : MachineRegs} {atomBase : BitVec 64}
    {st st' : FnLiftState} {retBase retCount vretCount : Nat}
    (hret_le : retCount ≤ 2)
    (hrel : FnStateRel pl lay rb0 st env rb' atomBase)
    (hbind : bindCallRetRegs st retBase retCount vretCount = some st')
    (hle : retBase + (retCount + vretCount) ≤ st.nextId)
    (hgetGpr : ∀ (j : Nat) (hj : j < retCount),
      envGet env (toDeBruijn st.nextId (retBase + j)) =
        (readCallRetVals rb' retCount)[j]'(by rw [readCallRetVals_length hret_le]; exact hj))
    (hgetV : ∀ (m : Nat), m < vretCount →
      envGet env (toDeBruijn st.nextId (retBase + retCount + m)) =
        .v128 (rb'.readVReg128 (BitVec.ofNat 5 m))) :
    FnStateRel pl lay rb0 st' env rb' atomBase := by
  have hstepGpr : ∀ {stG : FnLiftState},
      (match (generalizing := false) retCount with
       | 0 => some st
       | 1 => st.writeGpr (.gpr 0#5) (.ssa retBase .i64)
       | 2 => do
           let st4 ← st.writeGpr (.gpr 0#5) (.ssa retBase .i64)
           st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)
       | _ => none) = some stG →
      FnStateRel pl lay rb0 stG env rb' atomBase ∧ stG.nextId = st.nextId := by
    intro stG hG
    rcases retCount with _ | _ | _ | _
    · simp only [Option.some.injEq] at hG; subst hG; exact ⟨hrel, rfl⟩
    · have hget0 : envGet env (toDeBruijn st.nextId retBase) = .i64 rb'.x0 := by
        simpa [readCallRetVals] using hgetGpr 0 (by omega)
      have hw0' := fnWriteGpr_stateRel (v := rb'.x0) hrel hG
        (by change retBase < st.nextId; omega) hget0
      have hrb_id : rb'.writeReg64 (.gpr 0#5) rb'.x0 = rb' := by cases rb'; rfl
      rw [hrb_id] at hw0'
      exact ⟨hw0', (fnWriteGpr_meta hG).2.1⟩
    · cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none =>
        have hl : (st.writeGpr (.gpr 0#5) (.ssa retBase .i64)).bind (fun st4 =>
            st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)) = some stG := hG
        rw [hw0r] at hl; cases hl
      | some st4 =>
        have hl : (st.writeGpr (.gpr 0#5) (.ssa retBase .i64)).bind (fun st4 =>
            st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)) = some stG := hG
        rw [hw0r] at hl; dsimp only [Option.bind] at hl
        have hget0 : envGet env (toDeBruijn st.nextId retBase) = .i64 rb'.x0 := by
          simpa [readCallRetVals] using hgetGpr 0 (by omega)
        have hw0' := fnWriteGpr_stateRel (v := rb'.x0) hrel hw0r
          (by change retBase < st.nextId; omega) hget0
        have hrb_id0 : rb'.writeReg64 (.gpr 0#5) rb'.x0 = rb' := by cases rb'; rfl
        rw [hrb_id0] at hw0'
        obtain ⟨_, hn4, _, _, _⟩ := fnWriteGpr_meta hw0r
        have hget1 : envGet env (toDeBruijn st4.nextId (retBase + 1)) = .i64 rb'.x1 := by
          rw [hn4]; simpa [readCallRetVals] using hgetGpr 1 (by omega)
        have hw1' := fnWriteGpr_stateRel (v := rb'.x1) hw0' hl
          (by change retBase + 1 < st4.nextId; omega) hget1
        have hrb_id1 : rb'.writeReg64 (.gpr 1#5) rb'.x1 = rb' := by cases rb'; rfl
        rw [hrb_id1] at hw1'
        exact ⟨hw1', (fnWriteGpr_meta hl).2.1.trans hn4⟩
    · omega
  cases vretCount with
  | zero => exact (hstepGpr hbind).1
  | succ k =>
    have hstepV : ∀ {stG : FnLiftState},
        FnStateRel pl lay rb0 stG env rb' atomBase →
        stG.nextId = st.nextId →
        bindCallVRetRegsAux 0 (retBase + retCount) (k + 1) stG = some st' →
        FnStateRel pl lay rb0 st' env rb' atomBase := by
      intro stG hrelG hnG hbv
      refine bindCallVRetRegsAux_stateRel hrelG hbv (by rw [hnG]; omega) fun m hm => ?_
      rw [hnG]; simpa using hgetV m hm
    unfold bindCallRetRegs at hbind
    rcases retCount with _ | _ | _ | _
    · dsimp only [bind, Option.bind] at hbind
      exact hstepV hrel rfl hbind
    · cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0r, bind, Option.bind] at hbind
      | some stG =>
        simp only [hw0r, bind, Option.bind] at hbind
        obtain ⟨hrelG, hnG⟩ := hstepGpr hw0r
        exact hstepV hrelG hnG hbind
    · cases hw0r : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => simp [hw0r, bind, Option.bind] at hbind
      | some st4 =>
        simp only [hw0r, bind, Option.bind] at hbind
        cases hw1r : st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) with
        | none => simp [hw1r] at hbind
        | some stG =>
          simp only [hw1r] at hbind
          have hG : (do
              let st4 ← st.writeGpr (.gpr 0#5) (.ssa retBase .i64)
              st4.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64)) = some stG := by
            simp [hw0r, hw1r]
          obtain ⟨hrelG, hnG⟩ := hstepGpr hG
          exact hstepV hrelG hnG hbind
    · omega

private def finishCallOp (st1 : FnLiftState) (op : Op) (retCount : Nat)
    (flavor : AbiFlavor := .sysv) (preserveDMask : BitVec 8 := 0#8)
    (vretCount : Nat := 0) :
    Option FnLiftState :=
  let (retBase, st2) := st1.pushCallOp op (retCount + vretCount)
  let st3 := st2.clobberForCall flavor preserveDMask
  bindCallRetRegs st3 retBase retCount vretCount

private theorem finishCallOp_meta {st1 st' : FnLiftState} {op : Op} {retCount : Nat}
    {flavor : AbiFlavor} {preserveDMask : BitVec 8} {vretCount : Nat}
    (hlift : finishCallOp st1 op retCount flavor preserveDMask vretCount = some st') :
    let st3 := (st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask
    ∃ dPres,
      st3.revOps = dPres ++ (op :: st1.revOps) ∧
      st'.revOps = dPres ++ (op :: st1.revOps) ∧
      st'.nextId = st3.nextId ∧
      st1.nextId + (retCount + vretCount) ≤ st3.nextId ∧
      st'.slots = st1.slots := by
  let st2 := (st1.pushCallOp op (retCount + vretCount)).2
  let st3 := st2.clobberForCall flavor preserveDMask
  obtain ⟨dPres, hPresRev, hPresLe, hPresSlots, _, _, _, _⟩ :=
    clobberForCall_meta st2 flavor preserveDMask
  obtain ⟨h1, h2, h3⟩ := bindCallRetRegs_meta hlift
  exact ⟨dPres, hPresRev, h1.trans hPresRev, h2, hPresLe, h3.trans hPresSlots⟩

private theorem finishCallOp_afterCall {pl : LinkPlacement} {lay : FrameLayout}
    {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {st1 st' : FnLiftState} {op : Op} {retCount vretCount : Nat}
    {flavor : AbiFlavor} {preserveDMask : BitVec 8}
    {env1 : List Val} {rb rb' : MachineRegs} {dPres opsTail : List Op}
    {P : SepProp} {k : List Val → SepProp → Prop}
    (hret_le : retCount ≤ 2)
    (hrel1 : FnStateRel pl lay rb0 st1 env1 rb atomBase)
    (hcs : CalleeSavedPreservedFor flavor rb rb')
    (hlift : finishCallOp st1 op retCount flavor preserveDMask vretCount = some st')
    (hrev3 : ((st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask).revOps =
      dPres ++ (op :: st1.revOps))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (dPres.reverse ++ opsTail)
      ((readCallRetValsAll rb' retCount vretCount).reverse ++ env1) P k) :
    ∃ env3,
      FnStateRel pl lay rb0 st' env3 rb' atomBase ∧
      (∀ id, id < st1.nextId →
        envGet env3 (toDeBruijn st'.nextId id) = envGet env1 (toDeBruijn st1.nextId id)) ∧
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env3 P k := by
  let retVals := readCallRetValsAll rb' retCount vretCount
  have hrlen : retVals.length = retCount + vretCount := readCallRetValsAll_length hret_le
  obtain ⟨dPres', _, _, hnext', hle3, _⟩ := finishCallOp_meta hlift
  obtain ⟨env3, hrel3, hpres23, hwp3⟩ :=
    fnClobberForCall_preserveD_exec (op := op) hrel1 hcs hrlen hrev3 hwp
  let st3 := (st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask
  have hpres12 : ∀ id, id < st1.nextId →
      envGet (retVals.reverse ++ env1) (toDeBruijn (st1.nextId + (retCount + vretCount)) id) =
        envGet env1 (toDeBruijn st1.nextId id) := by
    intro id hid
    have hge : retVals.reverse.length ≤ toDeBruijn (st1.nextId + (retCount + vretCount)) id := by
      simp [toDeBruijn, hrlen]; omega
    have hsub : toDeBruijn (st1.nextId + (retCount + vretCount)) id - retVals.reverse.length =
        toDeBruijn st1.nextId id := by
      simp [toDeBruijn, hrlen]; omega
    rw [envGet_append_right _ _ _ hge, hsub]
  have hpres13 : ∀ id, id < st1.nextId →
      envGet env3 (toDeBruijn st'.nextId id) = envGet env1 (toDeBruijn st1.nextId id) := by
    intro id hid
    rw [hnext']
    exact (hpres23 id (by omega)).trans (hpres12 id hid)
  have hget_ret : ∀ (j : Nat) (hj : j < retVals.length),
      envGet env3 (toDeBruijn st3.nextId (st1.nextId + j)) = retVals[j] := by
    intro j hj
    rw [hpres23 (st1.nextId + j) (by omega)]
    have hdb : toDeBruijn (st1.nextId + (retCount + vretCount)) (st1.nextId + j) =
        retVals.length - 1 - j := by
      simp [toDeBruijn, hrlen]; omega
    rw [hdb]
    exact envGet_reverse_append_idx retVals env1 j hj
  have hrel' : FnStateRel pl lay rb0 st' env3 rb' atomBase := by
    refine bindCallRetRegs_stateRel hret_le hrel3 hlift hle3 ?_ ?_
    · intro j hj
      exact (hget_ret j (by omega)).trans (readCallRetValsAll_getElem_left hret_le hj)
    · intro m hm
      rw [Nat.add_assoc]
      exact (hget_ret (retCount + m) (by omega)).trans (readCallRetValsAll_getElem_right hret_le hm)
  exact ⟨env3, hrel', hpres13, hwp3⟩

private def finishCall26 (st1 : FnLiftState) (symId : SymId) (argDbs : List Nat) (retCount : Nat)
    (flavor : AbiFlavor := .sysv) (preserveDMask : BitVec 8 := 0#8) (vretCount : Nat := 0) :
    Option FnLiftState :=
  finishCallOp st1 (.call symId argDbs retCount vretCount) retCount flavor preserveDMask vretCount

private theorem wpOpStep_call_unpack {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {symId : SymId} {argDbs : List Nat} {retCount vretCount : Nat}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase (.call symId argDbs retCount vretCount) env P k) :
    ∃ (spec : IRCallSpec) (R : SepProp),
      callees.hasCall symId spec ∧
      (P ⊢ spec.pre (envGetList env argDbs) ∗ R) ∧
      (∀ retVals, retValsValid retCount vretCount retVals →
        k (retVals.reverse ++ env) (spec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases vretCount with
  | zero =>
    rcases h with ⟨spec, R, hcall, hpre, hpost⟩
    exact ⟨spec, R, hcall, hpre, fun rv hvalid => hpost rv hvalid.1 hvalid.2⟩
  | succ _ => exact h

private theorem wpOpStep_callIndirect_unpack {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {target : VarId} {args : List VarId} {retCount : Nat} {isSret : Bool}
    {vargCount vretCount : Nat}
    {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase (.callIndirect target args retCount isSret vargCount vretCount) env P k) :
    ∃ (spec : IRCallSpec) (R : SepProp),
      callees.hasCallAddr (envGet env target).as64 spec ∧
      spec.isSret = isSret ∧
      ((vargCount = 0 ∧ vretCount = 0) ∨ (spec.vargCount = vargCount ∧ spec.vretCount = vretCount)) ∧
      (P ⊢ spec.pre (envGetList env args) ∗ R) ∧
      (∀ retVals, retValsValid retCount vretCount retVals →
        k (retVals.reverse ++ env) (spec.post (envGetList env args) retVals ∗ R)) := by
  cases vargCount with
  | zero =>
    cases vretCount with
    | zero =>
      rcases h with ⟨spec, R, hcall, hsret, hpre, hpost⟩
      exact ⟨spec, R, hcall, hsret, Or.inl ⟨rfl, rfl⟩, hpre, fun rv hvalid => hpost rv hvalid.1 hvalid.2⟩
    | succ _ =>
      rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hpost⟩
      exact ⟨spec, R, hcall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre, hpost⟩
  | succ _ =>
    rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hpost⟩
    exact ⟨spec, R, hcall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre, hpost⟩

private theorem liftFnInst_call26_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {symId : SymId} {target : TargetRef} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {addend : Int} {vargCount vretCount : Nat}
    {st st1 st' : FnLiftState} {argDbs : List Nat} {delta opsTail : List Op}
    {env : List Val} {rb : MachineRegs} {r : RelocSite}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hlive : liveOff off)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hreloc : relocSiteAt atom.relocs off = some r)
    (hrkind : r.kind = .call26) (hradd : r.addend = addend) (hva : validCallAddend target addend = true) (hrtgt : r.target = target)
    (hw0 : (word32OfBytesLE atom.bytes off &&& 0xfc000000#32) = 0x94000000#32)
    (hsym_sig : symSigs[symId]? = some (effectiveCallTarget target addend, argCount, retCount))
    (hsym_simd : symSimdSigOf symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
      valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hlift : finishCall26 st1 symId argDbs retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let callOp : Op := .call symId argDbs retCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prA.revOps_eq]; simp [callOp, List.append_assoc]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env1, hrel1, hpres01, hvm, hwp1⟩ :=
    fnPureRun_exec prA prA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp1
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
  refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
  obtain ⟨irSpec, R, hhasCall, hpre_ir, hpost_ir⟩ := wpOpStep_call_unpack hwp1
  obtain ⟨hundef_tgt, abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.call26_ok off symId (effectiveCallTarget target addend) target addend argCount retCount irSpec
      hlive hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge
  dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hundef : pl.isUndefWeakTarget r.target = false := by
    rw [hrtgt]; exact hundef_tgt
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_call26_addend_frameX30 hx30 hctx hreloc hrkind hundef hw0 hatom_align
    hsp_align hneed (by rw [hrtgt, hradd]; exact hok) (fun rb' hcs => ?_)
  let retVals := readCallRetValsAll rb' retCount vretCount
  obtain ⟨env3, hrel', hpres13, hwp3⟩ :=
    finishCallOp_afterCall hret_le hrel1 hcs hlift hrev3
      (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
  have hpriv2 : framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ⊢
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
    rw [hslots']
    exact framePrivateOwn_mono_env hpres13 hrel1.slots_wf
  have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) ⊢
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
      (irSpec.post (envGetList env1 argDbs) retVals ∗ R) := by
    rw [hrb_sp_eq]
    have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
      by sep_perm)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv2 (sepConj_mono_left R hpb))))
  rw [atomOff_add4]
  refine Reaches.conseq hpost_rw (fun _ => Entails.rfl) ?_
  exact hcont env3 _ rb' hrel' hwp3

private theorem liftFnInst_call26_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {addend : Int} {vargCount vretCount : Nat}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hlive : liveOff off)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .call26 symId target argCount retCount preserveDMask addend vargCount vretCount } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .call26 symId target argCount retCount preserveDMask addend vargCount vretCount } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .call26 symId target argCount retCount preserveDMask addend vargCount vretCount } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, harg_le, hret_le, _, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26_spec hchk
  simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchkSym
  obtain ⟨⟨hnotSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
  unfold liftFnInst at hlift; dsimp only at hlift
  by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
  · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
  · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
      have hf : (st.spOff != -(Int.ofNat lay.frameSize)) = false := Bool.eq_false_iff.mpr hsp_full
      simpa [bne_eq_false_iff_eq] using hf
    simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
    cases hargs : liftCallAllArgs lay false argCount vargCount st with
    | none => simp [hargs] at hlift
    | some pa =>
      rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
      have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
            (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
        (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
          (fun _ h => by rw [hnotSret]; exact h.2)
      exact liftFnInst_call26_core hctx hatom_align hcallees hlive harg_le hret_le hreloc hrkind hradd hva hrtgt hw0
        hsym_sig hsym_simd hsp_eq_off prA hlift hrev hrel hwp hcont

private theorem liftFnInst_call26Sret_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {target : TargetRef} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {addend : Int} {vargCount vretCount : Nat}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hlive : liveOff off)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .call26Sret symId target argCount retCount preserveDMask addend vargCount vretCount } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .call26Sret symId target argCount retCount preserveDMask addend vargCount vretCount } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .call26Sret symId target argCount retCount preserveDMask addend vargCount vretCount } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨_, _, harg_le, hret_le, _, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26Sret_spec hchk
  simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
  obtain ⟨⟨hSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
  unfold liftFnInst at hlift; dsimp only at hlift
  by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
  · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
  · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
      have hf : (st.spOff != -(Int.ofNat lay.frameSize)) = false := Bool.eq_false_iff.mpr hsp_full
      simpa [bne_eq_false_iff_eq] using hf
    simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
    cases hargs : liftCallAllArgs lay true argCount vargCount st with
    | none => simp [hargs] at hlift
    | some pa =>
      rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
      have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
            (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
        (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
          (fun _ h => by rw [hSret]; exact h.2)
      exact liftFnInst_call26_core hctx hatom_align hcallees hlive harg_le hret_le hreloc hrkind hradd hva hrtgt hw0
        hsym_sig hsym_simd hsp_eq_off prA hlift hrev hrel hwp hcont

private theorem liftFnInst_selfCall_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {imm : BitVec 64} {symId : SymId} {argCount retCount : Nat} {preserveDMask : BitVec 8}
    {vargCount vretCount : Nat}
    {st st1 st' : FnLiftState} {argDbs : List Nat} {delta opsTail : List Op}
    {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.bl imm))
    (hzero : BitVec.ofNat 64 off + imm = 0#64)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hsym_sig : symSigs[symId]? = some (.atom atom.id 0, argCount, retCount))
    (hsym_simd : symSimdSigOf symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
      valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hlift : finishCall26 st1 symId argDbs retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let callOp : Op := .call symId argDbs retCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prA.revOps_eq]; simp [callOp, List.append_assoc]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env1, hrel1, hpres01, hvm, hwp1⟩ :=
    fnPureRun_exec prA prA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp1
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp1
  refine wpOps_step_reaches4 hwp1 fun P hwp1 => ?_
  obtain ⟨irSpec, R, hhasCall, hpre_ir, hpost_ir⟩ := wpOpStep_call_unpack hwp1
  obtain ⟨abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.selfCall_ok off symId argCount retCount irSpec hhasCall hsym_sig hnone
      hoff_align hoff_bound ⟨imm, hdec⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge
  dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  have htarget : (pl.atomAddr atom.id + BitVec.ofNat 64 off) + imm = pl.atomAddr atom.id := by
    rw [BitVec.add_assoc, hzero, BitVec.add_zero]
  refine step_atom_bl_noReloc_frameX30 hx30 hctx hoff_align hoff_bound hnone hatom_align hdec
    htarget hsp_align hneed hok (fun rb' hcs => ?_)
  let retVals := readCallRetValsAll rb' retCount vretCount
  obtain ⟨env3, hrel', hpres13, hwp3⟩ :=
    finishCallOp_afterCall hret_le hrel1 hcs hlift hrev3
      (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
  have hpriv2 : framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ⊢
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
    rw [hslots']
    exact framePrivateOwn_mono_env hpres13 hrel1.slots_wf
  have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
      (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) ⊢
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
      (irSpec.post (envGetList env1 argDbs) retVals ∗ R) := by
    rw [hrb_sp_eq]
    have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ R) =
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
      by sep_perm)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv2 (sepConj_mono_left R hpb))))
  rw [atomOff_add4]
  refine Reaches.conseq hpost_rw (fun _ => Entails.rfl) ?_
  exact hcont env3 _ rb' hrel' hwp3

private theorem liftFnInst_selfCall_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {inst : Instr} {symId : SymId} {argCount retCount : Nat} {isSret : Bool}
    {preserveDMask : BitVec 8} {vargCount vretCount : Nat}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .selfCall symId argCount retCount isSret preserveDMask vargCount vretCount } allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs { inst := inst, reloc := .selfCall symId argCount retCount isSret preserveDMask vargCount vretCount } sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .selfCall symId argCount retCount isSret preserveDMask vargCount vretCount } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨ha, hb, hnone, hdec, harg_le, hret_le, _, _, imm, rfl, hzero⟩ := checkFnMachInst_selfCall_spec hchk
  simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
  obtain ⟨⟨hSret, hsym_simd⟩, hsym_sig⟩ := hchkSym
  unfold liftFnInst at hlift; dsimp only at hlift
  by_cases hsp_full : (st.spOff != -(Int.ofNat lay.frameSize)) = true
  · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
  · have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
      have hf : (st.spOff != -(Int.ofNat lay.frameSize)) = false := Bool.eq_false_iff.mpr hsp_full
      simpa [bne_eq_false_iff_eq] using hf
    simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte] at hlift
    cases hargs : liftCallAllArgs lay isSret argCount vargCount st with
    | none => simp [hargs] at hlift
    | some pa =>
      rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind] at hlift
      have prA : FnPureRun pl lay callees rb0 st st1 rb (fun env' =>
          valsMatchCallArgsAll (sretSyms.contains symId) rb argCount vargCount
            (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
        (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
          (fun _ h => by rw [hSret]; exact h.2)
      exact liftFnInst_selfCall_core hctx hatom_align hcallees ha hb hnone hdec hzero
        harg_le hret_le hsym_sig hsym_simd hsp_eq_off prA hlift hrev hrel hwp hcont

private theorem liftFnInst_blr_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {flavor : AbiFlavor}
    {off : Nat} {rn : Reg} {argCount retCount : Nat} {preserveDMask : BitVec 8} {isSret : Bool}
    {vargCount vretCount : Nat}
    {st st2 st' : FnLiftState} {targetId : Nat} {argIds : List Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    (ha : off % 4 = 0) (hb : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn))
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize))
    (prTA : FnPureRun pl lay callees rb0 st st2 rb (fun env2 =>
      envGet env2 (toDeBruijn st2.nextId targetId) = .i64 (rb.readReg64 rn) ∧
      valsMatchCallArgsAll isSret rb argCount vargCount (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))))
    (hlift : finishCallOp st2
      (.callIndirect (toDeBruijn st2.nextId targetId) (argIds.map (toDeBruijn st2.nextId)) retCount isSret vargCount vretCount)
      retCount flavor preserveDMask vretCount = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let dbTarget := toDeBruijn st2.nextId targetId
  let dbArgs := argIds.map (toDeBruijn st2.nextId)
  let callOp : Op := .callIndirect dbTarget dbArgs retCount isSret vargCount vretCount
  obtain ⟨dPres, hrev3, hrev', _, _, hslots'⟩ := finishCallOp_meta hlift
  have hdeq : delta = (dPres ++ [callOp]) ++ prTA.delta :=
    List.append_cancel_right (hrev.symm.trans (by rw [hrev', prTA.revOps_eq]; simp [List.append_assoc, callOp, dbTarget, dbArgs]))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env2, hrel2, hpres02, ⟨htgt_val, hvm0⟩, hwp2⟩ :=
    fnPureRun_exec prTA prTA.revOps_eq hrel hwp
  rw [List.reverse_append, List.append_assoc] at hwp2
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append] at hwp2
  refine wpOps_step_reaches4 hwp2 fun P hwp2 => ?_
  obtain ⟨irSpec, R, hhasCall, hsret, hsimd, hpre_ir, hpost_ir⟩ := wpOpStep_callIndirect_unpack hwp2
  have htgt_as64 : (envGet env2 dbTarget).as64 = rb.readReg64 rn := by
    rw [htgt_val]
  rw [htgt_as64] at hhasCall
  have hvm : valsMatchCallArgsAll irSpec.isSret rb argCount vargCount (envGetList env2 dbArgs) := by
    rw [hsret]; exact hvm0
  have hcall_spec :
      ∃ abiSpec : AbiSpec,
        abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ lay.maxCalleeStack ∧
        AbiCallOk onExit (rb.readReg64 rn) ctx abiSpec flavor ∧
        (∀ rb' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
          irSpec.pre argVals ⊢ abiSpec.pre rb') ∧
        (∀ rb' rb'' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
          CalleeSavedPreservedFor flavor rb' rb'' →
          abiSpec.post rb' rb'' ⊢ irSpec.post argVals (readCallRetValsAll rb'' retCount vretCount)) := by
    rcases hsimd with ⟨rfl, rfl⟩ | ⟨hvarg, hvret⟩
    · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
        hcallAddr.apply_zero hhasCall harg_le hret_le
      exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
    · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost, _⟩ :=
        hcallAddr (rb.readReg64 rn) argCount retCount irSpec hhasCall harg_le hret_le
      rw [hvarg] at hpre hpost
      rw [hvret] at hpost
      exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
  obtain ⟨abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ := hcall_spec
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv2 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
      rw [prTA.slots_eq]; exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv2 hpre_all)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_blr_frameX30 hx30 hctx ha hb hnone hatom_align hdec rfl
    hsp_align hneed hok (fun rb' hcs => ?_)
  let retVals := readCallRetValsAll rb' retCount vretCount
  obtain ⟨env3, hrel', hpres23, hwp3⟩ :=
    finishCallOp_afterCall hret_le hrel2 hcs hlift hrev3
      (hpost_ir retVals (readCallRetValsAll_retValsValid hret_le))
  have hpriv3 : framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ⊢
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) := by
    rw [hslots']
    exact framePrivateOwn_mono_env hpres23 hrel2.slots_wf
  have hpost_rw : ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
      (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) ⊢
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots (pl.atomAddr atom.id) ∗
      (irSpec.post (envGetList env2 dbArgs) retVals ∗ R) := by
    rw [hrb_sp_eq]
    have hpb := hpost_bridge rb rb' _ hvm hcs
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        abiSpec.post rb rb' ∗ (framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ R) =
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) ∗ (abiSpec.post rb rb' ∗ R)
      by sep_perm)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv3 (sepConj_mono_left R hpb))))
  rw [atomOff_add4]
  refine Reaches.conseq hpost_rw (fun _ => Entails.rfl) ?_
  exact hcont env3 _ rb' hrel' hwp3

private theorem liftFnInst_blr_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {flavor : AbiFlavor}
    {off : Nat} {inst : Instr} {argCount retCount : Nat} {preserveDMask : BitVec 8} {isSret : Bool}
    {vargCount vretCount : Nat}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off { inst := inst, reloc := .blr argCount retCount preserveDMask isSret vargCount vretCount } allowGot = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .blr argCount retCount preserveDMask isSret vargCount vretCount } flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  obtain ⟨ha, hb, hnone, hdec, harg_le, hret_le, _, _⟩ := checkFnMachInst_blr_spec hchk
  unfold liftFnInst at hlift; dsimp only at hlift
  cases inst with
  | blr rn =>
    dsimp only at hlift
    split at hlift
    · cases hlift
    · split at hlift
      · cases hlift
      · rename_i hsp_not
        have hsp_eq_off : st.spOff = -(Int.ofNat lay.frameSize) := by
          have hf : (st.spOff != -(Int.ofNat lay.frameSize)) = false := Bool.eq_false_iff.mpr hsp_not
          simpa [bne_eq_false_iff_eq] using hf
        split at hlift
        · cases hlift
        · cases htr : st.readReg64 lay rn with
          | none => simp [htr] at hlift
          | some pt =>
            rcases pt with ⟨targetId, st1⟩; simp only [htr, bind, Option.bind] at hlift
            have prT := fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid htr
            cases hargs : liftCallAllArgs lay isSret argCount vargCount st1 with
            | none => simp [hargs] at hlift
            | some pa =>
              rcases pa with ⟨argIds, st2⟩; simp only [hargs] at hlift
              have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
              have prTA : FnPureRun pl lay callees rb0 st st2 rb (fun env2 =>
                  envGet env2 (toDeBruijn st2.nextId targetId) = .i64 (rb.readReg64 rn) ∧
                  valsMatchCallArgsAll isSret rb argCount vargCount (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))) :=
                (prT.bind prA).map (fun _ ⟨⟨_, ⟨htid_lt, htid_val⟩, hpres12⟩, hargs_ok⟩ =>
                  ⟨(hpres12 targetId htid_lt).trans htid_val, hargs_ok.2⟩)
              exact liftFnInst_blr_core hctx hatom_align hcallAddr ha hb hnone hdec
                harg_le hret_le hsp_eq_off prTA hlift hrev hrel hwp hcont
  | _ => cases hlift

/-! ## 2. Master Single-Instruction Dispatcher -/

/-- Live-site-gated, call-site-SP-aware master single-instruction soundness theorem for `liftFnInst`. -/
theorem liftFnInst_sound_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {off : Nat} {mi : FnMachInst}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t :=
      by intro _ h; cases h)
    (hlive : mi.reloc.isCall26 = true → liveOff off) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  let F : SepProp := StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
    framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)
  have hpreF : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P = ctx ∗ regsOwn rb ∗ F ∗ P := by
    dsimp only [F]; sep_perm
  rcases mi with ⟨inst, reloc⟩
  cases reloc with
  | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ | selfTailCall _ _ _ _ | tailBr _ _ | jumpTable _ => simp [liftFnInst] at hlift
  | adrAnchor anchorOff =>
    exact liftFnInst_adrAnchor_sound hctx hatom_align hchk hlift hrev hrel hwp hcont
  | adrpAdd symId target addend rd =>
    exact liftFnInst_adrpAdd_sound hctx hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | adrpPage symId target addend rd =>
    exact liftFnInst_adrpPage_sound hctx hatom_align hchk hlift hrev hrel hwp hcont
  | addLo12 symId target addend rd rn =>
    exact liftFnInst_addLo12_sound hctx hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | gotPair symId target rd =>
    exact liftFnInst_gotPair_sound hctx (hgot target rfl) hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | adrGotPage symId target rd =>
    exact liftFnInst_adrGotPage_sound hctx hatom_align hchk hlift hrev hrel hwp hcont
  | ld64GotLo12 symId target rt rn =>
    exact liftFnInst_ld64GotLo12_sound hctx (hgot target rfl) hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | ldstLo12 symId target addend kind =>
    exact liftFnInst_ldstLo12_sound hvalid hctx hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | call26 symId target argCount retCount preserveDMask addend vargCount vretCount =>
    exact liftFnInst_call26_sound hvalid hctx hatom_align hcallees (hlive rfl) hchk hchkSym hlift hrev hrel hwp hcont
  | call26Sret symId target argCount retCount preserveDMask addend vargCount vretCount =>
    exact liftFnInst_call26Sret_sound hvalid hctx hatom_align hcallees (hlive rfl) hchk hchkSym hlift hrev hrel hwp hcont
  | selfCall symId argCount retCount isSret preserveDMask vargCount vretCount =>
    exact liftFnInst_selfCall_sound hvalid hctx hatom_align hcallees hchk hchkSym hlift hrev hrel hwp hcont
  | stackProbeLoop limReg stepPages strBeforeCmp =>
    exact liftFnInst_stackProbeLoop_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
  | blr argCount retCount preserveDMask isSret vargCount vretCount =>
    exact liftFnInst_blr_sound hvalid hctx hatom_align hcallAddr hchk hlift hrev hrel hwp hcont
  | none =>
    have hwrapAlu :
        (∀ env' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
          st'.slots = st.slots →
          (∀ id, id < st.nextId →
            envGet env' (toDeBruijn st'.nextId id) = envGet env (toDeBruijn st.nextId id)) →
          wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
            (ctx ∗ regsOwn rb' ∗ F ∗ P) post) := by
      intro env' rb' hrel' hsl' hpres' hwp'
      have hpriv : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) := by
        rw [hsl']; exact framePrivateOwn_mono_env hpres' hrel.slots_wf
      have hent : ctx ∗ regsOwn rb' ∗ F ∗ P ⊢
          ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P := by
        dsimp only [F]
        refine Entails.trans (Entails.of_eq (by sep_perm)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hpriv)))
      exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env' P rb' hrel' hwp')
    cases inst with
    | nop | prfm _ _ | prfmLit _ _ | barrier _ _ | hint _ =>
      obtain ⟨ha, hb, hnone, hdec⟩ := checkFnMachInst_none_spec hchk
      simp only [liftFnInst, Option.some.injEq] at hlift; subst hlift
      have hd : delta = [] := List.append_cancel_right (hrev.symm.trans rfl)
      subst hd
      exact step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
        (by dsimp only [evalPureInstr?]; rw [atomOff_add4]; rfl) (hcont env P rb hrel hwp)
    | moveWide _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_moveWide_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | addSubImm _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_addSubImm_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | addSubShift _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_addSubShift_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | addSubExt _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_addSubExt_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | addSubCarry _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_addSubCarry_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | logicalImm _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_logicalImm_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | logicalShift _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_logicalShift_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | condSelect _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_condSelect_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | condCompareReg _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_condCompareReg_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | condCompareImm _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_condCompareImm_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | ldr rw mw signed rt addr =>
      have hnoSA : ∀ {rw' mw' signed'}
          (hn64 : ¬(rw' = .W64 ∧ mw' = .X64 ∧ signed' = false))
          (hn32 : ¬(rw' = .W32 ∧ mw' = .W32 ∧ signed' = false))
          (h : liftFnInst lay st { inst := .ldr rw' mw' signed' rt addr, reloc := .none } flavor [] = some st'),
          liftFnLdrGen lay st rw' mw' signed' rt addr = some st' := by
        intro rw' mw' signed' hn64 hn32 h
        unfold liftFnInst at h; dsimp only at h
        cases rw' <;> cases mw' <;> cases signed'
        all_goals first
          | exact absurd ⟨rfl, rfl, rfl⟩ hn64
          | exact absurd ⟨rfl, rfl, rfl⟩ hn32
          | (cases addr with
             | Offset rn imm | UnscaledOffset rn imm =>
               dsimp only at h
               split at h
               · simp at h
               · exact h
             | PostIndex base _ => cases base <;> exact h
             | _ => exact h)
      cases rw with
      | W32 =>
        cases mw with
        | B8 | H16 | X64 =>
          exact liftFnLdrGen_sound hvalid hctx hatom_align hchk
            (hnoSA (by rintro ⟨⟨⟩, _, _⟩) (by rintro ⟨_, ⟨⟩, _⟩) hlift) hrev hrel hwp hcont
        | W32 =>
          cases signed with
          | true =>
            exact liftFnLdrGen_sound hvalid hctx hatom_align hchk
              (hnoSA (by rintro ⟨⟨⟩, _, _⟩) (by rintro ⟨_, _, ⟨⟩⟩) hlift) hrev hrel hwp hcont
          | false =>
            unfold liftFnInst at hlift; dsimp only at hlift
            cases addr with
            | Offset rn imm | UnscaledOffset rn imm =>
              dsimp only at hlift
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | none =>
                rw [hres] at hlift; dsimp only at hlift
                cases hsa : resolveDirectStackArg lay rn st imm 4 with
                | some p => rcases p with ⟨_, _⟩; simp [hsa] at hlift
                | none => rw [hsa] at hlift; exact liftFnLdrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
              | some slotId =>
                simp only [hres] at hlift
                cases hsl : (st.slots[slotId]?).join with
                | none => simp [hsl] at hlift
                | some sv =>
                  simp only [hsl] at hlift
                  cases sv with
                  | ssa id ty =>
                    cases ty with
                    | i32 =>
                      exact liftFnInst_private_ldr32_sound hvalid hctx hatom_align rfl hchk hres hsl hlift hrev hrel hwp hcont
                    | i64 | v128 | flags => simp at hlift
                  | entrySp _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at hlift
            | _ => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | W64 =>
        cases mw with
        | B8 | H16 | W32 =>
          exact liftFnLdrGen_sound hvalid hctx hatom_align hchk
            (hnoSA (by rintro ⟨_, ⟨⟩, _⟩) (by rintro ⟨⟨⟩, _, _⟩) hlift) hrev hrel hwp hcont
        | X64 =>
          cases signed with
          | true =>
            exact liftFnLdrGen_sound hvalid hctx hatom_align hchk
              (hnoSA (by rintro ⟨_, _, ⟨⟩⟩) (by rintro ⟨⟨⟩, _, _⟩) hlift) hrev hrel hwp hcont
          | false =>
            unfold liftFnInst at hlift; dsimp only at hlift
            cases addr with
            | Offset rn imm | UnscaledOffset rn imm =>
              dsimp only at hlift
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | none =>
                rw [hres] at hlift; dsimp only at hlift
                cases hsa : resolveDirectStackArg lay rn st imm 8 with
                | some p => rcases p with ⟨_, _⟩; simp [hsa] at hlift
                | none => rw [hsa] at hlift; exact liftFnLdrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
              | some slotId =>
                simp only [hres, bind, Option.bind] at hlift
                cases hsl : readPrivateSlot64 st slotId with
                | none => simp [hsl] at hlift
                | some sv =>
                  simp only [hsl] at hlift
                  obtain ⟨hsl', hnon32⟩ := readPrivateSlot64_spec hsl
                  exact liftFnInst_private_ldr_sound hvalid hctx hatom_align rfl hchk hres hsl' hnon32 hlift hrev hrel hwp hcont
            | PostIndex rn imm =>
              cases rn with
              | gpr _ | xzr => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
              | sp =>
                dsimp only at hlift
                cases hres : resolveDirectPrivateSlot lay .sp st 0#64 8 with
                | none => simp [hres] at hlift
                | some slotId =>
                  simp only [hres, bind, Option.bind] at hlift
                  cases hsl : readPrivateSlot64 st slotId with
                  | none => simp [hsl] at hlift
                  | some sv =>
                    simp only [hsl] at hlift
                    obtain ⟨hsl', hnon32⟩ := readPrivateSlot64_spec hsl
                    let newOff : Int := st.spOff + imm.toInt
                    by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                        decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
                    · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                      exact liftFnInst_private_ldr_postSp_sound hvalid hctx hatom_align hchk hres hsl' hnon32
                        hcond.1.1 hcond.1.2 hcond.2 hlift hrev hrel hwp hcont
                    · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift
                      cases hlift
            | _ => exact liftFnLdrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | str mw rt addr =>
      unfold liftFnInst at hlift; dsimp only at hlift
      cases mw with
      | B8 | H16 => exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | W32 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only at hlift
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | none => rw [hres] at hlift; exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | some slotId =>
            simp only [hres, bind, Option.bind] at hlift
            cases hr : st.readReg32 rt with
            | none => simp [hr] at hlift
            | some p =>
              rcases p with ⟨id, st1⟩; simp only [hr] at hlift
              exact liftFnInst_private_str32_sound hvalid hctx hatom_align rfl hchk hres hr hlift hrev hrel hwp hcont
        | _ => exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | X64 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only at hlift
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | none => rw [hres] at hlift; exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | some slotId =>
            simp only [hres, bind, Option.bind] at hlift
            cases hsym : readRegSymForSlot64 st rt with
            | none => simp [hsym] at hlift
            | some p =>
              rcases p with ⟨sv, st1⟩; simp only [hsym] at hlift
              exact liftFnInst_private_str_sound hvalid hctx hatom_align rfl hchk hres hsym hlift hrev hrel hwp hcont
        | PreIndex rn imm =>
          cases rn with
          | gpr _ | xzr => exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | sp =>
            dsimp only at hlift
            let newOff : Int := st.spOff + imm.toInt
            by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
            · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
              cases hres : resolveDirectPrivateSlot lay .sp { st with spOff := newOff } 0#64 8 with
              | none =>
                simp only [newOff, hres, bind, Option.bind] at hlift
                cases hmat : materializeEntrySp lay st (st.spOff + imm.toInt) with
                | none => simp [hmat] at hlift
                | some p1 =>
                  rcases p1 with ⟨addrId, st1⟩; simp only [hmat] at hlift
                  cases hval : st1.readReg64 lay rt with
                  | none => simp [hval] at hlift
                  | some p2 =>
                    rcases p2 with ⟨valId, st2⟩; simp only [hval, Option.some.injEq] at hlift; subst hlift
                    have haddr_ev : evalAddrModePure rb (.PreIndex .sp imm) =
                        (rb0.sp + BitVec.ofInt 64 (st.spOff + imm.toInt), some (.sp, rb.sp + imm)) := by
                      dsimp only [evalAddrModePure, MachineRegs.readReg64]
                      rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                    exact liftFnInst_alloca_str_spWb_sound hvalid hctx hatom_align hchk haddr_ev
                      hcond.1.1 hcond.1.2 hcond.2 hmat hval hrev hrel hwp hcont
              | some slotId =>
                simp only [newOff, hres, bind, Option.bind] at hlift
                cases hsym : readRegSymForSlot64 st rt with
                | none => simp [hsym] at hlift
                | some p =>
                  rcases p with ⟨sv, st1⟩; simp only [hsym] at hlift
                  exact liftFnInst_private_str_preSp_sound hvalid hctx hatom_align hchk
                    hcond.1.1 hcond.1.2 hcond.2 hres hsym hlift hrev hrel hwp hcont
            · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift
              cases hlift
        | PostIndex rn imm =>
          cases rn with
          | gpr _ | xzr => exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | sp =>
            dsimp only at hlift
            let newOff : Int := st.spOff + imm.toInt
            by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
            · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
              cases hres : resolveDirectPrivateSlot lay .sp st 0#64 8 with
              | none =>
                simp only [hres, bind, Option.bind] at hlift
                cases hmat : materializeEntrySp lay st st.spOff with
                | none => simp [hmat] at hlift
                | some p1 =>
                  rcases p1 with ⟨addrId, st1⟩; simp only [hmat] at hlift
                  cases hval : st1.readReg64 lay rt with
                  | none => simp [hval] at hlift
                  | some p2 =>
                    rcases p2 with ⟨valId, st2⟩; simp only [hval, Option.some.injEq] at hlift; subst hlift
                    have haddr_ev : evalAddrModePure rb (.PostIndex .sp imm) =
                        (rb0.sp + BitVec.ofInt 64 st.spOff, some (.sp, rb.sp + imm)) := by
                      dsimp only [evalAddrModePure, MachineRegs.readReg64]
                      rw [hrel.sp_eq]
                    exact liftFnInst_alloca_str_spWb_sound hvalid hctx hatom_align hchk haddr_ev
                      hcond.1.1 hcond.1.2 hcond.2 hmat hval hrev hrel hwp hcont
              | some slotId =>
                simp only [hres, bind, Option.bind] at hlift
                cases hsym : readRegSymForSlot64 st rt with
                | none => simp [hsym] at hlift
                | some p =>
                  rcases p with ⟨sv, st1⟩; simp only [hsym] at hlift
                  exact liftFnInst_private_str_postSp_sound hvalid hctx hatom_align hchk
                    hcond.1.1 hcond.1.2 hcond.2 hres hsym hlift hrev hrel hwp hcont
            · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift
              cases hlift
        | _ => exact liftFnStrGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | stp _ _ _ _ =>
      exact liftFnInst_stp_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | ldp _ _ _ _ _ =>
      exact liftFnInst_ldp_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | dataProc1 _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_dataProc1_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | dataProc2 _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_dataProc2_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | dataProc3 _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_dataProc3_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | bitfield _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_bitfield_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | extr _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_extr_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | ldrSimd _ _ _ =>
      exact liftFnInst_ldrSimd_private_or_gen hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
        (fun hgen => liftFnInst_ldrSimd_sound hvalid hctx hatom_align hchk hgen hrev hrel hwp hcont)
    | strSimd _ _ _ =>
      exact liftFnInst_strSimd_private_or_gen hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
        (fun hgen => liftFnStrSimdGen_sound hvalid hctx hatom_align hchk hgen hrev hrel hwp hcont)
    | ldpSimd _ _ _ _ =>
      exact liftFnInst_ldpSimd_private_or_gen hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
        (fun hgen => liftFnLdpSimdGen_sound hvalid hctx hatom_align hchk hgen hrev hrel hwp hcont)
    | stpSimd _ _ _ _ =>
      exact liftFnInst_stpSimd_private_or_gen hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
        (fun hgen => liftFnStpSimdGen_sound hvalid hctx hatom_align hchk hgen hrev hrel hwp hcont)
    | fmovGprVec _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_fmovGprVec_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdImmShift _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdImmShift_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdInsDup _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdInsDup_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdThreeSame _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdThreeSame_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdTwoRegMisc _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdTwoRegMisc_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdAcrossLanes _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdAcrossLanes_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdPermute _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdPermute_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdExt _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdExt_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdTbl _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdTbl_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdThreeDiff _ _ _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdThreeDiff_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdDupScalar _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdDupScalar_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdAddpScalar _ _ =>
      rw [hpreF]; exact liftFnInst_simdAddpScalar_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdShlScalar _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdShlScalar_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | simdPmull _ _ _ _ _ =>
      rw [hpreF]; exact liftFnInst_simdPmull_sound hctx hatom_align hchk hlift hrev hrel hwp hwrapAlu
    | st1SinglePost _ _ _ _ _ _ _ =>
      exact liftFnInst_st1SinglePost_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLdSt1Single _ _ _ _ _ _ _ _ _ =>
      exact liftFnInst_simdLdSt1Single_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLdStSingle _ _ _ _ _ _ _ _ _ _ =>
      exact liftFnInst_simdLdStSingle_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLdSt1Multi _ _ _ _ _ _ _ _ =>
      exact liftFnInst_simdLdSt1Multi_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLdStMulti _ _ _ _ _ _ _ _ =>
      exact liftFnInst_simdLdStMulti_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLd1r _ _ _ _ _ _ =>
      exact liftFnInst_simdLd1r_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | simdLd4r _ _ _ _ _ _ =>
      exact liftFnInst_simdLd4r_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | ldarStlr w isLoad rn rt =>
      cases isLoad with
      | true =>
        exact liftFnLoadAtomic_sound hvalid hctx hatom_align hchk rfl rfl
          (fun bs => by dsimp only [evalMemReadFinish?]; rw [atomOff_add4]; cases w <;> rfl)
          hlift hrev hrel hwp hcont
      | false =>
        exact liftFnStoreAtomic_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | ldxr w acq rn rt =>
      exact liftFnLoadAtomic_sound hvalid hctx hatom_align hchk rfl rfl
        (fun bs => by dsimp only [evalMemReadFinish?]; rw [atomOff_add4]; cases w <;> rfl)
        hlift hrev hrel hwp hcont
    | ldapr w rn rt =>
      exact liftFnLoadAtomic_sound hvalid hctx hatom_align hchk rfl rfl
        (fun bs => by dsimp only [evalMemReadFinish?]; rw [atomOff_add4]; cases w <;> rfl)
        hlift hrev hrel hwp hcont
    | atomicRmw _ _ _ _ _ _ _ =>
      exact liftFnAtomicRmw_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | cas _ _ _ _ _ _ =>
      exact liftFnCas_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | stxr _ _ _ _ _ =>
      exact liftFnStxr_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | _ => simp [liftFnInst] at hlift

/-- Call-site-SP-aware master single-instruction soundness theorem for `liftFnInst`. -/
theorem liftFnInst_sound_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {mi : FnMachInst}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t :=
      by intro _ h; cases h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnInst_sound_sp_on hvalid hctx hatom_align (hcallees.toOn (fun _ => True)) hchk hchkSym
    hlift hrev hrel hwp hcont hcallAddr hgot (fun _ => trivial)

/-- Master single-instruction soundness theorem for `liftFnInst`. -/
theorem liftFnInst_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {off : Nat} {mi : FnMachInst}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) symSigs callees sretSyms flavor symSimdSigs)
    {allowGot : Bool}
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t :=
      by intro _ h; cases h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnInst_sound_sp hvalid hctx hatom_align (hcallees.toSp _ _) hchk hchkSym hlift hrev hrel hwp
    hcont hcallAddr hgot

/-! ## 3. Stack-Argument-Aware Single-Instruction Dispatcher (`liftFnInst_stack_sound_sp`) -/

private theorem wpOpStep_suffix {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOpStep callees allocaBase op env P k) :
    wpOpStep callees allocaBase op env P (fun env' P' => (∃ pref : List Val, env' = pref ++ env) ∧ k env' P') := by
  cases op with
  | pure _ _ => exact ⟨⟨[_], rfl⟩, h⟩
  | undef64 => exact fun v => ⟨⟨[.i64 v], rfl⟩, h v⟩
  | load _ _ _ _ =>
    rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
    exact ⟨dq, bs, R, hlen, hent, ⟨[_], rfl⟩, hk⟩
  | loadPair64 _ =>
    rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
    exact ⟨dq, bs1, bs2, R, h1, h2, hent, ⟨[_, _], rfl⟩, hk⟩
  | loadD _ =>
    rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
    exact ⟨dq, bs, R, hlen, hent, ⟨[_], rfl⟩, hk⟩
  | loadQ _ =>
    rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
    exact ⟨dq, bs, R, hlen, hent, ⟨[_], rfl⟩, hk⟩
  | loadPairQ _ =>
    rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
    exact ⟨dq, bs1, bs2, R, h1, h2, hent, ⟨[_, _], rfl⟩, hk⟩
  | loadVecN _ _ _ =>
    rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
    exact ⟨dq, bs, R, hlen, hent, ⟨_, rfl⟩, hk⟩
  | store _ _ _ | storePair64 _ _ _ | storeD _ _ | storeQ _ _ | storePairQ _ _ _ | storeVecN _ _ _ =>
    rcases h with ⟨R, hpre, hk⟩
    exact ⟨R, hpre, ⟨[], rfl⟩, hk⟩
  | loadAtomic _ _ _ =>
    rcases h with ⟨hal, dq, bs, R, hlen, hent, hk⟩
    exact ⟨hal, dq, bs, R, hlen, hent, ⟨[_], rfl⟩, hk⟩
  | storeAtomic _ _ _ =>
    rcases h with ⟨hal, R, hpre, hk⟩
    exact ⟨hal, R, hpre, ⟨[], rfl⟩, hk⟩
  | atomicRmw _ _ _ _ _ | cas _ _ _ _ _ =>
    rcases h with ⟨hal, oldBs, R, hlen, hent, hk⟩
    exact ⟨hal, oldBs, R, hlen, hent, ⟨[_], rfl⟩, hk⟩
  | stxr _ _ _ =>
    rcases h with ⟨hal, fuel, oldBs, R, hlen, hent, hk0, hk1⟩
    exact ⟨hal, fuel, oldBs, R, hlen, hent, ⟨⟨[.i32 0#32], rfl⟩, hk0⟩,
      fun hpos => ⟨⟨[.i32 1#32], rfl⟩, hk1 hpos⟩⟩
  | call _ _ _ vrc =>
    cases vrc with
    | zero =>
      rcases h with ⟨spec, R, hcall, hpre, hk⟩
      exact ⟨spec, R, hcall, hpre, fun rv hlen hi64 => ⟨⟨rv.reverse, rfl⟩, hk rv hlen hi64⟩⟩
    | succ _ =>
      rcases h with ⟨spec, R, hcall, hpre, hk⟩
      exact ⟨spec, R, hcall, hpre, fun rv hv => ⟨⟨rv.reverse, rfl⟩, hk rv hv⟩⟩
  | callIndirect _ _ _ _ vac vrc =>
    cases vac with
    | zero =>
      cases vrc with
      | zero =>
        rcases h with ⟨spec, R, hcall, hsret, hpre, hk⟩
        exact ⟨spec, R, hcall, hsret, hpre, fun rv hlen hi64 => ⟨⟨rv.reverse, rfl⟩, hk rv hlen hi64⟩⟩
      | succ _ =>
        rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hk⟩
        exact ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, fun rv hv => ⟨⟨rv.reverse, rfl⟩, hk rv hv⟩⟩
    | succ _ =>
      rcases h with ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, hk⟩
      exact ⟨spec, R, hcall, hsret, hvarg, hvret, hpre, fun rv hv => ⟨⟨rv.reverse, rfl⟩, hk rv hv⟩⟩

private theorem wpOps_suffix {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P : SepProp} {k : List Val → SepProp → Prop}
    (h : wpOps callees allocaBase ops env P k) :
    wpOps callees allocaBase ops env P
      (fun env' P' => (∃ pref : List Val, env' = pref ++ env) ∧ k env' P') := by
  induction h with
  | nil hk => exact .nil ⟨⟨[], rfl⟩, hk⟩
  | step hs _ ih =>
    refine .step (wpOpStep_suffix hs) ?_
    rintro env1 P1 ⟨⟨p1, heq1⟩, hK⟩
    exact wpOps_mono (fun env2 P2 ⟨⟨p2, heq2⟩, hk⟩ =>
      ⟨⟨p2 ++ p1, by rw [heq2, heq1, List.append_assoc]⟩, hk⟩) (ih env1 P1 hK)
  | conseq hPQ _ ih => exact .conseq hPQ ih
  | bupd _ ih => exact .bupd ih
  | pure_left _ ih => exact .pure_left fun hφ => ih hφ
  | exists_left _ ih => exact .exists_left fun x => ih x
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len fun bs hbs => ih bs hbs

private theorem liftFnInst_frameStackArgs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t)
    (hlive : mi.reloc.isCall26 = true → liveOff off)
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift0 : liftFnInst lay st mi flavor [] = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  let F := stackArgsOwn rb0.sp dq stackVals
  let k0 : List Val → SepProp → Prop := fun env' PF =>
    ∃ P', (PF ⊢ F ∗ P') ∧ (∃ pref : List Val, env' = pref ++ env) ∧
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k
  have hwp_split := wpOps_suffix (wpOps_append_mp hwp)
  have hwp_framed : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ []) env (F ∗ P) k0 := by
    rw [List.append_nil]
    refine wpOps.conseq (Entails.of_eq (sepConj_comm F P)) (wpOps_frame (k := k0) ?_)
    exact wpOps_mono (fun env' P' ⟨hsuf, htail⟩ => ⟨P', Entails.of_eq (sepConj_comm P' F), hsuf, htail⟩) hwp_split
  refine liftFnInst_sound_sp_on hvalid hctx hatom_align hcallees hchk hchkSym hlift0 hrev hrel hwp_framed ?_ hcallAddr hgot hlive
  intro env' PF rb' hrel' hnil
  refine wpOps_nil_reaches4 hnil fun Q ⟨P', hQF, hsuf, htail⟩ => ?_
  have hsa' : StackArgsRel lay stackVals stackArgs st'.nextId env' :=
    hsa.preserve hrel.len_eq hrel'.len_eq hsuf
  have hent : ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ Q ⊢
      ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗ F ∗ P' :=
    sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hQF)))
  exact Reaches.conseq hent (fun _ => Entails.rfl) (hcont env' P' rb' hrel' hsa' htail)

/-- Live-site-gated master single-instruction soundness theorem for `liftFnInst` with incoming caller stack arguments and SP-aware/GOT callees. -/
theorem liftFnInst_stack_sound_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {liveOff : Nat → Prop} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees liveOff sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t :=
      by intro _ h; cases h)
    (hlive : mi.reloc.isCall26 = true → liveOff off) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  have hfallback : liftFnInst lay st mi flavor stackArgs = liftFnInst lay st mi flavor [] →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P) post := fun heq =>
    liftFnInst_frameStackArgs hvalid hctx hatom_align hcallees hcallAddr hgot hlive hchk hchkSym
      (heq ▸ hlift) hrev hrel hsa hwp hcont
  rcases mi with ⟨inst, reloc⟩
  cases reloc with
  | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ | selfTailCall _ _ _ _ | tailBr _ _ | jumpTable _
  | adrAnchor _ | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
  | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
  | ldstLo12 _ _ _ _ | call26 _ _ _ _ _ _ _ _ | call26Sret _ _ _ _ _ _ _ _
  | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ | blr _ _ _ _ _ _ => exact hfallback rfl
  | none =>
    have hchk0 : checkFnMachInst atom off { inst := inst, reloc := .none } = true := hchk
    cases inst with
    | ldr rw mw signed rt addr =>
      have hldr_sa : ∀ (rn : Reg) (imm : BitVec 64),
          evalAddrModePure rb addr = (rb.readReg64 rn + imm, none) →
          (match resolveDirectStackArg lay rn st imm mw.bytes with
           | some (slotIdx, byteOff) => do
               let id ← (stackArgs[slotIdx]?).join
               liftReadStackArgScalar st rw mw signed rt id byteOff
           | none => liftFnLdrGen lay st rw mw signed rt addr) = some st' →
          (resolveDirectStackArg lay rn st imm mw.bytes = none →
            liftFnInst lay st { inst := .ldr rw mw signed rt addr, reloc := .none } flavor stackArgs =
              liftFnInst lay st { inst := .ldr rw mw signed rt addr, reloc := .none } flavor []) →
          Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
            (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
              framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
              stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
        intro rn imm haddr_eq hl1 heq_none
        cases hsarg : resolveDirectStackArg lay rn st imm mw.bytes with
        | none => exact hfallback (heq_none hsarg)
        | some p =>
          rcases p with ⟨slotIdx, byteOff⟩
          simp only [hsarg, bind, Option.bind] at hl1
          cases hid : (stackArgs[slotIdx]?).join with
          | none => simp [hid] at hl1
          | some id =>
            simp only [hid] at hl1
            exact liftFnInst_stackArg_ldr_sound hctx hatom_align haddr_eq hchk0 hsarg hid hl1 hrev hrel hsa hwp hcont
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm =>
        cases rw with
        | W64 =>
          cases mw with
          | X64 =>
            cases signed with
            | false =>
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | some _ => exact hfallback (by simp [liftFnInst, hres])
              | none =>
                have hl1 := hlift; unfold liftFnInst at hl1; simp only [hres] at hl1
                exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hres, hn])
            | true =>
              have hl1 := hlift; unfold liftFnInst at hl1
              exact hldr_sa rn imm rfl hl1 (fun hn => by simp [MemWidth.bytes] at hn; simp [liftFnInst, hn])
          | W32 | H16 | B8 =>
            have hl1 := hlift; unfold liftFnInst at hl1
            exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
        | W32 =>
          cases mw with
          | W32 =>
            cases signed with
            | false =>
              cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
              | some _ => exact hfallback (by simp [liftFnInst, hres])
              | none =>
                have hl1 := hlift; unfold liftFnInst at hl1; simp only [hres] at hl1
                exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hres, hn])
            | true =>
              have hl1 := hlift; unfold liftFnInst at hl1
              exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
          | X64 | H16 | B8 =>
            have hl1 := hlift; unfold liftFnInst at hl1
            exact hldr_sa rn imm rfl hl1 (fun hn => by simp [liftFnInst, hn])
      | PostIndex base _ =>
        exact hfallback (by cases base <;> cases rw <;> cases mw <;> cases signed <;> rfl)
      | _ =>
        exact hfallback (by cases rw <;> cases mw <;> cases signed <;> rfl)
    | ldp w signed rt1 rt2 addr =>
      cases addr with
      | Offset rn imm =>
        by_cases heq : (rt1 == rt2) = true
        · cases w <;> cases signed <;> simp [liftFnInst, heq] at hlift
        · have heqf : (rt1 == rt2) = false := Bool.eq_false_iff.mpr heq
          cases w with
          | W64 =>
            cases signed with
            | false =>
              cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
              | some _ => exact hfallback (by simp [liftFnInst, heqf, hpair])
              | none =>
                cases hsap : resolveDirectStackArgPair lay rn st imm with
                | none => exact hfallback (by simp [liftFnInst, heqf, hpair, hsap])
                | some p =>
                  rcases p with ⟨s1, s2⟩
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hpair, hsap, bind, Option.bind] at hl1
                  cases hid1 : (stackArgs[s1]?).join with
                  | none => simp [hid1] at hl1
                  | some id1 =>
                    simp only [hid1] at hl1
                    cases hid2 : (stackArgs[s2]?).join with
                    | none => simp [hid2] at hl1
                    | some id2 =>
                      simp only [hid2] at hl1
                      cases hw1 : st.writeGpr rt1 (.ssa id1 .i64) with
                      | none => simp [hw1] at hl1
                      | some st1 =>
                        simp only [hw1] at hl1
                        exact liftFnInst_stackArg_ldp64_sound hctx hatom_align hchk0 hsap hid1 hid2 hw1 hl1 hrev hrel hsa hwp hcont
            | true =>
              cases hsarg : resolveDirectStackArg lay rn st imm 8 with
              | none => exact hfallback (by simp [liftFnInst, heqf, hsarg])
              | some p =>
                rcases p with ⟨slotIdx, byteOff⟩
                cases byteOff with
                | succ _ => exact hfallback (by simp [liftFnInst, heqf, hsarg])
                | zero =>
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hsarg, bind, Option.bind] at hl1
                  cases hid : (stackArgs[slotIdx]?).join with
                  | none => simp [hid] at hl1
                  | some id =>
                    simp only [hid] at hl1
                    exact liftFnInst_stackArg_ldpsw_sound hctx hatom_align hchk0 hsarg hid hl1 hrev hrel hsa hwp hcont
          | W32 =>
            cases signed with
            | true => simp [liftFnInst] at hlift
            | false =>
              cases hsarg : resolveDirectStackArg lay rn st imm 8 with
              | none => exact hfallback (by simp [liftFnInst, heqf, hsarg])
              | some p =>
                rcases p with ⟨slotIdx, byteOff⟩
                cases byteOff with
                | succ _ => exact hfallback (by simp [liftFnInst, heqf, hsarg])
                | zero =>
                  have hl1 := hlift; unfold liftFnInst at hl1
                  simp only [heqf, Bool.false_eq_true, ↓reduceIte, hsarg, bind, Option.bind] at hl1
                  cases hid : (stackArgs[slotIdx]?).join with
                  | none => simp [hid] at hl1
                  | some id =>
                    simp only [hid] at hl1
                    exact liftFnInst_stackArg_ldp32_sound hctx hatom_align hchk0 hsarg hid hl1 hrev hrel hsa hwp hcont
      | PostIndex base _ =>
        exact hfallback (by cases base <;> cases w <;> cases signed <;> rfl)
      | _ =>
        exact hfallback (by cases w <;> cases signed <;> rfl)
    | ldrSimd sz vt addr =>
      cases sz with
      | B8 | H16 | S32 => exact hfallback rfl
      | D64 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | some _ => exact hfallback (by simp [liftFnInst, hres])
          | none =>
            cases hsarg : resolveDirectStackArg lay rn st imm 8 with
            | none => exact hfallback (by simp [liftFnInst, hres, hsarg])
            | some p =>
              rcases p with ⟨slotIdx, byteOff⟩
              cases byteOff with
              | succ _ => exact hfallback (by simp [liftFnInst, hres, hsarg])
              | zero =>
                have hl1 := hlift; unfold liftFnInst at hl1
                simp only [hres, hsarg, bind, Option.bind] at hl1
                cases hid : (stackArgs[slotIdx]?).join with
                | none => simp [hid] at hl1
                | some id =>
                  simp only [hid] at hl1
                  exact liftFnInst_stackArg_ldrSimdD_sound hctx hatom_align rfl hchk0 hsarg hid hl1 hrev hrel hsa hwp hcont
        | PostIndex base _ => exact hfallback (by cases base <;> rfl)
        | _ => exact hfallback rfl
      | Q128 =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          cases hsap : resolveDirectStackArgPair lay rn st imm with
          | none => exact hfallback (by simp [liftFnInst, hsap])
          | some p =>
            rcases p with ⟨s1, s2⟩
            have hl1 := hlift; unfold liftFnInst at hl1
            simp only [hsap, bind, Option.bind] at hl1
            cases hid1 : (stackArgs[s1]?).join with
            | none => simp [hid1] at hl1
            | some id1 =>
              simp only [hid1] at hl1
              cases hid2 : (stackArgs[s2]?).join with
              | none => simp [hid2] at hl1
              | some id2 =>
                simp only [hid2] at hl1
                exact liftFnInst_stackArg_ldrSimdQ_sound hctx hatom_align rfl hchk0 hsap hid1 hid2 hl1 hrev hrel hsa hwp hcont
        | _ => exact hfallback rfl
    | ldarStlr _ isLoad _ _ => exact hfallback (by cases isLoad <;> rfl)
    | _ => exact hfallback rfl

/-- Master single-instruction soundness theorem for `liftFnInst` with incoming caller stack arguments and SP-aware/GOT callees. -/
theorem liftFnInst_stack_sound_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {symSigs : List (TargetRef × Nat × Nat)} {sretSyms : List SymId}
    {flavor : AbiFlavor} {symSimdSigs : List (SymId × Nat × Nat)}
    {callees : CalleeEnv} {rb0 : MachineRegs}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {mi : FnMachInst} {allowGot : Bool}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx lay.maxCalleeStack (lay.frameSize + lay.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 lay.frameSize) rb0.sp symSigs callees sretSyms flavor symSimdSigs)
    (hchk : checkFnMachInst atom off mi allowGot = true)
    (hchkSym : checkFnMachInstSym symSigs mi sretSyms (some atom.id) symSimdSigs = true)
    (hlift : liftFnInst lay st mi flavor stackArgs = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' (pl.atomAddr atom.id) →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + mi.byteSize))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hcallAddr : CalleeAddrOk onExit ctx lay.maxCalleeStack callees.hasCallAddr flavor :=
      by intro _ _ _ _ h; exact False.elim h)
    (hgot : ∀ t, mi.reloc.gotTarget? = some t → ctx ⊢ GotSlotFrozen pl t :=
      by intro _ h; cases h) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post :=
  liftFnInst_stack_sound_sp_on hvalid hctx hatom_align (hcallees.toOn (fun _ => True)) hchk hchkSym
    hlift hrev hrel hsa hwp hcont hcallAddr hgot (fun _ => trivial)

end VDec.Lift
