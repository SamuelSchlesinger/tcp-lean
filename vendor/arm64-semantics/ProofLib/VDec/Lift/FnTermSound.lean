/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnEdgeSound

/-!
# Function-Level Callee-Saved Restoration & Terminator Soundness (`VDec.Lift.FnTermSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - `liftFnTerm_delta`: every `liftFnTerm` appends ops monotonically to `st.revOps`.
  - `liftFnTerm_sound`: soundness for branches, conditional branches, `cbz`/`cbnz`, `tbz`/`tbnz`,
    fallthrough edges, `ret`, tail calls (`.jump26`), and non-returning calls.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 5. Callee-Saved Restoration & Terminator Soundness -/

private theorem checkAllCalleeRestored_sound {pl : LinkPlacement} {lay : FrameLayout} {rb0 rb : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {flavor : AbiFlavor}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsp0 : st.spOff = 0)
    (hrest : checkAllCalleeRestored st flavor = true) :
    rb.x30 = rb0.x30 ∧ CalleeSavedPreservedFor flavor rb0 rb := by
  unfold checkAllCalleeRestored at hrest
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hrest
  obtain ⟨hrest, hd_eq⟩ := hrest
  have hreg : ∀ c : CalleeReg, c ∈ CalleeReg.allFor flavor → rb.readReg64 (.gpr c.toIdx) = c.read rb0 := by
    intro c hc
    have hget : st.gpr.get c.toIdx.toNat = some (.savedCallee c) := hrest c hc
    have hlt : c.toIdx.toNat < 31 := by cases c <;> decide
    exact (hrel.gpr_ok c.toIdx (.savedCallee c) hlt hget).2
  have hmem_core : ∀ c : CalleeReg, c ∈ CalleeReg.all → c ∈ CalleeReg.allFor flavor := by
    intro c hc
    cases flavor with
    | sysv => exact hc
    | fixedX18 => exact List.mem_cons_of_mem .x18 hc
  have hx19 : rb.x19 = rb0.x19 := hreg .x19 (hmem_core .x19 (by decide))
  have hx20 : rb.x20 = rb0.x20 := hreg .x20 (hmem_core .x20 (by decide))
  have hx21 : rb.x21 = rb0.x21 := hreg .x21 (hmem_core .x21 (by decide))
  have hx22 : rb.x22 = rb0.x22 := hreg .x22 (hmem_core .x22 (by decide))
  have hx23 : rb.x23 = rb0.x23 := hreg .x23 (hmem_core .x23 (by decide))
  have hx24 : rb.x24 = rb0.x24 := hreg .x24 (hmem_core .x24 (by decide))
  have hx25 : rb.x25 = rb0.x25 := hreg .x25 (hmem_core .x25 (by decide))
  have hx26 : rb.x26 = rb0.x26 := hreg .x26 (hmem_core .x26 (by decide))
  have hx27 : rb.x27 = rb0.x27 := hreg .x27 (hmem_core .x27 (by decide))
  have hx28 : rb.x28 = rb0.x28 := hreg .x28 (hmem_core .x28 (by decide))
  have hx29 : rb.x29 = rb0.x29 := hreg .x29 (hmem_core .x29 (by decide))
  have hx30 : rb.x30 = rb0.x30 := hreg .x30 (hmem_core .x30 (by decide))
  have hsp : rb.sp = rb0.sp := by
    have := hrel.sp_eq; rw [hsp0] at this; simpa using this
  have hdFull : SimdCalleePreserved rb0 rb := (hd_eq ▸ hrel.d_saved).toFull
  have hcore : CalleeSavedPreserved rb0 rb :=
    ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29, hsp,
      hdFull.d8, hdFull.d9, hdFull.d10, hdFull.d11,
      hdFull.d12, hdFull.d13, hdFull.d14, hdFull.d15⟩
  cases flavor with
  | sysv => exact ⟨hx30, hcore⟩
  | fixedX18 =>
    have hx18 : rb.x18 = rb0.x18 := hreg .x18 (by decide)
    exact ⟨hx30, hcore, hx18⟩

private def SwitchArmsOk (pl : LinkPlacement) (m : FnMachCFG) (hints : FnHints)
    (rb0 rb : MachineRegs) (atomBase : BitVec 64)
    (anchorOff shift : Nat) (st0 stEnd : FnLiftState) (envEnd : List Val)
    (stackArgs : List (Option Nat)) :
    List (BitVec 64 × BlockId × Nat × List Nat) → Prop
  | [] => True
  | (k, tgt, armNextId, dArgs) :: rest =>
      (∃ tgtOff,
        BitVec.ofNat 64 anchorOff + (k <<< shift) = BitVec.ofNat 64 tgtOff ∧
        m.findBlockByOff tgtOff = some tgt ∧
        ∃ bin, hints.blockIns[tgt]? = some bin ∧
        ∀ (stTgt : FnLiftState) (paramTys : List Ty),
          initFnBlockState hints.layout bin = some (stTgt, paramTys) →
          FnStateRel pl hints.layout rb0 stTgt
            (envGetList envEnd (dArgs.map (fun d => d + (stEnd.nextId - armNextId)))).reverse rb atomBase ∧
          ∀ (env0 : List Val),
            (∀ id, id < st0.nextId →
              envGet envEnd (toDeBruijn stEnd.nextId id) = envGet env0 (toDeBruijn st0.nextId id)) →
            (∀ (sid : Nat) (sv : SymVal), (st0.slots[sid]?).join = some sv → symValWf st0.nextId sv) →
            (framePrivateOwn pl hints.layout rb0 env0 st0.nextId st0.slots atomBase ⊢
              |==> framePrivateOwn pl hints.layout rb0
                (envGetList envEnd (dArgs.map (fun d => d + (stEnd.nextId - armNextId)))).reverse
                stTgt.nextId stTgt.slots atomBase) ∧
            (∀ (stackVals : List (BitVec 64)) (stTgtSA : List (Option Nat)),
              StackArgsRel hints.layout stackVals stackArgs st0.nextId env0 →
              blockStackArgs hints.layout bin = some stTgtSA →
              StackArgsRel hints.layout stackVals stTgtSA stTgt.nextId
                (envGetList envEnd (dArgs.map (fun d => d + (stEnd.nextId - armNextId)))).reverse)) ∧
      SwitchArmsOk pl m hints rb0 rb atomBase anchorOff shift st0 stEnd envEnd stackArgs rest

private theorem switchArmsOk_prepend {pl : LinkPlacement} {m : FnMachCFG} {hints : FnHints}
    {rb0 rb : MachineRegs} {atomBase : BitVec 64} {anchorOff shift : Nat}
    {st0 st1 stEnd : FnLiftState} {env1 envEnd : List Val} {stackArgs : List (Option Nat)}
    (hle : st0.nextId ≤ st1.nextId)
    (hslots : st1.slots = st0.slots)
    (hpres1End : ∀ id, id < st1.nextId →
      envGet envEnd (toDeBruijn stEnd.nextId id) = envGet env1 (toDeBruijn st1.nextId id)) :
    ∀ {arms : List (BitVec 64 × BlockId × Nat × List Nat)},
      SwitchArmsOk pl m hints rb0 rb atomBase anchorOff shift st1 stEnd envEnd stackArgs arms →
      SwitchArmsOk pl m hints rb0 rb atomBase anchorOff shift st0 stEnd envEnd stackArgs arms
  | [], _ => trivial
  | (k, tgt, armNextId, dArgs) :: rest, ⟨hhead, htail⟩ => by
      refine ⟨?_, switchArmsOk_prepend hle hslots hpres1End htail⟩
      rcases hhead with ⟨tgtOff, hanch, htgt, bin, hbin, htrans⟩
      refine ⟨tgtOff, hanch, htgt, bin, hbin, fun stTgt paramTys hinit => ?_⟩
      obtain ⟨hrelTgt, hbupd1⟩ := htrans stTgt paramTys hinit
      refine ⟨hrelTgt, fun env0 hpres0End hswf0 => ?_⟩
      have hpres01 : ∀ id, id < st0.nextId →
          envGet env1 (toDeBruijn st1.nextId id) = envGet env0 (toDeBruijn st0.nextId id) := by
        intro id hid
        rw [← hpres1End id (Nat.lt_of_lt_of_le hid hle), hpres0End id hid]
      have hpriv01 : framePrivateOwn pl hints.layout rb0 env0 st0.nextId st0.slots atomBase ⊢
          framePrivateOwn pl hints.layout rb0 env1 st1.nextId st1.slots atomBase := by
        rw [hslots]; exact framePrivateOwn_mono_env hpres01 hswf0
      have hswf1 : ∀ (sid : Nat) (sv : SymVal), (st1.slots[sid]?).join = some sv → symValWf st1.nextId sv := by
        intro sid sv hget
        rw [hslots] at hget
        exact symValWf_mono hle (hswf0 sid sv hget)
      obtain ⟨hb1, hsa1⟩ := hbupd1 env1 hpres1End hswf1
      exact ⟨Entails.trans hpriv01 hb1,
        fun stackVals stTgtSA hsa0 hba => hsa1 stackVals stTgtSA (hsa0.mono_env hle hpres01) hba⟩

private noncomputable def liftFnSwitchArmsAux_run {pl : LinkPlacement} {m : FnMachCFG} {hints : FnHints}
    {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64} {anchorOff shift : Nat}
    {st stEnd : FnLiftState} {rb : MachineRegs}
    {cases : List (BitVec 64 × Nat)} {rawArms : List (BitVec 64 × BlockId × Nat × List Nat)}
    {stackArgs : List (Option Nat)}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (h : liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st cases stackArgs = some (rawArms, stEnd)) :
    FnPureRunAt pl hints.layout callees rb0 atomBase st stEnd rb (fun envEnd =>
      (∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st.nextId) →
      SwitchArmsOk pl m hints rb0 rb atomBase anchorOff shift st stEnd envEnd stackArgs rawArms) := by
  induction cases generalizing st rawArms with
  | nil =>
    simp only [liftFnSwitchArmsAux, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (FnPureRunAt.refl (pl := pl) hints.layout callees rb0 atomBase st rb).map fun _ _ _ => trivial
  | cons pair rest ih =>
    rcases pair with ⟨k, tgtOff⟩
    unfold liftFnSwitchArmsAux at h
    by_cases hanch : (BitVec.ofNat 64 anchorOff + (k <<< shift) != BitVec.ofNat 64 tgtOff) = true
    · simp [hanch] at h
    · have hanch_eq : BitVec.ofNat 64 anchorOff + (k <<< shift) = BitVec.ofNat 64 tgtOff := by
        simpa [bne_eq_false_iff_eq] using Bool.eq_false_iff.mpr hanch
      simp only [Bool.eq_false_iff.mpr hanch, Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
      cases htgt : m.findBlockByOff tgtOff with
      | none => simp [htgt] at h
      | some tgt =>
        simp only [htgt] at h
        cases hja : liftFnJumpArgs hints st tgt stackArgs with
        | none => simp [hja] at h
        | some p1 =>
          rcases p1 with ⟨dArgs, st1⟩; simp only [hja] at h
          cases hrest : liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st1 rest stackArgs with
          | none => simp [hrest] at h
          | some p2 =>
            rcases p2 with ⟨restArms, stEnd'⟩; simp only [hrest, Option.some.injEq] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
            have pr1 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0)
              (atomBase := atomBase) (rb := rb) hvalid hall64 hja
            have pr2 := ih hrest
            refine (pr1.bind pr2).map fun envEnd ⟨⟨env1, ⟨bin, hbin, hdBnd, htrans⟩, hpres1End⟩, hrestOk⟩ hsa_lt => ?_
            have hsa_lt1 : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st1.nextId :=
              fun sidx id hs => Nat.lt_of_lt_of_le (hsa_lt sidx id hs) pr1.nextId_le
            refine ⟨?_, switchArmsOk_prepend pr1.nextId_le pr1.slots_eq hpres1End (hrestOk hsa_lt1)⟩
            have hshift : envGetList envEnd (dArgs.map (fun d => d + (stEnd'.nextId - st1.nextId))) =
                envGetList env1 dArgs := envGetList_shift' pr2.nextId_le hpres1End (hdBnd hsa_lt)
            refine ⟨tgtOff, hanch_eq, htgt, bin, hbin, fun stTgt paramTys hinit => ?_⟩
            rw [hshift]
            obtain ⟨hrelTgt, hbupd1, hsaTrans⟩ := htrans stTgt paramTys hinit
            refine ⟨hrelTgt, fun env0 hpres0End hswf0 => ?_⟩
            have hpres01 : ∀ id, id < st.nextId →
                envGet env1 (toDeBruijn st1.nextId id) = envGet env0 (toDeBruijn st.nextId id) := by
              intro id hid
              rw [← hpres1End id (Nat.lt_of_lt_of_le hid pr1.nextId_le), hpres0End id hid]
            have hpriv01 : framePrivateOwn pl hints.layout rb0 env0 st.nextId st.slots atomBase ⊢
                framePrivateOwn pl hints.layout rb0 env1 st1.nextId st1.slots atomBase := by
              rw [pr1.slots_eq]; exact framePrivateOwn_mono_env hpres01 hswf0
            exact ⟨Entails.trans hpriv01 hbupd1,
              fun stackVals stTgtSA hsa0 hba => hsaTrans stackVals stTgtSA (hsa0.mono_env pr1.nextId_le hpres01) hba⟩

theorem liftFnTerm_delta {m : FnMachCFG} {hints : FnHints} {st stEnd : FnLiftState}
    {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term} {flavor : AbiFlavor}
    {stackArgs : List (Option Nat)}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hlift : liftFnTerm m hints st termOff term? flavor stackArgs = some (irTerm, stEnd)) :
    ∃ delta : List Op, stEnd.revOps = delta ++ st.revOps := by
  let rb0 : MachineRegs := {}
  cases term? with
  | none =>
    unfold liftFnTerm at hlift
    cases ht : m.findBlockByOff termOff with
    | none => simp [ht] at hlift
    | some tgt =>
      simp only [ht, bind, Option.bind] at hlift
      cases hja : liftFnJumpArgs hints st tgt stackArgs with
      | none => simp [hja] at hlift
      | some p =>
        rcases p with ⟨_, st1⟩; simp only [hja, Option.some.injEq] at hlift
        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
        exact ⟨_, (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0)
          hvalid hall64 hja).revOps_eq⟩
  | some mi =>
    rcases mi with ⟨inst, reloc⟩
    cases reloc with
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | adrAnchor _ | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ => simp [liftFnTerm] at hlift
    | call26 _ _ argCount _ _ _ vargCount _ =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      split at hlift
      · cases hlift
      · split at hlift
        · cases hlift
        · cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
          | none => simp [hargs] at hlift
          | some p =>
            rcases p with ⟨_, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
            obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
            exact ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0)
              (rb := rb0) hvalid hargs).revOps_eq⟩
    | call26Sret _ _ argCount _ _ _ vargCount _ =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      split at hlift
      · cases hlift
      · split at hlift
        · cases hlift
        · cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
          | none => simp [hargs] at hlift
          | some p =>
            rcases p with ⟨_, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
            obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
            exact ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0)
              (rb := rb0) hvalid hargs).revOps_eq⟩
    | jumpTable cases =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | br rn =>
        dsimp only at hlift
        split at hlift
        · cases hlift
        · split at hlift
          · cases hlift
          · cases hrg : st.readGpr rn with
            | none => simp [hrg] at hlift
            | some sv =>
              cases sv with
              | ssa _ _ | entrySp _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ => simp [hrg] at hlift
              | codeTarget anchorOff offId shift =>
                simp only [hrg, bind, Option.bind] at hlift
                cases harms : liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st cases stackArgs with
                | none => simp [harms] at hlift
                | some p =>
                  rcases p with ⟨_, st1⟩; simp only [harms, Option.some.injEq] at hlift
                  obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                  exact ⟨_, (liftFnSwitchArmsAux_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0)
                    (atomBase := 0#64) (rb := rb0) hvalid hall64 harms).revOps_eq⟩
      | _ => cases hlift
    | jump26 symId target argCount addend vargCount =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | b imm =>
        dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨_, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                        exact ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                          hvalid hargs).revOps_eq⟩
      | _ => cases hlift
    | jump26Sret symId target argCount addend vargCount =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | b imm =>
        dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨_, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                        exact ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                          hvalid hargs).revOps_eq⟩
      | _ => cases hlift
    | selfTailCall symId argCount isSret vargCount =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | b _ =>
        dsimp only at hlift
        by_cases h2 : (st.spOff != 0) = true
        · rw [ite_eq_left h2] at hlift; cases hlift
        · rw [ite_eq_right h2] at hlift
          by_cases h3 : (!checkAllCalleeRestored st flavor) = true
          · rw [ite_eq_left h3] at hlift; cases hlift
          · rw [ite_eq_right h3] at hlift
            by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
            · rw [ite_eq_left h4] at hlift; cases hlift
            · rw [ite_eq_right h4] at hlift
              by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
              · rw [ite_eq_left h6] at hlift; cases hlift
              · rw [ite_eq_right h6] at hlift
                by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                · rw [ite_eq_left h8] at hlift; cases hlift
                · rw [ite_eq_right h8] at hlift
                  cases hget : m.symSigs[symId]? with
                  | none => simp [hget] at hlift
                  | some s =>
                    rcases s with ⟨_, ac, rc⟩
                    simp only [hget] at hlift
                    by_cases h7 : (ac != argCount || rc != hints.retRegs.length) = true
                    · rw [ite_eq_left h7] at hlift; cases hlift
                    · rw [ite_eq_right h7] at hlift
                      cases hargs : liftCallAllArgs hints.layout isSret argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨_, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                        exact ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                          hvalid hargs).revOps_eq⟩
      | _ => cases hlift
    | tailBr argCount vargCount =>
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | br rn =>
        dsimp only at hlift
        by_cases h1 : (rn == .sp) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  cases htr : st.readReg64 hints.layout rn with
                  | none => simp [htr] at hlift
                  | some pt =>
                    rcases pt with ⟨_, st1⟩; simp only [htr, bind, Option.bind] at hlift
                    cases hargs : liftCallAllArgs hints.layout false argCount vargCount st1 with
                    | none => simp [hargs] at hlift
                    | some pa =>
                      rcases pa with ⟨_, st2⟩; simp only [hargs, Option.some.injEq] at hlift
                      obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                      exact ⟨_, ((fnReadReg64_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                          hvalid htr).bind
                          (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                          hvalid hargs)).revOps_eq⟩
      | _ => cases hlift
    | none =>
      cases inst with
      | ret rn =>
        cases rn with
        | sp | xzr => simp [liftFnTerm] at hlift
        | gpr idx =>
          unfold liftFnTerm at hlift
          by_cases h30 : idx = 30#5
          · subst h30; dsimp only at hlift
            by_cases hsp : (st.spOff != 0) = true
            · simp [hsp] at hlift
            · simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hlift
              by_cases hcs : checkAllCalleeRestored st flavor = true
              · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                cases hr : liftFnReadRetRegs hints.layout st hints.retRegs with
                | none => simp [hr] at hlift
                | some p =>
                  rcases p with ⟨_, st1⟩; simp only [hr, bind, Option.bind] at hlift
                  cases hrv : hints.retVRegs with
                  | nil =>
                    simp only [hrv, Option.some.injEq] at hlift
                    obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                    exact ⟨_, (fnReadRetRegs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                      hvalid hr).revOps_eq⟩
                  | cons v rest =>
                    simp only [hrv] at hlift
                    cases hv : liftFnReadRetVRegs st1 (v :: rest) with
                    | none => simp [hv] at hlift
                    | some _ =>
                      simp only [hv, Option.some.injEq] at hlift
                      obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
                      exact ⟨_, (fnReadRetRegs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0)
                        hvalid hr).revOps_eq⟩
              · simp [Bool.eq_false_iff.mpr hcs] at hlift
          · cases idx using fin32_elim <;> first | exact absurd rfl h30 | simp at hlift
      | b imm =>
        unfold liftFnTerm at hlift
        cases ht : resolveFnBranchTarget m termOff imm with
        | none => simp [ht] at hlift
        | some tgt =>
          simp only [ht, bind, Option.bind] at hlift
          cases hja : liftFnJumpArgs hints st tgt stackArgs with
          | none => simp [hja] at hlift
          | some p =>
            rcases p with ⟨_, st1⟩; simp only [hja, Option.some.injEq] at hlift
            obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
            exact ⟨_, (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0)
              hvalid hall64 hja).revOps_eq⟩
      | bCond cond imm =>
        unfold liftFnTerm at hlift
        cases h0 : st.flags with | none => simp [h0] at hlift | some fId =>
        simp only [h0, bind, Option.bind] at hlift
        cases h1 : resolveFnBranchTarget m termOff imm with | none => simp [h1] at hlift | some tB =>
        simp only [h1] at hlift
        cases h2 : m.findBlockByOff (termOff + 4) with | none => simp [h2] at hlift | some fB =>
        simp only [h2] at hlift
        cases h3 : liftFnJumpArgs hints st tB stackArgs with | none => simp [h3] at hlift | some p3 =>
        rcases p3 with ⟨_, st1⟩; simp only [h3] at hlift
        cases h4 : liftFnJumpArgs hints st1 fB stackArgs with | none => simp [h4] at hlift | some p4 =>
        rcases p4 with ⟨_, st2⟩; simp only [h4, Option.some.injEq] at hlift
        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
        exact ⟨_, ((liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0)
          hvalid hall64 h3).bind (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0)
          hvalid hall64 h4)).revOps_eq⟩
      | cbz w nz rt imm =>
        unfold liftFnTerm at hlift
        cases h0 : st.readRegW hints.layout w rt with | none => simp [h0] at hlift | some p0 =>
        rcases p0 with ⟨_, st0⟩; simp only [h0, bind, Option.bind] at hlift
        cases h1 : resolveFnBranchTarget m termOff imm with | none => simp [h1] at hlift | some tB =>
        simp only [h1] at hlift
        cases h2 : m.findBlockByOff (termOff + 4) with | none => simp [h2] at hlift | some fB =>
        simp only [h2] at hlift
        cases h3 : liftFnJumpArgs hints st0 tB stackArgs with | none => simp [h3] at hlift | some p3 =>
        rcases p3 with ⟨_, st1⟩; simp only [h3] at hlift
        cases h4 : liftFnJumpArgs hints st1 fB stackArgs with | none => simp [h4] at hlift | some p4 =>
        rcases p4 with ⟨_, st2⟩; simp only [h4, Option.some.injEq] at hlift
        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
        exact ⟨_, ((((fnReadRegW_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0) hvalid h0).atBase 0#64).bind
          (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0) hvalid hall64 h3)).bind
          (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0) hvalid hall64 h4)).revOps_eq⟩
      | tbz _ nz rt bit imm =>
        unfold liftFnTerm at hlift
        cases h0 : st.readReg64 hints.layout rt with | none => simp [h0] at hlift | some p0 =>
        rcases p0 with ⟨_, st0⟩; simp only [h0, bind, Option.bind] at hlift
        cases h1 : resolveFnBranchTarget m termOff imm with | none => simp [h1] at hlift | some tB =>
        simp only [h1] at hlift
        cases h2 : m.findBlockByOff (termOff + 4) with | none => simp [h2] at hlift | some fB =>
        simp only [h2] at hlift
        cases h3 : liftFnJumpArgs hints st0 tB stackArgs with | none => simp [h3] at hlift | some p3 =>
        rcases p3 with ⟨_, st1⟩; simp only [h3] at hlift
        cases h4 : liftFnJumpArgs hints st1 fB stackArgs with | none => simp [h4] at hlift | some p4 =>
        rcases p4 with ⟨_, st2⟩; simp only [h4, Option.some.injEq] at hlift
        obtain ⟨_, rfl⟩ := Prod.mk.inj hlift
        exact ⟨_, ((((fnReadReg64_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (rb := rb0) hvalid h0).atBase 0#64).bind
          (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0) hvalid hall64 h3)).bind
          (liftFnJumpArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := rb0) (atomBase := 0#64) (rb := rb0) hvalid hall64 h4)).revOps_eq⟩
      | _ => simp [liftFnTerm] at hlift

private theorem fnAtomOff_add4 (base : BitVec 64) (off : Nat) :
    (base + BitVec.ofNat 64 off) + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem fnAtomOff_addImm (base : BitVec 64) (off : Nat) (imm : BitVec 64) :
    (base + BitVec.ofNat 64 off) + imm = base + BitVec.ofNat 64 (BitVec.ofNat 64 off + imm).toNat := by
  rw [BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Helper lifting a `bupd` on `framePrivateOwn` inside the full machine state conjunction. -/
private theorem reaches_framePriv_bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx regs stack P1 P2 R : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P1 ⊢ |==> P2)
    (hnext : Reaches onExit pc (ctx ∗ regs ∗ stack ∗ P2 ∗ R) post) :
    Reaches onExit pc (ctx ∗ regs ∗ stack ∗ P1 ∗ R) post := by
  refine Reaches.bupd_left ?_ hnext
  exact Entails.trans (sepConj_mono_right ctx (sepConj_mono_right regs
    (sepConj_mono_right stack (sepConj_mono_left R hupd))))
    (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right regs
      (sepConj_mono_right stack (bupd_frame_r _ _))))
      (Entails.trans (sepConj_mono_right ctx (sepConj_mono_right regs (bupd_frame_l _ _)))
        (Entails.trans (sepConj_mono_right ctx (bupd_frame_l _ _)) (bupd_frame_l _ _))))

private theorem isStandardRetRegs_spec {retRegs : List (Reg × Ty)}
    (h : isStandardRetRegs retRegs = true) :
    retRegs.length ≤ 2 ∧
    ∀ rb' : MachineRegs, valsMatchRetRegs rb' retRegs (readCallRetVals rb' retRegs.length) := by
  unfold isStandardRetRegs at h
  split at h
  · exact ⟨by decide, fun _ => trivial⟩
  · exact ⟨by decide, fun _ => ⟨rfl, trivial⟩⟩
  · exact ⟨by decide, fun _ => ⟨rfl, rfl, trivial⟩⟩
  · cases h

private theorem isStandardRetVRegsAux_spec :
    ∀ (i : Nat) (vrs : List VReg),
      i ≤ 8 →
      isStandardRetVRegsAux i vrs = true →
      i + vrs.length ≤ 8 ∧
      ∀ rb' : MachineRegs, valsMatchRetVRegs rb' vrs (readCallVRetValsAux rb' i vrs.length)
  | _, [], hi, _ => ⟨by simpa using hi, fun _ => trivial⟩
  | i, v :: rest, _, h => by
      unfold isStandardRetVRegsAux at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hlt, hv⟩, hrest⟩ := h
      obtain ⟨hrest_le, hrest_match⟩ := isStandardRetVRegsAux_spec (i + 1) rest (by omega) hrest
      refine ⟨by simp; omega, fun rb' => ?_⟩
      subst hv
      exact ⟨rfl, hrest_match rb'⟩

private theorem isStandardRetLocs_spec {retRegs : List (Reg × Ty)} {retVRegs : List VReg}
    (h : isStandardRetLocs retRegs retVRegs = true) :
    retRegs.length ≤ 2 ∧ retVRegs.length ≤ 8 ∧
    ∀ rb' : MachineRegs,
      valsMatchRetLocs rb' retRegs retVRegs (readCallRetValsAll rb' retRegs.length retVRegs.length) := by
  cases hv : retVRegs with
  | nil =>
    subst hv
    obtain ⟨h1, h2⟩ := isStandardRetRegs_spec h
    exact ⟨h1, by decide, h2⟩
  | cons v rest =>
    subst hv
    unfold isStandardRetLocs isStandardRetVRegs at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := isStandardRetRegs_spec h.1
    obtain ⟨h3, h4⟩ := isStandardRetVRegsAux_spec 0 (v :: rest) (by decide) h.2
    exact ⟨h1, by simpa using h3, fun rb' =>
      ⟨readCallRetVals rb' retRegs.length, readCallVRetValsAux rb' 0 (v :: rest).length,
        rfl, h2 rb', h4 rb'⟩⟩

private theorem tailCall_remerge_bupd {pl : LinkPlacement} {lay : FrameLayout} {atom : CodeAtom}
    {rb0 rb : MachineRegs} {st : FnLiftState} {env : List Val}
    {ctx P R : SepProp} {irSpec : IRCallSpec} {abiSpec : AbiSpec} {argVals : List Val}
    (hvalid : lay.checkValid = true)
    (hrel : FnStateRel pl lay rb0 st env rb (pl.atomAddr atom.id))
    (hrb_sp_eq : rb.sp = rb0.sp)
    (hpre_ir : P ⊢ irSpec.pre argVals ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ R)
    (hpre_bridge : irSpec.pre argVals ⊢ abiSpec.pre rb) :
    ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P ⊢
    |==> ((ctx ∗ regsOwn rb ∗
      StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗
      abiSpec.pre rb) ∗ R) := by
  have hremerge := framePartition_remerge (pl := pl) (lay := lay) (rb0 := rb0)
    (env := env) (nextId := st.nextId) (slots := st.slots) (atomBase := pl.atomAddr atom.id) hvalid
  have hfree := stackBelow_free_uninit (sp := rb0.sp)
    (rem := lay.maxCalleeStack) (frame := lay.frameSize) hrel.sp_bound
  rw [Nat.add_comm lay.maxCalleeStack lay.frameSize] at hfree
  have hpre_all : P ⊢ abiSpec.pre rb ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ R :=
    Entails.trans hpre_ir (sepConj_mono_left _ hpre_bridge)
  refine Entails.trans (sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb)
    (sepConj_mono_right _ (sepConj_mono_right _ hpre_all)))) ?_
  refine Entails.trans (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
      (abiSpec.pre rb ∗ allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ R) =
    (ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      abiSpec.pre rb ∗ R) ∗
    (allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id)) by sep_perm)) ?_
  refine Entails.trans (sepConj_mono_right _ hremerge) ?_
  refine Entails.trans (bupd_frame_l _ _) ?_
  refine bupd_mono ?_
  rw [hrb_sp_eq]
  refine Entails.trans (Entails.of_eq (show
    (ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      abiSpec.pre rb ∗ R) ∗
    ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize =
    (ctx ∗ regsOwn rb ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ptsToUninit (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.frameSize) ∗
      abiSpec.pre rb) ∗ R by sep_perm)) ?_
  rw [hfree]; exact Entails.rfl

private theorem wpTerm_tailCall_unpack {callees : CalleeEnv}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop}
    {symId : SymId} {argDbs : List Nat} {env : List Val} {P : SepProp}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    (hterm : wpTerm callees onJump onRet (.tailCall symId argDbs) env P allocas allocaBase onTailRet) :
    ∃ (irSpec : IRCallSpec) (R : SepProp),
      callees.hasTailCall symId irSpec ∧
      (P ⊢ irSpec.pre (envGetList env argDbs) ∗ allocasUninit allocaBase allocas 0 ∗ R) ∧
      (∀ retVals : List Val,
        if allocas.isEmpty then onRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)
        else onTailRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases allocas with
  | nil =>
    dsimp only [wpTerm] at hterm
    rcases hterm with ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩
    exact ⟨irSpec, R, hhasCall, by simpa [allocasUninit, emp_sepConj] using hpre_ir, fun rv => hnext rv⟩
  | cons a as =>
    dsimp only [wpTerm] at hterm
    rcases hterm with ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩
    exact ⟨irSpec, R, hhasCall, hpre_ir, fun rv => hnext rv⟩

private theorem wpTerm_tailCallIndirect_unpack {callees : CalleeEnv}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop}
    {targetIdx : VarId} {argDbs : List Nat} {vargCount vretCount : Nat} {env : List Val} {P : SepProp}
    {allocas : List Nat} {allocaBase : AllocaId → BitVec 64}
    (hterm : wpTerm callees onJump onRet (.tailCallIndirect targetIdx argDbs vargCount vretCount) env P allocas allocaBase onTailRet) :
    ∃ (irSpec : IRCallSpec) (R : SepProp),
      callees.hasCallAddr (envGet env targetIdx).as64 irSpec ∧
      irSpec.isSret = false ∧
      ((vargCount = 0 ∧ vretCount = 0) ∨ (irSpec.vargCount = vargCount ∧ irSpec.vretCount = vretCount)) ∧
      (P ⊢ irSpec.pre (envGetList env argDbs) ∗ allocasUninit allocaBase allocas 0 ∗ R) ∧
      (∀ retVals : List Val,
        if allocas.isEmpty then onRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)
        else onTailRet retVals (irSpec.post (envGetList env argDbs) retVals ∗ R)) := by
  cases vargCount with
  | zero =>
    cases vretCount with
    | zero =>
      cases allocas with
      | nil =>
        dsimp only [wpTerm] at hterm
        rcases hterm with ⟨irSpec, R, hhasCall, hsret, hpre_ir, hnext⟩
        exact ⟨irSpec, R, hhasCall, hsret, Or.inl ⟨rfl, rfl⟩,
          by simpa [allocasUninit, emp_sepConj] using hpre_ir, fun rv => hnext rv⟩
      | cons a as =>
        dsimp only [wpTerm] at hterm
        rcases hterm with ⟨irSpec, R, hhasCall, hsret, hpre_ir, hnext⟩
        exact ⟨irSpec, R, hhasCall, hsret, Or.inl ⟨rfl, rfl⟩, hpre_ir, fun rv => hnext rv⟩
    | succ _ =>
      cases allocas with
      | nil =>
        dsimp only [wpTerm] at hterm
        rcases hterm with ⟨irSpec, R, hhasCall, hsret, hvarg, hvret, hpre_ir, hnext⟩
        exact ⟨irSpec, R, hhasCall, hsret, Or.inr ⟨hvarg, hvret⟩,
          by simpa [allocasUninit, emp_sepConj] using hpre_ir, fun rv => hnext rv⟩
      | cons a as =>
        dsimp only [wpTerm] at hterm
        rcases hterm with ⟨irSpec, R, hhasCall, hsret, hvarg, hvret, hpre_ir, hnext⟩
        exact ⟨irSpec, R, hhasCall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre_ir, fun rv => hnext rv⟩
  | succ _ =>
    cases allocas with
    | nil =>
      dsimp only [wpTerm] at hterm
      rcases hterm with ⟨irSpec, R, hhasCall, hsret, hvarg, hvret, hpre_ir, hnext⟩
      exact ⟨irSpec, R, hhasCall, hsret, Or.inr ⟨hvarg, hvret⟩,
        by simpa [allocasUninit, emp_sepConj] using hpre_ir, fun rv => hnext rv⟩
    | cons a as =>
      dsimp only [wpTerm] at hterm
      rcases hterm with ⟨irSpec, R, hhasCall, hsret, hvarg, hvret, hpre_ir, hnext⟩
      exact ⟨irSpec, R, hhasCall, hsret, Or.inr ⟨hvarg, hvret⟩, hpre_ir, fun rv => hnext rv⟩

private theorem wpOps_nil_reaches5 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {post : BitVec 64 → SepProp} {callees : CalleeEnv} {ab : AllocaId → BitVec 64}
    {env : List Val} {A B C D E P : SepProp} {k : List Val → SepProp → Prop}
    (hwp : wpOps callees ab [] env P k)
    (h : ∀ Q, k env Q → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ Q) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ E ∗ P) post := by
  have heq : ∀ Q, (A ∗ B ∗ C ∗ D ∗ E ∗ Q) = (A ∗ B) ∗ C ∗ D ∗ E ∗ Q :=
    fun Q => (sepConj_assoc A B _).symm
  rw [heq P]
  exact wpOps_nil_reaches4 hwp fun Q hk => by rw [← heq Q]; exact h Q hk

/-- Terminator soundness for `liftFnTerm` (including `none` fallthrough, `ret x30`, `b`, `bCond`,
    `cbz`, `tbz`, direct tail-call `.jump26` / `.jump26Sret`, and indirect tail-call `.tailBr`). -/
private theorem liftFnTerm_callNoRet_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {liveOff : Nat → Prop} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {symId : SymId} {target : TargetRef}
    {argCount retCount : Nat} {addend : Int} {vargCount vretCount : Nat} {argDbs : List Nat} {r : RelocSite}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {SA P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp m.symSigs callees liveOff m.sretSyms flavor m.symSimdSigs)
    (hlive : liveOff termOff)
    (harg_le : argCount ≤ 8) (hret_le : retCount ≤ 2)
    (hreloc : relocSiteAt atom.relocs termOff = some r)
    (hrkind : r.kind = .call26) (hradd : r.addend = addend) (hva : validCallAddend target addend = true) (hrtgt : r.target = target)
    (hw0 : (word32OfBytesLE atom.bytes termOff &&& 0xfc000000#32) = 0x94000000#32)
    (hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, retCount))
    (hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, vretCount))
    (hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize))
    (prA : FnPureRun pl hints.layout callees rb0 st stEnd rb (fun env' =>
      valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount (envGetList env' argDbs)))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet (.callNoRet symId argDbs) env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet)) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ SA ∗ P) post := by
  let lay := hints.layout
  rw [← List.append_nil delta.reverse] at hwp
  obtain ⟨env1, _, hpres01, hvm, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
  refine wpOps_nil_reaches5 hterm fun P hterm => ?_
  dsimp only [wpTerm] at hterm
  rcases hterm with ⟨irSpec, R, hhasCall, hpre_ir, hfalse⟩
  obtain ⟨hundef_tgt, abiSpec, hx30, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
    hcallees.call26_ok termOff symId (effectiveCallTarget target addend) target addend argCount retCount irSpec
      hlive hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
  rw [hsym_simd] at hpre_bridge hpost_bridge
  dsimp only at hpre_bridge hpost_bridge
  have hrb_sp_eq : rb.sp = rb0.sp - BitVec.ofNat 64 lay.frameSize := by
    rw [hrel.sp_eq, hsp_eq_off, BitVec.ofInt_neg, Int.ofNat_eq_natCast,
        BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  have hsp_align := fnStateRel_rb_sp_align16 hrel
  have hundef : pl.isUndefWeakTarget r.target = false := by rw [hrtgt]; exact hundef_tgt
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ SA ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.pre rb ∗
      (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ SA ∗ R) := by
    rw [← hrb_sp_eq]
    have hpriv1 : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
        framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) := by
      rw [prA.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
    have hpre_all : P ⊢ abiSpec.pre rb ∗ R :=
      Entails.trans hpre_ir (sepConj_mono_left R (hpre_bridge rb _ hrb_sp_eq hvm))
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono hpriv1 (sepConj_mono_right SA hpre_all))))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_atom_call26_addend_frameX30 hx30 hctx hreloc hrkind hundef hw0 hatom_align
    hsp_align hneed (by rw [hrtgt, hradd]; exact hok) (fun rb' hcs => ?_)
  have hbot : abiSpec.post rb rb' ⊢ ⌜False⌝ :=
    Entails.trans (hpost_bridge rb rb' _ hrb_sp_eq hvm hcs) (hfalse (readCallRetValsAll rb' retCount vretCount))
  refine Reaches.conseq (Entails.trans (Entails.of_eq (show
    ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗ abiSpec.post rb rb' ∗
      (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ SA ∗ R) =
    abiSpec.post rb rb' ∗ (ctx ∗ regsOwn rb' ∗ StackBelow rb.sp lay.maxCalleeStack ∗
      (framePrivateOwn pl lay rb0 env1 stEnd.nextId stEnd.slots (pl.atomAddr atom.id) ∗ SA ∗ R))
    by sep_perm)) (sepConj_mono_left _ hbot)) (fun _ => Entails.rfl) ?_
  exact Reaches.pure_left False.elim

theorem liftFnTerm_stack_sound_tail_sp_on {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {liveOff : Nat → Prop} {flavor : AbiFlavor}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSpOn onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp m.symSigs callees liveOff m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hsa_lt : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st.nextId)
    (hlift : liftFnTerm m hints st termOff term? flavor stackArgs = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      (StackArgsRel hints.layout stackVals stackArgs st.nextId env →
        ∀ stTgtSA, blockStackArgs hints.layout bin = some stTgtSA →
          StackArgsRel hints.layout stackVals stTgtSA stTgt.nextId args.reverse) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ Q) ⊢
        |==> post rb0.x30)
    (hlive : ∀ t, term? = some t → t.reloc.isCallOrJump26 = true → liveOff termOff) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  let lay := hints.layout
  let SA := stackArgsOwn rb0.sp dq stackVals
  cases term? with
  | none =>
    unfold liftFnTerm at hlift
    cases htgt : m.findBlockByOff termOff with
    | none => simp [htgt] at hlift
    | some tgt =>
      simp only [htgt, bind, Option.bind] at hlift
      cases hja : liftFnJumpArgs hints st tgt stackArgs with
      | none => simp [hja] at hlift
      | some p =>
        rcases p with ⟨dArgs, st1⟩; simp only [hja, Option.some.injEq] at hlift
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
        have pr := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0)
          (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hja
        rw [← List.append_nil delta.reverse] at hwp
        obtain ⟨env1, _, hpres01, ⟨bin, hbin, _, htrans⟩, hterm⟩ := fnPureRunAt_exec pr hrev hrel hwp
        refine wpOps_nil_reaches5 hterm fun P hterm => ?_
        obtain ⟨bTgt, hbTgt, hoffTgt⟩ := FnMachCFG.findBlockByOff_spec htgt
        obtain ⟨bin', stTgt, paramTys, hbin', hinitTgt⟩ := hInitOfMach tgt bTgt hbTgt
        rw [hbin] at hbin'; simp only [Option.some.injEq] at hbin'; subst hbin'
        obtain ⟨hrelTgt, hbupd, hsaTrans⟩ := htrans stTgt paramTys hinitTgt
        have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
            framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
          rw [pr.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
        rw [← hoffTgt]
        exact reaches_framePriv_bupd (Entails.trans hpriv_mono hbupd)
          (hJumpOk tgt bTgt bin stTgt paramTys _ P hbTgt hbin hinitTgt hrelTgt
            (fun hsa0 stTgtSA hba => hsaTrans stackVals stTgtSA (hsa0.mono_env pr.nextId_le hpres01) hba) hterm)
  | some mi =>
    rcases mi with ⟨inst, reloc⟩
    cases reloc with
    | adrpAdd _ _ _ _ | adrpPage _ _ _ _ | addLo12 _ _ _ _ _
    | gotPair _ _ _ | adrGotPage _ _ _ | ld64GotLo12 _ _ _ _
    | ldstLo12 _ _ _ _ | blr _ _ _ _ _ _ | adrAnchor _ | selfCall _ _ _ _ _ _ _ | stackProbeLoop _ _ _ => simp [liftFnTerm] at hlift
    | call26 symId target argCount retCount _ addend vargCount vretCount =>
      obtain ⟨_, _, harg_le, hret_le, hvarg_le, hvret_le, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hchkSym
      obtain ⟨⟨hnotSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases hsp_full : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = true
      · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
      · have hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize) := by
          have hf : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = false := Bool.eq_false_iff.mpr hsp_full
          simpa [bne_eq_false_iff_eq] using hf
        simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true harg_le, decide_eq_true hret_le,
          decide_eq_true hvarg_le, decide_eq_true hvret_le, Bool.not_true, Bool.or_self] at hlift
        cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
        | none => simp [hargs] at hlift
        | some pa =>
          rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
          have prA : FnPureRun pl hints.layout callees rb0 st st1 rb (fun env' =>
              valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
            (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
              (fun _ h => by rw [hnotSret]; exact h.2)
          exact liftFnTerm_callNoRet_core hctx hatom_align hcallees (hlive _ rfl rfl) harg_le hret_le hreloc hrkind hradd hva
            hrtgt hw0 hsym_sig hsym_simd hsp_eq_off prA hrev hrel hwp
    | call26Sret symId target argCount retCount _ addend vargCount vretCount =>
      obtain ⟨_, _, harg_le, hret_le, hvarg_le, hvret_le, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_call26Sret_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
      obtain ⟨⟨hSret, hsym_sig⟩, hsym_simd⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases hsp_full : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = true
      · simp only [hsp_full, ↓reduceIte] at hlift; cases hlift
      · have hsp_eq_off : st.spOff = -(Int.ofNat hints.layout.frameSize) := by
          have hf : (st.spOff != -(Int.ofNat hints.layout.frameSize)) = false := Bool.eq_false_iff.mpr hsp_full
          simpa [bne_eq_false_iff_eq] using hf
        simp only [Bool.eq_false_iff.mpr hsp_full, Bool.false_eq_true, ↓reduceIte,
          decide_eq_true harg_le, decide_eq_true hret_le,
          decide_eq_true hvarg_le, decide_eq_true hvret_le, Bool.not_true, Bool.or_self] at hlift
        cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
        | none => simp [hargs] at hlift
        | some pa =>
          rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
          have prA : FnPureRun pl hints.layout callees rb0 st st1 rb (fun env' =>
              valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                (envGetList env' (argIds.map (toDeBruijn st1.nextId)))) :=
            (liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs).map
              (fun _ h => by rw [hSret]; exact h.2)
          exact liftFnTerm_callNoRet_core hctx hatom_align hcallees (hlive _ rfl rfl) harg_le hret_le hreloc hrkind hradd hva
            hrtgt hw0 hsym_sig hsym_simd hsp_eq_off prA hrev hrel hwp
    | jumpTable cases =>
      obtain ⟨ha, hb, hnone, hdec, ⟨rn, hinst_eq, _, _⟩, _⟩ := checkFnMachInst_jumpTable_spec hchk
      subst hinst_eq
      unfold liftFnTerm at hlift; dsimp only at hlift
      split at hlift
      · cases hlift
      · split at hlift
        · cases hlift
        · cases hrg : st.readGpr rn with
          | none => simp [hrg] at hlift
          | some sv =>
            cases sv with
            | ssa _ _ | entrySp _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ => simp [hrg] at hlift
            | codeTarget anchorOff offId shift =>
              simp only [hrg, bind, Option.bind] at hlift
              cases harms : liftFnSwitchArmsAux m.findBlockByOff hints anchorOff shift st cases stackArgs with
              | none => simp [harms] at hlift
              | some p =>
                rcases p with ⟨rawArms, stEnd'⟩; simp only [harms, Option.some.injEq] at hlift
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                have hrn_spec : offId < st.nextId ∧ ∃ w : BitVec 64,
                    envGet env (toDeBruijn st.nextId offId) = .i64 w ∧
                    rb.readReg64 rn = (pl.atomAddr atom.id + BitVec.ofNat 64 anchorOff) + (w <<< shift) := by
                  unfold FnLiftState.readGpr at hrg
                  cases rn with
                  | sp | xzr => cases hrg
                  | gpr idx =>
                    by_cases hlt : idx.toNat < 31
                    · simp only [decide_eq_true hlt, ↓reduceIte] at hrg
                      exact hrel.gpr_ok idx (.codeTarget anchorOff offId shift) hlt hrg
                    · simp [decide_eq_false hlt] at hrg
                obtain ⟨hoff_lt, w, hw_env, hrn_val⟩ := hrn_spec
                have pr := liftFnSwitchArmsAux_run (pl := pl) (callees := callees) (rb0 := rb0)
                  (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 harms
                rw [← List.append_nil delta.reverse] at hwp
                obtain ⟨envEnd, _, hpres0End, hArmsOkFn, hterm⟩ := fnPureRunAt_exec pr hrev hrel hwp
                have hArmsOk := hArmsOkFn hsa_lt
                refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                dsimp only [wpTerm] at hterm
                have hw_end : (envGet envEnd (toDeBruijn stEnd'.nextId offId)).as64 = w := by
                  rw [hpres0End offId hoff_lt, hw_env]
                rw [hw_end] at hterm
                have hwalk : ∀ (arms : List (BitVec 64 × BlockId × Nat × List Nat)),
                    SwitchArmsOk pl m hints rb0 rb (pl.atomAddr atom.id) anchorOff shift st stEnd' envEnd stackArgs arms →
                    wpSwitch onJump envEnd w P (shiftSwitchArms stEnd'.nextId arms) →
                    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
                      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
                        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ SA ∗ P) post := by
                  intro arms
                  induction arms with
                  | nil => intro _ hsw; cases hsw
                  | cons arm rest ih =>
                    rcases arm with ⟨k, tgt, armNextId, dArgs⟩
                    intro ⟨hhead, htail⟩ hsw
                    dsimp only [shiftSwitchArms, wpSwitch] at hsw
                    by_cases hwk : w = k
                    · have hj := hsw.1 hwk
                      rcases hhead with ⟨tgtOff, hanch, htgt, bin, hbin, htrans⟩
                      obtain ⟨bTgt, hbTgt, hoffTgt⟩ := FnMachCFG.findBlockByOff_spec htgt
                      obtain ⟨bin', stTgt, paramTys, hbin', hinitTgt⟩ := hInitOfMach tgt bTgt hbTgt
                      rw [hbin] at hbin'; simp only [Option.some.injEq] at hbin'; subst hbin'
                      obtain ⟨hrelTgt, hbupdFn⟩ := htrans stTgt paramTys hinitTgt
                      obtain ⟨hbupd, hsaTgt⟩ := hbupdFn env hpres0End hrel.slots_wf
                      refine reaches_framePriv_bupd hbupd ?_
                      refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                        (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bTgt.startOff) (rb' := rb)
                        ?_ (hJumpOk tgt bTgt bin stTgt paramTys _ P hbTgt hbin hinitTgt hrelTgt
                          (fun hsa0 stTgtSA hba => hsaTgt stackVals stTgtSA hsa0 hba) hj)
                      dsimp only [evalPureInstr?]
                      rw [hrn_val, hwk, BitVec.add_assoc, hanch, hoffTgt]
                    · exact ih htail (hsw.2 hwk)
                exact hwalk rawArms hArmsOk hterm
    | jump26 symId target argCount addend vargCount =>
      obtain ⟨_, _, harg_le, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_jump26_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, Bool.not_eq_true'] at hchkSym
      have hnotSret : m.sretSyms.contains symId = false := hchkSym.1.1
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | b imm =>
        dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by
              simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by
                simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by
                    simpa using Bool.eq_false_iff.mpr h6
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, hints.retRegs.length) := by
                      have hf : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = false :=
                        Bool.eq_false_iff.mpr h7
                      simpa [bne_eq_false_iff_eq] using hf
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                        have hf : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false :=
                          Bool.eq_false_iff.mpr h8
                        simpa [bne_eq_false_iff_eq] using hf
                      cases hargs : liftCallAllArgs hints.layout false argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                        have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                        rw [← List.append_nil delta.reverse] at hwp
                        obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                        refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                        obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack hterm
                        obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec hstd
                        obtain ⟨hundef_tgt, abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                          hcallees.jump26_ok termOff symId (effectiveCallTarget target addend) target addend argCount hints.retRegs.length irSpec
                            (hlive _ rfl rfl) hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
                        rw [hsym_simd] at hpre_bridge hpost_bridge
                        dsimp only at hpre_bridge hpost_bridge
                        have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                            (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by
                          rw [hnotSret]; exact hargs_ok.2
                        obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                        have hrb_sp_eq : rb.sp = rb0.sp := (CalleeSavedPreservedFor.toSysv hcal).sp_eq
                        have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                            allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                          Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                        have hpre_bupd := tailCall_remerge_bupd (pl := pl) (lay := lay) (atom := atom) (ctx := ctx)
                          hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)
                        refine Reaches.bupd_left hpre_bupd ?_
                        have hok' : AbiCallOk onExit (pl.callTargetAddend atom.id termOff r.target r.addend) ctx abiSpec flavor := by
                          rw [hrtgt, hradd]; exact hok
                        have htail := Reaches.frame (SA ∗ R)
                          (tail_atom_jump26_addend (cap := lay.frameSize + lay.maxCalleeStack)
                            hctx hreloc hrkind (by rw [hrtgt]; exact hundef_tgt) hw0 hatom_align
                            (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed hok')
                        refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                        intro pc'
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hpc' => ?_
                        rw [hpc', hx30, sepExists_sepConj_left]
                        refine sepExists_elim fun rb' => ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hcs' => ?_
                        rw [hrb_sp_eq]
                        have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                        have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                          (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                            (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                          (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                        refine Entails.trans (Entails.of_eq (show
                          (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            abiSpec.post rb rb') ∗ (SA ∗ R) =
                          regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                        exact Entails.trans
                          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb))))
                          hfin
      | _ => cases hlift
    | jump26Sret symId target argCount addend vargCount =>
      obtain ⟨_, _, harg_le, _, r, hreloc, hrkind, hradd, hva, hrtgt, hw0⟩ := checkFnMachInst_jump26Sret_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true] at hchkSym
      have hSret : m.sretSyms.contains symId = true := hchkSym.1.1
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | b imm =>
        dsimp only at hlift
        by_cases h1 : (imm != 0#64) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by
              simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by
                simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by
                    simpa using Bool.eq_false_iff.mpr h6
                  by_cases h7 : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hsym_sig : m.symSigs[symId]? = some (effectiveCallTarget target addend, argCount, hints.retRegs.length) := by
                      have hf : (m.symSigs[symId]? != some (effectiveCallTarget target addend, argCount, hints.retRegs.length)) = false :=
                        Bool.eq_false_iff.mpr h7
                      simpa [bne_eq_false_iff_eq] using hf
                    by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
                    · rw [ite_eq_left h8] at hlift; cases hlift
                    · rw [ite_eq_right h8] at hlift
                      have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                        have hf : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false :=
                          Bool.eq_false_iff.mpr h8
                        simpa [bne_eq_false_iff_eq] using hf
                      cases hargs : liftCallAllArgs hints.layout true argCount vargCount st with
                      | none => simp [hargs] at hlift
                      | some pa =>
                        rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                        have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                        rw [← List.append_nil delta.reverse] at hwp
                        obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                        refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                        obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack hterm
                        obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec hstd
                        obtain ⟨hundef_tgt, abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                          hcallees.jump26_ok termOff symId (effectiveCallTarget target addend) target addend argCount hints.retRegs.length irSpec
                            (hlive _ rfl rfl) hhasCall hsym_sig rfl hva ⟨r, hreloc, hrkind, hradd, hrtgt⟩ harg_le hret_le
                        rw [hsym_simd] at hpre_bridge hpost_bridge
                        dsimp only at hpre_bridge hpost_bridge
                        have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                            (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by
                          rw [hSret]; exact hargs_ok.2
                        obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                        have hrb_sp_eq : rb.sp = rb0.sp := (CalleeSavedPreservedFor.toSysv hcal).sp_eq
                        have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                            allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                          Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                        have hpre_bupd := tailCall_remerge_bupd (pl := pl) (lay := lay) (atom := atom) (ctx := ctx)
                          hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)
                        refine Reaches.bupd_left hpre_bupd ?_
                        have hok' : AbiCallOk onExit (pl.callTargetAddend atom.id termOff r.target r.addend) ctx abiSpec flavor := by
                          rw [hrtgt, hradd]; exact hok
                        have htail := Reaches.frame (SA ∗ R)
                          (tail_atom_jump26_addend (cap := lay.frameSize + lay.maxCalleeStack)
                            hctx hreloc hrkind (by rw [hrtgt]; exact hundef_tgt) hw0 hatom_align
                            (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed hok')
                        refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                        intro pc'
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hpc' => ?_
                        rw [hpc', hx30, sepExists_sepConj_left]
                        refine sepExists_elim fun rb' => ?_
                        rw [sepConj_assoc]
                        refine pure_sepConj_elim_left fun hcs' => ?_
                        rw [hrb_sp_eq]
                        have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                        have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                          (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                            (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                          (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                        refine Entails.trans (Entails.of_eq (show
                          (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            abiSpec.post rb rb') ∗ (SA ∗ R) =
                          regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                            SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                        exact Entails.trans
                          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb))))
                          hfin
      | _ => cases hlift
    | selfTailCall symId argCount isSret vargCount =>
      obtain ⟨ha, hb, hnone, hdec, harg_le, _, imm, rfl, hzero⟩ := checkFnMachInst_selfTailCall_spec hchk
      simp only [checkFnMachInstSym, Bool.and_eq_true, beq_iff_eq] at hchkSym
      obtain ⟨⟨hsret_eq, _⟩, hsym_chk⟩ := hchkSym
      unfold liftFnTerm at hlift; dsimp only at hlift
      by_cases h2 : (st.spOff != 0) = true
      · rw [ite_eq_left h2] at hlift; cases hlift
      · rw [ite_eq_right h2] at hlift
        have hsp0 : st.spOff = 0 := by
          simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
        by_cases h3 : (!checkAllCalleeRestored st flavor) = true
        · rw [ite_eq_left h3] at hlift; cases hlift
        · rw [ite_eq_right h3] at hlift
          have hcs : checkAllCalleeRestored st flavor = true := by
            simpa using Bool.eq_false_iff.mpr h3
          by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
          · rw [ite_eq_left h4] at hlift; cases hlift
          · rw [ite_eq_right h4] at hlift
            by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
            · rw [ite_eq_left h6] at hlift; cases hlift
            · rw [ite_eq_right h6] at hlift
              have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by
                simpa using Bool.eq_false_iff.mpr h6
              by_cases h8 : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = true
              · rw [ite_eq_left h8] at hlift; cases hlift
              · rw [ite_eq_right h8] at hlift
                have hsym_simd : symSimdSigOf m.symSimdSigs symId = (vargCount, hints.retVRegs.length) := by
                  have hf : (symSimdSigOf m.symSimdSigs symId != (vargCount, hints.retVRegs.length)) = false :=
                    Bool.eq_false_iff.mpr h8
                  simpa [bne_eq_false_iff_eq] using hf
                cases hget : m.symSigs[symId]? with
                | none => simp [hget] at hlift
                | some s =>
                  rcases s with ⟨t, ac, rc⟩
                  simp only [hget, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hsym_chk
                  obtain ⟨⟨ht_eq, hac⟩, _⟩ := hsym_chk
                  subst ht_eq; subst ac
                  simp only [hget] at hlift
                  by_cases h7 : (argCount != argCount || rc != hints.retRegs.length) = true
                  · rw [ite_eq_left h7] at hlift; cases hlift
                  · rw [ite_eq_right h7] at hlift
                    have hrc_eq : rc = hints.retRegs.length := by
                      have hf : (argCount != argCount || rc != hints.retRegs.length) = false :=
                        Bool.eq_false_iff.mpr h7
                      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
                      exact hf.2
                    subst hrc_eq
                    cases hargs : liftCallAllArgs hints.layout isSret argCount vargCount st with
                    | none => simp [hargs] at hlift
                    | some pa =>
                      rcases pa with ⟨argIds, st1⟩; simp only [hargs, bind, Option.bind, Option.some.injEq] at hlift
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                      rw [← List.append_nil delta.reverse] at hwp
                      obtain ⟨env1, _, _, hargs_ok, hterm⟩ := fnPureRun_exec prA hrev hrel hwp
                      refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                      obtain ⟨irSpec, R, hhasCall, hpre_ir, hnext⟩ := wpTerm_tailCall_unpack hterm
                      obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec hstd
                      obtain ⟨abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ :=
                        hcallees.selfTailCall_ok termOff symId argCount hints.retRegs.length irSpec
                          hhasCall hget hnone harg_le hret_le
                      rw [hsym_simd] at hpre_bridge hpost_bridge
                      dsimp only at hpre_bridge hpost_bridge
                      have hvm : valsMatchCallArgsAll (m.sretSyms.contains symId) rb argCount vargCount
                          (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) := by
                        rw [hsret_eq]; exact hargs_ok.2
                      obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                      have hrb_sp_eq : rb.sp = rb0.sp := (CalleeSavedPreservedFor.toSysv hcal).sp_eq
                      have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env1 (argIds.map (toDeBruijn st1.nextId))) ∗
                          allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                        Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                      have hpre_bupd := tailCall_remerge_bupd (pl := pl) (lay := lay) (atom := atom) (ctx := ctx)
                        hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hrb_sp_eq hvm)
                      refine Reaches.bupd_left hpre_bupd ?_
                      have hnextPc : (pl.atomAddr atom.id + BitVec.ofNat 64 termOff) + imm = pl.atomAddr atom.id := by
                        rw [BitVec.add_assoc, hzero, BitVec.add_zero]
                      refine Reaches.conseq (Entails.of_eq (show
                        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗
                          abiSpec.pre rb) ∗ (SA ∗ R) =
                        ctx ∗ regsOwn rb ∗
                          ((StackBelow rb.sp (lay.frameSize + lay.maxCalleeStack) ∗ abiSpec.pre rb) ∗ (SA ∗ R)) by
                        sep_perm)) (fun _ => Entails.rfl) ?_
                      refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                        (nextPc := pl.atomAddr atom.id) (rb' := rb)
                        (by dsimp only [evalPureInstr?]; rw [hnextPc]) ?_
                      have htail := Reaches.frame (SA ∗ R)
                        ((AbiCallOk.def_iff.mp hok) rb (lay.frameSize + lay.maxCalleeStack)
                          (by rw [hrb_sp_eq]; exact hrel.sp_align) hneed)
                      refine Reaches.bupd_post (Reaches.conseq (Entails.of_eq (by sep_perm)) (fun pc' => ?_) htail)
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun hpc' => ?_
                      rw [hpc', hx30, sepExists_sepConj_left]
                      refine sepExists_elim fun rb' => ?_
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun hcs' => ?_
                      rw [hrb_sp_eq]
                      have hpb := hpost_bridge rb rb' _ hrb_sp_eq hvm hcs'
                      have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                        (irSpec.post (envGetList env1 (argIds.map (toDeBruijn st1.nextId)))
                          (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                        (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                      refine Entails.trans (Entails.of_eq (show
                        (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                          abiSpec.post rb rb') ∗ (SA ∗ R) =
                        regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                          SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                      exact Entails.trans
                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb))))
                        hfin
    | tailBr argCount vargCount =>
      obtain ⟨ha, hb, hnone, hdec, harg_le, _⟩ := checkFnMachInst_tailBr_spec hchk
      unfold liftFnTerm at hlift; dsimp only at hlift
      cases inst with
      | br rn =>
        dsimp only at hlift
        by_cases h1 : (rn == .sp) = true
        · rw [ite_eq_left h1] at hlift; cases hlift
        · rw [ite_eq_right h1] at hlift
          by_cases h2 : (st.spOff != 0) = true
          · rw [ite_eq_left h2] at hlift; cases hlift
          · rw [ite_eq_right h2] at hlift
            have hsp0 : st.spOff = 0 := by
              simpa [bne_iff_ne] using Bool.eq_false_iff.mpr h2
            by_cases h3 : (!checkAllCalleeRestored st flavor) = true
            · rw [ite_eq_left h3] at hlift; cases hlift
            · rw [ite_eq_right h3] at hlift
              have hcs : checkAllCalleeRestored st flavor = true := by
                simpa using Bool.eq_false_iff.mpr h3
              by_cases h4 : (!decide (argCount ≤ 8) || !decide (vargCount ≤ 8)) = true
              · rw [ite_eq_left h4] at hlift; cases hlift
              · rw [ite_eq_right h4] at hlift
                by_cases h6 : (!isStandardRetLocs hints.retRegs hints.retVRegs) = true
                · rw [ite_eq_left h6] at hlift; cases hlift
                · rw [ite_eq_right h6] at hlift
                  have hstd : isStandardRetLocs hints.retRegs hints.retVRegs = true := by
                    simpa using Bool.eq_false_iff.mpr h6
                  cases htr : st.readReg64 hints.layout rn with
                  | none => simp [htr] at hlift
                  | some pt =>
                    rcases pt with ⟨targetId, st1⟩; simp only [htr, bind, Option.bind] at hlift
                    cases hargs : liftCallAllArgs hints.layout false argCount vargCount st1 with
                    | none => simp [hargs] at hlift
                    | some pa =>
                      rcases pa with ⟨argIds, st2⟩; simp only [hargs, Option.some.injEq] at hlift
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      have prT := fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid htr
                      have prA := liftCallAllArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hargs
                      have prTA := prT.bind prA
                      rw [← List.append_nil delta.reverse] at hwp
                      obtain ⟨env2, _, _, ⟨⟨env1, ⟨htid_lt, htid_val⟩, hpres12⟩, hargs_ok⟩, hterm⟩ :=
                        fnPureRun_exec prTA hrev hrel hwp
                      refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                      obtain ⟨irSpec, R, hhasCall, hsret, hsimd, hpre_ir, hnext⟩ := wpTerm_tailCallIndirect_unpack hterm
                      have htgt_val : envGet env2 (toDeBruijn st2.nextId targetId) = .i64 (rb.readReg64 rn) :=
                        (hpres12 targetId htid_lt).trans htid_val
                      have htgt_as64 : (envGet env2 (toDeBruijn st2.nextId targetId)).as64 = rb.readReg64 rn := by
                        rw [htgt_val]
                      rw [htgt_as64] at hhasCall
                      obtain ⟨hret_le, _, hret_match⟩ := isStandardRetLocs_spec hstd
                      have hcall_spec :
                          ∃ abiSpec : AbiSpec,
                            abiSpec.FrameX30 ∧ abiSpec.stackNeed ≤ lay.maxCalleeStack ∧
                            AbiCallOk onExit (rb.readReg64 rn) ctx abiSpec flavor ∧
                            (∀ rb' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
                              irSpec.pre argVals ⊢ abiSpec.pre rb') ∧
                            (∀ rb' rb'' argVals, valsMatchCallArgsAll irSpec.isSret rb' argCount vargCount argVals →
                              CalleeSavedPreservedFor flavor rb' rb'' →
                              abiSpec.post rb' rb'' ⊢ irSpec.post argVals
                                (readCallRetValsAll rb'' hints.retRegs.length hints.retVRegs.length)) := by
                        rcases hsimd with ⟨rfl, hvret0⟩ | ⟨hvarg, hvret⟩
                        · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩ :=
                            hcallAddr.apply_zero hhasCall harg_le hret_le
                          rw [hvret0]
                          exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
                        · obtain ⟨abiSpec, hx30, hneed, hok, hpre, hpost, _⟩ :=
                            hcallAddr (rb.readReg64 rn) argCount hints.retRegs.length irSpec hhasCall harg_le hret_le
                          rw [hvarg] at hpre hpost
                          rw [hvret] at hpost
                          exact ⟨abiSpec, hx30, hneed, hok, hpre, hpost⟩
                      obtain ⟨abiSpec, _, hneed, hok, hpre_bridge, hpost_bridge⟩ := hcall_spec
                      have hvm : valsMatchCallArgsAll irSpec.isSret rb argCount vargCount
                          (envGetList env2 (argIds.map (toDeBruijn st2.nextId))) := by
                        rw [hsret]; exact hargs_ok.2
                      obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                      have hrb_sp_eq : rb.sp = rb0.sp := (CalleeSavedPreservedFor.toSysv hcal).sp_eq
                      have hpre_ir_sa : SA ∗ P ⊢ irSpec.pre (envGetList env2 (argIds.map (toDeBruijn st2.nextId))) ∗
                          allocasUninit (allocaBaseOf lay rb0.sp) lay.allocaSizes 0 ∗ (SA ∗ R) :=
                        Entails.trans (sepConj_mono_right SA hpre_ir) (Entails.of_eq (by sep_perm))
                      have hpre_bupd := tailCall_remerge_bupd (pl := pl) (lay := lay) (atom := atom) (ctx := ctx)
                        hvalid hrel hrb_sp_eq hpre_ir_sa (hpre_bridge rb _ hvm)
                      refine Reaches.bupd_left hpre_bupd ?_
                      have htail := Reaches.frame (SA ∗ R)
                        (step_atom_tail_br (cap := lay.frameSize + lay.maxCalleeStack)
                          hctx ha hb hnone hatom_align hdec rfl
                          (by rw [hrb_sp_eq]; exact hrel.sp_align)
                          (Nat.le_trans hneed (Nat.le_add_left lay.maxCalleeStack lay.frameSize)) hok)
                      refine Reaches.bupd_post (Reaches.mono_post ?_ htail)
                      intro pc'
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun hpc' => ?_
                      rw [hpc', hx30, sepExists_sepConj_left]
                      refine sepExists_elim fun rb' => ?_
                      rw [sepConj_assoc]
                      refine pure_sepConj_elim_left fun hcs' => ?_
                      rw [hrb_sp_eq]
                      have hpb := hpost_bridge rb rb' _ hvm hcs'
                      have hfin := hTailOk rb' (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length)
                        (irSpec.post (envGetList env2 (argIds.map (toDeBruijn st2.nextId)))
                          (readCallRetValsAll rb' hints.retRegs.length hints.retVRegs.length) ∗ R)
                        (CalleeSavedPreservedFor.trans hcal hcs') (hret_match rb') (hnext _)
                      refine Entails.trans (Entails.of_eq (show
                        (regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                          abiSpec.post rb rb') ∗ (SA ∗ R) =
                        regsOwn rb' ∗ StackBelow rb0.sp (lay.frameSize + lay.maxCalleeStack) ∗
                          SA ∗ (abiSpec.post rb rb' ∗ R) by sep_perm)) ?_
                      exact Entails.trans
                        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right SA (sepConj_mono_left R hpb))))
                        hfin
      | _ => cases hlift
    | none =>
      obtain ⟨ha, hb, hnone, hdec⟩ := checkFnMachInst_none_spec hchk
      cases inst with
      | ret rn =>
        cases rn with
        | sp | xzr => simp [liftFnTerm] at hlift
        | gpr idx =>
          unfold liftFnTerm at hlift
          by_cases h30 : idx = 30#5
          · subst h30; dsimp only at hlift
            by_cases hsp : (st.spOff != 0) = true
            · simp [hsp] at hlift
            · have hsp0 : st.spOff = 0 := by
                simpa [bne_iff_ne] using Bool.eq_false_iff.mpr hsp
              simp only [Bool.eq_false_iff.mpr hsp, Bool.false_eq_true, ↓reduceIte] at hlift
              by_cases hcs : checkAllCalleeRestored st flavor = true
              · simp only [hcs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                cases hr : liftFnReadRetRegs hints.layout st hints.retRegs with
                | none => simp [hr] at hlift
                | some p =>
                  rcases p with ⟨retIds, st1⟩; simp only [hr, bind, Option.bind] at hlift
                  cases hrv : hints.retVRegs with
                  | nil =>
                    simp only [hrv, Option.some.injEq] at hlift
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                    have pr := fnReadRetRegs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hr
                    rw [← List.append_nil delta.reverse] at hwp
                    obtain ⟨env1, _, _, ⟨_, hvm⟩, hterm⟩ := fnPureRun_exec pr hrev hrel hwp
                    refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                    obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                    have hvm' : valsMatchRetLocs rb hints.retRegs hints.retVRegs
                        (envGetList env1 (retIds.map (toDeBruijn st1.nextId))) := by
                      rw [hrv]; exact hvm
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := rb0.x30) (rb' := rb) ?_ (hRetOk _ P hcal hvm' hterm)
                    dsimp only [evalPureInstr?]; change some (rb.x30, rb) = some (rb0.x30, rb); rw [hx30]
                  | cons v rest =>
                    simp only [hrv] at hlift
                    cases hvr : liftFnReadRetVRegs st1 (v :: rest) with
                    | none => simp [hvr] at hlift
                    | some retVIds =>
                      simp only [hvr, Option.some.injEq] at hlift
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                      have pr := fnReadRetRegs_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hr
                      rw [← List.append_nil delta.reverse] at hwp
                      obtain ⟨env1, hrel1, _, ⟨_, hvmG⟩, hterm⟩ := fnPureRun_exec pr hrev hrel hwp
                      refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                      obtain ⟨hx30, hcal⟩ := checkAllCalleeRestored_sound hrel hsp0 hcs
                      obtain ⟨_, hvmV⟩ := liftFnReadRetVRegs_sound hrel1 hvr
                      have hvm' : valsMatchRetLocs rb hints.retRegs hints.retVRegs
                          (envGetList env1 ((retIds ++ retVIds).map (toDeBruijn st1.nextId))) := by
                        have happ : ∀ (xs ys : List Nat),
                            envGetList env1 (xs ++ ys) = envGetList env1 xs ++ envGetList env1 ys := by
                          intro xs ys; induction xs with
                          | nil => rfl
                          | cons x xs ih => simp [envGetList, ih]
                        rw [hrv]
                        exact ⟨envGetList env1 (retIds.map (toDeBruijn st1.nextId)),
                          envGetList env1 (retVIds.map (toDeBruijn st1.nextId)),
                          by rw [List.map_append, happ], hvmG, hvmV⟩
                      refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                        (nextPc := rb0.x30) (rb' := rb) ?_ (hRetOk _ P hcal hvm' hterm)
                      dsimp only [evalPureInstr?]; change some (rb.x30, rb) = some (rb0.x30, rb); rw [hx30]
              · simp [Bool.eq_false_iff.mpr hcs] at hlift
          · cases idx using fin32_elim <;> first | exact absurd rfl h30 | simp at hlift
      | b imm =>
        unfold liftFnTerm at hlift
        cases htgt : resolveFnBranchTarget m termOff imm with
        | none => simp [htgt] at hlift
        | some tgt =>
          simp only [htgt, bind, Option.bind] at hlift
          cases hja : liftFnJumpArgs hints st tgt stackArgs with
          | none => simp [hja] at hlift
          | some p =>
            rcases p with ⟨dArgs, st1⟩; simp only [hja, Option.some.injEq] at hlift
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
            have pr := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hja
            rw [← List.append_nil delta.reverse] at hwp
            obtain ⟨env1, _, hpres01, ⟨bin, hbin, _, htrans⟩, hterm⟩ := fnPureRunAt_exec pr hrev hrel hwp
            refine wpOps_nil_reaches5 hterm fun P hterm => ?_
            obtain ⟨bTgt, hbTgt, hoffTgt⟩ := FnMachCFG.findBlockByOff_spec htgt
            obtain ⟨bin', stTgt, paramTys, hbin', hinitTgt⟩ := hInitOfMach tgt bTgt hbTgt
            rw [hbin] at hbin'; simp only [Option.some.injEq] at hbin'; subst hbin'
            obtain ⟨hrelTgt, hbupd, hsaTrans⟩ := htrans stTgt paramTys hinitTgt
            have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
              rw [pr.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
            refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupd) ?_
            refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
              (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bTgt.startOff) (rb' := rb)
              ?_ (hJumpOk tgt bTgt bin stTgt paramTys _ P hbTgt hbin hinitTgt hrelTgt
                (fun hsa0 stTgtSA hba => hsaTrans stackVals stTgtSA (hsa0.mono_env pr.nextId_le hpres01) hba) hterm)
            dsimp only [evalPureInstr?]; rw [fnAtomOff_addImm, hoffTgt]
      | bCond cond imm =>
        unfold liftFnTerm at hlift
        cases hfl : st.flags with
        | none => simp [hfl] at hlift
        | some fId =>
          simp only [hfl, bind, Option.bind] at hlift
          cases ht : resolveFnBranchTarget m termOff imm with
          | none => simp [ht] at hlift
          | some tBid =>
            simp only [ht] at hlift
            cases hf : m.findBlockByOff (termOff + 4) with
            | none => simp [hf] at hlift
            | some fBid =>
              simp only [hf] at hlift
              cases hta : liftFnJumpArgs hints st tBid stackArgs with
              | none => simp [hta] at hlift
              | some pt =>
                rcases pt with ⟨tArgs, st1⟩; simp only [hta] at hlift
                cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                | none => simp [hfa] at hlift
                | some pf =>
                  rcases pf with ⟨fArgs, st2⟩; simp only [hfa, Option.some.injEq] at hlift
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                  have pr1 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hta
                  have pr2 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hfa
                  have pr12 := pr1.bind pr2
                  rw [← List.append_nil delta.reverse] at hwp
                  obtain ⟨env2, _, hpres02, ⟨⟨env1, ⟨tBin, htBin, htBnd, htTrans⟩, hpres12⟩,
                      ⟨fBin, hfBin, _, hfTrans⟩⟩, hterm⟩ := fnPureRunAt_exec pr12 hrev hrel hwp
                  refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                  obtain ⟨hfId_lt, hfl_val⟩ := hrel.flags_ok fId hfl
                  have hfl2 : envGet env2 (toDeBruijn st2.nextId fId) = .flags rb.pstate := by
                    rw [hpres02 fId hfId_lt, hfl_val]
                  have htShift : envGetList env2 (tArgs.map (fun d => d + (st2.nextId - st1.nextId))) =
                      envGetList env1 tArgs := envGetList_shift' pr2.nextId_le hpres12 (htBnd hsa_lt)
                  obtain ⟨bT, hbT, hoffT⟩ := FnMachCFG.findBlockByOff_spec ht
                  obtain ⟨bF, hbF, hoffF⟩ := FnMachCFG.findBlockByOff_spec hf
                  obtain ⟨tBin', stT, pT, htBin', hinitT⟩ := hInitOfMach tBid bT hbT
                  rw [htBin] at htBin'; simp only [Option.some.injEq] at htBin'; subst htBin'
                  obtain ⟨fBin', stF, pF, hfBin', hinitF⟩ := hInitOfMach fBid bF hbF
                  rw [hfBin] at hfBin'; simp only [Option.some.injEq] at hfBin'; subst hfBin'
                  apply Reaches.branch_bool (ConditionHolds cond rb.pstate)
                  · intro htrue
                    have hcond : evalCond env2 (.flags cond (toDeBruijn st2.nextId fId)) = true := by
                      simp [evalCond, hfl2, htrue]
                    have hj := hterm.1 hcond; rw [htShift] at hj
                    obtain ⟨hrelT, hbupdT, hsaTransT⟩ := htTrans stT pT hinitT
                    have hpres01 : ∀ id, id < st.nextId →
                        envGet env1 (toDeBruijn st1.nextId id) = envGet env (toDeBruijn st.nextId id) := by
                      intro id hlt
                      rw [← hpres12 id (Nat.lt_of_lt_of_le hlt pr1.nextId_le), hpres02 id hlt]
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
                      rw [pr1.slots_eq]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdT) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bT.startOff) (rb' := rb)
                      ?_ (hJumpOk tBid bT tBin stT pT _ P hbT htBin hinitT hrelT
                        (fun hsa0 stTgtSA hba => hsaTransT stackVals stTgtSA (hsa0.mono_env pr1.nextId_le hpres01) hba) hj)
                    dsimp only [evalPureInstr?]; simp only [htrue, ↓reduceIte]; rw [fnAtomOff_addImm, hoffT]
                  · intro hfalse
                    have hcond : evalCond env2 (.flags cond (toDeBruijn st2.nextId fId)) = false := by
                      simp [evalCond, hfl2, hfalse]
                    obtain ⟨hrelF, hbupdF, hsaTransF⟩ := hfTrans stF pF hinitF
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
                      rw [pr12.slots_eq]; exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdF) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bF.startOff) (rb' := rb)
                      ?_ (hJumpOk fBid bF fBin stF pF _ P hbF hfBin hinitF hrelF
                        (fun hsa0 stTgtSA hba => hsaTransF stackVals stTgtSA (hsa0.mono_env pr12.nextId_le hpres02) hba)
                        (hterm.2 hcond))
                    dsimp only [evalPureInstr?]; simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; rw [fnAtomOff_add4, hoffF]
      | cbz w isNonZero rt imm =>
        unfold liftFnTerm at hlift
        cases hv : st.readRegW hints.layout w rt with
        | none => simp [hv] at hlift
        | some p0 =>
          rcases p0 with ⟨vId, st0⟩; simp only [hv, bind, Option.bind] at hlift
          cases ht : resolveFnBranchTarget m termOff imm with
          | none => simp [ht] at hlift
          | some tBid =>
            simp only [ht] at hlift
            cases hf : m.findBlockByOff (termOff + 4) with
            | none => simp [hf] at hlift
            | some fBid =>
              simp only [hf] at hlift
              cases hta : liftFnJumpArgs hints st0 tBid stackArgs with
              | none => simp [hta] at hlift
              | some pt =>
                rcases pt with ⟨tArgs, st1⟩; simp only [hta] at hlift
                cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                | none => simp [hfa] at hlift
                | some pf =>
                  rcases pf with ⟨fArgs, st2⟩; simp only [hfa, Option.some.injEq] at hlift
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                  have pr0 := (fnReadRegW_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hv).atBase (pl.atomAddr atom.id)
                  have pr1 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hta
                  have pr2 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hfa
                  have pr := (pr0.bind pr1).bind pr2
                  obtain ⟨bT, hbT, hoffT⟩ := FnMachCFG.findBlockByOff_spec ht
                  obtain ⟨bF, hbF, hoffF⟩ := FnMachCFG.findBlockByOff_spec hf
                  obtain ⟨tBin', stT, pT, htBin', hinitT⟩ := hInitOfMach tBid bT hbT
                  obtain ⟨fBin', stF, pF, hfBin', hinitF⟩ := hInitOfMach fBid bF hbF
                  let condVal := if isNonZero then (rb.readReg w rt == 0#64) != true else rb.readReg w rt == 0#64
                  rw [← List.append_nil delta.reverse] at hwp
                  obtain ⟨env2, _, hpres_all, ⟨⟨env1, ⟨⟨env0, ⟨hvId0, hvVal0⟩, hpres01⟩,
                      ⟨tBin, htBin, htBnd, htTrans⟩⟩, hpres12⟩, ⟨fBin, hfBin, _, hfTrans⟩⟩, hterm⟩ :=
                    fnPureRunAt_exec pr hrev hrel hwp
                  refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                  rw [htBin] at htBin'; simp only [Option.some.injEq] at htBin'; subst htBin'
                  rw [hfBin] at hfBin'; simp only [Option.some.injEq] at hfBin'; subst hfBin'
                  have hvId1 : vId < st1.nextId := Nat.lt_of_lt_of_le hvId0 pr1.nextId_le
                  have hsa_lt0 : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st0.nextId :=
                    fun s i hg => Nat.lt_of_lt_of_le (hsa_lt s i hg) pr0.nextId_le
                  have htShift : envGetList env2 (tArgs.map (fun d => d + (st2.nextId - st1.nextId))) =
                      envGetList env1 tArgs := envGetList_shift' pr2.nextId_le hpres12 (htBnd hsa_lt0)
                  have hcond_eq : ∀ (w' : RegWidth) (nz' : Bool), w' = w → nz' = isNonZero →
                      evalCond env2 (match w', nz' with
                        | .W64, false => Cond.eqZero64 (toDeBruijn st2.nextId vId)
                        | .W64, true  => Cond.neZero64 (toDeBruijn st2.nextId vId)
                        | .W32, false => Cond.eqZero32 (toDeBruijn st2.nextId vId)
                        | .W32, true  => Cond.neZero32 (toDeBruijn st2.nextId vId)) = condVal := by
                    intro w' nz' hw' hnz'; subst hw'; subst hnz'
                    cases w' <;> cases nz'
                    · have hv2 : envGet env2 (toDeBruijn st2.nextId vId) = .i32 (rb.readReg32 rt) :=
                        (hpres12 vId hvId1).trans ((hpres01 vId hvId0).trans hvVal0)
                      have hz : ((rb.readReg32 rt).zeroExtend 64 == 0#64) = (rb.readReg32 rt == 0#32) := by
                        by_cases h0 : rb.readReg32 rt = 0#32
                        · rw [h0]; decide
                        · have hne : (rb.readReg32 rt).zeroExtend 64 ≠ 0#64 := by
                            intro he; apply h0; have := congrArg (BitVec.truncate 32) he; simpa using this
                          rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h0]
                      simp [evalCond, hv2, condVal, MachineRegs.readReg, hz]
                    · have hv2 : envGet env2 (toDeBruijn st2.nextId vId) = .i32 (rb.readReg32 rt) :=
                        (hpres12 vId hvId1).trans ((hpres01 vId hvId0).trans hvVal0)
                      have hz : ((rb.readReg32 rt).zeroExtend 64 == 0#64) = (rb.readReg32 rt == 0#32) := by
                        by_cases h0 : rb.readReg32 rt = 0#32
                        · rw [h0]; decide
                        · have hne : (rb.readReg32 rt).zeroExtend 64 ≠ 0#64 := by
                            intro he; apply h0; have := congrArg (BitVec.truncate 32) he; simpa using this
                          rw [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr h0]
                      simp [evalCond, hv2, condVal, MachineRegs.readReg, bne, hz]
                    · have hv2 : envGet env2 (toDeBruijn st2.nextId vId) = .i64 (rb.readReg64 rt) :=
                        (hpres12 vId hvId1).trans ((hpres01 vId hvId0).trans hvVal0)
                      simp [evalCond, hv2, condVal, MachineRegs.readReg]
                    · have hv2 : envGet env2 (toDeBruijn st2.nextId vId) = .i64 (rb.readReg64 rt) :=
                        (hpres12 vId hvId1).trans ((hpres01 vId hvId0).trans hvVal0)
                      simp [evalCond, hv2, condVal, MachineRegs.readReg, bne]
                  apply Reaches.branch_bool condVal
                  · intro htrue
                    have hj := hterm.1 ((hcond_eq w isNonZero rfl rfl).trans htrue)
                    rw [htShift] at hj
                    obtain ⟨hrelT, hbupdT, hsaTransT⟩ := htTrans stT pT hinitT
                    have hpres_st_1 : ∀ id, id < st.nextId →
                        envGet env1 (toDeBruijn st1.nextId id) = envGet env (toDeBruijn st.nextId id) := by
                      intro id hlt
                      rw [← hpres12 id (Nat.lt_of_lt_of_le hlt (Nat.le_trans pr0.nextId_le pr1.nextId_le)),
                        hpres_all id hlt]
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
                      rw [pr1.slots_eq, pr0.slots_eq]; exact framePrivateOwn_mono_env hpres_st_1 hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdT) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bT.startOff) (rb' := rb)
                      ?_ (hJumpOk tBid bT tBin stT pT _ P hbT htBin hinitT hrelT
                        (fun hsa0 stTgtSA hba => hsaTransT stackVals stTgtSA
                          (hsa0.mono_env (Nat.le_trans pr0.nextId_le pr1.nextId_le) hpres_st_1) hba) hj)
                    change some (if condVal then _ else _, rb) = _
                    simp only [htrue, ↓reduceIte]; rw [fnAtomOff_addImm, hoffT]
                  · intro hfalse
                    obtain ⟨hrelF, hbupdF, hsaTransF⟩ := hfTrans stF pF hinitF
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
                      rw [pr.slots_eq]; exact framePrivateOwn_mono_env hpres_all hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdF) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bF.startOff) (rb' := rb)
                      ?_ (hJumpOk fBid bF fBin stF pF _ P hbF hfBin hinitF hrelF
                        (fun hsa0 stTgtSA hba => hsaTransF stackVals stTgtSA (hsa0.mono_env pr.nextId_le hpres_all) hba)
                        (hterm.2 ((hcond_eq w isNonZero rfl rfl).trans hfalse)))
                    change some (if condVal then _ else _, rb) = _
                    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; rw [fnAtomOff_add4, hoffF]
      | tbz _ isNonZero rt bit imm =>
        unfold liftFnTerm at hlift
        cases hv : st.readReg64 hints.layout rt with
        | none => simp [hv] at hlift
        | some p0 =>
          rcases p0 with ⟨vId, st0⟩; simp only [hv, bind, Option.bind] at hlift
          cases ht : resolveFnBranchTarget m termOff imm with
          | none => simp [ht] at hlift
          | some tBid =>
            simp only [ht] at hlift
            cases hf : m.findBlockByOff (termOff + 4) with
            | none => simp [hf] at hlift
            | some fBid =>
              simp only [hf] at hlift
              cases hta : liftFnJumpArgs hints st0 tBid stackArgs with
              | none => simp [hta] at hlift
              | some pt =>
                rcases pt with ⟨tArgs, st1⟩; simp only [hta] at hlift
                cases hfa : liftFnJumpArgs hints st1 fBid stackArgs with
                | none => simp [hfa] at hlift
                | some pf =>
                  rcases pf with ⟨fArgs, st2⟩; simp only [hfa, Option.some.injEq] at hlift
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hlift
                  have pr0 := (fnReadReg64_run (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hvalid hv).atBase (pl.atomAddr atom.id)
                  have pr1 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hta
                  have pr2 := liftFnJumpArgs_run (pl := pl) (callees := callees) (rb0 := rb0) (atomBase := pl.atomAddr atom.id) (rb := rb) hvalid hall64 hfa
                  have pr := (pr0.bind pr1).bind pr2
                  obtain ⟨bT, hbT, hoffT⟩ := FnMachCFG.findBlockByOff_spec ht
                  obtain ⟨bF, hbF, hoffF⟩ := FnMachCFG.findBlockByOff_spec hf
                  obtain ⟨tBin', stT, pT, htBin', hinitT⟩ := hInitOfMach tBid bT hbT
                  obtain ⟨fBin', stF, pF, hfBin', hinitF⟩ := hInitOfMach fBid bF hbF
                  let condVal := (rb.readReg64 rt).getLsbD bit == isNonZero
                  rw [← List.append_nil delta.reverse] at hwp
                  obtain ⟨env2, _, hpres_all, ⟨⟨env1, ⟨⟨env0, ⟨hvId0, hvVal0⟩, hpres01⟩,
                      ⟨tBin, htBin, htBnd, htTrans⟩⟩, hpres12⟩, ⟨fBin, hfBin, _, hfTrans⟩⟩, hterm⟩ :=
                    fnPureRunAt_exec pr hrev hrel hwp
                  refine wpOps_nil_reaches5 hterm fun P hterm => ?_
                  rw [htBin] at htBin'; simp only [Option.some.injEq] at htBin'; subst htBin'
                  rw [hfBin] at hfBin'; simp only [Option.some.injEq] at hfBin'; subst hfBin'
                  have hvId1 : vId < st1.nextId := Nat.lt_of_lt_of_le hvId0 pr1.nextId_le
                  have hsa_lt0 : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st0.nextId :=
                    fun s i hg => Nat.lt_of_lt_of_le (hsa_lt s i hg) pr0.nextId_le
                  have hv2 : envGet env2 (toDeBruijn st2.nextId vId) = .i64 (rb.readReg64 rt) := by
                    rw [hpres12 vId hvId1, hpres01 vId hvId0]; exact hvVal0
                  have htShift : envGetList env2 (tArgs.map (fun d => d + (st2.nextId - st1.nextId))) =
                      envGetList env1 tArgs := envGetList_shift' pr2.nextId_le hpres12 (htBnd hsa_lt0)
                  have hcond_eq : ∀ (nz' : Bool), nz' = isNonZero →
                      evalCond env2 (match nz' with
                        | false => Cond.bitZero64 (toDeBruijn st2.nextId vId) bit
                        | true  => Cond.bitOne64 (toDeBruijn st2.nextId vId) bit) = condVal := by
                    intro nz' hnz'; subst hnz'
                    cases nz' <;> simp [evalCond, hv2, condVal]
                  apply Reaches.branch_bool condVal
                  · intro htrue
                    have hj := hterm.1 ((hcond_eq isNonZero rfl).trans htrue)
                    rw [htShift] at hj
                    obtain ⟨hrelT, hbupdT, hsaTransT⟩ := htTrans stT pT hinitT
                    have hpres_st_1 : ∀ id, id < st.nextId →
                        envGet env1 (toDeBruijn st1.nextId id) = envGet env (toDeBruijn st.nextId id) := by
                      intro id hlt
                      rw [← hpres12 id (Nat.lt_of_lt_of_le hlt (Nat.le_trans pr0.nextId_le pr1.nextId_le)),
                        hpres_all id hlt]
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots (pl.atomAddr atom.id) := by
                      rw [pr1.slots_eq, pr0.slots_eq]; exact framePrivateOwn_mono_env hpres_st_1 hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdT) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bT.startOff) (rb' := rb)
                      ?_ (hJumpOk tBid bT tBin stT pT _ P hbT htBin hinitT hrelT
                        (fun hsa0 stTgtSA hba => hsaTransT stackVals stTgtSA
                          (hsa0.mono_env (Nat.le_trans pr0.nextId_le pr1.nextId_le) hpres_st_1) hba) hj)
                    change some (if condVal then _ else _, rb) = _
                    simp only [htrue, ↓reduceIte]; rw [fnAtomOff_addImm, hoffT]
                  · intro hfalse
                    obtain ⟨hrelF, hbupdF, hsaTransF⟩ := hfTrans stF pF hinitF
                    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots (pl.atomAddr atom.id) ⊢
                        framePrivateOwn pl lay rb0 env2 st2.nextId st2.slots (pl.atomAddr atom.id) := by
                      rw [pr.slots_eq]; exact framePrivateOwn_mono_env hpres_all hrel.slots_wf
                    refine reaches_framePriv_bupd (Entails.trans hpriv_mono hbupdF) ?_
                    refine step_atom_pure_noReloc hctx ha hb hnone hatom_align hdec
                      (nextPc := pl.atomAddr atom.id + BitVec.ofNat 64 bF.startOff) (rb' := rb)
                      ?_ (hJumpOk fBid bF fBin stF pF _ P hbF hfBin hinitF hrelF
                        (fun hsa0 stTgtSA hba => hsaTransF stackVals stTgtSA (hsa0.mono_env pr.nextId_le hpres_all) hba)
                        (hterm.2 ((hcond_eq isNonZero rfl).trans hfalse)))
                    change some (if condVal then _ else _, rb) = _
                    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]; rw [fnAtomOff_add4, hoffF]
      | _ => simp [liftFnTerm] at hlift

theorem liftFnTerm_stack_sound_tail_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {flavor : AbiFlavor}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hsa_lt : ∀ (sidx id : Nat), (stackArgs[sidx]?).join = some id → id < st.nextId)
    (hlift : liftFnTerm m hints st termOff term? flavor stackArgs = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      (StackArgsRel hints.layout stackVals stackArgs st.nextId env →
        ∀ stTgtSA, blockStackArgs hints.layout bin = some stTgtSA →
          StackArgsRel hints.layout stackVals stTgtSA stTgt.nextId args.reverse) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ Q) ⊢
        |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post :=
  liftFnTerm_stack_sound_tail_sp_on hvalid hall64 hctx hatom_align (hcallees.toOn (fun _ => True))
    hcallAddr hchk hchkSym hsa_lt hlift hrev hrel hwp
    hInitOfMach hJumpOk hRetOk hTailOk (fun _ _ _ => trivial)

/-- Backwards-compatible `liftFnTerm_sound_tail_sp` (`stackArgs = []`). -/
theorem liftFnTerm_sound_tail_sp {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTailSp onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) rb0.sp m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hlift : liftFnTerm m hints st termOff term? flavor = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ Q) ⊢
        |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post := by
  have heq : ∀ Q, stackArgsOwn rb0.sp .discarded [] ∗ Q = Q :=
    fun Q => by rw [stackArgsOwn_nil, emp_sepConj]
  rw [← heq P]
  exact liftFnTerm_stack_sound_tail_sp (dq := .discarded) (stackVals := []) (stackArgs := [])
    hvalid hall64 hctx hatom_align hcallees hcallAddr hchk hchkSym
    (fun _ _ h => by simp at h) hlift hrev hrel hwp hInitOfMach
    (fun bid b bin stTgt paramTys args P' hb hbin hinit hrelTgt _ hj => by
      rw [heq P']; exact hJumpOk bid b bin stTgt paramTys args P' hb hbin hinit hrelTgt hj)
    (fun retVals P' hcal hvm hr => by
      rw [heq P']; exact hRetOk retVals P' hcal hvm hr)
    (fun rb' retVals Q hcal hvm hnext => by
      rw [heq Q]; exact hTailOk rb' retVals Q hcal hvm hnext)

/-- Backwards-compatible wrapper for `liftFnTerm_sound_tail_sp` accepting `CalleeAbiEnvTail`. -/
theorem liftFnTerm_sound_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnvTail onExit atom pl ctx hints.layout.maxCalleeStack (hints.layout.frameSize + hints.layout.maxCalleeStack) m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hlift : liftFnTerm m hints st termOff term? flavor = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ Q) ⊢
        |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnTerm_sound_tail_sp hvalid hall64 hctx hatom_align (hcallees.toSp _ _)
    hcallAddr hchk hchkSym hlift hrev hrel hwp hInitOfMach hJumpOk hRetOk hTailOk

/-- Wrapper for `liftFnTerm_sound_tail` accepting `CalleeAbiEnv` with a view-shift (`|==>`) tail-return obligation. -/
theorem liftFnTerm_sound_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hlift : liftFnTerm m hints st termOff term? flavor = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ Q) ⊢
        |==> post rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnTerm_sound_tail hvalid hall64 hctx hatom_align (hcallees.toTail (Nat.le_add_left _ _))
    hcallAddr hchk hchkSym hlift hrev hrel hwp hInitOfMach hJumpOk hRetOk hTailOk

/-- Backwards-compatible wrapper for `liftFnTerm_sound_tail` accepting `CalleeAbiEnv`. -/
theorem liftFnTerm_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {m : FnMachCFG} {hints : FnHints} {callees : CalleeEnv} {flavor : AbiFlavor}
    {st stEnd : FnLiftState} {termOff : Nat} {term? : Option FnMachInst} {irTerm : Term}
    {delta : List Op} {env : List Val} {rb0 rb : MachineRegs} {P : SepProp}
    {post : BitVec 64 → SepProp}
    {onJump : BlockId → List Val → SepProp → Prop}
    {onRet onTailRet : List Val → SepProp → Prop} {allowGot : Bool}
    (hvalid : hints.layout.checkValid = true)
    (hall64 : hints.allBlockIn64 = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms flavor m.symSimdSigs)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr flavor)
    (hchk : (match term? with | none => true | some t => checkFnMachInst atom termOff t allowGot) = true)
    (hchkSym : (match (generalizing := false) term? with | none => true | some t => checkFnMachInstSym m.symSigs t m.sretSyms (some atom.id) m.symSimdSigs) = true)
    (hlift : liftFnTerm m hints st termOff term? flavor = some (irTerm, stEnd))
    (hrev : stEnd.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl hints.layout rb0 st env rb (pl.atomAddr atom.id))
    (hwp : wpOps callees (allocaBaseOf hints.layout rb0.sp) delta.reverse env P
      (fun env' P' => wpTerm callees onJump onRet irTerm env' P'
        hints.layout.allocaSizes (allocaBaseOf hints.layout rb0.sp) onTailRet))
    (hInitOfMach : ∀ (bid : Nat) (b : FnMachBlock), m.blocks[bid]? = some b →
      ∃ bin stTgt paramTys, hints.blockIns[bid]? = some bin ∧
        initFnBlockState hints.layout bin = some (stTgt, paramTys))
    (hJumpOk : ∀ bid b bin stTgt paramTys args P',
      m.blocks[bid]? = some b →
      hints.blockIns[bid]? = some bin →
      initFnBlockState hints.layout bin = some (stTgt, paramTys) →
      FnStateRel pl hints.layout rb0 stTgt args.reverse rb (pl.atomAddr atom.id) →
      onJump bid args P' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 b.startOff)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 args.reverse stTgt.nextId stTgt.slots (pl.atomAddr atom.id) ∗ P') post)
    (hRetOk : ∀ retVals P',
      CalleeSavedPreservedFor flavor rb0 rb →
      valsMatchRetLocs rb hints.retRegs hints.retVRegs retVals →
      onRet retVals P' →
      Reaches onExit rb0.x30
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
          framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P') post)
    (hTailOk : ∀ (rb' : MachineRegs) (retVals : List Val) (Q : SepProp),
      CalleeSavedPreservedFor flavor rb0 rb' →
      valsMatchRetLocs rb' hints.retRegs hints.retVRegs retVals →
      (if hints.layout.allocaSizes.isEmpty then onRet retVals Q else onTailRet retVals Q) →
      (regsOwn rb' ∗ StackBelow rb0.sp (hints.layout.frameSize + hints.layout.maxCalleeStack) ∗ Q) ⊢
        post rb0.x30) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 termOff)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 hints.layout.frameSize) hints.layout.maxCalleeStack ∗
        framePrivateOwn pl hints.layout rb0 env st.nextId st.slots (pl.atomAddr atom.id) ∗ P) post :=
  liftFnTerm_sound_tail hvalid hall64 hctx hatom_align (hcallees.toTail (Nat.le_add_left _ _))
    hcallAddr hchk hchkSym hlift hrev hrel hwp hInitOfMach hJumpOk hRetOk
    (fun rb' retVals Q hcs hvm h => Entails.trans (hTailOk rb' retVals Q hcs hvm h) (bupd_intro _))

end VDec.Lift
