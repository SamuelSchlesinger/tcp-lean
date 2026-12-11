/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.V2.WP
public import ProofLib.VDec.V2.SoundGeneric
public import ProofLib.VDec.Lift.FnSound

/-!
# VDec V2 Soundness Bridge (`ProofLib.VDec.V2.Sound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**:
  - Bridges VDec V2's `SepProp`-valued weakest precondition (`wpOps`, `wpTerm`, `wpBlock`, `FnV2Ok`)
    to V1 `VDec.IR.IRReaches` + `liftFnAtom_sound_tail_gotAt_sp_on`.
  - Eliminates manual `CalleeAbiEnv`, `FnAbiBridge`, `AbiSpec`, `FrameX16`, `FrameX30`, and
    `veneerAt = none` boilerplate: `v2CalleeEnv` and `v2FnAbiBridge` are constructed universally
    from `CallSpec`, `FnSpecAt`, and `AtomVeneersLoaded`.
-/

public section

set_option autoImplicit false

namespace VDec.V2

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.IPM AtomSep.ObjLink AtomSep.ABI.V2
  VDec.IR VDec.Lift

/-! ## 1. Concrete Function Configuration & Static ABI Checkers -/

/-- Resolve `SymId` index into `m.symSigs` to its `pl.targetBase`. -/
@[expose] def symAddrOfSigs (pl : LinkPlacement)
    (symSigs : List (TargetRef × Nat × Nat)) (symId : SymId) : BitVec 64 :=
  match symSigs[symId]? with
  | some (tgt, _, _) => pl.targetBase tgt
  | none => 0#64

/-- Resolve `SymId` index into `m.symSigs` to its `(argCount, retCount)` pair. -/
@[expose] def symSigOfSigs (symSigs : List (TargetRef × Nat × Nat))
    (symId : SymId) : Option (Nat × Nat) :=
  match symSigs[symId]? with
  | some (_, ac, rc) => some (ac, rc)
  | none => none

/-- Construct the canonical `CallCfg` for lifted machine CFG `m` and hints `hints` under `pl`. -/
@[expose] def CallCfg.ofFn (pl : LinkPlacement) (m : FnMachCFG) (hints : FnHints)
    (maxCalleeStack : Nat := hints.layout.maxCalleeStack)
    (flavor : AbiFlavor := .sysv) : CallCfg where
  symAddr        := symAddrOfSigs pl m.symSigs
  symSig?        := symSigOfSigs m.symSigs
  maxCalleeStack := maxCalleeStack
  maxTailStack   := hints.layout.frameSize + maxCalleeStack
  sretSyms       := m.sretSyms
  flavor         := flavor
  retCount       := hints.retRegs.length
  symSimdSig     := symSimdSigOf m.symSimdSigs
  vretCount      := hints.retVRegs.length

/-- Convert a V2 `RegLoc` to the corresponding V1 entry `(Loc × Ty)` hint. -/
@[expose, reducible] def regLocToEntryLoc : RegLoc → Loc × Ty
  | .x i  => (.gpr (BitVec.ofNat 5 i.val), .i64)
  | .sret => (.gpr 8#5, .i64)
  | .v i  => (.vreg (BitVec.ofNat 5 i.val), .v128)

/-- Decidable check that `m.symSigs` contains no weak symbol references. -/
@[expose] def allSigsStrong (symSigs : List (TargetRef × Nat × Nat)) : Bool :=
  symSigs.all fun (t, _, _) =>
    match t with
    | .sym _ true => false
    | _ => true

theorem allSigsStrong_ok {pl : LinkPlacement} {symSigs : List (TargetRef × Nat × Nat)}
    (h : allSigsStrong symSigs = true) :
    ∀ p ∈ symSigs, pl.isUndefWeakTarget p.1 = false := by
  unfold allSigsStrong at h
  rw [List.all_eq_true] at h
  intro p hp
  have hp' := h p hp
  rcases p with ⟨t, _, _⟩
  cases t with
  | atom _ _ => rfl
  | sym name weak =>
    cases weak
    · rfl
    · simp at hp'

/-- Stack-budget-independent ABI shape check certifying that `(argLocs, retLocs)` agrees with
    `(m, hints, fn)` at entry/exit (including FP/SIMD `v0..v7` return locations). Decidable even
    when `sig.stackNeed` is symbolic. -/
@[expose] def checkFnCallSpecShape (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (argLocs retLocs : List RegLoc) : Bool :=
  hints.allBlockIn64 &&
  (fn.allocas == hints.layout.allocaSizes) &&
  isStandardRetLocs hints.retRegs hints.retVRegs &&
  (retLocs == RegLoc.gprs hints.retRegs.length ++ RegLoc.simds hints.retVRegs.length) &&
  match hints.blockIns[m.entry]? with
  | some entryBin => argLocs.map regLocToEntryLoc == entryBin.ssaLocs
  | none => false

/-- Unified decidable check certifying that `spec.sig` matches `(m, hints, fn)` at entry/exit. -/
@[expose] def checkFnCallSpec (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (sig : CallSig) : Bool :=
  ({ hints.layout with maxCalleeStack := sig.stackNeed - hints.layout.frameSize }).allAllocasNonNull &&
  decide (hints.layout.frameSize ≤ sig.stackNeed) &&
  checkFnCallSpecShape m hints fn sig.argLocs sig.retLocs

/-! ## 2. V2→V1 Call Environment & `ClosedWP` Reification -/

/-- `V2WorldBridge` linking `arm64V2Arch` to `arm64VDecWorld`. -/
instance instV2WorldBridgeArm64 : V2WorldBridge arm64VDecWorld arm64V2Arch where
  entails_eq       := rfl
  emp_eq           := rfl
  pure_eq          := rfl
  sepConj_eq       := rfl
  sepExists_eq     := fun _ => rfl
  bupd_eq          := rfl
  ptsTo_eq         := rfl
  ptsToUninit_eq   := rfl
  exclFuel_eq      := rfl
  allocasUninit_eq := fun ab allocas idx => (allocasUninitW_arm64_eq ab allocas idx).symm

/-- Canonical `IRCallSpec` wrapper for a direct V2 `CallSpec` at `target`. -/
@[expose] def v2IrSpec (onExit : ProcessOutcome → Prop) (target : BitVec 64)
    (spec : CallSpec) (vargCount vretCount : Nat := 0) : IRCallSpec where
  pre argVals := FnSpecAt onExit target spec ∗ spec.pre (abiValsOfVals argVals)
  post argVals retVals := spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)
  vargCount := vargCount
  vretCount := vretCount

abbrev isI64Val : Val → Bool := isI64ValG

abbrev isV128Val : Val → Bool := isV128ValG

/-- Decidable check corresponding to `retValsValid rc vrc retVals`.
    Reduces definitionally to `(retVals.length == rc) && retVals.all isI64Val` when `vrc = 0`. -/
abbrev validRetValsBool (rc vrc : Nat) (retVals : List Val) : Bool :=
  validRetValsBoolG rc vrc retVals

/-- Decidable check for indirect call argument length and trailing `.v128` SIMD arguments. -/
abbrev validCallArgsBool (acIr vac : Nat) (argVals : List Val) : Bool :=
  validCallArgsBoolG acIr vac argVals

/-- Expected return-list shape (`retCount` `.i64` words followed by `vretCount` `.v128` vectors)
    for `CallCfg`. -/
abbrev CallCfg.validRets (cfg : CallCfg) (retVals : List Val) : Bool :=
  validRetsG arm64V2Arch cfg retVals

private theorem allI64_iff_all :
    ∀ vs : List Val,
      vs.all isI64Val = true ↔ (∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x) :=
  allI64G_iff_all

private theorem allV128_iff_all :
    ∀ vs : List Val,
      vs.all isV128Val = true ↔ (∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q) :=
  allV128G_iff_all

private theorem validRetValsBool_iff {rc vrc : Nat} {rv : List Val} :
    validRetValsBool rc vrc rv = true ↔ retValsValid rc vrc rv :=
  validRetValsBoolG_iff

private theorem validCallArgsBool_iff {acIr vac : Nat} {argVals : List Val} :
    validCallArgsBool acIr vac argVals = true ↔
    (argVals.length = acIr ∧ callVArgsValid acIr vac argVals) :=
  validCallArgsBoolG_iff

private theorem validRets_iff {cfg : CallCfg} {rv : List Val} :
    cfg.validRets rv = true ↔ retValsValid cfg.retCount cfg.vretCount rv :=
  validRetValsBoolG_iff

/-- Address-indexed indirect-call postcondition checking expected arity & GPR/SIMD return shape. -/
@[expose] def v2CallPostAddr (spec : CallSpec) (acIr rc : Nat)
    (argVals retVals : List Val) (vac vrc : Nat := 0) : SepProp :=
  if validCallArgsBool acIr vac argVals && validRetValsBool rc vrc retVals then
    spec.post (abiValsOfVals argVals) (abiValsOfVals retVals)
  else
    ∃ₛ R : SepProp, R

/-- Canonical `IRCallSpec` wrapper for an indirect V2 `CallSpec` at `target`. -/
@[expose] def v2IrSpecAddr (onExit : ProcessOutcome → Prop) (target : BitVec 64)
    (acIr rc : Nat) (spec : CallSpec) (isSret : Bool := false)
    (vac vrc : Nat := 0) : IRCallSpec where
  pre argVals :=
    ⌜argVals.length = acIr ∧ callVArgsValid acIr vac argVals⌝ ∗
    FnSpecAt onExit target spec ∗ spec.pre (abiValsOfVals argVals)
  post argVals retVals := v2CallPostAddr spec acIr rc argVals retVals vac vrc
  isSret := isSret
  vargCount := vac
  vretCount := vrc

/-- Universal V2 `CalleeEnv` backed by `FnSpecAt` in the caller's separation-logic state. -/
@[expose] def v2CalleeEnv (onExit : ProcessOutcome → Prop) (cfg : CallCfg) : CalleeEnv where
  symAddr := cfg.symAddr
  hasCall symId irSpec :=
    ∃ (spec : CallSpec) (argCount retCount : Nat),
      (match cfg.symSig? symId with | some p => p = (argCount, retCount) | none => True) ∧
      spec.sig.fitsCall (cfg.sretSyms.contains symId) argCount retCount
        cfg.maxCalleeStack cfg.flavor (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2 = true ∧
      irSpec = v2IrSpec onExit (cfg.symAddr symId) spec
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2
  hasCallAddr target irSpec :=
    ∃ (spec : CallSpec) (isSret : Bool) (nGprArgs retCount vargCount vretCount : Nat),
      spec.sig.fitsCall isSret nGprArgs retCount cfg.maxCalleeStack cfg.flavor
        vargCount vretCount = true ∧
      irSpec = v2IrSpecAddr onExit target
        ((if isSret then nGprArgs + 1 else nGprArgs) + vargCount) retCount spec
        isSret vargCount vretCount
  hasTailCall symId irSpec :=
    ∃ (spec : CallSpec) (argCount retCount : Nat),
      (match cfg.symSig? symId with | some p => p = (argCount, retCount) | none => True) ∧
      spec.sig.fitsCall (cfg.sretSyms.contains symId) argCount retCount
        (max cfg.maxCalleeStack cfg.maxTailStack) cfg.flavor
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2 = true ∧
      irSpec = v2IrSpec onExit (cfg.symAddr symId) spec
        (cfg.symSimdSig symId).1 (cfg.symSimdSig symId).2
  hasCall_to_tail := fun symId irSpec ⟨spec, ac, rc, hsig, hfits, hir⟩ => by
    refine ⟨spec, ac, rc, hsig, ?_, hir⟩
    unfold CallSig.fitsCall at hfits ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits ⊢
    exact ⟨⟨hfits.1.1, Nat.le_trans hfits.1.2 (Nat.le_max_left _ _)⟩, hfits.2⟩

private theorem checkCall_hasCall {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {sym : SymId} {nIrArgs retCount vretCount : Nat} {spec : CallSpec}
    (hchk : cfg.checkCall (some sym) nIrArgs retCount spec.sig false
      (cfg.symSimdSig sym).1 vretCount = true) :
    (v2CalleeEnv onExit cfg).hasCall sym
      (v2IrSpec onExit (cfg.symAddr sym) spec (cfg.symSimdSig sym).1 vretCount) := by
  unfold CallCfg.checkCall at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hvretEq⟩, hsymSig⟩, hfits⟩
  let sretOff := if cfg.sretSyms.contains sym then 1 else 0
  let nGprArgs := nIrArgs - sretOff - (cfg.symSimdSig sym).1
  refine ⟨spec, nGprArgs, retCount, ?_, hfits, ?_⟩
  · cases hss : cfg.symSig? sym with
    | none => trivial
    | some p =>
      simp only [symSigMatches, hss, Bool.and_eq_true, beq_iff_eq] at hsymSig
      exact Prod.ext hsymSig.1 hsymSig.2
  · simp [hvretEq]

private theorem checkTailCall_hasTailCall {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {sym : SymId} {nIrArgs retCount vretCount : Nat} {spec : CallSpec}
    (hchk : cfg.checkTailCall sym nIrArgs retCount spec.sig (cfg.symSimdSig sym).1 vretCount = true) :
    (v2CalleeEnv onExit cfg).hasTailCall sym
      (v2IrSpec onExit (cfg.symAddr sym) spec (cfg.symSimdSig sym).1 vretCount) := by
  unfold CallCfg.checkTailCall at hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, _⟩, hvretEq⟩, hsymSig⟩, hfits⟩
  let sretOff := if cfg.sretSyms.contains sym then 1 else 0
  let nGprArgs := nIrArgs - sretOff - (cfg.symSimdSig sym).1
  refine ⟨spec, nGprArgs, retCount, ?_, hfits, ?_⟩
  · cases hss : cfg.symSig? sym with
    | none => trivial
    | some p =>
      simp only [symSigMatches, hss, Bool.and_eq_true, beq_iff_eq] at hsymSig
      exact Prod.ext hsymSig.1 hsymSig.2
  · simp [hvretEq]

private theorem checkCall_hasCallAddr {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {target : BitVec 64} {nIrArgs retCount vargCount vretCount : Nat}
    {spec : CallSpec} {isSret : Bool}
    (hchk : cfg.checkCall none nIrArgs retCount spec.sig isSret vargCount vretCount = true) :
    (v2CalleeEnv onExit cfg).hasCallAddr target
      (v2IrSpecAddr onExit target nIrArgs retCount spec isSret vargCount vretCount) := by
  unfold CallCfg.checkCall at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hle, hfits⟩
  let sretOff := if isSret then 1 else 0
  let nGprArgs := nIrArgs - sretOff - vargCount
  refine ⟨spec, isSret, nGprArgs, retCount, vargCount, vretCount, hfits, ?_⟩
  have hlen : (if isSret then nGprArgs + 1 else nGprArgs) + vargCount = nIrArgs := by
    cases isSret <;> simp only [sretOff, nGprArgs, ↓reduceIte, Bool.false_eq_true] at hle ⊢ <;> omega
  rw [hlen]

private theorem v2CalleeEnvG_to_arm64 {onExit : ProcessOutcome → Prop} {cfg : CallCfg} :
    (∀ sym s, (v2CalleeEnvG arm64V2Arch onExit cfg).hasCall sym s →
      (v2CalleeEnv onExit cfg).toW.hasCall sym s) ∧
    (∀ tgt s, (v2CalleeEnvG arm64V2Arch onExit cfg).hasCallAddr tgt s →
      (v2CalleeEnv onExit cfg).toW.hasCallAddr tgt s) ∧
    (∀ sym s, (v2CalleeEnvG arm64V2Arch onExit cfg).hasTailCall sym s →
      (v2CalleeEnv onExit cfg).toW.hasTailCall sym s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro sym s ⟨spec, nIrArgs, retCount, vretCount, hchk, hs⟩
    subst hs
    exact checkCall_hasCall (onExit := onExit) (cfg := cfg) (sym := sym)
      (nIrArgs := nIrArgs) (retCount := retCount) (vretCount := vretCount) (spec := spec) hchk
  · intro tgt s ⟨spec, isSret, nIrArgs, retCount, vargCount, vretCount, hchk, hs⟩
    subst hs
    exact checkCall_hasCallAddr (onExit := onExit) (cfg := cfg) (target := tgt)
      (nIrArgs := nIrArgs) (retCount := retCount) (vargCount := vargCount)
      (vretCount := vretCount) (spec := spec) (isSret := isSret) hchk
  · intro sym s ⟨spec, nIrArgs, retCount, vretCount, hchk, hs⟩
    subst hs
    exact checkTailCall_hasTailCall (onExit := onExit) (cfg := cfg) (sym := sym)
      (nIrArgs := nIrArgs) (retCount := retCount) (vretCount := vretCount) (spec := spec) hchk

/-! ## 3. Soundness of `wpOps` and `wpBlock` into `VDec.IR` (via `SoundGeneric`) -/

/-- Lift any V2 `wpOps` derivation into V1 `VDec.IR.wpOps` for any structurally-closed
    continuation `k`. -/
theorem wpOps_sound {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P : SepProp}
    {K : List Val → SepProp → Prop}
    {K2 : List Val → SepProp}
    (hconseq : ∀ {env' A B}, (A ⊢ B) → K env' B → K env' A)
    (hbupd : ∀ {env' A}, K env' A → K env' (|==> A))
    (hpure : ∀ {env'} {φ : Prop} {A}, (φ → K env' A) → K env' (⌜φ⌝ ∗ A))
    (hex : ∀ {env'} {f : SepProp → SepProp}, (∀ x, K env' (f x)) → K env' (∃ₛ x, f x))
    (huninit : ∀ (env' : List Val) (addr : BitVec 64) (len : Nat) (R : SepProp),
      (∀ bs : List (BitVec 8), bs.length = len → K env' (ptsTo addr .full bs ∗ R)) →
      K env' (ptsToUninit addr len ∗ R))
    (hcont : ∀ env' P', (P' ⊢ K2 env') → K env' P')
    (hwp : P ⊢ wpOps onExit cfg allocaBase ops env K2) :
    VDec.IR.wpOps (v2CalleeEnv onExit cfg) allocaBase ops env P K := by
  have hw := wpOpsG_soundW (W := arm64VDecWorld) (A := arm64V2Arch) (envCtx := onExit) (cfg := cfg) (K := K)
    hconseq hbupd hpure hex (fun env' addr len R h => huninit env' addr len R h) hcont hwp
  have hmono := wpOpsW_mono_callees (c1 := v2CalleeEnvG (W := arm64VDecWorld) arm64V2Arch onExit cfg)
    (c2 := (v2CalleeEnv onExit cfg).toW) rfl
    v2CalleeEnvG_to_arm64.1 v2CalleeEnvG_to_arm64.2.1 hw
  exact wpOps_of_W hmono

/-- Lift any V2 `wpBlock` derivation directly into V1 `VDec.IR.IRReaches` with return validity guard. -/
theorem wpBlock_sound {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {fn : IRFn} {allocaBase : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp} {bid : BlockId} {args : List Val} {P : SepProp}
    (h : P ⊢ wpBlock onExit cfg fn allocaBase post bid args tailPost) :
    VDec.IR.IRReaches fn (v2CalleeEnv onExit cfg) allocaBase
      (fun rv => if fn.allocas.isEmpty then (if cfg.validRets rv then post rv else ∃ₛ R : SepProp, R) else post rv)
      bid args P
      (fun rv => if cfg.validRets rv then tailPost rv else ∃ₛ R : SepProp, R) := by
  have hw := wpBlockG_soundW (W := arm64VDecWorld) (A := arm64V2Arch) (envCtx := onExit) (cfg := cfg) h
  have hmono := irReachesCoreW_mono_callees (c1 := v2CalleeEnvG (W := arm64VDecWorld) arm64V2Arch onExit cfg)
    (c2 := (v2CalleeEnv onExit cfg).toW) rfl
    v2CalleeEnvG_to_arm64.1 v2CalleeEnvG_to_arm64.2.1 v2CalleeEnvG_to_arm64.2.2 hw
  exact irReaches_of_W hmono

/-! ## 4. Universal `CalleeAbiEnv`, `CalleeAddrOk`, & `FnAbiBridge` Proofs -/

private theorem valsMatchCallArgs_eq_read {rb : MachineRegs} {n : Nat} {vs : List Val}
    (hle : n ≤ 8) (h : valsMatchCallArgs rb 0 n vs) :
    abiValsOfVals vs = (RegLoc.gprs n).map (RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List Val), i + m ≤ 8 → valsMatchCallArgs rb i m ws →
      abiValsOfVals ws = (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb (.x j)) := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro ws _ hw
      cases ws <;> simp [valsMatchCallArgs] at hw ⊢
    | succ m ih =>
      intro ws him hw
      rcases ws with _ | ⟨w0, ws'⟩
      · cases hw
      · cases w0 with
        | i32 _ | v128 _ | flags _ => cases hw
        | i64 v0 =>
          rcases hw with ⟨hv0, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
          have hreg : rb.readReg64 (.gpr (BitVec.ofNat 5 i)) = readGpr8 rb ⟨i, hi8⟩ := by
            match i, hi8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hv0, hreg]
          exact congrArg (fun xs => AbiVal.gpr (readGpr8 rb ⟨i, hi8⟩) :: xs)
            (ih (i + 1) ws' (by omega) hrest)
  simpa [RegLoc.gprs, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsBy_eq_read {isSret : Bool} {rb : MachineRegs}
    {argCount : Nat} {vs : List Val}
    (hle : argCount ≤ 8) (h : valsMatchCallArgsBy isSret rb argCount vs) :
    abiValsOfVals vs =
      (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount).map (RegLoc.read rb) := by
  cases isSret with
  | false =>
    simp only [valsMatchCallArgsBy, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact valsMatchCallArgs_eq_read hle h
  | true =>
    simp only [valsMatchCallArgsBy, ↓reduceIte, valsMatchCallArgsSret] at h ⊢
    rcases h with ⟨rest, rfl, hrest⟩
    simp only [abiValOfVal, List.map_cons, RegLoc.read]
    congr 1
    exact valsMatchCallArgs_eq_read hle hrest

private theorem valsMatchCallVArgs_eq_read {rb : MachineRegs} {n : Nat} {vs : List Val}
    (hle : n ≤ 8) (h : valsMatchCallVArgs rb 0 n vs) :
    abiValsOfVals vs = (RegLoc.simds n).map (RegLoc.read rb) := by
  have aux : ∀ (i m : Nat) (ws : List Val), i + m ≤ 8 → valsMatchCallVArgs rb i m ws →
      abiValsOfVals ws = (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb (.v j)) := by
    intro i m
    induction m generalizing i with
    | zero =>
      intro ws _ hw
      cases ws <;> simp [valsMatchCallVArgs] at hw ⊢
    | succ m ih =>
      intro ws him hw
      rcases ws with _ | ⟨w0, ws'⟩
      · cases hw
      · cases w0 with
        | i32 _ | i64 _ | flags _ => cases hw
        | v128 q0 =>
          rcases hw with ⟨hq0, hrest⟩
          have hi8 : i < 8 := by omega
          have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
            have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
            simpa [List.getElem_finRange] using h0
          rw [hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
          have hreg : rb.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb ⟨i, hi8⟩ := by
            match i, hi8 with
            | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
          rw [← hq0, hreg]
          exact congrArg (fun xs => AbiVal.simd (readSimd8 rb ⟨i, hi8⟩) :: xs)
            (ih (i + 1) ws' (by omega) hrest)
  simpa [RegLoc.simds, Function.comp_def] using aux 0 n vs (by simpa using hle) h

private theorem valsMatchCallArgsAll_eq_read {isSret : Bool} {rb : MachineRegs}
    {argCount vargCount : Nat} {vs : List Val}
    (hleG : argCount ≤ 8) (hleV : vargCount ≤ 8)
    (h : valsMatchCallArgsAll isSret rb argCount vargCount vs) :
    abiValsOfVals vs =
      ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
        RegLoc.simds vargCount).map (RegLoc.read rb) := by
  cases vargCount with
  | zero =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [hsim0, List.append_nil]
    exact valsMatchCallArgsBy_eq_read hleG h
  | succ vac' =>
    rcases h with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    simp only [abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals gprVals = gprVals.map abiValOfVal from rfl,
        ← show abiValsOfVals vVals = vVals.map abiValOfVal from rfl,
        valsMatchCallArgsBy_eq_read hleG hgpr,
        valsMatchCallVArgs_eq_read hleV hvec]

private theorem readCallRetVals_eq_read {rb' : MachineRegs} {retCount : Nat}
    (hle : retCount ≤ 2) :
    abiValsOfVals (readCallRetVals rb' retCount) = (RegLoc.gprs retCount).map (RegLoc.read rb') := by
  match retCount, hle with
  | 0, _ | 1, _ | 2, _ => rfl

private theorem readCallVRetValsAux_eq_read {rb' : MachineRegs} :
    ∀ (i m : Nat), i + m ≤ 8 →
      abiValsOfVals (readCallVRetValsAux rb' i m) =
        (((List.finRange 8).drop i).take m).map (fun j => RegLoc.read rb' (.v j))
  | _, 0, _ => by simp [readCallVRetValsAux]
  | i, m + 1, him => by
    have hi8 : i < 8 := by omega
    have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
      have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
      simpa [List.getElem_finRange] using h0
    rw [hdrop, List.take_succ_cons, List.map_cons, readCallVRetValsAux, abiValsOfVals_cons, abiValOfVal]
    have hreg : rb'.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb' ⟨i, hi8⟩ := by
      match i, hi8 with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    rw [hreg]
    exact congrArg (fun xs => AbiVal.simd (readSimd8 rb' ⟨i, hi8⟩) :: xs)
      (readCallVRetValsAux_eq_read (i + 1) m (by omega))

private theorem readCallRetValsAll_eq_read {rb' : MachineRegs} {retCount vretCount : Nat}
    (hleG : retCount ≤ 2) (hleV : vretCount ≤ 8) :
    abiValsOfVals (readCallRetValsAll rb' retCount vretCount) =
      (RegLoc.gprs retCount ++ RegLoc.simds vretCount).map (RegLoc.read rb') := by
  cases vretCount with
  | zero =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [hsim0, List.append_nil]
    exact readCallRetVals_eq_read hleG
  | succ vrc' =>
    simp only [readCallRetValsAll, abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals (readCallRetVals rb' retCount) = (readCallRetVals rb' retCount).map abiValOfVal from rfl,
        ← show abiValsOfVals (readCallVRetValsAux rb' 0 (vrc' + 1)) = (readCallVRetValsAux rb' 0 (vrc' + 1)).map abiValOfVal from rfl,
        readCallRetVals_eq_read hleG]
    congr 1
    simpa [RegLoc.simds, Function.comp_def] using readCallVRetValsAux_eq_read (rb' := rb') 0 (vrc' + 1) (by simpa using hleV)

private theorem fnSpecAt_conseq_target {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {atom : CodeAtom} {r : RelocSite} {ctx : SepProp} [SepPersistent ctx]
    {targetAddr : BitVec 64} {spec : CallSpec}
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hmem : r ∈ atom.relocs) (hkind : r.kind = .call26 ∨ r.kind = .jump26)
    (htgt : targetAddr = pl.resolveTarget r.target r.addend) :
    AbiCallOk onExit (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => FnSpecAt onExit targetAddr spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
      spec.sig.flavor := by
  have hbase := abiCallOk_self_fnSpecAt onExit
    (pl.callTargetAddend atom.id r.offset r.target r.addend) ctx spec
  rw [AbiCallOk.def_iff] at hbase ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hbase rb cap hsp hcap)
  have hctx_dup : ctx ⊢ (ctx ∗ AtomVeneersLoaded atom pl) := by
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) := by
      refine Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _)) ?_)
      exact sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))
    exact Entails.trans hdup (sepConj_mono_right _ hven)
  have hstep1 :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (FnSpecAt onExit targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) ⊢
      ((ctx ∗ AtomVeneersLoaded atom pl) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (FnSpecAt onExit targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) :=
    sepConj_mono_left _ hctx_dup
  refine Entails.trans hstep1 ?_
  have hrearr1 :
      ((ctx ∗ AtomVeneersLoaded atom pl) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        (FnSpecAt onExit targetAddr spec ∗ spec.pre (spec.sig.readArgs rb))) =
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ((AtomVeneersLoaded atom pl ∗ FnSpecAt onExit targetAddr spec) ∗
          spec.pre (spec.sig.readArgs rb))) := by
    simp only [sepConj_assoc]
    rw [sepConj_left_comm (AtomVeneersLoaded atom pl) (regsOwn rb),
        sepConj_left_comm (AtomVeneersLoaded atom pl) (StackBelow rb.sp cap)]
  rw [hrearr1, htgt]
  exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (atomVeneersLoaded_callTargetAddend hmem hkind))))

private theorem fitsCall_unpack {sig : CallSig} {isSret : Bool}
    {argCount retCount maxStack : Nat} {flavor : AbiFlavor}
    {vargCount vretCount : Nat}
    (h : sig.fitsCall isSret argCount retCount maxStack flavor vargCount vretCount = true) :
    argCount ≤ 8 ∧ vargCount ≤ 8 ∧ retCount ≤ 2 ∧ vretCount ≤ 8 ∧
    sig.argLocs =
      (if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
        RegLoc.simds vargCount ∧
    sig.retLocs = RegLoc.gprs retCount ++ RegLoc.simds vretCount ∧
    sig.stackNeed ≤ maxStack ∧
    sig.flavor = flavor := by
  unfold CallSig.fitsCall at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
  have hflav : sig.flavor = flavor :=
    ((by intro a b h; cases a <;> cases b <;> first | rfl | cases h) :
      ∀ a b : AbiFlavor, (a == b) = true → a = b) sig.flavor flavor h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7, hflav⟩

/-- Prove `CalleeAbiEnvTailSpOn` unconditionally for `v2CalleeEnv` when `ctx` carries
    `AtomVeneersLoaded atom pl` and `m.symSigs` contains no undefined weak targets. -/
theorem v2CalleeEnv_calleeAbiEnvTailSpOn {onExit : ProcessOutcome → Prop}
    {atom : CodeAtom} {m : FnMachCFG} {hints : FnHints} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {flavor : AbiFlavor}
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false) :
    ∀ (sp0 : BitVec 64),
      CalleeAbiEnvTailSpOn onExit atom pl ctx mcs
        (hints.layout.frameSize + mcs)
        (sp0 - BitVec.ofNat 64 hints.layout.frameSize) sp0
        m.symSigs (v2CalleeEnv onExit (CallCfg.ofFn pl m hints mcs flavor))
        (· ∈ m.liveCallOffsets) m.sretSyms flavor m.symSimdSigs := by
  intro sp0
  let cfg := CallCfg.ofFn pl m hints mcs flavor
  refine {
    call26_ok := ?_
    jump26_ok := ?_
    symAddr_ok := ?_
    selfCall_ok := ?_
    selfTailCall_ok := ?_
  }
  · intro off symId sigTarget target addend argCount retCount irSpec
      _ hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
    have hrel_pair := relocSiteAt_some hreloc
    have hmem : r ∈ atom.relocs := hrel_pair.1
    have hroff : r.offset = off := hrel_pair.2
    have htgtAddr : cfg.symAddr symId = pl.resolveTarget r.target r.addend := by
      simp only [cfg, CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hndef_sig : pl.isUndefWeakTarget sigTarget = false :=
      hweak _ (List.mem_of_getElem? hsig)
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hndef_sig
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre  := fun rb => FnSpecAt onExit (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
        by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
        ?_, ?_, ?_⟩
      · have hok := fnSpecAt_conseq_target (onExit := onExit) (spec := spec)
          hven hmem (Or.inl hrkind) htgtAddr
        rw [hflav, hrtgt, hradd, hroff] at hok
        exact hok
      · intro rb argVals _ hvm
        rw [hirEq, v2IrSpec]
        dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs ⊢
        rw [heqArgs, ← hrArgs]
        exact Entails.rfl
      · intro rb rb' argVals _ hvm _
        rw [hirEq, v2IrSpec]
        dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        have heqRets := readCallRetValsAll_eq_read (rb' := rb') hleR hleVR
        have hrRets : spec.sig.readRets rb' =
            (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
          simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
        rw [heqArgs, ← hrArgs, heqRets, ← hrRets]
        exact Entails.rfl
  · intro off symId sigTarget target addend argCount retCount irSpec
      _ hhas hsig heff hva hr _ _
    rcases hr with ⟨r, hreloc, hrkind, hradd, hrtgt⟩
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
    have hrel_pair := relocSiteAt_some hreloc
    have hmem : r ∈ atom.relocs := hrel_pair.1
    have hroff : r.offset = off := hrel_pair.2
    have htgtAddr : cfg.symAddr symId = pl.resolveTarget r.target r.addend := by
      simp only [cfg, CallCfg.ofFn, symAddrOfSigs, hsig]
      rw [← heff, hrtgt, hradd, ← resolveTarget_eq_targetBase_effectiveCallTarget pl hva]
    have hndef_sig : pl.isUndefWeakTarget sigTarget = false :=
      hweak _ (List.mem_of_getElem? hsig)
    refine ⟨?_, ?_⟩
    · cases target with
      | atom _ _ => rfl
      | sym _ _ => simp only [effectiveCallTarget] at heff; rw [heff]; exact hndef_sig
    · refine ⟨{
        stackNeed := spec.sig.stackNeed
        pre  := fun rb => FnSpecAt onExit (cfg.symAddr symId) spec ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
        ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
        by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
        ?_, ?_, ?_⟩
      · have hok := fnSpecAt_conseq_target (onExit := onExit) (spec := spec)
          hven hmem (Or.inr hrkind) htgtAddr
        rw [hflav, hrtgt, hradd, hroff] at hok
        exact hok
      · intro rb argVals _ hvm
        rw [hirEq, v2IrSpec]
        dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs ⊢
        rw [heqArgs, ← hrArgs]
        exact Entails.rfl
      · intro rb rb' argVals _ hvm _
        rw [hirEq, v2IrSpec]
        dsimp only
        have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
        have hrArgs : spec.sig.readArgs rb =
            ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
              RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
          simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
        have heqRets := readCallRetValsAll_eq_read (rb' := rb') hleR hleVR
        have hrRets : spec.sig.readRets rb' =
            (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
          simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
        dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
        rw [heqArgs, ← hrArgs, heqRets, ← hrRets]
        exact Entails.rfl
  · intro symId target _ _ hsig
    simp [v2CalleeEnv, CallCfg.ofFn, symAddrOfSigs, hsig]
  · intro off symId argCount retCount irSpec hhas hsig _ _ _ _ _ _
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
    have htgtAddr : cfg.symAddr symId = pl.atomAddr atom.id := by
      simp [cfg, CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    refine ⟨{
      stackNeed := spec.sig.stackNeed
      pre  := fun rb => FnSpecAt onExit (pl.atomAddr atom.id) spec ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
      ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
      by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
      ?_, ?_, ?_⟩
    · have hok := abiCallOk_self_fnSpecAt onExit (pl.atomAddr atom.id) ctx spec
      rw [hflav] at hok; exact hok
    · intro rb argVals _ hvm
      rw [hirEq, v2IrSpec, htgtAddr]
      dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs ⊢
      rw [heqArgs, ← hrArgs]
      exact Entails.rfl
    · intro rb rb' argVals _ hvm _
      rw [hirEq, v2IrSpec, htgtAddr]
      dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      have heqRets := readCallRetValsAll_eq_read (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]
      exact Entails.rfl
  · intro off symId argCount retCount irSpec hhas hsig _ _ _
    rcases hhas with ⟨spec, ac, rc, hcfgSig, hfits, hirEq⟩
    have hcfgSome : cfg.symSig? symId = some (argCount, retCount) := by
      simp [cfg, CallCfg.ofFn, symSigOfSigs, hsig]
    rw [hcfgSome] at hcfgSig
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcfgSig
    obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
    have htgtAddr : cfg.symAddr symId = pl.atomAddr atom.id := by
      simp [cfg, CallCfg.ofFn, symAddrOfSigs, hsig, LinkPlacement.targetBase]
    refine ⟨{
      stackNeed := spec.sig.stackNeed
      pre  := fun rb => FnSpecAt onExit (pl.atomAddr atom.id) spec ∗ spec.pre (spec.sig.readArgs rb)
      post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
      ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
      by simpa [cfg, CallCfg.ofFn, Nat.max_eq_right (Nat.le_add_left mcs hints.layout.frameSize)] using hstack,
      ?_, ?_, ?_⟩
    · have hok := abiCallOk_self_fnSpecAt onExit (pl.atomAddr atom.id) ctx spec
      rw [hflav] at hok; exact hok
    · intro rb argVals _ hvm
      rw [hirEq, v2IrSpec, htgtAddr]
      dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs ⊢
      rw [heqArgs, ← hrArgs]
      exact Entails.rfl
    · intro rb rb' argVals _ hvm _
      rw [hirEq, v2IrSpec, htgtAddr]
      dsimp only
      have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if m.sretSyms.contains symId then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds (symSimdSigOf m.symSimdSigs symId).1).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs, CallCfg.ofFn]
      have heqRets := readCallRetValsAll_eq_read (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds (symSimdSigOf m.symSimdSigs symId).2).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs, CallCfg.ofFn]
      dsimp only [CallCfg.ofFn] at heqArgs heqRets ⊢
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]
      exact Entails.rfl

private theorem valsMatchCallArgs_length {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallArgs rb i n vs → vs.length = n
  | _, 0, [], _ => rfl
  | _, 0, _ :: _, h => False.elim h
  | _, _ + 1, [], h => False.elim h
  | _i, n + 1, .i64 _ :: _rest, h => congrArg Nat.succ (valsMatchCallArgs_length (n := n) h.2)
  | _, _ + 1, .i32 _ :: _, h | _, _ + 1, .v128 _ :: _, h | _, _ + 1, .flags _ :: _, h =>
      False.elim h

private theorem valsMatchCallArgs_all_i64 {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallArgs rb i n vs →
      ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x
  | _, 0, [], _, _, hv => by cases hv
  | _, 0, _ :: _, h, _, _ => False.elim h
  | _, _ + 1, [], h, _, _ => False.elim h
  | _i, n + 1, .i64 x :: _rest, h, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨x, rfl⟩
    · exact valsMatchCallArgs_all_i64 (n := n) h.2 v hmem
  | _, _ + 1, .i32 _ :: _, h, _, _ | _, _ + 1, .v128 _ :: _, h, _, _
  | _, _ + 1, .flags _ :: _, h, _, _ => False.elim h

private theorem valsMatchCallVArgs_length {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallVArgs rb i n vs → vs.length = n
  | _, 0, [], _ => rfl
  | _, 0, _ :: _, h => False.elim h
  | _, _ + 1, [], h => False.elim h
  | _i, n + 1, .v128 _ :: _rest, h => congrArg Nat.succ (valsMatchCallVArgs_length (n := n) h.2)
  | _, _ + 1, .i32 _ :: _, h | _, _ + 1, .i64 _ :: _, h | _, _ + 1, .flags _ :: _, h =>
      False.elim h

private theorem valsMatchCallVArgs_all_v128 {rb : MachineRegs} :
    ∀ {i n : Nat} {vs : List Val}, valsMatchCallVArgs rb i n vs →
      ∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q
  | _, 0, [], _, _, hv => by cases hv
  | _, 0, _ :: _, h, _, _ => False.elim h
  | _, _ + 1, [], h, _, _ => False.elim h
  | _i, n + 1, .v128 q :: _rest, h, v, hv => by
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨q, rfl⟩
    · exact valsMatchCallVArgs_all_v128 (n := n) h.2 v hmem
  | _, _ + 1, .i32 _ :: _, h, _, _ | _, _ + 1, .i64 _ :: _, h, _, _
  | _, _ + 1, .flags _ :: _, h, _, _ => False.elim h

private theorem valsMatchCallArgsBy_length {isSret : Bool} {rb : MachineRegs}
    {n : Nat} {vs : List Val} (h : valsMatchCallArgsBy isSret rb n vs) :
    vs.length = if isSret then n + 1 else n := by
  cases isSret with
  | false => exact valsMatchCallArgs_length h
  | true =>
    rcases h with ⟨rest, rfl, hrest⟩
    simp [valsMatchCallArgs_length hrest]

private theorem valsMatchCallArgsBy_all_i64 {isSret : Bool} {rb : MachineRegs}
    {n : Nat} {vs : List Val} (h : valsMatchCallArgsBy isSret rb n vs) :
    ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x := by
  cases isSret with
  | false => exact valsMatchCallArgs_all_i64 h
  | true =>
    rcases h with ⟨rest, rfl, hrest⟩
    intro v hv
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hmem
    · exact ⟨rb.x8, rfl⟩
    · exact valsMatchCallArgs_all_i64 hrest v hmem

private theorem valsMatchCallArgsAll_length {isSret : Bool} {rb : MachineRegs}
    {n vn : Nat} {vs : List Val} (h : valsMatchCallArgsAll isSret rb n vn vs) :
    vs.length = (if isSret then n + 1 else n) + vn := by
  cases vn with
  | zero => simpa using valsMatchCallArgsBy_length h
  | succ vn' =>
    rcases h with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    rw [List.length_append, valsMatchCallArgsBy_length hgpr, valsMatchCallVArgs_length hvec]

private theorem valsMatchCallArgsAll_vargs_valid {isSret : Bool} {rb : MachineRegs}
    {n vn : Nat} {vs : List Val} (h : valsMatchCallArgsAll isSret rb n vn vs) :
    callVArgsValid ((if isSret then n + 1 else n) + vn) vn vs := by
  cases vn with
  | zero => trivial
  | succ vn' =>
    rcases h with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have hglen : gprVals.length = if isSret then n + 1 else n := valsMatchCallArgsBy_length hgpr
    have hsub : (if isSret then n + 1 else n) + (vn' + 1) - (vn' + 1) = gprVals.length := by omega
    simp only [callVArgsValid, hsub, List.drop_left]
    exact valsMatchCallVArgs_all_v128 hvec

private theorem not_v128_of_all_i64 {vs : List Val} {k : Nat}
    (hi64 : ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x)
    (hlt : k < vs.length)
    (hv128 : ∀ v ∈ vs.drop k, ∃ q : BitVec 128, v = .v128 q) : False := by
  have hne : (vs.drop k).length > 0 := by simp; omega
  cases hd : vs.drop k with
  | nil => simp [hd] at hne
  | cons v rest =>
    have hvDrop : v ∈ vs.drop k := by rw [hd]; exact List.mem_cons_self
    have hvMem : v ∈ vs := List.mem_of_mem_drop hvDrop
    obtain ⟨x, hx⟩ := hi64 v hvMem
    obtain ⟨q, hq⟩ := hv128 v hvDrop
    rw [hx] at hq
    cases hq

/-- Prove `CalleeAddrOk` unconditionally for `v2CalleeEnv` (`BLR` — normal, `x8` sret, and
    FP/SIMD `v0..v7` — and indirect tail `BR`). -/
theorem v2CalleeEnv_calleeAddrOk {onExit : ProcessOutcome → Prop}
    {cfg : CallCfg} {ctx : SepProp} :
    CalleeAddrOk onExit ctx cfg.maxCalleeStack (v2CalleeEnv onExit cfg).hasCallAddr cfg.flavor := by
  intro target argCount retCount irSpec hhas hleArg hleRet
  rcases hhas with ⟨spec, isSret, ac, rc, vac, vrc, hfits, hirEq⟩
  obtain ⟨hleA, hleVA, hleR, hleVR, hargLocs, hretLocs, hstack, hflav⟩ := fitsCall_unpack hfits
  let acIr := (if isSret then ac + 1 else ac) + vac
  have hpreMain : ∀ rb argVals,
      valsMatchCallArgsAll isSret rb argCount vac argVals →
      (v2IrSpecAddr onExit target acIr rc spec isSret vac vrc).pre argVals ⊢
        (FnSpecAt onExit target spec ∗ spec.pre (spec.sig.readArgs rb)) := by
    intro rb argVals hvm
    dsimp only [v2IrSpecAddr]
    refine pure_sepConj_elim_left fun ⟨hlen, _⟩ => ?_
    have hvmLen := valsMatchCallArgsAll_length hvm
    have hac : argCount = ac := by
      have h1 : (if isSret then argCount + 1 else argCount) + vac =
          (if isSret then ac + 1 else ac) + vac := hvmLen.symm.trans hlen
      cases isSret <;> simp at h1 <;> omega
    subst hac
    have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
    have hrArgs : spec.sig.readArgs rb =
        ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
          RegLoc.simds vac).map (RegLoc.read rb) := by
      simp [CallSig.readArgs, hargLocs]
    rw [heqArgs, ← hrArgs]
    exact Entails.rfl
  refine ⟨{
    stackNeed := spec.sig.stackNeed
    pre  := fun rb => FnSpecAt onExit target spec ∗ spec.pre (spec.sig.readArgs rb)
    post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') },
    ⟨fun rb w => by simp, fun rb rb' w => by simp⟩,
    hstack, ?_, ?_, ?_, ?_⟩
  · have hok := abiCallOk_self_fnSpecAt onExit target ctx spec
    rw [hflav] at hok; exact hok
  · intro rb argVals hvm
    rw [hirEq] at hvm ⊢
    exact hpreMain rb argVals hvm
  · intro rb rb' argVals hvm _
    rw [hirEq] at hvm ⊢
    dsimp only [v2IrSpecAddr, v2CallPostAddr] at hvm ⊢
    by_cases hmatch : argCount = ac ∧ retCount = rc
    · rcases hmatch with ⟨rfl, rfl⟩
      have hargLen : argVals.length = acIr := valsMatchCallArgsAll_length hvm
      have hvargs : callVArgsValid acIr vac argVals := valsMatchCallArgsAll_vargs_valid hvm
      have hretValid : retValsValid retCount vrc (readCallRetValsAll rb' retCount vrc) :=
        readCallRetValsAll_retValsValid hleRet
      have hcond : (validCallArgsBool acIr vac argVals &&
          validRetValsBool retCount vrc (readCallRetValsAll rb' retCount vrc)) = true := by
        simp only [Bool.and_eq_true, validCallArgsBool_iff, validRetValsBool_iff]
        exact ⟨⟨hargLen, hvargs⟩, hretValid⟩
      simp only [acIr] at hcond
      simp only [hcond, ↓reduceIte]
      have heqArgs := valsMatchCallArgsAll_eq_read hleA hleVA hvm
      have hrArgs : spec.sig.readArgs rb =
          ((if isSret then .sret :: RegLoc.gprs argCount else RegLoc.gprs argCount) ++
            RegLoc.simds vac).map (RegLoc.read rb) := by
        simp [CallSig.readArgs, hargLocs]
      have heqRets := readCallRetValsAll_eq_read (rb' := rb') hleR hleVR
      have hrRets : spec.sig.readRets rb' =
          (RegLoc.gprs retCount ++ RegLoc.simds vrc).map (RegLoc.read rb') := by
        simp [CallSig.readRets, hretLocs]
      rw [heqArgs, ← hrArgs, heqRets, ← hrRets]
      exact Entails.rfl
    · have hargLen := valsMatchCallArgsAll_length hvm
      have hretValid := readCallRetValsAll_retValsValid (rb' := rb') (vrc := vrc) hleRet
      have hretLen : (readCallRetValsAll rb' retCount vrc).length = retCount + vrc := by
        cases vrc with
        | zero => simpa [retValsValid] using hretValid.1
        | succ _ => exact hretValid.1
      have hcond : (validCallArgsBool acIr vac argVals &&
          validRetValsBool rc vrc (readCallRetValsAll rb' retCount vrc)) = false := by
        cases hc : (validCallArgsBool acIr vac argVals &&
            validRetValsBool rc vrc (readCallRetValsAll rb' retCount vrc))
        · rfl
        · simp only [Bool.and_eq_true, validCallArgsBool_iff, validRetValsBool_iff] at hc
          have h1 : (if isSret then argCount + 1 else argCount) + vac =
              (if isSret then ac + 1 else ac) + vac := hargLen.symm.trans hc.1.1
          have hac : argCount = ac := by cases isSret <;> simp at h1 <;> omega
          have hrc : retCount = rc := by
            cases vrc with
            | zero =>
              have hr1 : (readCallRetValsAll rb' retCount 0).length = rc := hc.2.1
              omega
            | succ vrc' =>
              have hr1 : (readCallRetValsAll rb' retCount (vrc' + 1)).length = rc + (vrc' + 1) := hc.2.1
              omega
          exact absurd ⟨hac, hrc⟩ hmatch
      simp only [acIr] at hcond
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact sepExists_intro (fun R : SepProp => R) _
  · intro hne
    rw [hirEq] at hne ⊢
    dsimp only [v2IrSpecAddr] at hne
    cases vac with
    | succ vac' =>
      refine ⟨?_, ?_⟩
      · intro rb argVals hvm
        dsimp only [v2IrSpecAddr]
        refine pure_sepConj_elim_left fun ⟨hlen, hvargs⟩ => ?_
        have hi64 := valsMatchCallArgsBy_all_i64 hvm
        have hlt : acIr - (vac' + 1) < argVals.length := by
          simp only [acIr] at hlen ⊢; omega
        exact False.elim (not_v128_of_all_i64 hi64 hlt hvargs)
      · intro rb rb' argVals hvm _
        dsimp only [v2IrSpecAddr, v2CallPostAddr]
        have hi64 := valsMatchCallArgsBy_all_i64 hvm
        have hcond : (validCallArgsBool acIr (vac' + 1) argVals &&
            validRetValsBool rc vrc (readCallRetVals rb' retCount)) = false := by
          cases hc : (validCallArgsBool acIr (vac' + 1) argVals &&
              validRetValsBool rc vrc (readCallRetVals rb' retCount))
          · rfl
          · simp only [Bool.and_eq_true, validCallArgsBool_iff] at hc
            have hlt : acIr - (vac' + 1) < argVals.length := by
              simp only [acIr] at hc ⊢; omega
            exact False.elim (not_v128_of_all_i64 hi64 hlt hc.1.2)
        simp only [acIr] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact sepExists_intro (fun R : SepProp => R) _
    | zero =>
      cases vrc with
      | zero => rcases hne with h | h <;> exact absurd rfl h
      | succ vrc' =>
        refine ⟨?_, ?_⟩
        · intro rb argVals hvm
          exact hpreMain rb argVals hvm
        · intro rb rb' argVals _ _
          dsimp only [v2IrSpecAddr, v2CallPostAddr]
          have hi64 := readCallRetVals_all_i64 (rb' := rb') hleRet
          have hcond : (validCallArgsBool acIr 0 argVals &&
              validRetValsBool rc (vrc' + 1) (readCallRetVals rb' retCount)) = false := by
            cases hc : (validCallArgsBool acIr 0 argVals &&
                validRetValsBool rc (vrc' + 1) (readCallRetVals rb' retCount))
            · rfl
            · simp only [Bool.and_eq_true, validRetValsBool_iff] at hc
              have hlt : rc < (readCallRetVals rb' retCount).length := by
                have := hc.2.1; omega
              exact False.elim (not_v128_of_all_i64 hi64 hlt hc.2.2.2)
          simp only [acIr] at hcond
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact sepExists_intro (fun R : SepProp => R) _

/-! ## 5. Automatic `FnAbiBridgeSp` & End-to-End `liftFn_sound` -/

private def regLocReadVal (rb : MachineRegs) : RegLoc → Val
  | .x i  => .i64 (readGpr8 rb i)
  | .sret => .i64 rb.x8
  | .v i  => .v128 (readSimd8 rb i)

private theorem regLocReadVal_eq {rb : MachineRegs} :
    ∀ {locs : List RegLoc},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) (locs.map (regLocReadVal rb)) ∧
      abiValsOfVals (locs.map (regLocReadVal rb)) = locs.map (RegLoc.read rb) ∧
      ArgsMatchLocs locs (locs.map (regLocReadVal rb))
  | [] => ⟨trivial, rfl, trivial⟩
  | l :: ls => by
    have ih := regLocReadVal_eq (rb := rb) (locs := ls)
    cases l with
    | x i =>
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hgpr, ih.1⟩, congrArg (fun xs => AbiVal.gpr (readGpr8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | sret =>
      exact ⟨⟨rfl, ih.1⟩, congrArg (fun xs => AbiVal.gpr rb.x8 :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩
    | v i =>
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      exact ⟨⟨hvec, ih.1⟩, congrArg (fun xs => AbiVal.simd (readSimd8 rb i) :: xs) ih.2.1, ⟨trivial, ih.2.2⟩⟩

private theorem valsMatchEntryLocs_abiVals {rb : MachineRegs} :
    ∀ {locs : List RegLoc} {args : List Val},
      valsMatchEntryLocs rb (locs.map regLocToEntryLoc) args →
      abiValsOfVals args = locs.map (RegLoc.read rb)
  | [], [] => fun _ => rfl
  | [], _ :: _ => fun h => False.elim h
  | _ :: _, [] => fun h => by
    rename_i l _
    cases l <;> cases h
  | l :: ls, v :: vs => fun h => by
    cases l with
    | x i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hgpr : rb.readReg64 (.gpr (BitVec.ofNat 5 i.val)) = readGpr8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, hgpr]
      exact congrArg _ (valsMatchEntryLocs_abiVals h.2)
    | sret =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1]
      exact congrArg _ (valsMatchEntryLocs_abiVals h.2)
    | v i =>
      cases v <;> simp [regLocToEntryLoc, valsMatchEntryLocs] at h
      have hvec : rb.readVReg128 (BitVec.ofNat 5 i.val) = readSimd8 rb i := by
        rcases i with ⟨n, hn⟩
        match n, hn with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      simp only [abiValOfVal, List.map_cons, RegLoc.read]
      rw [← h.1, hvec]
      exact congrArg _ (valsMatchEntryLocs_abiVals h.2)

private theorem valsMatchRetRegs_abiVals {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    abiValsOfVals retVals = (RegLoc.gprs retRegs.length).map (RegLoc.read rb') := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · rfl
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 with
      | i64 w =>
        simp only [valsMatchRetRegs] at hvm
        have hg1 : RegLoc.gprs 1 = [.x 0] := by simp [RegLoc.gprs, List.finRange]
        have hlen1 : ([(Reg.gpr 0#5, Ty.i64)] : List (Reg × Ty)).length = 1 := rfl
        have h0 : w = rb'.x0 := hvm.1.symm
        rw [hlen1, hg1, h0]
        simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 with
      | i64 w0 =>
        cases v1 with
        | i64 w1 =>
          simp only [valsMatchRetRegs] at hvm
          have hg2 : RegLoc.gprs 2 = [.x 0, .x 1] := by simp [RegLoc.gprs, List.finRange]
          have hlen2 : ([(Reg.gpr 0#5, Ty.i64), (Reg.gpr 1#5, Ty.i64)] : List (Reg × Ty)).length = 2 := rfl
          have h0 : w0 = rb'.x0 := hvm.1.symm
          have h1 : w1 = rb'.x1 := hvm.2.1.symm
          rw [hlen2, hg2, h0, h1]
          simp [abiValsOfVals, abiValOfVal, RegLoc.read, readGpr8]
        | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
      | i32 _ | v128 _ | flags _ => simp [valsMatchRetRegs] at hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
      cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem valsMatchRetRegs_validRets {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVals : List Val} (hstd : isStandardRetRegs retRegs = true)
    (hvm : valsMatchRetRegs rb' retRegs retVals) :
    retVals.length = retRegs.length ∧ ∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x := by
  unfold isStandardRetRegs at hstd
  split at hstd
  · rcases retVals with _ | _
    · simp
    · cases hvm
  · rcases retVals with _ | ⟨v0, _ | _⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
  · rcases retVals with _ | ⟨v0, _ | ⟨v1, _ | _⟩⟩
    · cases hvm
    · cases v0 <;> simp [valsMatchRetRegs] at hvm
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm ⊢
    · cases v0 <;> cases v1 <;> simp [valsMatchRetRegs] at hvm
  · cases hstd

private theorem isStandardRetVRegsAux_abiVals {rb' : MachineRegs} :
    ∀ (i : Nat) (vrs : List VReg) (vs : List Val),
      isStandardRetVRegsAux i vrs = true →
      valsMatchRetVRegs rb' vrs vs →
      abiValsOfVals vs = (((List.finRange 8).drop i).take vrs.length).map (fun j => RegLoc.read rb' (.v j)) ∧
      vs.length = vrs.length ∧
      ∀ v ∈ vs, ∃ q : BitVec 128, v = .v128 q
  | _, [], [], _, _ => by simp
  | _, [], _ :: _, _, hvm => False.elim hvm
  | _, _ :: _, [], _, hvm => False.elim hvm
  | i, vr :: rest, v :: vs, hstd, hvm => by
    unfold isStandardRetVRegsAux at hstd
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hstd
    rcases hstd with ⟨⟨hi8, hvr⟩, hrest⟩
    cases v with
    | i32 _ | i64 _ | flags _ => cases hvm
    | v128 q =>
      rcases hvm with ⟨hq, hvmRest⟩
      have ih := isStandardRetVRegsAux_abiVals (i + 1) rest vs hrest hvmRest
      have hdrop : (List.finRange 8).drop i = ⟨i, hi8⟩ :: (List.finRange 8).drop (i + 1) := by
        have h0 := List.drop_eq_getElem_cons (l := List.finRange 8) (i := i) (by simp [hi8])
        simpa [List.getElem_finRange] using h0
      have hreg : rb'.readVReg128 (BitVec.ofNat 5 i) = readSimd8 rb' ⟨i, hi8⟩ := by
        match i, hi8 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [List.length_cons, hdrop, List.take_succ_cons, List.map_cons, abiValsOfVals_cons, abiValOfVal]
        rw [hvr] at hq
        rw [← hq, hreg]
        exact congrArg (fun xs => AbiVal.simd (readSimd8 rb' ⟨i, hi8⟩) :: xs) ih.1
      · simp [ih.2.1]
      · intro w hw
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact ⟨q, rfl⟩
        · exact ih.2.2 w hmem

private theorem valsMatchRetLocs_abiVals {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    abiValsOfVals retVals =
      (RegLoc.gprs retRegs.length ++ RegLoc.simds retVRegs.length).map (RegLoc.read rb') := by
  cases retVRegs with
  | nil =>
    have hsim0 : RegLoc.simds 0 = [] := rfl
    rw [List.length_nil, hsim0, List.append_nil]
    exact valsMatchRetRegs_abiVals hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd
    simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_abiVals hstd.1 hgpr
    have h2 := (isStandardRetVRegsAux_abiVals 0 (vr :: rest) vVals hstd.2 hvec).1
    simp only [abiValsOfVals, List.map_append]
    rw [← show abiValsOfVals gprVals = gprVals.map abiValOfVal from rfl,
        ← show abiValsOfVals vVals = vVals.map abiValOfVal from rfl, h1]
    congr 1
    simpa [RegLoc.simds, Function.comp_def] using h2

private theorem valsMatchRetLocs_validRets {rb' : MachineRegs} {retRegs : List (Reg × Ty)}
    {retVRegs : List VReg} {retVals : List Val}
    (hstd : isStandardRetLocs retRegs retVRegs = true)
    (hvm : valsMatchRetLocs rb' retRegs retVRegs retVals) :
    retValsValid retRegs.length retVRegs.length retVals := by
  cases retVRegs with
  | nil =>
    exact valsMatchRetRegs_validRets hstd hvm
  | cons vr rest =>
    unfold isStandardRetLocs isStandardRetVRegs at hstd
    simp only [Bool.and_eq_true] at hstd
    rcases hvm with ⟨gprVals, vVals, rfl, hgpr, hvec⟩
    have h1 := valsMatchRetRegs_validRets hstd.1 hgpr
    have h2 := isStandardRetVRegsAux_abiVals 0 (vr :: rest) vVals hstd.2 hvec
    simp only [retValsValid, List.length_cons, List.length_append, h1.1, h2.2.1]
    refine ⟨trivial, ?_, ?_⟩
    · rw [← h1.1, List.take_left]; exact h1.2
    · rw [← h1.1, List.drop_left]; exact h2.2.2

/-- **Core VDec V2 Soundness Theorem**: lifts a single IPM-native `FnV2Ok` proof directly
    into persistent `FnSpecAt` without any manual `CalleeAbiEnv`, `FnAbiBridge`, `AbiSpec`,
    `FrameX16/30`, or `veneerAt` boilerplate. -/
theorem liftFn_sound_core {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true)
    (hweak : ∀ p ∈ m.symSigs, pl.isUndefWeakTarget p.1 = false)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
  unfold checkFnCallSpec checkFnCallSpecShape at hchkSpec
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchkSpec
  rcases hchkSpec with ⟨⟨hnonnull, hframeLe⟩, ⟨⟨⟨⟨hall64, hallocEq⟩, hstdRet⟩, hretLocs⟩, hentry⟩⟩
  cases hentryBin : hints.blockIns[m.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    let mcs := spec.sig.stackNeed - hints.layout.frameSize
    let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := mcs } }
    let cfg := CallCfg.ofFn pl m hints mcs spec.sig.flavor
    let callees := v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → IRCallSpec := fun _ =>
      { pre  := fun args => ⌜ArgsMatchSig spec.sig args⌝ ∗ ctx ∗ spec.pre (abiValsOfVals args)
        post := fun args rv =>
          if cfg.validRets rv then spec.post (abiValsOfVals args) (abiValsOfVals rv)
          else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := spec.sig.stackNeed
        pre  := fun rb => ctx ∗ spec.pre (spec.sig.readArgs rb)
        post := fun rb rb' => spec.post (spec.sig.readArgs rb) (spec.sig.readRets rb') }
    have hdec' : checkFnDecompiledGotAt atom m hints' fn spec.sig.flavor = true :=
      checkFnDecompiledGotAt_withMaxCalleeStack mcs hdec
    have hall64' : hints'.allBlockIn64 = true := hall64
    have hentry' : hints'.blockIns[m.entry]? = some entryBin := hentryBin
    have hgotOk : GotSlotsOk m pl ctx := fun t ht => Entails.trans hgot (GotSlotsLoaded.get ht)
    have hcallees : ∀ sp0 : BitVec 64,
        CalleeAbiEnvTailSpOn onExit atom pl ctx mcs
          (hints'.layout.frameSize + mcs)
          (sp0 - BitVec.ofNat 64 hints'.layout.frameSize) sp0
          m.symSigs callees (· ∈ m.liveCallOffsets) m.sretSyms spec.sig.flavor m.symSimdSigs :=
      v2CalleeEnv_calleeAbiEnvTailSpOn hven hweak
    have hbridge : FnAbiBridgeSp hints' entryBin irSpec bridgeAbi spec.sig.flavor := by
      refine { stackEq := ?_, pre_ok := ?_, post_ok := ?_ }
      · simp [bridgeAbi, hints', mcs]; omega
      · intro rb0
        have hr := regLocReadVal_eq (rb := rb0) (locs := spec.sig.argLocs)
        let args := spec.sig.argLocs.map (regLocReadVal rb0)
        refine Entails.trans ?_ (sepExists_intro (fun a => ⌜valsMatchEntryLocs rb0 entryBin.ssaLocs a⌝ ∗
          (irSpec rb0.sp).pre a) args)
        refine pure_sepConj_intro_left ?_ ?_
        · rw [← hentry]; exact hr.1
        · simp only [bridgeAbi, irSpec, CallSig.readArgs]
          rw [hr.2.1]
          exact pure_sepConj_intro_left hr.2.2 Entails.rfl
      · intro rb0 rb' args retVals _ hvm hret
        have hvm' : valsMatchEntryLocs rb0 (spec.sig.argLocs.map regLocToEntryLoc) args := by
          rwa [hentry]
        have ha := valsMatchEntryLocs_abiVals hvm'
        have hr := valsMatchRetLocs_abiVals hstdRet hret
        have hv : cfg.validRets retVals = true := validRets_iff.mpr (valsMatchRetLocs_validRets hstdRet hret)
        simp only [irSpec, bridgeAbi, CallSig.readArgs, CallSig.readRets, hv, ↓reduceIte]
        rw [ha, hr, ← hretLocs]
        exact Entails.rfl
    have hinv : ∀ (sp0 : BitVec 64), hints'.layout.checkValid = true →
        hints'.layout.frameSize + hints'.layout.maxCalleeStack ≤ sp0.toNat →
        sp0.toNat % 16 = 0 →
        (∀ (i sz : Nat), hints'.layout.allocaSizes[i]? = some sz →
          (allocaBaseOf hints'.layout sp0 i).toNat + sz ≤ USER_VA_LIMIT) →
        AllocaBaseBoundsOk fn.allocas (allocaBaseOf hints'.layout sp0) := by
      intro sp0 hvalid hcap _ hva i sz hi
      rw [hallocEq] at hi
      have hnn0 : hints'.layout.allAllocasNonNull = true := hnonnull
      let ⟨_, hnn⟩ := allocaBaseOf_nonNull hvalid hnn0 hcap hi
      exact ⟨hnn, hva i sz hi⟩
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith (AllocaBaseBoundsOk fn.allocas) fn callees (irSpec sp0) := by
      intro sp0 allocaBase args hab
      simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
      have hwp := hok allocaBase args hab hmatch
      change (ctx ∗ spec.pre (abiValsOfVals args) ∗ allocasUninit allocaBase fn.allocas 0) ⊢
        wpBlock onExit cfg fn allocaBase
          (fun retVals => spec.post (abiValsOfVals args) (abiValsOfVals retVals) ∗
            allocasUninit allocaBase fn.allocas 0)
          fn.entry args
          (fun rv => spec.post (abiValsOfVals args) (abiValsOfVals rv)) at hwp
      cases hall : fn.allocas with
      | nil =>
        rw [hall] at hwp
        dsimp only
        have hir := wpBlock_sound hwp
        rw [hall, List.isEmpty_nil] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun rv => ?_) hir
        · simp only [↓reduceIte, allocasUninit, sepConj_emp]
          exact Entails.rfl
        · simp only [allocasUninit, sepConj_emp]
          exact Entails.rfl
      | cons sz rest =>
        rw [hall] at hwp
        dsimp only
        have hir := wpBlock_sound hwp
        rw [hall, List.isEmpty_cons] at hir
        refine VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases cfg.validRets rv
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) _)
        · simp only [↓reduceIte]; exact Entails.rfl
    have hcallAddr : ∀ _ : BitVec 64,
        CalleeAddrOk onExit ctx hints'.layout.maxCalleeStack callees.hasCallAddr spec.sig.flavor :=
      fun _ => v2CalleeEnv_calleeAddrOk
    have habi := liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsOk fn.allocas)
      atom m hints' fn (fun _ => callees) irSpec bridgeAbi entryBin
      hctx hgotOk hdec' hall64' hentry' hcallees hbridge hinv hirOk hcallAddr
    refine fnSpecAt_of_abiCallOk ?_
    rw [AbiCallOk.def_iff] at habi ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    have hp : ctx ⊢ □ ctx := Entails.of_eq (pers_eq_self ctx).symm
    have hdup : ctx ⊢ (ctx ∗ ctx) := by
      refine Entails.trans hp (Entails.trans (Entails.of_eq (pers_dup_box _)) ?_)
      exact sepConj_mono (Entails.of_eq (pers_eq_self ctx)) (Entails.of_eq (pers_eq_self ctx))
    refine Entails.trans (sepConj_mono_left _ hdup) ?_
    simp only [bridgeAbi, CallSpec.toAbiSpec, sepConj_assoc]
    rw [sepConj_left_comm ctx (regsOwn rb), sepConj_left_comm ctx (StackBelow rb.sp cap)]
    exact Entails.rfl

/-- Canonical VDec V2 lifting theorem: turns a single `FnV2Ok` proof into
    `(CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) ⊢ FnSpecAt ... spec`.
    Automates `hchkSpec` and `hstrong` by `decide` in the standard case. -/
theorem liftFn_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx)
      fn spec)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) ⊢
      FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec :=
  liftFn_sound_core atom m hints fn spec
    (sepConj_elim_left _ _)
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
    hdec hchkSpec (allSigsStrong_ok hstrong) hok

/-- Convenience wrapper for veneer-free, GOT-free placements with arbitrary persistent `extraCtx`. -/
theorem liftFn_sound_direct {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hnoVen : ∀ off, pl.veneerAt atom.id off = none)
    (hnoGot : m.gotTargets = [] := by decide)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      (CodeAtomLoaded atom pl ∗ extraCtx) fn spec)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    (CodeAtomLoaded atom pl ∗ extraCtx) ⊢
      FnSpecAt onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff) spec := by
  have hctx_to_full : (CodeAtomLoaded atom pl ∗ extraCtx) ⊢
      (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) := by
    have hven : emp ⊢ AtomVeneersLoaded atom pl := atomVeneersLoaded_of_noVeneers hnoVen
    have hgot : emp ⊢ GotSlotsLoaded m.gotTargets pl := by
      rw [hnoGot]; unfold GotSlotsLoaded; exact Entails.rfl
    have h1 : extraCtx ⊢ (GotSlotsLoaded m.gotTargets pl ∗ extraCtx) :=
      Entails.trans (Entails.of_eq (emp_sepConj extraCtx).symm) (sepConj_mono hgot Entails.rfl)
    have h2 : extraCtx ⊢ (AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx) :=
      Entails.trans (Entails.of_eq (emp_sepConj extraCtx).symm) (sepConj_mono hven h1)
    exact sepConj_mono_right _ h2
  refine Entails.trans hctx_to_full (liftFn_sound atom m hints fn spec hdec ?_ hchkSpec hstrong)
  intro allocaBase args hab hmatch
  refine Entails.trans ?_ (hok allocaBase args hab hmatch)
  exact sepConj_mono_left _ (sepConj_mono_right _
    (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)))

/-- Export any VDec V2 `liftFn_sound` result directly to a V1 `AtomSep.AbiCallOk` obligation. -/
theorem liftFn_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    {extraCtx : SepProp} [SepPersistent extraCtx]
    (hdec : checkFnDecompiledGotAt atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx)
      fn spec)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id + BitVec.ofNat 64 m.entryOff)
      (CodeAtomLoaded atom pl ∗ AtomVeneersLoaded atom pl ∗ GotSlotsLoaded m.gotTargets pl ∗ extraCtx)
      spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt (liftFn_sound atom m hints fn spec hdec hok hchkSpec hstrong)

/-- Convert a standard `arm64-decompile` certificate (`checkFnDecompiled`) into
    `checkFnDecompiledGotAt` when `m.entryOff = 0`. -/
theorem checkFnDecompiledGotAt_of_checkFnDecompiled {atom : CodeAtom} {m : FnMachCFG}
    {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor}
    (hdec : checkFnDecompiled atom m hints fn flavor = true)
    (hentry0 : m.entryOff = 0 := by decide) :
    checkFnDecompiledGotAt atom m hints fn flavor = true := by
  unfold checkFnDecompiled at hdec
  unfold checkFnDecompiledGotAt
  obtain ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec
  refine Bool.and_eq_true _ _ |>.mpr ⟨checkFnMachAtom_mono_got hmach, ?_⟩
  have hliftEq : liftFnAt m hints flavor = liftFn m hints flavor := by
    unfold liftFnAt liftFn
    rw [hentry0]
  rw [hliftEq]
  exact hlift

/-- Convert a GOT-aware `arm64-decompile` certificate (`checkFnDecompiledGot`) into
    `checkFnDecompiledGotAt` when `m.entryOff = 0`. -/
theorem checkFnDecompiledGotAt_of_checkFnDecompiledGot {atom : CodeAtom} {m : FnMachCFG}
    {hints : FnHints} {fn : IRFn} {flavor : AbiFlavor}
    (hdec : checkFnDecompiledGot atom m hints fn flavor = true)
    (hentry0 : m.entryOff = 0 := by decide) :
    checkFnDecompiledGotAt atom m hints fn flavor = true := by
  unfold checkFnDecompiledGot at hdec
  unfold checkFnDecompiledGotAt
  obtain ⟨hmach, hlift⟩ := Bool.and_eq_true _ _ |>.mp hdec
  refine Bool.and_eq_true _ _ |>.mpr ⟨hmach, ?_⟩
  have hliftEq : liftFnAt m hints flavor = liftFn m hints flavor := by
    unfold liftFnAt liftFn
    rw [hentry0]
  rw [hliftEq]
  exact hlift

/-- Standard `arm64-decompile` V2 soundness wrapper over arbitrary persistent `ctx`:
    accepts `checkFnDecompiled` (as emitted by `arm64-decompile`), eliminates `+ 0#64`
    address arithmetic, and discharges `GotSlotsLoaded` from `m.gotTargets = []`. -/
theorem liftFn_sound_decompiled {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  have hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl := by
    rw [hnoGot]; unfold GotSlotsLoaded; exact affine_elim ctx
  have hcore := liftFn_sound_core atom m hints fn spec hcode hven hgot
    (checkFnDecompiledGotAt_of_checkFnDecompiled hdec hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hok
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Leaf-function `arm64-decompile` V2 soundness wrapper for relocation-free atoms
    (`atom.relocs = []`): requires zero veneer hypotheses! -/
theorem liftFn_sound_decompiled_noRelocs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hrel : atom.relocs = [] := by decide)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec :=
  liftFn_sound_decompiled atom m hints fn spec hcode
    (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noRelocs hrel))
    hdec hok hnoGot hentry0 hchkSpec hstrong

/-- Leaf-function `arm64-decompile` V2 soundness wrapper for atoms with no `.call26`/`.jump26`
    relocations (e.g. `.rodata`-only `adrp`/`add` leaf atoms): requires zero veneer hypotheses. -/
theorem liftFn_sound_decompiled_noCallRelocs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoCall : atom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true :=
      by decide)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec :=
  liftFn_sound_decompiled atom m hints fn spec hcode
    (Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noCallRelocs hnoCall))
    hdec hok hnoGot hentry0 hchkSpec hstrong

/-- Export a standard `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled atom m hints fn spec hcode hven hdec hok hnoGot hentry0 hchkSpec hstrong)

/-- Export a relocation-free `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled_noRelocs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hrel : atom.relocs = [] := by decide)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled_noRelocs atom m hints fn spec hcode hdec hok hrel hnoGot hentry0
      hchkSpec hstrong)

/-- Export a call/jump-reloc-free `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled_noCallRelocs {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hnoCall : atom.relocs.all (fun r => decide (r.kind ≠ .call26 ∧ r.kind ≠ .jump26)) = true :=
      by decide)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled_noCallRelocs atom m hints fn spec hcode hdec hok hnoCall hnoGot hentry0
      hchkSpec hstrong)

/-- Dead-block-aware `arm64-decompile` V2 soundness wrapper: marks `deadBlocks` as unreachable
    internally via `checkFnDecompiled_markDeadBlocks` so the caller proves `FnV2Ok` over
    `fn.markDeadBlocks deadBlocks` without hand-composing dead-block certificates. -/
theorem liftFn_sound_decompiled_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (deadBlocks : List BlockId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx (fn.markDeadBlocks deadBlocks) spec)
    (hnoGot : (m.markDeadBlocks deadBlocks).gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec :=
  liftFn_sound_decompiled atom (m.markDeadBlocks deadBlocks) hints (fn.markDeadBlocks deadBlocks)
    spec hcode hven (checkFnDecompiled_markDeadBlocks deadBlocks hdec) hok
    hnoGot hentry0 hchkSpec hstrong

/-- Export a dead-block-marked `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled_deadBlocks {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (deadBlocks : List BlockId)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx (fn.markDeadBlocks deadBlocks) spec)
    (hnoGot : (m.markDeadBlocks deadBlocks).gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled_deadBlocks atom m hints fn spec deadBlocks hcode hven hdec hok
      hnoGot hentry0 hchkSpec hstrong)

/-- Symbolic-stack-budget `arm64-decompile` V2 soundness wrapper: overrides
    `hints.layout.maxCalleeStack` with `maxCalleeStack` via `checkFnDecompiled_withMaxCalleeStack`
    and separates stack arithmetic (`hstack`, `hnonnull`) from `decide`-checked ABI shape
    (`hchkShape`). -/
theorem liftFn_sound_decompiled_withMaxCalleeStack {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor)
      ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first
        | decide
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  let hints' : FnHints := { hints with layout := { hints.layout with maxCalleeStack := maxCalleeStack } }
  have hsub : spec.sig.stackNeed - hints'.layout.frameSize = maxCalleeStack := by
    simp only [hints']; omega
  have hdec' : checkFnDecompiled atom m hints' fn spec.sig.flavor = true :=
    checkFnDecompiled_withMaxCalleeStack maxCalleeStack hdec
  have hchkSpec : checkFnCallSpec m hints' fn spec.sig = true := by
    unfold checkFnCallSpec
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨?_, ?_⟩, hchkShape⟩
    · rw [hsub]; exact hnonnull
    · simp only [hints']; omega
  have hok' : FnV2Ok onExit
      (CallCfg.ofFn pl m hints' (spec.sig.stackNeed - hints'.layout.frameSize) spec.sig.flavor)
      ctx fn spec := by
    rw [hsub]
    exact hok
  exact liftFn_sound_decompiled atom m hints' fn spec hcode hven hdec' hok'
    hnoGot hentry0 hchkSpec hstrong

/-- Export a symbolic-stack-budget `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled_withMaxCalleeStack {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (maxCalleeStack : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints maxCalleeStack spec.sig.flavor)
      ctx fn spec)
    (hstack : spec.sig.stackNeed = hints.layout.frameSize + maxCalleeStack :=
      by dsimp only; omega)
    (hnoGot : m.gotTargets = [] := by decide)
    (hentry0 : m.entryOff = 0 := by decide)
    (hnonnull : ({ hints.layout with maxCalleeStack := maxCalleeStack } : FrameLayout).allAllocasNonNull = true :=
      by first
        | decide
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only; omega)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide)
        | exact FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le _ (by decide) (by dsimp only; omega))
    (hchkShape : checkFnCallSpecShape m hints fn spec.sig.argLocs spec.sig.retLocs = true :=
      by dsimp only [CallSig.c, CallSig.sret, CallSig.mixed]; decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled_withMaxCalleeStack atom m hints fn spec maxCalleeStack
      hcode hven hdec hok hstack hnoGot hentry0 hnonnull hchkShape hstrong)

/-- GOT-aware `arm64-decompile` V2 soundness wrapper: accepts a `checkFnDecompiledGot`
    certificate together with `ctx ⊢ GotSlotsLoaded m.gotTargets pl`. -/
theorem liftFn_sound_decompiled_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGot atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr atom.id) spec := by
  have hcore := liftFn_sound_core atom m hints fn spec hcode hven hgot
    (checkFnDecompiledGotAt_of_checkFnDecompiledGot hdec hentry0)
    hchkSpec (allSigsStrong_ok hstrong) hok
  rw [hentry0, show (BitVec.ofNat 64 0) = 0#64 from rfl, BitVec.add_zero] at hcore
  exact hcore

/-- Export a GOT-aware `arm64-decompile` V2 proof directly to V1 `AbiCallOk`. -/
theorem liftFn_abiCallOk_decompiled_got {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn) (spec : CallSpec)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ctx ⊢ AtomVeneersLoaded atom pl)
    (hgot : ctx ⊢ GotSlotsLoaded m.gotTargets pl)
    (hdec : checkFnDecompiledGot atom m hints fn spec.sig.flavor = true)
    (hok : FnV2Ok onExit
      (CallCfg.ofFn pl m hints (spec.sig.stackNeed - hints.layout.frameSize) spec.sig.flavor)
      ctx fn spec)
    (hentry0 : m.entryOff = 0 := by decide)
    (hchkSpec : checkFnCallSpec m hints fn spec.sig = true := by decide)
    (hstrong : allSigsStrong m.symSigs = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx spec.toAbiSpec spec.sig.flavor :=
  abiCallOk_of_fnSpecAt
    (liftFn_sound_decompiled_got atom m hints fn spec hcode hven hgot hdec hok
      hentry0 hchkSpec hstrong)

end VDec.V2
