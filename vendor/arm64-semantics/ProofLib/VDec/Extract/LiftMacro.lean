/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
public import ProofLib.VDec.Extract.MonadicRefines
public import ProofLib.VDec.IR.Tactics
public meta import Lean
public meta import ProofLib.VDec.Extract.MonadicBridge
public meta import ProofLib.VDec.Extract.MonadicRefines

/-!
# Declarative `vdec_lift` Helper Tactic (`VDec.Extract.LiftMacro`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Packages the repetitive `CalleeAbiEnv` + `liftFnAtom_*` + `abiCallOk_of_*_spec_conseq*`
  + `IR.entry` + `readCallArgVals*` boilerplate for `LowIR` (`ir`), `Monadic` (`monadic`),
  `Pure` (`pure`, `pure_reg`), and `State` (`state`, `state_void`) lifts into one declarative
  tactic (`vdec_lift`), plus the `callee_at_offs` term helper wrapping
  `calleeEntryOk_abi[_atom|_target]_atOffsets`.
- **Parser hygiene**: Uses non-reserved keywords (`&"ir"`, `&"monadic"`, `&"pure"`, `&"pure_reg"`,
  `&"state"`, `&"state_void"`, `&"atom"`, `&"target"`, `&"using"`) and parenthesized
  `ident` / `ident := term` options so zero extra global parser keywords are registered.
-/

public meta section

namespace VDec.Extract.LiftMacro

open Lean Meta Elab Tactic

/-! ## 1. `callee_at_offs` Helper Macro -/

/-- Build a `CalleeEntryOk` witness via `calleeEntryOk_abi[_atom|_target]_atOffsets`,
    discharging per-offset veneer absence automatically from local hypotheses (or explicit
    `using [hv0, hv1, ...]` / `using hnoVen`) and checking `atom.relocs` coverage by `decide`.

    Examples:
    - `callee_at_offs [0x10, 0x24] fun irSpec h => ...`
    - `callee_at_offs atom [0x10] using [hven0] fun irSpec h => ...`
    - `callee_at_offs target [0x10, 0x24] using hnoVen fun irSpec h => ...` -/
syntax (name := calleeAtOffsAuto)
  "callee_at_offs" (ppSpace (&"atom" <|> &"target"))? ppSpace "[" term,* "]" ppSpace term : term

syntax (name := calleeAtOffsUsing)
  "callee_at_offs" (ppSpace (&"atom" <|> &"target"))? ppSpace "[" term,* "]"
    ppSpace &"using" ppSpace term:max ppSpace term : term

private def calleeAtOffsThmIdent (kind? : Option Syntax) : Ident :=
  match kind? with
  | none => mkIdent ``VDec.Lift.calleeEntryOk_abi_atOffsets
  | some k =>
    if k.getAtomVal == "atom" then
      mkIdent ``VDec.Lift.calleeEntryOk_abi_atom_atOffsets
    else
      mkIdent ``VDec.Lift.calleeEntryOk_abi_target_atOffsets

private def mkNoVenFromList (hvs : List (TSyntax `term)) (hmemId : Ident) : MacroM (TSyntax `term) :=
  match hvs with
  | [] => `(term| nomatch $hmemId)
  | hv :: rest => do
    let restTerm ← mkNoVenFromList rest hmemId
    `(term| match List.mem_cons.mp $hmemId with | .inl hEq => hEq.symm ▸ $hv | .inr $hmemId => $restTerm)

@[macro calleeAtOffsAuto]
def expandCalleeAtOffsAuto : Macro := fun stx => do
  match stx with
  | `(callee_at_offs $[$kind?]? [ $offs:term,* ] $hok:term) =>
      let thmId := calleeAtOffsThmIdent kind?
      `(term|
        $thmId:ident [ $offs:term,* ]
          (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
          (by
            first
            | assumption
            | (intro _off hmem
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
               repeat (rcases hmem with rfl | hmem <;> (try first | assumption | rfl))
               all_goals (first | cases hmem | (subst hmem; first | assumption | rfl) | assumption | rfl)))
          $hok)
  | _ => Macro.throwUnsupported

@[macro calleeAtOffsUsing]
def expandCalleeAtOffsUsing : Macro := fun stx => do
  match stx with
  | `(callee_at_offs $[$kind?]? [ $offs:term,* ] using $hnoVen:term $hok:term) =>
      let thmId := calleeAtOffsThmIdent kind?
      match hnoVen with
      | `([ $hvs:term,* ]) =>
          let hmemId := mkIdent `hmem
          let body ← mkNoVenFromList hvs.getElems.toList hmemId
          `(term|
            $thmId:ident [ $offs:term,* ]
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (fun _off $hmemId => $body)
              $hok)
      | _ =>
          `(term|
            $thmId:ident [ $offs:term,* ]
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              $hnoVen
              $hok)
  | _ => Macro.throwUnsupported

/-! ## 2. Shared Option Parser & Goal Helpers -/

/-- Optional configuration clauses inside `vdec_lift ... (...)`:
    - flags: `sret`, `alloca`, `alloca_bounds`, `alloca_mod16`, `va`, `materialized`,
      `alloca_va`, `alloca_materialized`, `alloca_va_materialized`, `extract`, `pair_rel`,
      `disjoint`, `ctx`, `conseq`, `bupd`
    - list options: `callee_entries := [...]`, `call_addrs := [...]`
    - key-value options: `mcs`, `callees`, `hcallees`, `hcall_addr`, `decompiled`, `all64`,
      `hctx`, `locs`, `stack`, `stack_dq`, `ir_spec`, `ro`, `rw`, `rw_in`, `rw_out`, `frame`,
      `fuel`, `eq`, `refines`, `prog`, `extracted`, `pre`, `ret`, `ret_rel`, `hneed`, `honly`,
      `hpre`, `hpost`, `eval`. -/
declare_syntax_cat vdecLiftOpt
syntax ident " := " "[" term,* "]" : vdecLiftOpt
syntax ident " := " term : vdecLiftOpt
syntax ident : vdecLiftOpt

private inductive AllocaMode where
  | none
  | aligned8
  | bounds
  | mod16
  deriving BEq

private structure LiftOpts where
  isSret : Bool := false
  isExtract : Bool := false
  isPairRel : Bool := false
  isDisjoint : Bool := false
  isCtx : Bool := false
  isConseq : Bool := false
  isBupd : Bool := false
  isVa : Bool := false
  isMaterialized : Bool := false
  allocaMode : AllocaMode := .none
  mcs? : Option (TSyntax `term) := none
  callees? : Option (TSyntax `term) := none
  hcallees? : Option (TSyntax `term) := none
  calleeEntries? : Option (Array (TSyntax `term)) := none
  callAddrs? : Option (Array (TSyntax `term)) := none
  hcallAddr? : Option (TSyntax `term) := none
  decompiled? : Option (TSyntax `term) := none
  all64? : Option (TSyntax `term) := none
  hctx? : Option (TSyntax `term) := none
  locs? : Option (TSyntax `term) := none
  stack? : Option (TSyntax `term) := none
  stackDq? : Option (TSyntax `term) := none
  irSpec? : Option (TSyntax `term) := none
  ro? : Option (TSyntax `term) := none
  rw? : Option (TSyntax `term) := none
  rwIn? : Option (TSyntax `term) := none
  rwOut? : Option (TSyntax `term) := none
  frame? : Option (TSyntax `term) := none
  fuel? : Option (TSyntax `term) := none
  eq? : Option (TSyntax `term) := none
  refines? : Option (TSyntax `term) := none
  prog? : Option (TSyntax `term) := none
  extracted? : Option (TSyntax `term) := none
  pre? : Option (TSyntax `term) := none
  ret? : Option (TSyntax `term) := none
  retRel? : Option (TSyntax `term) := none
  hneed? : Option (TSyntax `term) := none
  honly? : Option (TSyntax `term) := none
  hpre? : Option (TSyntax `term) := none
  hpost? : Option (TSyntax `term) := none
  eval? : Option (TSyntax `term) := none

private def parseKvOpt (opts : LiftOpts) (k : Ident) (t : TSyntax `term) : TacticM LiftOpts := do
  match k.getId.toString with
  | "mcs" => return { opts with mcs? := some t }
  | "callees" => return { opts with callees? := some t }
  | "hcallees" => return { opts with hcallees? := some t }
  | "hcall_addr" => return { opts with hcallAddr? := some t }
  | "decompiled" => return { opts with decompiled? := some t }
  | "all64" => return { opts with all64? := some t }
  | "hctx" => return { opts with hctx? := some t }
  | "locs" => return { opts with locs? := some t }
  | "stack" => return { opts with stack? := some t }
  | "stack_dq" => return { opts with stackDq? := some t }
  | "ir_spec" => return { opts with irSpec? := some t }
  | "ro" => return { opts with ro? := some t }
  | "rw" => return { opts with rw? := some t }
  | "rw_in" => return { opts with rwIn? := some t }
  | "rw_out" => return { opts with rwOut? := some t }
  | "frame" => return { opts with frame? := some t }
  | "fuel" => return { opts with fuel? := some t }
  | "eq" => return { opts with eq? := some t }
  | "refines" => return { opts with refines? := some t }
  | "prog" => return { opts with prog? := some t, isExtract := true }
  | "extracted" => return { opts with extracted? := some t, isExtract := true }
  | "pre" => return { opts with pre? := some t }
  | "ret" => return { opts with ret? := some t }
  | "ret_rel" => return { opts with retRel? := some t, isPairRel := true }
  | "hneed" => return { opts with hneed? := some t }
  | "honly" => return { opts with honly? := some t }
  | "hpre" => return { opts with hpre? := some t }
  | "hpost" => return { opts with hpost? := some t }
  | "eval" => return { opts with eval? := some t }
  | name => throwErrorAt k "vdec_lift: unknown option `{name}`"

private def parseLiftOpts (stxs : Array (TSyntax `vdecLiftOpt)) : TacticM LiftOpts := do
  let mut opts : LiftOpts := {}
  for s in stxs do
    match s with
    | `(vdecLiftOpt| $k:ident := [ $ts:term,* ]) =>
        match k.getId.toString with
        | "callee_entries" => opts := { opts with calleeEntries? := some ts.getElems }
        | "call_addrs" => opts := { opts with callAddrs? := some ts.getElems }
        | _ =>
            let listTerm ← `(term| [ $ts:term,* ])
            opts ← parseKvOpt opts k listTerm
    | `(vdecLiftOpt| $k:ident := $t:term) =>
        opts ← parseKvOpt opts k t
    | `(vdecLiftOpt| $k:ident) =>
        match k.getId.toString with
        | "sret" => opts := { opts with isSret := true }
        | "alloca" => opts := { opts with allocaMode := .aligned8 }
        | "alloca_bounds" => opts := { opts with allocaMode := .bounds }
        | "alloca_mod16" => opts := { opts with allocaMode := .mod16 }
        | "va" => opts := { opts with isVa := true }
        | "materialized" => opts := { opts with isMaterialized := true }
        | "alloca_va" => opts := { opts with allocaMode := .aligned8, isVa := true }
        | "alloca_materialized" => opts := { opts with allocaMode := .aligned8, isMaterialized := true }
        | "alloca_va_materialized" =>
            opts := { opts with allocaMode := .aligned8, isVa := true, isMaterialized := true }
        | "extract" => opts := { opts with isExtract := true }
        | "pair_rel" => opts := { opts with isPairRel := true }
        | "disjoint" => opts := { opts with isDisjoint := true }
        | "ctx" => opts := { opts with isCtx := true }
        | "conseq" => opts := { opts with isConseq := true }
        | "bupd" => opts := { opts with isBupd := true }
        | name =>
            throwErrorAt k
              "vdec_lift: unknown flag `{name}` (expected `sret`, `alloca`, `alloca_bounds`, \
               `alloca_mod16`, `va`, `materialized`, `alloca_va`, `alloca_materialized`, \
               `alloca_va_materialized`, `extract`, `pair_rel`, `disjoint`, `ctx`, `conseq`, or `bupd`)"
    | _ => throwErrorAt s "vdec_lift: unrecognized option `{s}`"
  return opts

private def mkHctxTerm (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.hctx? with
  | some t => pure t
  | none => `(term| by first | exact AtomSep.Entails.rfl | assumption)

private def mkHneedTerm (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.hneed? with
  | some t => pure t
  | none => `(term| by first | (dsimp only; omega) | decide | rfl)

private def mkHonlyTerm (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.honly? with
  | some t => pure t
  | none => `(term| {})

private def mkDecompiledTerm (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.decompiled? with
  | some t => pure t
  | none => `(term| by first | assumption | decide +kernel)

private def mkAll64Term (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.all64? with
  | some t => pure t
  | none => `(term| by first | assumption | decide)

private def mkExtractedTerm (opts : LiftOpts) : TacticM (TSyntax `term) :=
  match opts.extracted? with
  | some t => pure t
  | none => `(term| by first | assumption | rfl | decide +kernel)

private def mkCalleesTerms (mStx : TSyntax `term) (opts : LiftOpts) :
    TacticM (TSyntax `term × TSyntax `term) := do
  if opts.calleeEntries?.isSome && opts.callAddrs?.isSome then
    throwError "vdec_lift: cannot specify both `callee_entries` and `call_addrs`"
  match opts.callees?, opts.hcallees?, opts.calleeEntries?, opts.callAddrs? with
  | none, none, none, none =>
      let c ← `(term| VDec.Lift.calleeEnvEmpty _ ($mStx).symSigs)
      let hc ← `(term| VDec.Lift.calleeAbiEnv_empty)
      return (c, hc)
  | some c, some hc, _, _ => return (c, hc)
  | some c, none, some entries, _ =>
      let hc ← `(term| callee_abi_env [ $entries:term,* ])
      return (c, hc)
  | some c, none, none, some entries =>
      let hc ← `(term| callee_abi_env_with_addr [ $entries:term,* ])
      return (c, hc)
  | some c, none, none, none =>
      let hc ← `(term| by assumption)
      return (c, hc)
  | none, some hc, _, _ =>
      let c ← `(term| _)
      return (c, hc)
  | none, none, some entries, _ =>
      let c ← `(term| _)
      let hc ← `(term| callee_abi_env [ $entries:term,* ])
      return (c, hc)
  | none, none, none, some entries =>
      let c ← `(term| _)
      let hc ← `(term| callee_abi_env_with_addr [ $entries:term,* ])
      return (c, hc)

private def mkCallAddrTerm? (opts : LiftOpts) : TacticM (Option (TSyntax `term)) := do
  match opts.hcallAddr? with
  | some t => return some t
  | none =>
      if opts.callAddrs?.isSome then
        return some (← `(term| by first | assumption | exact VDec.Lift.calleeAddrOk_empty))
      else
        return none

private def inferGoalAbiSpecExpr : TacticM (Option Expr) := do
  let goalTy := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  if goalTy.isAppOfArity ``AtomSep.AbiCallOk 5 then
    return some (goalTy.getArg! 3).cleanupAnnotations
  return none

private def inferGoalAbiSpecHeadConst? : TacticM (Option Name) := do
  if let some specExpr ← inferGoalAbiSpecExpr then
    return specExpr.getAppFn.constName?
  return none

private def inferGoalAbiSpecStx : TacticM (TSyntax `term) := do
  if let some specExpr ← inferGoalAbiSpecExpr then
    try
      return ← Lean.PrettyPrinter.delab specExpr
    catch _ =>
      return ← `(term| _)
  return ← `(term| _)

private def dsimpUnfoldConstsAtTarget (consts : Array Name) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let env ← getEnv
    let mut thms : SimpTheorems := {}
    for nm in consts do
      if env.contains nm then
        thms := thms.addDeclToUnfoldCore nm
    let ctx ← Simp.mkContext { zetaDelta := false } #[thms] {}
    let (ty', _) ← dsimp (← instantiateMVars (← g.getType)) ctx
    let g' ← g.replaceTargetDefEq ty'
    replaceMainGoal [g']

private def tryCloseGoal (g : MVarId) (tac : TacticM Unit) : TacticM Bool := do
  let saved ← Tactic.saveState
  let savedMsgs ← Core.getMessageLog
  let closed ← try
    setGoals [g]
    tac
    let rem ← getGoals
    let msgsNow ← Core.getMessageLog
    pure (rem.isEmpty && !msgsNow.hasErrors)
  catch _ =>
    pure false
  if !closed then
    saved.restore
    Core.setMessageLog savedMsgs
  return closed

private def normalizeEvalGoal (fnStx : TSyntax `term) (g : MVarId) (isLocs : Bool := false) :
    TacticM (List MVarId) := do
  setGoals [g]
  let entryLit? : Option (TSyntax `num) ← g.withContext do
    try
      let fnExpr ← elabTerm fnStx (some (mkConst ``VDec.IR.IRFn))
      let entryExpr ← whnf (mkApp (mkConst ``VDec.IR.IRFn.entry) fnExpr)
      match entryExpr.rawNatLit? with
      | some n => pure (some (Syntax.mkNumLit (toString n)))
      | none => pure none
    catch _ =>
      pure none
  if let some entryNum := entryLit? then
    evalTactic (← `(tactic| try simp only [show ($fnStx).entry = $entryNum from rfl]))
  if isLocs then
    evalTactic (← `(tactic|
      try simp only [VDec.Lift.readEntryLocVals, Arm64.MachineRegs.readReg64,
        Arm64.MachineRegs.readVReg128]))
  else
    evalTactic (← `(tactic|
      try simp only [VDec.Lift.readCallArgVals_0, VDec.Lift.readCallArgVals_1,
        VDec.Lift.readCallArgVals_2, VDec.Lift.readCallArgVals_3,
        VDec.Lift.readCallArgVals_4, VDec.Lift.readCallArgVals_5,
        VDec.Lift.readCallArgVals_6, VDec.Lift.readCallArgVals_7,
        VDec.Lift.readCallArgVals_8,
        VDec.Lift.readCallArgValsSret_0, VDec.Lift.readCallArgValsSret_1,
        VDec.Lift.readCallArgValsSret_2, VDec.Lift.readCallArgValsSret_3,
        VDec.Lift.readCallArgValsSret_4, VDec.Lift.readCallArgValsSret_5,
        VDec.Lift.readCallArgValsSret_6, VDec.Lift.readCallArgValsSret_7,
        VDec.Lift.readCallArgValsSret_8]))
  getGoals

private def tryCloseNeedGoal (specHead? : Option Name) (hintsStx : TSyntax `term) (g : MVarId) :
    TacticM Bool :=
  tryCloseGoal g do
    let mut consts : Array Name := #[
      ``AtomSep.AbiSpec.stackNeed,
      ``VDec.Lift.FnHints.layout,
      ``VDec.Lift.FrameLayout.frameSize,
      ``VDec.Lift.FrameLayout.maxCalleeStack
    ]
    if let some h := specHead? then
      consts := consts.push h
    try
      let hintsExpr ← g.withContext (elabTerm hintsStx (some (mkConst ``VDec.Lift.FnHints)))
      if let some hNm := hintsExpr.getAppFn.constName? then
        consts := consts.push hNm
    catch _ => pure ()
    dsimpUnfoldConstsAtTarget consts
    evalTactic (← `(tactic|
      first
      | exact Nat.zero_le _
      | exact Nat.le_refl _
      | decide
      | omega))

private def tryCloseTrivialConseqGoal (specHead? : Option Name) (numIntros : Nat) (g : MVarId) :
    TacticM Bool :=
  tryCloseGoal g do
    for _ in [0 : numIntros] do
      let cur ← getMainGoal
      let (_, cur') ← cur.intro1
      replaceMainGoal [cur']
    let mut consts : Array Name := #[
      ``AtomSep.AbiSpec.pre, ``AtomSep.AbiSpec.post,
      ``VDec.Extract.regionsOwn, ``VDec.Extract.rwRegionsOwn
    ]
    if let some h := specHead? then
      consts := consts.push h
    dsimpUnfoldConstsAtTarget consts
    evalTactic (← `(tactic| (
      try simp only [AtomSep.emp_sepConj, AtomSep.sepConj_emp]
      first
      | exact AtomSep.Entails.rfl
      | sep_perm)))

/-! ## 3. `vdec_lift ir` & `vdec_lift monadic` Theorem Dispatch -/

private def irLiftThmIdent (opts : LiftOpts) : Ident :=
  let nm : Name := match opts.isSret, opts.mcs?.isSome, opts.allocaMode with
    | false, false, .none => ``VDec.Lift.liftFnAtom_abi_sound
    | false, false, .aligned8 => ``VDec.Lift.liftFnAtom_abi_sound_alloca
    | false, false, .bounds => ``VDec.Lift.liftFnAtom_abi_sound_alloca_bounds
    | false, false, .mod16 => ``VDec.Lift.liftFnAtom_abi_sound_alloca_bounds_mod16
    | false, true,  .none => ``VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack
    | false, true,  .aligned8 => ``VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca
    | false, true,  .bounds => ``VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds
    | false, true,  .mod16 => ``VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack_alloca_bounds_mod16
    | true,  false, .none => ``VDec.Lift.liftFnAtom_abi_sret_sound
    | true,  false, .aligned8 => ``VDec.Lift.liftFnAtom_abi_sret_sound_alloca
    | true,  false, .bounds => ``VDec.Lift.liftFnAtom_abi_sret_sound_alloca_bounds
    | true,  false, .mod16 => ``VDec.Lift.liftFnAtom_abi_sret_sound_alloca_bounds_mod16
    | true,  true,  .none => ``VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack
    | true,  true,  .aligned8 => ``VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca
    | true,  true,  .bounds => ``VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds
    | true,  true,  .mod16 => ``VDec.Lift.liftFnAtom_abi_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
  mkIdent nm

private def irLocsLiftThmIdent (opts : LiftOpts) : Ident :=
  let nm : Name := match opts.mcs?.isSome, opts.allocaMode with
    | false, .none => ``VDec.Lift.liftFnAtom_abi_locs_sound
    | false, .aligned8 => ``VDec.Lift.liftFnAtom_abi_locs_sound_alloca
    | false, .bounds => ``VDec.Lift.liftFnAtom_abi_locs_sound_alloca_bounds
    | false, .mod16 => ``VDec.Lift.liftFnAtom_abi_locs_sound_alloca_bounds_mod16
    | true,  .none => ``VDec.Lift.liftFnAtom_abi_locs_sound_withMaxCalleeStack
    | true,  .aligned8 => ``VDec.Lift.liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca
    | true,  .bounds => ``VDec.Lift.liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca_bounds
    | true,  .mod16 => ``VDec.Lift.liftFnAtom_abi_locs_sound_withMaxCalleeStack_alloca_bounds_mod16
  mkIdent nm

private def monadicLiftThmIdent (opts : LiftOpts) : TacticM Ident := do
  if opts.isVa || opts.isMaterialized then
    if opts.isSret then
      throwError "vdec_lift monadic: `va` / `materialized` is not supported with `sret`"
    if opts.allocaMode == .bounds || opts.allocaMode == .mod16 then
      throwError "vdec_lift monadic: `va` / `materialized` cannot be combined with `alloca_bounds` / `alloca_mod16`"
    match opts.isVa, opts.isMaterialized, opts.isCtx, opts.mcs?.isSome with
    | false, true,  false, false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_alloca_materialized
    | false, true,  true,  false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_ctx_alloca_materialized
    | false, true,  false, true  => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_alloca_materialized
    | false, true,  true,  true  => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_ctx_alloca_materialized
    | true,  false, false, false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_alloca_va
    | true,  false, true,  false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_ctx_alloca_va
    | true,  false, false, true  => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_alloca_va
    | true,  false, true,  true  => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_ctx_alloca_va
    | true,  true,  false, false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_alloca_va_materialized
    | true,  true,  true,  false => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_ctx_alloca_va_materialized
    | true,  true,  _,     true  =>
        throwError "vdec_lift monadic: `va` + `materialized` is not supported with `mcs`"
    | false, false, _,     _     => unreachable!
  if opts.isCtx then
    match opts.isSret, opts.mcs?.isSome, opts.allocaMode with
    | false, false, .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_ctx
    | false, false, .aligned8 => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_ctx_alloca
    | false, true,  .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_ctx
    | false, true,  .aligned8 => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_ctx_alloca
    | true,  false, .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sret_sound_ctx
    | true,  false, .aligned8 => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sret_sound_ctx_alloca
    | true,  true,  .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack_ctx
    | true,  true,  .aligned8 => return mkIdent ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack_ctx_alloca
    | _, _, _ =>
        throwError "vdec_lift monadic: `ctx` is only supported with default, `alloca`, `va`, or `materialized` mode"
  let nm : Name := match opts.isSret, opts.mcs?.isSome, opts.allocaMode with
    | false, false, .none => ``VDec.Extract.liftFnAtom_monadic_sound
    | false, false, .aligned8 => ``VDec.Extract.liftFnAtom_monadic_sound_alloca
    | false, false, .bounds => ``VDec.Extract.liftFnAtom_monadic_sound_alloca_bounds
    | false, false, .mod16 => ``VDec.Extract.liftFnAtom_monadic_sound_alloca_bounds_mod16
    | false, true,  .none => ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack
    | false, true,  .aligned8 => ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_alloca
    | false, true,  .bounds => ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_alloca_bounds
    | false, true,  .mod16 => ``VDec.Extract.liftFnAtom_monadic_sound_withMaxCalleeStack_alloca_bounds_mod16
    | true,  false, .none => ``VDec.Extract.liftFnAtom_monadic_sret_sound
    | true,  false, .aligned8 => ``VDec.Extract.liftFnAtom_monadic_sret_sound_alloca
    | true,  false, .bounds => ``VDec.Extract.liftFnAtom_monadic_sret_sound_alloca_bounds
    | true,  false, .mod16 => ``VDec.Extract.liftFnAtom_monadic_sret_sound_alloca_bounds_mod16
    | true,  true,  .none => ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack
    | true,  true,  .aligned8 => ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack_alloca
    | true,  true,  .bounds => ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack_alloca_bounds
    | true,  true,  .mod16 => ``VDec.Extract.liftFnAtom_monadic_sret_sound_withMaxCalleeStack_alloca_bounds_mod16
  return mkIdent nm

private def monadicLocsLiftThmIdent (opts : LiftOpts) : TacticM Ident := do
  if opts.isVa || opts.isMaterialized then
    throwError "vdec_lift monadic: `va` / `materialized` is not supported with `locs`"
  if opts.isCtx then
    match opts.mcs?.isSome, opts.allocaMode with
    | false, .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_locs_sound_ctx
    | true,  .none => return mkIdent ``VDec.Extract.liftFnAtom_monadic_locs_sound_withMaxCalleeStack_ctx
    | _, _ =>
        throwError "vdec_lift monadic: `locs` + `ctx` is only supported without `alloca*`"
  let nm : Name := match opts.mcs?.isSome, opts.allocaMode with
    | false, .none => ``VDec.Extract.liftFnAtom_monadic_locs_sound
    | false, .aligned8 => ``VDec.Extract.liftFnAtom_monadic_locs_sound_alloca
    | false, .bounds => ``VDec.Extract.liftFnAtom_monadic_locs_sound_alloca_bounds
    | false, .mod16 => ``VDec.Extract.liftFnAtom_monadic_locs_sound_alloca_bounds_mod16
    | true,  .none => ``VDec.Extract.liftFnAtom_monadic_locs_sound_withMaxCalleeStack
    | true,  .aligned8 => ``VDec.Extract.liftFnAtom_monadic_locs_sound_withMaxCalleeStack_alloca
    | true,  .bounds => ``VDec.Extract.liftFnAtom_monadic_locs_sound_withMaxCalleeStack_alloca_bounds
    | true,  .mod16 => ``VDec.Extract.liftFnAtom_monadic_locs_sound_withMaxCalleeStack_alloca_bounds_mod16
  return mkIdent nm

private def irFnIntroIdent? (isSret : Bool) (hasAlloca : Bool) (argCount : Nat) : Option Ident :=
  if argCount > 8 then none
  else
    let base : String :=
      if hasAlloca then
        if isSret then "irFnOkWith_abiSret" else "irFnOkWith_abi"
      else
        if isSret then "irFnOk_abiSret" else "irFnOk_abi"
    some (mkIdent (Name.mkStr3 "VDec" "Lift" (base ++ toString argCount)))

/-! ## 4. `vdec_lift` Syntax Declarations -/

/-- Declarative `LowIR` (`IRFnOk*`) lifting tactic: packages `liftFnAtom_abi*_sound*`
    (standard GPRs, `sret`, FP/SIMD `locs := ...`, incoming caller `stack := ...` args,
    `call_addrs := [...]`, `alloca*`, `mcs := ...`), `CalleeAbiEnv`, `OnlyArgsRets*`, and
    `irFnOk*_abi*` into one concise call.

    Example:
    ```lean
    vdec_lift ir myAtom myCFG myHints myIR (2, 1)
      (alloca_mod16, mcs := mcs, callees := myCallees pl mcs,
       callee_entries := [h0], decompiled := my_decompiled)
    ``` -/
syntax (name := vdecLiftIrTac)
  "vdec_lift" ppSpace &"ir" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-- Declarative `Monadic` (`MProgOk`) lifting tactic: packages `liftFnAtom_monadic*_sound*`
    (standard GPRs, `sret`, FP/SIMD `locs := ...`, `call_addrs := [...]`, `ctx`, `alloca*`,
    `mcs := ...`), `CalleeAbiEnv`, `OnlyArgsRets*`, `hpre` auto-framing, `readCallArgVals*`
    normalization, and optional `eq := ...` or `refines := ...` (`MProgOk.of_typedRefines`).

    Example:
    ```lean
    vdec_lift monadic myAtom myCFG myHints myIR (2, 1)
      (mcs := mcs, callees := myCallees pl mcs, hcallees := hcallees,
       fuel := fun _ => 8, decompiled := my_decompiled, refines := my_refines)
    ``` -/
syntax (name := vdecLiftMonadicTac)
  "vdec_lift" ppSpace &"monadic" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-- Declarative `Pure` (`evalPureFuel` / `extractPure`) lifting tactic: wraps
    `liftFnAtom_{pure,extractPure}[_pairRel]_sound` and (when lifting to a custom campaign
    `AbiSpec`) `abiCallOk_of_pure[PairRel]_spec_conseq[_frame][_ctx]`. -/
syntax (name := vdecLiftPureTac)
  "vdec_lift" ppSpace &"pure" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace num (" (" vdecLiftOpt,* ")")? : tactic

syntax (name := vdecLiftPurePairTac)
  "vdec_lift" ppSpace &"pure" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-- Declarative register-only `Pure` (`pureRegAbiSpec`) lifting tactic: wraps
    `liftFnAtom_{pure,extractPure}_reg_sound` and (for custom `AbiSpec`s)
    `abiCallOk_of_pureReg_spec_conseq[_frame]`. -/
syntax (name := vdecLiftPureRegTac)
  "vdec_lift" ppSpace &"pure_reg" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace num (" (" vdecLiftOpt,* ")")? : tactic

syntax (name := vdecLiftPureRegPairTac)
  "vdec_lift" ppSpace &"pure_reg" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-- Declarative `State` (`retCount = 1`, or `pair_rel` for `retCount = 2`) lifting tactic: wraps
    `liftFnAtom_{state,extractState}[_pairRel]_sound[_disjoint]` and (for custom `AbiSpec`s)
    `abiCallOk_of_state[PairRel]_spec_conseq[_frame][_bupd][_ctx]`. -/
syntax (name := vdecLiftStateTac)
  "vdec_lift" ppSpace &"state" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace num (" (" vdecLiftOpt,* ")")? : tactic

syntax (name := vdecLiftStatePairTac)
  "vdec_lift" ppSpace &"state" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-- Declarative void `State` (`retCount = 0`, optional `sret`) lifting tactic: wraps
    `liftFnAtom_{state,extractState}[_sret]_void_sound[_disjoint]` and (for custom `AbiSpec`s)
    `abiCallOk_of_stateVoid_spec_conseq[_frame][_ctx]`. -/
syntax (name := vdecLiftStateVoidTac)
  "vdec_lift" ppSpace &"state_void" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace num (" (" vdecLiftOpt,* ")")? : tactic

syntax (name := vdecLiftStateVoidPairTac)
  "vdec_lift" ppSpace &"state_void" ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace "(" num "," num ")" (" (" vdecLiftOpt,* ")")? : tactic

/-! ## 5. `vdec_lift ir` Elaborator -/

@[tactic vdecLiftIrTac]
def evalVdecLiftIr : Tactic := fun stx => withRef stx do
  let (atomStx, mStx, hintsStx, fnStx, argNum, retNum, optStxs) ← match stx with
    | `(tactic| vdec_lift ir $a $m $h $f ($ac, $rc) ($[$os:vdecLiftOpt],*)) =>
        pure (a, m, h, f, ac, rc, os)
    | `(tactic| vdec_lift ir $a $m $h $f ($ac, $rc)) =>
        pure (a, m, h, f, ac, rc, #[])
    | _ => throwUnsupportedSyntax
  let opts ← parseLiftOpts optStxs
  if let some t := opts.ro? then
    throwErrorAt t "vdec_lift ir: option `ro` is only supported by `vdec_lift monadic`"
  if let some t := opts.rw? then
    throwErrorAt t "vdec_lift ir: option `rw` is only supported by `vdec_lift monadic`"
  if let some t := opts.frame? then
    throwErrorAt t "vdec_lift ir: option `frame` is only supported by `vdec_lift monadic`"
  if let some t := opts.fuel? then
    throwErrorAt t "vdec_lift ir: option `fuel` is only supported by `vdec_lift monadic`"
  if let some t := opts.eq? then
    throwErrorAt t "vdec_lift ir: option `eq` is only supported by `vdec_lift monadic`"
  if let some t := opts.refines? then
    throwErrorAt t "vdec_lift ir: option `refines` is only supported by `vdec_lift monadic`"
  if opts.isVa || opts.isMaterialized then
    throwError "vdec_lift ir: flags `va` / `materialized` are only supported by `vdec_lift monadic`"
  let specStx ← inferGoalAbiSpecStx
  let hctxStx ← mkHctxTerm opts
  let hdecStx ← mkDecompiledTerm opts
  let hall64Stx ← mkAll64Term opts
  let hneedStx ← mkHneedTerm opts
  let honlyStx ← mkHonlyTerm opts
  let (calleesStx, hcalleesStx) ← mkCalleesTerms mStx opts
  let hcallAddrStx? ← mkCallAddrTerm? opts
  let argCount := argNum.getNat
  -- Branch 1: Incoming caller stack arguments (`stack := [...]`).
  if let some stackStx := opts.stack? then
    if opts.isSret then
      throwError "vdec_lift ir: cannot combine `stack` with `sret`"
    let stackThmId : Ident ← match opts.mcs?.isSome, opts.allocaMode with
      | false, .none => pure (mkIdent ``VDec.Lift.liftFnAtom_abi_stack_sound)
      | false, .aligned8 => pure (mkIdent ``VDec.Lift.liftFnAtom_abi_stack_sound_alloca)
      | true,  .none => pure (mkIdent ``VDec.Lift.liftFnAtom_abi_stack_sound_withMaxCalleeStack)
      | _, _ =>
          throwError
            "vdec_lift ir: `stack` supports default, `alloca`, or `mcs` (not `alloca_bounds` / `alloca_mod16` / `mcs`+`alloca`)"
    let locsStx ← match opts.locs? with
      | some l => pure l
      | none =>
          if argCount > 8 then
            let nStack := Syntax.mkNumLit (toString (argCount - 8))
            `(term| VDec.Lift.abiEntryLocsStack 8 $nStack)
          else
            `(term| VDec.Lift.abiEntryLocsStack $argNum ($stackStx).length)
    let dqStx ← match opts.stackDq? with
      | some d => pure d
      | none => `(term| _)
    let irSpecStx ← match opts.irSpec? with
      | some s => pure s
      | none => `(term| _)
    let hpreStx ← match opts.hpre? with
      | some p => pure p
      | none => `(term| ?_)
    let hpostStx ← match opts.hpost? with
      | some p => pure p
      | none => `(term| ?_)
    match opts.mcs?, hcallAddrStx? with
    | none, none =>
        evalTactic (← `(tactic|
          refine $stackThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $irSpecStx $specStx
            $locsStx $retNum $dqStx $stackStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $hpreStx $hpostStx $hcalleesStx ?_))
    | none, some hca =>
        evalTactic (← `(tactic|
          refine $stackThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $irSpecStx $specStx
            $locsStx $retNum $dqStx $stackStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $hpreStx $hpostStx $hcalleesStx ?_ (hcallAddr := $hca)))
    | some mcsStx, none =>
        evalTactic (← `(tactic|
          refine $stackThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $irSpecStx $specStx
            $locsStx $retNum $dqStx $stackStx $mcsStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $hpreStx $hpostStx $hcalleesStx ?_))
    | some mcsStx, some hca =>
        evalTactic (← `(tactic|
          refine $stackThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $irSpecStx $specStx
            $locsStx $retNum $dqStx $stackStx $mcsStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $hpreStx $hpostStx $hcalleesStx ?_ (hcallAddr := $hca)))
    return
  -- Branch 2: Mixed GPR / FP-SIMD entry locations (`locs := [...]`).
  if let some locsStx := opts.locs? then
    if opts.isSret then
      throwError "vdec_lift ir: cannot combine `locs` with `sret`"
    let locsThmId := irLocsLiftThmIdent opts
    match opts.mcs?, hcallAddrStx? with
    | none, none =>
        evalTactic (← `(tactic|
          refine $locsThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
            $locsStx $retNum
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $honlyStx $hcalleesStx ?_))
    | none, some hca =>
        evalTactic (← `(tactic|
          refine $locsThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
            $locsStx $retNum
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $honlyStx $hcalleesStx ?_ (hcallAddr := $hca)))
    | some mcsStx, none =>
        evalTactic (← `(tactic|
          refine $locsThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
            $locsStx $retNum $mcsStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $honlyStx $hcalleesStx ?_))
    | some mcsStx, some hca =>
        evalTactic (← `(tactic|
          refine $locsThmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
            $locsStx $retNum $mcsStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide) (by first | rfl | decide)
            $hneedStx
            $honlyStx $hcalleesStx ?_ (hcallAddr := $hca)))
    return
  -- Branch 3: Standard GPR / `x8`-`sret` path (100% backward compatible).
  let thmId := irLiftThmIdent opts
  match opts.mcs?, hcallAddrStx? with
  | none, none =>
      evalTactic (← `(tactic|
        refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx $argNum $retNum
          $hctxStx $hdecStx $hall64Stx
          (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
          (by first | rfl | decide) (by first | rfl | decide)
          $hneedStx
          $honlyStx $hcalleesStx ?_))
  | none, some hca =>
      evalTactic (← `(tactic|
        refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx $argNum $retNum
          $hctxStx $hdecStx $hall64Stx
          (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
          (by first | rfl | decide) (by first | rfl | decide)
          $hneedStx
          $honlyStx $hcalleesStx ?_ (hcallAddr := $hca)))
  | some mcsStx, none =>
      evalTactic (← `(tactic|
        refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
          $argNum $retNum $mcsStx
          $hctxStx $hdecStx $hall64Stx
          (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
          (by first | rfl | decide) (by first | rfl | decide)
          $hneedStx
          $honlyStx $hcalleesStx ?_))
  | some mcsStx, some hca =>
      evalTactic (← `(tactic|
        refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
          $argNum $retNum $mcsStx
          $hctxStx $hdecStx $hall64Stx
          (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
          (by first | rfl | decide) (by first | rfl | decide)
          $hneedStx
          $honlyStx $hcalleesStx ?_ (hcallAddr := $hca)))
  -- Apply the matching `irFnOk*_abi*` intro lemma to land directly on `IRReaches`.
  if let some introId := irFnIntroIdent? opts.isSret (opts.allocaMode != .none) argCount then
    evalTactic (← `(tactic| apply $introId:ident))

/-! ## 6. `vdec_lift monadic` Elaborator -/

private def cleanupMonadicAllocasOnGoal (fnStx : TSyntax `term) (g : MVarId) :
    TacticM (List MVarId) := do
  setGoals [g]
  let isEmptyAllocas : Bool ← g.withContext do
    try
      let fnExpr ← elabTerm fnStx (some (mkConst ``VDec.IR.IRFn))
      let allocasExpr ← whnf (mkApp (mkConst ``VDec.IR.IRFn.allocas) fnExpr)
      pure (allocasExpr.cleanupAnnotations.isAppOfArity ``List.nil 1)
    catch _ =>
      pure false
  if isEmptyAllocas then
    evalTactic (← `(tactic| try simp only [show ($fnStx).allocas = [] from rfl]))
    evalTactic (← `(tactic|
      try simp only [
        VDec.Extract.allocaTailPost,
        VDec.Extract.allocasToRWRegions,
        VDec.Extract.allocaTailReclaim,
        VDec.IR.allocasUninit,
        List.nil_append, List.append_nil,
        AtomSep.sepConj_emp, AtomSep.emp_sepConj]))
  else
    evalTactic (← `(tactic| try simp only [List.nil_append, List.append_nil]))
  getGoals

private def applyRefinesOnMainGoal (refStx : TSyntax `term) (mainG : MVarId) :
    TacticM (List MVarId) := do
  let (fvars, gInner) ← mainG.intros
  setGoals [gInner]
  evalTactic (← `(tactic| apply VDec.Extract.MProgOk.of_typedRefines))
  let gs ← getGoals
  match gs with
  | gRef :: gBody :: rest =>
      setGoals [gRef]
      evalTactic (← `(tactic| first | exact $refStx | apply $refStx))
      let refRem ← getGoals
      let mut out : List MVarId := []
      for g in refRem ++ [gBody] do
        let (_, gRev) ← g.revert fvars
        out := out ++ [gRev]
      return out ++ rest
  | _ => return gs

@[tactic vdecLiftMonadicTac]
def evalVdecLiftMonadic : Tactic := fun stx => withRef stx do
  let (atomStx, mStx, hintsStx, fnStx, argNum, retNum, optStxs) ← match stx with
    | `(tactic| vdec_lift monadic $a $m $h $f ($ac, $rc) ($[$os:vdecLiftOpt],*)) =>
        pure (a, m, h, f, ac, rc, os)
    | `(tactic| vdec_lift monadic $a $m $h $f ($ac, $rc)) =>
        pure (a, m, h, f, ac, rc, #[])
    | _ => throwUnsupportedSyntax
  let opts ← parseLiftOpts optStxs
  if let some t := opts.stack? then
    throwErrorAt t "vdec_lift monadic: option `stack` is only supported by `vdec_lift ir`"
  if let some t := opts.stackDq? then
    throwErrorAt t "vdec_lift monadic: option `stack_dq` is only supported by `vdec_lift ir`"
  if opts.eq?.isSome && opts.refines?.isSome then
    throwError "vdec_lift monadic: cannot specify both `eq` and `refines`"
  let specStx ← inferGoalAbiSpecStx
  let hctxStx ← mkHctxTerm opts
  let hdecStx ← mkDecompiledTerm opts
  let hall64Stx ← mkAll64Term opts
  let hneedStx ← mkHneedTerm opts
  let honlyStx ← mkHonlyTerm opts
  let hpreArgStx ← match opts.hpre? with
    | some p => pure p
    | none => `(term| ?_)
  let (calleesStx, hcalleesStx) ← mkCalleesTerms mStx opts
  let hcallAddrStx? ← mkCallAddrTerm? opts
  let roStx : TSyntax `term ← match opts.ro? with
    | some t => pure t
    | none => `(term| fun _ => [])
  let rwStx : TSyntax `term ← match opts.rw? <|> opts.rwIn? with
    | some t => pure t
    | none => `(term| fun _ => [])
  let frameStx : TSyntax `term ← match opts.frame? with
    | some t => pure t
    | none => `(term| fun rb => AtomSep.AbiSpec.pre ($specStx) rb)
  let fuelStx : TSyntax `term ← match opts.fuel? with
    | some t => pure t
    | none => `(term| fun _ => 64)
  let isLocs := opts.locs?.isSome
  match opts.locs? with
  | some locsStx =>
      if opts.isSret then
        throwError "vdec_lift monadic: cannot combine `locs` with `sret`"
      let thmId ← monadicLocsLiftThmIdent opts
      match opts.mcs?, hcallAddrStx? with
      | none, none =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $locsStx $retNum $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_))
      | none, some hca =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $locsStx $retNum $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_ (hcallAddr := $hca)))
      | some mcsStx, none =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $locsStx $retNum $mcsStx $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_))
      | some mcsStx, some hca =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $locsStx $retNum $mcsStx $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_ (hcallAddr := $hca)))
  | none =>
      let thmId ← monadicLiftThmIdent opts
      match opts.mcs?, hcallAddrStx? with
      | none, none =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx $argNum $retNum
              $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_))
      | none, some hca =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx $argNum $retNum
              $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_ (hcallAddr := $hca)))
      | some mcsStx, none =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $argNum $retNum $mcsStx
              $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_))
      | some mcsStx, some hca =>
          evalTactic (← `(tactic|
            refine $thmId:ident $atomStx $mStx $hintsStx $fnStx $calleesStx $specStx
              $argNum $retNum $mcsStx
              $roStx $rwStx $frameStx $fuelStx
              $hctxStx $hdecStx $hall64Stx
              (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
              (by first | rfl | decide) (by first | rfl | decide)
              $hneedStx
              $honlyStx $hcalleesStx $hpreArgStx ?_ (hcallAddr := $hca)))
  let processMainGoal (mainG : MVarId) : TacticM (List MVarId) := do
    -- Always normalize `readCallArgVals*` / `readEntryLocVals` (and reduce `fn.entry` to its
    -- concrete block literal), clean empty-alloca scaffolding on `mainG`, and apply explicit
    -- `eq := ...` or `refines := ...`.
    let mainNorm0 ← normalizeEvalGoal fnStx mainG isLocs
    let mut mainNorm : List MVarId := []
    for mg0 in mainNorm0 do
      mainNorm := mainNorm ++ (← cleanupMonadicAllocasOnGoal fnStx mg0)
    let mut mainGoals : List MVarId := []
    for mg in mainNorm do
      setGoals [mg]
      if let some eqStx := opts.eq? then
        evalTactic (← `(tactic| first | rw [$eqStx:term] | simp only [$eqStx:term]))
        mainGoals := mainGoals ++ (← getGoals)
      else if let some refStx := opts.refines? then
        let afterRef ← applyRefinesOnMainGoal refStx mg
        mainGoals := mainGoals ++ afterRef
      else
        mainGoals := mainGoals ++ [mg]
    return mainGoals
  -- Auto-discharge `hpre` when omitted & trivial (e.g. default `ro = []`, `rw = []`, `frame = abiSpec.pre`).
  let gs ← getGoals
  match opts.hpre?, gs with
  | none, hpreG :: mainG :: rest =>
      let closed ← tryCloseGoal hpreG do
        evalTactic (← `(tactic| (
          intro rb
          dsimp only [VDec.Extract.rwRegionsOwn, VDec.Extract.regionsOwn]
          try simp only [AtomSep.emp_sepConj, AtomSep.sepConj_emp]
          first
          | exact AtomSep.bupd_intro _
          | exact AtomSep.Entails.trans (by sep_perm) (AtomSep.bupd_intro _))))
      let mainGoals ← processMainGoal mainG
      if closed then
        setGoals (mainGoals ++ rest)
      else
        setGoals (hpreG :: mainGoals ++ rest)
  | some _, mainG :: rest =>
      let mainGoals ← processMainGoal mainG
      setGoals (mainGoals ++ rest)
  | _, _ => pure ()

/-! ## 7. `vdec_lift pure` & `vdec_lift pure_reg` Elaborators -/

private def postprocessConseqGoals (hintsStx fnStx : TSyntax `term) (specHead? : Option Name) :
    TacticM Unit := do
  let gs ← getGoals
  let mut remaining : List MVarId := []
  for g in gs do
    let tag := (← g.getTag).eraseMacroScopes
    if tag == `vdec_hneed then
      let closed ← tryCloseNeedGoal specHead? hintsStx g
      if !closed then
        g.setTag .anonymous
        remaining := remaining ++ [g]
    else if tag == `vdec_hpre then
      let closed ← tryCloseTrivialConseqGoal specHead? 1 g
      if !closed then
        g.setTag .anonymous
        remaining := remaining ++ [g]
    else if tag == `vdec_hpost then
      let closed ← tryCloseTrivialConseqGoal specHead? 2 g
      if !closed then
        g.setTag .anonymous
        remaining := remaining ++ [g]
    else if tag == `vdec_heval then
      g.setTag .anonymous
      let normGs ← normalizeEvalGoal fnStx g false
      remaining := remaining ++ normGs
    else
      remaining := remaining ++ [g]
  setGoals remaining

private def runVdecLiftPure (isReg : Bool)
    (atomStx mStx hintsStx fnStx : TSyntax `term)
    (argNum : TSyntax `num) (retNum? : Option (TSyntax `num))
    (optStxs : Array (TSyntax `vdecLiftOpt)) : TacticM Unit := do
  let opts ← parseLiftOpts optStxs
  let isPairRel := !isReg && (opts.isPairRel || opts.retRel?.isSome || retNum?.map (·.getNat) == some 2)
  if isReg && (opts.isPairRel || opts.retRel?.isSome) then
    throwError "vdec_lift pure_reg: `pair_rel` / `ret_rel` is only supported by `vdec_lift pure`"
  if isReg && opts.isCtx then
    throwError "vdec_lift pure_reg: `ctx` consequence transfer is only supported by `vdec_lift pure`"
  if opts.isVa || opts.isMaterialized then
    throwError "vdec_lift pure: flags `va` / `materialized` are only supported by `vdec_lift monadic`"
  let specHead? ← inferGoalAbiSpecHeadConst?
  let directHead : Name :=
    if isReg then ``VDec.Extract.pureRegAbiSpec
    else if isPairRel then ``VDec.Extract.purePairRelAbiSpec
    else ``VDec.Extract.pureAbiSpec
  let goalIsDirect := specHead? == some directHead
  let forceConseq :=
    opts.isConseq || opts.isCtx || opts.frame?.isSome ||
    opts.hneed?.isSome || opts.hpre?.isSome || opts.hpost?.isSome
  let useConseq := forceConseq || !goalIsDirect
  let hctxStx ← mkHctxTerm opts
  let hdecStx ← mkDecompiledTerm opts
  let hall64Stx ← mkAll64Term opts
  let honlyStx ← mkHonlyTerm opts
  let preStx ← match opts.pre? with
    | some t => pure t
    | none => if useConseq then `(term| fun _ => True) else `(term| _)
  let roStx ← match opts.ro? with
    | some t => pure t
    | none => if useConseq then `(term| fun _ => []) else `(term| _)
  let retStx ← match (if isPairRel then opts.retRel? else opts.ret?) with
    | some t => pure t
    | none => `(term| _)
  let evalStx ← match opts.eval? with
    | some t => pure t
    | none => `(term| ?vdec_heval)
  let baseLiftTerm : TSyntax `term ←
    if isReg then
      if opts.isExtract then
        let progStx := opts.prog?.getD (← `(term| _))
        let hextrStx ← mkExtractedTerm opts
        `(term|
          VDec.Extract.liftFnAtom_extractPure_reg_sound
            $atomStx $mStx $hintsStx $fnStx $progStx $argNum $preStx $retStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $hextrStx $honlyStx $evalStx)
      else
        let fuelStx := opts.fuel?.getD (← `(term| fun _ => 64))
        `(term|
          VDec.Extract.liftFnAtom_pure_reg_sound
            $atomStx $mStx $hintsStx $fnStx $argNum $preStx $retStx $fuelStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $honlyStx $evalStx)
    else if isPairRel then
      if opts.isExtract then
        let progStx := opts.prog?.getD (← `(term| _))
        let hextrStx ← mkExtractedTerm opts
        `(term|
          VDec.Extract.liftFnAtom_extractPure_pairRel_sound
            $atomStx $mStx $hintsStx $fnStx $progStx $argNum $preStx $roStx $retStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $hextrStx $honlyStx $evalStx)
      else
        let fuelStx := opts.fuel?.getD (← `(term| fun _ => 64))
        `(term|
          VDec.Extract.liftFnAtom_pure_pairRel_sound
            $atomStx $mStx $hintsStx $fnStx $argNum $preStx $roStx $retStx $fuelStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $honlyStx $evalStx)
    else
      if opts.isExtract then
        let progStx := opts.prog?.getD (← `(term| _))
        let hextrStx ← mkExtractedTerm opts
        `(term|
          VDec.Extract.liftFnAtom_extractPure_sound
            $atomStx $mStx $hintsStx $fnStx $progStx $argNum $preStx $roStx $retStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $hextrStx $honlyStx $evalStx)
      else
        let fuelStx := opts.fuel?.getD (← `(term| fun _ => 64))
        `(term|
          VDec.Extract.liftFnAtom_pure_sound
            $atomStx $mStx $hintsStx $fnStx $argNum $preStx $roStx $retStx $fuelStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $honlyStx $evalStx)
  if !useConseq then
    evalTactic (← `(tactic| refine $baseLiftTerm))
  else
    let hneedStx := opts.hneed?.getD (← `(term| ?vdec_hneed))
    let hpreStx := opts.hpre?.getD (← `(term| ?vdec_hpre))
    let hpostStx := opts.hpost?.getD (← `(term| ?vdec_hpost))
    match opts.frame? with
    | none =>
        let conseqId : Ident :=
          if isReg then mkIdent ``VDec.Extract.abiCallOk_of_pureReg_spec_conseq
          else if isPairRel then
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_purePairRel_spec_conseq_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_purePairRel_spec_conseq
          else
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_pure_spec_conseq_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_pure_spec_conseq
        evalTactic (← `(tactic| refine $conseqId:ident $hneedStx $hpreStx $hpostStx ($baseLiftTerm)))
    | some frameStx =>
        let conseqId : Ident :=
          if isReg then mkIdent ``VDec.Extract.abiCallOk_of_pureReg_spec_conseq_frame
          else if isPairRel then
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_purePairRel_spec_conseq_frame_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_purePairRel_spec_conseq_frame
          else
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_pure_spec_conseq_frame_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_pure_spec_conseq_frame
        evalTactic (← `(tactic|
          refine $conseqId:ident $frameStx $hneedStx $hpreStx $hpostStx ($baseLiftTerm)))
  postprocessConseqGoals hintsStx fnStx specHead?

@[tactic vdecLiftPureTac]
def evalVdecLiftPure : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift pure $a $m $h $f $ac:num ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftPure false a m h f ac none os
  | `(tactic| vdec_lift pure $a $m $h $f $ac:num) =>
      runVdecLiftPure false a m h f ac none #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftPurePairTac]
def evalVdecLiftPurePair : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift pure $a $m $h $f ($ac:num, $rc:num) ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftPure false a m h f ac (some rc) os
  | `(tactic| vdec_lift pure $a $m $h $f ($ac:num, $rc:num)) =>
      runVdecLiftPure false a m h f ac (some rc) #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftPureRegTac]
def evalVdecLiftPureReg : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift pure_reg $a $m $h $f $ac:num ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftPure true a m h f ac none os
  | `(tactic| vdec_lift pure_reg $a $m $h $f $ac:num) =>
      runVdecLiftPure true a m h f ac none #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftPureRegPairTac]
def evalVdecLiftPureRegPair : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift pure_reg $a $m $h $f ($ac:num, $rc:num) ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftPure true a m h f ac (some rc) os
  | `(tactic| vdec_lift pure_reg $a $m $h $f ($ac:num, $rc:num)) =>
      runVdecLiftPure true a m h f ac (some rc) #[]
  | _ => throwUnsupportedSyntax

/-! ## 8. `vdec_lift state` & `vdec_lift state_void` Elaborators -/

private def stateLiftThmIdent (isVoid isSret isExtract isDisjoint isPairRel : Bool) : TacticM Ident := do
  if isVoid then
    let nm : Name := match isSret, isExtract, isDisjoint with
      | false, false, false => ``VDec.Extract.liftFnAtom_state_void_sound
      | false, true,  false => ``VDec.Extract.liftFnAtom_extractState_void_sound
      | false, false, true  => ``VDec.Extract.liftFnAtom_state_void_sound_disjoint
      | false, true,  true  => ``VDec.Extract.liftFnAtom_extractState_void_sound_disjoint
      | true,  false, false => ``VDec.Extract.liftFnAtom_state_sret_void_sound
      | true,  true,  false => ``VDec.Extract.liftFnAtom_extractState_sret_void_sound
      | true,  false, true  => ``VDec.Extract.liftFnAtom_state_sret_void_sound_disjoint
      | true,  true,  true  => ``VDec.Extract.liftFnAtom_extractState_sret_void_sound_disjoint
    return mkIdent nm
  else
    if isSret then
      throwError "vdec_lift state: `sret` is only supported on `vdec_lift state_void`"
    let nm : Name := match isPairRel, isExtract, isDisjoint with
      | false, false, false => ``VDec.Extract.liftFnAtom_state_sound
      | false, true,  false => ``VDec.Extract.liftFnAtom_extractState_sound
      | false, false, true  => ``VDec.Extract.liftFnAtom_state_sound_disjoint
      | false, true,  true  => ``VDec.Extract.liftFnAtom_extractState_sound_disjoint
      | true,  false, false => ``VDec.Extract.liftFnAtom_state_pairRel_sound
      | true,  true,  false => ``VDec.Extract.liftFnAtom_extractState_pairRel_sound
      | true,  false, true  => ``VDec.Extract.liftFnAtom_state_pairRel_sound_disjoint
      | true,  true,  true  => ``VDec.Extract.liftFnAtom_extractState_pairRel_sound_disjoint
    return mkIdent nm

private def runVdecLiftState (isVoid : Bool)
    (atomStx mStx hintsStx fnStx : TSyntax `term)
    (argNum : TSyntax `num) (retNum? : Option (TSyntax `num))
    (optStxs : Array (TSyntax `vdecLiftOpt)) : TacticM Unit := do
  let opts ← parseLiftOpts optStxs
  let isPairRel := !isVoid && (opts.isPairRel || opts.retRel?.isSome || retNum?.map (·.getNat) == some 2)
  if isVoid && (opts.isPairRel || opts.retRel?.isSome) then
    throwError "vdec_lift state_void: `pair_rel` / `ret_rel` is only supported by `vdec_lift state`"
  if opts.isBupd && !isPairRel then
    throwError "vdec_lift state: `bupd` consequence transfer is only supported with `pair_rel`"
  if opts.isVa || opts.isMaterialized then
    throwError "vdec_lift state: flags `va` / `materialized` are only supported by `vdec_lift monadic`"
  let specHead? ← inferGoalAbiSpecHeadConst?
  let directHead : Name :=
    if isVoid then ``VDec.Extract.stateVoidAbiSpec
    else if isPairRel then ``VDec.Extract.statePairRelAbiSpec
    else ``VDec.Extract.stateAbiSpec
  let goalIsDirect := specHead? == some directHead
  let forceConseq :=
    opts.isConseq || opts.isCtx || opts.isBupd || opts.frame?.isSome ||
    opts.hneed?.isSome || opts.hpre?.isSome || opts.hpost?.isSome
  let useConseq := forceConseq || !goalIsDirect
  let hctxStx ← mkHctxTerm opts
  let hdecStx ← mkDecompiledTerm opts
  let hall64Stx ← mkAll64Term opts
  let honlyStx ← mkHonlyTerm opts
  let preStx ← match opts.pre? with
    | some t => pure t
    | none => if useConseq then `(term| fun _ => True) else `(term| _)
  let roStx ← match opts.ro? with
    | some t => pure t
    | none => if useConseq then `(term| fun _ => []) else `(term| _)
  let rwInStx ← match opts.rwIn? <|> opts.rw? with
    | some t => pure t
    | none => if useConseq then `(term| fun _ => []) else `(term| _)
  let rwOutStx ← match opts.rwOut? with
    | some t => pure t
    | none => `(term| _)
  let retStx ← match (if isPairRel then opts.retRel? else opts.ret?) with
    | some t => pure t
    | none => `(term| _)
  let evalStx ← match opts.eval? with
    | some t => pure t
    | none => `(term| ?vdec_heval)
  let liftId ← stateLiftThmIdent isVoid opts.isSret opts.isExtract opts.isDisjoint isPairRel
  let baseLiftTerm : TSyntax `term ←
    if isVoid then
      if opts.isExtract then
        let progStx := opts.prog?.getD (← `(term| _))
        let hextrStx ← mkExtractedTerm opts
        `(term|
          $liftId:ident
            $atomStx $mStx $hintsStx $fnStx $progStx $argNum $preStx $roStx $rwInStx $rwOutStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $hextrStx $honlyStx $evalStx)
      else
        let fuelStx := opts.fuel?.getD (← `(term| fun _ => 64))
        `(term|
          $liftId:ident
            $atomStx $mStx $hintsStx $fnStx $argNum $preStx $roStx $rwInStx $rwOutStx $fuelStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $honlyStx $evalStx)
    else
      if opts.isExtract then
        let progStx := opts.prog?.getD (← `(term| _))
        let hextrStx ← mkExtractedTerm opts
        `(term|
          $liftId:ident
            $atomStx $mStx $hintsStx $fnStx $progStx $argNum $preStx $roStx $rwInStx $retStx $rwOutStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $hextrStx $honlyStx $evalStx)
      else
        let fuelStx := opts.fuel?.getD (← `(term| fun _ => 64))
        `(term|
          $liftId:ident
            $atomStx $mStx $hintsStx $fnStx $argNum $preStx $roStx $rwInStx $retStx $rwOutStx $fuelStx
            $hctxStx $hdecStx $hall64Stx
            (by first | rfl | exact VDec.Extract.list_getElem?_eq_some_getElem! (by decide) | decide)
            (by first | rfl | decide) (by first | rfl | decide)
            $honlyStx $evalStx)
  if !useConseq then
    evalTactic (← `(tactic| refine $baseLiftTerm))
  else
    let hneedStx := opts.hneed?.getD (← `(term| ?vdec_hneed))
    let hpreStx := opts.hpre?.getD (← `(term| ?vdec_hpre))
    let hpostStx := opts.hpost?.getD (← `(term| ?vdec_hpost))
    match opts.frame? with
    | none =>
        let conseqId : Ident :=
          if isVoid then
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_stateVoid_spec_conseq_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_stateVoid_spec_conseq
          else if isPairRel then
            match opts.isBupd, opts.isCtx with
            | false, false => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq
            | false, true  => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_ctx
            | true,  false => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd
            | true,  true  => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_bupd_ctx
          else
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_state_spec_conseq_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_state_spec_conseq
        evalTactic (← `(tactic| refine $conseqId:ident $hneedStx $hpreStx $hpostStx ($baseLiftTerm)))
    | some frameStx =>
        let conseqId : Ident :=
          if isVoid then
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_stateVoid_spec_conseq_frame_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_stateVoid_spec_conseq_frame
          else if isPairRel then
            match opts.isBupd, opts.isCtx with
            | false, false => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_frame
            | false, true  => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_frame_ctx
            | true,  false => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_frame_bupd
            | true,  true  => mkIdent ``VDec.Extract.abiCallOk_of_statePairRel_spec_conseq_frame_bupd_ctx
          else
            if opts.isCtx then mkIdent ``VDec.Extract.abiCallOk_of_state_spec_conseq_frame_ctx
            else mkIdent ``VDec.Extract.abiCallOk_of_state_spec_conseq_frame
        evalTactic (← `(tactic|
          refine $conseqId:ident $frameStx $hneedStx $hpreStx $hpostStx ($baseLiftTerm)))
  postprocessConseqGoals hintsStx fnStx specHead?

@[tactic vdecLiftStateTac]
def evalVdecLiftState : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift state $a $m $h $f $ac:num ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftState false a m h f ac none os
  | `(tactic| vdec_lift state $a $m $h $f $ac:num) =>
      runVdecLiftState false a m h f ac none #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftStatePairTac]
def evalVdecLiftStatePair : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift state $a $m $h $f ($ac:num, $rc:num) ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftState false a m h f ac (some rc) os
  | `(tactic| vdec_lift state $a $m $h $f ($ac:num, $rc:num)) =>
      runVdecLiftState false a m h f ac (some rc) #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftStateVoidTac]
def evalVdecLiftStateVoid : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift state_void $a $m $h $f $ac:num ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftState true a m h f ac none os
  | `(tactic| vdec_lift state_void $a $m $h $f $ac:num) =>
      runVdecLiftState true a m h f ac none #[]
  | _ => throwUnsupportedSyntax

@[tactic vdecLiftStateVoidPairTac]
def evalVdecLiftStateVoidPair : Tactic := fun stx => withRef stx do
  match stx with
  | `(tactic| vdec_lift state_void $a $m $h $f ($ac:num, $rc:num) ($[$os:vdecLiftOpt],*)) =>
      runVdecLiftState true a m h f ac (some rc) os
  | `(tactic| vdec_lift state_void $a $m $h $f ($ac:num, $rc:num)) =>
      runVdecLiftState true a m h f ac (some rc) #[]
  | _ => throwUnsupportedSyntax

end VDec.Extract.LiftMacro
