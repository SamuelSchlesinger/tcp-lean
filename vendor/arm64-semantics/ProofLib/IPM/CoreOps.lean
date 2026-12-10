/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Core
public import ProofLib.IPM.Memory
public meta import ProofLib.IPM.Engine

/-!
# Shared IPM Semantic Operations (`ProofLib.IPM.CoreOps`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Syntax-agnostic core operations shared across IPM frontends:
  - Open `ElimModal` pattern elimination (`destructSpatialHyp`, `introOnePat`).
  - Premise-directed forward lemma elaboration (`forwardLemmaCore`, `modLemmaCore`) that pulls
    target hypotheses *before* elaborating `e`, unifies implicit arguments from concrete hypothesis
    types, and auto-discharges `Prop` side-obligations (returning unsolved ones as clean subgoals).
  - Non-consuming borrowing (`keep := true`) supporting both pure extraction (`P ⊢ ⌜φ⌝`) and
    persistent projection (`P ⊢ R` with `[SepPersistent R]` or from `Δp`).
  - Unified multi-argument specialization & wand application (`specializeHypCore`) mixing terms
    (`∀ₛ`), pure proofs (`⌜φ⌝ -∗`), and spatial/persistent hypotheses (`P -∗`) in one step.
  - Typeclass-driven `CombineSepAs` hypothesis merging (`combineHypsCore`).
-/

public meta section

set_option autoImplicit false

namespace AtomSep.IPM.CoreOps

open Lean Meta Elab Tactic
open AtomSep.IPM AtomSep.IPM.Engine

/-! ## 1. Syntax-Agnostic ASTs (`IPat`, `SpecArg`, `HypRef`) -/

/-- Parsed IPM intro / destruct pattern. -/
inductive IPat where
  | ident (name : Name)
  | pers (name : Name)
  | pure (name : Name)
  | wild
  | conj (pats : List IPat)
  | tuple (pats : List IPat)
  | disj (l r : IPat)
  | mod (inner : IPat)
  deriving Inhabited

/-- Reference to a hypothesis in `Δs` or `Δp`. -/
structure HypRef where
  name : Name
  isPersHint : Bool := false
  deriving Inhabited

/-- Argument to multi-argument specialization / wand application. -/
inductive SpecArg where
  | term (stx : Term)
  | pure (stx : Term)
  | spatialHyp (name : Name)
  | persHyp (name : Name)
  | autoHypOrTerm (stx : Term) -- Used by Rocq-style syntax where bare `h` can be a spatial hyp or term
  deriving Inhabited

/-! ## 2. Enhanced Pure Side-Condition Discharge -/

/-- Enhanced deterministic solver for pure `Prop` side-obligations (slice bounds, non-empty lists,
    BitVec address arithmetic, `List.length` equalities). -/
def solvePureObligation (mvarId : MVarId) : TacticM Bool := do
  let saved ← saveState
  try
    let rest ← evalTacticAt (← `(tactic|
      first
      | rfl
      | assumption
      | decide
      | omega
      | (simp only [List.length_take, List.length_drop, List.length_append, List.length_set,
          List.length_map, List.length_cons, List.length_nil] at *; omega)
      | (intro h__; subst h__; simp at *; omega)
      | bv_omega)) mvarId
    if rest.isEmpty then
      return true
    else
      restoreState saved
      return false
  catch _ =>
    restoreState saved
    return false

/-! ## 3. Typeclass & Quantifier Helpers Over Any `IpmCtx` -/

private def mkSepExistsElimArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr × Expr :=
  let ex := mkApp (mkConst ctx.ops.sepExists [u]) α
  let hexElim := mkApp (mkConst ctx.ops.sepExistsElim [u]) α
  let hexL := mkApp (mkConst ctx.ops.sepExistsSepConjL [u]) α
  (ex, hexElim, hexL)

private def mkSepExistsIntroArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  let ex := mkApp (mkConst ctx.ops.sepExists [u]) α
  let hexIntro := mkApp (mkConst ctx.ops.sepExistsIntro [u]) α
  (ex, hexIntro)

private def mkSepForallIntroArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  let fa := mkApp (mkConst ctx.ops.sepForall [u]) α
  let hfaIntro := mkApp (mkConst ctx.ops.sepForallIntro [u]) α
  (fa, hfaIntro)

private def mkSepForallElimArgs (ctx : IpmCtx) (u : Level) (α : Expr) :
    Expr × Expr :=
  let fa := mkApp (mkConst ctx.ops.sepForall [u]) α
  let hfaElim := mkApp (mkConst ctx.ops.sepForallElim [u]) α
  (fa, hfaElim)

/-- Synthesize `ElimModal P ?P' Q` for `ctx`, returning `(P', inst)`. -/
def trySynthElimModalCtx? (ctx : IpmCtx) (p q : Expr) : MetaM (Option (Expr × Expr)) := do
  let p'Mv ← mkFreshExprMVar ctx.propTy
  let goalTy := ctx.mkApp ``AtomSep.IPM.ElimModal #[p, p'Mv, q]
  try
    match ← synthInstance? goalTy with
    | some inst =>
      let p' ← instantiateMVars p'Mv
      return some (p', inst)
    | none => return none
  catch _ =>
    return none

/-- Synthesize `ElimModal P ?P' Q` for `AtomSep.SepProp`, returning `(P', inst)`. -/
def trySynthElimModal? (p q : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthElimModalCtx? (IpmCtx.ofOps atomSepIpmOps) p q

/-- Synthesize `CombineSepAs P1 P2 ?Q` for `ctx`, returning `(Q, inst)`. -/
def trySynthCombineSepAsCtx? (ctx : IpmCtx) (p1 p2 : Expr) : MetaM (Option (Expr × Expr)) := do
  let qMv ← mkFreshExprMVar ctx.propTy
  let goalTy := ctx.mkApp ``AtomSep.IPM.CombineSepAs #[p1, p2, qMv]
  try
    match ← synthInstance? goalTy with
    | some inst =>
      let q ← instantiateMVars qMv
      return some (q, inst)
    | none => return none
  catch _ =>
    return none

/-- Synthesize `CombineSepAs P1 P2 ?Q` for `AtomSep.SepProp`, returning `(Q, inst)`. -/
def trySynthCombineSepAs? (p1 p2 : Expr) : MetaM (Option (Expr × Expr)) :=
  trySynthCombineSepAsCtx? (IpmCtx.ofOps atomSepIpmOps) p1 p2

/-- Synthesize `HasPersAndSep ctx.propTy`. -/
def trySynthHasPersAndSepCtx? (ctx : IpmCtx) : MetaM (Option Expr) := do
  try
    synthInstance? (ctx.mkApp ``AtomSep.IPM.EnvsEntails.HasPersAndSep #[])
  catch _ =>
    return none

/-! ## 4. Pattern Elimination (`destructSpatialHyp`) & Introduction (`introOnePat`) -/

/-- Apply an `IPat` to a named spatial hypothesis `hName` in `EnvsEntails Δp Δs Q`. -/
partial def destructSpatialHyp (mvarId : MVarId) (hName : String) (pat : IPat) :
    TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
      | throwError "IPM: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "IPM: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    match pat with
    | .wild =>
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p, Q, hpull]
      let [g] ← mvarId.apply prf | throwError "IPM: clear failed"
      return [← normIpmGoal g]
    | .ident nm =>
      let newName := nm.toString
      if newName == hName then
        return [mvarId]
      let he := ctx.mkEntailsRefl p
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit newName, Δp, Δs, Δs', p, p, Q, hpull, he]
      let [g] ← mvarId.apply prf | throwError "IPM: rename failed"
      return [← normIpmGoal g]
    | .pers nm =>
      let newName := nm.toString
      if let some inner := ctx.isPers? p then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_box
          #[mkStrLit newName, Δp, Δs, Δs', inner, Q, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: box elim failed"
        return [← normIpmGoal g]
      else if let some inst ← trySynthPersistentCtx? ctx p then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_persistentG
          #[mkStrLit newName, Δp, Δs, Δs', p, Q, inst, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: persistent intro failed"
        return [← normIpmGoal g]
      else
        throwError "IPM: hypothesis `{hName}` of type `{p}` is not `□ _` and has no `SepPersistent` instance"
    | .pure nm =>
      if let some φ := ctx.isPure? p then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_pure #[Δp, Δs, Δs', φ, Q, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: pure elim failed"
        let (_, g') ← g.intro nm
        return [← normIpmGoal g']
      else
        throwError "IPM: expected `⌜φ⌝` for pure pattern `{nm}`, got `{p}`"
    | .mod inner =>
      -- Open `ElimModal` dispatch: handles `|==> P`, `ptsToUninit addr len`, and user modalities!
      if let some (pInner, inst) ← trySynthElimModalCtx? ctx p Q then
        let tmp ← freshName Δp Δs' "__mod"
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_modal
          #[mkStrLit tmp, Δp, Δs, Δs', p, pInner, Q, inst, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: ElimModal elimination failed"
        destructSpatialHyp g tmp inner
      else
        throwError "IPM: cannot eliminate modality on `{p}` for goal `{Q}` (no `ElimModal` instance)"
    | .disj pl pr =>
      if let some (p1, p2) := ctx.isSepOr? p then
        let n1 ← freshName Δp Δs' "__orL"
        let n2 ← freshName Δp Δs' "__orR"
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_or
          #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', p1, p2, Q, hpull]
        let [g1, g2] ← mvarId.apply prf | throwError "IPM: sepOr elim failed"
        let gs1 ← destructSpatialHyp g1 n1 pl
        let gs2 ← destructSpatialHyp g2 n2 pr
        return gs1 ++ gs2
      else
        throwError "IPM: expected `P ∨ₛ Q` for disjunction pattern, got `{p}`"
    | .conj ps =>
      match ps with
      | [] => return [mvarId]
      | [p1] => destructSpatialHyp mvarId hName p1
      | p1 :: rest =>
        if let some (a, b) := ctx.isSepConj? p then
          let n1 ← freshName Δp Δs' "__c1"
          let n2 ← freshName Δp (ctx.mkEnvMkNode Δs' (ctx.mkEnvLeaf (mkStrLit n1) a)) "__c2"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
            #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', a, b, Q, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: sepConj elim failed"
          let gs1 ← destructSpatialHyp g n1 p1
          let mut out : List MVarId := []
          let restPat := match rest with | [r] => r | rs => .conj rs
          for g1 in gs1 do
            out := out ++ (← destructSpatialHyp g1 n2 restPat)
          return out
        else
          throwError "IPM: expected `P ∗ Q` for conjunction pattern, got `{p}`"
    | .tuple ps =>
      match ps with
      | [] => return [mvarId]
      | [p1] => destructSpatialHyp mvarId hName p1
      | p1 :: rest =>
        let restPat := match rest with | [r] => r | rs => .tuple rs
        if let some (u, α, Φ) := ctx.isSepExists? p then
          let tmp ← freshName Δp Δs' "__ex"
          let (ex, hexElim, hexL) := mkSepExistsElimArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_existsG
            #[α, ex, hexElim, hexL, mkStrLit tmp, Δp, Δs, Δs', Φ, Q, hpull] [u]
          let [g] ← mvarId.apply prf | throwError "IPM: sepExists elim failed"
          let varName := match p1 with
            | .pure nm | .ident nm => nm
            | .wild => `_
            | _ => `x
          let (_, g') ← g.intro varName
          destructSpatialHyp g' tmp restPat
        else if let some (a, b) := ctx.isSepConj? p then
          let n1 ← freshName Δp Δs' "__t1"
          let n2 ← freshName Δp (ctx.mkEnvMkNode Δs' (ctx.mkEnvLeaf (mkStrLit n1) a)) "__t2"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_sepConj
            #[mkStrLit n1, mkStrLit n2, Δp, Δs, Δs', a, b, Q, hpull]
          let [g] ← mvarId.apply prf | throwError "IPM: sepConj tuple elim failed"
          let gs1 ← destructSpatialHyp g n1 p1
          let mut out : List MVarId := []
          for g1 in gs1 do
            out := out ++ (← destructSpatialHyp g1 n2 restPat)
          return out
        else
          throwError "IPM: expected `∃ₛ` or `∗` for existential/tuple pattern, got `{p}`"

/-- Destruct a named spatial or persistent hypothesis using `pat`. -/
def destructHypCore (mvarId : MVarId) (hName : String) (pat : IPat) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM: expected EnvsEntails goal"
  if (← g.withContext do pullEnvName? Δs hName).isSome then
    destructSpatialHyp g hName pat
  else if let some (p, Δp', hpull) ← g.withContext do pullEnvName? Δp hName then
    let tmp ← g.withContext do freshName Δp Δs "__pcopy"
    let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
      #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
    let [g1] ← g.apply prf | throwError "IPM: persistent copy failed"
    destructSpatialHyp g1 tmp pat
  else
    throwError "IPM: hypothesis `{hName}` not found in spatial or persistent context"

/-- Introduce one `IPat` from the goal (`∀`, `∀ₛ`, `⌜φ⌝ -∗`, `P -∗`, `□ P -∗`). -/
partial def introOnePat (mvarId : MVarId) (pat : IPat) : TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let ty ← instantiateMVars (← mvarId.getType)
    if ty.isForall then
      match pat with
      | .pure nm | .ident nm =>
        let (_, g) ← mvarId.intro nm
        return [g]
      | .wild =>
        let (_, g) ← mvarId.intro `_
        return [g]
      | _ =>
        throwError "IPM intro: expected binder name or `_` for Lean `∀` binder"
    let (mvarId, freshH?) ←
      if (← parseEnvsEntailsCtx? ty).isSome then
        Pure.pure (mvarId, none)
      else
        ensureIpmGoal mvarId
    if let some hName := freshH? then
      return ← destructSpatialHyp mvarId hName pat
    mvarId.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
        | throwError "IPM intro: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepForall? Q then
        let (fa, hfaIntro) := mkSepForallIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.forall_introG #[α, fa, hfaIntro, Δp, Δs, Φ] [u]
        let [g] ← mvarId.apply prf | throwError "IPM intro: forall_intro failed"
        let nm := match pat with
          | .pure n | .ident n => n
          | .wild => `_
          | _ => `x
        let (_, g') ← g.intro nm
        return [← normIpmGoal g']
      else if let some (p, q) := ctx.isSepImp? Q then
        match pat with
        | .pure nm =>
          if let some φ := ctx.isPure? p then
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_pure #[Δp, Δs, φ, q]
            let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_pure failed"
            let (_, g') ← g.intro nm
            return [← normIpmGoal g']
          else
            throwError "IPM intro: expected `⌜φ⌝ -∗ _` for pure pattern `{nm}`, got `{Q}`"
        | .wild =>
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_drop #[Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_drop failed"
          return [← normIpmGoal g]
        | .pers nm =>
          if let some inner := ctx.isPers? p then
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_box
              #[mkStrLit nm.toString, Δp, Δs, inner, q]
            let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_box failed"
            return [← normIpmGoal g]
          else if let some inst ← trySynthPersistentCtx? ctx p then
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_persG
              #[mkStrLit nm.toString, Δp, Δs, p, q, inst]
            let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_pers failed"
            return [← normIpmGoal g]
          else
            throwError "IPM intro: `{p}` is not `□ _` and has no `SepPersistent` instance"
        | .ident nm =>
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
            #[mkStrLit nm.toString, Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_spatial failed"
          return [← normIpmGoal g]
        | other =>
          let tmp ← freshName Δp Δs "__intro"
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
            #[mkStrLit tmp, Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM intro: wand_intro_spatial failed"
          destructSpatialHyp g tmp other
      else
        throwError "IPM intro: cannot introduce `{Q}` (expected `∀ₛ` or `-∗`)"

/-! ## 5. Premise-Directed Lemma Elaboration & Forward Application -/

/-- Fold a non-empty list of spatial/persistent hypotheses into a single temporary spatial leaf
    whose type is right-associated `P1 ∗ (P2 ∗ ...)`. Persistent hypotheses are copied cleanly
    without consuming them from `Δp`. -/
def preparePremiseLeaf (g0 : MVarId) (refs : List HypRef) : TacticM (MVarId × String) := do
  let mut g ← normIpmGoal g0
  let mut spatialNames : List String := []
  for r in refs do
    let hName := r.name.toString
    let (nextG, sName) ← g.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
        | throwError "IPM: expected EnvsEntails goal"
      if !r.isPersHint then
        if (← pullEnvName? Δs hName).isSome then
          return (g, hName)
      if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let tmp ← freshName Δp Δs s!"__p_{hName}"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
        let [g1] ← g.apply prf | throwError "IPM: persistent copy failed for `{hName}`"
        return (← normIpmGoal g1, tmp)
      else if (← pullEnvName? Δs hName).isSome then
        return (g, hName)
      else
        throwError "IPM: hypothesis `{hName}` not found"
    g := nextG
    spatialNames := spatialNames ++ [sName]
  match spatialNames.reverse with
  | [] => throwError "IPM: empty hypothesis list"
  | [single] => return (g, single)
  | last :: restRev =>
    let mut acc := last
    for hLeft in restRev do
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "IPM: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "IPM: spatial hypothesis `{acc}` not found"
        let tmp ← freshName Δp Δs2 "__comb"
        let prf := ctx.mkApp ``EnvsEntails.combine_spatial
          #[mkStrLit tmp, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
        let [gNext] ← g1.apply prf | throwError "IPM: combine_spatial failed"
        return (← normIpmGoal gNext, tmp)
      g := nextG
      acc := nextAcc
    return (g, acc)

/-- Elaborate a Lean lemma `e` against a concrete premise `pSrc`, peeling trailing `∀` / `Prop`
    binders, unifying the lemma's LHS with `pSrc`, and auto-discharging pure `Prop` obligations.
    Returns `(pSrcMatched, pDst, entailProof, remainingSideGoals)`. -/
def elabPremiseDirected (ctx : IpmCtx) (e : Term) (pSrc? : Option Expr) (expectBupd : Bool) :
    TacticM (Expr × Expr × Expr × List MVarId) := do
  -- Elaborate `e` without forcing an expected type first so trailing `Prop` parameters stay peelable.
  let eRaw ← elabTerm e none
  let eRawTy ← instantiateMVars (← inferType eRaw)
  let (mvars, _, bodyTy) ← forallMetaTelescopeReducing eRawTy
  let eApplied := mkAppN eRaw mvars
  let bodyTy ← whnf (← instantiateMVars bodyTy)
  let (a, b, heRaw) ←
    if let some (a, b) := ctx.isEntails? bodyTy then
      Pure.pure (a, b, eApplied)
    else match bodyTy.getAppFnArgs with
      | (``Eq, #[_, a, b]) =>
        if expectBupd then
          throwError "IPM: expected `P ⊢ |==> Q`, got equality `{bodyTy}`"
        Pure.pure (a, b, mkApp3 (mkConst ctx.ops.entailsOfEq) a b eApplied)
      | _ =>
        throwError "IPM: lemma must have type `P ⊢ Q` or `P = Q`, got `{bodyTy}`"
  let (pSrcMatched, pDst, heFinal) ← do
    if let some pSrc := pSrc? then
      let ok ← (withTransparency .reducible (isDefEq a pSrc)) <||> isDefEq a pSrc
      if !ok then
        let a' ← instantiateMVars a
        throwError "IPM: lemma premise `{a'}` does not match hypothesis `{pSrc}`"
    let a ← instantiateMVars a
    let b ← instantiateMVars b
    if expectBupd then
      if let some bInner := ctx.isBupd? b then
        Pure.pure (a, bInner, heRaw)
      else
        throwError "IPM: expected view-shift conclusion `|==> _`, got `{b}`"
    else
      Pure.pure (a, b, heRaw)
  -- Discharge any unassigned `Prop` metavariables created by peeling binders.
  let mut unsolved : List MVarId := []
  for mv in mvars do
    let mvid := mv.mvarId!
    if !(← mvid.isAssigned) then
      let mvTy ← instantiateMVars (← mvid.getType)
      if ← isProp mvTy then
        if !(← solvePureObligation mvid) then
          unsolved := unsolved ++ [mvid]
      else
        unsolved := unsolved ++ [mvid]
  let pSrcFinal ← instantiateMVars pSrcMatched
  let pDstFinal ← instantiateMVars pDst
  let heFinal ← instantiateMVars heFinal
  return (pSrcFinal, pDstFinal, heFinal, unsolved)

/-- Collect unassigned metavariables from `extra` that are not already tracked in `sideGoals`
    or already present in `targetMvars` (deduplicated, preserving order). -/
private def filterExtraHoles (sideGoals : List MVarId) (targetMvars : Array MVarId)
    (extra : List MVarId) : MetaM (List MVarId) := do
  let mut acc : List MVarId := []
  for m in extra do
    if !(← m.isAssigned) && !sideGoals.contains m && !targetMvars.contains m && !acc.contains m then
      acc := acc ++ [m]
  return acc

/-- Forward-apply a Lean entailment lemma `e : P ⊢ Q` (or `P = Q`), either:
    - `usingRefs = []`: asserts from `emp` or auto-matches a single hyp in `Δs`/`Δp`.
    - `usingRefs = [h1, ...]` with `keep = false`: consumes spatial hyps (copies persistent hyps).
    - `usingRefs = [h]` with `keep = true`: non-consuming borrow (supports `P ⊢ ⌜φ⌝` or `[SepPersistent Q]` or persistent `h`!). -/
def forwardLemmaCore (mvarId : MVarId) (e : Term) (usingRefs : List HypRef) (keep : Bool)
    (pat : IPat) : TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let g0 ← normIpmGoal g0
  if keep then
    match usingRefs with
    | [ref] =>
      let hName := ref.name.toString
      g0.withContext do
        let g0Ty ← g0.getType
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
          | throwError "IPM: expected EnvsEntails goal"
        let targetMvars ← getMVarsNoDelayed g0Ty
        -- Case 1: Persistent hypothesis in `Δp` (borrowing is always free!)
        if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
          let p ← instantiateMVars p
          let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some p) false
          if let some φ := ctx.isPure? pDst then
            let prf := ctx.mkApp ``EnvsEntails.elim_pers_assert_pure
              #[Δp, Δp', Δs, pSrc, Q, φ, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_pers_assert_pure failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let nm := match pat with | .pure n | .ident n => n | .wild => `_ | _ => `hp
            let (_, g2) ← g1.intro nm
            return sideGoals ++ extraHoles ++ [← normIpmGoal g2]
          else
            match pat with
            | .pers nm =>
              let prf2 := ctx.mkApp ``EnvsEntails.copy_pers_entails
                #[mkStrLit nm.toString, Δp, Δp', Δs, pSrc, pDst, Q, hpull, he]
              let gDirect :: extra ← g0.apply prf2 | throwError "IPM: copy_pers_entails failed"
              let extraHoles ← filterExtraHoles sideGoals targetMvars extra
              return sideGoals ++ extraHoles ++ [← normIpmGoal gDirect]
            | _ =>
              let tmp ← freshName Δp Δs "__borrow"
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
                #[mkStrLit tmp, Δp, Δp', Δs, pSrc, pDst, Q, hpull, he]
              let g1 :: extra ← g0.apply prf | throwError "IPM: copy_pers_entails failed"
              let extraHoles ← filterExtraHoles sideGoals targetMvars extra
              let g1 ← normIpmGoal g1
              let gs ← destructHypCore g1 tmp pat
              return sideGoals ++ extraHoles ++ gs
        -- Case 2: Spatial hypothesis in `Δs` (borrowing supports `⌜φ⌝` or `[SepPersistent pDst]` / `□ _`)
        else if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
          let p ← instantiateMVars p
          let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some p) false
          if let some φ := ctx.isPure? pDst then
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_assert_pure
              #[Δp, Δs, Δs', pSrc, Q, φ, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_spatial_assert_pure failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let nm := match pat with | .pure n | .ident n => n | .wild => `_ | _ => `hp
            let (_, g2) ← g1.intro nm
            return sideGoals ++ extraHoles ++ [← normIpmGoal g2]
          else if let some inst ← trySynthPersistentCtx? ctx pDst then
            let some hPersAnd ← trySynthHasPersAndSepCtx? ctx
              | throwError "IPM: no `HasPersAndSep` instance for `{ctx.propTy}`"
            let outName := match pat with | .pers n | .ident n => n.toString | _ => "__bpers"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_borrow_persG
              #[hPersAnd, mkStrLit outName, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
            let g1 :: extra ← g0.apply prf | throwError "IPM: elim_spatial_borrow_pers failed"
            let extraHoles ← filterExtraHoles sideGoals targetMvars extra
            let g1 ← normIpmGoal g1
            match pat with
            | .pers _ | .ident _ => return sideGoals ++ extraHoles ++ [g1]
            | _ =>
              let gs ← destructHypCore g1 outName pat
              return sideGoals ++ extraHoles ++ gs
          else
            throwError "IPM: non-consuming borrow from spatial `{hName}` requires a pure `⌜φ⌝` or persistent conclusion, got `{pDst}`"
        else
          throwError "IPM: hypothesis `{hName}` not found"
    | _ =>
      throwError "IPM: non-consuming borrow (`keeping`/`borrowing`) takes a single hypothesis"
  else if usingRefs.isEmpty then
    g0.withContext do
      let g0Ty ← g0.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed g0Ty
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e none false
      let tmp ← freshName Δp Δs "__lem"
      if ctx.isEmp pSrc then
        let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvBy Δs (fun _ => false)
        let prf := ctx.mkApp ``EnvsEntails.assert_spatial
          #[mkStrLit tmp, Δp, Δs, ΔsEmpty, ΔsKeep, pDst, Q, hsplit]
        let gArg :: gCont :: extra ← g0.apply prf | throwError "IPM: assert_spatial failed"
        let gEnt :: _ ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[]) | throwError "IPM: stop failed"
        let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
        gEnt.assign <| mkAppN (mkConst ctx.ops.entailsTrans)
          #[lhs, ctx.mkEmp, pDst, mkApp (mkConst ctx.ops.affineElim) lhs, he]
        let heMvars ← getMVarsNoDelayed he
        let extraHoles ← filterExtraHoles sideGoals targetMvars (extra ++ heMvars.toList)
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δs', hpull) ← pullEnvBy? Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
        let gCont :: extra ← g0.apply prf | throwError "IPM: elim_spatial_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δp', hpull) ← pullEnvBy? Δp (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit "__pc", Δp, Δp', Δs, pSrc, Q, hpull]
        let g1 :: _ ← g0.apply prf | throwError "IPM: persistent copy failed"
        let g1 ← normIpmGoal g1
        let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM: expected EnvsEntails"
        let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 "__pc"
          | throwError "IPM: missing __pc"
        let prf2 := ctx1.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, hpull1, he]
        let gCont :: extra ← g1.apply prf2 | throwError "IPM: elim_spatial_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else
        throwError "IPM: no hypothesis in context matches premise `{pSrc}`"
  else
    let (g, combName) ← preparePremiseLeaf g0 usingRefs
    g.withContext do
      let gTy ← g.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed gTy
      let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
        | throwError "IPM: combined hypothesis `{combName}` not found"
      let pComb ← instantiateMVars pComb
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some pComb) false
      let tmp ← freshName Δp Δs' "__lem"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
      let gCont :: extra ← g.apply prf | throwError "IPM: elim_spatial_entails failed"
      let extraHoles ← filterExtraHoles sideGoals targetMvars extra
      let gs ← destructSpatialHyp gCont tmp pat
      return sideGoals ++ extraHoles ++ gs

/-- Apply a view-shift lemma `e : P ⊢ |==> P'` inside an `ElimBupd` goal. -/
def modLemmaCore (mvarId : MVarId) (e : Term) (usingRefs : List HypRef) (pat : IPat) :
    TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let g0 ← normIpmGoal g0
  if usingRefs.isEmpty then
    g0.withContext do
      let g0Ty ← g0.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? g0Ty
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed g0Ty
      let some inst ← trySynthElimBupdCtx? ctx Q
        | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e none true
      let tmp ← freshName Δp Δs "__bupd"
      if ctx.isEmp pSrc then
        let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvBy Δs (fun _ => false)
        let prf := ctx.mkApp ``EnvsEntails.assert_spatial
          #[mkStrLit "__bupd_raw", Δp, Δs, ΔsEmpty, ΔsKeep, ctx.mkBupd pDst, Q, hsplit]
        let gArg :: gCont :: extra ← g0.apply prf | throwError "IPM: assert_spatial failed"
        let gEnt :: _ ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[]) | throwError "IPM: stop failed"
        let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
        gEnt.assign <| mkAppN (mkConst ctx.ops.entailsTrans)
          #[lhs, ctx.mkEmp, ctx.mkBupd pDst,
            mkApp (mkConst ctx.ops.affineElim) lhs, he]
        let heMvars ← getMVarsNoDelayed he
        let extraHoles ← filterExtraHoles sideGoals targetMvars (extra ++ heMvars.toList)
        let gs ← destructSpatialHyp gCont "__bupd_raw" (.mod pat)
        return sideGoals ++ extraHoles ++ gs
      else if let some (_, _, Δs', hpull) ← pullEnvBy? Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
        let gCont :: extra ← g0.apply prf | throwError "IPM: elim_spatial_bupd_entails failed"
        let extraHoles ← filterExtraHoles sideGoals targetMvars extra
        let gs ← destructSpatialHyp gCont tmp pat
        return sideGoals ++ extraHoles ++ gs
      else
        throwError "IPM: no spatial hypothesis matches view-shift premise `{pSrc}`"
  else
    let (g, combName) ← preparePremiseLeaf g0 usingRefs
    g.withContext do
      let gTy ← g.getType
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
        | throwError "IPM: expected EnvsEntails goal"
      let targetMvars ← getMVarsNoDelayed gTy
      let some inst ← trySynthElimBupdCtx? ctx Q
        | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
      let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
        | throwError "IPM: combined hypothesis `{combName}` not found"
      let pComb ← instantiateMVars pComb
      let (pSrc, pDst, he, sideGoals) ← elabPremiseDirected ctx e (some pComb) true
      let tmp ← freshName Δp Δs' "__bupd"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, he]
      let gCont :: extra ← g.apply prf | throwError "IPM: elim_spatial_bupd_entails failed"
      let extraHoles ← filterExtraHoles sideGoals targetMvars extra
      let gs ← destructSpatialHyp gCont tmp pat
      return sideGoals ++ extraHoles ++ gs

/-! ## 6. Multi-Argument Specialization & Wand Application -/

/-- Apply one `SpecArg` to spatial or persistent hypothesis `hName`, returning `(nextGoal, outName, sideGoals)`.
    If `hName` is persistent, creates a fresh spatial/persistent leaf on the first step so `hName`
    itself remains intact in `Δp`. -/
private partial def specializeOneStep (mvarId : MVarId) (hName : String) (arg : SpecArg) :
    TacticM (MVarId × String × List MVarId) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let gTy ← g.getType
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
      | throwError "IPM specialize: expected EnvsEntails goal"
    let targetMvars ← getMVarsNoDelayed gTy
    -- Helper to apply a single step on spatial `hName : p`
    let stepSpatial (p Δs' hpull : Expr) : TacticM (MVarId × String × List MVarId) := do
      let p ← instantiateMVars p
      -- Resolve `autoHypOrTerm` by checking `p`'s head connective (`∀ₛ` vs `-∗`)
      let resolvedArg ← match arg with
        | .autoHypOrTerm stx =>
          if (ctx.isSepForall? p).isSome then
            Pure.pure (.term stx)
          else if (ctx.isSepImp? p).isSome then
            if stx.raw.isIdent then
              Pure.pure (.spatialHyp stx.raw.getId)
            else
              throwError "IPM specialize: expected hypothesis name for wand `{p}`, got `{stx}`"
          else
            throwError "IPM specialize: `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
        | other => Pure.pure other
      match resolvedArg with
      | .term t =>
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          let (fa, hfaElim) := mkSepForallElimArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_forallG
            #[α, fa, hfaElim, mkStrLit hName, Δp, Δs, Δs', Φ, Q, hpull, tVal] [u]
          let g' :: extra ← g.apply prf | throwError "IPM specialize: elim_spatial_forall failed"
          let extraHoles ← filterExtraHoles [] targetMvars extra
          return (← normIpmGoal g', hName, extraHoles)
        else
          throwError "IPM specialize: `{hName}` is not `∀ₛ` for term argument, got `{p}`"
      | .pure t =>
        if let some (pre, post) := ctx.isSepImp? p then
          if let some φ := ctx.isPure? (← instantiateMVars pre) then
            let (hφ, side) ←
              if t.raw.isOfKind ``Lean.Parser.Term.hole then
                let mv ← mkFreshExprMVar φ .syntheticOpaque `hpure
                if ← solvePureObligation mv.mvarId! then
                  Pure.pure (mv, [])
                else
                  Pure.pure (mv, [mv.mvarId!])
              else
                Pure.pure (← elabTermEnsuringType t φ, [])
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_pure
              #[mkStrLit hName, Δp, Δs, Δs', φ, post, Q, hpull, hφ]
            let g' :: extra ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_pure failed"
            let extraHoles ← filterExtraHoles side targetMvars extra
            return (← normIpmGoal g', hName, side ++ extraHoles)
          else
            throwError "IPM specialize: `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "IPM specialize: `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      | .spatialHyp aNm =>
        let aName := aNm.toString
        if let some (pPre, pPost) := ctx.isSepImp? p then
          if let some (pA, Δs2, hpullA) ← pullEnvName? Δs' aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
              #[mkStrLit hName, Δp, Δs, Δs', Δs2, pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp failed"
            return (← normIpmGoal g', hName, [])
          else if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName, [])
          else
            throwError "IPM specialize: argument hypothesis `{aName}` not found"
        else
          throwError "IPM specialize: `{hName}` is not a wand `P -∗ R`, got `{p}`"
      | .persHyp aNm =>
        let aName := aNm.toString
        if let some (pPre, pPost) := ctx.isSepImp? p then
          if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "IPM specialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let g' :: _ ← g.apply prf | throwError "IPM specialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName, [])
          else
            throwError "IPM specialize: persistent argument `{aName}` not found in `Δp`"
        else
          throwError "IPM specialize: `{hName}` is not a wand `P -∗ R`, got `{p}`"
      | .autoHypOrTerm _ => unreachable!
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      stepSpatial p Δs' hpull
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      -- Copy persistent hypothesis to a fresh spatial leaf, then apply the step cleanly!
      let tmp ← freshName Δp Δs s!"__sp_{hName}"
      let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
        #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
      let g1 :: _ ← g.apply prfCopy | throwError "IPM specialize: persistent copy failed"
      specializeOneStep g1 tmp arg
    else
      throwError "IPM specialize: hypothesis `{hName}` not found"

/-- Specialize hypothesis `hName` with a list of arguments, optionally destructing the resulting
    hypothesis using `pat?` (when `pat? = none`, keeps the specialized hypothesis in-place under
    `hName`, or a fresh copy if `hName` was persistent). -/
def specializeHypCore (mvarId : MVarId) (hName : String) (args : List SpecArg)
    (pat? : Option IPat) : TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g0
  let mut curName := hName
  let mut sideGoals : List MVarId := []
  for a in args do
    let (gNext, nextName, sides) ← specializeOneStep cur curName a
    cur := gNext
    curName := nextName
    sideGoals := sideGoals ++ sides
  match pat? with
  | none => return sideGoals ++ [cur]
  | some pat =>
    let gs ← destructHypCore cur curName pat
    return sideGoals ++ gs

/-! ## 7. Typeclass-Driven `CombineSepAs` Hypothesis Merging -/

/-- Combine 2+ spatial hypotheses `[h1, h2, ...]` right-to-left using `CombineSepAs` (automatically
    merging adjacent `ptsToUninit` / `ptsTo` slices, falling back to `P1 ∗ P2`). -/
def combineHypsCore (mvarId : MVarId) (names : List String) (outName : String) :
    TacticM (List MVarId) := do
  let (g0, _) ← ensureIpmGoal mvarId
  let mut g ← normIpmGoal g0
  match names.reverse with
  | [] | [_] => throwError "IPM combine: need at least two spatial hypotheses"
  | last :: restRev =>
    let mut acc := last
    let totalSteps := restRev.length
    let mut stepIdx := 0
    for hLeft in restRev do
      stepIdx := stepIdx + 1
      let isLast := stepIdx == totalSteps
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "IPM combine: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "IPM combine: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "IPM combine: spatial hypothesis `{acc}` not found"
        let p1 ← instantiateMVars p1
        let p2 ← instantiateMVars p2
        let targetName ← if isLast then Pure.pure outName else freshName Δp Δs2 "__comb"
        if let some (r, inst) ← trySynthCombineSepAsCtx? ctx p1 p2 then
          let prf := ctx.mkApp ``EnvsEntails.combine_spatial_as
            #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, r, Q, inst, hpull1, hpull2]
          let [gNext] ← g1.apply prf | throwError "IPM combine: combine_spatial_as failed"
          return (← normIpmGoal gNext, targetName)
        else
          let prf := ctx.mkApp ``EnvsEntails.combine_spatial
            #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
          let [gNext] ← g1.apply prf | throwError "IPM combine: combine_spatial failed"
          return (← normIpmGoal gNext, targetName)
      g := nextG
      acc := nextAcc
    return [g]

/-! ## 8. Goal Connectives, Backward Chaining, Framing, & Housekeeping -/

def startCore (mvarId : MVarId) (pat? : Option IPat) : TacticM (List MVarId) := do
  let (g', hName?) ← ensureIpmGoal mvarId
  match pat?, hName? with
  | some pat, some h => destructSpatialHyp g' h pat
  | none, some h => return [← autoSplitSpatial g' h]
  | _, none => return [← normIpmGoal g']

def stopCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let some (ctx, _, _, _) ← mvarId.withContext do parseEnvsEntailsCtx? (← mvarId.getType)
    | throwError "IPM stop: goal is not an `EnvsEntails`"
  let [g'] ← mvarId.apply (ctx.mkApp ``EnvsEntails.stop #[])
    | throwError "IPM stop: goal is not an `EnvsEntails`"
  return [g']

def introsCore (mvarId : MVarId) (pats : List IPat) : TacticM (List MVarId) := do
  let mut goals := [mvarId]
  for pat in pats do
    let mut nextGoals : List MVarId := []
    for g in goals do
      nextGoals := nextGoals ++ (← introOnePat g pat)
    goals := nextGoals
  return goals

def existsCore (mvarId : MVarId) (ws : List Term) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur := g
  for w in ws do
    let g1 ← normIpmGoal cur
    let next ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "IPM exists: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepExists? Q then
        let wVal ← elabTerm w (some α)
        let (ex, hexIntro) := mkSepExistsIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.exists_introG #[α, ex, hexIntro, Δp, Δs, Φ, wVal] [u]
        let [g'] ← g1.apply prf | throwError "IPM exists: exists_intro failed"
        return g'
      else
        throwError "IPM exists: goal is not an existential `∃ₛ`, got `{Q}`"
    cur := next
  return [cur]

def modIntroCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM modIntro: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isBupd? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.bupd_intro #[])
        | throwError "IPM modIntro: bupd_intro failed"
      return [g']
    else if (ctx.isPers? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.pers_intro #[])
        | throwError "IPM modIntro: pers_intro failed"
      return [g']
    else
      throwError "IPM modIntro: goal is neither `|==> _` nor `□ _`, got `{Q}`"

def pureIntroCore (mvarId : MVarId) : TacticM (List MVarId) := do
  -- If `split` on `⌜φ⌝ ∗ Q` already lowered the goal into a plain Lean `Prop`, succeed cleanly!
  let rawTy ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let allOps ← getAllIpmOps
  let isLogicGoal :=
    (← parseEnvsEntailsCtx? rawTy).isSome ||
    allOps.any fun ops =>
      rawTy.isAppOfArity ops.entails 2 ||
      (ops.reaches?.any fun r => rawTy.isAppOfArity r 4)
  if !isLogicGoal then
    if ← mvarId.withContext (isProp rawTy) then
      return [mvarId]
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM pure: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return []
    else if (ctx.isPure? Q).isSome then
      let [gPure] ← g.apply (ctx.mkApp ``EnvsEntails.pure_intro #[])
        | throwError "IPM pure: pure_intro failed"
      return [gPure]
    else
      throwError "IPM pure: goal is not `⌜φ⌝` or `emp`, got `{Q}`"

def leftCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM left: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_left #[])
    | throwError "IPM left: goal is not `Q1 ∨ₛ Q2`"
  return [g']

def rightCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "IPM right: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_right #[])
    | throwError "IPM right: goal is not `Q1 ∨ₛ Q2`"
  return [g']

def splitAutoCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM split: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isSepAnd? Q).isSome then
      g.apply (ctx.mkApp ``EnvsEntails.sepAnd_intro #[])
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
      else if (ctx.isPure? q2).isSome then
        g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
      else if (ctx.isPers? q1).isSome then
        g.apply (ctx.mkApp ``EnvsEntails.pers_sepConj_intro #[])
      else
        throwError "IPM split: for spatial `Q1 ∗ Q2`, specify which hypotheses go left or right"
    else
      throwError "IPM split: goal is not `∧ₛ`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or `□ P ∗ Q`, got `{Q}`"

def splitPartitionCore (mvarId : MVarId) (sendLeft : Bool) (names : Array String) :
    TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM split: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if let some (q1, q2) := ctx.isSepConj? Q then
      let pred := if sendLeft then (fun n => names.contains n) else (fun n => !names.contains n)
      let (Δs1, Δs2, hsplit) ← splitEnvBy Δs pred
      let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
        #[Δp, Δs, Δs1, Δs2, q1, q2, hsplit]
      let [g1, g2] ← g.apply prf | throwError "IPM split: sepConj_intro failed"
      return [← normIpmGoal g1, ← normIpmGoal g2]
    else
      throwError "IPM split: goal is not `Q1 ∗ Q2`, got `{Q}`"

def exactHypCore (mvarId : MVarId) (hName : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM exact: expected EnvsEntails goal"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      if !(← atomsMatch p Q) && !(← isDefEq p Q) then
        throwError "IPM exact: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact
        #[Δp, Δs, Δs', p, Q, hpull, ctx.mkEntailsRefl p]
      let _ ← g.apply prf
      return []
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      if let some q1 := ctx.isPers? Q then
        if !(← atomsMatch p q1) && !(← isDefEq p q1) then
          throwError "IPM exact: persistent hypothesis `{hName}` has type `{p}`, expected `{q1}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl (ctx.mkPers p)]
        let _ ← g.apply prf
        return []
      else
        if !(← atomsMatch p Q) && !(← isDefEq p Q) then
          throwError "IPM exact: persistent hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl p]
        let _ ← g.apply prf
        return []
    else
      throwError "IPM exact: hypothesis `{hName}` not found"

def assumptionCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM assumption: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      return []
    if let some (isPers, p, rem, hpull) ← findMatchingHyp? Δp Δs Q none then
      let he := ctx.mkEntailsRefl p
      let prf :=
        if isPers then
          ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
        else
          ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
      let _ ← g.apply prf
      return []
    else
      throwError "IPM assumption: no matching hypothesis for `{Q}`"

private partial def peelWandToGoal? (ctx : IpmCtx) (p Q : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let p ← instantiateMVars p
  if let some (pre, post) := ctx.isSepImp? p then
    if (← atomsMatch post Q) || (← isDefEq post Q) then
      return some (pre, post, ctx.mkEntailsRefl p)
    else if let some (pre2, post2, hsub) ← peelWandToGoal? ctx post Q then
      let wand1 := ctx.mkSepImp pre2 post2
      let hmono := mkAppN (mkConst ctx.ops.sepImpMono)
        #[pre, pre, post, wand1, ctx.mkEntailsRefl pre, hsub]
      let hunc := ctx.mkApp ``EnvsEntails.wand_uncurry #[pre, pre2, post2]
      let prf := mkApp5 (mkConst ctx.ops.entailsTrans) p
        (ctx.mkSepImp pre wand1)
        (ctx.mkSepImp (ctx.mkSepConj pre pre2) post2)
        hmono hunc
      return some (ctx.mkSepConj pre pre2, post2, prf)
    else
      return none
  return none

def applyHypCore (mvarId : MVarId) (hName : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM apply: expected EnvsEntails goal"
    let tryApply (isPers : Bool) (p rem hpull : Expr) : TacticM (List MVarId) := do
      let p ← instantiateMVars p
      if let some (pre, post, hunc) ← peelWandToGoal? ctx p Q then
        let uncurriedP := ctx.mkSepImp pre post
        let hq := ctx.mkEntailsRefl post
        if isPers then
          let tmp ← freshName Δp Δs "__wand"
          let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_entails
            #[mkStrLit tmp, Δp, rem, Δs, p, uncurriedP, Q, hpull, hunc]
          let [g1] ← g.apply prfCopy | throwError "IPM apply: copy_pers_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "IPM apply: expected EnvsEntails"
          let some (_, Δp1', hpull1) ← g1.withContext do pullEnvName? Δp1 tmp
            | throwError "IPM apply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_pers_wand
            #[Δp1, Δp1', Δs1, pre, post, Q1, hpull1, hq]
          let [gPre] ← g1.apply prf | throwError "IPM apply: wand application failed"
          return [← normIpmGoal gPre]
        else
          let tmp ← freshName Δp rem "__wand"
          let prfEnt := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit tmp, Δp, Δs, rem, p, uncurriedP, Q, hpull, hunc]
          let [g1] ← g.apply prfEnt | throwError "IPM apply: elim_spatial_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "IPM apply: expected EnvsEntails"
          let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 tmp
            | throwError "IPM apply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_spatial_wand
            #[Δp1, Δs1, Δs1', pre, post, Q1, hpull1, hq]
          let [gPre] ← g1.apply prf | throwError "IPM apply: wand application failed"
          return [← normIpmGoal gPre]
      else
        if !(← atomsMatch p Q) && !(← isDefEq p Q) then
          throwError "IPM apply: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let he := ctx.mkEntailsRefl p
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
          else
            ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
        let _ ← g.apply prf
        return []
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      tryApply false p Δs' hpull
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      tryApply true p Δp' hpull
    else
      throwError "IPM apply: hypothesis `{hName}` not found"

def applyLemmaCore (mvarId : MVarId) (e : Term) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let gTy ← g.getType
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? gTy
      | throwError "IPM apply: expected EnvsEntails goal"
    let targetMvars ← getMVarsNoDelayed gTy
    let saved ← saveState
    let eVal ←
      try
        let pSrcMv ← mkFreshExprMVar ctx.propTy
        let expectedTy := mkApp2 (mkConst ctx.ops.entails) pSrcMv Q
        elabTerm e (some expectedTy)
      catch _ =>
        restoreState saved
        elabTerm e none
    let eTy ← instantiateMVars (← inferType eVal)
    let (mvars, _, bodyTy) ← forallMetaTelescopeReducing eTy
    let eApp := mkAppN eVal mvars
    let bodyTy ← whnf (← instantiateMVars bodyTy)
    let (pSrc, pDst, he) ←
      if let some (a, b) := ctx.isEntails? bodyTy then
        Pure.pure (a, b, eApp)
      else match bodyTy.getAppFnArgs with
        | (``Eq, #[_, a, b]) =>
          Pure.pure (a, b, mkApp3 (mkConst ctx.ops.entailsOfEq) a b eApp)
        | _ => throwError "IPM apply: term must have type `P ⊢ Q` or `P = Q`, got `{bodyTy}`"
    if !(← atomsMatch pDst Q) && !(← isDefEq pDst Q) then
      throwError "IPM apply: conclusion `{← instantiateMVars pDst}` does not match goal `{Q}`"
    let mut sideGoals : List MVarId := []
    for mv in mvars do
      let mvid := mv.mvarId!
      if !(← mvid.isAssigned) then
        let mvTy ← instantiateMVars (← mvid.getType)
        if ← isProp mvTy then
          if !(← solvePureObligation mvid) then
            sideGoals := sideGoals ++ [mvid]
        else
          sideGoals := sideGoals ++ [mvid]
    let pSrc ← instantiateMVars pSrc
    let he ← instantiateMVars he
    let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, pSrc, he]
    let g' :: extra ← g.apply prf | throwError "IPM apply: conseq_goal failed"
    let extraHoles ← filterExtraHoles sideGoals targetMvars extra
    return ((← normIpmGoal g') :: extraHoles) ++ sideGoals

def clearHypsCore (mvarId : MVarId) (names : List String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g
  for hName in names do
    cur ← cur.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← cur.getType)
        | throwError "IPM clear: expected EnvsEntails goal"
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "IPM clear: spatial clear failed"
        normIpmGoal g'
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "IPM clear: persistent clear failed"
        normIpmGoal g'
      else
        throwError "IPM clear: hypothesis `{hName}` not found"
  return [cur]

def renameHypCore (mvarId : MVarId) (h1 h2 : String) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "IPM rename: expected EnvsEntails goal"
    if (← pullEnvName? Δs h1).isSome then
      destructSpatialHyp g h1 (.ident (Name.mkSimple h2))
    else if let some (p, Δp', hpull) ← pullEnvName? Δp h1 then
      let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
        #[mkStrLit h2, Δp, Δp', Δs, p, p, Q, hpull, ctx.mkEntailsRefl p]
      let [g1] ← g.apply prf | throwError "IPM rename: persistent copy failed"
      clearHypsCore g1 [h1]
    else
      throwError "IPM rename: hypothesis `{h1}` not found"

private partial def autoSplitPers (mvarId : MVarId) (hName : String) : MetaM MVarId := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType) | return mvarId
    let some (p, Δp', hpull) ← pullEnvName? Δp hName | return mvarId
    let p ← instantiateMVars p
    if ctx.isEmp p then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_emp #[Δp, Δp', Δs, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      normIpmGoal g
    else if let some inner := ctx.isPers? p then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_box
        #[mkStrLit hName, Δp, Δp', Δs, inner, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      autoSplitPers g hName
    else if let some (p1, p2) := ctx.isSepConj? p then
      let n1 ← freshName Δp' Δs hName
      let n2 ← freshName (ctx.mkEnvMkNode Δp' (ctx.mkEnvLeaf (mkStrLit n1) p1)) Δs hName
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_sepConj
        #[mkStrLit n1, mkStrLit n2, Δp, Δp', Δs, p1, p2, Q, hpull]
      let [g] ← mvarId.apply prf | return mvarId
      let g ← autoSplitPers g n1
      autoSplitPers g n2
    else
      return mvarId

private partial def collectEnvLeafNames (env : Expr) : List String :=
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, _]) =>
    match nameExpr with
    | .lit (.strVal s) => [s]
    | _ => []
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    collectEnvLeafNames l ++ collectEnvLeafNames r
  | _ => []

def normCore (mvarId : MVarId) : TacticM (List MVarId) := do
  let (g, _) ← ensureIpmGoal mvarId
  let mut cur ← normIpmGoal g
  let (pNames, sNames) ← cur.withContext do
    let some (_, Δp, Δs, _) ← parseEnvsEntailsCtx? (← cur.getType) | return ([], [])
    return (collectEnvLeafNames Δp, collectEnvLeafNames Δs)
  for n in pNames do
    cur ← autoSplitPers cur n
  for n in sNames do
    cur ← autoSplitSpatial cur n
  return [← normIpmGoal cur]

end AtomSep.IPM.CoreOps
