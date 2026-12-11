/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.IPM.Core
public meta import ProofLib.IPM.Engine

/-!
# Public IPM Tactic Language (`ProofLib.IPM.Tactics`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design**: Dispatches automatically on every registered `IpmLogic` carrier (`AtomSep.SepProp`
  and any other registered separation-logic carrier) via `AtomSep.IPM.Engine.IpmOpsNames` with zero
  duplicated tactic code.
- **Public Surface** (~15 concise tactics):
  - Mode control: `iStart`, `iStop`
  - Intro & elimination: `iIntros pat*`, `iDestruct h as pat`, `iDestruct (e) as pat`
  - Connectives: `iExists t,*`, `iSplit`, `iSplitL [h*]`, `iSplitR [h*]`, `iPureIntro`, `iLeft`, `iRight`
  - Modalities: `iMod h as pat`, `iMod (e) as pat`, `iModIntro`, `iMaterialize h as ⟨%bs, %hlen, h'⟩`
  - Framing & application: `iFrame`, `iFrame [h*]`, `iFrame!`, `iApply h`, `iApply (e)`,
    `iSpecialize h with ...`, `iApplyWand hWand hArg as hOut`, `iPure h with e as %hp`,
    `iExact h`, `iAssumption`
  - Context management: `iClear h*`, `iRename h1 to h2`, `iCombine h1 h2 ... as h`,
    `iFocus h at off, len as [hSub hBack]`, `iFocusRo`, `iNorm`, `iUnfold [d,*]`
-/

public section

declare_syntax_cat ipat
syntax ident : ipat
syntax "#" ident : ipat
syntax "%" ident : ipat
syntax "_" : ipat
syntax "[" ipat+ "]" : ipat
syntax "⟨" sepBy1(ipat, ",") "⟩" : ipat
syntax "(" ipat " | " ipat ")" : ipat
syntax ">" ipat : ipat

declare_syntax_cat ipmWithHyp
syntax ident : ipmWithHyp
syntax "#" ident : ipmWithHyp

declare_syntax_cat ispecArg
syntax "%" term:max : ispecArg
syntax "#" ident : ispecArg
syntax term:max : ispecArg

end

public meta section

set_option autoImplicit false

namespace AtomSep.IPM

open Lean Meta Elab Tactic
open AtomSep.IPM AtomSep.IPM.Engine

/-! ## 1. Intro / Destruct Pattern AST & Parser -/

/-- Parsed IPM intro/destruct pattern. -/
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

/-- Parse a `TSyntax `ipat` into an `IPat` AST. -/
partial def parseIPat (stx : TSyntax `ipat) : MacroM IPat := do
  match stx with
  | `(ipat| $id:ident) => return .ident id.getId
  | `(ipat| #$id:ident) => return .pers id.getId
  | `(ipat| %$id:ident) => return .pure id.getId
  | `(ipat| _) => return .wild
  | `(ipat| [$ps:ipat*]) =>
    let parsed ← ps.toList.mapM parseIPat
    return .conj parsed
  | `(ipat| ⟨$ps:ipat,*⟩) =>
    let parsed ← ps.getElems.toList.mapM parseIPat
    return .tuple parsed
  | `(ipat| ($l:ipat | $r:ipat)) =>
    return .disj (← parseIPat l) (← parseIPat r)
  | `(ipat| >$p:ipat) =>
    return .mod (← parseIPat p)
  | _ => Macro.throwErrorAt stx "unsupported IPM intro pattern"

/-! ## 1b. Quantifier Proof Helpers Over Any `IpmCtx` -/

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

private def parseEntailsOrEq (ctx : IpmCtx) (eVal eTy : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  if let some (a, b) := ctx.isEntails? eTy then
    return some (a, b, eVal)
  match eTy.getAppFnArgs with
  | (``Eq, #[_, a, b]) =>
    return some (a, b, mkApp3 (mkConst ctx.ops.entailsOfEq) a b eVal)
  | _ => return none

/-! ## 2. Pattern Elimination Engine on a Named Spatial Hypothesis -/

/-- Apply an `IPat` to a named spatial hypothesis `hName` in `EnvsEntails Δp Δs Q`,
    returning all resulting subgoals. -/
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
        throwError "IPM: expected `⌜φ⌝` for `%{nm}`, got `{p}`"
    | .mod inner =>
      if let some pInner := ctx.isBupd? p then
        let some inst ← trySynthElimBupdCtx? ctx Q
          | throwError "IPM: goal `{Q}` does not have an `ElimBupd` instance"
        let tmp ← freshName Δp Δs' "__mod"
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd
          #[mkStrLit tmp, Δp, Δs, Δs', pInner, Q, inst, hpull]
        let [g] ← mvarId.apply prf | throwError "IPM: bupd elim failed"
        destructSpatialHyp g tmp inner
      else
        throwError "IPM: expected `|==> _` for `>` pattern, got `{p}`"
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
        throwError "IPM: expected `P ∨ₛ Q` for `(_ | _)` pattern, got `{p}`"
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
          throwError "IPM: expected `P ∗ Q` for `[...]` pattern, got `{p}`"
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
            | .pure nm => nm
            | .ident nm => nm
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
          throwError "IPM: expected `∃ₛ` or `∗` for `⟨...⟩` pattern, got `{p}`"

/-- Introduce one `IPat` from the goal (`∀`, `∀ₛ`, `⌜φ⌝ -∗`, `P -∗`, `□ P -∗`). -/
partial def introOnePat (mvarId : MVarId) (pat : IPat) : TacticM (List MVarId) := do
  let mvarId ← normIpmGoal mvarId
  mvarId.withContext do
    let ty ← instantiateMVars (← mvarId.getType)
    -- Plain Lean `∀` / `→` binder outside `EnvsEntails`:
    if ty.isForall then
      match pat with
      | .pure nm | .ident nm =>
        let (_, g) ← mvarId.intro nm
        return [g]
      | .wild =>
        let (_, g) ← mvarId.intro `_
        return [g]
      | _ =>
        throwError "IPM iIntros: expected `%x` or `_` for Lean `∀` binder"
    -- Auto-enter IPM if not already in `EnvsEntails`:
    let (mvarId, freshH?) ←
      if (← parseEnvsEntailsCtx? ty).isSome then
        Pure.pure (mvarId, none)
      else
        ensureIpmGoal mvarId
    -- If entering IPM created a fresh spatial hypothesis `"H"`, destruct IT with `pat`!
    if let some hName := freshH? then
      return ← destructSpatialHyp mvarId hName pat
    -- Otherwise introduce from the goal `Q` inside `EnvsEntails Δp Δs Q`:
    mvarId.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← mvarId.getType)
        | throwError "IPM iIntros: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepForall? Q then
        let (fa, hfaIntro) := mkSepForallIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.forall_introG #[α, fa, hfaIntro, Δp, Δs, Φ] [u]
        let [g] ← mvarId.apply prf | throwError "IPM iIntros: forall_intro failed"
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
            let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_pure failed"
            let (_, g') ← g.intro nm
            return [← normIpmGoal g']
          else
            throwError "IPM iIntros: expected `⌜φ⌝ -∗ _` for `%{nm}`, got `{Q}`"
        | .wild =>
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_drop #[Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_drop failed"
          return [← normIpmGoal g]
        | .pers nm =>
          if let some inner := ctx.isPers? p then
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_box
              #[mkStrLit nm.toString, Δp, Δs, inner, q]
            let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_box failed"
            return [← normIpmGoal g]
          else if let some inst ← trySynthPersistentCtx? ctx p then
            let prf := ctx.mkApp ``EnvsEntails.wand_intro_persG
              #[mkStrLit nm.toString, Δp, Δs, p, q, inst]
            let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_pers failed"
            return [← normIpmGoal g]
          else
            throwError "IPM iIntros: `{p}` is not `□ _` and has no `SepPersistent` instance"
        | .ident nm =>
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
            #[mkStrLit nm.toString, Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_spatial failed"
          return [← normIpmGoal g]
        | other =>
          let tmp ← freshName Δp Δs "__intro"
          let prf := ctx.mkApp ``EnvsEntails.wand_intro_spatial
            #[mkStrLit tmp, Δp, Δs, p, q]
          let [g] ← mvarId.apply prf | throwError "IPM iIntros: wand_intro_spatial failed"
          destructSpatialHyp g tmp other
      else
        throwError "IPM iIntros: cannot introduce `{Q}` (expected `∀ₛ` or `-∗`)"

/-! ## 3. Public Tactic Declarations -/

/-- Enter IPM proof mode from `P ⊢ Q` or `Reaches`, splitting top-level `∗` conjuncts into named hypotheses. -/
elab "iStart" : tactic => do
  let g ← getMainGoal
  let (g', hName?) ← ensureIpmGoal g
  let g'' ← match hName? with
    | some h => autoSplitSpatial g' h
    | none => normIpmGoal g'
  replaceMainGoal [g'']

/-- Enter IPM proof mode and immediately destruct the initial precondition using `pat`. -/
elab "iStart" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let g ← getMainGoal
  let (g', hName?) ← ensureIpmGoal g
  match hName? with
  | some h => replaceMainGoal (← destructSpatialHyp g' h parsed)
  | none => replaceMainGoal [← normIpmGoal g']

/-- Exit IPM proof mode back to a plain `Entails` (`⊢`) goal. -/
elab "iStop" : tactic => do
  let g ← getMainGoal
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iStop: goal is not an `EnvsEntails`"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.stop #[])
    | throwError "iStop: goal is not an `EnvsEntails`"
  let g'' ← g'.withContext do
    let pExpr ← interpEnvConcrete ctx Δp
    let sExpr ← interpEnvConcrete ctx Δs
    let qExpr := unfoldIpmProj ctx (← instantiateMVars Q)
    let newTy := mkApp2 (mkConst ctx.ops.entails) (ctx.mkSepConj (ctx.mkPers pExpr) sExpr) qExpr
    g'.change newTy
  replaceMainGoal [g'']

/-- Introduce Lean binders (`%x`), pure facts (`%h`), persistent facts (`#h`), spatial hypotheses (`h`),
    and compound patterns (`[h1 h2]`, `⟨%x, h⟩`, `(h1 | h2)`, `>h`, `_`). -/
elab "iIntros" pats:(colGt ipat)+ : tactic => do
  let parsed ← liftMacroM <| pats.toList.mapM parseIPat
  let mut goals := [← getMainGoal]
  for pat in parsed do
    let mut nextGoals : List MVarId := []
    for g in goals do
      nextGoals := nextGoals ++ (← introOnePat g pat)
    goals := nextGoals
  replaceMainGoal goals

/-- Destruct a named spatial or persistent hypothesis using an IPM pattern. -/
elab "iDestruct" h:ident " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  let some (ctx, Δp, Δs, Q) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iDestruct: expected EnvsEntails goal"
  if (← g.withContext do pullEnvName? Δs hName).isSome then
    replaceMainGoal (← destructSpatialHyp g hName parsed)
  else if let some (p, Δp', hpull) ← g.withContext do pullEnvName? Δp hName then
    let tmp ← g.withContext do freshName Δp Δs "__pcopy"
    let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
      #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
    let [g1] ← g.apply prf | throwError "iDestruct: persistent copy failed"
    replaceMainGoal (← destructSpatialHyp g1 tmp parsed)
  else
    throwError "iDestruct: hypothesis `{hName}` not found in spatial or persistent context"

/-- Parse one `ipmWithHyp` entry into `(forcePers, name)`. -/
private def parseWithHyp (stx : TSyntax `ipmWithHyp) : MacroM (Bool × String) := do
  match stx with
  | `(ipmWithHyp| #$id:ident) => return (true, id.getId.toString)
  | `(ipmWithHyp| $id:ident) => return (false, id.getId.toString)
  | _ => Macro.throwErrorAt stx "unsupported hypothesis reference in `with [...]`"

/-- Pull/copy each named hypothesis in `hyps` (from `Δs`, or duplicating from `Δp` without
    deleting from `Δp`) and fold them right-to-left into one right-associated spatial leaf
    `h1 ∗ (h2 ∗ ... ∗ hn)`. Returns `(nextGoal, combinedLeafName)`. -/
private def combineWithHyps (mvarId : MVarId) (hyps : List (Bool × String)) (tag : String) :
    TacticM (MVarId × String) := do
  if hyps.isEmpty then
    throwError "{tag}: empty `with [...]` list"
  let mut g ← normIpmGoal mvarId
  let mut resolved : List String := []
  for (forcePers, hName) in hyps do
    let g1 ← normIpmGoal g
    let (nextG, spatName) ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "{tag}: expected EnvsEntails goal"
      if !forcePers then
        if (← pullEnvName? Δs hName).isSome then
          return (g1, hName)
      if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let tmp ← freshName Δp Δs "__pcopy"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit tmp, Δp, Δp', Δs, p, Q, hpull]
        let [gNext] ← g1.apply prf | throwError "{tag}: persistent copy failed for `{hName}`"
        return (← normIpmGoal gNext, tmp)
      else if forcePers then
        throwError "{tag}: persistent hypothesis `{hName}` not found"
      else
        throwError "{tag}: hypothesis `{hName}` not found in spatial or persistent context"
    g := nextG
    resolved := resolved ++ [spatName]
  match resolved.reverse with
  | [] => throwError "{tag}: empty `with [...]` list"
  | [single] => return (g, single)
  | last :: restRev =>
    let mut acc := last
    for hLeft in restRev do
      let g1 ← normIpmGoal g
      let (nextG, nextAcc) ← g1.withContext do
        let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
          | throwError "{tag}: expected EnvsEntails goal"
        let some (p1, Δs1, hpull1) ← pullEnvName? Δs hLeft
          | throwError "{tag}: spatial hypothesis `{hLeft}` not found"
        let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 acc
          | throwError "{tag}: spatial hypothesis `{acc}` not found"
        let tmp ← freshName Δp Δs2 "__with_comb"
        let prf := ctx.mkApp ``EnvsEntails.combine_spatial
          #[mkStrLit tmp, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
        let [gNext] ← g1.apply prf | throwError "{tag}: combine_spatial failed"
        return (← normIpmGoal gNext, tmp)
      g := nextG
      acc := nextAcc
    return (g, acc)

/-- Apply a Lean entailment lemma (`P ⊢ Q` or `P = Q`) to a named hypothesis, or assert `emp ⊢ Q`,
    and destruct the result with `pat`. -/
elab "iDestruct" "(" e:term ")" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iDestruct: expected EnvsEntails goal"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let some (pSrc, pDst, he) ← parseEntailsOrEq ctx eVal eTy
      | throwError "iDestruct: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    let tmp ← freshName Δp Δs "__lem"
    if ctx.isEmp pSrc then
      let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
      let prf := ctx.mkApp ``EnvsEntails.assert_spatial
        #[mkStrLit tmp, Δp, Δs, ΔsEmpty, ΔsKeep, pDst, Q, hsplit]
      let [gArg, gCont] ← g.apply prf | throwError "iDestruct: assert_spatial failed"
      let [gEnt] ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | throwError "iDestruct: stop failed"
      let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
      let hClose := mkAppN (mkConst ctx.ops.entailsTrans)
        #[lhs, ctx.mkEmp, pDst,
          mkApp (mkConst ctx.ops.affineElim) lhs, he]
      gEnt.assign hClose
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else
      if let some (_, _, Δs', hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => atomsMatch p pSrc) then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
        let [gCont] ← g.apply prf | throwError "iDestruct: elim_spatial_entails failed"
        replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
      else if let some (_, _, Δp', hpull) ← pullEnvCtxBy? ctx Δp (fun _ p => atomsMatch p pSrc) then
        let pcName ← freshName Δp Δs "__pc"
        let prf := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
          #[mkStrLit pcName, Δp, Δp', Δs, pSrc, Q, hpull]
        let [g1] ← g.apply prf | throwError "iDestruct: persistent copy failed"
        let g1 ← normIpmGoal g1
        let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
          | throwError "iDestruct: expected EnvsEntails"
        let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 pcName
          | throwError "iDestruct: missing temporary copy `{pcName}`"
        let prf2 := ctx1.mkApp ``EnvsEntails.elim_spatial_entails
          #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, hpull1, he]
        let [gCont] ← g1.apply prf2 | throwError "iDestruct: elim_spatial_entails failed"
        replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
      else
        throwError "iDestruct: no hypothesis in context matches premise `{pSrc}`"

/-- Apply a multi-atom entailment lemma (`(P1 ∗ P2 ∗ ...) ⊢ Q` or `(P1 ∗ P2 ∗ ...) = Q`)
    by combining named spatial or persistent hypotheses `[h1 h2 ...]` in right-associated order
    (leaving persistent hypotheses intact in `Δp`) and destructing the result with `pat`. -/
elab "iDestruct" "(" e:term ")" " with " "[" hs:ipmWithHyp+ "]" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let hyps ← liftMacroM <| hs.toList.mapM parseWithHyp
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let (g, combName) ← combineWithHyps g0 hyps "iDestruct"
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iDestruct: expected EnvsEntails goal"
    let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
      | throwError "iDestruct: combined hypothesis `{combName}` not found"
    let saved ← saveState
    let eVal ←
      try
        let pDstMv ← mkFreshExprMVar ctx.propTy
        let expectedTy := mkApp2 (mkConst ctx.ops.entails) pComb pDstMv
        elabTerm e (some expectedTy)
      catch _ =>
        restoreState saved
        elabTerm e none
    let eTy ← whnf (← instantiateMVars (← inferType eVal))
    let some (pSrc, pDst, he) ← parseEntailsOrEq ctx eVal eTy
      | throwError "iDestruct: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    if !(← atomsMatch pComb pSrc) && !(← isDefEq pComb pSrc) then
      throwError "iDestruct: combined hypotheses `{pComb}` do not match premise `{pSrc}`"
    let tmp ← freshName Δp Δs' "__lem"
    let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
      #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, hpull, he]
    let [gCont] ← g.apply prf | throwError "iDestruct: elim_spatial_entails failed"
    replaceMainGoal (← destructSpatialHyp gCont tmp parsed)

/-- Provide existential witnesses for `∃ₛ` in the goal. -/
elab "iExists" ws:term,+ : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let mut cur := g
  for w in ws.getElems do
    let g1 ← normIpmGoal cur
    let next ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iExists: expected EnvsEntails goal"
      let Q ← instantiateMVars Q
      if let some (u, α, Φ) := ctx.isSepExists? Q then
        let wVal ← elabTerm w (some α)
        let (ex, hexIntro) := mkSepExistsIntroArgs ctx u α
        let prf := ctx.mkApp ``EnvsEntails.exists_introG #[α, ex, hexIntro, Δp, Δs, Φ, wVal] [u]
        let [g'] ← g1.apply prf | throwError "iExists: exists_intro failed"
        return g'
      else
        throwError "iExists: goal is not an existential `∃ₛ`, got `{Q}`"
    cur := next
  replaceMainGoal [cur]

/-- Introduce `|==>` or `□` in the goal (`iModIntro` handles both `|==> Q` and `□ Q`). -/
elab "iModIntro" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iModIntro: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isBupd? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.bupd_intro #[])
        | throwError "iModIntro: bupd_intro failed"
      replaceMainGoal [g']
    else if (ctx.isPers? Q).isSome then
      let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.pers_intro #[])
        | throwError "iModIntro: pers_intro failed"
      replaceMainGoal [g']
    else
      throwError "iModIntro: goal is neither `|==> _` nor `□ _`, got `{Q}`"

/-- Eliminate a basic update `|==> P` from hypothesis `h` when the goal satisfies `ElimBupd`. -/
elab "iMod" h:ident " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← destructSpatialHyp g h.getId.toString (.mod parsed))

/-- Apply a view-shift lemma (`P ⊢ |==> P'` or `emp ⊢ |==> P'`) inside an `ElimBupd` goal. -/
elab "iMod" "(" e:term ")" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMod: expected EnvsEntails goal"
    let some inst ← trySynthElimBupdCtx? ctx Q
      | throwError "iMod: goal `{Q}` does not have an `ElimBupd` instance"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let (pSrc, pDst) ← match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isBupd? b with
        | some bInner => Pure.pure (a, bInner)
        | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
      | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
    let tmp ← freshName Δp Δs "__bupd"
    if ctx.isEmp pSrc then
      let rawName ← freshName Δp Δs "__bupd_raw"
      let (ΔsEmpty, ΔsKeep, hsplit) ← splitEnvCtxBy ctx Δs (fun _ => false)
      let prf := ctx.mkApp ``EnvsEntails.assert_spatial
        #[mkStrLit rawName, Δp, Δs, ΔsEmpty, ΔsKeep, ctx.mkBupd pDst, Q, hsplit]
      let [gArg, gCont] ← g.apply prf | throwError "iMod: assert_spatial failed"
      let [gEnt] ← gArg.apply (ctx.mkApp ``EnvsEntails.stop #[])
        | throwError "iMod: stop failed"
      let lhs ← gEnt.withContext do return (← gEnt.getType).appFn!.appArg!
      gEnt.assign <| mkAppN (mkConst ctx.ops.entailsTrans)
        #[lhs, ctx.mkEmp, ctx.mkBupd pDst,
          mkApp (mkConst ctx.ops.affineElim) lhs, eVal]
      replaceMainGoal (← destructSpatialHyp gCont rawName (.mod parsed))
    else if let some (_, _, Δs', hpull) ← pullEnvCtxBy? ctx Δs (fun _ p => atomsMatch p pSrc) then
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, eVal]
      let [gCont] ← g.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else if let some (_, _, Δp', hpull) ← pullEnvCtxBy? ctx Δp (fun _ p => atomsMatch p pSrc) then
      let pcName ← freshName Δp Δs "__pc"
      let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_to_spatial
        #[mkStrLit pcName, Δp, Δp', Δs, pSrc, Q, hpull]
      let [g1] ← g.apply prfCopy | throwError "iMod: persistent copy failed"
      let g1 ← normIpmGoal g1
      let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iMod: expected EnvsEntails"
      let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 pcName
        | throwError "iMod: missing temporary copy `{pcName}`"
      let prf := ctx1.mkApp ``EnvsEntails.elim_spatial_bupd_entails
        #[mkStrLit tmp, Δp1, Δs1, Δs1', pSrc, pDst, Q1, inst, hpull1, eVal]
      let [gCont] ← g1.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
      replaceMainGoal (← destructSpatialHyp gCont tmp parsed)
    else
      throwError "iMod: no spatial or persistent hypothesis matches `{pSrc}`"

/-- Apply a multi-atom view-shift lemma (`(P1 ∗ P2 ∗ ...) ⊢ |==> P'`) by combining the named
    spatial or persistent hypotheses `[h1 h2 ...]` in right-associated order inside an `ElimBupd`
    goal (leaving persistent hypotheses intact in `Δp`). -/
elab "iMod" "(" e:term ")" " with " "[" hs:ipmWithHyp+ "]" " as " pat:ipat : tactic => do
  let parsed ← liftMacroM <| parseIPat pat
  let hyps ← liftMacroM <| hs.toList.mapM parseWithHyp
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let (g, combName) ← combineWithHyps g0 hyps "iMod"
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMod: expected EnvsEntails goal"
    let some inst ← trySynthElimBupdCtx? ctx Q
      | throwError "iMod: goal `{Q}` does not have an `ElimBupd` instance"
    let some (pComb, Δs', hpull) ← pullEnvName? Δs combName
      | throwError "iMod: combined hypothesis `{combName}` not found"
    let eVal ← elabTerm e none
    let eTy ← whnf (← inferType eVal)
    let (pSrc, pDst) ← match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isBupd? b with
        | some bInner => Pure.pure (a, bInner)
        | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
      | none => throwError "iMod: expected `P ⊢ |==> Q`, got `{eTy}`"
    if !(← atomsMatch pComb pSrc) && !(← isDefEq pComb pSrc) then
      throwError "iMod: combined hypotheses `{pComb}` do not match premise `{pSrc}`"
    let tmp ← freshName Δp Δs' "__bupd"
    let prf := ctx.mkApp ``EnvsEntails.elim_spatial_bupd_entails
      #[mkStrLit tmp, Δp, Δs, Δs', pSrc, pDst, Q, inst, hpull, eVal]
    let [gCont] ← g.apply prf | throwError "iMod: elim_spatial_bupd_entails failed"
    replaceMainGoal (← destructSpatialHyp gCont tmp parsed)

/-- Materialize `ptsToUninit addr len` in hypothesis `h` into `ptsTo addr .full bs` with `bs.length = len`
    inside any `ElimUninit` goal (`ExecAt`, `WpAt`, `VDec.V2.wp*`). -/
elab "iMaterialize" h:ident " as " "⟨" "%" bsId:ident "," "%" lenId:ident "," hOut:ident "⟩" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iMaterialize: expected EnvsEntails goal"
    let some inst ← trySynthElimUninitCtx? ctx Q
      | throwError "iMaterialize: goal `{Q}` does not have an `ElimUninit` instance"
    let some (p, Δs', hpull) ← pullEnvName? Δs h.getId.toString
      | throwError "iMaterialize: spatial hypothesis `{h.getId}` not found"
    let p ← instantiateMVars p
    if let some (addr, len) := ctx.isPtsToUninit? p then
      let ptsFn := mkConst ctx.ops.ptsTo
      let hpts ← mkEqRefl ptsFn
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_uninit_with
        #[ptsFn, hpts, mkStrLit hOut.getId.toString, Δp, Δs, Δs', addr, len, Q, inst, hpull]
      let [g1] ← g.apply prf | throwError "iMaterialize: elim_spatial_uninit failed"
      let (_, g2) ← g1.intro bsId.getId
      let (_, g3) ← g2.intro lenId.getId
      replaceMainGoal [← normIpmGoal g3]
    else
      throwError "iMaterialize: expected `ptsToUninit addr len`, got `{p}`"

/-- Discharge a `⌜φ⌝` goal (or `emp` goal) into plain Lean `Prop`. -/
elab "iPureIntro" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iPureIntro: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      replaceMainGoal []
    else if (ctx.isPure? Q).isSome then
      let [gPure] ← g.apply (ctx.mkApp ``EnvsEntails.pure_intro #[])
        | throwError "iPureIntro: pure_intro failed"
      replaceMainGoal [gPure]
    else
      throwError "iPureIntro: goal is not `⌜φ⌝` or `emp`, got `{Q}`"

/-- Select left/right disjunct of `Q1 ∨ₛ Q2`. -/
elab "iLeft" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iLeft: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_left #[])
    | throwError "iLeft: goal is not `Q1 ∨ₛ Q2`"
  replaceMainGoal [g']

elab "iRight" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let some (ctx, _, _, _) ← g.withContext do parseEnvsEntailsCtx? (← g.getType)
    | throwError "iRight: expected EnvsEntails goal"
  let [g'] ← g.apply (ctx.mkApp ``EnvsEntails.sepOr_intro_right #[])
    | throwError "iRight: goal is not `Q1 ∨ₛ Q2`"
  replaceMainGoal [g']

/-- Split `Q1 ∧ₛ Q2`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or `Q1 ∗ Q2` when one side is `□ _` / `[SepPersistent]`
    (putting all of `Δs` on the non-persistent side and `Δp` on both sides). -/
elab "iSplit" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, _, _, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSplit: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if (ctx.isSepAnd? Q).isSome then
      let gs ← g.apply (ctx.mkApp ``EnvsEntails.sepAnd_intro #[])
      replaceMainGoal gs
    else if let some (q1, q2) := ctx.isSepConj? Q then
      if (ctx.isPure? q1).isSome then
        let gs ← g.apply (ctx.mkApp ``EnvsEntails.pure_sepConj_intro #[])
        replaceMainGoal gs
      else if (ctx.isPure? q2).isSome then
        let gs ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_pure_intro #[])
        replaceMainGoal gs
      else if (ctx.isPers? q1).isSome || (← trySynthPersistentCtx? ctx q1).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_left_empty #[])
          | throwError "iSplit: sepConj_intro_left_empty failed"
        replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
      else if (ctx.isPers? q2).isSome || (← trySynthPersistentCtx? ctx q2).isSome then
        let [g1, g2] ← g.apply (ctx.mkApp ``EnvsEntails.sepConj_intro_right_empty #[])
          | throwError "iSplit: sepConj_intro_right_empty failed"
        replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
      else
        throwError "iSplit: for `Q1 ∗ Q2`, use `iSplitL [h1 ...]` or `iSplitR [h1 ...]`"
    else
      throwError "iSplit: goal is not `∧ₛ`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or persistent-sided `∗`, got `{Q}`"

/-- Split `Q1 ∗ Q2`, sending the listed spatial hypotheses to the left subgoal and the rest to the right. -/
elab "iSplitL" "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSplitL: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if let some (q1, q2) := ctx.isSepConj? Q then
      let (Δs1, Δs2, hsplit) ← splitEnvCtxBy ctx Δs (fun n => names.contains n)
      let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
        #[Δp, Δs, Δs1, Δs2, q1, q2, hsplit]
      let [g1, g2] ← g.apply prf | throwError "iSplitL: sepConj_intro failed"
      replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
    else
      throwError "iSplitL: goal is not `Q1 ∗ Q2`, got `{Q}`"

/-- Split `Q1 ∗ Q2`, sending the listed spatial hypotheses to the right subgoal and the rest to the left. -/
elab "iSplitR" "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSplitR: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if let some (q1, q2) := ctx.isSepConj? Q then
      let (Δs1, Δs2, hsplit) ← splitEnvCtxBy ctx Δs (fun n => !names.contains n)
      let prf := ctx.mkApp ``EnvsEntails.sepConj_intro
        #[Δp, Δs, Δs1, Δs2, q1, q2, hsplit]
      let [g1, g2] ← g.apply prf | throwError "iSplitR: sepConj_intro failed"
      replaceMainGoal [← normIpmGoal g1, ← normIpmGoal g2]
    else
      throwError "iSplitR: goal is not `Q1 ∗ Q2`, got `{Q}`"

/-- Close the goal with named hypothesis `h` (or `#h`, spatial or persistent). -/
elab "iExact" pers:("#")? h:ident : tactic => do
  let _ := pers
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iExact: expected EnvsEntails goal"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      if !(← atomsMatch p Q) then
        throwError "iExact: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_exact
        #[Δp, Δs, Δs', p, Q, hpull, ctx.mkEntailsRefl p]
      let _ ← g.apply prf
      replaceMainGoal []
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      if let some q1 := ctx.isPers? Q then
        if !(← atomsMatch p q1) then
          throwError "iExact: persistent hypothesis `{hName}` has type `{p}`, expected `{q1}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact_box
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl (ctx.mkPers p)]
        let _ ← g.apply prf
        replaceMainGoal []
      else
        if !(← atomsMatch p Q) then
          throwError "iExact: persistent hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_exact
          #[Δp, Δp', Δs, p, Q, hpull, ctx.mkEntailsRefl p]
        let _ ← g.apply prf
        replaceMainGoal []
    else
      throwError "iExact: hypothesis `{hName}` not found"

/-- Close the goal if any hypothesis in `Δp` or `Δs` matches `Q` (or `Q = emp`). -/
elab "iAssumption" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iAssumption: expected EnvsEntails goal"
    let Q ← instantiateMVars Q
    if ctx.isEmp Q then
      let _ ← g.apply (ctx.mkApp ``EnvsEntails.emp_intro #[])
      replaceMainGoal []
      return
    if let some (isPers, p, rem, hpull) ← findMatchingHyp? Δp Δs Q none then
      let he := ctx.mkEntailsRefl p
      let prf :=
        if isPers then
          ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, he]
        else
          ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, he]
      let _ ← g.apply prf
      replaceMainGoal []
    else
      throwError "iAssumption: no matching hypothesis for `{Q}`"

/-- Clear one or more named hypotheses from `Δs` or `Δp`. -/
elab "iClear" hs:(colGt ident)+ : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let mut cur ← normIpmGoal g
  for h in hs do
    let hName := h.getId.toString
    cur ← cur.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← cur.getType)
        | throwError "iClear: expected EnvsEntails goal"
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_spatial_clear #[Δp, Δs, Δs', p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "iClear: spatial clear failed"
        normIpmGoal g'
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
        let [g'] ← cur.apply prf | throwError "iClear: persistent clear failed"
        normIpmGoal g'
      else
        throwError "iClear: hypothesis `{hName}` not found"
  replaceMainGoal [cur]

/-- Rename a spatial or persistent hypothesis `h1` to `h2` (optionally prefixed with `#` for persistent). -/
elab "iRename" p1:("#")? h1:ident " to " p2:("#")? h2:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let oldName := h1.getId.toString
  let newName := h2.getId.toString
  let forcePers := p1.isSome || p2.isSome
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iRename: expected EnvsEntails goal"
    if !forcePers then
      if (← pullEnvName? Δs oldName).isSome then
        replaceMainGoal (← destructSpatialHyp g oldName (.ident h2.getId))
        return
    if let some (p, Δp', hpull) ← pullEnvName? Δp oldName then
      if oldName == newName then
        replaceMainGoal [g]
        return
      let he := ctx.mkEntailsRefl p
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_entails
        #[mkStrLit newName, Δp, Δp', Δs, p, p, Q, hpull, he]
      let [g'] ← g.apply prf | throwError "iRename: persistent rename failed"
      replaceMainGoal [← normIpmGoal g']
    else if forcePers then
      throwError "iRename: persistent hypothesis `{oldName}` not found"
    else
      throwError "iRename: hypothesis `{oldName}` not found in spatial or persistent context"

/-- Combine two or more spatial hypotheses `h1 h2 ... hn` (left-folded) into `hOut : ((P1 ∗ P2) ∗ ...)`. -/
elab "iCombine" h1:ident hs:(colGt ident)+ " as " hOut:ident : tactic => do
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let mut g ← normIpmGoal g0
  let rest := hs.toList.map (·.getId.toString)
  let outName := hOut.getId.toString
  let mut acc := h1.getId.toString
  let total := rest.length
  let mut idx := 0
  for hNext in rest do
    idx := idx + 1
    let isLast := idx == total
    let g1 ← normIpmGoal g
    let (nextG, nextAcc) ← g1.withContext do
      let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g1.getType)
        | throwError "iCombine: expected EnvsEntails goal"
      let some (p1, Δs1, hpull1) ← pullEnvName? Δs acc
        | throwError "iCombine: spatial hypothesis `{acc}` not found"
      let some (p2, Δs2, hpull2) ← pullEnvName? Δs1 hNext
        | throwError "iCombine: spatial hypothesis `{hNext}` not found"
      let targetName ← if isLast then Pure.pure outName else freshName Δp Δs2 "__icomb"
      let prf := ctx.mkApp ``EnvsEntails.combine_spatial
        #[mkStrLit targetName, Δp, Δs, Δs1, Δs2, p1, p2, Q, hpull1, hpull2]
      let [g'] ← g1.apply prf | throwError "iCombine: combine_spatial failed"
      return (← normIpmGoal g', targetName)
    g := nextG
    acc := nextAcc
  replaceMainGoal [g]

/-- Deterministic framing: cancels matched goal conjuncts from `Δp` and `Δs`, with optional
    `SpatialPlanner` sub-slice carving fallback. -/
elab "iFrame" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g none false
  replaceMainGoal gs

/-- Frame specific named hypotheses `[h1, h2, ...]`. -/
elab "iFrame" "[" hs:ident* "]" : tactic => do
  let names := hs.map (·.getId.toString)
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g (some names) false
  replaceMainGoal gs

/-- Aggressive deterministic framing: also discharges pure `⌜φ⌝` conjuncts and invokes
    `sepFrameCore` + `omega`/`decide`/`assumption` on residual goals. -/
elab "iFrame!" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let gs ← iFrameCore g none true
  replaceMainGoal gs

/-- Instantiate all leading `∀ₛ x, Φ x` quantifiers on `p` with fresh metavariables,
    returning `(pInst, changed, proof : p ⊢ pInst)`. -/
private partial def instantiateLeadingForalls (ctx : IpmCtx) (p : Expr) :
    MetaM (Expr × Bool × Expr) := do
  let p ← instantiateMVars p
  if let some (u, α, Φ) := ctx.isSepForall? p then
    let mv ← mkFreshExprMVar (some α)
    let pNext := (mkApp Φ mv).headBeta
    let hElim := mkAppN (mkConst ctx.ops.sepForallElim [u]) #[α, Φ, mv]
    let (pFinal, changedRest, hRest) ← instantiateLeadingForalls ctx pNext
    if !changedRest then
      return (pNext, true, hElim)
    let prf := mkApp5 (mkConst ctx.ops.entailsTrans) p pNext pFinal hElim hRest
    return (pFinal, true, prf)
  return (p, false, ctx.mkEntailsRefl p)

/-- Uncurry a chained magic wand `(∀ₛ ..., A1 -∗ ∀ₛ ..., A2 -∗ ... -∗ Q')` into
    `(pre ∗ ..., Q', proof : p ⊢ pre -∗ Q')` matching `Q` at the tail if possible. -/
private partial def peelWandToGoal? (ctx : IpmCtx) (p Q : Expr) :
    MetaM (Option (Expr × Expr × Expr)) := do
  let p ← instantiateMVars p
  if let some (u, α, Φ) := ctx.isSepForall? p then
    let mv ← mkFreshExprMVar (some α)
    let pNext := (mkApp Φ mv).headBeta
    if let some (pre, post, hsub) ← peelWandToGoal? ctx pNext Q then
      let hElim := mkAppN (mkConst ctx.ops.sepForallElim [u]) #[α, Φ, mv]
      let wand := ctx.mkSepImp pre post
      let prf := mkApp5 (mkConst ctx.ops.entailsTrans) p pNext wand hElim hsub
      return some (pre, post, prf)
    else
      return none
  if let some (pre, post) := ctx.isSepImp? p then
    if ← atomsMatch post Q then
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

/-- Apply a named spatial or persistent hypothesis `h : ∀ₛ ..., P1 -∗ P2 -∗ Q` (or `h : Q`),
    instantiating leading `∀ₛ` quantifiers with fresh metavariables and leaving `P1 ∗ P2`
    as the new goal. -/
elab "iApply" h:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApply: expected EnvsEntails goal"
    let tryApply (isPers : Bool) (p rem hpull : Expr) : TacticM (List MVarId) := do
      let p ← instantiateMVars p
      let saved ← saveState
      if let some (pre, post, hunc) ← peelWandToGoal? ctx p Q then
        let pre ← instantiateMVars pre
        let post ← instantiateMVars post
        let hunc ← instantiateMVars hunc
        let uncurriedP := ctx.mkSepImp pre post
        let hq := ctx.mkEntailsRefl post
        if isPers then
          let tmp ← freshName Δp Δs "__wand"
          let prfCopy := ctx.mkApp ``EnvsEntails.copy_pers_entails
            #[mkStrLit tmp, Δp, rem, Δs, p, uncurriedP, Q, hpull, hunc]
          let g1 :: _ ← g.apply prfCopy { newGoals := .nonDependentOnly }
            | throwError "iApply: copy_pers_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "iApply: expected EnvsEntails"
          let some (_, Δp1', hpull1) ← g1.withContext do pullEnvName? Δp1 tmp
            | throwError "iApply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_pers_wand
            #[Δp1, Δp1', Δs1, pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "iApply: wand application failed"
          return [← normIpmGoal gPre]
        else
          let tmp ← freshName Δp rem "__wand"
          let prfEnt := ctx.mkApp ``EnvsEntails.elim_spatial_entails
            #[mkStrLit tmp, Δp, Δs, rem, p, uncurriedP, Q, hpull, hunc]
          let g1 :: _ ← g.apply prfEnt { newGoals := .nonDependentOnly }
            | throwError "iApply: elim_spatial_entails failed"
          let g1 ← normIpmGoal g1
          let some (ctx1, Δp1, Δs1, Q1) ← g1.withContext do parseEnvsEntailsCtx? (← g1.getType)
            | throwError "iApply: expected EnvsEntails"
          let some (_, Δs1', hpull1) ← g1.withContext do pullEnvName? Δs1 tmp
            | throwError "iApply: missing __wand"
          let prf := ctx1.mkApp ``EnvsEntails.apply_spatial_wand
            #[Δp1, Δs1, Δs1', pre, post, Q1, hpull1, hq]
          let gPre :: _ ← g1.apply prf { newGoals := .nonDependentOnly }
            | throwError "iApply: wand application failed"
          return [← normIpmGoal gPre]
      else
        restoreState saved
        let (pInst, _, hInst) ← instantiateLeadingForalls ctx p
        if !(← atomsMatch pInst Q) then
          restoreState saved
          throwError "iApply: hypothesis `{hName}` has type `{p}`, expected `{Q}`"
        let hInst ← instantiateMVars hInst
        let prf :=
          if isPers then
            ctx.mkApp ``EnvsEntails.elim_pers_exact #[Δp, rem, Δs, p, Q, hpull, hInst]
          else
            ctx.mkApp ``EnvsEntails.elim_spatial_exact #[Δp, Δs, rem, p, Q, hpull, hInst]
        let _ ← g.apply prf
        return []
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      replaceMainGoal (← tryApply false p Δs' hpull)
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      replaceMainGoal (← tryApply true p Δp' hpull)
    else
      throwError "iApply: hypothesis `{hName}` not found"

/-- Apply an external entailment `e : P ⊢ Q` (or `P = Q`) to reduce goal `Q` to `P`.
    Supports `?_` proof holes in `e` (returning them as additional subgoals) and elaborates
    `e` against `(?P ⊢ Q)` when possible so implicits and `(by ...)` proofs see `Q`. -/
elab "iApply" "(" e:term ")" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApply: expected EnvsEntails goal"
    let saved ← saveState
    let eVal ←
      try
        let pSrcMv ← mkFreshExprMVar ctx.propTy
        let expectedTy := mkApp2 (mkConst ctx.ops.entails) pSrcMv Q
        elabTerm e (some expectedTy)
      catch _ =>
        restoreState saved
        elabTerm e none
    let eTy ← whnf (← instantiateMVars (← inferType eVal))
    let some (pSrc, pDst, he) ← parseEntailsOrEq ctx eVal eTy
      | throwError "iApply: term must have type `P ⊢ Q` or `P = Q`, got `{eTy}`"
    if !(← atomsMatch pDst Q) then
      if !(← isDefEq pDst Q) then
        throwError "iApply: conclusion `{pDst}` does not match goal `{Q}`"
    let prf := ctx.mkApp ``EnvsEntails.conseq_goal #[Δp, Δs, Q, pSrc, he]
    let g' :: extra ← g.apply prf | throwError "iApply: conseq_goal failed"
    replaceMainGoal ((← normIpmGoal g') :: extra)

/-- Parsed single specialization item for `iSpecialize`. -/
private inductive ISpecArg where
  | pure (t : TSyntax `term)
  | persHyp (name : String)
  | termOrHyp (t : TSyntax `term)

private def parseISpecArg (stx : TSyntax `ispecArg) : MacroM ISpecArg := do
  match stx with
  | `(ispecArg| %$t:term) => return .pure t
  | `(ispecArg| #$id:ident) => return .persHyp id.getId.toString
  | `(ispecArg| $t:term) => return .termOrHyp t
  | _ => Macro.throwErrorAt stx "unsupported argument in `iSpecialize`"

/-- Clear a named persistent leaf from `Δp` (no-op if absent). -/
private def clearPersIfPresent (mvarId : MVarId) (name : String) : TacticM MVarId := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType) | return g
    if let some (p, Δp', hpull) ← pullEnvName? Δp name then
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_clear #[Δp, Δp', Δs, p, Q, hpull]
      let [g'] ← g.apply prf | return g
      normIpmGoal g'
    else
      return g

/-- Execute one specialization step on hypothesis `hName` (in `Δs` or `Δp`).
    When `inPlaceIfPers` is `true`, intermediate copies in `Δp` are updated in-place instead of
    leaving extra intermediate persistent hypotheses behind. -/
private def specializeOneStep (mvarId : MVarId) (hName : String) (inPlaceIfPers : Bool)
    (arg : ISpecArg) : TacticM (MVarId × String) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iSpecialize: expected EnvsEntails goal"
    match arg with
    | .pure t =>
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let p ← instantiateMVars p
        if let some (pre, post) := ctx.isSepImp? p then
          if let some phi := ctx.isPure? (← instantiateMVars pre) then
            let hφ ← elabTermEnsuringType t phi
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_pure
              #[mkStrLit hName, Δp, Δs, Δs', phi, post, Q, hpull, hφ]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_pure failed"
            return (← normIpmGoal g', hName)
          else
            throwError "iSpecialize %: `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "iSpecialize %: `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let p ← instantiateMVars p
        if let some (pre, post) := ctx.isSepImp? p then
          if let some phi := ctx.isPure? (← instantiateMVars pre) then
            let hφ ← elabTermEnsuringType t phi
            if inPlaceIfPers then
              let tmp ← freshName Δp Δs "__spec_pure"
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_pure
                #[mkStrLit tmp, Δp, Δp', Δs, phi, post, Q, hpull, hφ]
              let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_pure failed"
              let g2 ← clearPersIfPresent g1 hName
              let g3 ← g2.withContext do
                let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                  | throwError "iSpecialize: expected EnvsEntails goal"
                let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 tmp
                  | return g2
                let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                  #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                    ctx2.mkEntailsRefl p2]
                let [gR] ← g2.apply prfR | return g2
                normIpmGoal gR
              return (g3, hName)
            else
              let fresh ← freshName Δp Δs hName
              let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_pure
                #[mkStrLit fresh, Δp, Δp', Δs, phi, post, Q, hpull, hφ]
              let [g'] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_pure failed"
              return (← normIpmGoal g', fresh)
          else
            throwError "iSpecialize %: persistent `{hName}` premise is not `⌜φ⌝`, got `{pre}`"
        else
          throwError "iSpecialize %: persistent `{hName}` is not `⌜φ⌝ -∗ R`, got `{p}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"
    | .persHyp aName =>
      if let some (pW, Δs1, hpullW) ← pullEnvName? Δs hName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          let some (pA, Δp', hpullA) ← pullEnvName? Δp aName
            | throwError "iSpecialize: persistent wand argument `{aName}` not found"
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
            #[mkStrLit hName, Δp, Δp', Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
          let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp_pers failed"
          return (← normIpmGoal g', hName)
        else
          throwError "iSpecialize: `{hName}` is not a magic wand (`P -∗ R`), got `{pW}`"
      else if let some (pW, Δp1, hpullW) ← pullEnvName? Δp hName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName
            | throwError "iSpecialize: persistent wand argument `{aName}` not found"
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let outName ← if inPlaceIfPers && hName != aName then freshName Δp Δs "__spec_mp"
                        else freshName Δp Δs hName
          let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
            #[mkStrLit outName, Δp, Δp1, Δp2, Δs, pPre, pPost, Q, hpullW, hpullA]
          let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_pers failed"
          if inPlaceIfPers && hName != aName then
            let g2 ← clearPersIfPresent g1 hName
            let g3 ← g2.withContext do
              let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                | throwError "iSpecialize: expected EnvsEntails goal"
              let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 outName | return g2
              let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                  ctx2.mkEntailsRefl p2]
              let [gR] ← g2.apply prfR | return g2
              normIpmGoal gR
            return (g3, hName)
          else
            return (← normIpmGoal g1, outName)
        else
          throwError "iSpecialize: persistent `{hName}` is not a magic wand (`P -∗ R`), got `{pW}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"
    | .termOrHyp t =>
      if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
        let p ← instantiateMVars p
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          let (fa, hfaElim) := mkSepForallElimArgs ctx u α
          let prf := ctx.mkApp ``EnvsEntails.elim_spatial_forallG
            #[α, fa, hfaElim, mkStrLit hName, Δp, Δs, Δs', Φ, Q, hpull, tVal] [u]
          let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_forall failed"
          return (← normIpmGoal g', hName)
        else if let some (pPre, pPost) := ctx.isSepImp? p then
          if !t.raw.isIdent then
            throwError "iSpecialize: `{hName}` is a magic wand `{p}`; pass a hypothesis name `hArg` (or `%hp` for `⌜φ⌝ -∗ _`) instead of `{t}`"
          let aName := t.raw.getId.toString
          if let some (pA, Δs2, hpullA) ← pullEnvName? Δs' aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
              #[mkStrLit hName, Δp, Δs, Δs', Δs2, pPre, pPost, Q, hpull, hpullA]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp failed"
            return (← normIpmGoal g', hName)
          else if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit hName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_spatial_wand_mp_pers failed"
            return (← normIpmGoal g', hName)
          else
            throwError "iSpecialize: wand argument hypothesis `{aName}` not found in spatial or persistent context"
        else
          throwError "iSpecialize: `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
      else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
        let p ← instantiateMVars p
        if let some (u, α, Φ) := ctx.isSepForall? p then
          let tVal ← elabTerm t (some α)
          if inPlaceIfPers then
            let hElim := mkAppN (mkConst ctx.ops.sepForallElim [u]) #[α, Φ, tVal]
            let pDst := (mkApp Φ tVal).headBeta
            let prf := ctx.mkApp ``EnvsEntails.elim_pers_entails
              #[mkStrLit hName, Δp, Δp', Δs, p, pDst, Q, hpull, hElim]
            let [g'] ← g.apply prf | throwError "iSpecialize: elim_pers_entails failed"
            return (← normIpmGoal g', hName)
          else
            let (fa, hfaElim) := mkSepForallElimArgs ctx u α
            let fresh ← freshName Δp Δs hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_forallG
              #[α, fa, hfaElim, mkStrLit fresh, Δp, Δp', Δs, Φ, Q, hpull, tVal] [u]
            let [g'] ← g.apply prf | throwError "iSpecialize: copy_pers_forall failed"
            return (← normIpmGoal g', fresh)
        else if let some (pPre, pPost) := ctx.isSepImp? p then
          if !t.raw.isIdent then
            throwError "iSpecialize: persistent `{hName}` is a magic wand `{p}`; pass a hypothesis name `hArg` (or `%hp` for `⌜φ⌝ -∗ _`) instead of `{t}`"
          let aName := t.raw.getId.toString
          if let some (pA, Δs', hpullA) ← pullEnvName? Δs aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let outName ← if inPlaceIfPers then Pure.pure hName else freshName Δp Δs' hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_spatial
              #[mkStrLit outName, Δp, Δp', Δs, Δs', pPre, pPost, Q, hpull, hpullA]
            let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_spatial failed"
            let g2 ← if inPlaceIfPers then clearPersIfPresent g1 hName else normIpmGoal g1
            return (g2, outName)
          else if let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iSpecialize: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let outName ← if inPlaceIfPers && hName != aName then freshName Δp Δs "__spec_mp"
                          else freshName Δp Δs hName
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
              #[mkStrLit outName, Δp, Δp', Δp2, Δs, pPre, pPost, Q, hpull, hpullA]
            let [g1] ← g.apply prf | throwError "iSpecialize: copy_pers_wand_mp_pers failed"
            if inPlaceIfPers && hName != aName then
              let g2 ← clearPersIfPresent g1 hName
              let g3 ← g2.withContext do
                let some (ctx2, Δp2, Δs2, Q2) ← parseEnvsEntailsCtx? (← g2.getType)
                  | throwError "iSpecialize: expected EnvsEntails goal"
                let some (p2, Δp2', hpull2) ← pullEnvName? Δp2 outName | return g2
                let prfR := ctx2.mkApp ``EnvsEntails.elim_pers_entails
                  #[mkStrLit hName, Δp2, Δp2', Δs2, p2, p2, Q2, hpull2,
                    ctx2.mkEntailsRefl p2]
                let [gR] ← g2.apply prfR | return g2
                normIpmGoal gR
              return (g3, hName)
            else
              return (← normIpmGoal g1, outName)
          else
            throwError "iSpecialize: wand argument hypothesis `{aName}` not found in spatial or persistent context"
        else
          throwError "iSpecialize: persistent `{hName}` is neither `∀ₛ` nor `-∗`, got `{p}`"
      else
        throwError "iSpecialize: hypothesis `{hName}` not found"

/-- Instantiate a universal quantifier `∀ₛ x, Φ x` with term `t`, or apply a magic wand `P -∗ R`
    to a spatial/persistent hypothesis `hArg`. -/
elab "iSpecialize" h:ident " with " t:term : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.termOrHyp t)
  replaceMainGoal [g']

/-- Discharge a leading pure wand `⌜φ⌝ -∗ R` in spatial or persistent hypothesis `h` using `t : φ`. -/
elab "iSpecialize" h:ident " with " "%" t:term : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.pure t)
  replaceMainGoal [g']

/-- Apply a magic wand `P -∗ R` in `h` to an explicit persistent hypothesis `#hArg`. -/
elab "iSpecialize" h:ident " with " "#" a:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let (g', _) ← specializeOneStep g h.getId.toString false (.persHyp a.getId.toString)
  replaceMainGoal [g']

/-- Multi-argument specialization `iSpecialize h with a1 a2 ...` where each item is a term (for `∀ₛ`),
    `%hp` (for `⌜φ⌝ -∗`), or a spatial/persistent hypothesis name `hArg` / `#hArg` (for `P -∗ Q`).
    Falls back to single-term function application if all items are plain terms and multi-arg fails. -/
elab (priority := high) "iSpecialize" h:ident " with " a0:ispecArg rest:(colGt ispecArg)+ : tactic => do
  let parsed0 ← liftMacroM <| parseISpecArg a0
  let parsedRest ← liftMacroM <| rest.toList.mapM parseISpecArg
  let allArgs := parsed0 :: parsedRest
  let (g0, _) ← ensureIpmGoal (← getMainGoal)
  let saved ← saveState
  try
    let mut curG := g0
    let mut curName := h.getId.toString
    let mut stepIdx := 0
    for arg in allArgs do
      let (nextG, nextName) ← specializeOneStep curG curName (stepIdx > 0) arg
      curG := nextG
      curName := nextName
      stepIdx := stepIdx + 1
    replaceMainGoal [curG]
  catch err =>
    -- Backwards-compatible fallback for unparenthesized single-term applications like
    -- `iSpecialize h with ((x).truncate 32).truncate 8` or `iSpecialize h with %f x`.
    let plainRest? : Option (Array (TSyntax `term)) :=
      parsedRest.foldlM (init := #[]) fun acc a =>
        match a with
        | .termOrHyp t => some (acc.push t)
        | _ => none
    match parsed0, plainRest? with
    | .termOrHyp t0, some ts =>
      restoreState saved
      let appStx : TSyntax `term := Syntax.mkApp t0 ts
      let (g', _) ← specializeOneStep g0 h.getId.toString false (.termOrHyp appStx)
      replaceMainGoal [g']
    | .pure t0, some ts =>
      restoreState saved
      let appStx : TSyntax `term := Syntax.mkApp t0 ts
      let (g', _) ← specializeOneStep g0 h.getId.toString false (.pure appStx)
      replaceMainGoal [g']
    | _, _ => throw err

/-- Apply a spatial or persistent magic wand `hWand : P -∗ R` to a spatial or persistent argument
    `hArg : P`, producing `hOut : R` (in `Δp` if both `hWand` and `hArg` are persistent,
    otherwise in `Δs`, consuming any spatial inputs and keeping persistent inputs intact). -/
elab "iApplyWand" wPers:("#")? hWand:ident aPers:("#")? hArg:ident " as " outPers:("#")? hOut:ident : tactic => do
  let _ := outPers
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let wName := hWand.getId.toString
  let aName := hArg.getId.toString
  let outName := hOut.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iApplyWand: expected EnvsEntails goal"
    if wPers.isNone then
      if let some (pW, Δs1, hpullW) ← pullEnvName? Δs wName then
        let pW ← instantiateMVars pW
        if let some (pPre, pPost) := ctx.isSepImp? pW then
          if aPers.isNone then
            if let some (pA, Δs2, hpullA) ← pullEnvName? Δs1 aName then
              if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
                throwError "iApplyWand: argument `{aName}` has type `{pA}`, expected `{pPre}`"
              let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp
                #[mkStrLit outName, Δp, Δs, Δs1, Δs2, pPre, pPost, Q, hpullW, hpullA]
              let [g'] ← g.apply prf | throwError "iApplyWand: elim_spatial_wand_mp failed"
              replaceMainGoal [← normIpmGoal g']
              return
          if let some (pA, Δp', hpullA) ← pullEnvName? Δp aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iApplyWand: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.elim_spatial_wand_mp_pers
              #[mkStrLit outName, Δp, Δp', Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
            let [g'] ← g.apply prf | throwError "iApplyWand: elim_spatial_wand_mp_pers failed"
            replaceMainGoal [← normIpmGoal g']
            return
          throwError "iApplyWand: argument hypothesis `{aName}` not found"
        else
          throwError "iApplyWand: `{wName}` is not a magic wand (`P -∗ R`), got `{pW}`"
    if let some (pW, Δp1, hpullW) ← pullEnvName? Δp wName then
      let pW ← instantiateMVars pW
      if let some (pPre, pPost) := ctx.isSepImp? pW then
        if aPers.isNone then
          if let some (pA, Δs1, hpullA) ← pullEnvName? Δs aName then
            if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
              throwError "iApplyWand: argument `{aName}` has type `{pA}`, expected `{pPre}`"
            let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_spatial
              #[mkStrLit outName, Δp, Δp1, Δs, Δs1, pPre, pPost, Q, hpullW, hpullA]
            let [g'] ← g.apply prf | throwError "iApplyWand: copy_pers_wand_mp_spatial failed"
            replaceMainGoal [← normIpmGoal g']
            return
        if let some (pA, Δp2, hpullA) ← pullEnvName? Δp aName then
          if !(← atomsMatch pA pPre) && !(← isDefEq pA pPre) then
            throwError "iApplyWand: persistent argument `{aName}` has type `{pA}`, expected `{pPre}`"
          let prf := ctx.mkApp ``EnvsEntails.copy_pers_wand_mp_pers
            #[mkStrLit outName, Δp, Δp1, Δp2, Δs, pPre, pPost, Q, hpullW, hpullA]
          let [g'] ← g.apply prf | throwError "iApplyWand: copy_pers_wand_mp_pers failed"
          replaceMainGoal [← normIpmGoal g']
          return
        throwError "iApplyWand: argument hypothesis `{aName}` not found"
      else
        throwError "iApplyWand: persistent `{wName}` is not a magic wand (`P -∗ R`), got `{pW}`"
    else
      throwError "iApplyWand: wand hypothesis `{wName}` not found in spatial or persistent context"

/-- Non-consuming pure fact extraction: given `h : P` (spatial or persistent) and `e : P ⊢ ⌜φ⌝`,
    keep `h` intact in context and introduce `hp : φ` into the Lean local context. -/
elab "iPure" h:ident " with " e:term " as " "%" hp:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iPure: expected EnvsEntails goal"
    let elabPureLemma (p : Expr) : TacticM (Expr × Expr × Expr) := do
      let phiMv ← mkFreshExprMVar (mkSort Level.zero)
      let expectedTy := mkApp2 (mkConst ctx.ops.entails) p (ctx.mkPure phiMv)
      let eVal ← elabTerm e (some expectedTy)
      let eTy ← whnf (← instantiateMVars (← inferType eVal))
      match ctx.isEntails? eTy with
      | some (a, b) =>
        match ctx.isPure? (← instantiateMVars b) with
        | some phi => Pure.pure (eVal, a, phi)
        | none => throwError "iPure: lemma conclusion must be `⌜φ⌝`, got `{b}`"
      | none => throwError "iPure: lemma must have type `P ⊢ ⌜φ⌝`, got `{eTy}`"
    if let some (p, Δs', hpull) ← pullEnvName? Δs hName then
      let p ← instantiateMVars p
      let (eVal, pSrc, φ) ← elabPureLemma p
      if !(← atomsMatch p pSrc) && !(← isDefEq p pSrc) then
        throwError "iPure: `{hName}` has type `{p}`, expected `{pSrc}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_assert_pure
        #[Δp, Δs, Δs', pSrc, Q, φ, hpull, eVal]
      let [g1] ← g.apply prf | throwError "iPure: elim_spatial_assert_pure failed"
      let (_, g2) ← g1.intro hp.getId
      replaceMainGoal [← normIpmGoal g2]
    else if let some (p, Δp', hpull) ← pullEnvName? Δp hName then
      let p ← instantiateMVars p
      let (eVal, pSrc, φ) ← elabPureLemma p
      if !(← atomsMatch p pSrc) && !(← isDefEq p pSrc) then
        throwError "iPure: persistent `{hName}` has type `{p}`, expected `{pSrc}`"
      let prf := ctx.mkApp ``EnvsEntails.elim_pers_assert_pure
        #[Δp, Δp', Δs, pSrc, Q, φ, hpull, eVal]
      let [g1] ← g.apply prf | throwError "iPure: elim_pers_assert_pure failed"
      let (_, g2) ← g1.intro hp.getId
      replaceMainGoal [← normIpmGoal g2]
    else
      throwError "iPure: hypothesis `{hName}` not found"

/-- Shared implementation for focusing an uninitialized slice `[off, off + len)` out of
    spatial `h : ptsToUninit base cap`, producing `[hSub hBack]`. -/
private def focusUninitCore (mvarId : MVarId) (hName : String) (off len : TSyntax `term)
    (hSubName : Name) (hBackName? : Option Name) (tag : String) : TacticM (List MVarId) := do
  let g ← normIpmGoal mvarId
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "{tag}: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "{tag}: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, cap) := ctx.isPtsToUninit? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, cap]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := mkAppN (mkConst ``EnvsEntails.ptsToUninit_focus_zero_wand)
            #[base, cap, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], cap]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := mkAppN (mkConst ``EnvsEntails.ptsToUninit_focus_wand)
            #[base, cap, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focusUninit"
      let backName ← match hBackName? with
        | some bn => Pure.pure bn
        | none =>
          if hSubName.toString != hName then
            Pure.pure (Name.mkSimple hName)
          else
            Pure.pure (Name.mkSimple (← freshName Δp Δs' (hName ++ "_back")))
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "{tag}: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSubName, .ident backName])
      if solved then
        return gsCont
      else
        return (boundMVar.mvarId! :: gsCont)
    else
      throwError "{tag}: expected `ptsToUninit base cap`, got `{p}`"

/-- Focus a byte sub-slice `[off, off + len)` out of spatial `h : ptsTo base .full bs` or
    `h : ptsToUninit base cap`, producing `[hSub hBack]` where `hBack` is the closing magic wand.
    Specializes `off = 0` to clean prefix slicing (`ptsTo base .full (bs.take len)` / `ptsToUninit base len`). -/
elab "iFocus" h:ident " at " off:term ", " len:term " as " "[" hSub:ident hBack:ident "]" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocus: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "iFocus: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let dq ← instantiateMVars dq
      if !(← isDefEq dq (mkConst ``AtomSep.Dfrac.full)) then
        throwError "iFocus: hypothesis `{hName}` has non-`.full` fraction `{dq}`; use `iFocusRo` for read-only / fractional `ptsTo`"
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, sideGoals) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusZeroWand? with
            | some nm => mkAppN (mkConst nm) #[base, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_zero_wandG #[base, bs, lenVal, boundMVar]
          Pure.pure (lem, if solved then [] else [boundMVar.mvarId!])
        else
          let endOffVal ← match offVal.nat?, lenVal.nat? with
            | some o, some l => Pure.pure (mkNatLit (o + l))
            | _, _ => mkAppM ``HAdd.hAdd #[offVal, lenVal]
          let hendTy ← mkAppM ``Eq #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], endOffVal]
          let hendMVar ← mkFreshExprMVar hendTy .syntheticOpaque `hend
          let hendSolved ← trySolvePureGoal hendMVar.mvarId!
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let boundSolved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusWand? with
            | some nm => mkAppN (mkConst nm) #[base, bs, offVal, lenVal, endOffVal, hendMVar, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_wandG #[base, bs, offVal, lenVal, endOffVal, hendMVar, boundMVar]
          let mut sides : List MVarId := []
          if !hendSolved then sides := sides ++ [hendMVar.mvarId!]
          if !boundSolved then sides := sides ++ [boundMVar.mvarId!]
          Pure.pure (lem, sides)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focus"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocus: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSub.getId, .ident hBack.getId])
      replaceMainGoal (sideGoals ++ gsCont)
    else if (ctx.isPtsToUninit? p).isSome then
      let gs ← focusUninitCore g hName off len hSub.getId (some hBack.getId) "iFocus"
      replaceMainGoal gs
    else
      throwError "iFocus: expected `ptsTo base .full bs` or `ptsToUninit base cap`, got `{p}`"

/-- Focus a read-only / polymorphic-`Dfrac` byte sub-slice `[off, off + len)` out of spatial
    `h : ptsTo base dq bs`, producing `[hSub hBack]` with non-mutating restoration wand. -/
elab "iFocusRo" h:ident " at " off:term ", " len:term " as " "[" hSub:ident hBack:ident "]" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocusRo: expected EnvsEntails goal"
    let some (p, Δs', hpull) ← pullEnvName? Δs hName
      | throwError "iFocusRo: spatial hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusRoZeroWand? with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_zero_wandG #[base, dq, bs, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusRoWand? with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, offVal, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_wandG #[base, dq, bs, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let tmp ← freshName Δp Δs' "__focusRo"
      let prf := ctx.mkApp ``EnvsEntails.elim_spatial_entails
        #[mkStrLit tmp, Δp, Δs, Δs', p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocusRo: elim_spatial_entails failed"
      let gsCont ← destructSpatialHyp gCont tmp (.conj [.ident hSub.getId, .ident hBack.getId])
      if solved then
        replaceMainGoal gsCont
      else
        replaceMainGoal (boundMVar.mvarId! :: gsCont)
    else
      throwError "iFocusRo: expected `ptsTo base dq bs`, got `{p}`"

/-- Persistent read-only sub-slice projection: given persistent `h : ptsTo base dq bs` in `Δp`,
    project `ptsTo (base + off) dq ((bs.drop off).take len)` directly into `Δp` as `#hSub`. -/
elab "iFocusRo" "#"? h:ident " at " off:term ", " len:term " as " "#" hSub:ident : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let g ← normIpmGoal g
  let hName := h.getId.toString
  g.withContext do
    let some (ctx, Δp, Δs, Q) ← parseEnvsEntailsCtx? (← g.getType)
      | throwError "iFocusRo #: expected EnvsEntails goal"
    let some (p, Δp', hpull) ← pullEnvName? Δp hName
      | throwError "iFocusRo #: persistent hypothesis `{hName}` not found"
    let p ← instantiateMVars p
    if let some (base, dq, bs) := ctx.isPtsTo? p then
      let offVal ← elabTerm off (some (mkConst ``Nat))
      let lenVal ← elabTerm len (some (mkConst ``Nat))
      let (lem, boundMVar, solved) ←
        if offVal.nat? == some 0 then
          let boundTy ← mkAppM ``LE.le #[lenVal, ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusRoZeroPers? with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_zero_persG #[base, dq, bs, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
        else
          let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offVal, lenVal], ← mkAppM ``List.length #[bs]]
          let boundMVar ← mkFreshExprMVar boundTy .syntheticOpaque `hbound
          let solved ← trySolvePureGoal boundMVar.mvarId!
          let lem := match ctx.ops.ptsToFocusRoPers? with
            | some nm => mkAppN (mkConst nm) #[base, dq, bs, offVal, lenVal, boundMVar]
            | none => ctx.mkApp ``EnvsEntails.ptsTo_focus_ro_persG #[base, dq, bs, offVal, lenVal, boundMVar]
          Pure.pure (lem, boundMVar, solved)
      let lemTy ← inferType lem
      let pDst := lemTy.appArg!
      let prf := ctx.mkApp ``EnvsEntails.copy_pers_entails
        #[mkStrLit hSub.getId.toString, Δp, Δp', Δs, p, pDst, Q, hpull, lem]
      let gCont :: _ ← g.apply prf | throwError "iFocusRo #: copy_pers_entails failed"
      let gCont ← normIpmGoal gCont
      if solved then
        replaceMainGoal [gCont]
      else
        replaceMainGoal [boundMVar.mvarId!, gCont]
    else
      throwError "iFocusRo #: expected `ptsTo base dq bs`, got `{p}`"

/-- Recursively split any `∗` or `emp` leaf in `Δp`. -/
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

/-- Re-split any newly exposed `∗` / `emp` leaves across both `Δp` and `Δs`. -/
private partial def collectEnvLeafNames (env : Expr) : List String :=
  match env.getAppFnArgs with
  | (``Env.leaf, #[_, nameExpr, _]) =>
    match nameExpr with
    | .lit (.strVal s) => [s]
    | _ => []
  | (``Env.node, #[_, l, r]) | (``Env.mkNode, #[_, l, r]) =>
    collectEnvLeafNames l ++ collectEnvLeafNames r
  | _ => []

/-- Normalize all leaves in `Δp` and `Δs` by splitting exposed `∗` / `emp` conjuncts. -/
elab "iNorm" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  let mut cur ← normIpmGoal g
  let (pNames, sNames) ← cur.withContext do
    let some (Δp, Δs, _) ← parseEnvsEntails? (← cur.getType) | return ([], [])
    return (collectEnvLeafNames Δp, collectEnvLeafNames Δs)
  for n in pNames do
    cur ← autoSplitPers cur n
  for n in sNames do
    cur ← autoSplitSpatial cur n
  replaceMainGoal [← normIpmGoal cur]

/-- Unfold user-defined `SepProp` predicates cleanly in the IPM goal and split any newly exposed
    `∗` conjuncts in both `Δp` and `Δs` (never unfolding `SepProp` internals). -/
macro "iUnfold" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (dsimp only [$ds,*]; try iNorm))

end AtomSep.IPM
