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
public meta import ProofLib.IPM.CoreOps

/-!
# Structured Keyword-Clause IPM Tactic DSL (`ProofLib.IPM.Dsl`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Design (`D1.A`)**: A single top-level tactic prefix (`ipm`) with **6 orthogonal sub-verbs**
  and explicit non-reserved English keyword clauses — eliminating ad-hoc domain tactic sprawl
  (`iFocus*`, `iReclaim`, `iMergeUninit`, `iMaterialize`, `iApplyWand`, `iPure`) via
  premise-directed forward elaboration, multi-argument wand specialization, and open Rocq-style
  typeclasses (`ElimModal`, `CombineSepAs`):
  1. `ipm enter` / `ipm enter as <pat>` / `ipm exit` / `ipm intro <pat>, ...`
  2. `ipm have`: destruct (`from hyp h`), wand/forall application (`from hyp h with [val/proof/hyp/pers]`),
     consuming/borrowing lemma application (`consuming`/`borrowing ... by <lem>`), and smart merging
     (`hOut := combine [h1, h2]`).
  3. `ipm update`: `intro`, modal/uninit elimination (`from hyp h`), and view-shift lemmas (`by <lem>`).
  4. `ipm goal`: `split` (`left`/`right`), `left`/`right`, `exists`, `pure`, `apply` (`hyp`/`by`), `exact`, `assumption`.
  5. `ipm frame`: `ipm frame`, `ipm frame [h1, ...]`, `ipm frame!`.
  6. `ipm ctx`: `clear`, `rename`, `unfold`, `norm`.
- **Parser Hygiene**: Uses non-reserved keywords (`&"..."` and scoped `ipmPat` parsers) so ordinary
  Lean identifiers (`pure`, `val`, `left`, `right`, `hyp`, `pers`, `mod`, `drop`, etc.) remain
  completely unshadowed in Lean terms and tactics.
- **Coexistence**: Uses the dedicated `ipm` prefix so existing `i*` proofs continue to build
  untouched during incremental migration.
-/

public section

declare_syntax_cat ipmPat
syntax "_" : ipmPat
syntax "[" sepBy1(ipmPat, ",") "]" : ipmPat
syntax "exists " ident ", " ipmPat : ipmPat
syntax "⟨" sepBy1(ipmPat, ",") "⟩" : ipmPat
syntax "(" ipmPat " | " ipmPat ")" : ipmPat

declare_syntax_cat ipmSpecArg
syntax ident colGt term : ipmSpecArg

end

public meta section

set_option autoImplicit false

namespace AtomSep.IPM.Dsl

open Lean Meta Elab Tactic
open AtomSep.IPM AtomSep.IPM.Engine AtomSep.IPM.CoreOps

/-- Scoped non-reserved atom parser for `ipmPat`: matches `pers h`, `pure h`/`pure _`, `mod pat`,
    `drop`, or a plain spatial hypothesis identifier without reserving those words globally. -/
@[ipmPat_parser] def ipmPatAtom : Parser.Parser :=
  Parser.leadingNode `ipmPatAtom 1024 <|
    Parser.node `ipmPatPers (Parser.nonReservedSymbol "pers" >> Parser.ident) <|>
    Parser.node `ipmPatPure (Parser.nonReservedSymbol "pure" >> (Parser.ident <|> Parser.symbol "_")) <|>
    Parser.node `ipmPatMod (Parser.nonReservedSymbol "mod" >> Parser.categoryParser `ipmPat 0) <|>
    Parser.node `ipmPatIdent Parser.ident

/-- Parse `TSyntax `ipmPat` into the shared `CoreOps.IPat` AST. -/
partial def parseIpmPat (stx : TSyntax `ipmPat) : MacroM IPat := do
  if stx.raw.getKind == `ipmPatAtom then
    let inner := stx.raw[0]
    match inner.getKind with
    | `ipmPatPers => return .pers inner[1].getId
    | `ipmPatPure =>
      let arg := inner[1]
      if arg.isIdent then return .pure arg.getId
      else return .pure `_
    | `ipmPatMod => return .mod (← parseIpmPat ⟨inner[1]⟩)
    | `ipmPatIdent =>
      let nm := inner[0].getId
      if nm == `drop then return .wild
      else return .ident nm
    | _ => Macro.throwErrorAt stx "unsupported `ipm` atom pattern"
  match stx with
  | `(ipmPat| _) => return .wild
  | `(ipmPat| [$ps:ipmPat,*]) => return .conj (← ps.getElems.toList.mapM parseIpmPat)
  | `(ipmPat| exists $x:ident, $p:ipmPat) => return .tuple [.pure x.getId, ← parseIpmPat p]
  | `(ipmPat| ⟨$ps:ipmPat,*⟩) => return .tuple (← ps.getElems.toList.mapM parseIpmPat)
  | `(ipmPat| ($l:ipmPat | $r:ipmPat)) => return .disj (← parseIpmPat l) (← parseIpmPat r)
  | _ => Macro.throwErrorAt stx "unsupported `ipm` pattern"

/-- Parse `TSyntax `ipmSpecArg` (`val t`, `proof hp`/`proof _`, `hyp h`, `pers h`). -/
def parseIpmSpecArg (stx : TSyntax `ipmSpecArg) : MacroM SpecArg := do
  match stx with
  | `(ipmSpecArg| $k:ident $t:term) =>
    match k.getId with
    | `val => return .term t
    | `proof => return .pure t
    | `hyp =>
      if t.raw.isIdent then return .spatialHyp t.raw.getId
      else Macro.throwErrorAt t "`hyp` expects a spatial hypothesis name"
    | `pers =>
      if t.raw.isIdent then return .persHyp t.raw.getId
      else Macro.throwErrorAt t "`pers` expects a persistent hypothesis name"
    | other =>
      Macro.throwErrorAt k s!"unknown `ipm` argument tag `{other}` (expected `val`, `proof`, `hyp`, or `pers`)"
  | _ => Macro.throwErrorAt stx "unsupported `ipm` specialization argument"

/-! ## 1. `ipm enter` / `ipm exit` / `ipm intro` -/

/-- Enter IPM mode from `P ⊢ Q` or `Reaches`, auto-splitting top-level `∗` conjuncts. -/
elab "ipm" &"enter" : tactic => do
  replaceMainGoal (← startCore (← getMainGoal) none)

/-- Enter IPM mode and immediately destruct the precondition with `pat`. -/
elab "ipm" &"enter" " as " pat:ipmPat : tactic => do
  replaceMainGoal (← startCore (← getMainGoal) (some (← liftMacroM <| parseIpmPat pat)))

/-- Exit IPM mode back to a plain `AtomSep.Entails` (`⊢`) judgment. -/
elab "ipm" &"exit" : tactic => do
  replaceMainGoal (← stopCore (← getMainGoal))

/-- Introduce one or more binders/premises (`∀`, `∀ₛ`, `⌜φ⌝ -∗`, `P -∗`, `□ P -∗`). -/
elab "ipm" &"intro" pats:ipmPat,+ : tactic => do
  let parsed ← liftMacroM <| pats.getElems.toList.mapM parseIpmPat
  replaceMainGoal (← introsCore (← getMainGoal) parsed)

/-! ## 2. `ipm have` (Forward Derivation, Destructing, Wands, Borrowing, & Merging) -/

/-- Destruct a named spatial or persistent hypothesis into `pat`. -/
elab "ipm" " have " pat:ipmPat " from " &"hyp" h:ident : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← destructHypCore (← getMainGoal) h.getId.toString parsed)

/-- Specialize a spatial or persistent wand/forall hypothesis `h` with tagged arguments
    (`[val t, proof hp, hyp hArg, pers hRo]`) and destruct the result into `pat`. -/
elab "ipm" " have " pat:ipmPat " from " &"hyp" h:ident " with " "[" args:ipmSpecArg,+ "]" : tactic => do
  let sargs ← liftMacroM <| args.getElems.toList.mapM parseIpmSpecArg
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← specializeHypCore (← getMainGoal) h.getId.toString sargs (some parsed))

/-- Forward-apply a Lean entailment lemma `e : P ⊢ Q` (or `P = Q`) from `emp` or an auto-matched hypothesis. -/
elab "ipm" " have " pat:ipmPat " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← forwardLemmaCore (← getMainGoal) e [] false parsed)

/-- Forward-apply `e : (P1 ∗ ...) ⊢ Q` consuming spatial hypotheses `[h1, ...]`, with premise-directed
    implicit inference and automatic `Prop` side-condition discharge. -/
elab "ipm" " have " pat:ipmPat &"consuming" "[" hs:ident,+ "]" " by " e:term : tactic => do
  let refs := hs.getElems.toList.map fun id => { name := id.getId : HypRef }
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← forwardLemmaCore (← getMainGoal) e refs false parsed)

/-- Single-hypothesis shorthand for `ipm have pat consuming [h] by e`. -/
elab "ipm" " have " pat:ipmPat &"consuming" h:ident " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← forwardLemmaCore (← getMainGoal) e [{ name := h.getId }] false parsed)

/-- Non-consuming borrow: apply `e : P ⊢ ⌜φ⌝` or `P ⊢ R` (`[SepPersistent R]` / persistent `h`)
    while keeping `h` intact in context. -/
elab "ipm" " have " pat:ipmPat &"borrowing" "[" h:ident "]" " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← forwardLemmaCore (← getMainGoal) e [{ name := h.getId }] true parsed)

/-- Single-hypothesis shorthand for `ipm have pat borrowing [h] by e`. -/
elab "ipm" " have " pat:ipmPat &"borrowing" h:ident " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← forwardLemmaCore (← getMainGoal) e [{ name := h.getId }] true parsed)

/-- Combine two or more spatial hypotheses via open `CombineSepAs` (automatically merging adjacent
    `ptsToUninit` or `ptsTo` slices; falls back to `P1 ∗ P2`). -/
elab "ipm" " have " hOut:ident " := " &"combine" "[" hs:ident,+ "]" : tactic => do
  let names := hs.getElems.toList.map (·.getId.toString)
  replaceMainGoal (← combineHypsCore (← getMainGoal) names hOut.getId.toString)

/-! ## 3. `ipm update` (Modalities via Open `ElimModal`: `|==>`, `□`, `ptsToUninit`) -/

/-- Introduce `|==>` or `□` in the goal. -/
elab "ipm" &"update" &"intro" : tactic => do
  replaceMainGoal (← modIntroCore (← getMainGoal))

/-- Eliminate a modal spatial hypothesis (`|==> P`, `ptsToUninit addr len`, or any `ElimModal` instance). -/
elab "ipm" &"update" pat:ipmPat " from " &"hyp" h:ident : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← destructHypCore (← getMainGoal) h.getId.toString (.mod parsed))

/-- Apply a view-shift lemma `e : P ⊢ |==> P'` (from `emp` or auto-matched hyp). -/
elab "ipm" &"update" pat:ipmPat " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← modLemmaCore (← getMainGoal) e [] parsed)

/-- Apply a view-shift lemma `e : (P1 ∗ ...) ⊢ |==> P'` consuming `[h1, ...]`. -/
elab "ipm" &"update" pat:ipmPat &"consuming" "[" hs:ident,+ "]" " by " e:term : tactic => do
  let refs := hs.getElems.toList.map fun id => { name := id.getId : HypRef }
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← modLemmaCore (← getMainGoal) e refs parsed)

/-- Single-hypothesis shorthand for `ipm update pat consuming [h] by e`. -/
elab "ipm" &"update" pat:ipmPat &"consuming" h:ident " by " e:term : tactic => do
  let parsed ← liftMacroM <| parseIpmPat pat
  replaceMainGoal (← modLemmaCore (← getMainGoal) e [{ name := h.getId }] parsed)

/-! ## 4. `ipm goal` (Goal Connectives & Backward Chaining) -/

/-- Split `Q1 ∧ₛ Q2`, `⌜φ⌝ ∗ Q`, `Q ∗ ⌜φ⌝`, or `□ P ∗ Q`. -/
elab "ipm" &"goal" &"split" : tactic => do
  replaceMainGoal (← splitAutoCore (← getMainGoal))

/-- Split `Q1 ∗ Q2`, sending listed spatial hypotheses to the left subgoal and the rest right. -/
elab "ipm" &"goal" &"split" &"left" "[" hs:ident,* "]" : tactic => do
  replaceMainGoal (← splitPartitionCore (← getMainGoal) true (hs.getElems.map (·.getId.toString)))

/-- Split `Q1 ∗ Q2`, sending listed spatial hypotheses to the right subgoal and the rest left. -/
elab "ipm" &"goal" &"split" &"right" "[" hs:ident,* "]" : tactic => do
  replaceMainGoal (← splitPartitionCore (← getMainGoal) false (hs.getElems.map (·.getId.toString)))

/-- Select the left disjunct of `Q1 ∨ₛ Q2`. -/
elab "ipm" &"goal" &"left" : tactic => do
  replaceMainGoal (← leftCore (← getMainGoal))

/-- Select the right disjunct of `Q1 ∨ₛ Q2`. -/
elab "ipm" &"goal" &"right" : tactic => do
  replaceMainGoal (← rightCore (← getMainGoal))

/-- Provide one or more existential witnesses for `∃ₛ` in the goal. -/
elab "ipm" &"goal" " exists " ws:term,+ : tactic => do
  replaceMainGoal (← existsCore (← getMainGoal) ws.getElems.toList)

/-- Lower `⌜φ⌝` (or close `emp`) into a plain Lean `Prop` goal (safe no-op if already `Prop`). -/
elab "ipm" &"goal" &"pure" : tactic => do
  replaceMainGoal (← pureIntroCore (← getMainGoal))

/-- Backward-apply a named spatial or persistent wand/hypothesis `h`. -/
elab "ipm" &"goal" &"apply" &"hyp" h:ident : tactic => do
  replaceMainGoal (← applyHypCore (← getMainGoal) h.getId.toString)

/-- Backward-apply a Lean entailment lemma `e : P ⊢ Q` (or `P = Q`) with auto `Prop` side-goal discharge. -/
elab "ipm" &"goal" &"apply" " by " e:term : tactic => do
  replaceMainGoal (← applyLemmaCore (← getMainGoal) e)

/-- Close the goal with named hypothesis `h` (spatial or persistent). -/
elab "ipm" &"goal" &"exact" h:ident : tactic => do
  replaceMainGoal (← exactHypCore (← getMainGoal) h.getId.toString)

/-- Close the goal from any matching hypothesis in `Δp` or `Δs` (or `emp`). -/
elab "ipm" &"goal" &"assumption" : tactic => do
  replaceMainGoal (← assumptionCore (← getMainGoal))

/-! ## 5. `ipm frame` (Deterministic `O(n log n)` Framing) -/

/-- Deterministically frame matched conjuncts from `Δp` and `Δs`. -/
elab "ipm" &"frame" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← iFrameCore g none false)

/-- Frame only the listed hypotheses `[h1, h2, ...]`. -/
elab "ipm" &"frame" "[" hs:ident,* "]" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← iFrameCore g (some (hs.getElems.map (·.getId.toString))) false)

/-- Aggressive deterministic framing plus pure side-goal discharge and `SpatialPlanner` carving. -/
elab "ipm" &"frame!" : tactic => do
  let (g, _) ← ensureIpmGoal (← getMainGoal)
  replaceMainGoal (← iFrameCore g none true)

/-! ## 6. `ipm ctx` (Context Housekeeping) -/

/-- Drop one or more spatial or persistent hypotheses. -/
elab "ipm" &"ctx" &"clear" "[" hs:ident,+ "]" : tactic => do
  replaceMainGoal (← clearHypsCore (← getMainGoal) (hs.getElems.toList.map (·.getId.toString)))

/-- Rename a spatial or persistent hypothesis `h1` to `h2`. -/
elab "ipm" &"ctx" &"rename" h1:ident " to " h2:ident : tactic => do
  replaceMainGoal (← renameHypCore (← getMainGoal) h1.getId.toString h2.getId.toString)

/-- Re-split any exposed `∗` / `emp` leaves across `Δp` and `Δs`. -/
elab "ipm" &"ctx" &"norm" : tactic => do
  replaceMainGoal (← normCore (← getMainGoal))

/-- Unfold user-defined `SepProp` predicates across context and goal without auto-renaming leaves. -/
macro "ipm" &"ctx" &"unfold" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp only [$ds,*])

end AtomSep.IPM.Dsl
