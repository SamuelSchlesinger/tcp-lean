/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean
public meta import Lean

/-!
# Kernel Axiom Legitimacy & Blame Auditor (`ProofLib.Testing.AxiomAudit.Core`)

- **Layer / Role**: Trust-verification metaprogramming infrastructure (`Testing`, invoked by
  `scripts/axiom-audit`).
- **Purpose**: Audits all user-facing theorems, safe definitions, and axioms declared in target
  Lean modules via `Lean.collectAxioms` (which inspects pre-computed `.olean` `exportedAxiomsExt`
  entries across `module` boundaries as well as private bodies in the current module), verifying
  that every declaration depends **only** on Lean's three standard logical axioms:
  `[propext, Quot.sound, Classical.choice]`.
  Whenever a non-standard axiom (`sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`,
  `Lean.trustCompiler`, or any custom `axiom`) is found, attributes blame to the deepest reachable
  declaration that introduced it.

## Commands

- `#axiom_audit_modules[!] <ModulePrefix>+`: audit every loaded module equal to or nested under any
  `<ModulePrefix>` (submodules included). With `!`, fails closed via `throwError` on any violation.
- `#axiom_audit_module[!] <Module>+`: audit only the exact listed `<Module>`s (submodules excluded).
  With `!`, fails closed via `throwError` on any violation.
-/

set_option autoImplicit false

public meta section

namespace ProofLib.Testing.AxiomAudit

open Lean Elab Command

/-- Standard Lean kernel axioms permitted in verified declarations. -/
@[expose] def isStandardLeanAxiom (ax : Name) : Bool :=
  ax == ``propext || ax == ``Quot.sound || ax == ``Classical.choice

/-- Human-readable classification for a non-standard axiom. -/
@[expose] def describeDisallowedAxiom (ax : Name) : String :=
  if ax == ``sorryAx then
    "sorry (sorryAx)"
  else if ax == `Lean.ofReduceBool || ax == `Lean.ofReduceNat then
    s!"kernel reflection certificate ({ax})"
  else if ax == `Lean.trustCompiler then
    "compiler trust / native_decide (Lean.trustCompiler)"
  else
    s!"custom axiom ({ax})"

/-- Whether `declName` is a compiler/elaborator-generated auxiliary declaration that should not be
    reported as a standalone user-facing declaration (its axioms are still attributed whenever any
    user-facing declaration references it). Private user declarations (`_private.<mod>.0.<name>`)
    are unwrapped so `private theorem` / `private def` declarations ARE audited directly. -/
def isCompilerAuxDecl (declName : Name) : Bool :=
  let user := (Lean.privateToUserName? declName).getD declName
  user.isInternalDetail || user.hasMacroScopes

/-- Pretty-print a declaration name (unwrapping `_private` prefixes for readable diagnostics). -/
def prettyDeclName (declName : Name) : Name :=
  (Lean.privateToUserName? declName).getD declName

/-- Owning module name of `c` in `env`. -/
def declModuleName (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => env.mainModule

/-- Direct constant references visible in `c`'s type and (when accessible) value in `privateEnv`. -/
private def directUsedConstants (privateEnv : Environment) (c : Name) : Array Name :=
  match privateEnv.find? c with
  | some (.axiomInfo v)  => v.type.getUsedConstants
  | some (.defnInfo v)   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v)    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v)   => v.type.getUsedConstants
  | some (.recInfo v)    => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _                    => #[]

/-- Locate the deepest reachable non-axiom declaration in `privateEnv` that introduces `badAx` into
    `rootDecl`. Executed only when `rootDecl` is already known to depend on `badAx`. -/
partial def findIntroducingDecl (privateEnv : Environment) (rootDecl badAx : Name) :
    CommandElabM Name := do
  let rec go (cur : Name) (visited : NameSet) : CommandElabM Name := do
    if cur == badAx then
      return cur
    let visited := visited.insert cur
    let deps := directUsedConstants privateEnv cur
    for dep in deps do
      if dep != badAx && !visited.contains dep then
        let depAxs ← liftCoreM (Lean.collectAxioms dep)
        if depAxs.contains badAx then
          return ← go dep visited
    return cur
  go rootDecl {}

/-- Record of a declaration that depends on one or more disallowed axioms. -/
structure DirtyFinding where
  modName : Name
  declName : Name
  badAxiom : Name
  blamedDecl : Name
  blamedMod : Name
  directVisible : Bool

/-- Collect `(modName, ConstantInfo)` pairs across all loaded modules matching `keepMod`. -/
private def collectTargetDecls (env : Environment) (keepMod : Name → Bool) :
    Array Name × Array (Name × ConstantInfo) := Id.run do
  let privateEnv := env.setExporting false
  let mut matchedMods : Array Name := #[]
  let mut decls : Array (Name × ConstantInfo) := #[]
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  for h : idx in [0 : modNames.size] do
    let m := modNames[idx]
    if keepMod m then
      matchedMods := matchedMods.push m
      if h2 : idx < modData.size then
        for ci in modData[idx].constants do
          decls := decls.push (m, ci)
  if keepMod env.mainModule then
    matchedMods := matchedMods.push env.mainModule
    decls := privateEnv.constants.map₂.foldl
      (fun acc _ ci => acc.push (env.mainModule, ci)) decls
  let sortedDecls := decls.qsort fun (m1, c1) (m2, c2) =>
    if m1 == m2 then Name.lt c1.name c2.name else Name.lt m1 m2
  return (matchedMods.qsort Name.lt, sortedDecls)

/-- Whether `ci` is a user-facing declaration subject to direct axiom auditing. -/
private def shouldAuditDecl (ci : ConstantInfo) : Bool :=
  if ci.isUnsafe then
    false
  else
    match ci with
    | .axiomInfo _ => true
    | .thmInfo _ => !isCompilerAuxDecl ci.name
    | .defnInfo _ => !isCompilerAuxDecl ci.name
    | .opaqueInfo _ => !isCompilerAuxDecl ci.name
    | _ => false

/-- Shared implementation for `#axiom_audit_modules[!]` and `#axiom_audit_module[!]`. -/
def runAxiomAudit (targets : Array Name) (includeSubmodules : Bool) (strict : Bool) :
    CommandElabM Unit := do
  let env ← getEnv
  let privateEnv := env.setExporting false
  let isFixtureMod (m : Name) : Bool :=
    match m with
    | .str _ "Fixtures" => true
    | _ => false
  let matchesTarget (t m : Name) : Bool :=
    if m == t then true
    else if includeSubmodules then t.isPrefixOf m && !isFixtureMod m
    else false
  let exactSet : Std.HashSet Name :=
    if includeSubmodules then {} else targets.foldl (init := {}) fun s t => s.insert t
  let keepMod (m : Name) : Bool :=
    if includeSubmodules then targets.any (fun t => matchesTarget t m)
    else exactSet.contains m
  let (matchedMods, candidates) := collectTargetDecls env keepMod
  let matchedSet : Std.HashSet Name :=
    if includeSubmodules then {} else matchedMods.foldl (init := {}) fun s m => s.insert m
  for t in targets do
    let found :=
      if includeSubmodules then matchedMods.any (fun m => matchesTarget t m)
      else matchedSet.contains t
    if !found then
      let msg := s!"axiom-audit: target `{t}` matched zero loaded modules"
      if strict then
        throwError "{msg}"
      else
        logWarning m!"{msg}"
  let mut auditedCount : Nat := 0
  let mut findings : Array DirtyFinding := #[]
  for (modName, ci) in candidates do
    if shouldAuditDecl ci then
      auditedCount := auditedCount + 1
      let axs ← liftCoreM (Lean.collectAxioms ci.name)
      for ax in axs do
        if !isStandardLeanAxiom ax then
          let blamed ← findIntroducingDecl privateEnv ci.name ax
          let blamedMod := declModuleName env blamed
          let directVisible :=
            blamed == ax || (directUsedConstants privateEnv blamed).contains ax
          findings := findings.push {
            modName := modName
            declName := ci.name
            badAxiom := ax
            blamedDecl := blamed
            blamedMod := blamedMod
            directVisible := directVisible
          }
  if findings.isEmpty then
    logInfo m!"axiom-audit: {auditedCount} declaration(s) across {matchedMods.size} module(s) clean (only [propext, Quot.sound, Classical.choice])."
  else
    let lines := findings.map fun f =>
      let prettyDecl := prettyDeclName f.declName
      let prettyBlame := prettyDeclName f.blamedDecl
      let desc := describeDisallowedAxiom f.badAxiom
      if f.blamedDecl == f.declName then
        if f.directVisible then
          s!"  - {f.modName}: `{prettyDecl}` depends on {desc} (introduced directly)"
        else
          s!"  - {f.modName}: `{prettyDecl}` depends on {desc} (via module-sealed proof)"
      else
        s!"  - {f.modName}: `{prettyDecl}` depends on {desc} (introduced by `{prettyBlame}` in `{f.blamedMod}`)"
    let report :=
      s!"axiom-audit: {findings.size} non-standard axiom dependency(ies) across {auditedCount} declaration(s):\n" ++
      String.intercalate "\n" lines.toList
    if strict then
      throwError "{report}"
    else
      logWarning m!"{report}"

/-- Audit all loaded modules matching one or more module prefixes (submodules included). -/
syntax (name := axiomAuditModulesCmd)
  "#axiom_audit_modules" (ppSpace ident)+ : command

/-- Strict variant of `#axiom_audit_modules`: fails closed if any audited declaration depends on an
    axiom outside `[propext, Quot.sound, Classical.choice]`. -/
syntax (name := axiomAuditModulesStrictCmd)
  "#axiom_audit_modules!" (ppSpace ident)+ : command

/-- Audit exact listed modules (submodules excluded). -/
syntax (name := axiomAuditModuleCmd)
  "#axiom_audit_module" (ppSpace ident)+ : command

/-- Strict variant of `#axiom_audit_module` (submodules excluded). -/
syntax (name := axiomAuditModuleStrictCmd)
  "#axiom_audit_module!" (ppSpace ident)+ : command

@[command_elab axiomAuditModulesCmd]
def elabAxiomAuditModulesCmd : CommandElab := fun stx => do
  match stx with
  | `(command| #axiom_audit_modules $ids:ident*) =>
    runAxiomAudit (ids.map (·.getId)) (includeSubmodules := true) (strict := false)
  | _ => throwUnsupportedSyntax

@[command_elab axiomAuditModulesStrictCmd]
def elabAxiomAuditModulesStrictCmd : CommandElab := fun stx => do
  match stx with
  | `(command| #axiom_audit_modules! $ids:ident*) =>
    runAxiomAudit (ids.map (·.getId)) (includeSubmodules := true) (strict := true)
  | _ => throwUnsupportedSyntax

@[command_elab axiomAuditModuleCmd]
def elabAxiomAuditModuleCmd : CommandElab := fun stx => do
  match stx with
  | `(command| #axiom_audit_module $ids:ident*) =>
    runAxiomAudit (ids.map (·.getId)) (includeSubmodules := false) (strict := false)
  | _ => throwUnsupportedSyntax

@[command_elab axiomAuditModuleStrictCmd]
def elabAxiomAuditModuleStrictCmd : CommandElab := fun stx => do
  match stx with
  | `(command| #axiom_audit_module! $ids:ident*) =>
    runAxiomAudit (ids.map (·.getId)) (includeSubmodules := false) (strict := true)
  | _ => throwUnsupportedSyntax

end ProofLib.Testing.AxiomAudit
