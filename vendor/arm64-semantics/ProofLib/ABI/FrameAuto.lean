/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.ABI
public meta import Lean
public meta import ProofLib.SymExec.Stepper

/-!
# Automated `FrameX16` / `FrameX30` Derivation (`ProofLib.ABI.FrameAuto`)

- **Layer / Role**: Untrusted ABI proof automation (`ProofLib.ABI`, `Role::Proof`, `0` TCB edits).
- **Purpose**: Eliminates hand-written `AbiSpec.FrameX16` and `AbiSpec.FrameX30` boilerplate via:
  1. **`abi_frame_regs`** tactic: introduces any leading universal binders and closes goals of the
     form `AtomSep.AbiSpec.FrameX16 spec` or `AtomSep.AbiSpec.FrameX30 spec` using
     `AtomSep.tryProveFrameReg?`.
  2. **`[private] #derive_abi_frames <specIdent>+`** (or single-spec
     **`[private] #derive_abi_frames <specIdent> as <baseName>`**) command: inspects one or more
     (possibly parametric, implicit/instance-quantified) `AtomSep.AbiSpec` definitions and
     synthesizes two `@[simp]` theorems per spec:
     - `<baseName>_frameX16 : ∀ <params>, (<specIdent> <params>).FrameX16`
     - `<baseName>_frameX30 : ∀ <params>, (<specIdent> <params>).FrameX30`
     marking them `public` unless `private` is specified (or `<specIdent>` itself is `private`).
-/

public meta section

namespace AtomSep.FrameAuto

open Lean Meta Elab Tactic Command

/-! ## 1. `abi_frame_regs` Tactic -/

/-- Peel all leading `∀` and `let` binders of `g` without unfolding `FrameX16` / `FrameX30`. -/
private partial def peelFrameBinders (g : MVarId) : MetaM MVarId := do
  let ty := (← instantiateMVars (← g.getType)).cleanupAnnotations
  if ty.isForall || ty.isLet then
    let (_, g') ← g.intro1
    peelFrameBinders g'
  else
    return g

/-- Extract `(isX16, specExpr)` from a `AtomSep.AbiSpec.FrameX16` / `AtomSep.AbiSpec.FrameX30`
    target type, unfolding only `@[reducible]` wrappers if needed. -/
private def matchFrameTarget? (ty : Expr) : MetaM (Option (Bool × Expr)) := do
  let tyC := (← instantiateMVars ty).cleanupAnnotations
  if tyC.isAppOfArity ``AtomSep.AbiSpec.FrameX16 1 then
    return some (true, tyC.getArg! 0)
  if tyC.isAppOfArity ``AtomSep.AbiSpec.FrameX30 1 then
    return some (false, tyC.getArg! 0)
  let tyW ← withReducible (whnf tyC)
  let tyWC := tyW.cleanupAnnotations
  if tyWC.isAppOfArity ``AtomSep.AbiSpec.FrameX16 1 then
    return some (true, tyWC.getArg! 0)
  if tyWC.isAppOfArity ``AtomSep.AbiSpec.FrameX30 1 then
    return some (false, tyWC.getArg! 0)
  return none

/-- Prove a goal of the form `AtomSep.AbiSpec.FrameX16 spec` or `AtomSep.AbiSpec.FrameX30 spec`
    (optionally preceded by `∀` binders) automatically via `AtomSep.tryProveFrameReg?`. -/
syntax (name := abiFrameRegsTac) "abi_frame_regs" : tactic

@[tactic abiFrameRegsTac]
def evalAbiFrameRegs : Tactic := fun stx => withRef stx do
  let g0 ← getMainGoal
  let g ← peelFrameBinders g0
  g.withContext do
    let ty ← instantiateMVars (← g.getType)
    let some (isX16, specExpr) ← matchFrameTarget? ty
      | throwError
          "abi_frame_regs: expected goal of the form `AtomSep.AbiSpec.FrameX16 spec` or \
           `AtomSep.AbiSpec.FrameX30 spec` (optionally universally quantified), got:\n  {ty}"
    let some prf ← AtomSep.SymExecImpl.tryProveFrameReg? specExpr isX16
      | let predName := if isX16 then "FrameX16" else "FrameX30"
        let regName := if isX16 then "x16" else "x30"
        throwError
          "abi_frame_regs: failed to prove `{predName}` for:\n  {specExpr}\n\
           Ensure `pre` and `post` do not depend on `rb.{regName}` and that any imported \
           `AbiSpec` definitions are marked `@[expose]`."
    let prf ← mkExpectedTypeHint prf ty
    g.assign prf
  replaceMainGoal []

/-! ## 2. `#derive_abi_frames` Command -/

/-- Open all leading `∀` binders of `ty` until reaching `AtomSep.AbiSpec`, preserving every
    binder's name, type, and `BinderInfo`. -/
private partial def withAbiSpecTelescope {α : Type} (declName : Name) (head : Expr) (ty : Expr)
    (k : Array Expr → Expr → MetaM α) (xs : Array Expr := #[]) : MetaM α := do
  let tyC := (← instantiateMVars ty).cleanupAnnotations
  if tyC.isConstOf ``AtomSep.AbiSpec then
    return ← k xs head
  match tyC with
  | .forallE nm dom body bi =>
    withLocalDecl nm bi dom fun x =>
      withAbiSpecTelescope declName (mkApp head x) (body.instantiate1 x) k (xs.push x)
  | _ =>
    let tyW ← withReducible (whnf tyC)
    if tyW != tyC then
      withAbiSpecTelescope declName head tyW k xs
    else
      throwError
        "`#derive_abi_frames`: expected `{declName}` to return `AtomSep.AbiSpec`, got:\n  {tyC}"

/-- Kernel-check and register a derived `@[simp]` frame theorem under the requested visibility. -/
private def registerFrameSimpTheorem (baseFullName : Name) (levelParams : List Name)
    (thmType thmVal : Expr) (exportDecl : Bool) : CoreM Unit := do
  Lean.withExporting (isExporting := exportDecl) do
    MetaM.run' (check thmType)
  Lean.withoutExporting do
    MetaM.run' do
      check thmVal
      unless (← isDefEq (← inferType thmVal) thmType) do
        throwError "`#derive_abi_frames`: internal type mismatch while building `{baseFullName}`"
  let env ← getEnv
  let thmName := if exportDecl then baseFullName else Lean.mkPrivateName env baseFullName
  Lean.withoutExporting do
    addDecl (.thmDecl {
      name := thmName
      levelParams := levelParams
      type := thmType
      value := thmVal
    })
  Lean.withExporting (isExporting := exportDecl) do
    enableRealizationsForConst thmName
    Lean.withDeclNameForAuxNaming thmName do
      MetaM.run' do
        Lean.Meta.addSimpTheorem Lean.Meta.simpExtension thmName
          (post := true) (inv := false) (attrKind := .global) (prio := eval_prio default)

/-- Synthesize and register `@[simp]` `<base>_frameX16` and `<base>_frameX30` theorems for
    `declName`. -/
private def deriveAbiFrames (declName : Name) (baseShort? : Option Name) (isPrivate : Bool) :
    CommandElabM Unit := do
  let cinfo? ← liftCoreM do
    Lean.withoutExporting do
      return (← getEnv).find? declName
  let some cinfo := cinfo?
    | throwError "`#derive_abi_frames`: unknown constant `{declName}`"
  let levelParams := cinfo.levelParams
  let headExpr := mkConst declName (levelParams.map Level.param)
  let (ty16, val16, ty30, val30) ← liftCoreM do
    Lean.withoutExporting do
      MetaM.run' do
        withAbiSpecTelescope declName headExpr cinfo.type fun xs specApp => do
          let some prf16 ← AtomSep.SymExecImpl.tryProveFrameReg? specApp true
            | throwError
                "`#derive_abi_frames`: failed to prove `FrameX16` for `{declName}`:\n  {specApp}\n\
                 Ensure `pre` and `post` do not depend on `rb.x16` and that any imported \
                 `AbiSpec` definitions are marked `@[expose]`."
          let some prf30 ← AtomSep.SymExecImpl.tryProveFrameReg? specApp false
            | throwError
                "`#derive_abi_frames`: failed to prove `FrameX30` for `{declName}`:\n  {specApp}\n\
                 Ensure `pre` and `post` do not depend on `rb.x30` and that any imported \
                 `AbiSpec` definitions are marked `@[expose]`."
          let goal16 := mkApp (mkConst ``AtomSep.AbiSpec.FrameX16) specApp
          let goal30 := mkApp (mkConst ``AtomSep.AbiSpec.FrameX30) specApp
          let prf16 ← mkExpectedTypeHint prf16 goal16
          let prf30 ← mkExpectedTypeHint prf30 goal30
          let ty16 ← mkForallFVars xs goal16
          let val16 ← mkLambdaFVars xs prf16
          let ty30 ← mkForallFVars xs goal30
          let val30 ← mkLambdaFVars xs prf30
          return (ty16, val16, ty30, val30)
  let curNs ← getCurrNamespace
  let userDeclName := (Lean.privateToUserName? declName).getD declName
  let baseShort := baseShort?.getD (Name.mkSimple userDeclName.getString!)
  let baseFull := curNs ++ baseShort
  let exportDecl := !isPrivate && !Lean.isPrivateName declName
  liftCoreM do
    registerFrameSimpTheorem (baseFull.appendAfter "_frameX16") levelParams ty16 val16 exportDecl
    registerFrameSimpTheorem (baseFull.appendAfter "_frameX30") levelParams ty30 val30 exportDecl

/-- `[private] #derive_abi_frames <specIdent> as <baseName>` derives and registers two `@[simp]`
    theorems `<baseName>_frameX16` and `<baseName>_frameX30` for `<specIdent>`. -/
syntax (name := deriveAbiFramesAsCmd)
  ("private" ppSpace)? "#derive_abi_frames" ppSpace ident ppSpace &"as" ppSpace ident : command

/-- `[private] #derive_abi_frames <specIdent>+` derives and registers two `@[simp]`
    theorems `<specName>_frameX16` and `<specName>_frameX30` proving `AtomSep.AbiSpec.FrameX16` and
    `AtomSep.AbiSpec.FrameX30` for each `<specIdent>` (preserving arbitrary explicit, implicit, and
    typeclass parameters).

    Emitted theorems are `public` unless `private` is specified or `<specIdent>` itself is
    `private`. -/
syntax (name := deriveAbiFramesCmd)
  ("private" ppSpace)? "#derive_abi_frames" (ppSpace colGt ident)+ : command

@[command_elab deriveAbiFramesAsCmd]
def elabDeriveAbiFramesAsCmd : CommandElab := fun stx => do
  let isPriv := !stx[0].isNone
  let specId : Ident := ⟨stx[2]⟩
  let asId : Ident := ⟨stx[4]⟩
  let declName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo specId)
  deriveAbiFrames declName (some asId.getId) isPriv

@[command_elab deriveAbiFramesCmd]
def elabDeriveAbiFramesCmd : CommandElab := fun stx => do
  let isPriv := !stx[0].isNone
  for arg in stx[2].getArgs do
    let specId : Ident := ⟨arg⟩
    let declName ← liftCoreM (realizeGlobalConstNoOverloadWithInfo specId)
    deriveAbiFrames declName none isPriv

end AtomSep.FrameAuto

end
