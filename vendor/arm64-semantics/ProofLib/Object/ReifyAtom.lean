/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Object.Types
public meta import Lean

/-!
# Compile-Time Object-Atom Reification (`ProofLib.Object.ReifyAtom`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib.Object`, meta elaborator).
- **Purpose & Key Exports**:
  - `AtomSep.ObjLink.unfoldAtomIds`: recursively replaces constant references whose names end with
    `"AtomId"` or contain `"_includeBytes"` by their definition bodies in a given `Environment`.
  - `reify_gen_atom% "<Full.Decl.Name>"`: term elaborator that copies the definition body of a
    `meta import`ed generated `CodeAtom` or `ObjDataAtom` (unfolding any `*AtomId` and
    `*_includeBytes*` helper constants) without `public import`ing the generated atom table,
    preserving `rfl`-equality at downstream linking sites while keeping the `.olean` import cone
    small.
-/

set_option autoImplicit false

public meta section

namespace AtomSep.ObjLink

open Lean Elab Term

/-- Parse a dot-separated fully qualified Lean declaration name (e.g. `"Alpha.fooAtom"`). -/
private def parseDotName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str Name.anonymous

/-- Recursively replace constant references in `e` whose names end with `"AtomId"` or contain
    `"_includeBytes"` by their universe-instantiated definition bodies in `env`, up to `fuel`
    unfolding steps. -/
private def unfoldAtomIdsAux : Nat → Environment → Expr → Expr
  | 0, _, e => e
  | fuel + 1, env, e =>
    e.replace fun sub =>
      match sub with
      | .const nm lvls =>
        let s := nm.toString
        if s.endsWith "AtomId" || (s.splitOn "_includeBytes").length > 1 then
          match env.find? nm with
          | some (.defnInfo info) =>
            some (unfoldAtomIdsAux fuel env (info.value.instantiateLevelParams info.levelParams lvls))
          | _ => none
        else
          none
      | _ => none

/-- Recursively replace every constant reference in `e` whose name ends with `"AtomId"` or
    contains `"_includeBytes"` by its definition body in `env` (bounded by `fuel`, default `64`),
    leaving all other subexpressions unchanged. -/
def unfoldAtomIds (env : Environment) (e : Expr) (fuel : Nat := 64) : Expr :=
  unfoldAtomIdsAux fuel env e

/-- Reify a `meta import`ed `CodeAtom` or `ObjDataAtom` definition by its fully qualified name,
    inlining any `*AtomId` and `*_includeBytes*` helper constants so the resulting `@[expose] def`
    is self-contained and definitionally (`rfl`) equal to the original generated constant.
    Registered at `(priority := low)` so downstream modules with legacy
    `local elab "reify_gen_atom% "` declarations continue to elaborate without ambiguity. -/
elab (priority := low) "reify_gen_atom% " s:str : term => do
  let env := (← getEnv).setExporting false
  let nm := parseDotName s.getString
  match env.find? nm with
  | none =>
    throwError "reify_gen_atom%: declaration '{nm}' not found in environment \
      (ensure its module is imported via `meta import`)"
  | some (.defnInfo info) =>
    return unfoldAtomIds env info.value
  | some _ =>
    throwError "reify_gen_atom%: declaration '{nm}' is not a definition"

end AtomSep.ObjLink

end
