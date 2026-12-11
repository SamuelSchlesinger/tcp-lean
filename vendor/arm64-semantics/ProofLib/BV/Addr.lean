/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean

/-!
# Context-Pruned BitVec Address-Offset & Linear Arithmetic Tactic (`ProofLib.BV.Addr`)

- **Layer / Role**: Untrusted bitvector proof automation (`ProofLibBV`, zero extra axioms;
  strictly `[propext, Classical.choice, Quot.sound]`).
- **Purpose**: Exports `bv_addr` (and alias `bv_omega_goal`), with optional explicit hypothesis
  selection `bv_addr [h1, h2, ...]`:
  1. **Stage 0 (Reflective affine `BitVec w` normalizer)**: Proves `BitVec w` affine offset
     identities (`p + c1 + c2 = p + c3`, `p - c1 + c2 = p - c3`, `p + c - p = c`, etc.) directly
     in `< 1 ms` without reading local hypotheses or invoking `omega`.
  2. **Stage 1 (Zero-`Prop`-hyp `bv_omega`)**: Clears all `Prop` hypotheses and runs `bv_omega`
     on hypothesis-free BitVec/Nat identities (e.g. `p + BitVec.ofNat 64 k + 8#64 = p + BitVec.ofNat 64 (k + 8)`).
  3. **Stage 2 (Strict subset-FVar pruning)**: Keeps only compact arithmetic/BitVec `Prop`
     hypotheses whose free variables are a **subset** of the goal's free variables (`fvars(h) ⊆ fvars(goal)`),
     dropping unrelated `BitVec 64` register equalities (`x_i = base + off_i`) even when they share
     `base` with the goal, while retaining bounds and alignment hypotheses on `base`.
  4. **Stage 3 (Directed definition-equality expansion)**: Follows `v = rhs` equalities only for
     variables `v` already active in the goal cone, pulling in transitive alias chains without
     pulling in sibling register equalities.
  5. **Stage 4 (Bounded transitive FVar-intersection fallback)**: Pulls in compact arithmetic
     hypotheses intersecting the active cone (preferring `Nat`/`Int` inequalities before `BitVec`
     equalities) and runs `bv_omega`.
-/

set_option autoImplicit false

public section

namespace AtomSep.BV

/-! ## 1. Reflective Affine `BitVec w` Equality Checker (`AffExpr`) -/

/-- Affine expression tree over `BitVec w` variables, constants, `+`, `-`, and unary `-`. -/
inductive AffExpr (w : Nat) where
  | var (idx : Nat)
  | const (c : BitVec w)
  | add (a b : AffExpr w)
  | sub (a b : AffExpr w)
  | neg (a : AffExpr w)
  deriving DecidableEq, Repr

/-- Evaluate an `AffExpr w` under variable environment `env`. -/
@[expose] def AffExpr.eval {w : Nat} (env : Nat → BitVec w) : AffExpr w → BitVec w
  | .var i => env i
  | .const c => c
  | .add a b => a.eval env + b.eval env
  | .sub a b => a.eval env - b.eval env
  | .neg a => -a.eval env

/-- Sorted sparse linear combination `(varIdx, coeff)` with zero coefficients omitted. -/
@[expose] def AffExpr.addTerm {w : Nat} (idx : Nat) (coeff : BitVec w) :
    List (Nat × BitVec w) → List (Nat × BitVec w)
  | [] => if coeff == 0#w then [] else [(idx, coeff)]
  | (j, c) :: rest =>
    if idx < j then
      if coeff == 0#w then (j, c) :: rest else (idx, coeff) :: (j, c) :: rest
    else if idx == j then
      let c' := coeff + c
      if c' == 0#w then rest else (j, c') :: rest
    else
      (j, c) :: addTerm idx coeff rest

/-- Evaluate a sparse linear combination under `env`. -/
@[expose] def AffExpr.evalTerms {w : Nat} (env : Nat → BitVec w) :
    List (Nat × BitVec w) → BitVec w
  | [] => 0#w
  | (i, c) :: rest => c * env i + evalTerms env rest

/-- Accumulate `sign * e` into `(terms, constAcc)`. -/
@[expose] def AffExpr.normAux {w : Nat} (sign : BitVec w) :
    AffExpr w → List (Nat × BitVec w) × BitVec w → List (Nat × BitVec w) × BitVec w
  | .var i, (ts, c) => (addTerm i sign ts, c)
  | .const k, (ts, c) => (ts, c + sign * k)
  | .add a b, acc => normAux sign b (normAux sign a acc)
  | .sub a b, acc => normAux (-sign) b (normAux sign a acc)
  | .neg a, acc => normAux (-sign) a acc

/-- Canonical normal form of an `AffExpr w`: `(sortedNonZeroTerms, constOffset)`. -/
@[expose] def AffExpr.norm {w : Nat} (e : AffExpr w) : List (Nat × BitVec w) × BitVec w :=
  normAux (BitVec.ofNat w 1) e ([], 0#w)

private theorem AffExpr.evalTerms_addTerm {w : Nat} (env : Nat → BitVec w)
    (idx : Nat) (coeff : BitVec w) (ts : List (Nat × BitVec w)) :
    AffExpr.evalTerms env (AffExpr.addTerm idx coeff ts) =
      coeff * env idx + AffExpr.evalTerms env ts := by
  induction ts with
  | nil =>
    unfold addTerm
    by_cases h0 : coeff == 0#w
    · simp only [h0, ↓reduceIte, evalTerms, BitVec.add_zero]
      have hc : coeff = 0#w := eq_of_beq h0
      rw [hc, BitVec.zero_mul]
    · simp [h0, evalTerms]
  | cons hd tl ih =>
    rcases hd with ⟨j, c⟩
    unfold addTerm
    split
    · by_cases h0 : coeff == 0#w
      · simp only [h0, ↓reduceIte]
        have hc : coeff = 0#w := eq_of_beq h0
        rw [hc, BitVec.zero_mul, BitVec.zero_add]
      · simp [h0, evalTerms]
    · split
      · rename_i _ heq
        have hij : idx = j := eq_of_beq heq
        subst hij
        by_cases h0 : coeff + c == 0#w
        · simp only [h0, ↓reduceIte, evalTerms]
          have hsum : coeff + c = 0#w := eq_of_beq h0
          rw [← BitVec.add_assoc, ← BitVec.add_mul, hsum, BitVec.zero_mul, BitVec.zero_add]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte, evalTerms]
          rw [BitVec.add_mul, BitVec.add_assoc]
      · simp only [evalTerms, ih]
        rw [← BitVec.add_assoc, BitVec.add_comm (c * env j) (coeff * env idx), BitVec.add_assoc]

private theorem AffExpr.eval_normAux {w : Nat} (env : Nat → BitVec w)
    (sign : BitVec w) (e : AffExpr w) (acc : List (Nat × BitVec w) × BitVec w) :
    let r := AffExpr.normAux sign e acc
    AffExpr.evalTerms env r.1 + r.2 =
      AffExpr.evalTerms env acc.1 + acc.2 + sign * e.eval env := by
  induction e generalizing sign acc with
  | var i =>
    rcases acc with ⟨ts, c⟩
    simp only [normAux, eval, evalTerms_addTerm]
    rw [BitVec.add_comm (sign * env i) (evalTerms env ts), BitVec.add_assoc,
        BitVec.add_comm (sign * env i) c, ← BitVec.add_assoc]
  | const k =>
    rcases acc with ⟨ts, c⟩
    simp only [normAux, eval, BitVec.add_assoc]
  | add a b iha ihb =>
    simp only [normAux, eval, ihb, iha, BitVec.mul_add, BitVec.add_assoc]
  | sub a b iha ihb =>
    simp only [normAux, eval, ihb, iha, BitVec.sub_eq_add_neg, BitVec.mul_add,
      BitVec.neg_mul, BitVec.mul_neg, BitVec.add_assoc]
  | neg a iha =>
    simp only [normAux, eval, iha, BitVec.neg_mul, BitVec.mul_neg]

private theorem AffExpr.eval_norm {w : Nat} (env : Nat → BitVec w) (e : AffExpr w) :
    let r := e.norm
    AffExpr.evalTerms env r.1 + r.2 = e.eval env := by
  dsimp only [norm]
  rw [eval_normAux]
  simp only [evalTerms, BitVec.add_zero, BitVec.zero_add]
  exact BitVec.one_mul (e.eval env)

/-- Soundness theorem for reflective affine `BitVec w` equality checking. -/
public theorem AffExpr.eq_of_norm_eq {w : Nat} (env : Nat → BitVec w) (a b : AffExpr w)
    (h : a.norm = b.norm) : a.eval env = b.eval env := by
  rw [← a.eval_norm env, ← b.eval_norm env, h]

end AtomSep.BV

end

/-! ## 2. Context-Pruned `bv_addr` / `bv_omega_goal` Tactic Implementation -/

public meta section

namespace AtomSep.BV.Addr

open Lean Meta Elab Tactic

/-! ### 2.1 Stage 0: Reflective Affine `BitVec w` Reification -/

private structure VarTable where
  vars : Array Expr := #[]

private def VarTable.intern (st : IO.Ref VarTable) (e : Expr) : MetaM Nat := do
  let tbl ← st.get
  for i in [:tbl.vars.size] do
    if tbl.vars[i]! == e then
      return i
  let idx := tbl.vars.size
  st.set { vars := tbl.vars.push e }
  return idx

private def getNatLit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if let .lit (.natVal n) := c then some n
  else if c.isConstOf ``Nat.zero then some 0
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    if (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
      match (c.getArg! 1).cleanupAnnotations with
      | .lit (.natVal n) => some n
      | _ => none
    else none
  else none

private def getConcreteBvLit? (wBits : Nat) (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match getNatLit? (c.getArg! 0), getNatLit? (c.getArg! 1) with
    | some w, some n => if w == wBits then some (n % (1 <<< wBits)) else none
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 && getNatLit? (ty.getArg! 0) == some wBits then
      match getNatLit? (c.getArg! 1) with
      | some n => some (n % (1 <<< wBits))
      | none => none
    else none
  else none

private def matchBvAdd? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``BitVec.add 3 then some (c.getArg! 1, c.getArg! 2)
  else none

private def matchBvSub? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HSub.hSub 6 then some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``BitVec.sub 3 then some (c.getArg! 1, c.getArg! 2)
  else none

private def matchBvNeg? (e : Expr) : Option Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``Neg.neg 3 then some (c.getArg! 2)
  else if c.isAppOfArity ``BitVec.neg 2 then some (c.getArg! 1)
  else none

private inductive MetaAff (w : Nat) where
  | var (idx : Nat)
  | const (c : BitVec w)
  | add (a b : MetaAff w)
  | sub (a b : MetaAff w)
  | neg (a : MetaAff w)

private def metaAddTerm {w : Nat} (idx : Nat) (coeff : BitVec w) :
    List (Nat × BitVec w) → List (Nat × BitVec w)
  | [] => if coeff == 0#w then [] else [(idx, coeff)]
  | (j, c) :: rest =>
    if idx < j then
      if coeff == 0#w then (j, c) :: rest else (idx, coeff) :: (j, c) :: rest
    else if idx == j then
      let c' := coeff + c
      if c' == 0#w then rest else (j, c') :: rest
    else
      (j, c) :: metaAddTerm idx coeff rest

private def metaNormAux {w : Nat} (sign : BitVec w) :
    MetaAff w → List (Nat × BitVec w) × BitVec w → List (Nat × BitVec w) × BitVec w
  | .var i, (ts, c) => (metaAddTerm i sign ts, c)
  | .const k, (ts, c) => (ts, c + sign * k)
  | .add a b, acc => metaNormAux sign b (metaNormAux sign a acc)
  | .sub a b, acc => metaNormAux (-sign) b (metaNormAux sign a acc)
  | .neg a, acc => metaNormAux (-sign) a acc

private def MetaAff.norm {w : Nat} (e : MetaAff w) : List (Nat × BitVec w) × BitVec w :=
  metaNormAux (BitVec.ofNat w 1) e ([], 0#w)

private partial def reifyAff (wBits : Nat) (st : IO.Ref VarTable) (e : Expr) :
    MetaM (MetaAff wBits) := do
  let c := e.cleanupAnnotations
  if let some n := getConcreteBvLit? wBits c then
    return .const (BitVec.ofNat wBits n)
  if let some (a, b) := matchBvAdd? c then
    return .add (← reifyAff wBits st a) (← reifyAff wBits st b)
  if let some (a, b) := matchBvSub? c then
    return .sub (← reifyAff wBits st a) (← reifyAff wBits st b)
  if let some a := matchBvNeg? c then
    return .neg (← reifyAff wBits st a)
  if c.isFVar then
    if let some val ← c.fvarId!.getValue? then
      let vc := val.cleanupAnnotations
      if (getConcreteBvLit? wBits vc).isSome || (matchBvAdd? vc).isSome ||
         (matchBvSub? vc).isSome || (matchBvNeg? vc).isSome then
        return ← reifyAff wBits st vc
  let idx ← VarTable.intern st c
  return .var idx

private def affExprToExpr {wBits : Nat} (wLit : Expr) : MetaAff wBits → Expr
  | .var i => mkApp2 (mkConst ``AffExpr.var) wLit (mkNatLit i)
  | .const c =>
    mkApp2 (mkConst ``AffExpr.const) wLit
      (mkApp2 (mkConst ``BitVec.ofNat) wLit (mkNatLit c.toNat))
  | .add a b => mkApp3 (mkConst ``AffExpr.add) wLit (affExprToExpr wLit a) (affExprToExpr wLit b)
  | .sub a b => mkApp3 (mkConst ``AffExpr.sub) wLit (affExprToExpr wLit a) (affExprToExpr wLit b)
  | .neg a => mkApp2 (mkConst ``AffExpr.neg) wLit (affExprToExpr wLit a)

/-- Fast-path Stage 0: prove `lhs = rhs` on `BitVec w` (concrete `w`) via `AffExpr.eq_of_norm_eq`
    when both sides normalize to the exact same affine combination (`< 1 ms`, zero `LCtx` scan). -/
def tryCloseBvAffineEq? (mvarId : MVarId) : MetaM Bool := do
  mvarId.withContext do
    let tgt := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Eq 3 do return false
    let eqTy := (tgt.getArg! 0).cleanupAnnotations
    unless eqTy.isAppOfArity ``BitVec 1 do return false
    let wExpr := (eqTy.getArg! 0).cleanupAnnotations
    let some wBits ← getNatValue? wExpr | return false
    if wBits == 0 || wBits > 256 then return false
    let lhs := tgt.getArg! 1
    let rhs := tgt.getArg! 2
    let st ← IO.mkRef ({} : VarTable)
    let a ← reifyAff wBits st lhs
    let b ← reifyAff wBits st rhs
    if a.norm != b.norm then
      return false
    let tbl ← st.get
    let wLit := mkNatLit wBits
    let bvTy := mkApp (mkConst ``BitVec) wLit
    let zeroBv := mkApp2 (mkConst ``BitVec.ofNat) wLit (mkNatLit 0)
    let listExpr ← mkListLit bvTy tbl.vars.toList
    let envLam ← withLocalDeclD `_i (mkConst ``Nat) fun i => do
      let body ← mkAppM ``List.getD #[listExpr, i, zeroBv]
      mkLambdaFVars #[i] body
    let aE := affExprToExpr wLit a
    let bE := affExprToExpr wLit b
    let normTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero])
      (mkApp (mkConst ``List [Level.zero])
        (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) bvTy))
      bvTy
    let normA := mkApp2 (mkConst ``AffExpr.norm) wLit aE
    let normB := mkApp2 (mkConst ``AffExpr.norm) wLit bE
    let hNorm ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) normTy normA)
      (← mkEq normA normB)
    let prfRaw := mkApp5 (mkConst ``AffExpr.eq_of_norm_eq) wLit envLam aE bE hNorm
    let prf ← mkExpectedTypeHint prfRaw tgt
    if ← isDefEq (← inferType prfRaw) tgt then
      mvarId.assign prf
      return true
    return false

/-! ### 2.2 Context-Pruning Helpers -/

private partial def exprSizeBounded (e : Expr) (limit : Nat) : Nat :=
  let rec go (cur : Expr) (acc : Nat) : Nat :=
    if acc > limit then acc
    else
      match cur with
      | .app f a => go a (go f (acc + 1))
      | .lam _ d b _ => go b (go d (acc + 1))
      | .forallE _ d b _ => go b (go d (acc + 1))
      | .letE _ t v b _ => go b (go v (go t (acc + 1)))
      | .mdata _ inner => go inner acc
      | .proj _ _ inner => go inner (acc + 1)
      | _ => acc + 1
  go e 0

/-- True if `ty` contains spatial/program-logic constants that are never needed by
    `BitVec`/`Nat`/`Int` reasoning in `bv_addr` or `bv_solve`. -/
def hasSpatialDisqualifyingConst (ty : Expr) : Bool :=
  (ty.find? fun sub =>
    match sub.constName? with
    | some nm =>
      nm.toString.startsWith "AtomSep.SepProp" ||
      nm.toString.startsWith "AtomSep.Reaches" ||
      nm.toString.startsWith "AtomSep.ExecAt" ||
      nm.toString.startsWith "AtomSep.StackBelow" ||
      nm.toString.startsWith "AtomSep.CalleeSavedPreserved" ||
      nm.toString.startsWith "AtomSep.AbiSpec" ||
      nm.toString.startsWith "AtomSep.AbiCallOk" ||
      nm.toString.startsWith "AtomSep.MachineRegs.mk" ||
      nm.toString.startsWith "AtomSep.MachineRegs.read" ||
      nm.toString.startsWith "AtomSep.MachineRegs.write" ||
      nm.toString.startsWith "AtomSep.MachineRegs.set" ||
      nm.toString.startsWith "AtomSep.MachineRegs.orFpsr" ||
      nm.toString.startsWith "AtomSep.MachineRegs.simd" ||
      nm.toString.startsWith "AtomSep.SimdRegs.mk" ||
      nm.toString.startsWith "AtomSep.SimdRegs.read" ||
      nm.toString.startsWith "AtomSep.SimdRegs.write" ||
      nm.toString.startsWith "AtomSep.ObjLink.CodeAtom" ||
      nm.toString.startsWith "AtomSep.ObjLink.ObjDataAtom" ||
      nm.toString.startsWith "AtomSep.ObjLink.RODataAtom" ||
      nm.toString.startsWith "AtomSep.ObjLink.RWDataAtom" ||
      nm.toString.startsWith "AtomSep.ObjLink.BssDataAtom" ||
      nm.toString.startsWith "AtomSep.ObjLink.LinkPlacement.veneerAt" ||
      nm.toString.startsWith "AtomSep.ObjLink.LinkPlacement.reloc" ||
      nm.toString.startsWith "AtomSep.ptsTo" ||
      nm.toString.startsWith "Arm64.Obj" ||
      nm.toString.startsWith "Arm64.Process"
    | none => false).isSome

/-- True if `ty` contains non-arithmetic spatial/program-logic/list constants that should never be
    fed into `bv_omega`. -/
private def hasDisqualifyingConst (ty : Expr) : Bool :=
  hasSpatialDisqualifyingConst ty ||
  (ty.find? fun sub =>
    match sub.constName? with
    | some nm =>
      nm == ``List || nm == ``Array || nm == ``String || nm == ``ByteArray
    | none => false).isSome

/-- True if `ty` is a compact arithmetic/BitVec/equality proposition suitable for `bv_omega`. -/
private def isCompactArithProp (ty : Expr) : MetaM Bool := do
  if ty.hasExprMVar then return false
  if !(← isProp ty) then return false
  if ty.isConstOf ``True then return false
  if exprSizeBounded ty 600 > 600 then return false
  if hasDisqualifyingConst ty then return false
  return true

/-- Collect all `FVarId`s in `roots`, transitively closing over the types and `let`-values of
    collected declarations. -/
def collectClosedFVars (lctx : LocalContext) (roots : Array Expr) : MetaM FVarIdSet := do
  let mut visited : FVarIdSet := {}
  let mut queue : Array FVarId := #[]
  for r in roots do
    let fvs := (Lean.collectFVars {} (← instantiateMVars r)).fvarIds
    for fv in fvs do
      if !visited.contains fv then
        visited := visited.insert fv
        queue := queue.push fv
  let mut idx := 0
  while idx < queue.size do
    let fv := queue[idx]!
    idx := idx + 1
    if let some decl := lctx.find? fv then
      let tyFvs := (Lean.collectFVars {} (← instantiateMVars decl.type)).fvarIds
      for fv' in tyFvs do
        if !visited.contains fv' then
          visited := visited.insert fv'
          queue := queue.push fv'
      if let some val := decl.value? then
        let valFvs := (Lean.collectFVars {} (← instantiateMVars val)).fvarIds
        for fv' in valFvs do
          if !visited.contains fv' then
            visited := visited.insert fv'
            queue := queue.push fv'
  return visited

/-- Collect direct `FVarId`s occurring in `e`. -/
def directFVars (e : Expr) : MetaM (Array FVarId) := do
  return (Lean.collectFVars {} (← instantiateMVars e)).fvarIds

/-- Clear all `Prop` local hypotheses not in `keepProps` and all unreferenced non-`Prop` local
    declarations not depended upon by the target or `keepProps`. -/
def pruneGoalContext (mvarId : MVarId) (keepProps : FVarIdSet) : MetaM MVarId := do
  mvarId.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvarId.getType)
    let mut roots : Array Expr := #[tgt]
    for decl in lctx do
      if keepProps.contains decl.fvarId then
        roots := roots.push (← instantiateMVars decl.type)
    let keepData ← collectClosedFVars lctx roots
    let mut toClear : Array FVarId := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      if keepProps.contains decl.fvarId || keepData.contains decl.fvarId then continue
      toClear := toClear.push decl.fvarId
    if toClear.isEmpty then
      return mvarId
    -- Clear newest declarations first so dependent hypotheses clear cleanly.
    mvarId.tryClearMany toClear.reverse

/-- Run `tac` with a dedicated heartbeat cap, restoring state on failure or local cap hit. -/
private def tryCapped (maxHB : Nat) (tac : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let msgs ← Core.getMessageLog
  let prevErrCount : Nat :=
    msgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then return false
  let ok ←
    MonadRuntimeException.tryCatchRuntimeEx
      (do
        withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
          withTheReader Core.Context
            (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
            try
              withoutRecover tac
              let curMsgs ← Core.getMessageLog
              let curErrCount : Nat :=
                curMsgs.toList.foldl (fun acc m => if m.severity == .error then acc + 1 else acc) 0
              if curErrCount > prevErrCount then
                return false
              return (← getGoals).isEmpty
            catch _ =>
              return false)
      (fun ex => do
        restoreState s
        Core.setMessageLog msgs
        if ex.isInterrupt then throw ex
        if ex.isMaxHeartbeat && !cappedLocally then throw ex
        return false)
  if ok then
    return true
  else
    restoreState s
    Core.setMessageLog msgs
    return false

/-- Run `bv_omega` on the current (already-pruned) main goal. -/
private def closePrunedWithBvOmega : TacticM Unit := do
  evalTactic (← `(tactic| bv_omega))

/-- True when `ty` is an equality `v = rhs` or `lhs = v` (for `BitVec`/`Nat`/`Int`) where
    `v` is an `FVarId` in `active`. Returns the fvars on the other side. -/
private def matchDirectedDefEq? (ty : Expr) (active : FVarIdSet) : MetaM (Option (Array FVarId)) := do
  let c := ty.cleanupAnnotations
  unless c.isAppOfArity ``Eq 3 do return none
  let lhs := (c.getArg! 1).cleanupAnnotations
  let rhs := (c.getArg! 2).cleanupAnnotations
  if lhs.isFVar && active.contains lhs.fvarId! then
    return some (← directFVars rhs)
  if rhs.isFVar && active.contains rhs.fvarId! && !lhs.isFVar then
    return some (← directFVars lhs)
  return none

/-- True if `ty` is a `BitVec` equality `a = b` (used in Stage 4a to prefer `Nat`/`Int` bounds
    before pulling in unrelated `BitVec` register equalities). -/
private def isBitVecEqProp (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  c.isAppOfArity ``Eq 3 && (c.getArg! 0).cleanupAnnotations.isAppOfArity ``BitVec 1

/-- Prune `mvarId`'s local context to only the `FVar`s reachable from the goal and relevant compact
    non-spatial `Prop` hypotheses (prioritizing exact goal-variable bounds, directed definition
    equalities, non-`BitVec`-equality arithmetic bounds, and bounded transitive FVar intersections).
    Returns `(prunedMVar, didDropProp)` where `didDropProp` indicates whether at least one `Prop`
    hypothesis was pruned away. -/
def pruneRelevantBvContext (mvarId : MVarId) (maxHyps : Nat := 32) (maxHops : Nat := 4) :
    MetaM (MVarId × Bool) := do
  let (keep, didDropProp) ← mvarId.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvarId.getType)
    let goalFVars ← collectClosedFVars lctx #[tgt]
    let mut totalProps : Nat := 0
    let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ← isProp ty then
        totalProps := totalProps + 1
        if !ty.hasExprMVar && !ty.isConstOf ``True &&
            exprSizeBounded ty 800 ≤ 800 && !hasSpatialDisqualifyingConst ty then
          let fvs ← directFVars ty
          cands := cands.push (decl.fvarId, ty, fvs)

    let mut keep : FVarIdSet := {}
    let mut active := goalFVars

    -- Wave 1: Direct goal-cone subset props (including ground props with 0 FVars).
    for (fv, _, fvs) in cands do
      if keep.size < maxHyps && fvs.all (goalFVars.contains ·) then
        keep := keep.insert fv

    -- Wave 2: Directed definition-equality expansion (`v = rhs` / `lhs = v`, ≤ `maxHops` hops).
    for _ in [:maxHops] do
      let mut added := false
      for (_, ty, _) in cands do
        if let some rhsFvs ← matchDirectedDefEq? ty active then
          for fv in rhsFvs do
            if !active.contains fv then
              active := active.insert fv
              added := true
              if let some decl := lctx.find? fv then
                for fv2 in (← directFVars decl.type) do
                  active := active.insert fv2
      if !added then break
    for (fv, _, fvs) in cands do
      if keep.size < maxHyps && !keep.contains fv && !fvs.isEmpty && fvs.all (active.contains ·) then
        keep := keep.insert fv

    -- Wave 3a: Transitive FVar-intersection prioritizing non-`BitVec`-equality props.
    for _ in [:maxHops] do
      let mut changed := false
      for (fv, ty, fvs) in cands do
        if keep.size < maxHyps && !keep.contains fv && !isBitVecEqProp ty &&
            fvs.any (active.contains ·) then
          keep := keep.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed || keep.size >= maxHyps then break

    -- Wave 3b: Transitive FVar-intersection over all remaining compact non-spatial props.
    for _ in [:maxHops] do
      let mut changed := false
      for (fv, _, fvs) in cands do
        if keep.size < maxHyps && !keep.contains fv && fvs.any (active.contains ·) then
          keep := keep.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed || keep.size >= maxHyps then break

    return (keep, decide (keep.size < totalProps))
  let mvarPruned ← pruneGoalContext mvarId keep
  return (mvarPruned, didDropProp)

/-- Core context-pruned `bv_addr` / `bv_omega_goal` tactic. -/
def bvAddrCore (explicitTerms? : Option (Array (TSyntax `term)) := none) : TacticM Unit := do
  -- Explicit hypothesis mode: `bv_addr [h1, h2, ...]`
  if let some terms := explicitTerms? then
    let mut mvar ← getMainGoal
    let mut keepProps : FVarIdSet := {}
    for stx in terms do
      let kept? ← mvar.withContext do
        match stx with
        | `($id:ident) =>
          match (← getLCtx).findFromUserName? id.getId with
          | some decl => return some decl.fvarId
          | none => return none
        | _ => return none
      match kept? with
      | some fv => keepProps := keepProps.insert fv
      | none =>
        let (e, ty) ← mvar.withContext do
          let e ← elabTerm stx none
          let ty ← inferType e
          return (e, ty)
        let (fv, mvar') ← (← mvar.assert (← mkFreshBinderNameForTactic `haddr) ty e).intro1P
        mvar := mvar'
        keepProps := keepProps.insert fv
    let mvarPruned ← pruneGoalContext mvar keepProps
    replaceMainGoal [mvarPruned]
    if ← tryCapped 10000 (do
        let g ← getMainGoal
        if ← tryCloseBvAffineEq? g then setGoals [] else throwError "not affine") then
      return
    closePrunedWithBvOmega
    return

  -- Automatic context-pruned mode: `bv_addr` / `bv_omega_goal`
  evalTactic (← `(tactic| intros))
  if (← getGoals).isEmpty then return

  -- Stage 0: Zero-`LCtx` reflective affine `BitVec w` normalizer (`< 1 ms`)
  if ← tryCapped 10000 (do
      let g ← getMainGoal
      if ← tryCloseBvAffineEq? g then
        setGoals []
      else
        let tgt ← g.withContext do instantiateMVars (← g.getType)
        if tgt.cleanupAnnotations.isAppOfArity ``Eq 3 then
          evalTactic (← `(tactic| rfl))
        else
          throwError "not eq") then
    return

  -- Stage 1: Zero-`Prop`-hyp `bv_omega` (`< 2 ms`, completely immune to crowded contexts)
  if ← tryCapped 20000 (do
      let g ← getMainGoal
      let g0 ← pruneGoalContext g {}
      replaceMainGoal [g0]
      closePrunedWithBvOmega) then
    return

  -- Precompute goal fvar cone and compact arithmetic `Prop` hypotheses once.
  let (goalFVars, candHyps) ← (← getMainGoal).withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← (← getMainGoal).getType)
    let gFvs ← collectClosedFVars lctx #[tgt]
    let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ← isCompactArithProp ty then
        let fvs ← directFVars ty
        cands := cands.push (decl.fvarId, ty, fvs)
    return (gFvs, cands)

  -- Stage 2: Strict subset-FVar pruning (`fvars(h) ⊆ goalFVars`, non-empty intersection).
  -- Keeps bounds/alignment on goal pointers while dropping all `x_i = p + off_i` register eqs.
  let stage2Keep : FVarIdSet := Id.run do
    let mut s : FVarIdSet := {}
    for (fv, _, fvs) in candHyps do
      if !fvs.isEmpty && fvs.all (goalFVars.contains ·) then
        s := s.insert fv
    return s
  if !stage2Keep.isEmpty then
    if ← tryCapped 40000 (do
        let g ← getMainGoal
        let g2 ← pruneGoalContext g stage2Keep
        replaceMainGoal [g2]
        closePrunedWithBvOmega) then
      return

  -- Stage 3: Directed definition-equality expansion (`v = rhs` where `v ∈ activeFVars`, ≤ 4 hops)
  let (stage3Active, stage3Keep) ← (← getMainGoal).withContext do
    let lctx ← getLCtx
    let mut active := goalFVars
    for _ in [:4] do
      let mut added := false
      for (_, ty, _) in candHyps do
        if let some rhsFvs ← matchDirectedDefEq? ty active then
          for fv in rhsFvs do
            if !active.contains fv then
              active := active.insert fv
              added := true
              if let some decl := lctx.find? fv then
                for fv2 in (← directFVars decl.type) do
                  active := active.insert fv2
      if !added then break
    let mut s : FVarIdSet := {}
    for (fv, _, fvs) in candHyps do
      if !fvs.isEmpty && fvs.all (active.contains ·) then
        s := s.insert fv
    return (active, s)
  if stage3Keep.size > stage2Keep.size then
    if ← tryCapped 60000 (do
        let g ← getMainGoal
        let g3 ← pruneGoalContext g stage3Keep
        replaceMainGoal [g3]
        closePrunedWithBvOmega) then
      return

  -- Stage 4a: Transitive FVar-intersection over non-`BitVec`-equality arithmetic hyps
  -- seeded with `stage3Active` (handles alias-to-bound chains like `x = y + 0x20#64`,
  -- `y.toNat + z ≤ 2^64`, `z ≤ 0x100` without pulling in unrelated `BitVec 64` register eqs).
  let (stage4aActive, stage4aKeep) : FVarIdSet × FVarIdSet := Id.run do
    let mut active := stage3Active
    let mut s := stage3Keep
    for _ in [:4] do
      let mut changed := false
      for (fv, ty, fvs) in candHyps do
        if !s.contains fv && !isBitVecEqProp ty && fvs.any (active.contains ·) then
          s := s.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed then break
    return (active, s)
  if stage4aKeep.size > stage3Keep.size then
    if ← tryCapped 60000 (do
        let g ← getMainGoal
        let g4a ← pruneGoalContext g stage4aKeep
        replaceMainGoal [g4a]
        closePrunedWithBvOmega) then
      return

  -- Stage 4b: Bounded transitive FVar-intersection over all compact arith/BV hyps (capped at 20),
  -- seeded with `stage4aActive` so earlier alias/bound hops stay reachable.
  let stage4bKeep : FVarIdSet := Id.run do
    let mut active := stage4aActive
    let mut s := stage4aKeep
    for _ in [:3] do
      let mut changed := false
      for (fv, _, fvs) in candHyps do
        if s.size < 20 && !s.contains fv && fvs.any (active.contains ·) then
          s := s.insert fv
          changed := true
          for x in fvs do active := active.insert x
      if !changed || s.size >= 20 then break
    return s
  if stage4bKeep.size > stage4aKeep.size then
    if ← tryCapped 80000 (do
        let g ← getMainGoal
        let g4b ← pruneGoalContext g stage4bKeep
        replaceMainGoal [g4b]
        closePrunedWithBvOmega) then
      return

  throwError "bv_addr: failed to close goal (pass explicit hypotheses with `bv_addr [h1, h2]` or use `bv_solve`)"

/-- Fast context-pruned `BitVec` address-offset and linear arithmetic tactic (`< 5 ms` even in
    crowded contexts with 20+ unrelated `BitVec 64` register equalities).
    Pass `bv_addr [h1, h2, ...]` to restrict `bv_omega` to explicit hypotheses. -/
syntax "bv_addr" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bv_addr) => bvAddrCore none
  | `(tactic| bv_addr [$ts,*]) => bvAddrCore (some ts.getElems)

/-- Alias for `bv_addr`: context-pruned goal-scoped `bv_omega` with optional explicit hypotheses
    `bv_omega_goal [h1, h2, ...]`. -/
syntax "bv_omega_goal" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| bv_omega_goal) => bvAddrCore none
  | `(tactic| bv_omega_goal [$ts,*]) => bvAddrCore (some ts.getElems)

end AtomSep.BV.Addr

end
