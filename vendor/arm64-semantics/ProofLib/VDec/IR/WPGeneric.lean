/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.IR.Syntax
public import ProofLib.VDec.IR.World

/-!
# Architecture-Neutral `LowIR` Weakest Preconditions (`VDec.IR.WPGeneric`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Generalizes `VDec.IR.WP` over any separation-logic world `W : VDecWorld`,
  providing `IRCallSpecW`, `CalleeEnvW`, `wpOpStepW`, `wpOpsW`, `wpSwitchW`, `allocasUninitW`,
  `wpTermW`, `wpBlockW`, `IRReachesCoreW`, `IRReachesW`, and `IRFnOkW` together with
  once-and-for-all monotonicity and framing theorems.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open Arm64 AtomSep

/-- Function contract at the `LowIR` level over a separation-logic world `W`. -/
structure IRCallSpecW (W : VDecWorld) where
  pre : List Val → W.Prop_
  post : List Val → List Val → W.Prop_
  isSret : Bool := false
  vargCount : Nat := 0
  vretCount : Nat := 0

/-- Well-typed call-return value list: `rc` GPR `.i64` values followed by `vrc` SIMD `.v128` values.
    At `vrc = 0` this reduces definitionally to `vs.length = rc ∧ ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x`. -/
@[expose, reducible] def retValsValid (rc vrc : Nat) (vs : List Val) : Prop :=
  match vrc with
  | 0 => vs.length = rc ∧ ∀ v ∈ vs, ∃ x : BitVec 64, v = .i64 x
  | _ + 1 =>
      vs.length = rc + vrc ∧
      (∀ v ∈ vs.take rc, ∃ x : BitVec 64, v = .i64 x) ∧
      (∀ v ∈ vs.drop rc, ∃ q : BitVec 128, v = .v128 q)

/-- Environment mapping interned `SymId`s and indirect target addresses to callable
    `IRCallSpecW W` contracts. -/
structure CalleeEnvW (W : VDecWorld) where
  symAddr : SymId → BitVec 64
  hasCall : SymId → IRCallSpecW W → Prop
  hasCallAddr : BitVec 64 → IRCallSpecW W → Prop := fun _ _ => False
  hasTailCall : SymId → IRCallSpecW W → Prop := hasCall
  hasCall_to_tail : ∀ sym spec, hasCall sym spec → hasTailCall sym spec := by
    exact fun _ _ h => h

/-- Single-operation step relation for `LowIR` weakest preconditions over `W : VDecWorld`. -/
@[expose, reducible] def wpOpStepW (W : VDecWorld) (callees : CalleeEnvW W)
    (allocaBase : AllocaId → BitVec 64) :
    Op → List Val → W.Prop_ → (List Val → W.Prop_ → Prop) → Prop
  | .pure op args, env, P, k =>
      let v := evalPureOp callees.symAddr allocaBase op (envGetList env args)
      k (v :: env) P
  | .undef64, env, P, k =>
      ∀ v : BitVec 64, k (.i64 v :: env) P
  | .load w signed out64 addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      ∃ (dq : Dfrac) (bs : List (BitVec 8)) (R : W.Prop_),
        bs.length = w.bytes ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        k (decodeLoadVal w signed out64 bs :: env) (W.sepConj (W.ptsTo addr dq bs) R)
  | .loadPair64 addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      ∃ (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) (R : W.Prop_),
        bs1.length = 8 ∧ bs2.length = 8 ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs1)
          (W.sepConj (W.ptsTo (addr + 8#64) dq bs2) R)) ∧
        k (.i64 (Arm64.word64OfBytesLE bs2 0) :: .i64 (Arm64.word64OfBytesLE bs1 0) :: env)
          (W.sepConj (W.ptsTo addr dq bs1) (W.sepConj (W.ptsTo (addr + 8#64) dq bs2) R))
  | .loadD addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      ∃ (dq : Dfrac) (bs : List (BitVec 8)) (R : W.Prop_),
        bs.length = 8 ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        k (.v128 ((Arm64.word64OfBytesLE bs 0).zeroExtend 128) :: env)
          (W.sepConj (W.ptsTo addr dq bs) R)
  | .loadQ addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      ∃ (dq : Dfrac) (bs : List (BitVec 8)) (R : W.Prop_),
        bs.length = 16 ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        k (.v128 (Arm64.word128OfBytesLE bs 0) :: env)
          (W.sepConj (W.ptsTo addr dq bs) R)
  | .loadPairQ addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      ∃ (dq : Dfrac) (bs1 bs2 : List (BitVec 8)) (R : W.Prop_),
        bs1.length = 16 ∧ bs2.length = 16 ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs1)
          (W.sepConj (W.ptsTo (addr + 16#64) dq bs2) R)) ∧
        k (.v128 (Arm64.word128OfBytesLE bs2 0) :: .v128 (Arm64.word128OfBytesLE bs1 0) :: env)
          (W.sepConj (W.ptsTo addr dq bs1) (W.sepConj (W.ptsTo (addr + 16#64) dq bs2) R))
  | .loadVecN q n addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let total := n * (if q then 16 else 8)
      ∃ (dq : Dfrac) (bs : List (BitVec 8)) (R : W.Prop_),
        bs.length = total ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        k ((decodeVecN q n bs).reverse ++ env) (W.sepConj (W.ptsTo addr dq bs) R)
  | .store w addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      ∃ (R : W.Prop_),
        (W.Entails P (W.sepConj (W.ptsToUninit addr w.bytes) R) ∨
          (∃ oldBs : List (BitVec 8), oldBs.length = w.bytes ∧
            W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R))) ∧
        k env (W.sepConj (W.ptsTo addr .full bsNew) R)
  | .storePair64 addrIdx val1Idx val2Idx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bs1 := leBytes64 (envGet env val1Idx).as64
      let bs2 := leBytes64 (envGet env val2Idx).as64
      ∃ (R : W.Prop_),
        W.Entails P (W.bupd (W.sepConj (W.ptsToUninit addr 16) R)) ∧
        k env (W.sepConj (W.ptsTo addr .full bs1)
          (W.sepConj (W.ptsTo (addr + 8#64) .full bs2) R))
  | .storeD addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := leBytes64 ((envGet env valIdx).as128.truncate 64)
      ∃ (R : W.Prop_),
        (W.Entails P (W.sepConj (W.ptsToUninit addr 8) R) ∨
          (∃ oldBs : List (BitVec 8), oldBs.length = 8 ∧
            W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R))) ∧
        k env (W.sepConj (W.ptsTo addr .full bsNew) R)
  | .storeQ addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := leBytes128 (envGet env valIdx).as128
      ∃ (R : W.Prop_),
        (W.Entails P (W.sepConj (W.ptsToUninit addr 16) R) ∨
          (∃ oldBs : List (BitVec 8), oldBs.length = 16 ∧
            W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R))) ∧
        k env (W.sepConj (W.ptsTo addr .full bsNew) R)
  | .storePairQ addrIdx val1Idx val2Idx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bs1 := leBytes128 (envGet env val1Idx).as128
      let bs2 := leBytes128 (envGet env val2Idx).as128
      ∃ (R : W.Prop_),
        W.Entails P (W.bupd (W.sepConj (W.ptsToUninit addr 32) R)) ∧
        k env (W.sepConj (W.ptsTo addr .full bs1)
          (W.sepConj (W.ptsTo (addr + 16#64) .full bs2) R))
  | .storeVecN q addrIdx valIdxs, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeVecN q (envGetList env valIdxs)
      let total := valIdxs.length * (if q then 16 else 8)
      ∃ (R : W.Prop_),
        (W.Entails P (W.sepConj (W.ptsToUninit addr total) R) ∨
          (∃ oldBs : List (BitVec 8), oldBs.length = total ∧
            W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R))) ∧
        k env (W.sepConj (W.ptsTo addr .full bsNew) R)
  | .loadAtomic w out64 addrIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      w.isAligned addr = true ∧
      ∃ (dq : Dfrac) (bs : List (BitVec 8)) (R : W.Prop_),
        bs.length = w.bytes ∧
        W.Entails P (W.sepConj (W.ptsTo addr dq bs) R) ∧
        k (decodeLoadVal w false out64 bs :: env) (W.sepConj (W.ptsTo addr dq bs) R)
  | .storeAtomic w addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      w.isAligned addr = true ∧
      ∃ (R : W.Prop_),
        W.Entails P (W.bupd (W.sepConj (W.ptsToUninit addr w.bytes) R)) ∧
        k env (W.sepConj (W.ptsTo addr .full bsNew) R)
  | .atomicRmw op w out64 addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let argVal := envGet env valIdx
      w.isAligned addr = true ∧
      ∃ (oldBs : List (BitVec 8)) (R : W.Prop_),
        oldBs.length = w.bytes ∧
        W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R) ∧
        k (decodeLoadVal w false out64 oldBs :: env)
          (W.sepConj (W.ptsTo addr .full (encodeAtomicRmwBytes op w oldBs argVal)) R)
  | .cas w out64 addrIdx cmpIdx newValIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let cmpVal := envGet env cmpIdx
      let newVal := envGet env newValIdx
      w.isAligned addr = true ∧
      ∃ (oldBs : List (BitVec 8)) (R : W.Prop_),
        oldBs.length = w.bytes ∧
        W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) R) ∧
        k (decodeLoadVal w false out64 oldBs :: env)
          (W.sepConj (W.ptsTo addr .full (encodeCasBytes w oldBs cmpVal newVal)) R)
  | .stxr w addrIdx valIdx, env, P, k =>
      let addr := (envGet env addrIdx).as64
      let bsNew := encodeStoreVal w (envGet env valIdx)
      w.isAligned addr = true ∧
      ∃ (fuel : Nat) (oldBs : List (BitVec 8)) (R : W.Prop_),
        oldBs.length = w.bytes ∧
        W.Entails P (W.sepConj (W.ptsTo addr .full oldBs) (W.sepConj (W.exclFuel fuel) R)) ∧
        k (.i32 0#32 :: env)
          (W.sepConj (W.ptsTo addr .full bsNew) (W.sepConj (W.exclFuel fuel) R)) ∧
        (0 < fuel → k (.i32 1#32 :: env)
          (W.sepConj (W.ptsTo addr .full oldBs) (W.sepConj (W.exclFuel (fuel - 1)) R)))
  | .call sym argIdxs retCount vretCount, env, P, k =>
      let argVals := envGetList env argIdxs
      match vretCount with
      | 0 =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCall sym spec ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, retVals.length = retCount →
              (∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x) →
              k (retVals.reverse ++ env) (W.sepConj (spec.post argVals retVals) R))
      | _ + 1 =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCall sym spec ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, retValsValid retCount vretCount retVals →
              k (retVals.reverse ++ env) (W.sepConj (spec.post argVals retVals) R))
  | .callIndirect targetIdx argIdxs retCount isSret vargCount vretCount, env, P, k =>
      let target := (envGet env targetIdx).as64
      let argVals := envGetList env argIdxs
      match vargCount, vretCount with
      | 0, 0 =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = isSret ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, retVals.length = retCount →
              (∀ v ∈ retVals, ∃ x : BitVec 64, v = .i64 x) →
              k (retVals.reverse ++ env) (W.sepConj (spec.post argVals retVals) R))
      | _, _ =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = isSret ∧
            spec.vargCount = vargCount ∧
            spec.vretCount = vretCount ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, retValsValid retCount vretCount retVals →
              k (retVals.reverse ++ env) (W.sepConj (spec.post argVals retVals) R))

/-- Weakest precondition for a straight-line sequence of `LowIR` operations over `W : VDecWorld`. -/
inductive wpOpsW (W : VDecWorld) (callees : CalleeEnvW W) (allocaBase : AllocaId → BitVec 64) :
    List Op → List Val → W.Prop_ → (List Val → W.Prop_ → Prop) → Prop where
  | nil {env P k} : k env P → wpOpsW W callees allocaBase [] env P k
  | step {op rest env P} {k K : List Val → W.Prop_ → Prop} :
      wpOpStepW W callees allocaBase op env P K →
      (∀ env' P', K env' P' → wpOpsW W callees allocaBase rest env' P' k) →
      wpOpsW W callees allocaBase (op :: rest) env P k
  | conseq {ops env P Q k} :
      W.Entails P Q → wpOpsW W callees allocaBase ops env Q k →
      wpOpsW W callees allocaBase ops env P k
  | bupd {ops env P k} :
      wpOpsW W callees allocaBase ops env P k →
      wpOpsW W callees allocaBase ops env (W.bupd P) k
  | pure_left {ops env} {φ : Prop} {P k} :
      (φ → wpOpsW W callees allocaBase ops env P k) →
      wpOpsW W callees allocaBase ops env (W.sepConj (W.pure φ) P) k
  | exists_left {α : Type} {ops env} {f : α → W.Prop_} {k} :
      (∀ x : α, wpOpsW W callees allocaBase ops env (f x) k) →
      wpOpsW W callees allocaBase ops env (W.sepExists f) k
  | materialize_uninit {ops env R k} (addr : BitVec 64) (len : Nat) :
      (∀ bs : List (BitVec 8), bs.length = len →
        wpOpsW W callees allocaBase ops env (W.sepConj (W.ptsTo addr .full bs) R) k) →
      wpOpsW W callees allocaBase ops env (W.sepConj (W.ptsToUninit addr len) R) k

/-- Direct single-op step constructor instantiating the continuation predicate to `wpOpsW`. -/
theorem wpOpsW_step {W : VDecWorld} {callees : CalleeEnvW W} {allocaBase : AllocaId → BitVec 64}
    {op : Op} {rest : List Op} {env : List Val} {P : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (h : wpOpStepW W callees allocaBase op env P
      (fun env' P' => wpOpsW W callees allocaBase rest env' P' k)) :
    wpOpsW W callees allocaBase (op :: rest) env P k :=
  .step h (fun _ _ h' => h')

/-- Weakest precondition for a multi-way `Term.switch` terminator over concrete `v : BitVec 64`. -/
@[expose] def wpSwitchW (W : VDecWorld) (onJump : BlockId → List Val → W.Prop_ → Prop)
    (env : List Val) (v : BitVec 64) (P : W.Prop_) :
    List (BitVec 64 × BlockId × List Nat) → Prop
  | [] => False
  | (k, tgt, args) :: rest =>
      (v = k → onJump tgt (envGetList env args) P) ∧
      (v ≠ k → wpSwitchW W onJump env v P rest)

/-- Ownership of all escaped `alloca` buffers at entry/exit of `fn` over `W : VDecWorld`. -/
@[expose] def allocasUninitW (W : VDecWorld) (allocaBase : AllocaId → BitVec 64) :
    List Nat → Nat → W.Prop_
  | [], _ => W.emp
  | sz :: rest, idx =>
      W.sepConj (W.ptsToUninit (allocaBase idx) sz) (allocasUninitW W allocaBase rest (idx + 1))

/-- Weakest precondition for a basic-block terminator over `W : VDecWorld`. -/
@[expose, reducible] def wpTermW (W : VDecWorld) (callees : CalleeEnvW W)
    (onJump : BlockId → List Val → W.Prop_ → Prop)
    (onRet : List Val → W.Prop_ → Prop)
    (t : Term) (env : List Val) (P : W.Prop_)
    (allocas : List Nat := [])
    (allocaBase : AllocaId → BitVec 64 := fun _ => 0#64)
    (onTailRet : List Val → W.Prop_ → Prop := onRet) : Prop :=
  match t with
  | .jump target argIdxs =>
      onJump target (envGetList env argIdxs) P
  | .condBr c tTarget tArgs fTarget fArgs =>
      (evalCond env c = true → onJump tTarget (envGetList env tArgs) P) ∧
      (evalCond env c = false → onJump fTarget (envGetList env fArgs) P)
  | .ret valIdxs =>
      onRet (envGetList env valIdxs) P
  | .tailCall sym argIdxs =>
      let argVals := envGetList env argIdxs
      match allocas with
      | [] =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasTailCall sym spec ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, onRet retVals (W.sepConj (spec.post argVals retVals) R))
      | _ :: _ =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasTailCall sym spec ∧
            W.Entails P (W.sepConj (spec.pre argVals)
              (W.sepConj (allocasUninitW W allocaBase allocas 0) R)) ∧
            (∀ retVals : List Val, onTailRet retVals (W.sepConj (spec.post argVals retVals) R))
  | .callNoRet sym argIdxs =>
      let argVals := envGetList env argIdxs
      ∃ (spec : IRCallSpecW W) (R : W.Prop_),
        callees.hasCall sym spec ∧
        W.Entails P (W.sepConj (spec.pre argVals) R) ∧
        (∀ retVals : List Val, W.Entails (spec.post argVals retVals) (W.pure False))
  | .tailCallIndirect targetIdx argIdxs vargCount vretCount =>
      let target := (envGet env targetIdx).as64
      let argVals := envGetList env argIdxs
      match vargCount, vretCount, allocas with
      | 0, 0, [] =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = false ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, onRet retVals (W.sepConj (spec.post argVals retVals) R))
      | 0, 0, _ :: _ =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = false ∧
            W.Entails P (W.sepConj (spec.pre argVals)
              (W.sepConj (allocasUninitW W allocaBase allocas 0) R)) ∧
            (∀ retVals : List Val, onTailRet retVals (W.sepConj (spec.post argVals retVals) R))
      | _, _, [] =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = false ∧
            spec.vargCount = vargCount ∧
            spec.vretCount = vretCount ∧
            W.Entails P (W.sepConj (spec.pre argVals) R) ∧
            (∀ retVals : List Val, onRet retVals (W.sepConj (spec.post argVals retVals) R))
      | _, _, _ :: _ =>
          ∃ (spec : IRCallSpecW W) (R : W.Prop_),
            callees.hasCallAddr target spec ∧
            spec.isSret = false ∧
            spec.vargCount = vargCount ∧
            spec.vretCount = vretCount ∧
            W.Entails P (W.sepConj (spec.pre argVals)
              (W.sepConj (allocasUninitW W allocaBase allocas 0) R)) ∧
            (∀ retVals : List Val, onTailRet retVals (W.sepConj (spec.post argVals retVals) R))
  | .switch scrut cases =>
      wpSwitchW W onJump env (envGet env scrut).as64 P cases
  | .unreachable => False

/-- Weakest precondition for a complete `BasicBlock` over `W : VDecWorld`. -/
@[expose, reducible] def wpBlockW (W : VDecWorld) (callees : CalleeEnvW W)
    (allocaBase : AllocaId → BitVec 64)
    (b : BasicBlock)
    (onJump : BlockId → List Val → W.Prop_ → Prop)
    (onRet : List Val → W.Prop_ → Prop)
    (args : List Val) (P : W.Prop_)
    (allocas : List Nat := [])
    (onTailRet : List Val → W.Prop_ → Prop := onRet) : Prop :=
  wpOpsW W callees allocaBase b.ops args.reverse P fun env' P' =>
    wpTermW W callees onJump onRet b.term env' P' allocas allocaBase onTailRet

/-- Core total-correctness inductive Hoare judgment for `LowIR` over `W : VDecWorld`. -/
inductive IRReachesCoreW (W : VDecWorld) (fn : IRFn) (callees : CalleeEnvW W)
    (allocaBase : AllocaId → BitVec 64) (post tailPost : List Val → W.Prop_) :
    BlockId → List Val → W.Prop_ → Prop where
  | conseq {bid args P P'} :
      W.Entails P P' →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args P' →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args P
  | bupd {bid args P P'} :
      W.Entails P (W.bupd P') →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args P' →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args P
  | pure_left {bid args} {φ : Prop} {P} :
      (φ → IRReachesCoreW W fn callees allocaBase post tailPost bid args P) →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args (W.sepConj (W.pure φ) P)
  | exists_left {α : Type} {bid args} {Φ : α → W.Prop_} :
      (∀ x, IRReachesCoreW W fn callees allocaBase post tailPost bid args (Φ x)) →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args (W.sepExists Φ)
  | materialize_uninit {bid args R} (addr : BitVec 64) (len : Nat) :
      (∀ bs : List (BitVec 8), bs.length = len →
        IRReachesCoreW W fn callees allocaBase post tailPost bid args
          (W.sepConj (W.ptsTo addr .full bs) R)) →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args
        (W.sepConj (W.ptsToUninit addr len) R)
  | step_block {bid args P} {b : BasicBlock} {K : BlockId → List Val → W.Prop_ → Prop} :
      fn.blocks[bid]? = some b →
      wpBlockW W callees allocaBase b K (fun retVals P' => W.Entails P' (W.bupd (post retVals))) args P
        fn.allocas (fun retVals P' => W.Entails P' (W.bupd (tailPost retVals))) →
      (∀ nextBid nextArgs P', K nextBid nextArgs P' →
        IRReachesCoreW W fn callees allocaBase post tailPost nextBid nextArgs P') →
      IRReachesCoreW W fn callees allocaBase post tailPost bid args P

/-- Total-correctness inductive Hoare judgment for `LowIR` over `W : VDecWorld`. -/
abbrev IRReachesW (W : VDecWorld) (fn : IRFn) (callees : CalleeEnvW W)
    (allocaBase : AllocaId → BitVec 64) (post : List Val → W.Prop_)
    (bid : BlockId) (args : List Val) (P : W.Prop_)
    (tailPost : List Val → W.Prop_ := post) : Prop :=
  IRReachesCoreW W fn callees allocaBase post tailPost bid args P

theorem IRReachesW.conseq {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P P' : W.Prop_}
    (hpre : W.Entails P P')
    (h : IRReachesW W fn callees allocaBase post bid args P' tailPost) :
    IRReachesW W fn callees allocaBase post bid args P tailPost :=
  IRReachesCoreW.conseq hpre h

theorem IRReachesW.bupd {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P P' : W.Prop_}
    (hupd : W.Entails P (W.bupd P'))
    (h : IRReachesW W fn callees allocaBase post bid args P' tailPost) :
    IRReachesW W fn callees allocaBase post bid args P tailPost :=
  IRReachesCoreW.bupd hupd h

theorem IRReachesW.pure_left {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {φ : Prop} {P : W.Prop_}
    (h : φ → IRReachesW W fn callees allocaBase post bid args P tailPost) :
    IRReachesW W fn callees allocaBase post bid args (W.sepConj (W.pure φ) P) tailPost :=
  IRReachesCoreW.pure_left h

theorem IRReachesW.exists_left {α : Type} {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {Φ : α → W.Prop_}
    (h : ∀ x, IRReachesW W fn callees allocaBase post bid args (Φ x) tailPost) :
    IRReachesW W fn callees allocaBase post bid args (W.sepExists Φ) tailPost :=
  IRReachesCoreW.exists_left h

theorem IRReachesW.materialize_uninit {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {R : W.Prop_} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      IRReachesW W fn callees allocaBase post bid args
        (W.sepConj (W.ptsTo addr .full bs) R) tailPost) :
    IRReachesW W fn callees allocaBase post bid args
      (W.sepConj (W.ptsToUninit addr len) R) tailPost :=
  IRReachesCoreW.materialize_uninit addr len h

theorem IRReachesW.materialize_uninit_pre {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P R : W.Prop_} (addr : BitVec 64) (len : Nat)
    (hent : W.Entails P (W.sepConj (W.ptsToUninit addr len) R))
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      IRReachesW W fn callees allocaBase post bid args
        (W.sepConj (W.ptsTo addr .full bs) R) tailPost) :
    IRReachesW W fn callees allocaBase post bid args P tailPost :=
  IRReachesCoreW.conseq hent (IRReachesCoreW.materialize_uninit addr len h)

theorem IRReachesW.step_block {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P : W.Prop_}
    {b : BasicBlock} {K : BlockId → List Val → W.Prop_ → Prop}
    (hb : fn.blocks[bid]? = some b)
    (hwp : wpBlockW W callees allocaBase b K
      (fun retVals P' => W.Entails P' (W.bupd (post retVals))) args P
      fn.allocas (fun retVals P' => W.Entails P' (W.bupd (tailPost retVals))))
    (hk : ∀ nextBid nextArgs P', K nextBid nextArgs P' →
      IRReachesW W fn callees allocaBase post nextBid nextArgs P' tailPost) :
    IRReachesW W fn callees allocaBase post bid args P tailPost :=
  IRReachesCoreW.step_block hb hwp hk

theorem IRReachesW.step {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P : W.Prop_} {b : BasicBlock}
    (hb : fn.blocks[bid]? = some b)
    (hwp : wpBlockW W callees allocaBase b
      (fun nextBid nextArgs P' =>
        IRReachesW W fn callees allocaBase post nextBid nextArgs P' tailPost)
      (fun retVals P' => W.Entails P' (W.bupd (post retVals)))
      args P fn.allocas (fun retVals P' => W.Entails P' (W.bupd (tailPost retVals)))) :
    IRReachesW W fn callees allocaBase post bid args P tailPost :=
  IRReachesCoreW.step_block hb hwp (fun _ _ _ h => h)

/-- Whole-function `LowIR` correctness judgment over `W : VDecWorld`. -/
@[expose] def IRFnOkW (W : VDecWorld) (fn : IRFn) (callees : CalleeEnvW W)
    (spec : IRCallSpecW W) : Prop :=
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    IRReachesW W fn callees allocaBase
      (fun retVals => W.sepConj (spec.post args retVals) (allocasUninitW W allocaBase fn.allocas 0))
      fn.entry args
      (W.sepConj (spec.pre args) (allocasUninitW W allocaBase fn.allocas 0))
      (tailPost := match fn.allocas with
        | [] => fun rv =>
            W.sepConj (spec.post args rv) (allocasUninitW W allocaBase [] 0)
        | _ => spec.post args)

/-- Whole-function `LowIR` correctness judgment parameterized by a pure alloca-base invariant. -/
@[expose] def IRFnOkWithW (W : VDecWorld) (inv : (AllocaId → BitVec 64) → Prop)
    (fn : IRFn) (callees : CalleeEnvW W) (spec : IRCallSpecW W) : Prop :=
  ∀ (allocaBase : AllocaId → BitVec 64) (args : List Val),
    inv allocaBase →
    IRReachesW W fn callees allocaBase
      (fun retVals => W.sepConj (spec.post args retVals) (allocasUninitW W allocaBase fn.allocas 0))
      fn.entry args
      (W.sepConj (spec.pre args) (allocasUninitW W allocaBase fn.allocas 0))
      (tailPost := match fn.allocas with
        | [] => fun rv =>
            W.sepConj (spec.post args rv) (allocasUninitW W allocaBase [] 0)
        | _ => spec.post args)

/-! ## Monotonicity, Consequence, & Frame Lemmas over `W : VDecWorld` -/

theorem wpOpStepW_mono_k {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {P : W.Prop_} {k1 k2 : List Val → W.Prop_ → Prop}
    (h : wpOpStepW W callees allocaBase op env P k1)
    (hmono : ∀ env' P', k1 env' P' → k2 env' P') :
    wpOpStepW W callees allocaBase op env P k2 := by
  cases op with
  | pure op args => exact hmono _ _ h
  | undef64 => intro v; exact hmono _ _ (h v)
  | load w s o a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      exact ⟨dq, bs, R, hlen, hent, hmono _ _ hk⟩
  | loadPair64 a =>
      rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
      exact ⟨dq, bs1, bs2, R, h1, h2, hent, hmono _ _ hk⟩
  | loadD a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      exact ⟨dq, bs, R, hlen, hent, hmono _ _ hk⟩
  | loadQ a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      exact ⟨dq, bs, R, hlen, hent, hmono _ _ hk⟩
  | loadPairQ a =>
      rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
      exact ⟨dq, bs1, bs2, R, h1, h2, hent, hmono _ _ hk⟩
  | loadVecN q n a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      exact ⟨dq, bs, R, hlen, hent, hmono _ _ hk⟩
  | store w a v =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | storePair64 a v1 v2 =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | storeD a v =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | storeQ a v =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | storePairQ a v1 v2 =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | storeVecN q a vs =>
      rcases h with ⟨R, hpre, hk⟩
      exact ⟨R, hpre, hmono _ _ hk⟩
  | loadAtomic w o a =>
      rcases h with ⟨hal, dq, bs, R, hlen, hent, hk⟩
      exact ⟨hal, dq, bs, R, hlen, hent, hmono _ _ hk⟩
  | storeAtomic w a v =>
      rcases h with ⟨hal, R, hpre, hk⟩
      exact ⟨hal, R, hpre, hmono _ _ hk⟩
  | atomicRmw aop w o a v =>
      rcases h with ⟨hal, oldBs, R, hlen, hent, hk⟩
      exact ⟨hal, oldBs, R, hlen, hent, hmono _ _ hk⟩
  | cas w o a c nv =>
      rcases h with ⟨hal, oldBs, R, hlen, hent, hk⟩
      exact ⟨hal, oldBs, R, hlen, hent, hmono _ _ hk⟩
  | stxr w a v =>
      rcases h with ⟨hal, fuel, oldBs, R, hlen, hent, hk0, hk1⟩
      exact ⟨hal, fuel, oldBs, R, hlen, hent, hmono _ _ hk0, fun hpos => hmono _ _ (hk1 hpos)⟩
  | call sym args rc vrc =>
      cases vrc with
      | zero =>
          rcases h with ⟨spec, R, hcall, hent, hk⟩
          exact ⟨spec, R, hcall, hent, fun rvs hr hall => hmono _ _ (hk rvs hr hall)⟩
      | succ vrc' =>
          rcases h with ⟨spec, R, hcall, hent, hk⟩
          exact ⟨spec, R, hcall, hent, fun rvs hval => hmono _ _ (hk rvs hval)⟩
  | callIndirect tgt args rc isSret vac vrc =>
      cases vac <;> cases vrc
      · rcases h with ⟨spec, R, hcall, hsret, hent, hk⟩
        exact ⟨spec, R, hcall, hsret, hent, fun rvs hr hall => hmono _ _ (hk rvs hr hall)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs hval => hmono _ _ (hk rvs hval)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs hval => hmono _ _ (hk rvs hval)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs hval => hmono _ _ (hk rvs hval)⟩

theorem wpOpStepW_frame {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64}
    {op : Op} {env : List Val} {P F : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (h : wpOpStepW W callees allocaBase op env P k) :
    wpOpStepW W callees allocaBase op env (W.sepConj P F)
      (fun env' P' => ∃ P0, W.Entails P' (W.sepConj P0 F) ∧ k env' P0) := by
  cases op with
  | pure op args => exact ⟨P, W.entails_refl, h⟩
  | undef64 => intro v; exact ⟨P, W.entails_refl, h v⟩
  | load w s o a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      refine ⟨dq, bs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · refine ⟨W.sepConj (W.ptsTo _ dq bs) R, ?_, hk⟩
        exact W.entails_of_eq (W.sepConj_assoc _ R F).symm
  | loadPair64 a =>
      rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
      refine ⟨dq, bs1, bs2, W.sepConj R F, h1, h2, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left F hent)
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
      · refine ⟨W.sepConj (W.ptsTo _ dq bs1) (W.sepConj (W.ptsTo _ dq bs2) R), ?_, hk⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
  | loadD a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      refine ⟨dq, bs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · refine ⟨W.sepConj (W.ptsTo _ dq bs) R, ?_, hk⟩
        exact W.entails_of_eq (W.sepConj_assoc _ R F).symm
  | loadQ a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      refine ⟨dq, bs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · refine ⟨W.sepConj (W.ptsTo _ dq bs) R, ?_, hk⟩
        exact W.entails_of_eq (W.sepConj_assoc _ R F).symm
  | loadPairQ a =>
      rcases h with ⟨dq, bs1, bs2, R, h1, h2, hent, hk⟩
      refine ⟨dq, bs1, bs2, W.sepConj R F, h1, h2, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left F hent)
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
      · refine ⟨W.sepConj (W.ptsTo _ dq bs1) (W.sepConj (W.ptsTo _ dq bs2) R), ?_, hk⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
  | loadVecN q n a =>
      rcases h with ⟨dq, bs, R, hlen, hent, hk⟩
      refine ⟨dq, bs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · refine ⟨W.sepConj (W.ptsTo _ dq bs) R, ?_, hk⟩
        exact W.entails_of_eq (W.sepConj_assoc _ R F).symm
  | store w a v =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · rcases hpre with hu | ⟨oldBs, hlen, hfull⟩
        · left; rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hu
        · right; refine ⟨oldBs, hlen, ?_⟩
          rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hfull
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | storePair64 a v1 v2 =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · refine W.entails_trans (W.sepConj_mono_left F hpre) ?_
        refine W.entails_trans (W.bupd_frame_r _ F) ?_
        exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ R F))
      · refine ⟨W.sepConj (W.ptsTo _ .full _) (W.sepConj (W.ptsTo _ .full _) R), ?_, hk⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
  | storeD a v =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · rcases hpre with hu | ⟨oldBs, hlen, hfull⟩
        · left; rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hu
        · right; refine ⟨oldBs, hlen, ?_⟩
          rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hfull
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | storeQ a v =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · rcases hpre with hu | ⟨oldBs, hlen, hfull⟩
        · left; rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hu
        · right; refine ⟨oldBs, hlen, ?_⟩
          rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hfull
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | storePairQ a v1 v2 =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · refine W.entails_trans (W.sepConj_mono_left F hpre) ?_
        refine W.entails_trans (W.bupd_frame_r _ F) ?_
        exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ R F))
      · refine ⟨W.sepConj (W.ptsTo _ .full _) (W.sepConj (W.ptsTo _ .full _) R), ?_, hk⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
  | storeVecN q a vs =>
      rcases h with ⟨R, hpre, hk⟩
      refine ⟨W.sepConj R F, ?_, ?_⟩
      · rcases hpre with hu | ⟨oldBs, hlen, hfull⟩
        · left; rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hu
        · right; refine ⟨oldBs, hlen, ?_⟩
          rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hfull
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | loadAtomic w o a =>
      rcases h with ⟨hal, dq, bs, R, hlen, hent, hk⟩
      refine ⟨hal, dq, bs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · exact ⟨W.sepConj (W.ptsTo _ dq bs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | storeAtomic w a v =>
      rcases h with ⟨hal, R, hpre, hk⟩
      refine ⟨hal, W.sepConj R F, ?_, ?_⟩
      · refine W.entails_trans (W.sepConj_mono_left F hpre) ?_
        refine W.entails_trans (W.bupd_frame_r _ F) ?_
        exact W.bupd_mono (W.entails_of_eq (W.sepConj_assoc _ R F))
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | atomicRmw aop w o a v =>
      rcases h with ⟨hal, oldBs, R, hlen, hent, hk⟩
      refine ⟨hal, oldBs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | cas w o a c nv =>
      rcases h with ⟨hal, oldBs, R, hlen, hent, hk⟩
      refine ⟨hal, oldBs, W.sepConj R F, hlen, ?_, ?_⟩
      · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
      · exact ⟨W.sepConj (W.ptsTo _ .full _) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm, hk⟩
  | stxr w a v =>
      rcases h with ⟨hal, fuel, oldBs, R, hlen, hent, hk0, hk1⟩
      refine ⟨hal, fuel, oldBs, W.sepConj R F, hlen, ?_, ?_, ?_⟩
      · exact W.entails_trans (W.sepConj_mono_left F hent)
          (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
      · refine ⟨W.sepConj (W.ptsTo _ .full _) (W.sepConj (W.exclFuel fuel) R), ?_, hk0⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
      · intro hpos
        refine ⟨W.sepConj (W.ptsTo _ .full oldBs) (W.sepConj (W.exclFuel (fuel - 1)) R), ?_, hk1 hpos⟩
        exact W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc])
  | call sym args rc vrc =>
      cases vrc with
      | zero =>
          rcases h with ⟨spec, R, hcall, hent, hk⟩
          refine ⟨spec, W.sepConj R F, hcall, ?_, ?_⟩
          · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
          · intro rvs hr hall
            exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
              hk rvs hr hall⟩
      | succ vrc' =>
          rcases h with ⟨spec, R, hcall, hent, hk⟩
          refine ⟨spec, W.sepConj R F, hcall, ?_, ?_⟩
          · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
          · intro rvs hval
            exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
              hk rvs hval⟩
  | callIndirect tgt args rc isSret vac vrc =>
      cases vac <;> cases vrc
      · rcases h with ⟨spec, R, hcall, hsret, hent, hk⟩
        refine ⟨spec, W.sepConj R F, hcall, hsret, ?_, ?_⟩
        · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
        · intro rvs hr hall
          exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
            hk rvs hr hall⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
        · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
        · intro rvs hval
          exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
            hk rvs hval⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
        · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
        · intro rvs hval
          exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
            hk rvs hval⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hk⟩
        refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
        · rw [← W.sepConj_assoc]; exact W.sepConj_mono_left F hent
        · intro rvs hval
          exact ⟨W.sepConj (spec.post _ rvs) R, W.entails_of_eq (W.sepConj_assoc _ R F).symm,
            hk rvs hval⟩

theorem wpOpsW_mono_k {W : VDecWorld} {callees : CalleeEnvW W} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P : W.Prop_} {k1 k2 : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env P k1)
    (hmono : ∀ env' P', k1 env' P' → k2 env' P') :
    wpOpsW W callees allocaBase ops env P k2 := by
  induction h with
  | nil hk => exact .nil (hmono _ _ hk)
  | step hstep _ ih => exact .step hstep (fun env' P' hK => ih env' P' hK hmono)
  | conseq hent _ ih => exact .conseq hent (ih hmono)
  | bupd _ ih => exact .bupd (ih hmono)
  | pure_left _ ih => exact .pure_left (fun hφ => ih hφ hmono)
  | exists_left _ ih => exact .exists_left (fun x => ih x hmono)
  | materialize_uninit addr len _ ih =>
      exact .materialize_uninit addr len (fun bs hbs => ih bs hbs hmono)

theorem wpOpsW_frame {W : VDecWorld} {callees : CalleeEnvW W} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P F : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env P k) :
    wpOpsW W callees allocaBase ops env (W.sepConj P F)
      (fun env' P' => ∃ P0, W.Entails P' (W.sepConj P0 F) ∧ k env' P0) := by
  induction h with
  | nil hk => exact .nil ⟨_, W.entails_refl, hk⟩
  | step hstep _ ih =>
      refine .step (wpOpStepW_frame hstep) fun env' P' ⟨P0, hEnt, hK⟩ => ?_
      exact .conseq hEnt (ih env' P0 hK)
  | conseq hent _ ih =>
      exact .conseq (W.sepConj_mono_left F hent) ih
  | bupd _ ih =>
      exact .conseq (W.bupd_frame_r _ F) (.bupd ih)
  | pure_left _ ih =>
      exact .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F)) (.pure_left ih)
  | exists_left _ ih =>
      exact .conseq (W.entails_of_eq (W.sepExists_sepConj_l _ F)) (.exists_left ih)
  | materialize_uninit addr len _ ih =>
      refine .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F)) ?_
      exact .materialize_uninit addr len fun bs hbs =>
        .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F).symm) (ih bs hbs)

theorem wpOpsW_materialize_uninit_pre {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P R : W.Prop_}
    {k : List Val → W.Prop_ → Prop} (addr : BitVec 64) (len : Nat)
    (hent : W.Entails P (W.sepConj (W.ptsToUninit addr len) R))
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      wpOpsW W callees allocaBase ops env (W.sepConj (W.ptsTo addr .full bs) R) k) :
    wpOpsW W callees allocaBase ops env P k :=
  .conseq hent (.materialize_uninit addr len h)

theorem wpOpsW_bupd {W : VDecWorld} {callees : CalleeEnvW W} {allocaBase : AllocaId → BitVec 64}
    {ops : List Op} {env : List Val} {P Q : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (hupd : W.Entails P (W.bupd Q))
    (hnext : wpOpsW W callees allocaBase ops env Q k) :
    wpOpsW W callees allocaBase ops env P k :=
  .conseq hupd (.bupd hnext)

theorem wpOpsW_bupd_frame_r {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P F : W.Prop_}
    {k : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env (W.sepConj P F) k) :
    wpOpsW W callees allocaBase ops env (W.sepConj (W.bupd P) F) k :=
  wpOpsW_bupd (W.bupd_frame_r P F) h

theorem wpOpsW_bupd_frame_l {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val} {P F : W.Prop_}
    {k : List Val → W.Prop_ → Prop}
    (h : wpOpsW W callees allocaBase ops env (W.sepConj F P) k) :
    wpOpsW W callees allocaBase ops env (W.sepConj F (W.bupd P)) k :=
  wpOpsW_bupd (W.bupd_frame_l F P) h

theorem wpOpsW_pure_left_frame {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {φ : Prop} {P F : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (h : φ → wpOpsW W callees allocaBase ops env (W.sepConj P F) k) :
    wpOpsW W callees allocaBase ops env (W.sepConj P (W.sepConj (W.pure φ) F)) k := by
  refine .conseq (W.entails_of_eq (W.sepConj_left_comm P (W.pure φ) F)) ?_
  exact .pure_left h

theorem wpOpsW_exists_left_frame {α : Type} {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {Φ : α → W.Prop_} {F : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (h : ∀ x, wpOpsW W callees allocaBase ops env (W.sepConj F (Φ x)) k) :
    wpOpsW W callees allocaBase ops env (W.sepConj F (W.sepExists Φ)) k := by
  refine .conseq (W.entails_of_eq (W.sepExists_sepConj_r F Φ)) ?_
  exact .exists_left h

theorem wpSwitchW_mono {W : VDecWorld} {onJump1 onJump2 : BlockId → List Val → W.Prop_ → Prop}
    {env : List Val} {v : BitVec 64} {P : W.Prop_}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    (h : wpSwitchW W onJump1 env v P cases)
    (hmono : ∀ bid args Q, onJump1 bid args Q → onJump2 bid args Q) :
    wpSwitchW W onJump2 env v P cases := by
  induction cases with
  | nil => exact False.elim h
  | cons hd rest ih =>
      rcases hd with ⟨k, tgt, args⟩
      exact ⟨fun heq => hmono _ _ _ (h.1 heq), fun hne => ih (h.2 hne)⟩

theorem wpTermW_mono {W : VDecWorld} {callees : CalleeEnvW W}
    {onJump1 onJump2 : BlockId → List Val → W.Prop_ → Prop}
    {onRet1 onRet2 onTailRet1 onTailRet2 : List Val → W.Prop_ → Prop}
    {t : Term} {env : List Val} {P : W.Prop_} {allocas : List Nat}
    {allocaBase : AllocaId → BitVec 64}
    (h : wpTermW W callees onJump1 onRet1 t env P allocas allocaBase onTailRet1)
    (hJump : ∀ bid args Q, onJump1 bid args Q → onJump2 bid args Q)
    (hRet : ∀ rvs Q, onRet1 rvs Q → onRet2 rvs Q)
    (hTail : ∀ rvs Q, onTailRet1 rvs Q → onTailRet2 rvs Q) :
    wpTermW W callees onJump2 onRet2 t env P allocas allocaBase onTailRet2 := by
  cases t with
  | jump tgt args => exact hJump _ _ _ h
  | condBr c tt ta ft fa => exact ⟨fun ht => hJump _ _ _ (h.1 ht), fun hf => hJump _ _ _ (h.2 hf)⟩
  | ret vals => exact hRet _ _ h
  | tailCall sym args =>
      cases allocas with
      | nil =>
          rcases h with ⟨spec, R, hcall, hent, hr⟩
          exact ⟨spec, R, hcall, hent, fun rvs => hRet _ _ (hr rvs)⟩
      | cons sz rest =>
          rcases h with ⟨spec, R, hcall, hent, hr⟩
          exact ⟨spec, R, hcall, hent, fun rvs => hTail _ _ (hr rvs)⟩
  | callNoRet sym args => exact h
  | tailCallIndirect tgt args vac vrc =>
      cases vac <;> cases vrc <;> cases allocas
      · rcases h with ⟨spec, R, hcall, hsret, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hent, fun rvs => hRet _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hent, fun rvs => hTail _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hRet _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hTail _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hRet _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hTail _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hRet _ _ (hr rvs)⟩
      · rcases h with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
        exact ⟨spec, R, hcall, hsret, hva, hvr, hent, fun rvs => hTail _ _ (hr rvs)⟩
  | switch scrut cases => exact wpSwitchW_mono h hJump
  | unreachable => exact h

theorem wpBlockW_mono {W : VDecWorld} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {b : BasicBlock}
    {onJump1 onJump2 : BlockId → List Val → W.Prop_ → Prop}
    {onRet1 onRet2 onTailRet1 onTailRet2 : List Val → W.Prop_ → Prop}
    {args : List Val} {P : W.Prop_} {allocas : List Nat}
    (h : wpBlockW W callees allocaBase b onJump1 onRet1 args P allocas onTailRet1)
    (hJump : ∀ bid args Q, onJump1 bid args Q → onJump2 bid args Q)
    (hRet : ∀ rvs Q, onRet1 rvs Q → onRet2 rvs Q)
    (hTail : ∀ rvs Q, onTailRet1 rvs Q → onTailRet2 rvs Q) :
    wpBlockW W callees allocaBase b onJump2 onRet2 args P allocas onTailRet2 :=
  wpOpsW_mono_k h fun _ _ ht => wpTermW_mono ht hJump hRet hTail

theorem irReachesW_mono_post {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post1 post2 tail1 tail2 : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P : W.Prop_}
    (h : IRReachesW W fn callees allocaBase post1 bid args P tail1)
    (hpost : ∀ rv, W.Entails (post1 rv) (post2 rv))
    (htail : ∀ rv, W.Entails (tail1 rv) (tail2 rv)) :
    IRReachesW W fn callees allocaBase post2 bid args P tail2 := by
  induction h with
  | conseq hpre _ ih => exact .conseq hpre ih
  | bupd hupd _ ih => exact .bupd hupd ih
  | pure_left _ ih => exact .pure_left ih
  | exists_left _ ih => exact .exists_left ih
  | materialize_uninit addr len _ ih => exact .materialize_uninit addr len ih
  | step_block hb hwp _ ih =>
      refine .step_block hb ?_ ih
      exact wpBlockW_mono hwp (fun _ _ _ hK => hK)
        (fun rv Q hq => W.entails_trans hq (W.bupd_mono (hpost rv)))
        (fun rv Q hq => W.entails_trans hq (W.bupd_mono (htail rv)))

theorem irReachesW_frame {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → W.Prop_}
    {bid : BlockId} {args : List Val} {P F : W.Prop_}
    (h : IRReachesW W fn callees allocaBase post bid args P tailPost) :
    IRReachesW W fn callees allocaBase
      (fun rv => W.sepConj (post rv) F) bid args (W.sepConj P F)
      (fun rv => W.sepConj (tailPost rv) F) := by
  induction h with
  | conseq hpre _ ih => exact .conseq (W.sepConj_mono_left F hpre) ih
  | bupd hupd _ ih =>
      exact .bupd (W.entails_trans (W.sepConj_mono_left F hupd) (W.bupd_frame_r _ F)) ih
  | pure_left _ ih =>
      exact .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F)) (.pure_left ih)
  | exists_left _ ih =>
      exact .conseq (W.entails_of_eq (W.sepExists_sepConj_l _ F)) (.exists_left ih)
  | materialize_uninit addr len _ ih =>
      refine .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F)) ?_
      exact .materialize_uninit addr len fun bs hbs =>
        .conseq (W.entails_of_eq (W.sepConj_assoc _ _ F).symm) (ih bs hbs)
  | @step_block bid' args' P' b K hb hwp _ ih =>
      refine .step_block hb (K := fun nb na Q => ∃ P0, W.Entails Q (W.sepConj P0 F) ∧ K nb na P0) ?_ ?_
      · refine wpOpsW_mono_k (wpOpsW_frame hwp) fun env' Q ⟨P0, hEnt, hTerm⟩ => ?_
        cases hterm : b.term with
        | jump tgt jargs =>
            rw [hterm] at hTerm; exact ⟨P0, hEnt, hTerm⟩
        | condBr c tt ta ft fa =>
            rw [hterm] at hTerm
            exact ⟨fun ht => ⟨P0, hEnt, hTerm.1 ht⟩, fun hf => ⟨P0, hEnt, hTerm.2 hf⟩⟩
        | ret vals =>
            rw [hterm] at hTerm
            exact W.entails_trans hEnt
              (W.entails_trans (W.sepConj_mono_left F hTerm) (W.bupd_frame_r _ F))
        | tailCall sym targs =>
            rw [hterm] at hTerm
            cases hall : fn.allocas with
            | nil =>
                rw [hall] at hTerm
                rcases hTerm with ⟨spec, R, hcall, hent, hr⟩
                refine ⟨spec, W.sepConj R F, hcall, ?_, ?_⟩
                · refine W.entails_trans hEnt ?_
                  exact W.entails_trans (W.sepConj_mono_left F hent)
                    (W.entails_of_eq (W.sepConj_assoc _ R F))
                · intro rvs
                  exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                    (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            | cons sz rest =>
                rw [hall] at hTerm
                rcases hTerm with ⟨spec, R, hcall, hent, hr⟩
                refine ⟨spec, W.sepConj R F, hcall, ?_, ?_⟩
                · refine W.entails_trans hEnt ?_
                  exact W.entails_trans (W.sepConj_mono_left F hent)
                    (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
                · intro rvs
                  exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                    (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
        | callNoRet sym cargs =>
            rw [hterm] at hTerm
            rcases hTerm with ⟨spec, R, hcall, hent, hbot⟩
            refine ⟨spec, W.sepConj R F, hcall, ?_, hbot⟩
            refine W.entails_trans hEnt ?_
            exact W.entails_trans (W.sepConj_mono_left F hent)
              (W.entails_of_eq (W.sepConj_assoc _ R F))
        | tailCallIndirect tgt targs vac vrc =>
            rw [hterm] at hTerm
            cases vac <;> cases vrc <;> cases hall : fn.allocas <;> rw [hall] at hTerm
            · rcases hTerm with ⟨spec, R, hcall, hsret, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (W.sepConj_assoc _ R F))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (W.sepConj_assoc _ R F))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (W.sepConj_assoc _ R F))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (W.sepConj_assoc _ R F))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
            · rcases hTerm with ⟨spec, R, hcall, hsret, hva, hvr, hent, hr⟩
              refine ⟨spec, W.sepConj R F, hcall, hsret, hva, hvr, ?_, ?_⟩
              · refine W.entails_trans hEnt ?_
                exact W.entails_trans (W.sepConj_mono_left F hent)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
              · intro rvs
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ R F).symm)
                  (W.entails_trans (W.sepConj_mono_left F (hr rvs)) (W.bupd_frame_r _ F))
        | switch scrut cases =>
            rw [hterm] at hTerm
            dsimp only [wpTermW] at hTerm ⊢
            clear hb hwp ih hterm
            induction cases with
            | nil => exact False.elim hTerm
            | cons hd rest ihc =>
                rcases hd with ⟨k, tgt, sargs⟩
                exact ⟨fun heq => ⟨P0, hEnt, hTerm.1 heq⟩, fun hne => ihc (hTerm.2 hne)⟩
        | unreachable =>
            rw [hterm] at hTerm; exact hTerm
      · intro nb na Q ⟨P0, hEnt, hK⟩
        exact .conseq hEnt (ih nb na P0 hK)

end VDec.IR
