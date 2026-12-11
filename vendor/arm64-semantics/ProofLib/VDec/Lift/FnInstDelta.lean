/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnAluArithSound
import ProofLib.VDec.Lift.FnEdgeSound

/-!
# Function-Level Op-Delta Soundness (`VDec.Lift.FnInstDelta`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - `liftStackProbeStep_delta`, `liftStackProbeLoopAux_delta`
  - `liftFnInst_delta`: every `liftFnInst` appends ops monotonically to `st.revOps`.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 1. Lightweight `revOps`-Extension Combinators -/

private abbrev RevOpsExt (st st' : FnLiftState) : Prop :=
  ∃ delta : List Op, st'.revOps = delta ++ st.revOps

private theorem revOpsExt_refl (st : FnLiftState) : RevOpsExt st st := ⟨[], rfl⟩

private theorem revOpsExt_trans {s0 s1 s2 : FnLiftState}
    (h1 : RevOpsExt s0 s1) (h2 : RevOpsExt s1 s2) : RevOpsExt s0 s2 := by
  rcases h1 with ⟨d1, hd1⟩; rcases h2 with ⟨d2, hd2⟩
  exact ⟨d2 ++ d1, by rw [hd2, hd1, List.append_assoc]⟩

private theorem some_ext {s0 s1 st' : FnLiftState}
    (h : some s1 = some st') (h1 : RevOpsExt s0 s1) : RevOpsExt s0 st' := by
  cases h; exact h1

private theorem ite_ext {c : Prop} [Decidable c] {a b : Option FnLiftState} {st st' : FnLiftState}
    (h : (if c then a else b) = some st')
    (ha : a = some st' → RevOpsExt st st')
    (hb : b = some st' → RevOpsExt st st') :
    RevOpsExt st st' := by
  split at h
  · exact ha h
  · exact hb h

private theorem ite_none_l {α : Type} {c : Prop} [Decidable c] {b : Option α} {x : α}
    (h : (if c then none else b) = some x) : b = some x := by
  split at h
  · cases h
  · exact h

private theorem ite_none_r {α : Type} {c : Prop} [Decidable c] {a : Option α} {x : α}
    (h : (if c then a else none) = some x) : a = some x := by
  split at h
  · exact h
  · cases h

private theorem bind_val {α : Type} {m : Option α} {f : α → Option FnLiftState}
    {st st' : FnLiftState}
    (h : (m >>= f) = some st')
    (hf : ∀ a, f a = some st' → RevOpsExt st st') :
    RevOpsExt st st' := by
  cases m with
  | none => cases h
  | some a => exact hf a h

private theorem bind_st {m : Option FnLiftState} {f : FnLiftState → Option FnLiftState}
    {st0 st1 st' : FnLiftState}
    (h : (m >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hm : ∀ st2, m = some st2 → RevOpsExt st1 st2)
    (hf : ∀ st2, RevOpsExt st0 st2 → f st2 = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' := by
  cases hmeq : m with
  | none => rw [hmeq] at h; cases h
  | some st2 =>
    rw [hmeq] at h
    exact hf st2 (revOpsExt_trans h0 (hm st2 hmeq)) h

private theorem bind_state {α : Type} {m : Option (α × FnLiftState)}
    {f : α × FnLiftState → Option FnLiftState} {st0 st1 st' : FnLiftState}
    (h : (m >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hm : ∀ a st2, m = some (a, st2) → RevOpsExt st1 st2)
    (hf : ∀ a st2, RevOpsExt st0 st2 → f (a, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' := by
  cases hmeq : m with
  | none => rw [hmeq] at h; cases h
  | some p =>
    rw [hmeq] at h
    exact hf p.1 p.2 (revOpsExt_trans h0 (hm p.1 p.2 hmeq)) h

private theorem bind_state3 {α β : Type} {m : Option (α × β × FnLiftState)}
    {f : α × β × FnLiftState → Option FnLiftState} {st0 st1 st' : FnLiftState}
    (h : (m >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hm : ∀ a b st2, m = some (a, b, st2) → RevOpsExt st1 st2)
    (hf : ∀ a b st2, RevOpsExt st0 st2 → f (a, b, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' := by
  cases hmeq : m with
  | none => rw [hmeq] at h; cases h
  | some p =>
    rw [hmeq] at h
    exact hf p.1 p.2.1 p.2.2 (revOpsExt_trans h0 (hm p.1 p.2.1 p.2.2 hmeq)) h

/-! ### One-Time Primitive `_ext` Wrappers -/

private theorem writeGpr_ext {st0 st1 st' : FnLiftState} {rd : Reg} {sv : SymVal}
    (h : st1.writeGpr rd sv = some st') (h0 : RevOpsExt st0 st1) : RevOpsExt st0 st' := by
  obtain ⟨h1, _, _, _, _⟩ := fnWriteGpr_meta h
  rcases h0 with ⟨d, hd⟩; exact ⟨d, h1.trans hd⟩

private theorem bind_writeGpr {st0 st1 st' : FnLiftState} {rd : Reg} {sv : SymVal}
    {f : FnLiftState → Option FnLiftState}
    (h : (st1.writeGpr rd sv >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hf : ∀ st2, RevOpsExt st0 st2 → f st2 = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_st h h0 (fun _ hw => writeGpr_ext hw (revOpsExt_refl st1)) hf

private theorem writeVreg_ext {st0 st1 st' : FnLiftState} {vd : VReg} {id : Nat}
    (h : st1.writeVreg vd id = some st') (h0 : RevOpsExt st0 st1) : RevOpsExt st0 st' := by
  obtain ⟨h1, _, _, _, _, _⟩ := fnWriteVreg_meta h
  rcases h0 with ⟨d, hd⟩; exact ⟨d, h1.trans hd⟩

private theorem bind_writeVreg {st0 st1 st' : FnLiftState} {vd : VReg} {id : Nat}
    {f : FnLiftState → Option FnLiftState}
    (h : (st1.writeVreg vd id >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hf : ∀ st2, RevOpsExt st0 st2 → f st2 = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_st h h0 (fun _ hw => writeVreg_ext hw (revOpsExt_refl st1)) hf

private theorem setLoc_ext {st0 st1 st' : FnLiftState} {loc : Loc} {sv? : Option SymVal}
    (h : st1.setLoc loc sv? = some st') (h0 : RevOpsExt st0 st1) : RevOpsExt st0 st' := by
  obtain ⟨h1, _, _, _⟩ := fnSetLoc_meta h
  rcases h0 with ⟨d, hd⟩; exact ⟨d, h1.trans hd⟩

private theorem bind_setLoc {st0 st1 st' : FnLiftState} {loc : Loc} {sv? : Option SymVal}
    {f : FnLiftState → Option FnLiftState}
    (h : (st1.setLoc loc sv? >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hf : ∀ st2, RevOpsExt st0 st2 → f st2 = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_st h h0 (fun _ hw => setLoc_ext hw (revOpsExt_refl st1)) hf

private theorem readReg64_ext {lay : FrameLayout} {st st1 : FnLiftState} {r : Reg} {v : Nat}
    (hvalid : lay.checkValid = true) (h : st.readReg64 lay r = some (v, st1)) :
    RevOpsExt st st1 :=
  ⟨_, (fnReadReg64_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_readReg64 {lay : FrameLayout} {st0 st1 st' : FnLiftState} {r : Reg}
    {f : Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (st1.readReg64 lay r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readReg64_ext hvalid hr) hf

private theorem readReg32_ext {lay : FrameLayout} {st st1 : FnLiftState} {r : Reg} {v : Nat}
    (h : st.readReg32 r = some (v, st1)) : RevOpsExt st st1 :=
  ⟨_, (fnReadReg32_run (lay := lay) (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) h).revOps_eq⟩

private theorem bind_readReg32 {lay : FrameLayout} {st0 st1 st' : FnLiftState} {r : Reg}
    {f : Nat × FnLiftState → Option FnLiftState}
    (h : (st1.readReg32 r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readReg32_ext (lay := lay) hr) hf

private theorem readRegW_ext {lay : FrameLayout} {st st1 : FnLiftState} {w : RegWidth}
    {r : Reg} {v : Nat}
    (hvalid : lay.checkValid = true) (h : st.readRegW lay w r = some (v, st1)) :
    RevOpsExt st st1 :=
  ⟨_, (fnReadRegW_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_readRegW {lay : FrameLayout} {st0 st1 st' : FnLiftState} {w : RegWidth}
    {r : Reg} {f : Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (st1.readRegW lay w r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readRegW_ext hvalid hr) hf

private theorem readReg64OrUndef_ext {lay : FrameLayout} {st st1 : FnLiftState} {r : Reg} {v : Nat}
    (hvalid : lay.checkValid = true) (h : st.readReg64OrUndef lay r = some (v, st1)) :
    RevOpsExt st st1 :=
  ⟨_, (fnReadReg64OrUndef_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_readReg64OrUndef {lay : FrameLayout} {st0 st1 st' : FnLiftState} {r : Reg}
    {f : Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (st1.readReg64OrUndef lay r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readReg64OrUndef_ext hvalid hr) hf

private theorem readReg32OrUndef_ext {lay : FrameLayout} {st st1 : FnLiftState} {r : Reg} {v : Nat}
    (h : st.readReg32OrUndef r = some (v, st1)) : RevOpsExt st st1 :=
  ⟨_, (fnReadReg32OrUndef_run (lay := lay) (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) h).revOps_eq⟩

private theorem bind_readReg32OrUndef {lay : FrameLayout} {st0 st1 st' : FnLiftState} {r : Reg}
    {f : Nat × FnLiftState → Option FnLiftState}
    (h : (st1.readReg32OrUndef r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readReg32OrUndef_ext (lay := lay) hr) hf

private theorem readRegSymForSlot64_ext {lay : FrameLayout} {st st1 : FnLiftState} {r : Reg}
    {sv : SymVal} (h : readRegSymForSlot64 st r = some (sv, st1)) : RevOpsExt st st1 :=
  ⟨_, (readRegSymForSlot64_run (lay := lay) (pl := default) (callees := emptyCalleeEnv)
    (rb0 := default) (rb := default) (atomBase := 0#64) h).revOps_eq⟩

private theorem bind_readRegSymForSlot64 {lay : FrameLayout} {st0 st1 st' : FnLiftState} {r : Reg}
    {f : SymVal × FnLiftState → Option FnLiftState}
    (h : (readRegSymForSlot64 st1 r >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ sv st2, RevOpsExt st0 st2 → f (sv, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hr => readRegSymForSlot64_ext (lay := lay) hr) hf

private theorem liftFnAddrMode_ext {lay : FrameLayout} {st st1 : FnLiftState} {addr : AddrMode}
    {addrId : Nat} {wb? : Option (Reg × Nat)}
    (hvalid : lay.checkValid = true)
    (h : liftFnAddrMode lay st addr = some (addrId, wb?, st1)) : RevOpsExt st st1 :=
  ⟨_, (liftFnAddrMode_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_addrMode {lay : FrameLayout} {st0 st1 st' : FnLiftState} {addr : AddrMode}
    {f : Nat × Option (Reg × Nat) × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (liftFnAddrMode lay st1 addr >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ addrId wb? st2, RevOpsExt st0 st2 → f (addrId, wb?, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state3 h h0 (fun _ _ _ ha => liftFnAddrMode_ext hvalid ha) hf

private theorem liftFnShiftImm_ext {lay : FrameLayout} {st st1 : FnLiftState} {w : RegWidth}
    {sh : ShiftType} {amt v0 v : Nat} {allowRor : Bool}
    (h : liftFnShiftImm st w sh amt v0 allowRor = some (v, st1)) : RevOpsExt st st1 :=
  ⟨_, (liftFnShiftImm_run (lay := lay) (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) h).revOps_eq⟩

private theorem bind_shiftImm {lay : FrameLayout} {st0 st1 st' : FnLiftState} {w : RegWidth}
    {sh : ShiftType} {amt v0 : Nat} {allowRor : Bool}
    {f : Nat × FnLiftState → Option FnLiftState}
    (h : (liftFnShiftImm st1 w sh amt v0 allowRor >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hs => liftFnShiftImm_ext (lay := lay) hs) hf

private theorem liftCallAllArgs_ext {lay : FrameLayout} {st st1 : FnLiftState}
    {isSret : Bool} {argCount vargCount : Nat} {argIds : List Nat}
    (hvalid : lay.checkValid = true)
    (h : liftCallAllArgs lay isSret argCount vargCount st = some (argIds, st1)) :
    RevOpsExt st st1 :=
  ⟨_, (liftCallAllArgs_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_callAllArgs {lay : FrameLayout} {st0 st1 st' : FnLiftState}
    {isSret : Bool} {argCount vargCount : Nat}
    {f : List Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (liftCallAllArgs lay isSret argCount vargCount st1 >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ argIds st2, RevOpsExt st0 st2 → f (argIds, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ ha => liftCallAllArgs_ext hvalid ha) hf

private theorem materializeEntrySp_ext {lay : FrameLayout} {st st1 : FnLiftState}
    {off : Int} {addrId : Nat}
    (hvalid : lay.checkValid = true)
    (h : materializeEntrySp lay st off = some (addrId, st1)) : RevOpsExt st st1 :=
  ⟨_, (materializeEntrySp_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid h).revOps_eq⟩

private theorem bind_materializeEntrySp {lay : FrameLayout} {st0 st1 st' : FnLiftState} {off : Int}
    {f : Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (materializeEntrySp lay st1 off >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ addrId st2, RevOpsExt st0 st2 → f (addrId, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ hm => materializeEntrySp_ext hvalid hm) hf

private theorem liftFnExtend64_ext {lay : FrameLayout} {st st1 : FnLiftState}
    {rm : Reg} {ext : ExtendType} {shiftAmt v : Nat}
    (hvalid : lay.checkValid = true) (hle : shiftAmt ≤ 4)
    (h : liftFnExtend64 lay st rm ext shiftAmt = some (v, st1)) : RevOpsExt st st1 :=
  ⟨_, (liftFnExtend64_run (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hvalid hle h).revOps_eq⟩

private theorem bind_extend64 {lay : FrameLayout} {st0 st1 st' : FnLiftState}
    {rm : Reg} {ext : ExtendType} {shiftAmt : Nat}
    {f : Nat × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true) (hle : shiftAmt ≤ 4)
    (h : (liftFnExtend64 lay st1 rm ext shiftAmt >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ he => liftFnExtend64_ext hvalid hle he) hf

private theorem liftFnExtend32_ext {lay : FrameLayout} {st st1 : FnLiftState}
    {rm : Reg} {ext : ExtendType} {shiftAmt v : Nat}
    (hle : shiftAmt ≤ 4)
    (h : liftFnExtend32 st rm ext shiftAmt = some (v, st1)) : RevOpsExt st st1 :=
  ⟨_, (liftFnExtend32_run (lay := lay) (pl := default) (callees := emptyCalleeEnv) (rb0 := default) (rb := default) hle h).revOps_eq⟩

private theorem bind_extend32 {lay : FrameLayout} {st0 st1 st' : FnLiftState}
    {rm : Reg} {ext : ExtendType} {shiftAmt : Nat}
    {f : Nat × FnLiftState → Option FnLiftState}
    (hle : shiftAmt ≤ 4)
    (h : (liftFnExtend32 st1 rm ext shiftAmt >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ v st2, RevOpsExt st0 st2 → f (v, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state h h0 (fun _ _ he => liftFnExtend32_ext (lay := lay) hle he) hf

private theorem fnWriteWbOpt_ext {st0 st' base : FnLiftState} {wb? : Option (Reg × Nat)}
    (hlift : (match wb? with
      | none => some st0
      | some (wbReg, wbId) => st0.writeGpr wbReg (.ssa wbId .i64)) = some st')
    (hbase : RevOpsExt base st0) :
    RevOpsExt base st' := by
  cases wb? with
  | none => exact some_ext hlift hbase
  | some wbp => exact writeGpr_ext hlift hbase

private theorem applyWbOpt_ext {st st' st0 : FnLiftState} {wb? : Option (Reg × Nat)}
    (hw : applyWbOpt st wb? = some st') (hbase : RevOpsExt st0 st) :
    RevOpsExt st0 st' :=
  fnWriteWbOpt_ext hw hbase

private theorem bind_applyWbOpt {st0 st1 st' : FnLiftState} {wb? : Option (Reg × Nat)}
    {f : FnLiftState → Option FnLiftState}
    (h : (applyWbOpt st1 wb? >>= f) = some st') (h0 : RevOpsExt st0 st1)
    (hf : ∀ st2, RevOpsExt st0 st2 → f st2 = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_st h h0 (fun _ hw => applyWbOpt_ext hw (revOpsExt_refl st1)) hf

private theorem fnWriteGprPair_ext {st0 st' base : FnLiftState} {rt1 rt2 : Reg} {sv1 sv2 : SymVal}
    {wb? : Option (Reg × Nat)}
    (hlift : (do
      let st3 ← match wb? with
        | none => some st0
        | some (wbReg, wbId) =>
            if rt1 == wbReg || rt2 == wbReg then none
            else st0.writeGpr wbReg (.ssa wbId .i64)
      let st4 ← st3.writeGpr rt1 sv1
      st4.writeGpr rt2 sv2) = some st')
    (hbase : RevOpsExt base st0) :
    RevOpsExt base st' := by
  cases wb? with
  | none =>
    dsimp only at hlift
    exact bind_writeGpr hlift hbase fun _ h1 h => writeGpr_ext h h1
  | some wbp =>
    dsimp only at hlift
    exact bind_writeGpr (ite_none_l hlift) hbase fun _ h1 h =>
      bind_writeGpr h h1 fun _ h2 h => writeGpr_ext h h2

private theorem bindCallVRetRegsAux_revOps_eq :
    ∀ {i baseId n : Nat} {st st' : FnLiftState},
      bindCallVRetRegsAux i baseId n st = some st' → st'.revOps = st.revOps
  | _, _, 0, _, _, h => by cases h; rfl
  | i, baseId, n + 1, st, st', h => by
      dsimp only [bindCallVRetRegsAux] at h
      cases hw : st.writeVreg (BitVec.ofNat 5 i) baseId with
      | none => rw [hw] at h; cases h
      | some st1 =>
        rw [hw] at h
        exact (bindCallVRetRegsAux_revOps_eq h).trans (fnWriteVreg_meta hw).1

private theorem bindCallRetRegs_revOps_eq {st st' : FnLiftState} {retBase retCount vretCount : Nat}
    (h : bindCallRetRegs st retBase retCount vretCount = some st') :
    st'.revOps = st.revOps := by
  cases vretCount with
  | zero =>
    rcases retCount with _ | _ | _ | _
    · cases h; rfl
    · dsimp only [bindCallRetRegs] at h; exact (fnWriteGpr_meta h).1
    · dsimp only [bindCallRetRegs] at h
      cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => rw [hw0] at h; cases h
      | some st1 =>
        rw [hw0] at h; dsimp only [bind, Option.bind] at h
        exact (fnWriteGpr_meta h).1.trans (fnWriteGpr_meta hw0).1
    · cases h
  | succ k =>
    dsimp only [bindCallRetRegs] at h
    rcases retCount with _ | _ | _ | _
    · dsimp only [bind, Option.bind] at h
      exact bindCallVRetRegsAux_revOps_eq h
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => rw [hw0] at h; cases h
      | some st1 =>
        rw [hw0] at h; dsimp only [bind, Option.bind] at h
        exact (bindCallVRetRegsAux_revOps_eq h).trans (fnWriteGpr_meta hw0).1
    · cases hw0 : st.writeGpr (.gpr 0#5) (.ssa retBase .i64) with
      | none => rw [hw0] at h; cases h
      | some st1 =>
        rw [hw0] at h; dsimp only [bind, Option.bind] at h
        cases hw1 : st1.writeGpr (.gpr 1#5) (.ssa (retBase + 1) .i64) with
        | none => rw [hw1] at h; cases h
        | some st2 =>
          rw [hw1] at h; dsimp only [bind, Option.bind] at h
          exact (bindCallVRetRegsAux_revOps_eq h).trans
            ((fnWriteGpr_meta hw1).1.trans (fnWriteGpr_meta hw0).1)
    · cases h

private theorem fnFinishCallOp_delta {st st1 st' : FnLiftState} {op : Op}
    {retCount vretCount : Nat} {flavor : AbiFlavor} {preserveDMask : BitVec 8}
    (hf : bindCallRetRegs ((st1.pushCallOp op (retCount + vretCount)).2.clobberForCall flavor preserveDMask)
            st1.nextId retCount vretCount = some st')
    (hbase : RevOpsExt st st1) :
    RevOpsExt st st' := by
  obtain ⟨dPres, hPresRev, _, _, _, _, _, _⟩ :=
    clobberForCall_meta (st1.pushCallOp op (retCount + vretCount)).2 flavor preserveDMask
  obtain ⟨d0, hd0⟩ := hbase
  refine ⟨dPres ++ (op :: d0), ?_⟩
  rw [bindCallRetRegs_revOps_eq hf, hPresRev]
  dsimp only [FnLiftState.pushCallOp]
  rw [hd0, List.append_assoc, List.cons_append]

private theorem fnFinishCall_delta {st st1 st' : FnLiftState} {symId : SymId}
    {argDbs : List Nat} {retCount vretCount : Nat} {flavor : AbiFlavor} {preserveDMask : BitVec 8}
    (hf : bindCallRetRegs ((st1.pushCall symId argDbs retCount vretCount).2.clobberForCall flavor preserveDMask)
            st1.nextId retCount vretCount = some st')
    (hbase : RevOpsExt st st1) :
    RevOpsExt st st' :=
  fnFinishCallOp_delta (op := .call symId argDbs retCount vretCount) hf hbase

/-! ## 2. Stack-Probe Delta Lemmas -/

theorem liftStackProbeStep_delta {lay : FrameLayout} {st st' : FnLiftState} {probeOff : Int}
    (hvalid : lay.checkValid = true)
    (hlift : liftStackProbeStep lay st probeOff = some st') :
    ∃ delta, st'.revOps = delta ++ st.revOps := by
  dsimp only [liftStackProbeStep] at hlift
  have h := ite_none_l hlift
  cases hres : resolveDirectPrivateSlot lay .sp { st with spOff := probeOff } 0#64 8 with
  | some slotId =>
    rw [hres] at h; dsimp only at h
    exact setLoc_ext h (revOpsExt_refl st)
  | none =>
    rw [hres] at h; dsimp only at h
    refine ite_ext h (fun h => some_ext h (revOpsExt_refl st)) (fun h => ?_)
    exact bind_materializeEntrySp hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
      some_ext h (fnDelta_cons _ (fnDelta_cons _ h1))

theorem liftStackProbeLoopAux_delta {lay : FrameLayout} {stepBytes : Nat} :
    ∀ {k : Nat} {st st' : FnLiftState},
      lay.checkValid = true →
      liftStackProbeLoopAux lay stepBytes k st = some st' →
      ∃ delta, st'.revOps = delta ++ st.revOps
  | 0, _, _, _, hlift => by cases hlift; exact ⟨[], rfl⟩
  | k + 1, st, st', hvalid, hlift => by
      dsimp only [liftStackProbeLoopAux] at hlift
      exact bind_st hlift (revOpsExt_refl st)
        (fun _ hs => liftStackProbeStep_delta hvalid hs)
        (fun _ h1 h => revOpsExt_trans h1 (liftStackProbeLoopAux_delta hvalid h))

/-! ## 3. General Lifting Helper Delta Lemmas -/

private theorem liftFnAddSubImmGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : RegWidth} {op : AddSubOp} {rd rn : Reg} {imm12 : BitVec 12} {shift12 : Bool}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnAddSubImmGen lay st w op rd rn imm12 shift12 = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnAddSubImmGen] at hlift
  cases w with
  | W64 =>
    exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
      cases op
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
  | W32 =>
    exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h => by
      cases op
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))

private theorem liftFnAddSubShiftGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : RegWidth} {op : AddSubOp} {rd rn rm : Reg} {sh : ShiftType} {amt : Nat}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnAddSubShiftGen lay st w op rd rn rm sh amt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnAddSubShiftGen] at hlift
  cases w with
  | W64 =>
    exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_readReg64 hvalid h h1 fun _ _ h2 h =>
      bind_shiftImm (lay := lay) h h2 fun _ _ h3 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))
  | W32 =>
    exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
      bind_shiftImm (lay := lay) h h2 fun _ _ h3 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))

private theorem liftFnAddSubExtGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : RegWidth} {op : AddSubOp} {rd rn rm : Reg} {ext : ExtendType} {shiftAmt : Nat}
    (hvalid : lay.checkValid = true) (hle : shiftAmt ≤ 4)
    (hlift : liftFnAddSubExtGen lay st w op rd rn rm ext shiftAmt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnAddSubExtGen] at hlift
  cases w with
  | W64 =>
    exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_extend64 hvalid hle h h1 fun _ _ h2 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h2)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
        · exact writeGpr_ext h (fnDelta_cons _ h2)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
  | W32 =>
    exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_extend32 (lay := lay) hle h h1 fun _ _ h2 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h2)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
        · exact writeGpr_ext h (fnDelta_cons _ h2)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))

private theorem liftFnLogicalShiftGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : RegWidth} {op : LogicalOp} {rd rn rm : Reg} {sh : ShiftType} {amt : Nat}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLogicalShiftGen lay st w op rd rn rm sh amt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLogicalShiftGen] at hlift
  cases w with
  | W64 =>
    exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_readReg64 hvalid h h1 fun _ _ h2 h =>
      bind_shiftImm (lay := lay) h h2 fun _ _ h3 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h3)))
  | W32 =>
    exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
      bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
      bind_shiftImm (lay := lay) h h2 fun _ _ h3 h => by
        cases op
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ h3)
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h3))
        · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h3)))

private theorem liftFnLdrGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rw : RegWidth} {mw : MemWidth} {signed : Bool} {rt : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdrGen lay st rw mw signed rt addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdrGen] at hlift
  exact bind_addrMode hvalid hlift (revOpsExt_refl st) fun _ wb? _ h1 h => by
    cases wb? with
    | none =>
      dsimp only at h
      exact writeGpr_ext h (fnDelta_cons _ h1)
    | some wbp =>
      dsimp only at h
      exact bind_writeGpr (ite_none_l h) (fnDelta_cons _ h1) fun _ h2 h => writeGpr_ext h h2

private theorem liftFnStrGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {mw : MemWidth} {rt : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStrGen lay st mw rt addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStrGen] at hlift
  refine bind_addrMode hvalid hlift (revOpsExt_refl st) fun addrId wb? st1 h1 h => ?_
  cases mw with
  | X64 =>
    dsimp only at h
    exact bind_readReg64OrUndef hvalid h h1 fun _ _ h2 h => by
      cases wb? with
      | none => exact some_ext h (fnDelta_cons _ h2)
      | some _ => exact writeGpr_ext (ite_none_l h) (fnDelta_cons _ h2)
  | W32 | H16 | B8 =>
    dsimp only at h
    exact bind_readReg32OrUndef (lay := lay) h h1 fun _ _ h2 h => by
      cases wb? with
      | none => exact some_ext h (fnDelta_cons _ h2)
      | some _ => exact writeGpr_ext (ite_none_l h) (fnDelta_cons _ h2)

private theorem liftFnLdpGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdpGen lay st rt1 rt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdpGen] at hlift
  exact bind_addrMode hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h =>
    fnWriteGprPair_ext h (fnDelta_cons _ h1)

private theorem liftFnLdpGen32_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdpGen32 lay st rt1 rt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdpGen32] at hlift
  exact bind_addrMode hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h =>
    fnWriteGprPair_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))

private theorem liftFnLdpGenSW_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdpGenSW lay st rt1 rt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdpGenSW] at hlift
  exact bind_addrMode hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h =>
    fnWriteGprPair_ext h
      (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))))

private theorem liftFnStpGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStpGen lay st rt1 rt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStpGen] at hlift
  exact bind_addrMode hvalid hlift (revOpsExt_refl st) fun _ _ _ h1 h =>
    bind_readReg64OrUndef hvalid h h1 fun _ _ h2 h =>
    bind_readReg64OrUndef hvalid h h2 fun _ _ h3 h =>
    fnWriteWbOpt_ext h (fnDelta_cons _ h3)

private theorem liftFnStpGen32_delta {lay : FrameLayout} {st st' : FnLiftState}
    {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStpGen32 lay st rt1 rt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStpGen32] at hlift
  exact bind_readReg32OrUndef (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
    bind_readReg32OrUndef (lay := lay) h (fnDelta_cons _ h1) fun _ _ h2 h =>
    bind_addrMode hvalid h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h2))) fun _ _ _ h3 h =>
    fnWriteWbOpt_ext h (fnDelta_cons _ h3)

private theorem liftFnSimdMemAddr_ext {lay : FrameLayout} {st st' : FnLiftState}
    {rn : Reg} {postIdx : Bool} {rm : VReg} {stepBytes : Nat}
    {addrId : Nat} {wb? : Option (Reg × Nat)}
    (hvalid : lay.checkValid = true)
    (h : liftFnSimdMemAddr lay st rn postIdx rm stepBytes = some (addrId, wb?, st')) :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdMemAddr] at h
  have h := ite_none_l h
  cases hr : st.readReg64 lay rn with
  | none => rw [hr] at h; cases h
  | some p1 =>
    rcases p1 with ⟨baseId, st1⟩
    rw [hr] at h
    have h1 := readReg64_ext hvalid hr
    cases postIdx with
    | false =>
      simp only [bind, Option.bind, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; exact h1
    | true =>
      by_cases hrm : (rm == 31#5) = true
      · simp only [bind, Option.bind, Bool.not_true, Bool.false_eq_true, hrm, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h; exact fnDelta_cons _ (fnDelta_cons _ h1)
      · simp only [bind, Option.bind, Bool.not_true, Bool.false_eq_true,
          Bool.eq_false_iff.mpr hrm, ↓reduceIte] at h
        cases hr2 : st1.readReg64 lay (Reg.fromZRBits rm) with
        | none => rw [hr2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨incId, st2⟩
          simp only [hr2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          exact fnDelta_cons _ (revOpsExt_trans h1 (readReg64_ext hvalid hr2))

private theorem bind_simdMemAddr {lay : FrameLayout} {st0 st1 st' : FnLiftState}
    {rn : Reg} {postIdx : Bool} {rm : VReg} {stepBytes : Nat}
    {f : Nat × Option (Reg × Nat) × FnLiftState → Option FnLiftState}
    (hvalid : lay.checkValid = true)
    (h : (liftFnSimdMemAddr lay st1 rn postIdx rm stepBytes >>= f) = some st')
    (h0 : RevOpsExt st0 st1)
    (hf : ∀ addrId wb? st2, RevOpsExt st0 st2 → f (addrId, wb?, st2) = some st' → RevOpsExt st0 st') :
    RevOpsExt st0 st' :=
  bind_state3 h h0 (fun _ _ _ ha => liftFnSimdMemAddr_ext hvalid ha) hf

private theorem liftFnSimdLdSt1Multi_delta {lay : FrameLayout} {st st' : FnLiftState}
    {isLoad q : Bool} {nregs : Nat} {rn : Reg} {postIdx : Bool} {rm vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLdSt1Multi lay st isLoad q nregs rn postIdx rm vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLdSt1Multi] at hlift
  refine bind_simdMemAddr hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h => ?_
  refine ite_ext h (fun h => ?_) (fun h => ?_)
  · refine bind_applyWbOpt h (fnDelta_cons _ h1) fun _ h2 h => ?_
    rcases nregs with _ | _ | _ | _ | _
    · dsimp only at h
      exact bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
        bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5
    · dsimp only at h; exact writeVreg_ext h h2
    · dsimp only at h; exact bind_writeVreg h h2 fun _ h3 h => writeVreg_ext h h3
    · dsimp only at h; exact bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h => writeVreg_ext h h4
    · dsimp only at h
      exact bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
        bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5
  · rcases nregs with _ | _ | _ | _ | _ <;> dsimp only at h
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ h1)
    · exact bind_val h fun _ h => bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ h1)
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ h1)
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ h1)
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ h1)

private theorem liftFnSimdLdStMulti_delta {lay : FrameLayout} {st st' : FnLiftState}
    {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Reg} {postIdx : Bool} {rm vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLdStMulti lay st isLoad q size selem rn postIdx rm vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLdStMulti] at hlift
  refine bind_simdMemAddr hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h => ?_
  refine ite_ext h (fun h => ?_) (fun h => ?_)
  · rcases selem with _ | _ | _ | _ | _ <;> dsimp only at h
    · exact bind_applyWbOpt h
        (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
        fun _ h2 h => bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
          bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5
    · exact bind_applyWbOpt h
        (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
        fun _ h2 h => bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
          bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5
    · exact bind_applyWbOpt h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))) fun _ h2 h =>
        bind_writeVreg h h2 fun _ h3 h => writeVreg_ext h h3
    · exact bind_applyWbOpt h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))
        fun _ h2 h => bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h => writeVreg_ext h h4
    · exact bind_applyWbOpt h
        (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
        fun _ h2 h => bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
          bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5
  · rcases selem with _ | _ | _ | _ | _ <;> dsimp only at h
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))
    · exact bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))

private theorem liftFnSimdLd1r_delta {lay : FrameLayout} {st st' : FnLiftState}
    {q : Bool} {size : BitVec 2} {rn : Reg} {postIdx : Bool} {rm vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLd1r lay st q size rn postIdx rm vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLd1r] at hlift
  exact bind_simdMemAddr hvalid hlift (revOpsExt_refl st) fun _ _ _ h1 h =>
    bind_applyWbOpt h (fnDelta_cons _ (fnDelta_cons _ h1)) fun _ h2 h =>
      writeVreg_ext h h2

private theorem liftFnSimdLd4r_delta {lay : FrameLayout} {st st' : FnLiftState}
    {q : Bool} {size : BitVec 2} {rn : Reg} {postIdx : Bool} {rm vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLd4r lay st q size rn postIdx rm vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLd4r] at hlift
  refine bind_simdMemAddr hvalid hlift (revOpsExt_refl st) fun _ _ _ h1 h => ?_
  have hfin : ∀ {st2 : FnLiftState} {rawIds : List Nat} {wb? : Option (Reg × Nat)},
      (let p0 := emitMany st2 (.simdLd4rLane q size 0) rawIds
       let p1 := emitMany p0.2 (.simdLd4rLane q size 1) rawIds
       let p2 := emitMany p1.2 (.simdLd4rLane q size 2) rawIds
       let p3 := emitMany p2.2 (.simdLd4rLane q size 3) rawIds
       do
         let st4 ← applyWbOpt p3.2 wb?
         let s4 ← st4.writeVreg vt p0.1
         let s5 ← s4.writeVreg (vt + 1#5) p1.1
         let s6 ← s5.writeVreg (vt + 2#5) p2.1
         s6.writeVreg (vt + 3#5) p3.1) = some st' →
      RevOpsExt st st2 → RevOpsExt st st' := fun hf h2 =>
    bind_applyWbOpt hf (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h2))))
      fun _ h3 hf => bind_writeVreg hf h3 fun _ h4 hf => bind_writeVreg hf h4 fun _ h5 hf =>
        bind_writeVreg hf h5 fun _ h6 hf => writeVreg_ext hf h6
  rcases size with ⟨⟨val, hlt⟩⟩
  rcases val with _ | _ | _ | _ | _
  · exact hfin h (fnDelta_cons _ h1)
  · exact hfin h (fnDelta_cons _ h1)
  · exact hfin h (fnDelta_cons _ h1)
  · exact hfin h (fnDelta_cons _ h1)
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 _))

private theorem liftFnSimdLdSt1Single_delta {lay : FrameLayout} {st st' : FnLiftState}
    {isLoad q postIdx : Bool} {rm : VReg} {opcode : BitVec 3} {sBit : Bool}
    {size : BitVec 2} {rn : Reg} {vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLdSt1Single lay st isLoad q postIdx rm opcode sBit size rn vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLdSt1Single] at hlift
  refine bind_simdMemAddr hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h => ?_
  refine ite_ext h (fun h => ?_) (fun h => ?_)
  · exact bind_val h fun _ h =>
      bind_applyWbOpt h (fnDelta_cons _ (fnDelta_cons _ h1)) fun _ h2 h => writeVreg_ext h h2
  · exact bind_val h fun _ h => applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))

private theorem liftFnSimdLdStSingle_delta {lay : FrameLayout} {st st' : FnLiftState}
    {isLoad q postIdx : Bool} {selem : Nat} {rm : VReg} {scale : BitVec 2} {sBit : Bool}
    {size : BitVec 2} {rn : Reg} {vt : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnSimdLdStSingle lay st isLoad q postIdx selem rm scale sBit size rn vt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnSimdLdStSingle] at hlift
  refine bind_simdMemAddr hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ _ h1 h => ?_
  refine ite_ext h (fun h => ?_) (fun h => ?_)
  · refine ite_ext h (fun h => ?_) (fun h => ?_)
    · exact bind_val h fun _ h => bind_val h fun _ h =>
        bind_applyWbOpt h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))) fun _ h2 h =>
          bind_writeVreg h h2 fun _ h3 h => writeVreg_ext h h3
    · refine bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h => ?_
      generalize Arm64.simdLdStSingleWidth scale size = msz at h
      cases msz <;>
        (dsimp only at h
         exact bind_applyWbOpt h
           (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))
           fun _ h2 h => bind_writeVreg h h2 fun _ h3 h => bind_writeVreg h h3 fun _ h4 h =>
             bind_writeVreg h h4 fun _ h5 h => writeVreg_ext h h5)
  · refine ite_ext h (fun h => ?_) (fun h => ?_)
    · exact bind_val h fun _ h => bind_val h fun _ h =>
        applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
    · refine bind_val h fun _ h => bind_val h fun _ h =>
        bind_val h fun _ h => bind_val h fun _ h => ?_
      generalize Arm64.simdLdStSingleWidth scale size = msz at h
      cases msz
      · dsimp only at h; exact applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · dsimp only at h; exact applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · dsimp only at h; exact applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · dsimp only at h; exact applyWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))

private theorem liftFnLdrSimdGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdrSimdGen lay st sz vt addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdrSimdGen] at hlift
  refine bind_addrMode hvalid hlift (revOpsExt_refl st) fun _ wb? _ h1 h => ?_
  have hfin : ∀ {vId : Nat} {s2 : FnLiftState},
      (do
        let st3 ← match wb? with
          | none => some s2
          | some (wbReg, wbId) => s2.writeGpr wbReg (.ssa wbId .i64)
        st3.writeVreg vt vId) = some st' →
      RevOpsExt st s2 → RevOpsExt st st' := by
    intro vId s2 hf h2
    cases wb? with
    | none => dsimp only at hf; exact writeVreg_ext hf h2
    | some _ => dsimp only at hf; exact bind_writeGpr hf h2 fun _ h3 hf => writeVreg_ext hf h3
  cases sz <;> dsimp only at h
  · exact hfin h (fnDelta_cons _ (fnDelta_cons _ h1))
  · exact hfin h (fnDelta_cons _ (fnDelta_cons _ h1))
  · exact hfin h (fnDelta_cons _ (fnDelta_cons _ h1))
  · exact hfin h (fnDelta_cons _ h1)
  · exact hfin h (fnDelta_cons _ h1)

private theorem liftFnStrSimdGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStrSimdGen lay st sz vt addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStrSimdGen] at hlift
  exact bind_addrMode hvalid hlift (revOpsExt_refl st) fun _ _ _ h1 h =>
    bind_val h fun _ h => by
      cases sz <;> dsimp only at h
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ h1)
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ h1)

private theorem liftFnLdpSimdGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLdpSimdGen lay st sz vt1 vt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLdpSimdGen] at hlift
  refine bind_addrMode hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ wb? _ h1 h => ?_
  have hfin : ∀ {v1 v2 : Nat} {s2 : FnLiftState},
      (do
        let st3 ← match wb? with
          | none => some s2
          | some (wbReg, wbId) => s2.writeGpr wbReg (.ssa wbId .i64)
        let st4 ← st3.writeVreg vt1 v1
        st4.writeVreg vt2 v2) = some st' →
      RevOpsExt st s2 → RevOpsExt st st' := by
    intro v1 v2 s2 hf h2
    cases wb? with
    | none =>
      dsimp only at hf
      exact bind_st hf h2 (fun _ hs => some_ext hs (revOpsExt_refl s2)) fun _ h3 hf =>
        bind_writeVreg hf h3 fun _ h4 hf => writeVreg_ext hf h4
    | some _ =>
      dsimp only at hf
      exact bind_writeGpr hf h2 fun _ h3 hf =>
        bind_writeVreg hf h3 fun _ h4 hf => writeVreg_ext hf h4
  cases sz <;> dsimp only at h
  · cases h
  · cases h
  · exact hfin h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))))
  · exact hfin h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
  · exact hfin h (fnDelta_cons _ h1)

private theorem liftFnStpSimdGen_delta {lay : FrameLayout} {st st' : FnLiftState}
    {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStpSimdGen lay st sz vt1 vt2 addr = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStpSimdGen] at hlift
  exact bind_addrMode hvalid hlift (revOpsExt_refl st) fun _ _ _ h1 h =>
    bind_val h fun _ h => bind_val h fun _ h => by
      cases sz <;> dsimp only at h
      · cases h
      · cases h
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))))))
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
      · exact fnWriteWbOpt_ext h (fnDelta_cons _ h1)

private theorem liftFnLoadAtomic_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : MemWidth} {rn rt : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnLoadAtomic lay st w rn rt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnLoadAtomic] at hlift
  exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
    writeGpr_ext h (fnDelta_cons _ h1)

private theorem liftFnStoreAtomic_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : MemWidth} {rn rt : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStoreAtomic lay st w rn rt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStoreAtomic] at hlift
  exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
    cases w with
    | X64 => dsimp only at h; exact bind_readReg64 hvalid h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
    | B8 | H16 | W32 => dsimp only at h; exact bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)

private theorem liftFnAtomicRmw_delta {lay : FrameLayout} {st st' : FnLiftState}
    {op : AtomicOp} {w : MemWidth} {rs rn rt : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnAtomicRmw lay st op w rs rn rt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnAtomicRmw] at hlift
  exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
    cases w with
    | X64 => dsimp only at h; exact bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | B8 | H16 | W32 => dsimp only at h; exact bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)

private theorem liftFnCas_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : MemWidth} {rs rn rt : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnCas lay st w rs rn rt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnCas] at hlift
  exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
    cases w with
    | X64 =>
      dsimp only at h
      exact bind_readReg64 hvalid h h1 fun _ _ h2 h =>
        bind_readReg64 hvalid h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | B8 | H16 | W32 =>
      dsimp only at h
      exact bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
        bind_readReg32 (lay := lay) h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)

private theorem liftFnStxr_delta {lay : FrameLayout} {st st' : FnLiftState}
    {w : MemWidth} {ws rn rt : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnStxr lay st w ws rn rt = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnStxr] at hlift
  exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
    cases w with
    | X64 => dsimp only at h; exact bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | B8 | H16 | W32 => dsimp only at h; exact bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)

private theorem liftReadStackArgScalar_delta {st st' : FnLiftState} {rw : RegWidth} {mw : MemWidth}
    {signed : Bool} {rt : Reg} {id byteOff : Nat}
    (hlift : liftReadStackArgScalar st rw mw signed rt id byteOff = some st') :
    RevOpsExt st st' := by
  dsimp only [liftReadStackArgScalar] at hlift
  have hbase : RevOpsExt st (if byteOff == 0 then (id, st) else st.emit1 (.lsr64Imm (byteOff * 8)) id).2 := by
    split
    · exact revOpsExt_refl st
    · exact fnDelta_cons _ (revOpsExt_refl st)
  cases rw with
  | W64 =>
    cases mw with
    | X64 => dsimp only at hlift; exact writeGpr_ext hlift hbase
    | W32 =>
      cases signed <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))
    | H16 =>
      cases signed <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ hbase)
      · exact writeGpr_ext hlift (fnDelta_cons _ hbase)
    | B8 =>
      cases signed <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ hbase)
      · exact writeGpr_ext hlift (fnDelta_cons _ hbase)
  | W32 =>
    cases mw with
    | X64 | W32 => dsimp only at hlift; exact writeGpr_ext hlift (fnDelta_cons _ hbase)
    | H16 =>
      cases signed <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))
    | B8 =>
      cases signed <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))
      · exact writeGpr_ext hlift (fnDelta_cons _ (fnDelta_cons _ hbase))

/-! ## 4. Per-Instruction Helper Delta Lemmas -/

private theorem vreg1_ext {st st' : FnLiftState} {op : PureOp} {rn rd : VReg}
    (h : (do let vnId ← st.readVreg rn; let (resId, st1) := st.emit1 op vnId; st1.writeVreg rd resId) = some st') :
    RevOpsExt st st' :=
  bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))

private theorem vreg2_ext {st st' : FnLiftState} {op : PureOp} {rn rm rd : VReg}
    (h : (do let vnId ← st.readVreg rn; let vmId ← st.readVreg rm; let (resId, st1) := st.emit2 op vnId vmId; st1.writeVreg rd resId) = some st') :
    RevOpsExt st st' :=
  bind_val h fun _ h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))

private theorem vreg3_ext {st st' : FnLiftState} {op : PureOp} {rn rm rd : VReg}
    (h : (do let vnId ← st.readVreg rn; let vmId ← st.readVreg rm; let vdId ← st.readVreg rd; let (resId, st1) := st.emit3 op vnId vmId vdId; st1.writeVreg rd resId) = some st') :
    RevOpsExt st st' :=
  bind_val h fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
    writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))

private theorem liftFnFmovGprVec_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {sf : Bool} {ftype rmode : BitVec 2} {opcode : BitVec 3} {rn rd : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .fmovGprVec sf ftype rmode opcode rn rd, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  refine ite_ext hlift (fun h => bind_val h fun _ h => writeGpr_ext h (fnDelta_cons _ (revOpsExt_refl st))) fun h =>
    ite_ext h (fun h => bind_val h fun _ h => writeGpr_ext h (fnDelta_cons _ (revOpsExt_refl st))) fun h =>
    ite_ext h (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeVreg_ext h (fnDelta_cons _ h1)) fun h =>
    ite_ext h (fun h => bind_val h fun _ h => writeGpr_ext h (fnDelta_cons _ (revOpsExt_refl st))) fun h =>
    ite_ext h (fun h => bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => writeVreg_ext h (fnDelta_cons _ h1)) fun h =>
      bind_val (ite_none_r h) fun _ h =>
        bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeVreg_ext h (fnDelta_cons _ h1)

private theorem liftFnSimdImmShift_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {q op : Bool} {immh : BitVec 4} {immb : BitVec 3} {opc : BitVec 5} {rn rd : VReg}
    (hlift : liftFnInst lay st { inst := .simdImmShift q op immh immb opc rn rd, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  refine ite_ext hlift (fun h => ?_) (fun h => ?_)
  · cases hm : evalSimdMoviImm? q op immh immb opc rn with
    | some c128 =>
      rw [hm] at h; dsimp only at h
      exact writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))
    | none =>
      rw [hm] at h; dsimp only at h
      exact bind_val (ite_none_r h) fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))
  · exact ite_ext (ite_none_l h)
      (fun h => bind_val h fun _ h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st)))
      (fun h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st)))

private theorem liftFnSimdInsDup_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : VReg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .simdInsDup q op imm5 imm4 rn rd, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  refine ite_ext hlift
    (fun h => bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => writeVreg_ext h (fnDelta_cons _ h1))
    fun h =>
      ite_ext (ite_none_l h)
        (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeVreg_ext h (fnDelta_cons _ h1))
        fun h =>
          ite_ext h (fun h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st)))
            fun h =>
              ite_ext h
                (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
                  bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ h1))
                fun h =>
                  ite_ext h (fun h => bind_val h fun _ h => writeGpr_ext h (fnDelta_cons _ (revOpsExt_refl st)))
                    fun h =>
                      ite_ext h (fun h => bind_val h fun _ h => writeGpr_ext h (fnDelta_cons _ (revOpsExt_refl st)))
                        fun h =>
                          bind_val (ite_none_r h) fun _ h => bind_val h fun _ h =>
                            writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))

private theorem liftFnLdrSimdInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    {stackArgs : List (Option Nat)}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .ldrSimd sz vt addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases sz with
  | D64 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none =>
        rw [hres] at hlift; dsimp only at hlift
        cases hsa : resolveDirectStackArg lay rn st imm 8 with
        | none => rw [hsa] at hlift; exact liftFnLdrSimdGen_delta hvalid hlift
        | some p =>
          rcases p with ⟨sIdx, bOff⟩; rw [hsa] at hlift
          cases bOff with
          | zero =>
            exact bind_val hlift fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st))
          | succ _ => exact liftFnLdrSimdGen_delta hvalid hlift
      | some slotId =>
        rw [hres] at hlift; dsimp only at hlift
        cases hr : readPrivateSlot64 st slotId with
        | none => rw [hr] at hlift; cases hlift
        | some sv =>
          rw [hr] at hlift
          cases sv with
          | savedD c => dsimp only at hlift; exact some_ext (ite_none_r hlift) (revOpsExt_refl st)
          | _ => cases hlift
    | PostIndex rn imm =>
      cases rn with
      | sp =>
        dsimp only at hlift
        refine bind_val hlift fun slotId h => ?_
        cases hr : readPrivateSlot64 st slotId with
        | none => rw [hr] at h; cases h
        | some sv =>
          rw [hr] at h
          cases sv with
          | savedD c => dsimp only at h; exact some_ext (ite_none_l (ite_none_l h)) (revOpsExt_refl st)
          | _ => cases h
      | _ => exact liftFnLdrSimdGen_delta hvalid hlift
    | _ => exact liftFnLdrSimdGen_delta hvalid hlift
  | Q128 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hsa : resolveDirectStackArgPair lay rn st imm with
      | none => rw [hsa] at hlift; exact liftFnLdrSimdGen_delta hvalid hlift
      | some p =>
        rw [hsa] at hlift; dsimp only at hlift
        exact bind_val hlift fun _ h => bind_val h fun _ h =>
          writeVreg_ext h (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st)))
    | _ => exact liftFnLdrSimdGen_delta hvalid hlift
  | _ => exact liftFnLdrSimdGen_delta hvalid hlift

private theorem liftFnStrSimdInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .strSimd sz vt addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases sz with
  | D64 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none => rw [hres] at hlift; exact liftFnStrSimdGen_delta hvalid hlift
      | some slotId =>
        rw [hres] at hlift; dsimp only at hlift
        cases hof : SimdCalleeReg.ofVReg? vt with
        | none => rw [hof] at hlift; cases hlift
        | some c => rw [hof] at hlift; dsimp only at hlift; exact setLoc_ext (ite_none_r hlift) (revOpsExt_refl st)
    | PreIndex rn imm =>
      cases rn with
      | sp =>
        dsimp only at hlift
        refine bind_val (ite_none_l hlift) fun _ h => ?_
        cases hof : SimdCalleeReg.ofVReg? vt with
        | none => rw [hof] at h; cases h
        | some c => rw [hof] at h; dsimp only at h; exact setLoc_ext (ite_none_r h) (revOpsExt_refl st)
      | _ => exact liftFnStrSimdGen_delta hvalid hlift
    | _ => exact liftFnStrSimdGen_delta hvalid hlift
  | _ => exact liftFnStrSimdGen_delta hvalid hlift

private theorem liftFnLdpSimdInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .ldpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases sz with
  | D64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      have h := ite_none_l hlift
      cases hres : resolveDirectPrivateSlotPair lay rn st imm with
      | none => rw [hres] at h; exact liftFnLdpSimdGen_delta hvalid h
      | some p =>
        rcases p with ⟨s1, s2⟩; rw [hres] at h; dsimp only at h
        cases hr1 : readPrivateSlot64 st s1 with
        | none => rw [hr1] at h; cases h
        | some sv1 =>
          rw [hr1] at h
          cases sv1 with
          | savedD c1 =>
            cases hr2 : readPrivateSlot64 st s2 with
            | none => rw [hr2] at h; cases h
            | some sv2 =>
              rw [hr2] at h
              cases sv2 with
              | savedD c2 => dsimp only at h; exact some_ext (ite_none_r h) (revOpsExt_refl st)
              | _ => cases h
          | _ => cases h
    | PostIndex rn imm =>
      cases rn with
      | sp =>
        dsimp only at hlift
        refine bind_val (ite_none_l hlift) fun p h => ?_
        rcases p with ⟨s1, s2⟩
        cases hr1 : readPrivateSlot64 st s1 with
        | none => rw [hr1] at h; cases h
        | some sv1 =>
          rw [hr1] at h
          cases sv1 with
          | savedD c1 =>
            cases hr2 : readPrivateSlot64 st s2 with
            | none => rw [hr2] at h; cases h
            | some sv2 =>
              rw [hr2] at h
              cases sv2 with
              | savedD c2 => dsimp only at h; exact some_ext (ite_none_l (ite_none_l h)) (revOpsExt_refl st)
              | _ => cases h
          | _ => cases h
      | _ => exact liftFnLdpSimdGen_delta hvalid hlift
    | _ => exact liftFnLdpSimdGen_delta hvalid hlift
  | _ => exact liftFnLdpSimdGen_delta hvalid hlift

private theorem liftFnStpSimdInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .stpSimd sz vt1 vt2 addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases sz with
  | D64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlotPair lay rn st imm with
      | none => rw [hres] at hlift; exact liftFnStpSimdGen_delta hvalid hlift
      | some p =>
        rw [hres] at hlift; dsimp only at hlift
        cases hof1 : SimdCalleeReg.ofVReg? vt1 with
        | none => rw [hof1] at hlift; cases hlift
        | some c1 =>
          rw [hof1] at hlift
          cases hof2 : SimdCalleeReg.ofVReg? vt2 with
          | none => rw [hof2] at hlift; cases hlift
          | some c2 =>
            rw [hof2] at hlift; dsimp only at hlift
            exact bind_setLoc (ite_none_r hlift) (revOpsExt_refl st) fun _ h1 h => setLoc_ext h h1
    | PreIndex rn imm =>
      cases rn with
      | sp =>
        dsimp only at hlift
        refine bind_val (ite_none_l hlift) fun p h => ?_
        cases hof1 : SimdCalleeReg.ofVReg? vt1 with
        | none => rw [hof1] at h; cases h
        | some c1 =>
          rw [hof1] at h
          cases hof2 : SimdCalleeReg.ofVReg? vt2 with
          | none => rw [hof2] at h; cases h
          | some c2 =>
            rw [hof2] at h; dsimp only at h
            exact bind_setLoc (ite_none_r h) (revOpsExt_refl st) fun _ h1 h => setLoc_ext h h1
      | _ => exact liftFnStpSimdGen_delta hvalid hlift
    | _ => exact liftFnStpSimdGen_delta hvalid hlift
  | _ => exact liftFnStpSimdGen_delta hvalid hlift

private theorem liftFnLdrInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {rw_ : RegWidth} {mw : MemWidth} {signed : Bool} {rt : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .ldr rw_ mw signed rt addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  have hstackLdr : ∀ (rn : Reg) (imm : BitVec 64),
      (match resolveDirectStackArg lay rn st imm mw.bytes with
       | some (slotIdx, byteOff) => do
           let id ← (stackArgs[slotIdx]?).join
           liftReadStackArgScalar st rw_ mw signed rt id byteOff
       | none => liftFnLdrGen lay st rw_ mw signed rt addr) = some st' →
      RevOpsExt st st' := by
    intro rn imm hcase
    cases hsa : resolveDirectStackArg lay rn st imm mw.bytes with
    | none => rw [hsa] at hcase; exact liftFnLdrGen_delta hvalid hcase
    | some p =>
      rw [hsa] at hcase; dsimp only at hcase
      exact bind_val hcase fun _ h => liftReadStackArgScalar_delta h
  cases rw_ with
  | W32 =>
    cases mw with
    | B8 | H16 | X64 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm => exact hstackLdr rn imm hlift
      | _ => exact liftFnLdrGen_delta hvalid hlift
    | W32 =>
      cases signed with
      | true =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm => exact hstackLdr rn imm hlift
        | _ => exact liftFnLdrGen_delta hvalid hlift
      | false =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only at hlift
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | none => rw [hres] at hlift; exact hstackLdr rn imm hlift
          | some slotId =>
            rw [hres] at hlift; dsimp only at hlift
            cases hsl : (st.slots[slotId]?).join with
            | none => rw [hsl] at hlift; cases hlift
            | some sv =>
              rw [hsl] at hlift
              cases sv with
              | ssa id ty =>
                cases ty with
                | i32 => dsimp only at hlift; exact writeGpr_ext hlift (revOpsExt_refl st)
                | _ => cases hlift
              | _ => cases hlift
        | _ => exact liftFnLdrGen_delta hvalid hlift
  | W64 =>
    cases mw with
    | B8 | H16 | W32 =>
      cases addr with
      | Offset rn imm | UnscaledOffset rn imm => exact hstackLdr rn imm hlift
      | _ => exact liftFnLdrGen_delta hvalid hlift
    | X64 =>
      cases signed with
      | true =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm => exact hstackLdr rn imm hlift
        | _ => exact liftFnLdrGen_delta hvalid hlift
      | false =>
        cases addr with
        | Offset rn imm | UnscaledOffset rn imm =>
          dsimp only at hlift
          cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
          | none => rw [hres] at hlift; exact hstackLdr rn imm hlift
          | some slotId =>
            rw [hres] at hlift; dsimp only at hlift
            exact bind_val hlift fun _ h => writeGpr_ext h (revOpsExt_refl st)
        | PostIndex rn imm =>
          cases rn with
          | gpr _ | xzr => exact liftFnLdrGen_delta hvalid hlift
          | sp =>
            dsimp only at hlift
            exact bind_val hlift fun _ h => bind_val h fun _ h =>
              writeGpr_ext (ite_none_l h) (revOpsExt_refl st)
        | _ => exact liftFnLdrGen_delta hvalid hlift

private theorem liftFnStrInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {mw : MemWidth} {rt : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .str mw rt addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases mw with
  | B8 | H16 => exact liftFnStrGen_delta hvalid hlift
  | W32 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none => rw [hres] at hlift; exact liftFnStrGen_delta hvalid hlift
      | some slotId =>
        rw [hres] at hlift; dsimp only at hlift
        exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h => setLoc_ext h h1
    | _ => exact liftFnStrGen_delta hvalid hlift
  | X64 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none => rw [hres] at hlift; exact liftFnStrGen_delta hvalid hlift
      | some slotId =>
        rw [hres] at hlift; dsimp only at hlift
        exact bind_readRegSymForSlot64 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h => setLoc_ext h h1
    | PreIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact liftFnStrGen_delta hvalid hlift
      | sp =>
        dsimp only at hlift
        have h := ite_none_l hlift
        cases hres : resolveDirectPrivateSlot lay .sp { st with spOff := st.spOff + imm.toInt } 0#64 8 with
        | none =>
          rw [hres] at h; dsimp only at h
          exact bind_materializeEntrySp hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg64 hvalid h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
        | some slotId =>
          rw [hres] at h; dsimp only at h
          exact bind_readRegSymForSlot64 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => setLoc_ext h h1
    | PostIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact liftFnStrGen_delta hvalid hlift
      | sp =>
        dsimp only at hlift
        have h := ite_none_l hlift
        cases hres : resolveDirectPrivateSlot lay .sp st 0#64 8 with
        | none =>
          rw [hres] at h; dsimp only at h
          exact bind_materializeEntrySp hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg64 hvalid h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
        | some slotId =>
          rw [hres] at h; dsimp only at h
          exact bind_readRegSymForSlot64 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => setLoc_ext h h1
    | _ => exact liftFnStrGen_delta hvalid hlift

private theorem liftFnStpInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {w : RegWidth} {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .stp w rt1 rt2 addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases w with
  | W32 =>
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
      exact liftFnStpGen32_delta hvalid hlift
    | _ => cases hlift
  | W64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
      | none => rw [hpair] at hlift; exact liftFnStpGen_delta hvalid hlift
      | some sp =>
        rw [hpair] at hlift; dsimp only at hlift
        exact bind_readRegSymForSlot64 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readRegSymForSlot64 (lay := lay) h h1 fun _ _ h2 h =>
          bind_setLoc h h2 fun _ h3 h => setLoc_ext h h3
    | PreIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact liftFnStpGen_delta hvalid hlift
      | sp =>
        dsimp only at hlift
        exact bind_val (ite_none_l hlift) fun _ h =>
          bind_readRegSymForSlot64 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readRegSymForSlot64 (lay := lay) h h1 fun _ _ h2 h =>
          bind_setLoc h h2 fun _ h3 h => setLoc_ext h h3
    | UnscaledOffset _ _ | PostIndex _ _ => exact liftFnStpGen_delta hvalid hlift
    | _ => cases hlift

private theorem liftFnLdpInst_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {w : RegWidth} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .ldp w signed rt1 rt2 addr, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases w with
  | W32 =>
    cases signed with
    | true => cases hlift
    | false =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        have h := ite_none_l hlift
        cases hsa : resolveDirectStackArg lay rn st imm 8 with
        | none => rw [hsa] at h; exact liftFnLdpGen32_delta hvalid h
        | some p =>
          rcases p with ⟨sIdx, bOff⟩; rw [hsa] at h
          cases bOff with
          | zero =>
            exact bind_val h fun _ h =>
              bind_writeGpr h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st))))
                fun _ h1 h => writeGpr_ext h h1
          | succ _ => exact liftFnLdpGen32_delta hvalid h
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
        exact liftFnLdpGen32_delta hvalid hlift
      | _ => cases hlift
  | W64 =>
    cases signed with
    | true =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        have h := ite_none_l hlift
        cases hsa : resolveDirectStackArg lay rn st imm 8 with
        | none => rw [hsa] at h; exact liftFnLdpGenSW_delta hvalid h
        | some p =>
          rcases p with ⟨sIdx, bOff⟩; rw [hsa] at h
          cases bOff with
          | zero =>
            exact bind_val h fun _ h =>
              bind_writeGpr h
                (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st))))))
                fun _ h1 h => writeGpr_ext h h1
          | succ _ => exact liftFnLdpGenSW_delta hvalid h
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
        exact liftFnLdpGenSW_delta hvalid hlift
      | _ => cases hlift
    | false =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        have h := ite_none_l hlift
        cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
        | none =>
          rw [hpair] at h; dsimp only at h
          cases hsa : resolveDirectStackArgPair lay rn st imm with
          | none => rw [hsa] at h; exact liftFnLdpGen_delta hvalid h
          | some _ =>
            rw [hsa] at h; dsimp only at h
            exact bind_val h fun _ h => bind_val h fun _ h =>
              bind_writeGpr h (revOpsExt_refl st) fun _ h1 h => writeGpr_ext h h1
        | some _ =>
          rw [hpair] at h; dsimp only at h
          exact bind_val h fun _ h => bind_val h fun _ h =>
            bind_writeGpr h (revOpsExt_refl st) fun _ h1 h => writeGpr_ext h h1
      | PostIndex rn imm =>
        cases rn with
        | gpr _ | xzr => exact liftFnLdpGen_delta hvalid hlift
        | sp =>
          dsimp only at hlift
          exact bind_val (ite_none_l hlift) fun _ h =>
            bind_val h fun _ h => bind_val h fun _ h =>
            bind_writeGpr (ite_none_l h) (revOpsExt_refl st) fun _ h1 h => writeGpr_ext h h1
      | UnscaledOffset _ _ | PreIndex _ _ => exact liftFnLdpGen_delta hvalid hlift
      | _ => cases hlift

private theorem liftFnDataProc3_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {w : RegWidth} {op : DataProc3Op} {rd rn rm ra : Reg}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .dataProc3 w op rd rn rm ra, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases w with
  | W64 =>
    cases op with
    | MADD =>
      cases ra with
      | xzr =>
        dsimp only at hlift
        exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
      | gpr _ | sp =>
        dsimp only at hlift
        exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg64 hvalid h h1 fun _ _ h2 h =>
          bind_readReg64 hvalid h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | MSUB =>
      dsimp only at hlift
      exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg64 hvalid h h1 fun _ _ h2 h =>
        bind_readReg64 hvalid h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | UMADDL | UMSUBL | SMADDL | SMSUBL =>
      dsimp only at hlift
      exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
        bind_readReg64 hvalid h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | UMULH | SMULH =>
      dsimp only at hlift
      exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
  | W32 =>
    cases op with
    | MADD =>
      cases ra with
      | xzr =>
        dsimp only at hlift
        exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
      | gpr _ | sp =>
        dsimp only at hlift
        exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
          bind_readReg32 (lay := lay) h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | MSUB =>
      dsimp only at hlift
      exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg32 (lay := lay) h h1 fun _ _ h2 h =>
        bind_readReg32 (lay := lay) h h2 fun _ _ h3 h => writeGpr_ext h (fnDelta_cons _ h3)
    | UMADDL | UMSUBL | SMADDL | SMSUBL | UMULH | SMULH => cases hlift

private theorem liftFnBitfield_delta {lay : FrameLayout} {st st' : FnLiftState}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {w : RegWidth} {op : BitfieldOp} {rd rn : Reg} {immr imms : Nat}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := .bitfield w op rd rn immr imms, reloc := .none } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases w with
  | W64 =>
    cases op with
    | BFM =>
      dsimp only at hlift
      exact bind_readReg64 hvalid (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | UBFM =>
      dsimp only at hlift
      exact ite_ext hlift
        (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
        fun h => ite_ext h
          (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
          fun h => bind_readReg64 hvalid (ite_none_r h) (revOpsExt_refl st) fun _ _ h1 h =>
            writeGpr_ext h (fnDelta_cons _ h1)
    | SBFM =>
      dsimp only at hlift
      exact ite_ext hlift
        (fun h => bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
        fun h => bind_readReg64 hvalid (ite_none_r h) (revOpsExt_refl st) fun _ _ h1 h =>
          writeGpr_ext h (fnDelta_cons _ h1)
  | W32 =>
    cases op with
    | BFM =>
      dsimp only at hlift
      exact bind_readReg32 (lay := lay) (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | UBFM =>
      dsimp only at hlift
      refine ite_ext hlift
        (fun h => bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
        fun h => ite_ext h
          (fun h => bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
          fun h => ite_ext h (fun h => ?_)
            fun h => bind_readReg32 (lay := lay) (ite_none_r h) (revOpsExt_refl st) fun _ _ h1 h =>
              writeGpr_ext h (fnDelta_cons _ h1)
      refine bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun rnId st1 h1 h => ?_
      have h2 : RevOpsExt st (if immr == 0 then (rnId, st1) else st1.emit1 (.lsr32Imm immr) rnId).2 := by
        split
        · exact h1
        · exact fnDelta_cons _ h1
      exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
    | SBFM =>
      dsimp only at hlift
      exact ite_ext hlift
        (fun h => bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1))
        fun h => bind_readReg32 (lay := lay) (ite_none_r h) (revOpsExt_refl st) fun _ _ h1 h =>
          writeGpr_ext h (fnDelta_cons _ h1)

private theorem liftFnLdstLo12_delta {lay : FrameLayout} {st st' : FnLiftState}
    {inst : Instr} {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    {symId : SymId} {target : TargetRef} {addend : Int} {kind : Arm64.Obj.RelocKind}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st { inst := inst, reloc := .ldstLo12 symId target addend kind } flavor stackArgs = some st') :
    RevOpsExt st st' := by
  dsimp only [liftFnInst] at hlift
  cases inst with
  | ldr rw_ mw signed rt addr =>
    cases addr with
    | Offset rn imm =>
      rcases imm with ⟨⟨v, hlt⟩⟩
      cases v with
      | zero =>
        exact writeGpr_ext (ite_none_r hlift) (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st)))
      | succ _ => cases hlift
    | _ => cases hlift
  | str mw rt addr =>
    cases addr with
    | Offset rn imm =>
      rcases imm with ⟨⟨v, hlt⟩⟩
      cases v with
      | zero =>
        have h := ite_none_r hlift
        cases mw with
        | X64 => dsimp only at h; exact bind_readReg64 hvalid h (fnDelta_cons _ (revOpsExt_refl st)) fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
        | B8 | H16 | W32 => dsimp only at h; exact bind_readReg32 (lay := lay) h (fnDelta_cons _ (revOpsExt_refl st)) fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
      | succ _ => cases hlift
    | _ => cases hlift
  | ldrSimd sz vt addr =>
    cases sz with
    | Q128 | D64 =>
      cases addr with
      | Offset rn imm =>
        rcases imm with ⟨⟨v, hlt⟩⟩
        cases v with
        | zero =>
          exact writeVreg_ext (ite_none_r hlift) (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st)))
        | succ _ => cases hlift
      | _ => cases hlift
    | _ => cases hlift
  | strSimd sz vt addr =>
    cases sz with
    | Q128 | D64 =>
      cases addr with
      | Offset rn imm =>
        rcases imm with ⟨⟨v, hlt⟩⟩
        cases v with
        | zero =>
          exact bind_val (ite_none_r hlift) fun _ h =>
            some_ext h (fnDelta_cons _ (fnDelta_cons _ (revOpsExt_refl st)))
        | succ _ => cases hlift
      | _ => cases hlift
    | _ => cases hlift
  | _ => cases hlift

/-! ## 5. Master Op-Delta Lemma (`liftFnInst_delta`) -/

theorem liftFnInst_delta {lay : FrameLayout} {st st' : FnLiftState} {mi : FnMachInst}
    {flavor : AbiFlavor} {stackArgs : List (Option Nat)}
    (hvalid : lay.checkValid = true)
    (hlift : liftFnInst lay st mi flavor stackArgs = some st') :
    ∃ delta : List Op, st'.revOps = delta ++ st.revOps := by
  rcases mi with ⟨inst, reloc⟩
  cases reloc with
  | jump26 _ _ _ _ _ | jump26Sret _ _ _ _ _ | selfTailCall _ _ _ _ | tailBr _ _ | jumpTable _ =>
    cases hlift
  | adrAnchor anchorOff =>
    dsimp only [liftFnInst] at hlift
    cases inst with
    | adr isAdrp rd _ =>
      cases isAdrp with
      | true => cases hlift
      | false => dsimp only at hlift; exact writeGpr_ext (ite_none_r hlift) (revOpsExt_refl st)
    | _ => cases hlift
  | blr argCount retCount preserveDMask isSret vargCount vretCount =>
    dsimp only [liftFnInst] at hlift
    cases inst with
    | blr rn =>
      dsimp only at hlift
      have h := ite_none_l (ite_none_l (ite_none_l hlift))
      exact bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
        bind_callAllArgs hvalid h h1 fun _ _ h2 h =>
          fnFinishCallOp_delta (preserveDMask := preserveDMask) h h2
    | _ => cases hlift
  | adrpAdd symId _ addend rd =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
  | adrpPage symId target addend rd =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext (ite_none_r hlift) (revOpsExt_refl st)
  | addLo12 symId target addend rd rn =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext (ite_none_r hlift) (fnDelta_cons _ (revOpsExt_refl st))
  | gotPair symId _ rd =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
  | adrGotPage symId target rd =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext (ite_none_r hlift) (revOpsExt_refl st)
  | ld64GotLo12 symId target rt rn =>
    dsimp only [liftFnInst] at hlift
    exact writeGpr_ext (ite_none_r hlift) (fnDelta_cons _ (revOpsExt_refl st))
  | ldstLo12 symId target addend kind =>
    exact liftFnLdstLo12_delta hvalid hlift
  | call26 symId _ argCount retCount preserveDMask _ vargCount vretCount =>
    dsimp only [liftFnInst] at hlift
    exact bind_callAllArgs hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ h1 h =>
      fnFinishCall_delta (preserveDMask := preserveDMask) h h1
  | call26Sret symId _ argCount retCount preserveDMask _ vargCount vretCount =>
    dsimp only [liftFnInst] at hlift
    exact bind_callAllArgs hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ h1 h =>
      fnFinishCall_delta (preserveDMask := preserveDMask) h h1
  | selfCall symId argCount retCount isSret preserveDMask vargCount vretCount =>
    dsimp only [liftFnInst] at hlift
    exact bind_callAllArgs hvalid (ite_none_l hlift) (revOpsExt_refl st) fun _ _ h1 h =>
      fnFinishCall_delta (preserveDMask := preserveDMask) h h1
  | stackProbeLoop limReg stepPages _ =>
    dsimp only [liftFnInst] at hlift
    have h := ite_none_l hlift
    cases hget : st.gpr.get limReg.toNat with
    | none => rw [hget] at h; cases h
    | some sv =>
      rw [hget] at h
      cases sv with
      | entrySp limOff =>
        dsimp only at h
        exact liftStackProbeLoopAux_delta hvalid (ite_none_r (ite_none_r h))
      | _ => cases h
  | none =>
    cases inst with
    | nop | prfm _ _ | prfmLit _ _ | barrier _ _ | hint _ =>
      cases hlift; exact ⟨[], rfl⟩
    | moveWide w op rd imm16 hw =>
      dsimp only [liftFnInst] at hlift
      cases w <;> cases op <;> dsimp only at hlift
      · exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
      · exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
      · exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
          writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))
      · exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
      · exact writeGpr_ext hlift (fnDelta_cons _ (revOpsExt_refl st))
      · exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
          writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1))))
    | addSubImm w op rd rn imm12 shift12 =>
      dsimp only [liftFnInst] at hlift
      cases hsym : st.readRegSym rn with
      | none => rw [hsym] at hlift; exact liftFnAddSubImmGen_delta hvalid hlift
      | some sv =>
        rw [hsym] at hlift
        cases sv with
        | entrySp off0 =>
          cases w with
          | W32 => exact liftFnAddSubImmGen_delta hvalid hlift
          | W64 =>
            cases op with
            | ADDS | SUBS => exact liftFnAddSubImmGen_delta hvalid hlift
            | SUB | ADD =>
              cases rd with
              | xzr => exact liftFnAddSubImmGen_delta hvalid hlift
              | sp => dsimp only at hlift; exact some_ext (ite_none_r hlift) (revOpsExt_refl st)
              | gpr _ => dsimp only at hlift; exact writeGpr_ext (ite_none_r hlift) (revOpsExt_refl st)
        | _ => exact liftFnAddSubImmGen_delta hvalid hlift
    | addSubShift w op rd rn rm sh amt =>
      dsimp only [liftFnInst] at hlift
      cases w with
      | W32 => exact liftFnAddSubShiftGen_delta hvalid hlift
      | W64 =>
        cases op with
        | ADDS | SUB | SUBS => exact liftFnAddSubShiftGen_delta hvalid hlift
        | ADD =>
          cases sh with
          | LSR | ASR | ROR => exact liftFnAddSubShiftGen_delta hvalid hlift
          | LSL =>
            cases hrn : st.readGpr rn with
            | some sv =>
              rw [hrn] at hlift
              cases sv with
              | codeAnchor _ =>
                dsimp only at hlift
                exact bind_readReg64 hvalid (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
                  writeGpr_ext h h1
              | _ =>
                cases hrm : st.readGpr rm with
                | none => rw [hrm] at hlift; exact liftFnAddSubShiftGen_delta hvalid hlift
                | some sv2 =>
                  rw [hrm] at hlift
                  cases sv2 with
                  | codeAnchor _ =>
                    dsimp only at hlift
                    exact bind_readReg64 hvalid (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
                      writeGpr_ext h h1
                  | _ => exact liftFnAddSubShiftGen_delta hvalid hlift
            | none =>
              rw [hrn] at hlift
              cases hrm : st.readGpr rm with
              | none => rw [hrm] at hlift; exact liftFnAddSubShiftGen_delta hvalid hlift
              | some sv2 =>
                rw [hrm] at hlift
                cases sv2 with
                | codeAnchor _ =>
                  dsimp only at hlift
                  exact bind_readReg64 hvalid (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
                    writeGpr_ext h h1
                | _ => exact liftFnAddSubShiftGen_delta hvalid hlift
    | addSubExt w op rd rn rm ext shiftAmt =>
      dsimp only [liftFnInst] at hlift
      by_cases hle : shiftAmt ≤ 4
      · have h : _ = some st' := ite_none_l hlift
        cases w with
        | W32 => exact liftFnAddSubExtGen_delta hvalid hle h
        | W64 =>
          cases op with
          | ADDS | SUB | SUBS => exact liftFnAddSubExtGen_delta hvalid hle h
          | ADD =>
            cases hrn : st.readGpr rn with
            | none => rw [hrn] at h; exact liftFnAddSubExtGen_delta hvalid hle h
            | some sv =>
              rw [hrn] at h
              cases sv with
              | codeAnchor _ =>
                dsimp only at h
                exact bind_extend64 hvalid (Nat.zero_le 4) h (revOpsExt_refl st) fun _ _ h1 h =>
                  writeGpr_ext h h1
              | _ => exact liftFnAddSubExtGen_delta hvalid hle h
      · have hne : (!decide (shiftAmt ≤ 4)) = true := by simp [hle]
        rw [hne] at hlift; cases hlift
    | addSubCarry w op rd rn rm =>
      dsimp only [liftFnInst] at hlift
      exact bind_val hlift fun _ h =>
        bind_readRegW hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
        bind_readRegW hvalid h h1 fun _ _ h2 h => by
          cases op <;> dsimp only [AddSubOp.setsFlags] at h
          · exact writeGpr_ext h (fnDelta_cons _ h2)
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
          · exact writeGpr_ext h (fnDelta_cons _ h2)
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h2))
    | logicalImm w op rd rn imm =>
      dsimp only [liftFnInst] at hlift
      cases w with
      | W64 =>
        dsimp only at hlift
        exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => by
          cases op <;> dsimp only at h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
          · cases h
      | W32 =>
        dsimp only at hlift
        exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h => by
          cases op <;> dsimp only at h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
          · cases h
          · exact writeGpr_ext h (fnDelta_cons _ (fnDelta_cons _ (fnDelta_cons _ h1)))
          · cases h
    | logicalShift w op rd rn rm sh amt =>
      dsimp only [liftFnInst] at hlift
      cases hsym : st.readRegSym rm with
      | none => rw [hsym] at hlift; exact liftFnLogicalShiftGen_delta hvalid hlift
      | some sv =>
        rw [hsym] at hlift
        cases sv with
        | ssa _ _ | savedD _ => exact liftFnLogicalShiftGen_delta hvalid hlift
        | _ =>
          cases w with
          | W32 => exact liftFnLogicalShiftGen_delta hvalid hlift
          | W64 =>
            cases op with
            | ORR =>
              cases rn with
              | xzr =>
                cases sh with
                | LSL =>
                  cases amt with
                  | zero => dsimp only at hlift; exact writeGpr_ext hlift (revOpsExt_refl st)
                  | succ _ => exact liftFnLogicalShiftGen_delta hvalid hlift
                | _ => exact liftFnLogicalShiftGen_delta hvalid hlift
              | _ => exact liftFnLogicalShiftGen_delta hvalid hlift
            | _ => exact liftFnLogicalShiftGen_delta hvalid hlift
    | condSelect w op rd rn rm cond =>
      dsimp only [liftFnInst] at hlift
      exact bind_val hlift fun _ h => by
        cases w with
        | W64 =>
          dsimp only at h
          exact bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
        | W32 =>
          dsimp only at h
          exact bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | condCompareReg w isSub rn rm nzcv cond =>
      dsimp only [liftFnInst] at hlift
      exact bind_val hlift fun _ h => by
        cases w with
        | W64 =>
          dsimp only at h
          exact bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg64 hvalid h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
        | W32 =>
          dsimp only at h
          exact bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h =>
            bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => some_ext h (fnDelta_cons _ h2)
    | condCompareImm w isSub rn imm5 nzcv cond =>
      dsimp only [liftFnInst] at hlift
      exact bind_val hlift fun _ h => by
        cases w with
        | W64 =>
          dsimp only at h
          exact bind_readReg64 hvalid h (revOpsExt_refl st) fun _ _ h1 h =>
            some_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
        | W32 =>
          dsimp only at h
          exact bind_readReg32 (lay := lay) h (revOpsExt_refl st) fun _ _ h1 h =>
            some_ext h (fnDelta_cons _ (fnDelta_cons _ h1))
    | ldr _ _ _ _ _ => exact liftFnLdrInst_delta hvalid hlift
    | str _ _ _ => exact liftFnStrInst_delta hvalid hlift
    | stp _ _ _ _ => exact liftFnStpInst_delta hvalid hlift
    | ldp _ _ _ _ _ => exact liftFnLdpInst_delta hvalid hlift
    | dataProc1 w op rd rn =>
      dsimp only [liftFnInst] at hlift
      cases w with
      | W64 =>
        cases op with
        | RBIT | CLZ | CLS | REV | REV16 | REV32 =>
          dsimp only at hlift
          exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1)
      | W32 =>
        cases op with
        | RBIT | CLZ | CLS | REV | REV16 =>
          dsimp only at hlift
          exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h => writeGpr_ext h (fnDelta_cons _ h1)
        | REV32 => cases hlift
    | dataProc2 w op rd rn rm =>
      dsimp only [liftFnInst] at hlift
      cases w with
      | W64 =>
        dsimp only at hlift
        exact bind_readReg64 hvalid hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
      | W32 =>
        dsimp only at hlift
        exact bind_readReg32 (lay := lay) hlift (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | dataProc3 _ _ _ _ _ _ => exact liftFnDataProc3_delta hvalid hlift
    | bitfield _ _ _ _ _ _ => exact liftFnBitfield_delta hvalid hlift
    | extr w rd rn rm lsb =>
      dsimp only [liftFnInst] at hlift
      cases w with
      | W64 =>
        dsimp only at hlift
        exact bind_readReg64 hvalid (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg64 hvalid h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
      | W32 =>
        dsimp only at hlift
        exact bind_readReg32 (lay := lay) (ite_none_r hlift) (revOpsExt_refl st) fun _ _ h1 h =>
          bind_readReg32 (lay := lay) h h1 fun _ _ h2 h => writeGpr_ext h (fnDelta_cons _ h2)
    | ldrSimd _ _ _ => exact liftFnLdrSimdInst_delta hvalid hlift
    | strSimd _ _ _ => exact liftFnStrSimdInst_delta hvalid hlift
    | ldpSimd _ _ _ _ => exact liftFnLdpSimdInst_delta hvalid hlift
    | stpSimd _ _ _ _ => exact liftFnStpSimdInst_delta hvalid hlift
    | fmovGprVec _ _ _ _ _ _ => exact liftFnFmovGprVec_delta hvalid hlift
    | simdImmShift _ _ _ _ _ _ _ => exact liftFnSimdImmShift_delta hlift
    | simdInsDup _ _ _ _ _ _ => exact liftFnSimdInsDup_delta hvalid hlift
    | simdThreeSame _ _ _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact ite_ext hlift vreg2_ext fun h => ite_ext (ite_none_l h) vreg3_ext vreg2_ext
    | simdTwoRegMisc _ _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact ite_ext hlift vreg1_ext fun h => ite_ext (ite_none_l h) vreg2_ext vreg1_ext
    | simdAcrossLanes _ _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact ite_ext hlift vreg1_ext fun h => vreg1_ext (ite_none_l h)
    | simdPermute _ _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg2_ext (ite_none_l hlift)
    | simdExt _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg2_ext (ite_none_l hlift)
    | simdTbl q rm len isTbx rn rd =>
      dsimp only [liftFnInst] at hlift
      have hfin : ∀ (len' : BitVec 2) (tblIds : List Nat),
          (do
            let vmId ← st.readVreg rm
            if isTbx then do
              let vdId ← st.readVreg rd
              let argIds ← some (tblIds ++ [vmId, vdId])
              (emitMany st (.simdTbl q len' isTbx) argIds).2.writeVreg rd
                (emitMany st (.simdTbl q len' isTbx) argIds).1
            else do
              let argIds ← some (tblIds ++ [vmId])
              (emitMany st (.simdTbl q len' isTbx) argIds).2.writeVreg rd
                (emitMany st (.simdTbl q len' isTbx) argIds).1) = some st' →
          RevOpsExt st st' := fun _ _ h =>
        bind_val h fun _ h => ite_ext h
          (fun h => bind_val h fun _ h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st)))
          (fun h => bind_val h fun _ h => writeVreg_ext h (fnDelta_cons _ (revOpsExt_refl st)))
      rcases len with ⟨⟨v, hlt⟩⟩
      rcases v with _ | _ | _ | _ | _
      · exact bind_val hlift fun _ h => bind_val h fun t h => hfin _ t h
      · exact bind_val hlift fun _ h => bind_val h fun _ h => bind_val h fun t h => hfin _ t h
      · exact bind_val hlift fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
          bind_val h fun t h => hfin _ t h
      · exact bind_val hlift fun _ h => bind_val h fun _ h => bind_val h fun _ h =>
          bind_val h fun _ h => bind_val h fun t h => hfin _ t h
      · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_left 4 _))
    | simdThreeDiff _ _ _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact ite_ext (ite_none_l hlift) vreg3_ext vreg2_ext
    | simdDupScalar _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg1_ext (ite_none_l hlift)
    | simdAddpScalar _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg1_ext hlift
    | simdShlScalar _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg1_ext hlift
    | simdPmull _ _ _ _ _ =>
      dsimp only [liftFnInst] at hlift
      exact vreg2_ext hlift
    | st1SinglePost _ _ _ _ _ _ _ => exact liftFnSimdLdSt1Single_delta hvalid hlift
    | simdLdSt1Single _ _ _ _ _ _ _ _ _ => exact liftFnSimdLdSt1Single_delta hvalid hlift
    | simdLdStSingle _ _ _ _ _ _ _ _ _ _ => exact liftFnSimdLdStSingle_delta hvalid hlift
    | simdLdSt1Multi _ _ _ _ _ _ _ _ => exact liftFnSimdLdSt1Multi_delta hvalid hlift
    | simdLdStMulti _ _ _ _ _ _ _ _ => exact liftFnSimdLdStMulti_delta hvalid hlift
    | simdLd1r _ _ _ _ _ _ => exact liftFnSimdLd1r_delta hvalid hlift
    | simdLd4r _ _ _ _ _ _ => exact liftFnSimdLd4r_delta hvalid hlift
    | ldarStlr w isLoad rn rt =>
      cases isLoad with
      | true => exact liftFnLoadAtomic_delta hvalid hlift
      | false => exact liftFnStoreAtomic_delta hvalid hlift
    | ldxr _ _ _ _ => exact liftFnLoadAtomic_delta hvalid hlift
    | ldapr _ _ _ => exact liftFnLoadAtomic_delta hvalid hlift
    | atomicRmw _ _ _ _ _ _ _ => exact liftFnAtomicRmw_delta hvalid hlift
    | cas _ _ _ _ _ _ => exact liftFnCas_delta hvalid hlift
    | stxr _ _ _ _ _ => exact liftFnStxr_delta hvalid hlift
    | _ => cases hlift

end VDec.Lift
