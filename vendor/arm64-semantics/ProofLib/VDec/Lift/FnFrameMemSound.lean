/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Lift.FnGenMemSound
import ProofLib.VDec.Lift.LeafAluSound

/-!
# Function-Level Private Stack Slot & Pair Load/Store Soundness (`VDec.Lift.FnFrameMemSound`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - `framePrivateOwn_slot_pair_update`
  - `liftFnInst_private_ldr_sound`, `liftFnInst_private_str_sound`,
    `liftFnInst_stp_sound`, `liftFnInst_ldp_sound`.
-/

public section

set_option autoImplicit false

namespace VDec.Lift

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR

/-! ## 1. Private Slot & Pair Address / Framing Lemmas -/

private theorem checkFramePartitionAux_findSlot_ge {frameSize : Nat} :
    ∀ {curOff nextA nextS slotOff w slotId : Nat} {regs : List FrameRegion},
      checkFramePartitionAux frameSize curOff nextA nextS regs = true →
      FrameLayout.findSlotExactAux slotOff w regs = some slotId →
      curOff ≤ slotOff ∧ nextS ≤ slotId
  | _, _, _, _, _, _, [], _, hfind => by simp [FrameLayout.findSlotExactAux] at hfind
  | curOff, nextA, nextS, slotOff, w, slotId, .alloca id off sz :: rest, hchk, hfind => by
      unfold checkFramePartitionAux at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨_, hoff⟩, hpos⟩, hrest⟩ := hchk
      have ⟨h1, h2⟩ := checkFramePartitionAux_findSlot_ge hrest hfind
      exact ⟨by omega, h2⟩
  | curOff, nextA, nextS, slotOff, w, slotId, .pad off sz :: rest, hchk, hfind => by
      unfold checkFramePartitionAux at hchk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
      obtain ⟨⟨hoff, hpos⟩, hrest⟩ := hchk
      have ⟨h1, h2⟩ := checkFramePartitionAux_findSlot_ge hrest hfind
      exact ⟨by omega, h2⟩
  | curOff, nextA, nextS, slotOff, w, slotId, .slot id off sw :: rest, hchk, hfind => by
      unfold checkFramePartitionAux at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hid, hoff⟩, hsw⟩, _⟩, hrest⟩ := hchk
      subst hid; subst hoff
      unfold FrameLayout.findSlotExactAux at hfind
      by_cases hhit : (off == slotOff && sw == w) = true
      · simp only [hhit, ↓reduceIte, Option.some.injEq] at hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        omega
      · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte] at hfind
        have ⟨h1, h2⟩ := checkFramePartitionAux_findSlot_ge hrest hfind
        exact ⟨by omega, by omega⟩

private theorem framePrivateOwnAux_set_lt {pl : LinkPlacement} {frameBase : BitVec 64} {rb0 : MachineRegs}
    {env : List Val} {nextId : Nat} {frameSize : Nat} {slotId : Nat} {optSv' : Option SymVal}
    {slots : List (Option SymVal)} {atomBase : BitVec 64} :
    ∀ {curOff nextA nextS : Nat} {regs : List FrameRegion},
      slotId < nextS →
      checkFramePartitionAux frameSize curOff nextA nextS regs = true →
      framePrivateOwnAux pl frameBase rb0 env nextId (slots.set slotId optSv') regs atomBase =
        framePrivateOwnAux pl frameBase rb0 env nextId slots regs atomBase
  | _, _, _, [], _, _ => rfl
  | _, _, _, .alloca _ _ _ :: rest, hlt, hchk => by
      unfold checkFramePartitionAux at hchk; simp only [Bool.and_eq_true] at hchk
      exact framePrivateOwnAux_set_lt (regs := rest) hlt hchk.2
  | _, _, _, .pad _ _ :: rest, hlt, hchk => by
      unfold checkFramePartitionAux at hchk; simp only [Bool.and_eq_true] at hchk
      dsimp only [framePrivateOwnAux]
      rw [framePrivateOwnAux_set_lt (regs := rest) hlt hchk.2]
  | _, _, _, .slot id _ _ :: rest, hlt, hchk => by
      unfold checkFramePartitionAux at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hid, _⟩, _⟩, _⟩, hrest⟩ := hchk
      dsimp only [framePrivateOwnAux]
      rw [List.getElem?_set_ne (by omega), framePrivateOwnAux_set_lt (regs := rest) (by omega) hrest]

private theorem framePrivateOwnAux_slot_pair_update {pl : LinkPlacement} {frameBase : BitVec 64} {rb0 : MachineRegs}
    {env : List Val} {nextId slotId1 slotId2 slotOff : Nat} {atomBase : BitVec 64} :
    ∀ {curOff nextA nextS frameSize : Nat} {regs : List FrameRegion}
      {slots : List (Option SymVal)},
      checkFramePartitionAux frameSize curOff nextA nextS regs = true →
      nextS + (FrameLayout.slotMetaAux regs).length ≤ slots.length →
      FrameLayout.findSlotExactAux slotOff 8 regs = some slotId1 →
      FrameLayout.findSlotExactAux (slotOff + 8) 8 regs = some slotId2 →
      slotId2 = slotId1 + 1 ∧
      ∃ Hole : SepProp,
        (framePrivateOwnAux pl frameBase rb0 env nextId slots regs atomBase =
          (slotOwn pl rb0 env nextId (frameBase + BitVec.ofNat 64 slotOff) 8 ((slots[slotId1]?).join) atomBase ∗
           slotOwn pl rb0 env nextId ((frameBase + BitVec.ofNat 64 slotOff) + 8#64) 8 ((slots[slotId2]?).join) atomBase ∗
           Hole)) ∧
        ∀ (v1' v2' : Option SymVal),
          (slotOwn pl rb0 env nextId (frameBase + BitVec.ofNat 64 slotOff) 8 v1' atomBase ∗
           slotOwn pl rb0 env nextId ((frameBase + BitVec.ofNat 64 slotOff) + 8#64) 8 v2' atomBase ∗
           Hole) =
          framePrivateOwnAux pl frameBase rb0 env nextId ((slots.set slotId1 v1').set slotId2 v2') regs atomBase := by
  intro curOff nextA nextS frameSize regs
  induction regs generalizing curOff nextA nextS with
  | nil => intro _ _ _ hf1 _; simp [FrameLayout.findSlotExactAux] at hf1
  | cons r rest ih =>
    intro slots hchk hlen hf1 hf2
    cases r with
    | alloca _ _ _ =>
      unfold checkFramePartitionAux at hchk; simp only [Bool.and_eq_true] at hchk
      exact ih hchk.2 hlen hf1 hf2
    | pad off sz =>
      unfold checkFramePartitionAux at hchk; simp only [Bool.and_eq_true] at hchk
      obtain ⟨hseq, Hole, hfo, hup⟩ := ih hchk.2 hlen hf1 hf2
      refine ⟨hseq, ptsToUninit (frameBase + BitVec.ofNat 64 off) sz ∗ Hole, ?_, ?_⟩
      · dsimp only [framePrivateOwnAux]; rw [hfo]; sep_perm
      · intro v1' v2'; dsimp only [framePrivateOwnAux]; rw [← hup v1' v2']; sep_perm
    | slot id off w =>
      unfold checkFramePartitionAux at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hid, hoff⟩, _⟩, _⟩, hrest⟩ := hchk
      subst hid; subst hoff
      dsimp only [FrameLayout.slotMetaAux, List.length_cons] at hlen
      unfold FrameLayout.findSlotExactAux at hf1
      by_cases hhit : (off == slotOff && w == 8) = true
      · simp only [hhit, ↓reduceIte, Option.some.injEq] at hf1
        subst hf1
        simp only [Bool.and_eq_true, beq_iff_eq] at hhit
        obtain ⟨rfl, rfl⟩ := hhit
        -- `hf2` cannot match this slot since `off ≠ off + 8`, so it must match the head of `rest`!
        unfold FrameLayout.findSlotExactAux at hf2
        have hne_off : (off == off + 8 && 8 == 8) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
        simp only [hne_off, Bool.false_eq_true, ↓reduceIte] at hf2
        cases rest with
        | nil => simp [FrameLayout.findSlotExactAux] at hf2
        | cons r2 rest2 =>
          cases r2 with
          | alloca _ _ sz2 =>
            unfold checkFramePartitionAux at hrest
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
            obtain ⟨⟨⟨_, _⟩, hpos⟩, hrest2⟩ := hrest
            have ⟨hge, _⟩ := checkFramePartitionAux_findSlot_ge hrest2 hf2
            omega
          | pad _ sz2 =>
            unfold checkFramePartitionAux at hrest
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrest
            obtain ⟨⟨_, hpos⟩, hrest2⟩ := hrest
            have ⟨hge, _⟩ := checkFramePartitionAux_findSlot_ge hrest2 hf2
            omega
          | slot id2 off2 w2 =>
            unfold checkFramePartitionAux at hrest
            simp only [Bool.and_eq_true, beq_iff_eq] at hrest
            obtain ⟨⟨⟨⟨hid2, hoff2⟩, hw2⟩, _⟩, hrest2⟩ := hrest
            subst hid2; subst hoff2
            unfold FrameLayout.findSlotExactAux at hf2
            by_cases hhit2 : (off + 8 == off + 8 && w2 == 8) = true
            · simp only [hhit2, ↓reduceIte, Option.some.injEq] at hf2
              subst hf2
              simp only [Bool.and_eq_true, beq_iff_eq] at hhit2
              obtain ⟨_, rfl⟩ := hhit2
              dsimp only [FrameLayout.slotMetaAux, List.length_cons] at hlen
              have haddr8 : frameBase + BitVec.ofNat 64 (off + 8) = (frameBase + BitVec.ofNat 64 off) + 8#64 := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              refine ⟨rfl, framePrivateOwnAux pl frameBase rb0 env nextId slots rest2 atomBase, ?_, ?_⟩
              · dsimp only [framePrivateOwnAux]; rw [haddr8]
              · intro v1' v2'
                dsimp only [framePrivateOwnAux]
                rw [haddr8]
                rw [framePrivateOwnAux_set_lt (by omega) hrest2,
                    framePrivateOwnAux_set_lt (by omega) hrest2]
                have hlt1 : id < slots.length := by omega
                have hlt2 : id + 1 < slots.length := by omega
                have hget1 : (((slots.set id v1').set (id + 1) v2')[id]?).join = v1' := by
                  rw [List.getElem?_set_ne (by omega)]; simp [hlt1]
                have hget2 : (((slots.set id v1').set (id + 1) v2')[id + 1]?).join = v2' := by
                  simp [hlt2]
                rw [hget1, hget2]
            · simp only [Bool.eq_false_iff.mpr hhit2, Bool.false_eq_true, ↓reduceIte] at hf2
              have hw2_pos : 0 < w2 := by
                simp only [Bool.or_eq_true, beq_iff_eq] at hw2; omega
              have ⟨hge, _⟩ := checkFramePartitionAux_findSlot_ge hrest2 hf2
              omega
      · simp only [Bool.eq_false_iff.mpr hhit, Bool.false_eq_true, ↓reduceIte] at hf1
        have ⟨hge1, hge1s⟩ := checkFramePartitionAux_findSlot_ge hrest hf1
        have hne2 : (off == slotOff + 8 && w == 8) = false := by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; left; omega
        unfold FrameLayout.findSlotExactAux at hf2
        simp only [hne2, Bool.false_eq_true, ↓reduceIte] at hf2
        obtain ⟨hseq, Hole, hfo, hup⟩ := ih (slots := slots) hrest (by omega) hf1 hf2
        refine ⟨hseq, slotOwn pl rb0 env nextId (frameBase + BitVec.ofNat 64 off) w ((slots[id]?).join) atomBase ∗ Hole, ?_, ?_⟩
        · dsimp only [framePrivateOwnAux]; rw [hfo]; sep_perm
        · intro v1' v2'
          dsimp only [framePrivateOwnAux]
          rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), ← hup v1' v2']
          sep_perm

theorem framePrivateOwn_slot_pair_update {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {env : List Val} {nextId slotId1 slotId2 slotOff : Nat} {slots : List (Option SymVal)}
    {atomBase : BitVec 64}
    (hvalid : lay.checkValid = true)
    (hlen : slots.length = lay.numSlots)
    (hf1 : lay.findSlotExact slotOff 8 = some slotId1)
    (hf2 : lay.findSlotExact (slotOff + 8) 8 = some slotId2) :
    slotId1 < lay.numSlots ∧ slotId2 < lay.numSlots ∧ slotId2 = slotId1 + 1 ∧
    ∃ Hole : SepProp,
      (framePrivateOwn pl lay rb0 env nextId slots atomBase =
        (slotOwn pl rb0 env nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((slots[slotId1]?).join) atomBase ∗
         slotOwn pl rb0 env nextId (((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) + 8#64) 8 ((slots[slotId2]?).join) atomBase ∗
         Hole)) ∧
      ∀ (v1' v2' : Option SymVal),
        (slotOwn pl rb0 env nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 v1' atomBase ∗
         slotOwn pl rb0 env nextId (((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) + 8#64) 8 v2' atomBase ∗
         Hole) =
        framePrivateOwn pl lay rb0 env nextId ((slots.set slotId1 v1').set slotId2 v2') atomBase := by
  unfold FrameLayout.checkValid at hvalid
  simp only [Bool.and_eq_true] at hvalid
  have hlt1 : slotId1 < lay.numSlots := by
    simpa [FrameLayout.numSlots, FrameLayout.slotMeta] using findSlotExactAux_lt_numSlots hvalid.2 hf1
  have hlt2 : slotId2 < lay.numSlots := by
    simpa [FrameLayout.numSlots, FrameLayout.slotMeta] using findSlotExactAux_lt_numSlots hvalid.2 hf2
  have hlen' : 0 + (FrameLayout.slotMetaAux lay.regions).length ≤ slots.length := by
    simpa [FrameLayout.numSlots, FrameLayout.slotMeta] using Nat.le_of_eq hlen.symm
  obtain ⟨hseq, Hole, hfo, hup⟩ := framePrivateOwnAux_slot_pair_update hvalid.2 hlen' hf1 hf2
  exact ⟨hlt1, hlt2, hseq, Hole, hfo, hup⟩

private theorem bv64_frameBase_add_relInt (sp0 : BitVec 64) (frameSize : Nat)
    (baseOff : Int) (imm : BitVec 64)
    (hnonneg : 0 ≤ Int.ofNat frameSize + (baseOff + imm.toInt)) :
    (sp0 + BitVec.ofInt 64 baseOff) + imm =
      (sp0 - BitVec.ofNat 64 frameSize) +
        BitVec.ofNat 64 (Int.ofNat frameSize + (baseOff + imm.toInt)).toNat := by
  have hrel : BitVec.ofNat 64 (Int.ofNat frameSize + (baseOff + imm.toInt)).toNat =
      BitVec.ofNat 64 frameSize + (BitVec.ofInt 64 baseOff + imm) := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hnonneg,
        BitVec.ofInt_add, BitVec.ofInt_add, Int.ofNat_eq_natCast, BitVec.ofInt_natCast,
        BitVec.ofInt_toInt]
  rw [hrel, ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc]

private theorem resolveDirectPrivateSlot_spec {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {rb : MachineRegs}
    {rn : Reg} {imm : BitVec 64} {slotId : Nat}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hres : resolveDirectPrivateSlot lay rn st imm 8 = some slotId) :
    ∃ slotOff : Nat,
      lay.findSlotExact slotOff 8 = some slotId ∧
      rb.readReg64 rn + imm = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
  unfold resolveDirectPrivateSlot at hres
  dsimp only at hres
  have hbody : (match st.readRegSym rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          let relInt : Int := Int.ofNat lay.frameSize + effOff
          if decide (st.spOff ≤ effOff) && decide (0 ≤ relInt) then
            lay.findSlotExact relInt.toNat 8
          else none
      | _ => none) = some slotId := by
    cases rn with
    | sp => exact hres
    | xzr => simp at hres
    | gpr idx =>
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres; exact hres
      · simp [Bool.eq_false_iff.mpr h29] at hres
  cases hsym : st.readRegSym rn with
  | none => simp [hsym] at hbody
  | some sv =>
    rw [hsym] at hbody
    cases sv with
    | ssa _ _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at hbody
    | entrySp baseOff =>
      dsimp only at hbody
      split at hbody
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨_, hbase⟩ := readRegSym_spec hrel hsym
        dsimp only [symValDenotes64] at hbase
        refine ⟨(Int.ofNat lay.frameSize + (baseOff + imm.toInt)).toNat, hbody, ?_⟩
        rw [hbase]
        exact bv64_frameBase_add_relInt rb0.sp lay.frameSize baseOff imm hcond.2
      · cases hbody

private theorem resolveDirectPrivateSlotPair_spec {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {rb : MachineRegs}
    {rn : Reg} {imm : BitVec 64} {s1 s2 : Nat}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hres : resolveDirectPrivateSlotPair lay rn st imm = some (s1, s2)) :
    ∃ slotOff : Nat,
      lay.findSlotExact slotOff 8 = some s1 ∧
      lay.findSlotExact (slotOff + 8) 8 = some s2 ∧
      rb.readReg64 rn + imm = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
  unfold resolveDirectPrivateSlotPair at hres
  dsimp only at hres
  have hbody : (match st.readRegSym rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          let relInt : Int := Int.ofNat lay.frameSize + effOff
          if decide (st.spOff ≤ effOff) && decide (0 ≤ relInt) then
            match lay.findSlotExact relInt.toNat 8, lay.findSlotExact (relInt.toNat + 8) 8 with
            | some a, some b => some (a, b)
            | _, _ => none
          else none
      | _ => none) = some (s1, s2) := by
    cases rn with
    | sp => exact hres
    | xzr => simp at hres
    | gpr idx =>
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres; exact hres
      · simp [Bool.eq_false_iff.mpr h29] at hres
  cases hsym : st.readRegSym rn with
  | none => simp [hsym] at hbody
  | some sv =>
    rw [hsym] at hbody
    cases sv with
    | ssa _ _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at hbody
    | entrySp baseOff =>
      dsimp only at hbody
      split at hbody
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        cases hf1 : lay.findSlotExact (Int.ofNat lay.frameSize + (baseOff + imm.toInt)).toNat 8 with
        | none => rw [hf1] at hbody; cases hbody
        | some id1 =>
          cases hf2 : lay.findSlotExact ((Int.ofNat lay.frameSize + (baseOff + imm.toInt)).toNat + 8) 8 with
          | none => rw [hf1, hf2] at hbody; cases hbody
          | some id2 =>
            rw [hf1, hf2] at hbody
            simp only [Option.some.injEq, Prod.mk.injEq] at hbody
            obtain ⟨rfl, rfl⟩ := hbody
            obtain ⟨_, hbase⟩ := readRegSym_spec hrel hsym
            dsimp only [symValDenotes64] at hbase
            refine ⟨(Int.ofNat lay.frameSize + (baseOff + imm.toInt)).toNat, hf1, hf2, ?_⟩
            rw [hbase]
            exact bv64_frameBase_add_relInt rb0.sp lay.frameSize baseOff imm hcond.2
      · cases hbody

/-! ## 3. Private Slot (`ldr`/`str`/`stp`/`ldp`) & `.call26` Soundness -/

private theorem slotOwn8_some_eq (pl : LinkPlacement) (rb0 : MachineRegs) (env : List Val) (nextId : Nat)
    (addr : BitVec 64) {sv : SymVal} {atomBase : BitVec 64} (hnon32 : ∀ id, sv ≠ .ssa id .i32) :
    slotOwn pl rb0 env nextId addr 8 (some sv) atomBase =
      (∃ₛ v, ⌜symValDenotes64 pl rb0 env nextId sv v atomBase⌝ ∗ ptsTo addr .full (leBytes64 v)) := by
  rw [slotOwn8_some_non32_eq pl rb0 env nextId addr hnon32]; rfl

private theorem ptsTo_to_slotOwn8 {pl : LinkPlacement} {rb0 : MachineRegs} {env : List Val} {nextId : Nat}
    {addr : BitVec 64} {sv : SymVal} {v : BitVec 64} {atomBase : BitVec 64}
    (hnon32 : ∀ id, sv ≠ .ssa id .i32)
    (hden : symValDenotes64 pl rb0 env nextId sv v atomBase) :
    ptsTo addr .full (leBytes64 v) ⊢ slotOwn pl rb0 env nextId addr 8 (some sv) atomBase := by
  rw [slotOwn8_some_eq pl rb0 env nextId addr hnon32]
  exact Entails.trans (assert_pure_left (pure_intro hden))
    (sepExists_intro (fun x => ⌜symValDenotes64 pl rb0 env nextId sv x atomBase⌝ ∗ ptsTo addr .full (leBytes64 x)) v)

private theorem ptsTo32_to_slotOwn8 {pl : LinkPlacement} {rb0 : MachineRegs} {env : List Val} {nextId : Nat}
    {addr : BitVec 64} {id : Nat} {v32 : BitVec 32} {atomBase : BitVec 64}
    (hget : envGet env (toDeBruijn nextId id) = .i32 v32) :
    ptsTo addr .full (leBytes32 v32) ∗ ptsToUninit (addr + 4#64) 4 ⊢
      slotOwn pl rb0 env nextId addr 8 (some (.ssa id .i32)) atomBase := by
  rw [slotOwn8_some_i32_eq]
  exact Entails.trans (assert_pure_left (pure_intro hget))
    (sepExists_intro (fun x => ⌜envGet env (toDeBruijn nextId id) = .i32 x⌝ ∗
      ptsToU32 addr .full x ∗ ptsToUninit (addr + 4#64) 4) v32)

theorem liftFnInst_private_ldr_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st' : FnLiftState} {slotId : Nat} {sv : SymVal}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .ldr .W64 .X64 false rt addr, reloc := .none } = true)
    (hres : resolveDirectPrivateSlot lay rn st imm 8 = some slotId)
    (hslot : (st.slots[slotId]?).join = some sv)
    (hnon32 : ∀ id, sv ≠ .ssa id .i32)
    (hw : st.writeGpr rt sv = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
  subst hd
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  obtain ⟨_, Hole, hfo, _⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env) (nextId := st.nextId)
    hvalid hrel.slots_len hfind
  rw [hfo, hslot, slotOwn8_some_eq _ _ _ _ _ hnon32]
  -- Unpack `∃ₛ v, ⌜symValDenotes64 ... sv v⌝ ∗ ptsTo ea .full (leBytes64 v)`
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId sv v atomBase⌝ ∗
          ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v)) ∗
        Hole) ∗ P =
    (∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId sv v atomBase⌝ ∗
      ctx ∗ regsOwn rb ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
    by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; congr 1; funext v; sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.exists_left; intro v
  apply Reaches.pure_left; intro hden
  have hwf := hrel.slots_wf slotId sv hslot
  have hrel' := fnWriteGpr_stateRel (v := v) hrel hw hwf hden
  have hsp_ok : checkMemSPAligned (.ldr .W64 .X64 false rt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W64 .X64 false rt addr) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff, 8) := by
    dsimp only [evalMemReadAddr?]; rw [haddr_eq, hea_eq]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W64 .X64 false rt addr) rb (leBytes64 v) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeReg64 rt v) := by
    dsimp only [evalMemReadFinish?]; rw [haddr_eq]
    dsimp only [applyAddrWritebackPure, decodeMemSizedPure, MachineRegs.writeReg]
    rw [word64OfBytesLE_leBytes64, atomOff_add4]
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
  have hrepack : ctx ∗ regsOwn (rb.writeReg64 rt v) ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeReg64 rt v) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
    rw [hn, hsl, hfo, hslot]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn (rb.writeReg64 rt v) ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn (rb.writeReg64 rt v) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo_to_slotOwn8 hnon32 hden
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel' hwp)

theorem liftFnInst_private_ldr_postSp_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt : Reg} {imm : BitVec 64}
    {st st' : FnLiftState} {slotId : Nat} {sv : SymVal}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldr .W64 .X64 false rt (.PostIndex .sp imm), reloc := .none } = true)
    (hres : resolveDirectPrivateSlot lay .sp st 0#64 8 = some slotId)
    (hslot : (st.slots[slotId]?).join = some sv)
    (hnon32 : ∀ id, sv ≠ .ssa id .i32)
    (hlo : -(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt)
    (hhi : st.spOff + imm.toInt ≤ 0)
    (hal : (st.spOff + imm.toInt) % 16 = 0)
    (hw : ({ st with spOff := st.spOff + imm.toInt } : FnLiftState).writeGpr rt sv = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
  subst hd
  let newOff : Int := st.spOff + imm.toInt
  have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
    dsimp only [newOff]
    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
  have hrel0 := fnStateRel_setSpOff hrel hsp_new ⟨hlo, hhi⟩ hal
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  have hea_sp : rb.sp = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
    simpa [MachineRegs.readReg64, BitVec.add_zero] using hea_eq
  obtain ⟨_, Hole, hfo, _⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env) (nextId := st.nextId)
    hvalid hrel.slots_len hfind
  rw [hfo, hslot, slotOwn8_some_eq _ _ _ _ _ hnon32]
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId sv v atomBase⌝ ∗
          ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v)) ∗
        Hole) ∗ P =
    (∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId sv v atomBase⌝ ∗
      ctx ∗ regsOwn rb ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
    by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; congr 1; funext v; sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.exists_left; intro v
  apply Reaches.pure_left; intro hden
  have hwf := hrel.slots_wf slotId sv hslot
  have hrel' := fnWriteGpr_stateRel (v := v) hrel0 hw hwf hden
  have hsp_ok : checkMemSPAligned (.ldr .W64 .X64 false rt (.PostIndex .sp imm)) rb = true :=
    fnStateRel_checkAddrSPAligned hrel _
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W64 .X64 false rt (.PostIndex .sp imm)) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff, 8) := by
    dsimp only [evalMemReadAddr?, evalAddrModePure, MachineRegs.readReg64]; rw [hea_sp]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W64 .X64 false rt (.PostIndex .sp imm)) rb (leBytes64 v) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), (rb.writeReg64 .sp (rb.sp + imm)).writeReg64 rt v) := by
    dsimp only [evalMemReadFinish?, evalAddrModePure, applyAddrWritebackPure,
      decodeMemSizedPure, MachineRegs.writeReg, MachineRegs.readReg64]
    rw [word64OfBytesLE_leBytes64, atomOff_add4]
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
  have hrepack : ctx ∗ regsOwn ((rb.writeReg64 .sp (rb.sp + imm)).writeReg64 rt v) ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn ((rb.writeReg64 .sp (rb.sp + imm)).writeReg64 rt v) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
    rw [hn, hsl, hfo, hslot]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn ((rb.writeReg64 .sp (rb.sp + imm)).writeReg64 rt v) ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn ((rb.writeReg64 .sp (rb.sp + imm)).writeReg64 rt v) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo_to_slotOwn8 hnon32 hden
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel' hwp)

theorem liftFnInst_private_ldr32_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st' : FnLiftState} {slotId id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .ldr .W32 .W32 false rt addr, reloc := .none } = true)
    (hres : resolveDirectPrivateSlot lay rn st imm 8 = some slotId)
    (hslot : (st.slots[slotId]?).join = some (.ssa id .i32))
    (hw : st.writeGpr rt (.ssa id .i32) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hwr)
  subst hd
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  obtain ⟨_, Hole, hfo, _⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env) (nextId := st.nextId)
    hvalid hrel.slots_len hfind
  let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
  rw [hfo, hslot, slotOwn8_some_i32_eq]
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((∃ₛ v32, ⌜envGet env (toDeBruijn st.nextId id) = .i32 v32⌝ ∗
          ptsTo ea .full (leBytes32 v32) ∗ ptsToUninit (ea + 4#64) 4) ∗ Hole) ∗ P =
    (∃ₛ v32, ⌜envGet env (toDeBruijn st.nextId id) = .i32 v32⌝ ∗
      ctx ∗ regsOwn rb ∗ ptsTo ea .full (leBytes32 v32) ∗
        (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
    by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; congr 1; funext v32; sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.exists_left; intro v32
  apply Reaches.pure_left; intro hget
  have hwf : symValWf st.nextId (.ssa id .i32) := hrel.slots_wf slotId (.ssa id .i32) hslot
  have hden : symValDenotes64 pl rb0 env st.nextId (.ssa id .i32) (v32.zeroExtend 64) :=
    ⟨v32, hget, rfl⟩
  have hrel' := fnWriteGpr_stateRel (v := v32.zeroExtend 64) hrel hw hwf hden
  have hsp_ok : checkMemSPAligned (.ldr .W32 .W32 false rt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W32 .W32 false rt addr) rb = some (ea, 4) := by
    dsimp only [evalMemReadAddr?, MemWidth.bytes]; rw [haddr_eq, hea_eq]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr .W32 .W32 false rt addr) rb (leBytes32 v32) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeReg64 rt (v32.zeroExtend 64)) := by
    dsimp only [evalMemReadFinish?]; rw [haddr_eq]
    dsimp only [applyAddrWritebackPure, decodeMemSizedPure, MachineRegs.writeReg, MachineRegs.writeReg32]
    rw [word32OfBytesLE_leBytes32, atomOff_add4]
    have htr : (v32.zeroExtend 64).truncate 32 = v32 := by
      simp [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    simp only [Bool.false_eq_true, ↓reduceIte, htr]
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes32 v32) hfin ?_
  have hrepack : ctx ∗ regsOwn (rb.writeReg64 rt (v32.zeroExtend 64)) ∗
      ptsTo ea .full (leBytes32 v32) ∗
      (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeReg64 rt (v32.zeroExtend 64)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
    rw [hn, hsl, hfo, hslot]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn (rb.writeReg64 rt (v32.zeroExtend 64)) ∗
        ptsTo ea .full (leBytes32 v32) ∗
        (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn (rb.writeReg64 rt (v32.zeroExtend 64)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ((ptsTo ea .full (leBytes32 v32) ∗ ptsToUninit (ea + 4#64) 4) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo32_to_slotOwn8 hget
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel' hwp)

theorem liftFnInst_private_str_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st1 st' : FnLiftState} {slotId : Nat} {sv : SymVal}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .str .X64 rt addr, reloc := .none } = true)
    (hres : resolveDirectPrivateSlot lay rn st imm 8 = some slotId)
    (hsym : readRegSymForSlot64 st rt = some (sv, st1))
    (hset : st1.setLoc (.slot slotId) (some sv) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, _, _, _⟩ := fnSetLoc_meta hset
  have pr := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym
  obtain ⟨env1, hrel1, hpres01, ⟨hnon32, hwf, hden⟩, hwp1⟩ :=
    fnPureRunAt_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hmono : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P := by
    rw [pr.slots_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (framePrivateOwn_mono_env hpres01 hrel.slots_wf))))
  refine Reaches.conseq hmono (fun _ => Entails.rfl) ?_
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  obtain ⟨hlt, Hole, hfo, hup⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env1) (nextId := st1.nextId)
    hvalid hrel1.slots_len hfind
  have hst'_eq : st' = { st1 with slots := st1.slots.set slotId (some sv) } := by
    simp only [FnLiftState.setLoc, hrel1.slots_len, decide_eq_true hlt, ↓reduceIte, Option.some.injEq] at hset
    exact hset.symm
  have hrel' : FnStateRel pl lay rb0 st' env1 rb atomBase := by
    rw [hst'_eq]; exact fnSetSlot_stateRel hrel1 (by rw [hrel1.slots_len]; exact hlt) hwf
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗
        ptsToUninit ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env1 st1.nextId
      ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join)
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have hsp_ok : checkMemSPAligned (.str .X64 rt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.str .X64 rt addr) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff,
            leBytes64 (rb.readReg64 rt),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
    dsimp only [evalMemWrite?]; rw [haddr_eq, hea_eq]
    dsimp only [applyAddrWritebackPure, encodeMemSizedPure]; rw [atomOff_add4]
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval (length_leBytes64 _) ?_
  have hrepack : ctx ∗ regsOwn rb ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some sv)]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo_to_slotOwn8 hnon32 hden
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env1 P rb hrel' hwp1)

theorem liftFnInst_private_str_preSp_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt : Reg} {imm : BitVec 64}
    {st st1 st' : FnLiftState} {slotId : Nat} {sv : SymVal}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .str .X64 rt (.PreIndex .sp imm), reloc := .none } = true)
    (hlo : -(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt)
    (hhi : st.spOff + imm.toInt ≤ 0)
    (hal : (st.spOff + imm.toInt) % 16 = 0)
    (hres : resolveDirectPrivateSlot lay .sp { st with spOff := st.spOff + imm.toInt } 0#64 8 = some slotId)
    (hsym : readRegSymForSlot64 st rt = some (sv, st1))
    (hset : ({ st1 with spOff := st.spOff + imm.toInt } : FnLiftState).setLoc (.slot slotId) (some sv) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  let newOff : Int := st.spOff + imm.toInt
  have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
    dsimp only [newOff]
    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
  have hrel0 := fnStateRel_setSpOff hrel hsp_new ⟨hlo, hhi⟩ hal
  obtain ⟨hwr, _, _, _⟩ := fnSetLoc_meta hset
  have pr := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym
  obtain ⟨env1, hrel1, hpres01, ⟨hnon32, hwf, hden⟩, hwp1⟩ :=
    fnPureRunAt_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hrel1_sp := fnStateRel_setSpOff hrel1 hsp_new ⟨hlo, hhi⟩ hal
  have hmono : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P := by
    rw [pr.slots_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (framePrivateOwn_mono_env hpres01 hrel.slots_wf))))
  refine Reaches.conseq hmono (fun _ => Entails.rfl) ?_
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel0 hres
  have hea_eq' : rb.sp + imm = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
    simpa [MachineRegs.writeReg64, MachineRegs.readReg64, BitVec.add_zero] using hea_eq
  obtain ⟨hlt, Hole, hfo, hup⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env1) (nextId := st1.nextId)
    hvalid hrel1.slots_len hfind
  have hst'_eq : st' = { st1 with spOff := newOff, slots := st1.slots.set slotId (some sv) } := by
    simp only [FnLiftState.setLoc, hrel1.slots_len, decide_eq_true hlt, ↓reduceIte, Option.some.injEq] at hset
    exact hset.symm
  have hrel' : FnStateRel pl lay rb0 st' env1 (rb.writeReg64 .sp (rb.sp + imm)) atomBase := by
    rw [hst'_eq]; exact fnSetSlot_stateRel hrel1_sp (by rw [hrel1_sp.slots_len]; exact hlt) hwf
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗
        ptsToUninit ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env1 st1.nextId
      ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join)
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have hsp_ok : checkMemSPAligned (.str .X64 rt (.PreIndex .sp imm)) rb = true :=
    fnStateRel_checkAddrSPAligned hrel _
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.str .X64 rt (.PreIndex .sp imm)) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff,
            leBytes64 (rb.readReg64 rt),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeReg64 .sp (rb.sp + imm)) := by
    dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, MachineRegs.readReg64]
    rw [hea_eq', atomOff_add4]
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval (length_leBytes64 _) ?_
  have hrepack : ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some sv)]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo_to_slotOwn8 hnon32 hden
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)

theorem liftFnInst_private_str_postSp_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt : Reg} {imm : BitVec 64}
    {st st1 st' : FnLiftState} {slotId : Nat} {sv : SymVal}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .str .X64 rt (.PostIndex .sp imm), reloc := .none } = true)
    (hlo : -(Int.ofNat lay.frameSize) ≤ st.spOff + imm.toInt)
    (hhi : st.spOff + imm.toInt ≤ 0)
    (hal : (st.spOff + imm.toInt) % 16 = 0)
    (hres : resolveDirectPrivateSlot lay .sp st 0#64 8 = some slotId)
    (hsym : readRegSymForSlot64 st rt = some (sv, st1))
    (hset : ({ st1 with spOff := st.spOff + imm.toInt } : FnLiftState).setLoc (.slot slotId) (some sv) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  let newOff : Int := st.spOff + imm.toInt
  have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
    dsimp only [newOff]
    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
  obtain ⟨hwr, _, _, _⟩ := fnSetLoc_meta hset
  have pr := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym
  obtain ⟨env1, hrel1, hpres01, ⟨hnon32, hwf, hden⟩, hwp1⟩ :=
    fnPureRunAt_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hrel1_sp := fnStateRel_setSpOff hrel1 hsp_new ⟨hlo, hhi⟩ hal
  have hmono : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P := by
    rw [pr.slots_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (framePrivateOwn_mono_env hpres01 hrel.slots_wf))))
  refine Reaches.conseq hmono (fun _ => Entails.rfl) ?_
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  have hea_eq' : rb.sp = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
    simpa [MachineRegs.readReg64, BitVec.add_zero] using hea_eq
  obtain ⟨hlt, Hole, hfo, hup⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env1) (nextId := st1.nextId)
    hvalid hrel1.slots_len hfind
  have hst'_eq : st' = { st1 with spOff := newOff, slots := st1.slots.set slotId (some sv) } := by
    simp only [FnLiftState.setLoc, hrel1.slots_len, decide_eq_true hlt, ↓reduceIte, Option.some.injEq] at hset
    exact hset.symm
  have hrel' : FnStateRel pl lay rb0 st' env1 (rb.writeReg64 .sp (rb.sp + imm)) atomBase := by
    rw [hst'_eq]; exact fnSetSlot_stateRel hrel1_sp (by rw [hrel1_sp.slots_len]; exact hlt) hwf
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗
        ptsToUninit ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env1 st1.nextId
      ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join)
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        slotOwn pl rb0 env1 st1.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((st1.slots[slotId]?).join) atomBase
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have hsp_ok : checkMemSPAligned (.str .X64 rt (.PostIndex .sp imm)) rb = true :=
    fnStateRel_checkAddrSPAligned hrel _
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.str .X64 rt (.PostIndex .sp imm)) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff,
            leBytes64 (rb.readReg64 rt),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeReg64 .sp (rb.sp + imm)) := by
    dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, MachineRegs.readReg64]
    rw [hea_eq', atomOff_add4]
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval (length_leBytes64 _) ?_
  have hrepack : ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some sv)]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn (rb.writeReg64 .sp (rb.sp + imm)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (rb.readReg64 rt)) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo_to_slotOwn8 hnon32 hden
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env1 P _ hrel' hwp1)

theorem liftFnInst_private_str32_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {rt rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st1 st' : FnLiftState} {slotId id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .str .W32 rt addr, reloc := .none } = true)
    (hres : resolveDirectPrivateSlot lay rn st imm 8 = some slotId)
    (hr : st.readReg32 rt = some (id, st1))
    (hset : st1.setLoc (.slot slotId) (some (.ssa id .i32)) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, _, _, _⟩ := fnSetLoc_meta hset
  have pr := fnReadReg32_run (lay := lay) (pl := pl) (callees := callees) (rb0 := rb0) (rb := rb) hr
  obtain ⟨env1, hrel1, hpres01, ⟨hid, hval⟩, hwp1⟩ :=
    fnPureRun_exec pr (hrev.symm.trans hwr).symm hrel hwp
  have hmono : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P := by
    rw [pr.slots_eq]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (framePrivateOwn_mono_env hpres01 hrel.slots_wf))))
  refine Reaches.conseq hmono (fun _ => Entails.rfl) ?_
  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
  obtain ⟨hlt, Hole, hfo, hup⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env1) (nextId := st1.nextId)
    hvalid hrel1.slots_len hfind
  have hst'_eq : st' = { st1 with slots := st1.slots.set slotId (some (.ssa id .i32)) } := by
    simp only [FnLiftState.setLoc, hrel1.slots_len, decide_eq_true hlt, ↓reduceIte, Option.some.injEq] at hset
    exact hset.symm
  have hrel' : FnStateRel pl lay rb0 st' env1 rb atomBase := by
    rw [hst'_eq]; exact fnSetSlot_stateRel hrel1 (by rw [hrel1.slots_len]; exact hlt) hid
  let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st1.nextId st1.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗ ptsToUninit ea 4 ∗
        (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env1 st1.nextId ea 8 ((st1.slots[slotId]?).join)
    have hsplit : ptsToUninit ea 8 = ptsToUninit ea 4 ∗ ptsToUninit (ea + 4#64) 4 :=
      ptsToUninit_add (addr := ea) (m := 4) (n := 4) (by decide)
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env1 st1.nextId ea 8 ((st1.slots[slotId]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        slotOwn pl rb0 env1 st1.nextId ea 8 ((st1.slots[slotId]?).join) atomBase
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by rw [hsplit]; sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have hsp_ok : checkMemSPAligned (.str .W32 rt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.str .W32 rt addr) rb =
      some (ea, leBytes32 (rb.readReg32 rt),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb) := by
    dsimp only [evalMemWrite?]; rw [haddr_eq, hea_eq]
    dsimp only [applyAddrWritebackPure, encodeMemSizedPure, MachineRegs.readReg32]; rw [atomOff_add4]
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval (length_leBytes32 _) ?_
  have hrepack : ctx ∗ regsOwn rb ∗
      ptsTo ea .full (leBytes32 (rb.readReg32 rt)) ∗
      (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn rb ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some (.ssa id .i32))]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗
        ptsTo ea .full (leBytes32 (rb.readReg32 rt)) ∗
        (ptsToUninit (ea + 4#64) 4 ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        ((ptsTo ea .full (leBytes32 (rb.readReg32 rt)) ∗ ptsToUninit (ea + 4#64) 4) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ (sepConj_mono_left _ ?_))))
    exact ptsTo32_to_slotOwn8 hval
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env1 P rb hrel' hwp1)

theorem liftFnInst_stp_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {w : RegWidth} {rt1 rt2 : Reg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .stp w rt1 rt2 addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .stp w rt1 rt2 addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  have hstp_core : ∀ (stBase : FnLiftState) (env2 : List Val) (rbNext : MachineRegs)
      (slotOff s1 s2 : Nat) (sv1 sv2 : SymVal),
      stBase.slots = st.slots →
      (∀ id, id < st.nextId → envGet env2 (toDeBruijn stBase.nextId id) = envGet env (toDeBruijn st.nextId id)) →
      FnStateRel pl lay rb0 stBase env2 rbNext atomBase →
      lay.findSlotExact slotOff 8 = some s1 →
      lay.findSlotExact (slotOff + 8) 8 = some s2 →
      (∀ id, sv1 ≠ .ssa id .i32) →
      (∀ id, sv2 ≠ .ssa id .i32) →
      symValWf stBase.nextId sv1 →
      symValWf stBase.nextId sv2 →
      symValDenotes64 pl rb0 env2 stBase.nextId sv1 (rb.readReg64 rt1) atomBase →
      symValDenotes64 pl rb0 env2 stBase.nextId sv2 (rb.readReg64 rt2) atomBase →
      (do let st1 ← stBase.setLoc (.slot s1) (some sv1); st1.setLoc (.slot s2) (some sv2)) = some st' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env2 P k →
      evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.stp .W64 rt1 rt2 addr) rb =
        some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff,
              leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2),
              pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rbNext) →
      w = .W64 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
    intro stBase env2 rbNext slotOff s1 s2 sv1 sv2 hslB hpres02 hrelB hf1 hf2
      hnon32_1 hnon32_2 hwf1 hwf2 hden1 hden2 hsets hwp2 heval hw64
    subst hw64
    have hmono : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
        ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 stBase.nextId stBase.slots atomBase ∗ P := by
      rw [hslB]
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
        (framePrivateOwn_mono_env hpres02 hrel.slots_wf))))
    refine Reaches.conseq hmono (fun _ => Entails.rfl) ?_
    obtain ⟨hlt1, hlt2, _, Hole, hfo, hup⟩ := framePrivateOwn_slot_pair_update
      (rb0 := rb0) (env := env2) (nextId := stBase.nextId) hvalid hrelB.slots_len hf1 hf2
    have hst'_eq : st' = { stBase with slots := (stBase.slots.set s1 (some sv1)).set s2 (some sv2) } := by
      simp only [bind, Option.bind, FnLiftState.setLoc, hrelB.slots_len,
        decide_eq_true hlt1, ↓reduceIte, List.length_set, decide_eq_true hlt2, Option.some.injEq] at hsets
      exact hsets.symm
    have hrel' : FnStateRel pl lay rb0 st' env2 rbNext atomBase := by
      rw [hst'_eq]
      have h1 := fnSetSlot_stateRel hrelB (by rw [hrelB.slots_len]; exact hlt1) hwf1
      exact fnSetSlot_stateRel h1 (by simp [hrelB.slots_len]; exact hlt2) hwf2
    have hsp_ok : checkMemSPAligned (.stp .W64 rt1 rt2 addr) rb = true :=
      fnStateRel_checkAddrSPAligned hrel addr
    let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
    have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 stBase.nextId stBase.slots atomBase ∗ P ⊢
        |==> (ctx ∗ regsOwn rb ∗ ptsToUninit ea 16 ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
      rw [hfo]
      have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env2 stBase.nextId ea 8 ((stBase.slots[s1]?).join)
      have h2 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env2 stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join)
      have h12 : (slotOwn pl rb0 env2 stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
          slotOwn pl rb0 env2 stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase) ⊢
          |==> ptsToUninit ea 16 := by
        refine Entails.trans (sepConj_mono h1 h2) ?_
        refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
        have hsum : (8 : Nat) + 8 ≤ 2 ^ 64 := by decide
        have hadd := ptsToUninit_add (addr := ea) (m := 8) (n := 8) hsum
        exact Entails.of_eq hadd.symm
      refine Entails.trans (Entails.of_eq (show
        ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          (slotOwn pl rb0 env2 stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
           slotOwn pl rb0 env2 stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase ∗ Hole) ∗ P =
        (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
          (slotOwn pl rb0 env2 stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
           slotOwn pl rb0 env2 stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase)
        by sep_perm)) ?_
      refine Entails.trans (sepConj_mono_right _ h12) (Entails.trans (bupd_frame_l _ _) ?_)
      exact bupd_mono (Entails.of_eq (by sep_perm))
    refine Reaches.bupd_left hbupd ?_
    have hlen16 : (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)).length = 16 := by
      simp
    refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval hlen16 ?_
    have hrepack : ctx ∗ regsOwn rbNext ∗
        ptsTo ea .full (leBytes64 (rb.readReg64 rt1) ++ leBytes64 (rb.readReg64 rt2)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
        ctx ∗ regsOwn rbNext ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots atomBase ∗ P := by
      rw [hst'_eq]; dsimp only; rw [← hup (some sv1) (some sv2)]
      have hsplit := ptsTo_append (addr := ea) (dq := .full)
        (bs1 := leBytes64 (rb.readReg64 rt1)) (bs2 := leBytes64 (rb.readReg64 rt2))
        (by simp)
      rw [hsplit, length_leBytes64]
      refine Entails.trans (Entails.of_eq (show
        ctx ∗ regsOwn rbNext ∗
          (ptsTo ea .full (leBytes64 (rb.readReg64 rt1)) ∗
           ptsTo (ea + 8#64) .full (leBytes64 (rb.readReg64 rt2))) ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
        ctx ∗ regsOwn rbNext ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          (ptsTo ea .full (leBytes64 (rb.readReg64 rt1)) ∗
           ptsTo (ea + 8#64) .full (leBytes64 (rb.readReg64 rt2)) ∗ Hole) ∗ P
        by sep_perm)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
      exact sepConj_mono (ptsTo_to_slotOwn8 hnon32_1 hden1) (sepConj_mono_left _ (ptsTo_to_slotOwn8 hnon32_2 hden2))
    exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env2 P rbNext hrel' hwp2)
  unfold liftFnInst at hlift; dsimp only at hlift
  cases w with
  | W32 =>
    cases addr with
    | Offset _ _ | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
      exact liftFnStpGen32_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | _ => simp at hlift
  | W64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
      | none =>
        rw [hpair] at hlift
        exact liftFnStpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | some sp =>
        rcases sp with ⟨s1, s2⟩; simp only [hpair, bind, Option.bind] at hlift
        cases hsym1 : readRegSymForSlot64 st rt1 with
        | none => simp [hsym1] at hlift
        | some p1 =>
          rcases p1 with ⟨sv1, st1⟩; simp only [hsym1] at hlift
          cases hsym2 : readRegSymForSlot64 st1 rt2 with
          | none => simp [hsym2] at hlift
          | some p2 =>
            rcases p2 with ⟨sv2, st2⟩; simp only [hsym2] at hlift
            have hrev2 : st2.revOps = delta ++ st.revOps := by
              cases hs1 : st2.setLoc (.slot s1) (some sv1) with
              | none => simp [hs1] at hlift
              | some st3 =>
                simp only [hs1] at hlift
                obtain ⟨hr1, _, _, _⟩ := fnSetLoc_meta hs1
                obtain ⟨hr2, _, _, _⟩ := fnSetLoc_meta hlift
                exact (hr2.trans hr1).symm.trans hrev
            have pr1 := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym1
            have pr2 := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym2
            have pr12 := pr1.bind pr2
            obtain ⟨env2, hrel2, hpres02,
              ⟨⟨env1, ⟨hnon32_1, hwf1, hden1⟩, hpres12⟩, ⟨hnon32_2, hwf2, hden2⟩⟩, hwp2⟩ :=
              fnPureRunAt_exec pr12 hrev2 hrel hwp
            have hwf1' : symValWf st2.nextId sv1 := symValWf_mono pr2.nextId_le hwf1
            have hden1' : symValDenotes64 pl rb0 env2 st2.nextId sv1 (rb.readReg64 rt1) atomBase :=
              symValDenotes64_mono hpres12 hwf1 hden1
            obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
            refine hstp_core st2 env2 rb slotOff s1 s2 sv1 sv2 pr12.slots_eq hpres02 hrel2 hf1 hf2
              hnon32_1 hnon32_2 hwf1' hwf2 hden1' hden2 hlift hwp2 ?_ rfl
            dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure]
            rw [hea_eq, atomOff_add4]
    | PreIndex rn imm =>
      cases rn with
      | gpr _ | xzr =>
        exact liftFnStpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | sp =>
        dsimp only at hlift
        let newOff : Int := st.spOff + imm.toInt
        by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
            decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
        · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          let st0 : FnLiftState := { st with spOff := newOff }
          have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
            dsimp only [newOff]
            rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
          have hrel0 := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
          cases hpair : resolveDirectPrivateSlotPair lay .sp st0 0#64 with
          | none => simp [st0, newOff, hpair] at hlift
          | some sp =>
            rcases sp with ⟨s1, s2⟩; simp only [st0, newOff, hpair, bind, Option.bind] at hlift
            cases hsym1 : readRegSymForSlot64 st rt1 with
            | none => simp [hsym1] at hlift
            | some p1 =>
              rcases p1 with ⟨sv1, st1⟩; simp only [hsym1] at hlift
              cases hsym2 : readRegSymForSlot64 st1 rt2 with
              | none => simp [hsym2] at hlift
              | some p2 =>
                rcases p2 with ⟨sv2, st2⟩; simp only [hsym2] at hlift
                let st3 : FnLiftState := { st2 with spOff := newOff }
                have hrev2 : st2.revOps = delta ++ st.revOps := by
                  cases hs1 : st3.setLoc (.slot s1) (some sv1) with
                  | none => simp [st3, newOff, hs1] at hlift
                  | some st4 =>
                    simp only [st3, newOff, hs1] at hlift
                    obtain ⟨hr1, _, _, _⟩ := fnSetLoc_meta hs1
                    obtain ⟨hr2, _, _, _⟩ := fnSetLoc_meta hlift
                    exact (hr2.trans hr1).symm.trans hrev
                have pr1 := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym1
                have pr2 := readRegSymForSlot64_run (pl := pl) (lay := lay) (callees := callees) (rb0 := rb0) (rb := rb) (atomBase := atomBase) hsym2
                have pr12 := pr1.bind pr2
                obtain ⟨env2, hrel2, hpres02,
                  ⟨⟨env1, ⟨hnon32_1, hwf1, hden1⟩, hpres12⟩, ⟨hnon32_2, hwf2, hden2⟩⟩, hwp2⟩ :=
                  fnPureRunAt_exec pr12 hrev2 hrel hwp
                have hwf1' : symValWf st3.nextId sv1 := symValWf_mono pr2.nextId_le hwf1
                have hden1' : symValDenotes64 pl rb0 env2 st3.nextId sv1 (rb.readReg64 rt1) atomBase :=
                  symValDenotes64_mono hpres12 hwf1 hden1
                have hrel3 := fnStateRel_setSpOff hrel2 hsp_new hcond.1 hcond.2
                obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel0 hpair
                have hea_eq' : rb.sp + imm =
                    (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
                  have hsp0 : (rb.writeReg64 .sp (rb.sp + imm)).readReg64 .sp + 0#64 = rb.sp + imm := by
                    simp [MachineRegs.writeReg64, MachineRegs.readReg64]
                  exact hsp0.symm.trans hea_eq
                refine hstp_core st3 env2 (rb.writeReg64 .sp (rb.sp + imm)) slotOff s1 s2 sv1 sv2
                  pr12.slots_eq hpres02 hrel3 hf1 hf2 hnon32_1 hnon32_2 hwf1' hwf2 hden1' hden2 hlift hwp2 ?_ rfl
                dsimp only [evalMemWrite?, evalAddrModePure, applyAddrWritebackPure, encodeMemSizedPure, MachineRegs.readReg64]
                rw [hea_eq', atomOff_add4]
        · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift
          cases hlift
    | UnscaledOffset _ _ | PostIndex _ _ =>
      exact liftFnStpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
    | RegOffset _ _ _ _ => simp at hlift

theorem liftFnInst_ldp_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {w : RegWidth} {signed : Bool} {rt1 rt2 : Reg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldp w signed rt1 rt2 addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .ldp w signed rt1 rt2 addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  have hldp_core : ∀ (stBase : FnLiftState) (rbBase : MachineRegs) (slotOff s1 s2 : Nat) (sv1 sv2 : SymVal),
      stBase.nextId = st.nextId →
      stBase.revOps = st.revOps →
      stBase.slots = st.slots →
      FnStateRel pl lay rb0 stBase env rbBase atomBase →
      lay.findSlotExact slotOff 8 = some s1 →
      lay.findSlotExact (slotOff + 8) 8 = some s2 →
      (st.slots[s1]?).join = some sv1 →
      (st.slots[s2]?).join = some sv2 →
      (∀ id, sv1 ≠ .ssa id .i32) →
      (∀ id, sv2 ≠ .ssa id .i32) →
      (do let st1 ← stBase.writeGpr rt1 sv1; st1.writeGpr rt2 sv2) = some st' →
      (evalAddrModePure rb addr).1 = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff →
      applyAddrWritebackPure rb (evalAddrModePure rb addr).2 = rbBase →
      w = .W64 → signed = false →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
    intro stBase rbBase slotOff s1 s2 sv1 sv2 hnB hrB hslB hrelB hf1 hf2 hsl1 hsl2 hnon32_1 hnon32_2 hws hea hwb hw64 hns
    subst hw64; subst hns
    cases hw1 : stBase.writeGpr rt1 sv1 with
    | none => simp [hw1] at hws
    | some st1 =>
      simp only [hw1, bind, Option.bind] at hws
      obtain ⟨hwr1, hn1, hsl1m, _, _⟩ := fnWriteGpr_meta hw1
      obtain ⟨hwr2, hn2, hsl2m, _, _⟩ := fnWriteGpr_meta hws
      have hd : delta = [] := List.append_cancel_right (hrev.symm.trans (hwr2.trans (hwr1.trans hrB)))
      subst hd
      obtain ⟨_, _, _, Hole, hfo, _⟩ := framePrivateOwn_slot_pair_update
        (rb0 := rb0) (env := env) (nextId := st.nextId) hvalid hrel.slots_len hf1 hf2
      let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
      rw [hfo, hsl1, hsl2, slotOwn8_some_eq _ _ _ _ _ hnon32_1, slotOwn8_some_eq _ _ _ _ _ hnon32_2]
      refine Reaches.conseq (Entails.of_eq (show
        ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          ((∃ₛ v1, ⌜symValDenotes64 pl rb0 env st.nextId sv1 v1 atomBase⌝ ∗ ptsTo ea .full (leBytes64 v1)) ∗
           (∃ₛ v2, ⌜symValDenotes64 pl rb0 env st.nextId sv2 v2 atomBase⌝ ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
           Hole) ∗ P =
        (∃ₛ v2, ∃ₛ v1, ⌜symValDenotes64 pl rb0 env st.nextId sv1 v1 atomBase⌝ ∗ ⌜symValDenotes64 pl rb0 env st.nextId sv2 v2 atomBase⌝ ∗
          ctx ∗ regsOwn rb ∗ (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
        by
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          congr 1; funext v2; congr 1; funext v1; sep_perm)) (fun _ => Entails.rfl) ?_
      apply Reaches.exists_left; intro v2
      apply Reaches.exists_left; intro v1
      apply Reaches.pure_left; intro hden1
      apply Reaches.pure_left; intro hden2
      have hwf1 := hrel.slots_wf s1 sv1 hsl1
      have hwf2 := hrel.slots_wf s2 sv2 hsl2
      have hrel1 := fnWriteGpr_stateRel (v := v1) hrelB hw1 (by rw [hnB]; exact hwf1) (by rw [hnB]; exact hden1)
      have hrel2 := fnWriteGpr_stateRel (v := v2) hrel1 hws (by rw [hn1, hnB]; exact hwf2) (by rw [hn1, hnB]; exact hden2)
      have hjoin := ptsTo_append (addr := ea) (dq := .full) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2)
        (by simp)
      rw [length_leBytes64] at hjoin
      refine Reaches.conseq (Entails.of_eq (by rw [← hjoin])) (fun _ => Entails.rfl) ?_
      have hsp_ok : checkMemSPAligned (.ldp .W64 false rt1 rt2 addr) rb = true :=
        fnStateRel_checkAddrSPAligned hrel addr
      have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldp .W64 false rt1 rt2 addr) rb = some (ea, 16) := by
        dsimp only [evalMemReadAddr?, MemWidth.bytes]; rw [hea]; rfl
      have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
          (.ldp .W64 false rt1 rt2 addr) rb (leBytes64 v1 ++ leBytes64 v2) =
          some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
            (rbBase.writeReg64 rt1 v1).writeReg64 rt2 v2) := by
        change some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
          ((applyAddrWritebackPure rb (evalAddrModePure rb addr).2).writeReg64 rt1
              (word64OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 0)).writeReg64 rt2
            (word64OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 8)) = _
        rw [hwb, word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
            word64OfBytesLE_leBytes64, atomOff_add4]
      have hlen16 : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp
      refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had hlen16 hfin ?_
      have hrepack : ctx ∗ regsOwn ((rbBase.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
          ptsTo ea .full (leBytes64 v1 ++ leBytes64 v2) ∗
          (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
          ctx ∗ regsOwn ((rbBase.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
          StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
        rw [hn2, hn1, hnB, hsl2m, hsl1m, hslB, hfo, hsl1, hsl2, hjoin]
        refine Entails.trans (Entails.of_eq (show
          ctx ∗ regsOwn ((rbBase.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
            (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
            (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
          ctx ∗ regsOwn ((rbBase.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
            StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
            (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2) ∗ Hole) ∗ P
          by sep_perm)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
        exact sepConj_mono (ptsTo_to_slotOwn8 hnon32_1 hden1) (sepConj_mono_left _ (ptsTo_to_slotOwn8 hnon32_2 hden2))
      exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel2 hwp)
  unfold liftFnInst at hlift; dsimp only at hlift
  cases w with
  | W32 =>
    cases signed with
    | true => simp at hlift
    | false =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        by_cases heq : (rt1 == rt2) = true
        · simp [heq] at hlift
        · have heqf : (rt1 == rt2) = false := Bool.eq_false_iff.mpr heq
          cases hsa : resolveDirectStackArg lay rn st imm 8 with
          | some p =>
            rcases p with ⟨slotIdx, byteOff⟩
            cases byteOff with
            | zero => simp [hsa] at hlift
            | succ _ =>
              simp only [hsa, heqf, Bool.false_eq_true, ↓reduceIte] at hlift
              exact liftFnLdpGen32_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | none =>
            simp only [hsa, heqf, Bool.false_eq_true, ↓reduceIte] at hlift
            exact liftFnLdpGen32_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
        exact liftFnLdpGen32_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | _ => simp at hlift
  | W64 =>
    cases signed with
    | true =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        by_cases heq : (rt1 == rt2) = true
        · simp [heq] at hlift
        · have heqf : (rt1 == rt2) = false := Bool.eq_false_iff.mpr heq
          cases hsa : resolveDirectStackArg lay rn st imm 8 with
          | some p =>
            rcases p with ⟨slotIdx, byteOff⟩
            cases byteOff with
            | zero => simp [hsa] at hlift
            | succ _ =>
              simp only [hsa, heqf, Bool.false_eq_true, ↓reduceIte] at hlift
              exact liftFnLdpGenSW_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | none =>
            simp only [hsa, heqf, Bool.false_eq_true, ↓reduceIte] at hlift
            exact liftFnLdpGenSW_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | UnscaledOffset _ _ | PreIndex _ _ | PostIndex _ _ =>
        exact liftFnLdpGenSW_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | _ => simp at hlift
    | false =>
      cases addr with
      | Offset rn imm =>
        dsimp only at hlift
        by_cases heq : (rt1 == rt2) = true
        · simp [heq] at hlift
        · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hlift
          cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
          | none =>
            rw [hpair] at hlift; dsimp only at hlift
            cases hsap : resolveDirectStackArgPair lay rn st imm with
            | some p => rcases p with ⟨s1, s2⟩; simp [hsap] at hlift
            | none =>
              rw [hsap] at hlift
              exact liftFnLdpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
          | some sp =>
            rcases sp with ⟨s1, s2⟩; simp only [hpair, bind, Option.bind] at hlift
            cases hsl1 : readPrivateSlot64 st s1 with
            | none => simp [hsl1] at hlift
            | some sv1 =>
              simp only [hsl1] at hlift
              cases hsl2 : readPrivateSlot64 st s2 with
              | none => simp [hsl2] at hlift
              | some sv2 =>
                simp only [hsl2] at hlift
                obtain ⟨hsl1', hn1⟩ := readPrivateSlot64_spec hsl1
                obtain ⟨hsl2', hn2⟩ := readPrivateSlot64_spec hsl2
                obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
                exact hldp_core st rb slotOff s1 s2 sv1 sv2 rfl rfl rfl hrel hf1 hf2 hsl1' hsl2' hn1 hn2 hlift
                  (by simpa [evalAddrModePure] using hea_eq) rfl rfl rfl
      | PostIndex rn imm =>
        cases rn with
        | gpr _ | xzr =>
          exact liftFnLdpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
        | sp =>
          dsimp only at hlift
          by_cases heq : (rt1 == rt2) = true
          · simp [heq] at hlift
          · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hlift
            cases hpair : resolveDirectPrivateSlotPair lay .sp st 0#64 with
            | none => simp [hpair] at hlift
            | some sp =>
              rcases sp with ⟨s1, s2⟩; simp only [hpair, bind, Option.bind] at hlift
              cases hsl1 : readPrivateSlot64 st s1 with
              | none => simp [hsl1] at hlift
              | some sv1 =>
                simp only [hsl1] at hlift
                cases hsl2 : readPrivateSlot64 st s2 with
                | none => simp [hsl2] at hlift
                | some sv2 =>
                  simp only [hsl2] at hlift
                  obtain ⟨hsl1', hn1⟩ := readPrivateSlot64_spec hsl1
                  obtain ⟨hsl2', hn2⟩ := readPrivateSlot64_spec hsl2
                  let newOff : Int := st.spOff + imm.toInt
                  by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                      decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
                  · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                    let st0 : FnLiftState := { st with spOff := newOff }
                    have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
                      dsimp only [newOff]
                      rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                    have hrel0 := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
                    obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
                    exact hldp_core st0 (rb.writeReg64 .sp (rb.sp + imm)) slotOff s1 s2 sv1 sv2
                      rfl rfl rfl hrel0 hf1 hf2 hsl1' hsl2' hn1 hn2 hlift
                      (by simpa [evalAddrModePure, BitVec.add_zero] using hea_eq)
                      (by simp [evalAddrModePure, applyAddrWritebackPure, MachineRegs.readReg64]) rfl rfl
                  · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift
                    cases hlift
      | UnscaledOffset _ _ | PreIndex _ _ =>
        exact liftFnLdpGen_sound hvalid hctx hatom_align hchk hlift hrev hrel hwp hcont
      | RegOffset _ _ _ _ => simp at hlift

/-! ## Private-Slot Callee-Saved SIMD (`d8`–`d15`) Save/Restore Soundness -/

private theorem truncate64_zeroExtend128 (v : BitVec 64) : (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_toNat_eq; simp

theorem liftFnInst_private_ldrSimdD_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {vt : VReg} {addr : AddrMode}
    {st stBase st' : FnLiftState} {slotId slotOff : Nat} {c : SimdCalleeReg}
    {delta opsTail : List Op} {env : List Val} {rb rbBase : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldrSimd .D64 vt addr, reloc := .none } = true)
    (hvt : vt = c.toIdx)
    (hfind : lay.findSlotExact slotOff 8 = some slotId)
    (hslot : (st.slots[slotId]?).join = some (.savedD c))
    (hea : (evalAddrModePure rb addr).1 = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addr).2 = rbBase)
    (hrevB : stBase.revOps = st.revOps)
    (hnB : stBase.nextId = st.nextId)
    (hslB : stBase.slots = st.slots)
    (hst' : st' = stBase.restoreDSaved c)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hrelB : FnStateRel pl lay rb0 stBase env rbBase atomBase)
    (hrev : st'.revOps = delta ++ st.revOps)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  subst hvt; subst hst'
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hrevB)
  subst hd
  obtain ⟨_, Hole, hfo, _⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env) (nextId := st.nextId)
    hvalid hrel.slots_len hfind
  have hnon32 : ∀ id, SymVal.savedD c ≠ .ssa id .i32 := fun _ h => by cases h
  rw [hfo, hslot, slotOwn8_some_eq _ _ _ _ _ hnon32]
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c) v atomBase⌝ ∗
          ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v)) ∗
        Hole) ∗ P =
    (∃ₛ v, ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c) v atomBase⌝ ∗
      ctx ∗ regsOwn rb ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
    by simp only [sepExists_sepConj_left, sepExists_sepConj_right]; congr 1; funext v; sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.exists_left; intro v
  apply Reaches.pure_left; intro hden
  have hrel' := fnRestoreDSaved_stateRel (val := v.zeroExtend 128) hrelB
    ((truncate64_zeroExtend128 v).trans hden)
  have hsp_ok : checkMemSPAligned (.ldrSimd .D64 c.toIdx addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 c.toIdx addr) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff, 8) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]; rw [hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 c.toIdx addr) rb (leBytes64 v) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        rbBase.writeVReg128 c.toIdx (v.zeroExtend 128)) := by
    dsimp only [evalMemReadFinish?, decodeSimdSizedPure]
    rw [hwb, word64OfBytesLE_leBytes64, atomOff_add4]
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
  have hrepack : ctx ∗ regsOwn (rbBase.writeVReg128 c.toIdx (v.zeroExtend 128)) ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rbBase.writeVReg128 c.toIdx (v.zeroExtend 128)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env (stBase.restoreDSaved c).nextId (stBase.restoreDSaved c).slots atomBase ∗ P := by
    dsimp only [FnLiftState.restoreDSaved]
    rw [hnB, hslB, hfo, hslot]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn (rbBase.writeVReg128 c.toIdx (v.zeroExtend 128)) ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn (rbBase.writeVReg128 c.toIdx (v.zeroExtend 128)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 v) ∗ Hole) ∗ P
      by sep_perm)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_left _ (ptsTo_to_slotOwn8 hnon32 hden)))))
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel' hwp)

theorem liftFnInst_private_strSimdD_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {vt : VReg} {addr : AddrMode}
    {st stBase st' : FnLiftState} {slotId slotOff : Nat} {c : SimdCalleeReg}
    {delta opsTail : List Op} {env : List Val} {rb rbNext : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .strSimd .D64 vt addr, reloc := .none } = true)
    (hof : SimdCalleeReg.ofVReg? vt = some c)
    (hbit : st.dSaved.getLsbD c.bitIdx = true)
    (hfind : lay.findSlotExact slotOff 8 = some slotId)
    (hrevB : stBase.revOps = st.revOps)
    (hnB : stBase.nextId = st.nextId)
    (hslB : stBase.slots = st.slots)
    (hset : stBase.setLoc (.slot slotId) (some (.savedD c)) = some st')
    (hea : (evalAddrModePure rb addr).1 = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addr).2 = rbNext)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hrelB : FnStateRel pl lay rb0 stBase env rbNext atomBase)
    (hrev : st'.revOps = delta ++ st.revOps)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  obtain ⟨hwr, _, _, _⟩ := fnSetLoc_meta hset
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans (hwr.trans hrevB))
  subst hd
  have hvt : vt = c.toIdx := SimdCalleeReg.ofVReg?_eq_some hof
  have hval_eq : (rb.readVReg128 vt).truncate 64 = c.read rb0 := by
    rw [hvt, ← SimdCalleeReg.read_eq_readVReg128]; exact hrel.d_saved c hbit
  obtain ⟨hlt, Hole, hfo, hup⟩ := framePrivateOwn_slot_update (rb0 := rb0) (env := env) (nextId := stBase.nextId)
    hvalid hrelB.slots_len hfind
  have hst'_eq : st' = { stBase with slots := stBase.slots.set slotId (some (.savedD c)) } := by
    simp only [FnLiftState.setLoc, hrelB.slots_len, decide_eq_true hlt, ↓reduceIte, Option.some.injEq] at hset
    exact hset.symm
  have hrel' : FnStateRel pl lay rb0 st' env rbNext atomBase := by
    rw [hst'_eq]; exact fnSetSlot_stateRel hrelB (by rw [hrelB.slots_len]; exact hlt) trivial
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗
        ptsToUninit ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [← hnB, ← hslB, hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env stBase.nextId
      ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((stBase.slots[slotId]?).join)
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env stBase.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((stBase.slots[slotId]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        slotOwn pl rb0 env stBase.nextId ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) 8 ((stBase.slots[slotId]?).join) atomBase
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h1) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have hsp_ok : checkMemSPAligned (.strSimd .D64 vt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.strSimd .D64 vt addr) rb =
      some ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff,
            leBytes64 (c.read rb0),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rbNext) := by
    dsimp only [evalMemWrite?, encodeSimdSizedPure]
    rw [hea, hwb, hval_eq, atomOff_add4]
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval (length_leBytes64 _) ?_
  have hrepack : ctx ∗ regsOwn rbNext ∗
      ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (c.read rb0)) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn rbNext ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some (.savedD c))]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rbNext ∗
        ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (c.read rb0)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn rbNext ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ((rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff) .full (leBytes64 (c.read rb0)) ∗ Hole) ∗ P
      by sep_perm)) ?_
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _
      (sepConj_mono_left _ (ptsTo_to_slotOwn8 (fun _ h => by cases h) rfl)))))
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P rbNext hrel' hwp)

theorem liftFnInst_private_ldpSimdD_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {vt1 vt2 : VReg} {addr : AddrMode}
    {st stBase st' : FnLiftState} {slotOff s1 s2 : Nat} {c1 c2 : SimdCalleeReg}
    {delta opsTail : List Op} {env : List Val} {rb rbBase : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldpSimd .D64 vt1 vt2 addr, reloc := .none } = true)
    (hvt1 : vt1 = c1.toIdx) (hvt2 : vt2 = c2.toIdx)
    (hf1 : lay.findSlotExact slotOff 8 = some s1)
    (hf2 : lay.findSlotExact (slotOff + 8) 8 = some s2)
    (hsl1 : (st.slots[s1]?).join = some (.savedD c1))
    (hsl2 : (st.slots[s2]?).join = some (.savedD c2))
    (hea : (evalAddrModePure rb addr).1 = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addr).2 = rbBase)
    (hrevB : stBase.revOps = st.revOps)
    (hnB : stBase.nextId = st.nextId)
    (hslB : stBase.slots = st.slots)
    (hst' : st' = (stBase.restoreDSaved c1).restoreDSaved c2)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hrelB : FnStateRel pl lay rb0 stBase env rbBase atomBase)
    (hrev : st'.revOps = delta ++ st.revOps)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  subst hvt1; subst hvt2; subst hst'
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans hrevB)
  subst hd
  obtain ⟨_, _, _, Hole, hfo, _⟩ := framePrivateOwn_slot_pair_update
    (rb0 := rb0) (env := env) (nextId := st.nextId) hvalid hrel.slots_len hf1 hf2
  let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
  have hnon32_1 : ∀ id, SymVal.savedD c1 ≠ .ssa id .i32 := fun _ h => by cases h
  have hnon32_2 : ∀ id, SymVal.savedD c2 ≠ .ssa id .i32 := fun _ h => by cases h
  rw [hfo, hsl1, hsl2, slotOwn8_some_eq _ _ _ _ _ hnon32_1, slotOwn8_some_eq _ _ _ _ _ hnon32_2]
  refine Reaches.conseq (Entails.of_eq (show
    ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      ((∃ₛ v1, ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c1) v1 atomBase⌝ ∗ ptsTo ea .full (leBytes64 v1)) ∗
       (∃ₛ v2, ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c2) v2 atomBase⌝ ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
       Hole) ∗ P =
    (∃ₛ v2, ∃ₛ v1,
      ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c1) v1 atomBase⌝ ∗
      ⌜symValDenotes64 pl rb0 env st.nextId (.savedD c2) v2 atomBase⌝ ∗
      ctx ∗ regsOwn rb ∗ (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P))
    by
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      congr 1; funext v2
      congr 1; funext v1
      sep_perm)) (fun _ => Entails.rfl) ?_
  apply Reaches.exists_left; intro v2
  apply Reaches.exists_left; intro v1
  apply Reaches.pure_left; intro hden1
  apply Reaches.pure_left; intro hden2
  have hrel1 := fnRestoreDSaved_stateRel (val := v1.zeroExtend 128) hrelB
    ((truncate64_zeroExtend128 v1).trans hden1)
  have hrel2 := fnRestoreDSaved_stateRel (val := v2.zeroExtend 128) hrel1
    ((truncate64_zeroExtend128 v2).trans hden2)
  have hjoin := ptsTo_append (addr := ea) (dq := .full) (bs1 := leBytes64 v1) (bs2 := leBytes64 v2) (by simp)
  rw [length_leBytes64] at hjoin
  refine Reaches.conseq (Entails.of_eq (by rw [← hjoin])) (fun _ => Entails.rfl) ?_
  have hsp_ok : checkMemSPAligned (.ldpSimd .D64 c1.toIdx c2.toIdx addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldpSimd .D64 c1.toIdx c2.toIdx addr) rb = some (ea, 16) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]; rw [hea]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldpSimd .D64 c1.toIdx c2.toIdx addr) rb (leBytes64 v1 ++ leBytes64 v2) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        (rbBase.writeVReg128 c1.toIdx (v1.zeroExtend 128)).writeVReg128 c2.toIdx (v2.zeroExtend 128)) := by
    dsimp only [evalMemReadFinish?, decodeSimdSizedPure, SimdMemSize.bytes]
    rw [hwb, word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
        word64OfBytesLE_leBytes64, atomOff_add4]
  have hlen16 : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had hlen16 hfin ?_
  have hrepack : ctx ∗ regsOwn ((rbBase.writeVReg128 c1.toIdx (v1.zeroExtend 128)).writeVReg128 c2.toIdx (v2.zeroExtend 128)) ∗
      ptsTo ea .full (leBytes64 v1 ++ leBytes64 v2) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn ((rbBase.writeVReg128 c1.toIdx (v1.zeroExtend 128)).writeVReg128 c2.toIdx (v2.zeroExtend 128)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env ((stBase.restoreDSaved c1).restoreDSaved c2).nextId
        ((stBase.restoreDSaved c1).restoreDSaved c2).slots atomBase ∗ P := by
    dsimp only [FnLiftState.restoreDSaved]
    rw [hnB, hslB, hfo, hsl1, hsl2, hjoin]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn ((rbBase.writeVReg128 c1.toIdx (v1.zeroExtend 128)).writeVReg128 c2.toIdx (v2.zeroExtend 128)) ∗
        (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2)) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn ((rbBase.writeVReg128 c1.toIdx (v1.zeroExtend 128)).writeVReg128 c2.toIdx (v2.zeroExtend 128)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ea .full (leBytes64 v1) ∗ ptsTo (ea + 8#64) .full (leBytes64 v2) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
    exact sepConj_mono (ptsTo_to_slotOwn8 hnon32_1 hden1) (sepConj_mono_left _ (ptsTo_to_slotOwn8 hnon32_2 hden2))
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P _ hrel2 hwp)

theorem liftFnInst_private_stpSimdD_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {vt1 vt2 : VReg} {addr : AddrMode}
    {st stBase st' : FnLiftState} {slotOff s1 s2 : Nat} {c1 c2 : SimdCalleeReg}
    {delta opsTail : List Op} {env : List Val} {rb rbNext : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .stpSimd .D64 vt1 vt2 addr, reloc := .none } = true)
    (hof1 : SimdCalleeReg.ofVReg? vt1 = some c1)
    (hof2 : SimdCalleeReg.ofVReg? vt2 = some c2)
    (hbit1 : st.dSaved.getLsbD c1.bitIdx = true)
    (hbit2 : st.dSaved.getLsbD c2.bitIdx = true)
    (hf1 : lay.findSlotExact slotOff 8 = some s1)
    (hf2 : lay.findSlotExact (slotOff + 8) 8 = some s2)
    (hrevB : stBase.revOps = st.revOps)
    (hnB : stBase.nextId = st.nextId)
    (hslB : stBase.slots = st.slots)
    (hsets : (do let st1 ← stBase.setLoc (.slot s1) (some (.savedD c1))
                 st1.setLoc (.slot s2) (some (.savedD c2))) = some st')
    (hea : (evalAddrModePure rb addr).1 = (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff)
    (hwb : applyAddrWritebackPure rb (evalAddrModePure rb addr).2 = rbNext)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hrelB : FnStateRel pl lay rb0 stBase env rbNext atomBase)
    (hrev : st'.revOps = delta ++ st.revOps)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  have hvt1 : vt1 = c1.toIdx := SimdCalleeReg.ofVReg?_eq_some hof1
  have hvt2 : vt2 = c2.toIdx := SimdCalleeReg.ofVReg?_eq_some hof2
  have hval1 : (rb.readVReg128 vt1).truncate 64 = c1.read rb0 := by
    rw [hvt1, ← SimdCalleeReg.read_eq_readVReg128]; exact hrel.d_saved c1 hbit1
  have hval2 : (rb.readVReg128 vt2).truncate 64 = c2.read rb0 := by
    rw [hvt2, ← SimdCalleeReg.read_eq_readVReg128]; exact hrel.d_saved c2 hbit2
  obtain ⟨hlt1, hlt2, _, Hole, hfo, hup⟩ := framePrivateOwn_slot_pair_update
    (rb0 := rb0) (env := env) (nextId := stBase.nextId) hvalid hrelB.slots_len hf1 hf2
  have hst'_eq : st' = { stBase with slots := (stBase.slots.set s1 (some (.savedD c1))).set s2 (some (.savedD c2)) } := by
    simp only [bind, Option.bind, FnLiftState.setLoc, hrelB.slots_len,
      decide_eq_true hlt1, ↓reduceIte, List.length_set, decide_eq_true hlt2, Option.some.injEq] at hsets
    exact hsets.symm
  have hd : delta = [] := by
    have hrev' : st'.revOps = st.revOps := by rw [hst'_eq]; exact hrevB
    exact List.append_cancel_right (hrev.symm.trans hrev')
  subst hd
  have hrel' : FnStateRel pl lay rb0 st' env rbNext atomBase := by
    rw [hst'_eq]
    have h1 := fnSetSlot_stateRel (sv := .savedD c1) hrelB (by rw [hrelB.slots_len]; exact hlt1) trivial
    exact fnSetSlot_stateRel (sv := .savedD c2) h1 (by simp [hrelB.slots_len]; exact hlt2) trivial
  have hsp_ok : checkMemSPAligned (.stpSimd .D64 vt1 vt2 addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  let ea := (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff
  have hbupd : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P ⊢
      |==> (ctx ∗ regsOwn rb ∗ ptsToUninit ea 16 ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) := by
    rw [← hnB, ← hslB, hfo]
    have h1 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env stBase.nextId ea 8 ((stBase.slots[s1]?).join)
    have h2 := slotOwn_to_uninit (atomBase := atomBase) pl rb0 env stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join)
    have h12 : (slotOwn pl rb0 env stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
        slotOwn pl rb0 env stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase) ⊢
        |==> ptsToUninit ea 16 := by
      refine Entails.trans (sepConj_mono h1 h2) ?_
      refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
      have hadd := ptsToUninit_add (addr := ea) (m := 8) (n := 8) (by decide)
      exact Entails.of_eq hadd.symm
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (slotOwn pl rb0 env stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
         slotOwn pl rb0 env stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase ∗ Hole) ∗ P =
      (ctx ∗ regsOwn rb ∗ (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P)) ∗
        (slotOwn pl rb0 env stBase.nextId ea 8 ((stBase.slots[s1]?).join) atomBase ∗
         slotOwn pl rb0 env stBase.nextId (ea + 8#64) 8 ((stBase.slots[s2]?).join) atomBase)
      by sep_perm)) ?_
    refine Entails.trans (sepConj_mono_right _ h12) ?_
    refine Entails.trans (bupd_frame_l _ _) ?_
    exact bupd_mono (Entails.of_eq (by sep_perm))
  refine Reaches.bupd_left hbupd ?_
  have heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) (.stpSimd .D64 vt1 vt2 addr) rb =
      some (ea, leBytes64 (c1.read rb0) ++ leBytes64 (c2.read rb0),
            pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rbNext) := by
    dsimp only [evalMemWrite?, encodeSimdSizedPure]
    rw [hea, hwb, hval1, hval2, atomOff_add4]
  have hlen16 : (leBytes64 (c1.read rb0) ++ leBytes64 (c2.read rb0)).length = 16 := by simp
  refine step_fnAtom_str_uninit hctx hatom_align hchk hsp_ok heval hlen16 ?_
  have hsplit := ptsTo_append (addr := ea) (dq := .full)
    (bs1 := leBytes64 (c1.read rb0)) (bs2 := leBytes64 (c2.read rb0)) (by simp)
  rw [length_leBytes64] at hsplit
  have hrepack : ctx ∗ regsOwn rbNext ∗
      ptsTo ea .full (leBytes64 (c1.read rb0) ++ leBytes64 (c2.read rb0)) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn rbNext ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗ P := by
    rw [hst'_eq]; dsimp only; rw [← hup (some (.savedD c1)) (some (.savedD c2)), hsplit]
    refine Entails.trans (Entails.of_eq (show
      ctx ∗ regsOwn rbNext ∗
        (ptsTo ea .full (leBytes64 (c1.read rb0)) ∗ ptsTo (ea + 8#64) .full (leBytes64 (c2.read rb0))) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗ Hole ∗ P) =
      ctx ∗ regsOwn rbNext ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        (ptsTo ea .full (leBytes64 (c1.read rb0)) ∗ ptsTo (ea + 8#64) .full (leBytes64 (c2.read rb0)) ∗ Hole) ∗ P
      by sep_perm)) ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ ?_)))
    exact sepConj_mono (ptsTo_to_slotOwn8 (fun _ h => by cases h) rfl)
      (sepConj_mono_left _ (ptsTo_to_slotOwn8 (fun _ h => by cases h) rfl))
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env P rbNext hrel' hwp)

/-- Dispatch wrapper for `.ldrSimd` (handles private-slot `.D64` `d8`–`d15` restores before general SIMD). -/
theorem liftFnInst_ldrSimd_private_or_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldrSimd sz vt addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .ldrSimd sz vt addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post)
    (hgen : liftFnLdrSimdGen lay st sz vt addr = some st' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  unfold liftFnInst at hlift; dsimp only at hlift
  cases sz with
  | B8 | H16 | S32 => exact hgen hlift
  | Q128 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hsap : resolveDirectStackArgPair lay rn st imm with
      | some p => rcases p with ⟨s1, s2⟩; simp [hsap] at hlift
      | none => rw [hsap] at hlift; exact hgen hlift
    | _ => exact hgen hlift
  | D64 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none =>
        rw [hres] at hlift; dsimp only at hlift
        cases hsa : resolveDirectStackArg lay rn st imm 8 with
        | some p =>
          rcases p with ⟨slotIdx, byteOff⟩
          cases byteOff with
          | zero => simp [hsa] at hlift
          | succ _ => rw [hsa] at hlift; exact hgen hlift
        | none => rw [hsa] at hlift; exact hgen hlift
      | some slotId =>
        simp only [hres] at hlift
        cases hr : readPrivateSlot64 st slotId with
        | none => simp [hr] at hlift
        | some sv =>
          cases sv with
          | savedD c =>
            simp only [hr] at hlift
            by_cases hvt : (vt == c.toIdx) = true
            · simp only [hvt, ↓reduceIte, Option.some.injEq] at hlift
              obtain ⟨hsl, _⟩ := readPrivateSlot64_spec hr
              obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
              exact liftFnInst_private_ldrSimdD_sound hvalid hctx hatom_align hchk
                (beq_iff_eq.mp hvt) hfind hsl (by simpa [evalAddrModePure] using hea_eq) rfl
                rfl rfl rfl hlift.symm hrel hrel hrev hwp hcont
            · simp only [Bool.eq_false_iff.mpr hvt, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
          | _ => simp [hr] at hlift
    | PostIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact hgen hlift
      | sp =>
        dsimp only at hlift
        cases hres : resolveDirectPrivateSlot lay .sp st 0#64 8 with
        | none => simp [hres] at hlift
        | some slotId =>
          simp only [hres, bind, Option.bind] at hlift
          cases hr : readPrivateSlot64 st slotId with
          | none => simp [hr] at hlift
          | some sv =>
            cases sv with
            | savedD c =>
              simp only [hr] at hlift
              by_cases hvt : (vt != c.toIdx) = true
              · simp [hvt] at hlift
              · simp only [Bool.eq_false_iff.mpr hvt, Bool.false_eq_true, ↓reduceIte] at hlift
                have hvt_eq : vt = c.toIdx := by
                  have hf : (vt != c.toIdx) = false := Bool.eq_false_iff.mpr hvt
                  simpa [bne_eq_false_iff_eq] using hf
                let newOff : Int := st.spOff + imm.toInt
                by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                    decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
                · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlift
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                  obtain ⟨hsl, _⟩ := readPrivateSlot64_spec hr
                  obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
                  have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
                    dsimp only [newOff]
                    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                  have hrelB := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
                  exact liftFnInst_private_ldrSimdD_sound (stBase := { st with spOff := newOff })
                    hvalid hctx hatom_align hchk
                    hvt_eq hfind hsl (by simpa [evalAddrModePure, BitVec.add_zero] using hea_eq)
                    (by simp [evalAddrModePure, applyAddrWritebackPure, MachineRegs.readReg64])
                    rfl rfl rfl (by rw [← hlift]; rfl) hrel hrelB hrev hwp hcont
                · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
            | _ => simp [hr] at hlift
    | _ => exact hgen hlift

/-- Dispatch wrapper for `.strSimd` (handles private-slot `.D64` `d8`–`d15` saves before general SIMD). -/
theorem liftFnInst_strSimd_private_or_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {sz : SimdMemSize} {vt : VReg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .strSimd sz vt addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .strSimd sz vt addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post)
    (hgen : liftFnStrSimdGen lay st sz vt addr = some st' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  unfold liftFnInst at hlift; dsimp only at hlift
  cases sz with
  | B8 | H16 | S32 | Q128 => exact hgen hlift
  | D64 =>
    cases addr with
    | Offset rn imm | UnscaledOffset rn imm =>
      dsimp only at hlift
      cases hres : resolveDirectPrivateSlot lay rn st imm 8 with
      | none => rw [hres] at hlift; exact hgen hlift
      | some slotId =>
        simp only [hres] at hlift
        cases hof : SimdCalleeReg.ofVReg? vt with
        | none => simp [hof] at hlift
        | some c =>
          simp only [hof] at hlift
          by_cases hbit : st.dSaved.getLsbD c.bitIdx = true
          · simp only [hbit, ↓reduceIte] at hlift
            obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel hres
            exact liftFnInst_private_strSimdD_sound hvalid hctx hatom_align hchk
              hof hbit hfind rfl rfl rfl hlift (by simpa [evalAddrModePure] using hea_eq) rfl
              hrel hrel hrev hwp hcont
          · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
    | PreIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact hgen hlift
      | sp =>
        dsimp only at hlift
        let newOff : Int := st.spOff + imm.toInt
        by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
            decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
        · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          let st0 : FnLiftState := { st with spOff := newOff }
          cases hres : resolveDirectPrivateSlot lay .sp st0 0#64 8 with
          | none => simp [st0, newOff, hres] at hlift
          | some slotId =>
            simp only [st0, newOff, hres, bind, Option.bind] at hlift
            cases hof : SimdCalleeReg.ofVReg? vt with
            | none => simp [hof] at hlift
            | some c =>
              simp only [hof] at hlift
              by_cases hbit : st.dSaved.getLsbD c.bitIdx = true
              · simp only [hbit, ↓reduceIte] at hlift
                have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
                  dsimp only [newOff]
                  rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                have hrel0 := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
                obtain ⟨slotOff, hfind, hea_eq⟩ := resolveDirectPrivateSlot_spec hrel0 hres
                have hea : (evalAddrModePure rb (.PreIndex .sp imm)).1 =
                    (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
                  simpa [evalAddrModePure, MachineRegs.readReg64, MachineRegs.writeReg64, BitVec.add_zero] using hea_eq
                exact liftFnInst_private_strSimdD_sound (stBase := st0) hvalid hctx hatom_align hchk
                  hof hbit hfind rfl rfl rfl hlift hea
                  (by simp [evalAddrModePure, applyAddrWritebackPure, MachineRegs.readReg64])
                  hrel hrel0 hrev hwp hcont
              · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
        · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
    | _ => exact hgen hlift

/-- Dispatch wrapper for `.ldpSimd` (handles private-slot `.D64` `d8`–`d15` pair restores before general SIMD). -/
theorem liftFnInst_ldpSimd_private_or_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldpSimd sz vt1 vt2 addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .ldpSimd sz vt1 vt2 addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post)
    (hgen : liftFnLdpSimdGen lay st sz vt1 vt2 addr = some st' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  unfold liftFnInst at hlift; dsimp only at hlift
  cases sz with
  | B8 | H16 | S32 | Q128 => exact hgen hlift
  | D64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      by_cases heq : (vt1 == vt2) = true
      · simp [heq] at hlift
      · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hlift
        cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
        | none => rw [hpair] at hlift; exact hgen hlift
        | some sp =>
          rcases sp with ⟨s1, s2⟩; simp only [hpair] at hlift
          cases hr1 : readPrivateSlot64 st s1 with
          | none => simp [hr1] at hlift
          | some sv1 =>
            cases sv1 with
            | savedD c1 =>
              cases hr2 : readPrivateSlot64 st s2 with
              | none => simp [hr1, hr2] at hlift
              | some sv2 =>
                cases sv2 with
                | savedD c2 =>
                  simp only [hr1, hr2] at hlift
                  by_cases hvt : (vt1 == c1.toIdx && vt2 == c2.toIdx) = true
                  · simp only [hvt, ↓reduceIte, Option.some.injEq] at hlift
                    simp only [Bool.and_eq_true, beq_iff_eq] at hvt
                    obtain ⟨hsl1, _⟩ := readPrivateSlot64_spec hr1
                    obtain ⟨hsl2, _⟩ := readPrivateSlot64_spec hr2
                    obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
                    exact liftFnInst_private_ldpSimdD_sound hvalid hctx hatom_align hchk
                      hvt.1 hvt.2 hf1 hf2 hsl1 hsl2 (by simpa [evalAddrModePure] using hea_eq) rfl
                      rfl rfl rfl hlift.symm hrel hrel hrev hwp hcont
                  · simp only [Bool.eq_false_iff.mpr hvt, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
                | _ => simp [hr1, hr2] at hlift
            | _ => simp [hr1] at hlift
    | PostIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact hgen hlift
      | sp =>
        dsimp only at hlift
        by_cases heq : (vt1 == vt2) = true
        · simp [heq] at hlift
        · simp only [Bool.eq_false_iff.mpr heq, Bool.false_eq_true, ↓reduceIte] at hlift
          cases hpair : resolveDirectPrivateSlotPair lay .sp st 0#64 with
          | none => simp [hpair] at hlift
          | some sp =>
            rcases sp with ⟨s1, s2⟩; simp only [hpair, bind, Option.bind] at hlift
            cases hr1 : readPrivateSlot64 st s1 with
            | none => simp [hr1] at hlift
            | some sv1 =>
              cases sv1 with
              | savedD c1 =>
                cases hr2 : readPrivateSlot64 st s2 with
                | none => simp [hr1, hr2] at hlift
                | some sv2 =>
                  cases sv2 with
                  | savedD c2 =>
                    simp only [hr1, hr2] at hlift
                    by_cases hvt : (vt1 == c1.toIdx && vt2 == c2.toIdx) = true
                    · simp only [hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
                      simp only [Bool.and_eq_true, beq_iff_eq] at hvt
                      let newOff : Int := st.spOff + imm.toInt
                      by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
                          decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
                      · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlift
                        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
                        obtain ⟨hsl1, _⟩ := readPrivateSlot64_spec hr1
                        obtain ⟨hsl2, _⟩ := readPrivateSlot64_spec hr2
                        obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
                        have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
                          dsimp only [newOff]
                          rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                        have hrelB := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
                        exact liftFnInst_private_ldpSimdD_sound (stBase := { st with spOff := newOff })
                          hvalid hctx hatom_align hchk
                          hvt.1 hvt.2 hf1 hf2 hsl1 hsl2 (by simpa [evalAddrModePure, BitVec.add_zero] using hea_eq)
                          (by simp [evalAddrModePure, applyAddrWritebackPure, MachineRegs.readReg64])
                          rfl rfl rfl (by rw [← hlift]; rfl) hrel hrelB hrev hwp hcont
                      · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
                    · simp only [Bool.eq_false_iff.mpr hvt, Bool.not_false, ↓reduceIte] at hlift; cases hlift
                  | _ => simp [hr1, hr2] at hlift
              | _ => simp [hr1] at hlift
    | _ => exact hgen hlift

/-- Dispatch wrapper for `.stpSimd` (handles private-slot `.D64` `d8`–`d15` pair saves before general SIMD). -/
theorem liftFnInst_stpSimd_private_or_gen {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {off : Nat} {sz : SimdMemSize} {vt1 vt2 : VReg} {addr : AddrMode}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hvalid : lay.checkValid = true)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .stpSimd sz vt1 vt2 addr, reloc := .none } = true)
    (hlift : liftFnInst lay st { inst := .stpSimd sz vt1 vt2 addr, reloc := .none } = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ P') post)
    (hgen : liftFnStpSimdGen lay st sz vt1 vt2 addr = some st' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ P) post := by
  unfold liftFnInst at hlift; dsimp only at hlift
  cases sz with
  | B8 | H16 | S32 | Q128 => exact hgen hlift
  | D64 =>
    cases addr with
    | Offset rn imm =>
      dsimp only at hlift
      cases hpair : resolveDirectPrivateSlotPair lay rn st imm with
      | none => rw [hpair] at hlift; exact hgen hlift
      | some sp =>
        rcases sp with ⟨s1, s2⟩; simp only [hpair] at hlift
        cases hof1 : SimdCalleeReg.ofVReg? vt1 with
        | none => simp [hof1] at hlift
        | some c1 =>
          cases hof2 : SimdCalleeReg.ofVReg? vt2 with
          | none => simp [hof1, hof2] at hlift
          | some c2 =>
            simp only [hof1, hof2] at hlift
            by_cases hbits : (st.dSaved.getLsbD c1.bitIdx && st.dSaved.getLsbD c2.bitIdx) = true
            · simp only [hbits, ↓reduceIte] at hlift
              simp only [Bool.and_eq_true] at hbits
              obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel hpair
              exact liftFnInst_private_stpSimdD_sound hvalid hctx hatom_align hchk
                hof1 hof2 hbits.1 hbits.2 hf1 hf2 rfl rfl rfl hlift
                (by simpa [evalAddrModePure] using hea_eq) rfl hrel hrel hrev hwp hcont
            · simp only [Bool.eq_false_iff.mpr hbits, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
    | PreIndex rn imm =>
      cases rn with
      | gpr _ | xzr => exact hgen hlift
      | sp =>
        dsimp only at hlift
        let newOff : Int := st.spOff + imm.toInt
        by_cases hcond : (decide (-(Int.ofNat lay.frameSize) ≤ newOff) &&
            decide (newOff ≤ 0) && (newOff % 16 == 0)) = true
        · simp only [newOff, hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlift
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
          let st0 : FnLiftState := { st with spOff := newOff }
          cases hpair : resolveDirectPrivateSlotPair lay .sp st0 0#64 with
          | none => simp [st0, newOff, hpair] at hlift
          | some sp =>
            rcases sp with ⟨s1, s2⟩; simp only [st0, newOff, hpair, bind, Option.bind] at hlift
            cases hof1 : SimdCalleeReg.ofVReg? vt1 with
            | none => simp [hof1] at hlift
            | some c1 =>
              cases hof2 : SimdCalleeReg.ofVReg? vt2 with
              | none => simp [hof1, hof2] at hlift
              | some c2 =>
                simp only [hof1, hof2] at hlift
                by_cases hbits : (st.dSaved.getLsbD c1.bitIdx && st.dSaved.getLsbD c2.bitIdx) = true
                · simp only [hbits, ↓reduceIte] at hlift
                  simp only [Bool.and_eq_true] at hbits
                  have hsp_new : rb.sp + imm = rb0.sp + BitVec.ofInt 64 newOff := by
                    dsimp only [newOff]
                    rw [hrel.sp_eq, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
                  have hrel0 := fnStateRel_setSpOff hrel hsp_new hcond.1 hcond.2
                  obtain ⟨slotOff, hf1, hf2, hea_eq⟩ := resolveDirectPrivateSlotPair_spec hrel0 hpair
                  have hea : (evalAddrModePure rb (.PreIndex .sp imm)).1 =
                      (rb0.sp - BitVec.ofNat 64 lay.frameSize) + BitVec.ofNat 64 slotOff := by
                    simpa [evalAddrModePure, MachineRegs.readReg64, MachineRegs.writeReg64, BitVec.add_zero] using hea_eq
                  exact liftFnInst_private_stpSimdD_sound (stBase := st0) hvalid hctx hatom_align hchk
                    hof1 hof2 hbits.1 hbits.2 hf1 hf2 rfl rfl rfl hlift hea
                    (by simp [evalAddrModePure, applyAddrWritebackPure, MachineRegs.readReg64])
                    hrel hrel0 hrev hwp hcont
                · simp only [Bool.eq_false_iff.mpr hbits, Bool.false_eq_true, ↓reduceIte] at hlift; cases hlift
        · simp only [newOff, Bool.eq_false_iff.mpr hcond, Bool.not_false, ↓reduceIte] at hlift; cases hlift
    | _ => exact hgen hlift

/-! ## 5. Read-Only Incoming Caller Stack Argument Load Soundness -/

private theorem bv64_stackArg_addr (sp0 : BitVec 64) (baseOff : Int) (imm : BitVec 64)
    (hnonneg : 0 ≤ baseOff + imm.toInt) :
    (sp0 + BitVec.ofInt 64 baseOff) + imm =
      (sp0 + BitVec.ofNat 64 (8 * ((baseOff + imm.toInt).toNat / 8))) +
        BitVec.ofNat 64 ((baseOff + imm.toInt).toNat % 8) := by
  have h1 : BitVec.ofInt 64 baseOff + imm = BitVec.ofNat 64 (baseOff + imm.toInt).toNat := by
    rw [← BitVec.ofInt_natCast, Int.toNat_of_nonneg hnonneg, BitVec.ofInt_add, BitVec.ofInt_toInt]
  have hdiv : 8 * ((baseOff + imm.toInt).toNat / 8) + (baseOff + imm.toInt).toNat % 8 =
      (baseOff + imm.toInt).toNat := Nat.div_add_mod _ 8
  rw [BitVec.add_assoc, h1, BitVec.add_assoc, ← BitVec.ofNat_add, hdiv]

theorem resolveDirectStackArg_spec {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {rb : MachineRegs}
    {rn : Reg} {imm : BitVec 64} {width slotIdx byteOff : Nat}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hres : resolveDirectStackArg lay rn st imm width = some (slotIdx, byteOff)) :
    slotIdx < lay.numStackArgs ∧
    byteOff + width ≤ 8 ∧
    rb.readReg64 rn + imm =
      (rb0.sp + BitVec.ofNat 64 (8 * slotIdx)) + BitVec.ofNat 64 byteOff := by
  unfold resolveDirectStackArg at hres; dsimp only at hres
  have hbody : (match st.readRegSym rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          if decide (0 ≤ effOff) then
            let offNat : Nat := effOff.toNat
            let slotIdx : Nat := offNat / 8
            let byteOff : Nat := offNat % 8
            if decide (slotIdx < lay.numStackArgs) && decide (byteOff + width ≤ 8) then
              some (slotIdx, byteOff)
            else none
          else none
      | _ => none) = some (slotIdx, byteOff) := by
    cases rn with
    | sp => exact hres
    | xzr => simp at hres
    | gpr idx =>
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres; exact hres
      · simp [Bool.eq_false_iff.mpr h29] at hres
  cases hsym : st.readRegSym rn with
  | none => simp [hsym] at hbody
  | some sv =>
    rw [hsym] at hbody
    cases sv with
    | ssa _ _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at hbody
    | entrySp baseOff =>
      dsimp only at hbody
      split at hbody
      · rename_i hnn
        have hnn' : 0 ≤ baseOff + imm.toInt := of_decide_eq_true hnn
        split at hbody
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          obtain ⟨_, hbase⟩ := readRegSym_spec hrel hsym
          dsimp only [symValDenotes64] at hbase
          exact ⟨hc.1, hc.2, by rw [hbase]; exact bv64_stackArg_addr rb0.sp baseOff imm hnn'⟩
        · cases hbody
      · cases hbody

theorem resolveDirectStackArgPair_spec {pl : LinkPlacement} {lay : FrameLayout} {rb0 : MachineRegs}
    {atomBase : BitVec 64} {st : FnLiftState} {env : List Val} {rb : MachineRegs}
    {rn : Reg} {imm : BitVec 64} {s1 s2 : Nat}
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hres : resolveDirectStackArgPair lay rn st imm = some (s1, s2)) :
    s2 = s1 + 1 ∧
    s1 + 1 < lay.numStackArgs ∧
    rb.readReg64 rn + imm = rb0.sp + BitVec.ofNat 64 (8 * s1) := by
  unfold resolveDirectStackArgPair at hres; dsimp only at hres
  have hbody : (match st.readRegSym rn with
      | some (.entrySp baseOff) =>
          let effOff : Int := baseOff + imm.toInt
          if decide (0 ≤ effOff) && (effOff % 8 == 0) then
            let slotIdx : Nat := effOff.toNat / 8
            if decide (slotIdx + 1 < lay.numStackArgs) then
              some (slotIdx, slotIdx + 1)
            else none
          else none
      | _ => none) = some (s1, s2) := by
    cases rn with
    | sp => exact hres
    | xzr => simp at hres
    | gpr idx =>
      by_cases h29 : (idx == 29#5) = true
      · simp only [h29, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres; exact hres
      · simp [Bool.eq_false_iff.mpr h29] at hres
  cases hsym : st.readRegSym rn with
  | none => simp [hsym] at hbody
  | some sv =>
    rw [hsym] at hbody
    cases sv with
    | ssa _ _ | savedCallee _ | savedD _ | symPage _ _ _ | gotPage _ _ | codeAnchor _ | codeTarget _ _ _ => simp at hbody
    | entrySp baseOff =>
      dsimp only at hbody
      split at hbody
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
        split at hbody
        · rename_i hlt
          have hlt' : (baseOff + imm.toInt).toNat / 8 + 1 < lay.numStackArgs := of_decide_eq_true hlt
          simp only [Option.some.injEq, Prod.mk.injEq] at hbody
          obtain ⟨rfl, rfl⟩ := hbody
          obtain ⟨_, hbase⟩ := readRegSym_spec hrel hsym
          dsimp only [symValDenotes64] at hbase
          have hmod0 : (baseOff + imm.toInt).toNat % 8 = 0 := by omega
          refine ⟨rfl, hlt', ?_⟩
          rw [hbase, bv64_stackArg_addr rb0.sp baseOff imm hcond.1, hmod0, BitVec.add_zero]
        · cases hbody
      · cases hbody

private theorem leBytes64_slice_split (addr : BitVec 64) (dq : Dfrac) (v : BitVec 64)
    {byteOff width : Nat} (hle : byteOff + width ≤ 8) :
    ∃ R : SepProp,
      ptsTo addr dq (leBytes64 v) =
        ptsTo (addr + BitVec.ofNat 64 byteOff) dq (((leBytes64 v).drop byteOff).take width) ∗ R := by
  let pre := (leBytes64 v).take byteOff
  let mid := ((leBytes64 v).drop byteOff).take width
  let post := ((leBytes64 v).drop byteOff).drop width
  have hlen_pre : pre.length = byteOff := by simp [pre]; omega
  have hlen_mid : mid.length = width := by simp [mid]; omega
  have hlen_post : post.length = 8 - (byteOff + width) := by simp [post]
  have heq : leBytes64 v = pre ++ (mid ++ post) := by
    simp only [pre, mid, post, List.take_append_drop]
  have h1 : pre.length + (mid ++ post).length ≤ 2 ^ 64 := by
    rw [List.length_append, hlen_pre, hlen_mid, hlen_post]; omega
  have h2 : mid.length + post.length ≤ 2 ^ 64 := by
    rw [hlen_mid, hlen_post]; omega
  refine ⟨ptsTo addr dq pre ∗ ptsTo ((addr + BitVec.ofNat 64 byteOff) + BitVec.ofNat 64 width) dq post, ?_⟩
  conv => lhs; rw [heq]
  rw [ptsTo_append h1, hlen_pre, ptsTo_append h2, hlen_mid]
  sep_perm

private theorem length_subBytes_leBytes64 (v : BitVec 64) {byteOff width : Nat}
    (hle : byteOff + width ≤ 8) :
    (((leBytes64 v).drop byteOff).take width).length = width := by
  simp; omega

private theorem subBytes_leBytes64_b8 (v : BitVec 64) {byteOff : Nat} (hlt : byteOff < 8) :
    (((leBytes64 v).drop byteOff).take 1).getD 0 0#8 = (v >>> (byteOff * 8)).truncate 8 := by
  rcases byteOff with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [leBytes64, List.drop, List.take, List.getD, List.getElem?_cons_zero, Option.getD_some,
      BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    try simp [hi]

private theorem subBytes_leBytes64_h16 (v : BitVec 64) {byteOff : Nat} (hle : byteOff + 2 ≤ 8) :
    word16OfBytesLE (((leBytes64 v).drop byteOff).take 2) 0 = (v >>> (byteOff * 8)).truncate 16 := by
  rcases byteOff with _ | _ | _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [leBytes64, word16OfBytesLE, List.drop, List.take, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.truncate, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases h8 : i < 8
    · simp [h8, hi]; try (congr 1; omega)
    · have hs : i - 8 < 8 := by omega
      simp [h8, hs, hi]; congr 1; omega

private theorem subBytes_leBytes64_w32 (v : BitVec 64) {byteOff : Nat} (hle : byteOff + 4 ≤ 8) :
    word32OfBytesLE (((leBytes64 v).drop byteOff).take 4) 0 = (v >>> (byteOff * 8)).truncate 32 := by
  rcases byteOff with _ | _ | _ | _ | _ | _ <;> try omega
  all_goals
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [leBytes64, word32OfBytesLE, List.drop, List.take, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      BitVec.truncate, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases h8 : i < 8
    · simp [h8, hi]; try (congr 1; omega)
    · by_cases h16 : i - 8 < 8
      · simp [h8, h16, hi]; congr 1; omega
      · by_cases h24 : i - 8 - 8 < 8
        · simp [h8, h16, h24, hi]; congr 1; omega
        · have hs : i - 8 - 8 - 8 < 8 := by omega
          simp [h8, h16, h24, hs, hi]; congr 1; omega

private theorem word128OfBytesLE_append_leBytes64 (v1 v2 : BitVec 64) :
    word128OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 0 =
      ((v1.zeroExtend 128 &&& 0xffffffffffffffff#128) ||| (v2.zeroExtend 128 <<< 64)) := by
  rw [word128OfBytesLE, word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64
  · have hmask : (0xffffffffffffffff#128).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_getElem (by omega),
        Option.getD_some, BitVec.getElem_eq_testBit_toNat]
      change Nat.testBit (2 ^ 64 - 1) i = true
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true h64
    simp [h64, hmask, hi]
  · have hge : v1.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem?_getD, BitVec.getElem?_eq_none (by omega)]; rfl
    have hlt128 : i - 64 < 128 := by omega
    simp [h64, hi, hge, hlt128]

private theorem setWidth_signExtend_32 (w : BitVec 32) : BitVec.setWidth 32 (w.signExtend 64) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, show i < 64 by omega,
    decide_true, Bool.true_and, ↓reduceIte]

private theorem setWidth_setWidth_32 (w : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 w) = w := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem setWidth_signExtend_16_32 (h : BitVec 16) :
    BitVec.setWidth 32 (h.signExtend 64) = h.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getElem_signExtend, hi]

private theorem setWidth_setWidth_16_32 (h : BitVec 16) :
    BitVec.setWidth 32 (BitVec.setWidth 64 h) = BitVec.setWidth 32 h := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem setWidth_signExtend_8_32 (b : BitVec 8) :
    BitVec.setWidth 32 (b.signExtend 64) = b.signExtend 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.getElem_signExtend, hi]

private theorem setWidth_setWidth_8_32 (b : BitVec 8) :
    BitVec.setWidth 32 (BitVec.setWidth 64 b) = BitVec.setWidth 32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

private theorem liftReadStackArgScalar_exec {pl : LinkPlacement} {lay : FrameLayout} {callees : CalleeEnv}
    {rb0 : MachineRegs} {atomBase : BitVec 64} {stackVals : List (BitVec 64)}
    {stackArgs : List (Option Nat)}
    {rw : RegWidth} {mw : MemWidth} {signed : Bool} {rt : Reg} {slotIdx id byteOff : Nat} {v : BitVec 64}
    {st st' : FnLiftState} {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {k : List Val → SepProp → Prop}
    (hle : byteOff + mw.bytes ≤ 8)
    (hid : (stackArgs[slotIdx]?).join = some id)
    (hv_get : stackVals[slotIdx]? = some v)
    (hlift : liftReadStackArgScalar st rw mw signed rt id byteOff = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k) :
    ∃ env',
      FnStateRel pl lay rb0 st' env'
        (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
      StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
      (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
        framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
  obtain ⟨hid_lt, v0, hv0_get, hid_env⟩ := hsa.ok slotIdx id hid
  rw [hv_get] at hv0_get; simp only [Option.some.injEq] at hv0_get; subst hv0_get
  let sv : BitVec 64 := v >>> (byteOff * 8)
  -- Step 1: optional right shift when `byteOff ≠ 0`.
  have hshift_pair : ∃ (shId : Nat) (st0 : FnLiftState) (d0 : List Op),
      (if byteOff == 0 then (id, st) else st.emit1 (.lsr64Imm (byteOff * 8)) id) = (shId, st0) ∧
      st0.revOps = d0 ++ st.revOps ∧
      st0.slots = st.slots ∧
      st.nextId ≤ st0.nextId ∧
      ∀ (tail : List Op),
        wpOps callees (allocaBaseOf lay rb0.sp) (d0.reverse ++ tail) env P k →
        ∃ env0,
          FnStateRel pl lay rb0 st0 env0 rb atomBase ∧
          (∀ j, j < st.nextId → envGet env0 (toDeBruijn st0.nextId j) = envGet env (toDeBruijn st.nextId j)) ∧
          shId < st0.nextId ∧
          envGet env0 (toDeBruijn st0.nextId shId) = .i64 sv ∧
          wpOps callees (allocaBaseOf lay rb0.sp) tail env0 P k := by
    by_cases h0 : (byteOff == 0) = true
    · have hb0 : byteOff = 0 := beq_iff_eq.mp h0
      refine ⟨id, st, [], by simp [h0], rfl, rfl, Nat.le_refl _, fun tail hwp' =>
        ⟨env, hrel, fun _ _ => rfl, hid_lt, by simpa [sv, hb0] using hid_env, hwp'⟩⟩
    · have h0f : (byteOff == 0) = false := Bool.eq_false_iff.mpr h0
      let p0 := st.emit1 (.lsr64Imm (byteOff * 8)) id
      have pr0 := (fnEmit1_run (pl := pl) lay callees rb0 st rb (.lsr64Imm (byteOff * 8)) id).atBase atomBase
      refine ⟨p0.1, p0.2, pr0.delta, by simp [h0f, p0], pr0.revOps_eq, pr0.slots_eq, pr0.nextId_le, fun tail hwp' => ?_⟩
      obtain ⟨env0, hrel0, hpres0, ⟨hsh_lt, hsh_val⟩, hwp0⟩ := pr0.run env P tail k hrel hwp'
      refine ⟨env0, hrel0, hpres0, hsh_lt, ?_, hwp0⟩
      rw [hsh_val (.i64 v) (fun h => (hpres0 id h).trans hid_env) hid_lt]
      have hmod : (byteOff * 8) % 64 = byteOff * 8 :=
        Nat.mod_eq_of_lt (by cases mw <;> dsimp [MemWidth.bytes] at hle <;> omega)
      simp [evalPureOp, Val.as64, sv, hmod]
  obtain ⟨shId, st0, d0, hsh_eq, hrev0, hsl0, hle0, hrun0⟩ := hshift_pair
  unfold liftReadStackArgScalar at hlift
  rw [hsh_eq] at hlift; dsimp only at hlift
  -- Helper to execute 0, 1, or 2 trailing `emit1` pure ops followed by `writeGpr`.
  have finish0 : ∀ (hw : st0.writeGpr rt (.ssa shId .i64) = some st'),
      rw = .W64 →
      decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0 = sv →
      ∃ env',
        FnStateRel pl lay rb0 st' env'
          (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
        StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
        (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
    intro hw hrw hdec
    subst hrw
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
    have hdeq : delta = d0 := List.append_cancel_right (hrev.symm.trans (hwr.trans hrev0))
    subst hdeq
    obtain ⟨env0, hrel0, hpres0, hsh_lt, hsh_val, hwp0⟩ := hrun0 opsTail hwp
    refine ⟨env0, ?_, ?_, ?_, hwp0⟩
    · rw [hdec]
      exact fnWriteGpr_stateRel (v := sv) hrel0 hw hsh_lt hsh_val
    · rw [hn]; exact hsa.mono_env hle0 hpres0
    · rw [hn, hsl, hsl0]; exact framePrivateOwn_mono_env hpres0 hrel.slots_wf
  have finish1_64 : ∀ (op1 : PureOp) (hw : (st0.emit1 op1 shId).2.writeGpr rt (.ssa (st0.emit1 op1 shId).1 .i64) = some st')
      (val64 : BitVec 64),
      rw = .W64 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op1 [.i64 sv] = .i64 val64 →
      decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0 = val64 →
      ∃ env',
        FnStateRel pl lay rb0 st' env'
          (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
        StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
        (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
    intro op1 hw val64 hrw hev1 hdec
    subst hrw
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st0 rb op1 shId).atBase atomBase
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
    have hdeq : delta = pr1.delta ++ d0 :=
      List.append_cancel_right (hrev.symm.trans (by rw [hwr, pr1.revOps_eq, hrev0, List.append_assoc]))
    subst hdeq
    rw [List.reverse_append, List.append_assoc] at hwp
    obtain ⟨env0, hrel0, hpres0, hsh_lt, hsh_val, hwp0⟩ := hrun0 (pr1.delta.reverse ++ opsTail) hwp
    obtain ⟨env1, hrel1, hpres01, ⟨hr1_lt, hr1_val⟩, hwp1⟩ := pr1.run env0 P opsTail k hrel0 hwp0
    have hpres : ∀ j, j < st.nextId → envGet env1 (toDeBruijn (st0.emit1 op1 shId).2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres01 j (Nat.lt_of_lt_of_le hj hle0)).trans (hpres0 j hj)
    have hden1 : envGet env1 (toDeBruijn (st0.emit1 op1 shId).2.nextId (st0.emit1 op1 shId).1) = .i64 val64 := by
      rw [hr1_val (.i64 sv) (fun h => (hpres01 shId h).trans hsh_val) hsh_lt]; exact hev1
    refine ⟨env1, ?_, ?_, ?_, hwp1⟩
    · rw [hdec]
      exact fnWriteGpr_stateRel (v := val64) hrel1 hw hr1_lt hden1
    · rw [hn]; exact hsa.mono_env (Nat.le_trans hle0 pr1.nextId_le) hpres
    · rw [hn, hsl, pr1.slots_eq, hsl0]; exact framePrivateOwn_mono_env hpres hrel.slots_wf
  have finish1_32 : ∀ (op1 : PureOp) (hw : (st0.emit1 op1 shId).2.writeGpr rt (.ssa (st0.emit1 op1 shId).1 .i32) = some st')
      (val32 : BitVec 32),
      rw = .W32 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op1 [.i64 sv] = .i32 val32 →
      (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0).truncate 32 = val32 →
      ∃ env',
        FnStateRel pl lay rb0 st' env'
          (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
        StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
        (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
    intro op1 hw val32 hrw hev1 hdec
    subst hrw
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st0 rb op1 shId).atBase atomBase
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
    have hdeq : delta = pr1.delta ++ d0 :=
      List.append_cancel_right (hrev.symm.trans (by rw [hwr, pr1.revOps_eq, hrev0, List.append_assoc]))
    subst hdeq
    rw [List.reverse_append, List.append_assoc] at hwp
    obtain ⟨env0, hrel0, hpres0, hsh_lt, hsh_val, hwp0⟩ := hrun0 (pr1.delta.reverse ++ opsTail) hwp
    obtain ⟨env1, hrel1, hpres01, ⟨hr1_lt, hr1_val⟩, hwp1⟩ := pr1.run env0 P opsTail k hrel0 hwp0
    have hpres : ∀ j, j < st.nextId → envGet env1 (toDeBruijn (st0.emit1 op1 shId).2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres01 j (Nat.lt_of_lt_of_le hj hle0)).trans (hpres0 j hj)
    have hden1 : envGet env1 (toDeBruijn (st0.emit1 op1 shId).2.nextId (st0.emit1 op1 shId).1) = .i32 val32 := by
      rw [hr1_val (.i64 sv) (fun h => (hpres01 shId h).trans hsh_val) hsh_lt]; exact hev1
    refine ⟨env1, ?_, ?_, ?_, hwp1⟩
    · have hw32 := fnWriteGpr_stateRel (v := val32.zeroExtend 64) hrel1 hw hr1_lt ⟨val32, hden1, rfl⟩
      simpa [MachineRegs.writeReg, MachineRegs.writeReg32, hdec] using hw32
    · rw [hn]; exact hsa.mono_env (Nat.le_trans hle0 pr1.nextId_le) hpres
    · rw [hn, hsl, pr1.slots_eq, hsl0]; exact framePrivateOwn_mono_env hpres hrel.slots_wf
  have finish2_64 : ∀ (op1 op2 : PureOp)
      (hw : ((st0.emit1 op1 shId).2.emit1 op2 (st0.emit1 op1 shId).1).2.writeGpr rt
        (.ssa ((st0.emit1 op1 shId).2.emit1 op2 (st0.emit1 op1 shId).1).1 .i64) = some st')
      (val1 : Val) (val64 : BitVec 64),
      rw = .W64 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op1 [.i64 sv] = val1 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op2 [val1] = .i64 val64 →
      decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0 = val64 →
      ∃ env',
        FnStateRel pl lay rb0 st' env'
          (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
        StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
        (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
    intro op1 op2 hw val1 val64 hrw hev1 hev2 hdec
    subst hrw
    let p1 := st0.emit1 op1 shId
    let p2 := p1.2.emit1 op2 p1.1
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st0 rb op1 shId).atBase atomBase
    have pr2 := (fnEmit1_run (pl := pl) lay callees rb0 p1.2 rb op2 p1.1).atBase atomBase
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
    have hdeq : delta = pr2.delta ++ (pr1.delta ++ d0) :=
      List.append_cancel_right (hrev.symm.trans (by rw [hwr, pr2.revOps_eq, pr1.revOps_eq, hrev0, List.append_assoc, List.append_assoc]))
    subst hdeq
    simp only [List.reverse_append, List.append_assoc] at hwp
    obtain ⟨env0, hrel0, hpres0, hsh_lt, hsh_val, hwp0⟩ := hrun0 (pr1.delta.reverse ++ (pr2.delta.reverse ++ opsTail)) hwp
    obtain ⟨env1, hrel1, hpres01, ⟨hr1_lt, hr1_val⟩, hwp1⟩ := pr1.run env0 P (pr2.delta.reverse ++ opsTail) k hrel0 hwp0
    obtain ⟨env2, hrel2, hpres12, ⟨hr2_lt, hr2_val⟩, hwp2⟩ := pr2.run env1 P opsTail k hrel1 hwp1
    have hpres : ∀ j, j < st.nextId → envGet env2 (toDeBruijn p2.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres12 j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj hle0) pr1.nextId_le)).trans
        ((hpres01 j (Nat.lt_of_lt_of_le hj hle0)).trans (hpres0 j hj))
    have hden1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = val1 := by
      rw [hr1_val (.i64 sv) (fun h => (hpres01 shId h).trans hsh_val) hsh_lt]; exact hev1
    have hden2 : envGet env2 (toDeBruijn p2.2.nextId p2.1) = .i64 val64 := by
      rw [hr2_val val1 (fun h => (hpres12 p1.1 h).trans hden1) hr1_lt]; exact hev2
    refine ⟨env2, ?_, ?_, ?_, hwp2⟩
    · rw [hdec]; exact fnWriteGpr_stateRel (v := val64) hrel2 hw hr2_lt hden2
    · rw [hn]; exact hsa.mono_env (Nat.le_trans (Nat.le_trans hle0 pr1.nextId_le) pr2.nextId_le) hpres
    · rw [hn, hsl, pr2.slots_eq, pr1.slots_eq, hsl0]; exact framePrivateOwn_mono_env hpres hrel.slots_wf
  have finish2_32 : ∀ (op1 op2 : PureOp)
      (hw : ((st0.emit1 op1 shId).2.emit1 op2 (st0.emit1 op1 shId).1).2.writeGpr rt
        (.ssa ((st0.emit1 op1 shId).2.emit1 op2 (st0.emit1 op1 shId).1).1 .i32) = some st')
      (val1 : Val) (val32 : BitVec 32),
      rw = .W32 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op1 [.i64 sv] = val1 →
      evalPureOp callees.symAddr (allocaBaseOf lay rb0.sp) op2 [val1] = .i32 val32 →
      (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0).truncate 32 = val32 →
      ∃ env',
        FnStateRel pl lay rb0 st' env'
          (rb.writeReg rw rt (decodeMemSizedPure mw signed (((leBytes64 v).drop byteOff).take mw.bytes) 0)) atomBase ∧
        StackArgsRel lay stackVals stackArgs st'.nextId env' ∧
        (framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase) ∧
        wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P k := by
    intro op1 op2 hw val1 val32 hrw hev1 hev2 hdec
    subst hrw
    let p1 := st0.emit1 op1 shId
    let p2 := p1.2.emit1 op2 p1.1
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st0 rb op1 shId).atBase atomBase
    have pr2 := (fnEmit1_run (pl := pl) lay callees rb0 p1.2 rb op2 p1.1).atBase atomBase
    obtain ⟨hwr, hn, hsl, _, _⟩ := fnWriteGpr_meta hw
    have hdeq : delta = pr2.delta ++ (pr1.delta ++ d0) :=
      List.append_cancel_right (hrev.symm.trans (by rw [hwr, pr2.revOps_eq, pr1.revOps_eq, hrev0, List.append_assoc, List.append_assoc]))
    subst hdeq
    simp only [List.reverse_append, List.append_assoc] at hwp
    obtain ⟨env0, hrel0, hpres0, hsh_lt, hsh_val, hwp0⟩ := hrun0 (pr1.delta.reverse ++ (pr2.delta.reverse ++ opsTail)) hwp
    obtain ⟨env1, hrel1, hpres01, ⟨hr1_lt, hr1_val⟩, hwp1⟩ := pr1.run env0 P (pr2.delta.reverse ++ opsTail) k hrel0 hwp0
    obtain ⟨env2, hrel2, hpres12, ⟨hr2_lt, hr2_val⟩, hwp2⟩ := pr2.run env1 P opsTail k hrel1 hwp1
    have hpres : ∀ j, j < st.nextId → envGet env2 (toDeBruijn p2.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres12 j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj hle0) pr1.nextId_le)).trans
        ((hpres01 j (Nat.lt_of_lt_of_le hj hle0)).trans (hpres0 j hj))
    have hden1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = val1 := by
      rw [hr1_val (.i64 sv) (fun h => (hpres01 shId h).trans hsh_val) hsh_lt]; exact hev1
    have hden2 : envGet env2 (toDeBruijn p2.2.nextId p2.1) = .i32 val32 := by
      rw [hr2_val val1 (fun h => (hpres12 p1.1 h).trans hden1) hr1_lt]; exact hev2
    refine ⟨env2, ?_, ?_, ?_, hwp2⟩
    · have hw32 := fnWriteGpr_stateRel (v := val32.zeroExtend 64) hrel2 hw hr2_lt ⟨val32, hden2, rfl⟩
      simpa [MachineRegs.writeReg, MachineRegs.writeReg32, hdec] using hw32
    · rw [hn]; exact hsa.mono_env (Nat.le_trans (Nat.le_trans hle0 pr1.nextId_le) pr2.nextId_le) hpres
    · rw [hn, hsl, pr2.slots_eq, pr1.slots_eq, hsl0]; exact framePrivateOwn_mono_env hpres hrel.slots_wf
  cases rw with
  | W64 =>
    cases mw with
    | X64 =>
      have hb0 : byteOff = 0 := by dsimp [MemWidth.bytes] at hle; omega
      subst hb0
      have htake8 : (leBytes64 v).take 8 = leBytes64 v := List.take_of_length_le (by simp)
      exact finish0 hlift rfl (by simp [decodeMemSizedPure, MemWidth.bytes, htake8, sv])
    | W32 =>
      cases signed with
      | false =>
        exact finish2_64 .trunc64to32 .zext32to64 hlift (.i32 (sv.truncate 32)) ((sv.truncate 32).zeroExtend 64)
          rfl rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_w32 v hle])
      | true =>
        exact finish2_64 .trunc64to32 .sext32to64 hlift (.i32 (sv.truncate 32)) ((sv.truncate 32).signExtend 64)
          rfl rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_w32 v hle])
    | H16 =>
      cases signed with
      | false =>
        exact finish1_64 .zext16to64 hlift ((sv.truncate 16).zeroExtend 64)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_h16 v hle])
      | true =>
        exact finish1_64 .sext16to64 hlift ((sv.truncate 16).signExtend 64)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_h16 v hle])
    | B8 =>
      cases signed with
      | false =>
        exact finish1_64 .zext8to64 hlift ((sv.truncate 8).zeroExtend 64)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_b8 v (by dsimp [MemWidth.bytes] at hle; omega)])
      | true =>
        exact finish1_64 .sext8to64 hlift ((sv.truncate 8).signExtend 64)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_b8 v (by dsimp [MemWidth.bytes] at hle; omega)])
  | W32 =>
    cases mw with
    | X64 =>
      have hb0 : byteOff = 0 := by dsimp [MemWidth.bytes] at hle; omega
      subst hb0
      have htake8 : (leBytes64 v).take 8 = leBytes64 v := List.take_of_length_le (by simp)
      exact finish1_32 .trunc64to32 hlift (sv.truncate 32)
        rfl rfl (by simp [decodeMemSizedPure, MemWidth.bytes, htake8, sv])
    | W32 =>
      cases signed with
      | false =>
        exact finish1_32 .trunc64to32 hlift (sv.truncate 32)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_w32 v hle, setWidth_setWidth_32])
      | true =>
        exact finish1_32 .trunc64to32 hlift (sv.truncate 32)
          rfl rfl (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_w32 v hle, setWidth_signExtend_32])
    | H16 =>
      have htrunc : (sv.truncate 32).truncate 16 = sv.truncate 16 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      cases signed with
      | false =>
        exact finish2_32 .trunc64to32 .zext16to32 hlift (.i32 (sv.truncate 32)) ((sv.truncate 16).zeroExtend 32)
          rfl rfl (by simp [evalPureOp, htrunc])
          (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_h16 v hle, setWidth_setWidth_16_32])
      | true =>
        exact finish2_32 .trunc64to32 .sext16to32 hlift (.i32 (sv.truncate 32)) ((sv.truncate 16).signExtend 32)
          rfl rfl (by simp [evalPureOp, htrunc])
          (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_h16 v hle, setWidth_signExtend_16_32])
    | B8 =>
      have htrunc : (sv.truncate 32).truncate 8 = sv.truncate 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [hi]
      cases signed with
      | false =>
        exact finish2_32 .trunc64to32 .zext8to32 hlift (.i32 (sv.truncate 32)) ((sv.truncate 8).zeroExtend 32)
          rfl rfl (by simp [evalPureOp, htrunc])
          (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_b8 v (by dsimp [MemWidth.bytes] at hle; omega), setWidth_setWidth_8_32])
      | true =>
        exact finish2_32 .trunc64to32 .sext8to32 hlift (.i32 (sv.truncate 32)) ((sv.truncate 8).signExtend 32)
          rfl rfl (by simp [evalPureOp, htrunc])
          (by dsimp [decodeMemSizedPure, MemWidth.bytes]; rw [subBytes_leBytes64_b8 v (by dsimp [MemWidth.bytes] at hle; omega), setWidth_signExtend_8_32])

/-- Soundness for any scalar `.ldr` reading a read-only incoming caller stack argument slot
    `[rb0.sp + 8 * slotIdx + byteOff]` (`effOff ≥ 0`). -/
theorem liftFnInst_stackArg_ldr_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {rw : RegWidth} {mw : MemWidth} {signed : Bool} {rt rn : Reg} {imm : BitVec 64}
    {addr : AddrMode} {st st' : FnLiftState} {slotIdx byteOff id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .ldr rw mw signed rt addr, reloc := .none } = true)
    (hres : resolveDirectStackArg lay rn st imm mw.bytes = some (slotIdx, byteOff))
    (hid : (stackArgs[slotIdx]?).join = some id)
    (hlift : liftReadStackArgScalar st rw mw signed rt id byteOff = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨_, hle, hea_eq⟩ := resolveDirectStackArg_spec hrel hres
  obtain ⟨_, v, hv_get, _⟩ := hsa.ok slotIdx id hid
  obtain ⟨env', hrel', hsa', hpriv_mono, hwp'⟩ :=
    liftReadStackArgScalar_exec hle hid hv_get hlift hrev hrel hsa hwp
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus (sp0 := rb0.sp) (dq := dq) hv_get
  obtain ⟨Rslice, hslice⟩ := leBytes64_slice_split (rb0.sp + BitVec.ofNat 64 (8 * slotIdx)) dq v hle
  let ea := (rb0.sp + BitVec.ofNat 64 (8 * slotIdx)) + BitVec.ofNat 64 byteOff
  let bs := ((leBytes64 v).drop byteOff).take mw.bytes
  have hsp_ok : checkMemSPAligned (.ldr rw mw signed rt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr rw mw signed rt addr) rb = some (ea, mw.bytes) := by
    dsimp only [evalMemReadAddr?]; rw [haddr_eq, hea_eq]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldr rw mw signed rt addr) rb bs =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) := by
    dsimp only [evalMemReadFinish?]; rw [haddr_eq]; dsimp only [applyAddrWritebackPure]
    rw [atomOff_add4]
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
      ctx ∗ regsOwn rb ∗ ptsTo ea dq bs ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ Rslice ∗ Hole ∗ P) := by
    rw [hfo, hslice]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ hpriv_mono)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_subBytes_leBytes64 v hle) hfin ?_
  have hrepack : ctx ∗ regsOwn (rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) ∗ ptsTo ea dq bs ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗ Rslice ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeReg rw rt (decodeMemSizedPure mw signed bs 0)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
      stackArgsOwn rb0.sp dq stackVals ∗ P := by
    rw [hfo, hslice]; exact Entails.of_eq (by sep_perm)
  exact Reaches.conseq hrepack (fun _ => Entails.rfl) (hcont env' P _ hrel' hsa' hwp')

/-- Soundness for 64-bit `.ldp .W64 false` reading two adjacent incoming caller stack argument slots. -/
theorem liftFnInst_stackArg_ldp64_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {rt1 rt2 rn : Reg} {imm : BitVec 64}
    {st st1 st' : FnLiftState} {s1 s2 id1 id2 : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldp .W64 false rt1 rt2 (.Offset rn imm), reloc := .none } = true)
    (hres : resolveDirectStackArgPair lay rn st imm = some (s1, s2))
    (hid1 : (stackArgs[s1]?).join = some id1)
    (hid2 : (stackArgs[s2]?).join = some id2)
    (hw1 : st.writeGpr rt1 (.ssa id1 .i64) = some st1)
    (hw2 : st1.writeGpr rt2 (.ssa id2 .i64) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨hr1, hn1, hsl1, _, _⟩ := fnWriteGpr_meta hw1
  obtain ⟨hr2, hn2, hsl2, _, _⟩ := fnWriteGpr_meta hw2
  have hd : delta = [] := List.append_cancel_right (hrev.symm.trans (hr2.trans hr1))
  subst hd
  obtain ⟨rfl, _, hea_eq⟩ := resolveDirectStackArgPair_spec hrel hres
  obtain ⟨hid1_lt, v1, hv1_get, hid1_env⟩ := hsa.ok s1 id1 hid1
  obtain ⟨hid2_lt, v2, hv2_get, hid2_env⟩ := hsa.ok (s1 + 1) id2 hid2
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus_pair (sp0 := rb0.sp) (dq := dq) hv1_get hv2_get
  have hrel1 := fnWriteGpr_stateRel (v := v1) hrel hw1 hid1_lt hid1_env
  have hrel2 := fnWriteGpr_stateRel (v := v2) hrel1 hw2 (by rw [hn1]; exact hid2_lt) (by rw [hn1]; exact hid2_env)
  have hsp_ok : checkMemSPAligned (.ldp .W64 false rt1 rt2 (.Offset rn imm)) rb = true :=
    fnStateRel_checkAddrSPAligned hrel (.Offset rn imm)
  let ea := rb0.sp + BitVec.ofNat 64 (8 * s1)
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldp .W64 false rt1 rt2 (.Offset rn imm)) rb = some (ea, 16) := by
    dsimp only [evalMemReadAddr?, evalAddrModePure, MemWidth.bytes]; rw [hea_eq]; rfl
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldp .W64 false rt1 rt2 (.Offset rn imm)) rb (leBytes64 v1 ++ leBytes64 v2) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
        (rb.writeReg64 rt1 v1).writeReg64 rt2 v2) := by
    change some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
      ((applyAddrWritebackPure rb none).writeReg64 rt1
        (word64OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 0)).writeReg64 rt2
        (word64OfBytesLE (leBytes64 v1 ++ leBytes64 v2) 8)) = _
    rw [applyAddrWritebackPure, word64OfBytesLE_append_leBytes64_zero,
        word64OfBytesLE_append_leBytes64_eight, word64OfBytesLE_leBytes64, atomOff_add4]
  have hlen16 : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
      ctx ∗ regsOwn rb ∗ ptsTo ea dq (leBytes64 v1 ++ leBytes64 v2) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ Hole ∗ P) := by
    rw [hfo]; exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had hlen16 hfin ?_
  have hrepack : ctx ∗ regsOwn ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
      ptsTo ea dq (leBytes64 v1 ++ leBytes64 v2) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn ((rb.writeReg64 rt1 v1).writeReg64 rt2 v2) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st'.nextId st'.slots atomBase ∗
      stackArgsOwn rb0.sp dq stackVals ∗ P := by
    rw [hn2, hn1, hsl2, hsl1, hfo]; exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hrepack (fun _ => Entails.rfl) ?_
  exact hcont env P _ hrel2 (by rw [hn2, hn1]; exact hsa) hwp

/-- Soundness for 32-bit `.ldp .W32 false` reading one 8-byte incoming caller stack argument slot. -/
theorem liftFnInst_stackArg_ldp32_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {rt1 rt2 rn : Reg} {imm : BitVec 64}
    {st st' : FnLiftState} {slotIdx id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldp .W32 false rt1 rt2 (.Offset rn imm), reloc := .none } = true)
    (hres : resolveDirectStackArg lay rn st imm 8 = some (slotIdx, 0))
    (hid : (stackArgs[slotIdx]?).join = some id)
    (hlift : (let (v1Id, st1) := st.emit1 .trunc64to32 id
              let (hiId, st2) := st1.emit1 (.lsr64Imm 32) id
              let (v2Id, st3) := st2.emit1 .trunc64to32 hiId
              do let st4 ← st3.writeGpr rt1 (.ssa v1Id .i32)
                 st4.writeGpr rt2 (.ssa v2Id .i32)) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨_, _, hea_eq⟩ := resolveDirectStackArg_spec hrel hres
  rw [BitVec.add_zero] at hea_eq
  obtain ⟨hid_lt, v, hv_get, hid_env⟩ := hsa.ok slotIdx id hid
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus (sp0 := rb0.sp) (dq := dq) hv_get
  let p1 := st.emit1 .trunc64to32 id
  let p2 := p1.2.emit1 (.lsr64Imm 32) id
  let p3 := p2.2.emit1 .trunc64to32 p2.1
  dsimp only [bind, Option.bind] at hlift
  cases hw1 : p3.2.writeGpr rt1 (.ssa p1.1 .i32) with
  | none => simp [p1, p2, p3, hw1] at hlift
  | some st4 =>
    simp only [p1, p2, p3, hw1] at hlift
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st rb .trunc64to32 id).atBase atomBase
    have pr2 := (fnEmit1_run (pl := pl) lay callees rb0 p1.2 rb (.lsr64Imm 32) id).atBase atomBase
    have pr3 := (fnEmit1_run (pl := pl) lay callees rb0 p2.2 rb .trunc64to32 p2.1).atBase atomBase
    obtain ⟨hr1, hn1, hsl1, _, _⟩ := fnWriteGpr_meta hw1
    obtain ⟨hr2, hn2, hsl2, _, _⟩ := fnWriteGpr_meta hlift
    have hdeq : delta = pr3.delta ++ (pr2.delta ++ pr1.delta) :=
      List.append_cancel_right (hrev.symm.trans (by
        rw [hr2, hr1, pr3.revOps_eq, pr2.revOps_eq, pr1.revOps_eq, List.append_assoc, List.append_assoc]))
    subst hdeq
    rw [List.reverse_append, List.reverse_append, List.append_assoc, List.append_assoc] at hwp
    obtain ⟨env1, hrel1, hpres01, ⟨h1_lt, h1_val⟩, hwp1⟩ :=
      pr1.run env P (pr2.delta.reverse ++ (pr3.delta.reverse ++ opsTail)) k hrel hwp
    obtain ⟨env2, hrel2, hpres12, ⟨h2_lt, h2_val⟩, hwp2⟩ :=
      pr2.run env1 P (pr3.delta.reverse ++ opsTail) k hrel1 hwp1
    obtain ⟨env3, hrel3, hpres23, ⟨h3_lt, h3_val⟩, hwp3⟩ :=
      pr3.run env2 P opsTail k hrel2 hwp2
    have hpres03 : ∀ j, j < st.nextId → envGet env3 (toDeBruijn p3.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres23 j (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hj pr1.nextId_le) pr2.nextId_le)).trans
        ((hpres12 j (Nat.lt_of_lt_of_le hj pr1.nextId_le)).trans (hpres01 j hj))
    have hlo : word32OfBytesLE (leBytes64 v) 0 = v.truncate 32 := by
      have h := subBytes_leBytes64_w32 v (byteOff := 0) (by omega)
      simpa [leBytes64, word32OfBytesLE] using h
    have hhi : word32OfBytesLE (leBytes64 v) 4 = (v >>> 32).truncate 32 := by
      have h := subBytes_leBytes64_w32 v (byteOff := 4) (by omega)
      simpa [leBytes64, word32OfBytesLE] using h
    have hv1_e1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = .i32 (v.truncate 32) := by
      rw [h1_val (.i64 v) (fun h => (hpres01 id h).trans hid_env) hid_lt]
    have hv1_e3 : envGet env3 (toDeBruijn p3.2.nextId p1.1) = .i32 (v.truncate 32) := by
      rw [hpres23 p1.1 (Nat.lt_of_lt_of_le h1_lt pr2.nextId_le), hpres12 p1.1 h1_lt, hv1_e1]
    have hv2_e2 : envGet env2 (toDeBruijn p2.2.nextId p2.1) = .i64 (v >>> 32) := by
      rw [h2_val (.i64 v) (fun h => (hpres12 id h).trans ((hpres01 id hid_lt).trans hid_env))
        (Nat.lt_of_lt_of_le hid_lt pr1.nextId_le)]
    have hv2_e3 : envGet env3 (toDeBruijn p3.2.nextId p3.1) = .i32 ((v >>> 32).truncate 32) := by
      rw [h3_val (.i64 (v >>> 32)) (fun h => (hpres23 p2.1 h).trans hv2_e2) h2_lt]
    have h1_lt3 : p1.1 < p3.2.nextId := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h1_lt pr2.nextId_le) pr3.nextId_le
    have hrel4 := fnWriteGpr_stateRel (v := (v.truncate 32).zeroExtend 64) hrel3 hw1 h1_lt3 ⟨v.truncate 32, hv1_e3, rfl⟩
    have hrel' := fnWriteGpr_stateRel (v := ((v >>> 32).truncate 32).zeroExtend 64) hrel4 hlift
      (by rw [hn1]; exact h3_lt) ⟨(v >>> 32).truncate 32, by rw [hn1]; exact hv2_e3, rfl⟩
    have hsp_ok : checkMemSPAligned (.ldp .W32 false rt1 rt2 (.Offset rn imm)) rb = true :=
      fnStateRel_checkAddrSPAligned hrel (.Offset rn imm)
    let ea := rb0.sp + BitVec.ofNat 64 (8 * slotIdx)
    have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (.ldp .W32 false rt1 rt2 (.Offset rn imm)) rb = some (ea, 8) := by
      dsimp only [evalMemReadAddr?, evalAddrModePure, MemWidth.bytes]; rw [hea_eq]; rfl
    have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (.ldp .W32 false rt1 rt2 (.Offset rn imm)) rb (leBytes64 v) =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
          (rb.writeReg64 rt1 ((v.truncate 32).zeroExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).zeroExtend 64)) := by
      change some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
        ((applyAddrWritebackPure rb none).writeReg .W32 rt1 (decodeMemSizedPure .W32 false (leBytes64 v) 0)).writeReg .W32 rt2
          (decodeMemSizedPure .W32 false (leBytes64 v) 4)) = _
      simp only [applyAddrWritebackPure, MachineRegs.writeReg, decodeMemSizedPure,
        Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.zeroExtend]
      rw [hlo, hhi, atomOff_add4, setWidth_setWidth_32, setWidth_setWidth_32]
    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots atomBase := by
      rw [hn2, hn1, hsl2, hsl1, pr3.slots_eq, pr2.slots_eq, pr1.slots_eq]
      exact framePrivateOwn_mono_env hpres03 hrel.slots_wf
    have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
        ctx ∗ regsOwn rb ∗ ptsTo ea dq (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots atomBase ∗ Hole ∗ P) := by
      rw [hfo]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ hpriv_mono)))) ?_
      exact Entails.of_eq (by sep_perm)
    refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
    refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
    have hrepack : ctx ∗ regsOwn ((rb.writeReg64 rt1 ((v.truncate 32).zeroExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).zeroExtend 64)) ∗
        ptsTo ea dq (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots atomBase ∗ Hole ∗ P) ⊢
        ctx ∗ regsOwn ((rb.writeReg64 rt1 ((v.truncate 32).zeroExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).zeroExtend 64)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env3 st'.nextId st'.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P := by
      rw [hfo]; exact Entails.of_eq (by sep_perm)
    refine Reaches.conseq hrepack (fun _ => Entails.rfl) ?_
    have hsa' : StackArgsRel lay stackVals stackArgs st'.nextId env3 := by
      rw [hn2, hn1]
      exact hsa.mono_env (Nat.le_trans (Nat.le_trans pr1.nextId_le pr2.nextId_le) pr3.nextId_le) hpres03
    exact hcont env3 P _ hrel' hsa' hwp3

/-- Soundness for signed 32-bit `.ldp .W64 true` (`LDPSW`) reading one 8-byte incoming caller stack arg slot. -/
theorem liftFnInst_stackArg_ldpsw_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {rt1 rt2 rn : Reg} {imm : BitVec 64}
    {st st' : FnLiftState} {slotIdx id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (hchk : checkFnMachInst atom off { inst := .ldp .W64 true rt1 rt2 (.Offset rn imm), reloc := .none } = true)
    (hres : resolveDirectStackArg lay rn st imm 8 = some (slotIdx, 0))
    (hid : (stackArgs[slotIdx]?).join = some id)
    (hlift : (let (lo32Id, st1) := st.emit1 .trunc64to32 id
              let (v1Id, st2) := st1.emit1 .sext32to64 lo32Id
              let (hi64Id, st3) := st2.emit1 (.lsr64Imm 32) id
              let (hi32Id, st4) := st3.emit1 .trunc64to32 hi64Id
              let (v2Id, st5) := st4.emit1 .sext32to64 hi32Id
              do let st6 ← st5.writeGpr rt1 (.ssa v1Id .i64)
                 st6.writeGpr rt2 (.ssa v2Id .i64)) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨_, _, hea_eq⟩ := resolveDirectStackArg_spec hrel hres
  rw [BitVec.add_zero] at hea_eq
  obtain ⟨hid_lt, v, hv_get, hid_env⟩ := hsa.ok slotIdx id hid
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus (sp0 := rb0.sp) (dq := dq) hv_get
  let p1 := st.emit1 .trunc64to32 id
  let p2 := p1.2.emit1 .sext32to64 p1.1
  let p3 := p2.2.emit1 (.lsr64Imm 32) id
  let p4 := p3.2.emit1 .trunc64to32 p3.1
  let p5 := p4.2.emit1 .sext32to64 p4.1
  dsimp only [bind, Option.bind] at hlift
  cases hw1 : p5.2.writeGpr rt1 (.ssa p2.1 .i64) with
  | none => simp [p1, p2, p3, p4, p5, hw1] at hlift
  | some st6 =>
    simp only [p1, p2, p3, p4, p5, hw1] at hlift
    have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st rb .trunc64to32 id).atBase atomBase
    have pr2 := (fnEmit1_run (pl := pl) lay callees rb0 p1.2 rb .sext32to64 p1.1).atBase atomBase
    have pr3 := (fnEmit1_run (pl := pl) lay callees rb0 p2.2 rb (.lsr64Imm 32) id).atBase atomBase
    have pr4 := (fnEmit1_run (pl := pl) lay callees rb0 p3.2 rb .trunc64to32 p3.1).atBase atomBase
    have pr5 := (fnEmit1_run (pl := pl) lay callees rb0 p4.2 rb .sext32to64 p4.1).atBase atomBase
    obtain ⟨hr1, hn1, hsl1, _, _⟩ := fnWriteGpr_meta hw1
    obtain ⟨hr2, hn2, hsl2, _, _⟩ := fnWriteGpr_meta hlift
    have hdeq : delta = pr5.delta ++ (pr4.delta ++ (pr3.delta ++ (pr2.delta ++ pr1.delta))) :=
      List.append_cancel_right (hrev.symm.trans (by
        rw [hr2, hr1, pr5.revOps_eq, pr4.revOps_eq, pr3.revOps_eq, pr2.revOps_eq, pr1.revOps_eq]
        simp only [List.append_assoc]))
    subst hdeq
    simp only [List.reverse_append, List.append_assoc] at hwp
    obtain ⟨env1, hrel1, hpres01, ⟨h1_lt, h1_val⟩, hwp1⟩ := pr1.run env P _ k hrel hwp
    obtain ⟨env2, hrel2, hpres12, ⟨h2_lt, h2_val⟩, hwp2⟩ := pr2.run env1 P _ k hrel1 hwp1
    obtain ⟨env3, hrel3, hpres23, ⟨h3_lt, h3_val⟩, hwp3⟩ := pr3.run env2 P _ k hrel2 hwp2
    obtain ⟨env4, hrel4, hpres34, ⟨h4_lt, h4_val⟩, hwp4⟩ := pr4.run env3 P _ k hrel3 hwp3
    obtain ⟨env5, hrel5, hpres45, ⟨h5_lt, h5_val⟩, hwp5⟩ := pr5.run env4 P opsTail k hrel4 hwp4
    have hle02 : st.nextId ≤ p2.2.nextId := Nat.le_trans pr1.nextId_le pr2.nextId_le
    have hle03 : st.nextId ≤ p3.2.nextId := Nat.le_trans hle02 pr3.nextId_le
    have hle04 : st.nextId ≤ p4.2.nextId := Nat.le_trans hle03 pr4.nextId_le
    have hle05 : st.nextId ≤ p5.2.nextId := Nat.le_trans hle04 pr5.nextId_le
    have hpres02 : ∀ j, j < st.nextId → envGet env2 (toDeBruijn p2.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres12 j (Nat.lt_of_lt_of_le hj pr1.nextId_le)).trans (hpres01 j hj)
    have hpres05 : ∀ j, j < st.nextId → envGet env5 (toDeBruijn p5.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
      fun j hj => (hpres45 j (Nat.lt_of_lt_of_le hj hle04)).trans
        ((hpres34 j (Nat.lt_of_lt_of_le hj hle03)).trans
          ((hpres23 j (Nat.lt_of_lt_of_le hj hle02)).trans (hpres02 j hj)))
    have hlo : word32OfBytesLE (leBytes64 v) 0 = v.truncate 32 := by
      have h := subBytes_leBytes64_w32 v (byteOff := 0) (by omega)
      simpa [leBytes64, word32OfBytesLE] using h
    have hhi : word32OfBytesLE (leBytes64 v) 4 = (v >>> 32).truncate 32 := by
      have h := subBytes_leBytes64_w32 v (byteOff := 4) (by omega)
      simpa [leBytes64, word32OfBytesLE] using h
    have hv1_e1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = .i32 (v.truncate 32) := by
      rw [h1_val (.i64 v) (fun h => (hpres01 id h).trans hid_env) hid_lt]
    have hv1_e2 : envGet env2 (toDeBruijn p2.2.nextId p2.1) = .i64 ((v.truncate 32).signExtend 64) := by
      rw [h2_val (.i32 (v.truncate 32)) (fun h => (hpres12 p1.1 h).trans hv1_e1) h1_lt]
    have hv1_e5 : envGet env5 (toDeBruijn p5.2.nextId p2.1) = .i64 ((v.truncate 32).signExtend 64) := by
      rw [hpres45 p2.1 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2_lt pr3.nextId_le) pr4.nextId_le),
          hpres34 p2.1 (Nat.lt_of_lt_of_le h2_lt pr3.nextId_le), hpres23 p2.1 h2_lt, hv1_e2]
    have hv3_e3 : envGet env3 (toDeBruijn p3.2.nextId p3.1) = .i64 (v >>> 32) := by
      rw [h3_val (.i64 v) (fun h => (hpres23 id h).trans ((hpres02 id hid_lt).trans hid_env))
        (Nat.lt_of_lt_of_le hid_lt hle02)]
    have hv4_e4 : envGet env4 (toDeBruijn p4.2.nextId p4.1) = .i32 ((v >>> 32).truncate 32) := by
      rw [h4_val (.i64 (v >>> 32)) (fun h => (hpres34 p3.1 h).trans hv3_e3) h3_lt]
    have hv5_e5 : envGet env5 (toDeBruijn p5.2.nextId p5.1) = .i64 (((v >>> 32).truncate 32).signExtend 64) := by
      rw [h5_val (.i32 ((v >>> 32).truncate 32)) (fun h => (hpres45 p4.1 h).trans hv4_e4) h4_lt]
    have h2_lt5 : p2.1 < p5.2.nextId :=
      Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h2_lt pr3.nextId_le) pr4.nextId_le) pr5.nextId_le
    have hrel6 := fnWriteGpr_stateRel (v := (v.truncate 32).signExtend 64) hrel5 hw1 h2_lt5 hv1_e5
    have hrel' := fnWriteGpr_stateRel (v := ((v >>> 32).truncate 32).signExtend 64) hrel6 hlift
      (by rw [hn1]; exact h5_lt) (by rw [hn1]; exact hv5_e5)
    have hsp_ok : checkMemSPAligned (.ldp .W64 true rt1 rt2 (.Offset rn imm)) rb = true :=
      fnStateRel_checkAddrSPAligned hrel (.Offset rn imm)
    let ea := rb0.sp + BitVec.ofNat 64 (8 * slotIdx)
    have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (.ldp .W64 true rt1 rt2 (.Offset rn imm)) rb = some (ea, 8) := by
      dsimp only [evalMemReadAddr?, evalAddrModePure, MemWidth.bytes]; rw [hea_eq]; rfl
    have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (.ldp .W64 true rt1 rt2 (.Offset rn imm)) rb (leBytes64 v) =
        some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4),
          (rb.writeReg64 rt1 ((v.truncate 32).signExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).signExtend 64)) := by
      change some ((pl.atomAddr atom.id + BitVec.ofNat 64 off) + 4#64,
        ((applyAddrWritebackPure rb none).writeReg64 rt1 (decodeMemSizedPure .W32 true (leBytes64 v) 0)).writeReg64 rt2
          (decodeMemSizedPure .W32 true (leBytes64 v) 4)) = _
      simp only [applyAddrWritebackPure, decodeMemSizedPure, ↓reduceIte]
      rw [hlo, hhi, atomOff_add4]
    have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
        framePrivateOwn pl lay rb0 env5 st'.nextId st'.slots atomBase := by
      rw [hn2, hn1, hsl2, hsl1, pr5.slots_eq, pr4.slots_eq, pr3.slots_eq, pr2.slots_eq, pr1.slots_eq]
      exact framePrivateOwn_mono_env hpres05 hrel.slots_wf
    have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
        ctx ∗ regsOwn rb ∗ ptsTo ea dq (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env5 st'.nextId st'.slots atomBase ∗ Hole ∗ P) := by
      rw [hfo]
      refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ hpriv_mono)))) ?_
      exact Entails.of_eq (by sep_perm)
    refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
    refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
    have hrepack : ctx ∗ regsOwn ((rb.writeReg64 rt1 ((v.truncate 32).signExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).signExtend 64)) ∗
        ptsTo ea dq (leBytes64 v) ∗
        (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env5 st'.nextId st'.slots atomBase ∗ Hole ∗ P) ⊢
        ctx ∗ regsOwn ((rb.writeReg64 rt1 ((v.truncate 32).signExtend 64)).writeReg64 rt2 (((v >>> 32).truncate 32).signExtend 64)) ∗
        StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env5 st'.nextId st'.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P := by
      rw [hfo]; exact Entails.of_eq (by sep_perm)
    refine Reaches.conseq hrepack (fun _ => Entails.rfl) ?_
    have hsa' : StackArgsRel lay stackVals stackArgs st'.nextId env5 := by
      rw [hn2, hn1]; exact hsa.mono_env hle05 hpres05
    exact hcont env5 P _ hrel' hsa' hwp5

/-- Soundness for SIMD 64-bit `.ldrSimd .D64` reading an incoming caller stack argument slot. -/
theorem liftFnInst_stackArg_ldrSimdD_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {vt : VReg} {rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st' : FnLiftState} {slotIdx id : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .ldrSimd .D64 vt addr, reloc := .none } = true)
    (hres : resolveDirectStackArg lay rn st imm 8 = some (slotIdx, 0))
    (hid : (stackArgs[slotIdx]?).join = some id)
    (hlift : (let (vId, st1) := st.emit1 .fmovDFrom64 id; st1.writeVreg vt vId) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨_, _, hea_eq⟩ := resolveDirectStackArg_spec hrel hres
  rw [BitVec.add_zero] at hea_eq
  obtain ⟨hid_lt, v, hv_get, hid_env⟩ := hsa.ok slotIdx id hid
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus (sp0 := rb0.sp) (dq := dq) hv_get
  let p1 := st.emit1 .fmovDFrom64 id
  have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st rb .fmovDFrom64 id).atBase atomBase
  obtain ⟨hwr, hn, hsl, _, _, _⟩ := fnWriteVreg_meta hlift
  have hdeq : delta = pr1.delta := List.append_cancel_right (hrev.symm.trans (hwr.trans pr1.revOps_eq))
  subst hdeq
  obtain ⟨env1, hrel1, hpres01, ⟨h1_lt, h1_val⟩, hwp1⟩ := pr1.run env P opsTail k hrel hwp
  have hv_e1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = .v128 (v.zeroExtend 128) := by
    rw [h1_val (.i64 v) (fun h => (hpres01 id h).trans hid_env) hid_lt]
  have hrel' := fnWriteVreg_stateRel (val := v.zeroExtend 128) hrel1 hlift h1_lt hv_e1
  have hsp_ok : checkMemSPAligned (.ldrSimd .D64 vt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  let ea := rb0.sp + BitVec.ofNat 64 (8 * slotIdx)
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 vt addr) rb = some (ea, 8) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]; rw [haddr_eq, hea_eq]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .D64 vt addr) rb (leBytes64 v) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeVReg128 vt (v.zeroExtend 128)) := by
    dsimp only [evalMemReadFinish?, decodeSimdSizedPure]; rw [haddr_eq]
    dsimp only [applyAddrWritebackPure]; rw [word64OfBytesLE_leBytes64, atomOff_add4]
  have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase := by
    rw [hn, hsl]; exact framePrivateOwn_mono_env hpres01 hrel.slots_wf
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
      ctx ∗ regsOwn rb ∗ ptsTo ea dq (leBytes64 v) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ Hole ∗ P) := by
    rw [hfo]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ hpriv_mono)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had (length_leBytes64 v) hfin ?_
  have hrepack : ctx ∗ regsOwn (rb.writeVReg128 vt (v.zeroExtend 128)) ∗ ptsTo ea dq (leBytes64 v) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeVReg128 vt (v.zeroExtend 128)) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env1 st'.nextId st'.slots atomBase ∗
      stackArgsOwn rb0.sp dq stackVals ∗ P := by
    rw [hfo]; exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hrepack (fun _ => Entails.rfl) ?_
  exact hcont env1 P _ hrel' (by rw [hn]; exact hsa.mono_env pr1.nextId_le hpres01) hwp1

/-- Soundness for SIMD 128-bit `.ldrSimd .Q128` reading two adjacent incoming caller stack arg slots. -/
theorem liftFnInst_stackArg_ldrSimdQ_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    {lay : FrameLayout} {callees : CalleeEnv} {rb0 : MachineRegs} {atomBase : BitVec 64}
    {dq : Dfrac} {stackVals : List (BitVec 64)} {stackArgs : List (Option Nat)}
    {off : Nat} {vt : VReg} {rn : Reg} {imm : BitVec 64} {addr : AddrMode}
    {st st' : FnLiftState} {s1 s2 id1 id2 : Nat}
    {delta opsTail : List Op} {env : List Val} {rb : MachineRegs}
    {P : SepProp} {post : BitVec 64 → SepProp} {k : List Val → SepProp → Prop}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hatom_align : Nat.max atom.align 4 % 4 = 0)
    (haddr_eq : evalAddrModePure rb addr = (rb.readReg64 rn + imm, none))
    (hchk : checkFnMachInst atom off { inst := .ldrSimd .Q128 vt addr, reloc := .none } = true)
    (hres : resolveDirectStackArgPair lay rn st imm = some (s1, s2))
    (hid1 : (stackArgs[s1]?).join = some id1)
    (hid2 : (stackArgs[s2]?).join = some id2)
    (hlift : (let (v0Id, st1) := st.emit1 .fmovDFrom64 id1
              let (vId, st2) := st1.emit2 .fmovHiDFrom64 v0Id id2
              st2.writeVreg vt vId) = some st')
    (hrev : st'.revOps = delta ++ st.revOps)
    (hrel : FnStateRel pl lay rb0 st env rb atomBase)
    (hsa : StackArgsRel lay stackVals stackArgs st.nextId env)
    (hwp : wpOps callees (allocaBaseOf lay rb0.sp) (delta.reverse ++ opsTail) env P k)
    (hcont : ∀ env' P' rb', FnStateRel pl lay rb0 st' env' rb' atomBase →
      StackArgsRel lay stackVals stackArgs st'.nextId env' →
      wpOps callees (allocaBaseOf lay rb0.sp) opsTail env' P' k →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
          framePrivateOwn pl lay rb0 env' st'.nextId st'.slots atomBase ∗
          stackArgsOwn rb0.sp dq stackVals ∗ P') post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗
        stackArgsOwn rb0.sp dq stackVals ∗ P) post := by
  obtain ⟨rfl, _, hea_eq⟩ := resolveDirectStackArgPair_spec hrel hres
  obtain ⟨hid1_lt, v1, hv1_get, hid1_env⟩ := hsa.ok s1 id1 hid1
  obtain ⟨hid2_lt, v2, hv2_get, hid2_env⟩ := hsa.ok (s1 + 1) id2 hid2
  obtain ⟨Hole, hfo⟩ := stackArgsOwn_focus_pair (sp0 := rb0.sp) (dq := dq) hv1_get hv2_get
  let p1 := st.emit1 .fmovDFrom64 id1
  let p2 := p1.2.emit2 .fmovHiDFrom64 p1.1 id2
  have pr1 := (fnEmit1_run (pl := pl) lay callees rb0 st rb .fmovDFrom64 id1).atBase atomBase
  have pr2 := (fnEmit2_run (pl := pl) lay callees rb0 p1.2 rb .fmovHiDFrom64 p1.1 id2).atBase atomBase
  obtain ⟨hwr, hn, hsl, _, _, _⟩ := fnWriteVreg_meta hlift
  have hrev2 : p2.2.revOps = (pr2.delta ++ pr1.delta) ++ st.revOps := by
    rw [pr2.revOps_eq, pr1.revOps_eq, List.append_assoc]
  have hdeq : delta = pr2.delta ++ pr1.delta :=
    List.append_cancel_right (hrev.symm.trans (hwr.trans hrev2))
  subst hdeq
  rw [List.reverse_append, List.append_assoc] at hwp
  obtain ⟨env1, hrel1, hpres01, ⟨h1_lt, h1_val⟩, hwp1⟩ := pr1.run env P (pr2.delta.reverse ++ opsTail) k hrel hwp
  obtain ⟨env2, hrel2, hpres12, ⟨h2_lt, h2_val⟩, hwp2⟩ := pr2.run env1 P opsTail k hrel1 hwp1
  have hpres02 : ∀ j, j < st.nextId → envGet env2 (toDeBruijn p2.2.nextId j) = envGet env (toDeBruijn st.nextId j) :=
    fun j hj => (hpres12 j (Nat.lt_of_lt_of_le hj pr1.nextId_le)).trans (hpres01 j hj)
  have hq_e1 : envGet env1 (toDeBruijn p1.2.nextId p1.1) = .v128 (v1.zeroExtend 128) := by
    rw [h1_val (.i64 v1) (fun h => (hpres01 id1 h).trans hid1_env) hid1_lt]
  let qval : BitVec 128 := (v1.zeroExtend 128 &&& 0xffffffffffffffff#128) ||| (v2.zeroExtend 128 <<< 64)
  have hq_e2 : envGet env2 (toDeBruijn p2.2.nextId p2.1) = .v128 qval := by
    rw [h2_val (.v128 (v1.zeroExtend 128)) (.i64 v2)
      (fun h => (hpres12 p1.1 h).trans hq_e1)
      (fun h => (hpres12 id2 h).trans ((hpres01 id2 hid2_lt).trans hid2_env))
      h1_lt (Nat.lt_of_lt_of_le hid2_lt pr1.nextId_le)]
  have hrel' := fnWriteVreg_stateRel (val := qval) hrel2 hlift h2_lt hq_e2
  have hsp_ok : checkMemSPAligned (.ldrSimd .Q128 vt addr) rb = true :=
    fnStateRel_checkAddrSPAligned hrel addr
  let ea := rb0.sp + BitVec.ofNat 64 (8 * s1)
  have had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .Q128 vt addr) rb = some (ea, 16) := by
    dsimp only [evalMemReadAddr?, SimdMemSize.bytes]; rw [haddr_eq, hea_eq]
  have hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (.ldrSimd .Q128 vt addr) rb (leBytes64 v1 ++ leBytes64 v2) =
      some (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4), rb.writeVReg128 vt qval) := by
    dsimp only [evalMemReadFinish?, decodeSimdSizedPure]; rw [haddr_eq]
    dsimp only [applyAddrWritebackPure]
    rw [word128OfBytesLE_append_leBytes64, atomOff_add4]
  have hlen16 : (leBytes64 v1 ++ leBytes64 v2).length = 16 := by simp
  have hpriv_mono : framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ⊢
      framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots atomBase := by
    rw [hn, hsl]; exact framePrivateOwn_mono_env hpres02 hrel.slots_wf
  have hpre_rw : ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env st.nextId st.slots atomBase ∗ stackArgsOwn rb0.sp dq stackVals ∗ P ⊢
      ctx ∗ regsOwn rb ∗ ptsTo ea dq (leBytes64 v1 ++ leBytes64 v2) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots atomBase ∗ Hole ∗ P) := by
    rw [hfo]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ hpriv_mono)))) ?_
    exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hpre_rw (fun _ => Entails.rfl) ?_
  refine step_fnAtom_ldr_exact hctx hatom_align hchk hsp_ok had hlen16 hfin ?_
  have hrepack : ctx ∗ regsOwn (rb.writeVReg128 vt qval) ∗ ptsTo ea dq (leBytes64 v1 ++ leBytes64 v2) ∗
      (StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
        framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots atomBase ∗ Hole ∗ P) ⊢
      ctx ∗ regsOwn (rb.writeVReg128 vt qval) ∗
      StackBelow (rb0.sp - BitVec.ofNat 64 lay.frameSize) lay.maxCalleeStack ∗
      framePrivateOwn pl lay rb0 env2 st'.nextId st'.slots atomBase ∗
      stackArgsOwn rb0.sp dq stackVals ∗ P := by
    rw [hfo]; exact Entails.of_eq (by sep_perm)
  refine Reaches.conseq hrepack (fun _ => Entails.rfl) ?_
  exact hcont env2 P _ hrel' (by rw [hn]; exact hsa.mono_env (Nat.le_trans pr1.nextId_le pr2.nextId_le) hpres02) hwp2

end VDec.Lift
