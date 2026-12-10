/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Bridge
public import ProofLib.Testing.VDec.CrossOpt.ScoreOz
public import ProofLib.Testing.VDec.CrossOpt.ScoreO3
import ProofLib.Sep.Tactics

/-!
# Cross-Optimization Pure Equivalence: Constant-Trip-Count Unrolling & Load Hoisting (`clang -Oz` vs `-O3`)

Proves exact behavioral equivalence between `clang -Oz` (33 insns, rolled constant-4-iteration loop,
shared early exit, late `flags` load) and `clang -O3` (39 insns, fully unrolled acyclic DAG,
duplicated early exits, hoisted `flags` load) on `widget_score` over a 16-byte struct slice
(`ptsTo rb.x0 dq bs`), transferring one shared `AtomSep.AbiSpec` (`widgetScoreSpec`) to both binaries.

Note: `widget_score` has a constant trip count of 4 (evaluated at fixed `fuel := 16`); this test
demonstrates constant-trip-count unrolling and load-hoisting transfer, not general arbitrary-trip-count
loop transfer across optimization levels.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CrossOpt

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract

private theorem condHolds_eq_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .EQ (subPState a b) = (a == b) := by
  simp [Arm64.ConditionHolds, subPState_z]

private theorem condHolds_ne_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .NE (subPState a b) = !(a == b) := by
  simp [Arm64.ConditionHolds, subPState_z]

private theorem condHolds_cc_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .CC (subPState a b) = decide (a < b) := by
  simp only [Arm64.ConditionHolds, subPState_c]
  by_cases h : a < b
  · have hnot : ¬ (b ≤ a) := BitVec.not_le.mpr h
    simp [h, hnot]
  · have hle : b ≤ a := BitVec.not_lt.mp h
    simp [h, hle]

private theorem condHolds_hi_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .HI (subPState a b) = decide (b < a) := by
  simp only [Arm64.ConditionHolds, subPState_c, subPState_z]
  by_cases h : b < a
  · have hle : b ≤ a := BitVec.le_of_lt h
    have hne : a ≠ b := fun heq => by subst heq; exact BitVec.lt_irrefl a h
    simp [h, hle, beq_false_of_ne hne]
  · have hle : a ≤ b := BitVec.not_lt.mp h
    by_cases heq : a = b
    · subst heq; simp
    · have hnot : ¬ (b ≤ a) := fun hba => heq (BitVec.le_antisymm hle hba)
      simp [h, hnot]

private theorem condHolds_ls_subPState {w : Nat} (a b : BitVec w) :
    Arm64.ConditionHolds .LS (subPState a b) = decide (a ≤ b) := by
  have hls : Arm64.ConditionHolds .LS (subPState a b) =
      !(Arm64.ConditionHolds .HI (subPState a b)) := by
    simp [Arm64.ConditionHolds]
  rw [hls, condHolds_hi_subPState]
  by_cases h : a ≤ b
  · have hnot : ¬ (b < a) := BitVec.not_lt.mpr h
    simp [h, hnot]
  · have hlt : b < a := BitVec.not_le.mp h
    simp [h, hlt]

private theorem readMemRegions_single_zero (base : BitVec 64) (bs : List (BitVec 8))
    (w : MemWidth) (hbound : w.bytes ≤ bs.length) :
    readMemRegions [(base, bs)] base w = some (AtomSep.Pure.readSlice bs 0 w.bytes) := by
  simp [readMemRegions, hbound]

private theorem readMemRegions_single_offset (base off : BitVec 64) (bs : List (BitVec 8))
    (w : MemWidth) (hbound : off.toNat + w.bytes ≤ bs.length) :
    readMemRegions [(base, bs)] (base + off) w =
      some (AtomSep.Pure.readSlice bs off.toNat w.bytes) := by
  have hsub : (base + off - base).toNat = off.toNat := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp [readMemRegions, hsub, hbound]


/-! ### Pure Cross-Opt Equivalence (`-Oz` Rolled Loop vs `-O3` Unrolled DAG) & Shared `AbiSpec` -/

/-- One round of the pure `widget_score` mixing function. -/
@[expose] def widgetMixStep (x k : BitVec 64) : BitVec 64 :=
  (x ^^^ (x >>> 13)) + k

/-- Closed-form pure functional specification of `widget_score` over a 16-byte `WidgetHeader`. -/
@[expose] def widgetScoreModel (bs : List (BitVec 8)) : BitVec 64 :=
  let epoch  : BitVec 64 := Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0
  let subsec : BitVec 32 := Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs 8 4) 0
  let zone16 : BitVec 16 := Arm64.word16OfBytesLE (AtomSep.Pure.readSlice bs 12 2) 0
  let kind   : BitVec 8  := (AtomSep.Pure.readSlice bs 14 1).headD 0#8
  let flags  : BitVec 8  := (AtomSep.Pure.readSlice bs 15 1).headD 0#8
  if 1000000000#32 ≤ subsec then
    0#64
  else if decide (zone16.toInt < -1440 ∨ 1440 < zone16.toInt) then
    0#64
  else
    let k := kind.zeroExtend 64
    let acc0 := epoch ^^^ subsec.zeroExtend 64
    let acc1 := widgetMixStep acc0 k
    let acc2 := widgetMixStep acc1 (k + 1#64)
    let acc3 := widgetMixStep acc2 (k + 2#64)
    let acc4 := widgetMixStep acc3 (k + 3#64)
    if flags.getLsbD 0 then
      (acc4 >>> 3) + (zone16.signExtend 64 + 1440#64)
    else if flags.getLsbD 1 then
      (acc4 >>> 5) ^^^ 0x5a5a#64
    else
      acc4 + 7#64

private theorem widgetScore_zone_range_eq (zone16 : BitVec 16) :
    Arm64.ConditionHolds .LS
      (subPState 0xf4bf#32
        ((((zone16.signExtend 64).truncate 32 - 0x5a1#32).truncate 16).zeroExtend 32)) =
      !(decide (zone16.toInt < -1440 ∨ 1440 < zone16.toInt)) := by
  rw [condHolds_ls_subPState]
  have htr32 : (zone16.signExtend 64).truncate 32 = zone16.signExtend 32 := by
    simp [BitVec.truncate]
  have hse : (zone16.signExtend 32).truncate 16 = zone16 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    simp only [BitVec.truncate, BitVec.getElem_setWidth]
    rw [← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_signExtend]
    have hlt32 : i < 32 := by omega
    simp [hi, hlt32]
  have hsub16 : (((zone16.signExtend 64).truncate 32 - 0x5a1#32).truncate 16) = zone16 - 0x5a1#16 := by
    rw [htr32]
    apply BitVec.eq_of_toNat_eq
    have h16 : (zone16.signExtend 32).toNat % 65536 = zone16.toNat := by
      have := congrArg BitVec.toNat hse
      simpa [BitVec.truncate] using this
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  rw [hsub16]
  have hzlt : zone16.toNat < 65536 := zone16.isLt
  have hle_iff : (0xf4bf#32 ≤ (zone16 - 0x5a1#16).zeroExtend 32) ↔
      (zone16.toNat ≤ 1440 ∨ 64096 ≤ zone16.toNat) := by
    simp only [BitVec.le_def, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
      BitVec.toNat_ofNat]
    omega
  have hint_iff : ¬ (zone16.toInt < -1440 ∨ 1440 < zone16.toInt) ↔
      (zone16.toNat ≤ 1440 ∨ 64096 ≤ zone16.toNat) := by
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
  by_cases h : zone16.toInt < -1440 ∨ 1440 < zone16.toInt
  · have hnot : ¬ (0xf4bf#32 ≤ (zone16 - 0x5a1#16).zeroExtend 32) := by
      rw [hle_iff]; exact fun hok => (hint_iff.mpr hok) h
    simp [h, hnot]
  · have hok : 0xf4bf#32 ≤ (zone16 - 0x5a1#16).zeroExtend 32 := by
      rw [hle_iff]; exact hint_iff.mp h
    simp [h, hok]

private theorem zext8_32_64 (b : BitVec 8) : (b.zeroExtend 32).zeroExtend 64 = b.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq; simp

private theorem widgetScore_o3Pure_eq_model (symAddr : SymId → BitVec 64)
    (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    widget_score_o3Pure symAddr [(base, bs)] base = some (widgetScoreModel bs) := by
  have hr8 : readMemRegions [(base, bs)] (base + 0x8#64) .W32 = some (AtomSep.Pure.readSlice bs 8 4) :=
    readMemRegions_single_offset base 0x8#64 bs .W32 (by simp [MemWidth.bytes, hlen])
  have hr12 : readMemRegions [(base, bs)] (base + 0xc#64) .H16 = some (AtomSep.Pure.readSlice bs 12 2) :=
    readMemRegions_single_offset base 0xc#64 bs .H16 (by simp [MemWidth.bytes, hlen])
  have hr0 : readMemRegions [(base, bs)] base .X64 = some (AtomSep.Pure.readSlice bs 0 8) :=
    readMemRegions_single_zero base bs .X64 (by simp [MemWidth.bytes, hlen])
  have hr14 : readMemRegions [(base, bs)] (base + 0xe#64) .B8 = some (AtomSep.Pure.readSlice bs 14 1) :=
    readMemRegions_single_offset base 0xe#64 bs .B8 (by simp [MemWidth.bytes, hlen])
  have hr15 : readMemRegions [(base, bs)] (base + 0xf#64) .B8 = some (AtomSep.Pure.readSlice bs 15 1) :=
    readMemRegions_single_offset base 0xf#64 bs .B8 (by simp [MemWidth.bytes, hlen])
  dsimp only [widget_score_o3Pure, widget_score_o3PureBlk0, widgetScoreModel]
  rw [hr8]
  simp only [Bind.bind, Option.bind]
  have hv8 : ((0xc9ff#32 &&& 0xffff#32) ||| 0x3b9a0000#32) = 999999999#32 := by decide
  rw [hv8, condHolds_ls_subPState]
  have hsubsec : ∀ s : BitVec 32,
      decide (s ≤ 999999999#32) = !(decide (1000000000#32 ≤ s)) := by
    intro s
    by_cases h : 1000000000#32 ≤ s
    · have hnot : ¬ (s ≤ 999999999#32) := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hnot]
    · have hle : s ≤ 999999999#32 := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat] at h ⊢; omega
      simp [h, hle]
  rw [hsubsec]
  by_cases hsub : 1000000000#32 ≤ Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs 8 4) 0
  · simp [hsub, widget_score_o3PureBlk1]
  · simp only [hsub, decide_false, Bool.not_false, ↓reduceIte]
    dsimp only [widget_score_o3PureBlk2]
    rw [hr12]
    simp only [Bind.bind, Option.bind]
    rw [widgetScore_zone_range_eq]
    by_cases hz : (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice bs 12 2) 0).toInt < -1440 ∨
        1440 < (Arm64.word16OfBytesLE (AtomSep.Pure.readSlice bs 12 2) 0).toInt
    · simp [hz, widget_score_o3PureBlk3]
    · simp only [hz, decide_false, Bool.not_false, ↓reduceIte]
      dsimp only [widget_score_o3PureBlk4, widget_score_o3PureBlk5, widget_score_o3PureBlk6,
        widget_score_o3PureBlk7, widget_score_o3PureBlk8, widgetMixStep]
      rw [hr0, hr14, hr15]
      simp only [Bind.bind, Option.bind]
      rw [zext8_32_64, zext8_32_64]
      have hreassoc : ∀ (x k c : BitVec 64), (k + x) + c = x + (k + c) := by
        intro x k c
        rw [BitVec.add_comm k x, BitVec.add_assoc]
      have hacc : ∀ (a k : BitVec 64),
          let v14 := (a ^^^ (a >>> 13)) + k
          let v20 := (k + (v14 ^^^ (v14 >>> 13))) + 0x1#64
          let v26 := (k + (v20 ^^^ (v20 >>> 13))) + 0x2#64
          let v32 := (k + (v26 ^^^ (v26 >>> 13))) + 0x3#64
          let m1 := (a ^^^ (a >>> 13)) + k
          let m2 := (m1 ^^^ (m1 >>> 13)) + (k + 1#64)
          let m3 := (m2 ^^^ (m2 >>> 13)) + (k + 2#64)
          let m4 := (m3 ^^^ (m3 >>> 13)) + (k + 3#64)
          v32 = m4 := by
        intro a k
        dsimp only []
        have s2 : ∀ x, (k + x) + 0x1#64 = x + (k + 1#64) := fun x => hreassoc x k 1#64
        have s3 : ∀ x, (k + x) + 0x2#64 = x + (k + 2#64) := fun x => hreassoc x k 2#64
        have s4 : ∀ x, (k + x) + 0x3#64 = x + (k + 3#64) := fun x => hreassoc x k 3#64
        rw [s2, s3, s4]
      have hfl0 : ∀ b : BitVec 8, (b.zeroExtend 64).getLsbD 0 = b.getLsbD 0 := fun _ => by simp
      have hfl1 : ∀ b : BitVec 8, (b.zeroExtend 64).getLsbD 1 = b.getLsbD 1 := fun _ => by simp
      rw [hfl0, hfl1]
      have hfinal := hacc
        (Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 ^^^
          (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs 8 4) 0).zeroExtend 64)
        (((AtomSep.Pure.readSlice bs 14 1).headD 0#8).zeroExtend 64)
      dsimp only [] at hfinal
      rw [hfinal]
      cases h0 : ((AtomSep.Pure.readSlice bs 15 1).headD 0#8).getLsbD 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h1 : ((AtomSep.Pure.readSlice bs 15 1).headD 0#8).getLsbD 1
        · rfl
        · simp only [↓reduceIte]
          exact congrArg some (by rw [BitVec.xor_comm]; rfl)
      · simp only [↓reduceIte]
        exact congrArg some (by
          rw [BitVec.add_comm ((Arm64.word16OfBytesLE (AtomSep.Pure.readSlice bs 12 2) 0).signExtend 64),
            BitVec.add_assoc]; rfl)

private theorem oz_blk2_eval (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 1) 2 [] = some [.i64 0#64] := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_2) rfl]
  dsimp only [widget_score_oz_ir_2]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem oz_blk7_eval (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (acc : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 1) 7 [.i64 acc] = some [.i64 (acc + 7#64)] := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_7) rfl]
  dsimp only [widget_score_oz_ir_7]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem oz_blk8_eval (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (zone acc : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 1) 8 [.i64 zone, .i64 acc] =
      some [.i64 ((zone + (acc >>> 3)) + 0x5a0#64)] := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_8) rfl]
  dsimp only [widget_score_oz_ir_8]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem oz_blk9_eval (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (acc : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 1) 9 [.i64 acc] =
      some [.i64 ((0x5a5a#32).zeroExtend 64 ^^^ (acc >>> 5))] := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_9) rfl]
  dsimp only [widget_score_oz_ir_9]
  ir_pure_blk_ops; ir_pure_blk_ret

private theorem oz_blk6_eval (symAddr : SymId → BitVec 64) (mem : List ReadRegion) (fuel : Nat) (fl acc : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 2) 6 [.i64 fl, .i64 acc] =
      (widget_score_o3PureBlk5 symAddr mem fl acc).map (fun r => [.i64 r]) := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_6) rfl]
  dsimp only [widget_score_oz_ir_6, widget_score_o3PureBlk5]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact oz_blk9_eval symAddr mem fuel acc
  · exact oz_blk7_eval symAddr mem fuel acc

private theorem oz_blk5_eval (symAddr : SymId → BitVec 64) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 16) (fuel : Nat) (zone acc : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr [(base, bs)] (fuel + 3) 5 [.i64 base, .i64 zone, .i64 acc] =
      let fl : BitVec 64 := (((AtomSep.Pure.readSlice bs 15 1).headD 0#8).zeroExtend 32).zeroExtend 64
      (if fl.getLsbD 0 then
        widget_score_o3PureBlk7 symAddr [(base, bs)] zone acc
       else
        widget_score_o3PureBlk5 symAddr [(base, bs)] fl acc).map (fun r => [.i64 r]) := by
  have hr15 : readMemRegions [(base, bs)] (base + 0xf#64) .B8 = some (AtomSep.Pure.readSlice bs 15 1) :=
    readMemRegions_single_offset base 0xf#64 bs .B8 (by simp [MemWidth.bytes, hlen])
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_5) rfl]
  dsimp only [widget_score_oz_ir_5]
  ir_pure_blk_ops
  rw [evalPureOps_load_step]
  dsimp only [envGet, Val.as64]
  rw [hr15, option_bind_some_left]
  dsimp only [decodeLoadVal]
  ir_pure_blk_ops; ir_pure_blk_term
  refine ite_bool_congr_map _ _ _ _ ?_ ?_
  · exact oz_blk8_eval symAddr [(base, bs)] (fuel + 1) zone acc
  · exact oz_blk6_eval symAddr [(base, bs)] fuel _ acc

private theorem oz_blk4_step (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (fuel : Nat) (acc cnt k base zone : BitVec 64) :
    evalPureFuel widget_score_ozIR symAddr mem (fuel + 1) 4
      [.i64 acc, .i64 cnt, .i64 k, .i64 base, .i64 zone] =
      let acc' := k + (acc ^^^ (acc >>> 13))
      let cnt' := cnt - 1#64
      if !(cnt' == 0#64) then
        evalPureFuel widget_score_ozIR symAddr mem fuel 4
          [.i64 acc', .i64 cnt', .i64 (k + 1#64), .i64 base, .i64 zone]
      else
        evalPureFuel widget_score_ozIR symAddr mem fuel 5 [.i64 base, .i64 zone, .i64 acc'] := by
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_4) rfl]
  dsimp only [widget_score_oz_ir_4]
  ir_pure_blk_ops; ir_pure_blk_term
  try rw [show 13 % 64 = 13 from rfl]
  rfl

private theorem ite_bool_true_eq {α : Type} {c : Bool} {t f : α} (hc : c = true := by rfl) :
    (if c = true then t else f) = t := by
  subst hc; rfl

private theorem ite_bool_false_eq {α : Type} {c : Bool} {t f : α} (hc : c = false := by rfl) :
    (if c = true then t else f) = f := by
  subst hc; rfl

private theorem ite_cond_hi_ls_congr_map {α β : Type} (p : PState) (t f : Option α) (h : α → β)
    {tl fl : Option β} (ht : fl = t.map h) (hf : tl = f.map h) :
    (if Arm64.ConditionHolds .HI p = true then tl else fl) =
      (if Arm64.ConditionHolds .LS p = true then t else f).map h := by
  rcases p with ⟨_, z, c, _⟩
  cases c <;> cases z <;> simp [Arm64.ConditionHolds, ht, hf]

/-- Pure Lean cross-optimization equivalence proving that the Clang `-Oz` rolled 4-iteration loop
    (`evalPureFuel` with `fuel := 16`) produces the EXACT SAME result as the Clang `-O3` unrolled
    acyclic DAG (`widget_score_o3Pure`) for every valid 16-byte `WidgetHeader`. -/
theorem widgetScore_oz_eq_o3 (symAddr : SymId → BitVec 64) (base : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 16) (_hwrap : base.toNat + 16 ≤ 2 ^ 64) :
    evalPureFuel widget_score_ozIR symAddr [(base, bs)] 16 0 [.i64 base] =
      (widget_score_o3Pure symAddr [(base, bs)] base).map (fun r => [.i64 r]) := by
  have hr8 : readMemRegions [(base, bs)] (base + 0x8#64) .W32 = some (AtomSep.Pure.readSlice bs 8 4) :=
    readMemRegions_single_offset base 0x8#64 bs .W32 (by simp [MemWidth.bytes, hlen])
  have hr12 : readMemRegions [(base, bs)] (base + 0xc#64) .H16 = some (AtomSep.Pure.readSlice bs 12 2) :=
    readMemRegions_single_offset base 0xc#64 bs .H16 (by simp [MemWidth.bytes, hlen])
  have hr0 : readMemRegions [(base, bs)] base .X64 = some (AtomSep.Pure.readSlice bs 0 8) :=
    readMemRegions_single_zero base bs .X64 (by simp [MemWidth.bytes, hlen])
  have hr14 : readMemRegions [(base, bs)] (base + 0xe#64) .B8 = some (AtomSep.Pure.readSlice bs 14 1) :=
    readMemRegions_single_offset base 0xe#64 bs .B8 (by simp [MemWidth.bytes, hlen])
  have hr15 : readMemRegions [(base, bs)] (base + 0xf#64) .B8 = some (AtomSep.Pure.readSlice bs 15 1) :=
    readMemRegions_single_offset base 0xf#64 bs .B8 (by simp [MemWidth.bytes, hlen])
  -- Step Block 0 (subsec bounds check)
  rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_0) rfl]
  dsimp only [widget_score_oz_ir_0, widget_score_o3Pure, widget_score_o3PureBlk0]
  ir_pure_blk_ops
  rw [evalPureOps_load_step]
  dsimp only [envGet, Val.as64]
  rw [hr8, option_bind_some_left]
  dsimp only [decodeLoadVal]
  ir_pure_blk_ops; ir_pure_blk_term
  simp only [Option.bind]
  refine ite_cond_hi_ls_congr_map _ _ _ _ ?_ ?_
  · -- Valid subsec: Step Block 1 (zone bounds check)
    rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_1) rfl]
    dsimp only [widget_score_oz_ir_1, widget_score_o3PureBlk2]
    ir_pure_blk_ops
    rw [evalPureOps_load_step]
    dsimp only [envGet, Val.as64]
    rw [hr12, option_bind_some_left]
    dsimp only [decodeLoadVal]
    ir_pure_blk_ops; ir_pure_blk_term
    simp only [Bind.bind, Option.bind]
    refine ite_bool_congr_map _ _ _ _ ?_ ?_
    · -- Valid zone: Step Block 3 (load epoch & kind, initialize loop counter = 4)
      rw [evalPureFuel_succ_blk (blk := widget_score_oz_ir_3) rfl]
      dsimp only [widget_score_oz_ir_3, widget_score_o3PureBlk4]
      ir_pure_blk_ops
      rw [evalPureOps_load_step]
      dsimp only [envGet, Val.as64]
      rw [hr0, option_bind_some_left]
      dsimp only [decodeLoadVal]
      ir_pure_blk_ops
      rw [evalPureOps_load_step]
      dsimp only [envGet, Val.as64]
      rw [hr14, option_bind_some_left]
      dsimp only [decodeLoadVal]
      ir_pure_blk_ops; ir_pure_blk_term
      rw [hr15]
      simp only [Option.bind]
      refine Eq.trans (ite_bool_false_eq (c := (0x4#32).zeroExtend 64 == 0#64) rfl) ?_
      rw [show (0x4#32).zeroExtend 64 = 4#64 from rfl]
      -- Unroll the 4 fixed iterations of Block 4 purely via oz_blk4_step
      rw [oz_blk4_step (fuel := 12)]
      dsimp only []
      refine Eq.trans (ite_bool_true_eq (c := !(4#64 - 1#64 == 0#64)) rfl) ?_
      rw [show (4#64 - 1#64) = 3#64 from rfl]
      rw [oz_blk4_step (fuel := 11)]
      dsimp only []
      refine Eq.trans (ite_bool_true_eq (c := !(3#64 - 1#64 == 0#64)) rfl) ?_
      rw [show (3#64 - 1#64) = 2#64 from rfl]
      rw [oz_blk4_step (fuel := 10)]
      dsimp only []
      refine Eq.trans (ite_bool_true_eq (c := !(2#64 - 1#64 == 0#64)) rfl) ?_
      rw [show (2#64 - 1#64) = 1#64 from rfl]
      rw [oz_blk4_step (fuel := 9)]
      dsimp only []
      refine Eq.trans (ite_bool_false_eq (c := !(1#64 - 1#64 == 0#64)) rfl) ?_
      -- Step Block 5 (late flags load) -> matches hoisted flags load in -O3
      rw [oz_blk5_eval symAddr base bs hlen 6]
      -- Match the 4 rolled rounds against the 4 unrolled reassociated rounds in -O3
      have hrounds : ∀ (a k : BitVec 64),
          let r1 := k + (a ^^^ (a >>> 13))
          let r2 := (k + 1#64) + (r1 ^^^ (r1 >>> 13))
          let r3 := ((k + 1#64) + 1#64) + (r2 ^^^ (r2 >>> 13))
          let r4 := (((k + 1#64) + 1#64) + 1#64) + (r3 ^^^ (r3 >>> 13))
          let v14 := (a ^^^ (a >>> 13)) + k
          let v20 := (k + (v14 ^^^ (v14 >>> 13))) + 0x1#64
          let v26 := (k + (v20 ^^^ (v20 >>> 13))) + 0x2#64
          let v32 := (k + (v26 ^^^ (v26 >>> 13))) + 0x3#64
          r4 = v32 := by
        intro a k
        have h1 : k + (a ^^^ (a >>> 13)) = (a ^^^ (a >>> 13)) + k := BitVec.add_comm _ _
        have h2 : ∀ x, (k + 1#64) + x = (k + x) + 0x1#64 := fun x => by
          rw [BitVec.add_assoc, BitVec.add_comm 1#64 x, ← BitVec.add_assoc]
        have h3 : ∀ x, ((k + 1#64) + 1#64) + x = (k + x) + 0x2#64 := fun x => by
          have h11 : (k + 1#64) + 1#64 = k + 0x2#64 := by rw [BitVec.add_assoc]; rfl
          rw [h11, BitVec.add_assoc, BitVec.add_comm 0x2#64 x, ← BitVec.add_assoc]
        have h4 : ∀ x, (((k + 1#64) + 1#64) + 1#64) + x = (k + x) + 0x3#64 := fun x => by
          have h111 : ((k + 1#64) + 1#64) + 1#64 = k + 0x3#64 := by
            rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
          rw [h111, BitVec.add_assoc, BitVec.add_comm 0x3#64 x, ← BitVec.add_assoc]
        dsimp only []
        rw [h4, h3, h2, h1]
      have heq := hrounds
        (Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 ^^^
          (Arm64.word32OfBytesLE (AtomSep.Pure.readSlice bs 8 4) 0).zeroExtend 64)
        ((((AtomSep.Pure.readSlice bs 14 1).headD 0#8).zeroExtend 32).zeroExtend 64)
      dsimp only [] at heq
      rw [heq]
    · -- Invalid zone -> early exit 0
      exact oz_blk2_eval symAddr [(base, bs)] 13
  · -- Invalid subsec -> early exit 0
    exact oz_blk2_eval symAddr [(base, bs)] 14

/-- Shared `AbiSpec` over `ptsTo rb.x0 dq bs` satisfied by BOTH Clang `-O3` (unrolled DAG) and
    Clang `-Oz` (rolled 4-iteration loop) binaries of `widget_score`. -/
@[expose] def widgetScoreSpec (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜bs.length = 16 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsTo rb.x0 dq bs
  post := fun rb rb' => ⌜rb'.x0 = widgetScoreModel bs⌝ ∗ ptsTo rb.x0 dq bs

/-- Clang `-O3` unrolled-DAG `widget_score` satisfies `widgetScoreSpec`. -/
theorem widget_score_o3_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded widget_score_o3Atom pl) :
    AbiCallOk onExit (pl.atomAddr widget_score_o3Atom.id) ctx (widgetScoreSpec dq bs) :=
  abiCallOk_of_pure_spec_conseq
    (Nat.le_refl 0)
    (fun _ => by dsimp only [widgetScoreSpec, regionsOwn]; sep_perm)
    (fun _ _ => by dsimp only [widgetScoreSpec, regionsOwn]; sep_perm)
    (liftFnAtom_extractPure_sound
      widget_score_o3Atom widget_score_o3MachCFG widget_score_o3Hints
      widget_score_o3IR { fn := widget_score_o3IR, maxFuel := 9 } 1
      (fun rb => bs.length = 16 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64)
      (fun rb => [(rb.x0, dq, bs)])
      (fun _ => widgetScoreModel bs)
      hctx widget_score_o3_decompiled widget_score_o3_all64 rfl rfl rfl
      widget_score_o3_extractPure {}
      (fun rb hpre =>
        widget_score_o3Pure_eq_some
          (symAddrOfSigs pl widget_score_o3MachCFG.symSigs) [(rb.x0, bs)] rb.x0
          (widgetScore_o3Pure_eq_model
            (symAddrOfSigs pl widget_score_o3MachCFG.symSigs) rb.x0 bs hpre.1)))

/-- Clang `-Oz` rolled-loop `widget_score` satisfies the EXACT SAME `widgetScoreSpec`, transferred
    purely via `widgetScore_oz_eq_o3`. -/
theorem widget_score_oz_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] (dq : Dfrac) (bs : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded widget_score_ozAtom pl) :
    AbiCallOk onExit (pl.atomAddr widget_score_ozAtom.id) ctx (widgetScoreSpec dq bs) :=
  abiCallOk_of_pure_spec_conseq
    (Nat.le_refl 0)
    (fun _ => by dsimp only [widgetScoreSpec, regionsOwn]; sep_perm)
    (fun _ _ => by dsimp only [widgetScoreSpec, regionsOwn]; sep_perm)
    (liftFnAtom_pure_sound
      widget_score_ozAtom widget_score_ozMachCFG widget_score_ozHints widget_score_ozIR 1
      (fun rb => bs.length = 16 ∧ rb.x0.toNat + 16 ≤ 2 ^ 64)
      (fun rb => [(rb.x0, dq, bs)])
      (fun _ => widgetScoreModel bs)
      (fun _ => 16)
      hctx widget_score_oz_decompiled widget_score_oz_all64 rfl rfl rfl {}
      (fun rb hpre => by
        have heq := widgetScore_oz_eq_o3
          (symAddrOfSigs pl widget_score_ozMachCFG.symSigs) rb.x0 bs hpre.1 hpre.2
        rw [widgetScore_o3Pure_eq_model
              (symAddrOfSigs pl widget_score_ozMachCFG.symSigs) rb.x0 bs hpre.1] at heq
        exact heq))


/-! ## Strict Axiom Pinning -/

/-- info: 'VDec.Testing.CrossOpt.widget_score_o3_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_score_o3_abi_ok

/-- info: 'VDec.Testing.CrossOpt.widget_score_oz_abi_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms widget_score_oz_abi_ok

end VDec.Testing.CrossOpt
