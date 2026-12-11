/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.CmdPure
public import VerifiedLibraries.FrcCli.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Iface
import VerifiedLibraries.FrcCli.Proofs.RuntimeDeps
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# Command Buffer & Response Emitters (`VerifiedLibraries.FrcCli.Proofs.CmdBuf`)

Verifies the 10 command-buffer and single-call framed response-emitter functions in
`Implementation/frc_cmd_helpers.c`:
1. `frc_cmd_buf_putAtom` (`@[fn_spec "frc_cmd_buf_put"]`)
2. `frc_cmd_buf_frameAtom` (`@[fn_spec "frc_cmd_buf_frame"]`)
3. `frc_cmd_resp_emptyAtom` (`@[fn_spec "frc_cmd_resp_empty"]`)
4. `frc_cmd_resp_bytesAtom` (`@[fn_spec "frc_cmd_resp_bytes"]`)
5. `frc_cmd_resp_u8Atom` (`@[fn_spec "frc_cmd_resp_u8"]`)
6. `frc_cmd_resp_boolAtom` (`@[fn_spec "frc_cmd_resp_bool"]`)
7. `frc_cmd_resp_u32leAtom` (`@[fn_spec "frc_cmd_resp_u32le"]`)
8. `frc_cmd_resp_i32leAtom` (`@[fn_spec "frc_cmd_resp_i32le"]`)
9. `frc_cmd_resp_opt_u32leAtom` (`@[fn_spec "frc_cmd_resp_opt_u32le"]`)
10. `frc_cmd_resp_opt_cstrAtom` (`@[fn_spec "frc_cmd_resp_opt_cstr"]`)

Also exports `FrcBufOwn`, `FrcBufBacking`, conversion lemmas (`frcBufOwn_init`, `frcBufOwn_elim`,
`frcBufBacking_to_successPost`, `frcBufOwn_to_successPost`, `frcBufBacking_to_free_pre`),
`FrcCmdBufPlacement`, and `FrcCmdBufCtx`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-! ## 1. Pure Doubling Capacity & Heap-Budget Accounting -/

/-- Pure doubling loop matching `frc_cmd_buf_put+0x50..0x5c`. -/
@[expose] public def doubleCapLoop (ncap need : Nat) : Nat → Nat
  | 0 => ncap
  | fuel + 1 =>
    if need ≤ ncap then ncap
    else doubleCapLoop (2 * ncap) need fuel

/-- Target buffer capacity chosen by `frc_cmd_buf_put` when appending to total length `need`. -/
@[expose] public def nextBufCap (cap need : Nat) : Nat :=
  if need ≤ cap then cap
  else doubleCapLoop (if cap = 0 then 64 else cap) need 64

/-- Physical-memory headroom required prior to one `frc_cmd_buf_put` append (`0` if no growth). -/
@[expose] public def bufPutPhysNeed (cap need : Nat) : Nat :=
  if need ≤ cap then 0 else Mallocng.Pure.reallocPhysCost (nextBufCap cap need)

/-- Physical-memory balance after one `frc_cmd_buf_put` append (`physAvail` unchanged if no growth;
    otherwise `physAvail - reallocPhysCost newCap + freePhysRefund cap`). -/
@[expose] public def bufPutPhysAfter (physAvail cap need : Nat) : Nat :=
  if need ≤ cap then physAvail
  else physAvail - Mallocng.Pure.reallocPhysCost (nextBufCap cap need) +
    Mallocng.Pure.freePhysRefund cap

/-- `vaSlots` consumed by one `frc_cmd_buf_put` append (`0` if no growth). -/
@[expose] public def bufPutSlotsNeed (cap need : Nat) : Nat :=
  if need ≤ cap then 0 else Mallocng.Pure.reallocSlotsCost (nextBufCap cap need)

/-- Resulting capacity after two sequential `frc_cmd_buf_put` appends of lengths `k1` and `k2`. -/
@[expose] public def bufPut2NewCap (cap len k1 k2 : Nat) : Nat :=
  nextBufCap (nextBufCap cap (len + k1)) (len + k1 + k2)

/-- Physical-memory balance after two sequential `frc_cmd_buf_put` appends of lengths `k1` and `k2`. -/
@[expose] public def bufPut2PhysAfter (physAvail cap len k1 k2 : Nat) : Nat :=
  bufPutPhysAfter (bufPutPhysAfter physAvail cap (len + k1))
    (nextBufCap cap (len + k1)) (len + k1 + k2)

/-- Total `vaSlots` consumed by two sequential `frc_cmd_buf_put` appends of lengths `k1` and `k2`. -/
@[expose] public def bufPut2SlotsNeed (cap len k1 k2 : Nat) : Nat :=
  bufPutSlotsNeed cap (len + k1) + bufPutSlotsNeed (nextBufCap cap (len + k1)) (len + k1 + k2)

/-- Sufficient heap budget for two sequential `frc_cmd_buf_put` appends of lengths `k1` and `k2`. -/
@[expose] public def bufPut2BudgetOk (physAvail slotsAvail cap len k1 k2 : Nat) : Prop :=
  bufPutPhysNeed cap (len + k1) ≤ physAvail ∧
  bufPutPhysNeed (nextBufCap cap (len + k1)) (len + k1 + k2) ≤
    bufPutPhysAfter physAvail cap (len + k1) ∧
  bufPut2SlotsNeed cap len k1 k2 ≤ slotsAvail

public theorem doubleCapLoop_of_le {ncap need fuel : Nat} (hle : need ≤ ncap) :
    doubleCapLoop ncap need fuel = ncap := by
  cases fuel with
  | zero => rfl
  | succ f => simp [doubleCapLoop, hle]

public theorem le_doubleCapLoop {ncap need fuel : Nat} (hreach : need ≤ ncap * 2 ^ fuel) :
    need ≤ doubleCapLoop ncap need fuel := by
  induction fuel generalizing ncap with
  | zero => simpa [doubleCapLoop] using hreach
  | succ f ih =>
    unfold doubleCapLoop
    split
    · assumption
    · apply ih
      have hmul : (2 * ncap) * 2 ^ f = ncap * 2 ^ (f + 1) := by
        rw [Nat.pow_succ]
        have := Nat.mul_assoc ncap (2 ^ f) 2
        have := Nat.mul_comm (2 ^ f) 2
        have := Nat.mul_assoc 2 ncap (2 ^ f)
        have := Nat.mul_comm 2 ncap
        omega
      omega

public theorem doubleCapLoop_ge_init {ncap need fuel : Nat} :
    ncap ≤ doubleCapLoop ncap need fuel := by
  induction fuel generalizing ncap with
  | zero => exact Nat.le_refl _
  | succ f ih =>
    unfold doubleCapLoop
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (by omega) ih

public theorem doubleCapLoop_le_max {ncap need fuel : Nat} :
    doubleCapLoop ncap need fuel ≤ max ncap (2 * need) := by
  induction fuel generalizing ncap with
  | zero =>
    unfold doubleCapLoop
    exact Nat.le_max_left _ _
  | succ f ih =>
    unfold doubleCapLoop
    split
    · exact Nat.le_max_left _ _
    · rename_i hlt
      have h2 : 2 * ncap ≤ 2 * need := by omega
      have hih := ih (ncap := 2 * ncap)
      omega

public theorem nextBufCap_of_le {cap need : Nat} (hle : need ≤ cap) :
    nextBufCap cap need = cap := by
  simp [nextBufCap, hle]

public theorem cap_le_nextBufCap (cap need : Nat) : cap ≤ nextBufCap cap need := by
  unfold nextBufCap
  split
  · exact Nat.le_refl _
  · split
    · omega
    · exact doubleCapLoop_ge_init

public theorem le_nextBufCap {cap need : Nat} (hneed : need ≤ 2 ^ 64) :
    need ≤ nextBufCap cap need := by
  unfold nextBufCap
  split
  · assumption
  · apply le_doubleCapLoop
    have hinit : 1 ≤ (if cap = 0 then 64 else cap) := by split <;> omega
    have hmul : 2 ^ 64 ≤ (if cap = 0 then 64 else cap) * 2 ^ 64 :=
      Nat.le_mul_of_pos_left _ hinit
    omega

public theorem nextBufCap_pos_of_gt {cap need : Nat} (hgt : cap < need) :
    1 ≤ nextBufCap cap need := by
  unfold nextBufCap
  have hnot : ¬ need ≤ cap := by omega
  simp only [hnot, ↓reduceIte]
  have hinit : 1 ≤ (if cap = 0 then 64 else cap) := by split <;> omega
  exact Nat.le_trans hinit doubleCapLoop_ge_init

public theorem nextBufCap_le_max_of_gt {cap need maxOut : Nat}
    (hgt : cap < need) (hneed : need ≤ maxOut) :
    nextBufCap cap need ≤ max 64 (2 * maxOut) := by
  unfold nextBufCap
  have hnot : ¬ need ≤ cap := by omega
  simp only [hnot, ↓reduceIte]
  by_cases hc0 : cap = 0
  · simp only [hc0, ↓reduceIte]
    have hle := doubleCapLoop_le_max (ncap := 64) (need := need) (fuel := 64)
    omega
  · simp only [hc0, ↓reduceIte]
    have hle := doubleCapLoop_le_max (ncap := cap) (need := need) (fuel := 64)
    omega

public theorem nextBufCap_le_max_malloc_req {cap need maxOut : Nat}
    (hgt : cap < need) (hneed : need ≤ maxOut)
    (hmax : maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2) :
    nextBufCap cap need ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
  have hle := nextBufCap_le_max_of_gt hgt hneed
  unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax ⊢
  omega

public theorem bufPutPhysNeed_of_le {cap need : Nat} (hle : need ≤ cap) :
    bufPutPhysNeed cap need = 0 := by simp [bufPutPhysNeed, hle]

public theorem bufPutPhysAfter_of_le {physAvail cap need : Nat} (hle : need ≤ cap) :
    bufPutPhysAfter physAvail cap need = physAvail := by simp [bufPutPhysAfter, hle]

public theorem bufPutSlotsNeed_of_le {cap need : Nat} (hle : need ≤ cap) :
    bufPutSlotsNeed cap need = 0 := by simp [bufPutSlotsNeed, hle]

public theorem bufPut2BudgetOk_of_two_reallocs {physAvail slotsAvail cap len k1 k2 maxOut : Nat}
    (hsum : len + k1 + k2 ≤ maxOut)
    (hphys : 2 * (1081344 + Arm64.Process.pageAlignUp (max 64 (2 * maxOut) + 20) + 16384) ≤ physAvail)
    (hslots : 72 ≤ slotsAvail) :
    bufPut2BudgetOk physAvail slotsAvail cap len k1 k2 := by
  have hcost_le : ∀ req, req ≤ max 64 (2 * maxOut) →
      Mallocng.Pure.reallocPhysCost req ≤
        1081344 + Arm64.Process.pageAlignUp (max 64 (2 * maxOut) + 20) + 16384 := by
    intro req hreq
    unfold Mallocng.Pure.reallocPhysCost Mallocng.Pure.mallocPhysCost
    split
    · have hmin : Nat.min 1081344 (131072 + 48 * req) ≤ 1081344 := Nat.min_le_left _ _
      omega
    · have hpa : Arm64.Process.pageAlignUp (req + 20) ≤
          Arm64.Process.pageAlignUp (max 64 (2 * maxOut) + 20) := by
        unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
        have hle_num : req + 20 + (4096 - 1) ≤ max 64 (2 * maxOut) + 20 + (4096 - 1) :=
          Nat.add_le_add_right (Nat.add_le_add_right hreq 20) (4096 - 1)
        exact Nat.mul_le_mul_right 4096 (Nat.div_le_div_right (c := 4096) hle_num)
      exact Nat.add_le_add_right (Nat.le_trans hpa (Nat.le_add_left _ _)) 16384
  have hslot_le : ∀ req, Mallocng.Pure.reallocSlotsCost req ≤ 36 := by
    intro req
    unfold Mallocng.Pure.reallocSlotsCost Mallocng.Pure.mallocSlotsCost
    split <;> decide
  have hc1 : bufPutPhysNeed cap (len + k1) ≤
      1081344 + Arm64.Process.pageAlignUp (max 64 (2 * maxOut) + 20) + 16384 := by
    unfold bufPutPhysNeed
    split
    · omega
    · rename_i hgt
      exact hcost_le _ (nextBufCap_le_max_of_gt (by omega) (by omega))
  have hc2 : bufPutPhysNeed (nextBufCap cap (len + k1)) (len + k1 + k2) ≤
      1081344 + Arm64.Process.pageAlignUp (max 64 (2 * maxOut) + 20) + 16384 := by
    unfold bufPutPhysNeed
    split
    · omega
    · rename_i hgt
      exact hcost_le _ (nextBufCap_le_max_of_gt (by omega) hsum)
  have hs1 : bufPutSlotsNeed cap (len + k1) ≤ 36 := by
    unfold bufPutSlotsNeed
    by_cases h : len + k1 ≤ cap
    · simp [h]
    · simp only [h, ↓reduceIte]; exact hslot_le _
  have hs2 : bufPutSlotsNeed (nextBufCap cap (len + k1)) (len + k1 + k2) ≤ 36 := by
    unfold bufPutSlotsNeed
    by_cases h : len + k1 + k2 ≤ nextBufCap cap (len + k1)
    · simp [h]
    · simp only [h, ↓reduceIte]; exact hslot_le _
  refine ⟨by omega, ?_, by unfold bufPut2SlotsNeed; omega⟩
  unfold bufPutPhysAfter
  by_cases h1 : len + k1 ≤ cap
  · simp only [h1, ↓reduceIte]
    omega
  · simp only [h1, ↓reduceIte]
    rw [bufPutPhysNeed, ite_eq_right (by exact h1)] at hc1
    omega

/-! ## 2. `FrcBufOwn`, `FrcBufBacking`, & Conversion Lemmas -/

/-- Backing heap allocation for a `struct frc_buf` (`dataPtr = 0` when `cap = 0`, or a live
    `mallocng` block `(dataPtr, cap)` with initialized prefix `bs`). -/
@[expose] public def FrcBufBacking {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dataPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) :
    SepProp :=
  (⌜cap = 0 ∧ bs = [] ∧ dataPtr = 0#64⌝) ∨ₛ
  (⌜0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
      cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
    m.Block dataPtr cap ∗
    ptsTo dataPtr .full bs ∗
    ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))

/-- Spatial ownership of `struct frc_buf { unsigned char *data; size_t len; size_t cap; }`
    (24 bytes, 8-byte aligned) at `bPtr`, holding `bs` inside capacity `cap`. -/
@[expose] public def FrcBufOwn {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat) : SepProp :=
  ⌜bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
  ((⌜cap = 0 ∧ bs = []⌝ ∗
      ptsToU64 bPtr .full 0#64 ∗
      ptsToU64 (bPtr + 8#64) .full 0#64 ∗
      ptsToU64 (bPtr + 16#64) .full 0#64) ∨ₛ
    (∃ₛ dataPtr : BitVec 64,
      ⌜cap > 0 ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
        cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 bPtr .full dataPtr ∗
      ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      m.Block dataPtr cap ∗
      ptsTo dataPtr .full bs ∗
      ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)))

/-- Initialize an empty `FrcBufOwn m bPtr [] 0` from `{NULL, 0, 0}` struct fields. -/
public theorem frcBufOwn_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bPtr : BitVec 64}
    (hal : bPtr.toNat % 8 = 0) (hbnd : bPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 bPtr .full 0#64 ∗
      ptsToU64 (bPtr + 8#64) .full 0#64 ∗
      ptsToU64 (bPtr + 16#64) .full 0#64) ⊢
    FrcBufOwn m bPtr [] 0 := by
  unfold FrcBufOwn
  refine pure_sepConj_intro_left ⟨hal, hbnd, Nat.le_refl 0⟩ ?_
  refine Entails.trans ?_ (sepOr_intro_left _ _)
  exact pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl

/-- Unpack `FrcBufOwn` into uniform struct fields `(dataPtr, len, cap)` plus `FrcBufBacking`. -/
public theorem frcBufOwn_elim {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    FrcBufOwn m bPtr bs cap ⊢
      ∃ₛ dataPtr : BitVec 64,
        ⌜bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧
          cap ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        ptsToU64 bPtr .full dataPtr ∗
        ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        FrcBufBacking m dataPtr bs cap := by
  unfold FrcBufOwn FrcBufBacking
  refine pure_sepConj_elim_left fun ⟨hal, hbnd, hle⟩ => ?_
  refine sepOr_elim ?_ ?_
  · refine pure_sepConj_elim_left fun ⟨hcap0, hbs0⟩ => ?_
    subst hcap0 hbs0
    refine Entails.trans ?_ (sepExists_intro _ 0#64)
    refine pure_sepConj_intro_left ⟨hal, hbnd, hle, Nat.zero_le _⟩ ?_
    have h0 : BitVec.ofNat 64 ([] : List (BitVec 8)).length = 0#64 := rfl
    have hc0 : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h0, hc0]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_assoc, sepConj_assoc]
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    exact Entails.trans (pure_intro ⟨rfl, rfl, rfl⟩) (sepOr_intro_left _ _)
  · refine sepExists_elim fun dataPtr => ?_
    refine pure_sepConj_elim_left fun ⟨hpos, hnz, hdal, hcap_max, hdbnd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    refine pure_sepConj_intro_left ⟨hal, hbnd, hle, hcap_max⟩ ?_
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    exact pure_sepConj_intro_left ⟨hpos, hnz, hdal, hcap_max, hdbnd⟩ Entails.rfl

private theorem sepOr_sepConj_elim {P Q R S : SepProp}
    (h1 : (P ∗ R) ⊢ S) (h2 : (Q ∗ R) ⊢ S) : ((P ∨ₛ Q) ∗ R) ⊢ S :=
  sepImp_elim (sepOr_elim (sepImp_intro h1) (sepImp_intro h2))

/-- Repack uniform struct fields `(dataPtr, len, cap)` plus `FrcBufBacking` into `FrcBufOwn`. -/
public theorem frcBufOwn_intro {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bPtr dataPtr : BitVec 64}
    {bs : List (BitVec 8)} {cap : Nat}
    (hal : bPtr.toNat % 8 = 0) (hbnd : bPtr.toNat + 24 ≤ 2 ^ 64) (hle : bs.length ≤ cap) :
    (ptsToU64 bPtr .full dataPtr ∗
      ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
      ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
      FrcBufBacking m dataPtr bs cap) ⊢
    FrcBufOwn m bPtr bs cap := by
  unfold FrcBufOwn FrcBufBacking
  refine pure_sepConj_intro_left ⟨hal, hbnd, hle⟩ ?_
  have hcomm :
      (ptsToU64 bPtr .full dataPtr ∗
        ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        ((⌜cap = 0 ∧ bs = [] ∧ dataPtr = 0#64⌝) ∨ₛ
          (⌜0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
              cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            m.Block dataPtr cap ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)))) ⊢
      (((⌜cap = 0 ∧ bs = [] ∧ dataPtr = 0#64⌝) ∨ₛ
          (⌜0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
              cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            m.Block dataPtr cap ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))) ∗
        (ptsToU64 bPtr .full dataPtr ∗
          ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap))) := by sep_perm
  refine Entails.trans hcomm (sepOr_sepConj_elim ?_ ?_)
  · refine pure_sepConj_elim_left fun ⟨hcap0, hbs0, hdp0⟩ => ?_
    subst hcap0 hbs0 hdp0
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_perm)
  · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun ⟨hpos, hnz, hdal, hcap_max, hdbnd⟩ => ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    exact pure_sepConj_intro_left ⟨hpos, hnz, hdal, hcap_max, hdbnd⟩ (by sep_perm)

/-- Convert `FrcBufBacking` plus output pointer/length slots (`*out = dataPtr`, `*out_len = len`)
    directly into `FrcCodecSuccessPost` (used at the end of `frc_cmd_dispatch`). -/
public theorem frcBufBacking_to_successPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {dataPtr outSlot outLenSlot : BitVec 64}
    {bs : List (BitVec 8)} {cap maxOut : Nat}
    {acceptPred : List (BitVec 8) → Prop}
    (hle_cap : bs.length ≤ cap)
    (hle : bs.length ≤ maxOut) (hmax : maxOut < 2 ^ 63) (hacc : acceptPred bs) :
    (ptsToU64 outSlot .full dataPtr ∗
      ptsToU64 outLenSlot .full (BitVec.ofNat 64 bs.length) ∗
      FrcBufBacking m dataPtr bs cap) ⊢
    FrcCodecSuccessPost m maxOut outSlot outLenSlot acceptPred := by
  unfold FrcBufBacking FrcCodecSuccessPost
  have hcomm :
      (ptsToU64 outSlot .full dataPtr ∗
        ptsToU64 outLenSlot .full (BitVec.ofNat 64 bs.length) ∗
        ((⌜cap = 0 ∧ bs = [] ∧ dataPtr = 0#64⌝) ∨ₛ
          (⌜0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
              cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            m.Block dataPtr cap ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)))) ⊢
      (((⌜cap = 0 ∧ bs = [] ∧ dataPtr = 0#64⌝) ∨ₛ
          (⌜0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
              cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
            m.Block dataPtr cap ∗
            ptsTo dataPtr .full bs ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length))) ∗
        (ptsToU64 outSlot .full dataPtr ∗
          ptsToU64 outLenSlot .full (BitVec.ofNat 64 bs.length))) := by sep_perm
  refine Entails.trans hcomm (sepOr_sepConj_elim ?_ ?_)
  · refine pure_sepConj_elim_left fun ⟨hcap0, hbs0, hdp0⟩ => ?_
    subst hcap0 hbs0 hdp0
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left hacc (by sep_perm)
  · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
    refine pure_sepConj_elim_left fun ⟨_, hnz, _, _, hdbnd⟩ => ?_
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ dataPtr)
    refine Entails.trans ?_ (sepExists_intro _ bs)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact pure_sepConj_intro_left ⟨hnz, hle, hmax, hle_cap, hdbnd, hacc⟩ (by sep_perm)

/-- Convert `FrcBufOwn m bPtr bs cap` directly into `FrcCodecSuccessPost` at `(bPtr, bPtr + 8)`
    plus the remaining `cap` slot at `bPtr + 16`. -/
public theorem frcBufOwn_to_successPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bPtr : BitVec 64}
    {bs : List (BitVec 8)} {cap maxOut : Nat}
    {acceptPred : List (BitVec 8) → Prop}
    (hle : bs.length ≤ maxOut) (hmax : maxOut < 2 ^ 63) (hacc : acceptPred bs) :
    FrcBufOwn m bPtr bs cap ⊢
      FrcCodecSuccessPost m maxOut bPtr (bPtr + 8#64) acceptPred ∗
      ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) := by
  refine Entails.trans (frcBufOwn_elim m) ?_
  refine sepExists_elim fun dataPtr => ?_
  refine pure_sepConj_elim_left fun ⟨_, _, hle_cap, _⟩ => ?_
  have hre :
      (ptsToU64 bPtr .full dataPtr ∗
        ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        FrcBufBacking m dataPtr bs cap) ⊢
      ((ptsToU64 bPtr .full dataPtr ∗
          ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          FrcBufBacking m dataPtr bs cap) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap)) := by sep_perm
  refine Entails.trans hre ?_
  exact sepConj_mono_left _ (frcBufBacking_to_successPost m hle_cap hle hmax hacc)

/-- Reclaim `FrcBufBacking m dataPtr bs cap` into the exact disjunction expected by
    `freeBudgetSpec` (used on error/rejection paths of `frc_cmd_dispatch`). -/
public theorem frcBufBacking_to_free_pre {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {dataPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat}
    (hle : bs.length ≤ cap) :
    FrcBufBacking m dataPtr bs cap ⊢
      |==> ((⌜dataPtr = 0#64 ∧ Mallocng.Pure.freePhysRefund cap = 0⌝) ∨ₛ
        (∃ₛ req : Nat,
          ⌜dataPtr ≠ 0#64 ∧ Mallocng.Pure.freePhysRefund cap = Mallocng.Pure.freePhysRefund req⌝ ∗
          ptsToUninit dataPtr req ∗ m.Block dataPtr req)) := by
  unfold FrcBufBacking
  refine sepOr_elim ?_ ?_
  · refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine pure_sepConj_elim_left fun ⟨hcap0, _, hdp0⟩ => ?_
    subst hcap0 hdp0
    have href0 : Mallocng.Pure.freePhysRefund 0 = 0 := by decide
    exact Entails.trans (Entails.trans (pure_intro ⟨rfl, href0⟩) (sepOr_intro_left _ _))
      (bupd_intro _)
  · refine pure_sepConj_elim_left fun ⟨_, hnz, _, hcap_max, _⟩ => ?_
    have hcap64 : cap ≤ 2 ^ 64 := by
      unfold Mallocng.Pure.MAX_MALLOC_REQ at hcap_max; omega
    have hre :
        (m.Block dataPtr cap ∗ ptsTo dataPtr .full bs ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
        (ptsTo dataPtr .full bs ∗
          ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
          m.Block dataPtr cap) := by sep_perm
    refine Entails.trans hre ?_
    refine Entails.trans (m.reclaim_vec_prefix hle hcap64) (bupd_mono ?_)
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    refine Entails.trans ?_ (sepExists_intro _ cap)
    exact pure_sepConj_intro_left ⟨hnz, rfl⟩ Entails.rfl

/-! ## 3. Placement Side Conditions, Persistent Contexts, & `AbiSpec`s -/

/-- Minimal symbol and veneer side conditions for `frc_cmd_buf_putAtom`. -/
public structure FrcCmdBufPutPlacement (pl : LinkPlacement) : Prop where
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ven_buf_put_realloc : pl.veneerAt frc_cmd_buf_putAtom.id 0x74 = none := by decide
  ven_buf_put_memcpy : pl.veneerAt frc_cmd_buf_putAtom.id 0xac = none := by decide

/-- Minimal symbol and veneer side conditions for `frc_cmd_buf_frameAtom` and `frc_cmd_buf_putAtom`. -/
public structure FrcCmdBufFramePlacement (pl : LinkPlacement) : Prop extends
    FrcCmdBufPutPlacement pl where
  sym_buf_put : pl.symAddr "frc_cmd_buf_put" = pl.atomAddr frc_cmd_buf_putAtom.id := by decide
  ven_buf_frame_put1 : pl.veneerAt frc_cmd_buf_frameAtom.id 0x60 = none := by decide
  ven_buf_frame_put2 : pl.veneerAt frc_cmd_buf_frameAtom.id 0x80 = none := by decide

/-- Combined symbol and veneer side conditions for all 10 `frc_cmd_buf_*` / `frc_cmd_resp_*`
    atoms. Every field defaults to `by decide`. -/
public structure FrcCmdBufPlacement (pl : LinkPlacement) : Prop extends
    FrcCmdBufFramePlacement pl where
  sym_buf_frame :
    pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide
  sym_resp_empty :
    pl.symAddr "frc_cmd_resp_empty" = pl.atomAddr frc_cmd_resp_emptyAtom.id := by decide
  sym_resp_bytes :
    pl.symAddr "frc_cmd_resp_bytes" = pl.atomAddr frc_cmd_resp_bytesAtom.id := by decide
  sym_resp_u8 :
    pl.symAddr "frc_cmd_resp_u8" = pl.atomAddr frc_cmd_resp_u8Atom.id := by decide
  sym_resp_bool :
    pl.symAddr "frc_cmd_resp_bool" = pl.atomAddr frc_cmd_resp_boolAtom.id := by decide
  sym_resp_u32le :
    pl.symAddr "frc_cmd_resp_u32le" = pl.atomAddr frc_cmd_resp_u32leAtom.id := by decide
  sym_resp_i32le :
    pl.symAddr "frc_cmd_resp_i32le" = pl.atomAddr frc_cmd_resp_i32leAtom.id := by decide
  sym_resp_opt_u32le :
    pl.symAddr "frc_cmd_resp_opt_u32le" = pl.atomAddr frc_cmd_resp_opt_u32leAtom.id := by decide
  sym_resp_opt_cstr :
    pl.symAddr "frc_cmd_resp_opt_cstr" = pl.atomAddr frc_cmd_resp_opt_cstrAtom.id := by decide
  ven_resp_empty : pl.veneerAt frc_cmd_resp_emptyAtom.id 0xc = none := by decide
  ven_resp_bytes : pl.veneerAt frc_cmd_resp_bytesAtom.id 0x0 = none := by decide
  ven_resp_u8 : pl.veneerAt frc_cmd_resp_u8Atom.id 0x1c = none := by decide
  ven_resp_bool : pl.veneerAt frc_cmd_resp_boolAtom.id 0x24 = none := by decide
  ven_resp_u32le : pl.veneerAt frc_cmd_resp_u32leAtom.id 0x1c = none := by decide
  ven_resp_i32le : pl.veneerAt frc_cmd_resp_i32leAtom.id 0x1c = none := by decide
  ven_resp_opt_u32le : pl.veneerAt frc_cmd_resp_opt_u32leAtom.id 0x4c = none := by decide
  ven_resp_opt_cstr_put1 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0x9c = none := by decide
  ven_resp_opt_cstr_put2 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xb4 = none := by decide
  ven_resp_opt_cstr_frame : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xcc = none := by decide

/-- Minimal persistent code context for `frc_cmd_buf_putAtom`. -/
@[expose] public def FrcCmdBufPutCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_cmd_buf_putAtom pl ∗
  CodeAtomLoaded memcpyAtom pl

public instance instSepPersistentFrcCmdBufPutCtx (pl : LinkPlacement) :
    SepPersistent (FrcCmdBufPutCtx pl) := by
  unfold FrcCmdBufPutCtx; infer_instance

/-- Minimal persistent code context for `frc_cmd_buf_frameAtom`. -/
@[expose] public def FrcCmdBufFrameCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_cmd_buf_frameAtom pl ∗
  FrcCmdBufPutCtx pl

public instance instSepPersistentFrcCmdBufFrameCtx (pl : LinkPlacement) :
    SepPersistent (FrcCmdBufFrameCtx pl) := by
  unfold FrcCmdBufFrameCtx; infer_instance

/-- Full persistent loaded-code context for `memcpy` plus all 10 buffer & response-emitter atoms. -/
@[expose] public def FrcCmdBufCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded frc_cmd_buf_putAtom pl ∗
  CodeAtomLoaded frc_cmd_buf_frameAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_emptyAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_bytesAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_u8Atom pl ∗
  CodeAtomLoaded frc_cmd_resp_boolAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_u32leAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_i32leAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_opt_u32leAtom pl ∗
  CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl

public instance instSepPersistentFrcCmdBufCtx (pl : LinkPlacement) :
    SepPersistent (FrcCmdBufCtx pl) := by
  unfold FrcCmdBufCtx; infer_instance

/-- Stack headroom required by `frc_cmd_buf_put` (`48 + m.reallocStackNeed`). -/
@[expose] public def frcCmdBufPutStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  48 + m.reallocStackNeed

/-- Stack headroom required by `frc_cmd_buf_frame` (`112 + m.reallocStackNeed`). -/
@[expose] public def frcCmdBufFrameStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  64 + frcCmdBufPutStackNeed m

/-- Stack headroom required by the 32-byte-frame `frc_cmd_resp_*` emitters (`144 + m.reallocStackNeed`). -/
@[expose] public def frcCmdRespStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  32 + frcCmdBufFrameStackNeed m

/-- Stack headroom required by `frc_cmd_resp_opt_cstr` (`192 + m.reallocStackNeed`). -/
@[expose] public def frcCmdRespOptCstrStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  80 + frcCmdBufFrameStackNeed m

/-- AAPCS64 contract for `frc_cmd_buf_put(b, src, k, max)`. Handles both cap-exceeded (`1#64`,
    preserving `FrcBufOwn` and `m.Heap`) and within-cap (`0#64`, appending `src` and growing
    `cap` to `nextBufCap cap (bs.length + src.length)` when needed). When `src = []`, `src`
    pointer `rb.x1` may be `0#64` (never dereferenced). -/
@[expose] public def frcCmdBufPutSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (src : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdBufPutStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x2 = BitVec.ofNat 64 src.length ∧
      rb.x3 = BitVec.ofNat 64 maxOut ∧
      src.length < 2 ^ 64 ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (src ≠ [] → rb.x1.toNat + src.length ≤ 2 ^ 64) ∧
      (bs.length + src.length ≤ maxOut →
        bufPutPhysNeed cap (bs.length + src.length) ≤ physAvail ∧
        bufPutSlotsNeed cap (bs.length + src.length) ≤ slotsAvail)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    ptsTo rb.x1 dq src ∗
    m.Heap physAvail slotsAvail
  post := fun rb rb' =>
    ptsTo rb.x1 dq src ∗
    if bs.length + src.length ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ src) (nextBufCap cap (bs.length + src.length)) ∗
      m.Heap (bufPutPhysAfter physAvail cap (bs.length + src.length))
        (slotsAvail - bufPutSlotsNeed cap (bs.length + src.length))
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdBufPutSpec

/-- AAPCS64 contract for `frc_cmd_buf_frame(b, resp, k, max)` and `frc_cmd_resp_bytes`. Appends
    `CmdPure.frameBytes payload` on success (`payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut`),
    or returns `1#64` preserving `FrcBufOwn` and `m.Heap` when the cap or `u32` limit is exceeded. -/
@[expose] public def frcCmdBufFrameSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (payload : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdBufFrameStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x2 = BitVec.ofNat 64 payload.length ∧
      rb.x3 = BitVec.ofNat 64 maxOut ∧
      payload.length < 2 ^ 64 ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (payload ≠ [] → rb.x1.toNat + payload.length ≤ 2 ^ 64) ∧
      (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 payload.length)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    ptsTo rb.x1 dq payload ∗
    m.Heap physAvail slotsAvail
  post := fun rb rb' =>
    ptsTo rb.x1 dq payload ∗
    if payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.frameBytes payload)
        (bufPut2NewCap cap bs.length 4 payload.length) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 payload.length)
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 payload.length)
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdBufFrameSpec

/-- AAPCS64 contract for `frc_cmd_resp_empty(out, max_out)`. -/
@[expose] public def frcCmdRespEmptySpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdBufFrameStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x1 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 4 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 0)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    m.Heap physAvail slotsAvail
  post := fun _rb rb' =>
    if bs.length + 4 ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.respEmptyBytes) (bufPut2NewCap cap bs.length 4 0) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 0)
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 0)
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespEmptySpec

/-- AAPCS64 contract for `frc_cmd_resp_u8(out, v, max_out)`. -/
@[expose] public def frcCmdRespU8Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 8) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdRespStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x1.truncate 8 = v ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 5 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 1)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    m.Heap physAvail slotsAvail
  post := fun _rb rb' =>
    if bs.length + 5 ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.respU8Bytes v) (bufPut2NewCap cap bs.length 4 1) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 1)
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 1)
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespU8Spec

/-- AAPCS64 contract for `frc_cmd_resp_bool(out, v, max_out)`. -/
@[expose] public def frcCmdRespBoolSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdRespStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x1.truncate 32 = v ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 5 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 1)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    m.Heap physAvail slotsAvail
  post := fun _rb rb' =>
    if bs.length + 5 ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.respBoolBytes (decide (v ≠ 0#32)))
        (bufPut2NewCap cap bs.length 4 1) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 1)
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 1)
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespBoolSpec

/-- AAPCS64 contract for `frc_cmd_resp_u32le(out, v, max_out)` (and `frc_cmd_resp_i32le`, since
    `CmdPure.respI32leBytes v = CmdPure.respU32leBytes v`). -/
@[expose] public def frcCmdRespU32leSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdRespStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x1.truncate 32 = v ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 8 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 4)⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    m.Heap physAvail slotsAvail
  post := fun _rb rb' =>
    if bs.length + 8 ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.respU32leBytes v) (bufPut2NewCap cap bs.length 4 4) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 4)
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 4)
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespU32leSpec

/-- AAPCS64 contract for `frc_cmd_resp_i32le(out, v, max_out)` (`CmdPure.respI32leBytes v`). -/
@[expose] public def frcCmdRespI32leSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat) : AbiSpec :=
  frcCmdRespU32leSpec m bPtr bs cap v maxOut physAvail slotsAvail

/-- Payload byte length for `frc_cmd_resp_opt_u32le` (`1` when `none`, `5` when `some`). -/
@[expose] public def optU32PayloadLen (isSome : BitVec 32) : Nat :=
  if isSome ≠ 0#32 then 5 else 1

/-- AAPCS64 contract for `frc_cmd_resp_opt_u32le(out, is_some, v, max_out)`. -/
@[expose] public def frcCmdRespOptU32leSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (isSome v : BitVec 32) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdRespStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x1.truncate 32 = isSome ∧
      rb.x2.truncate 32 = v ∧
      rb.x3 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 4 + optU32PayloadLen isSome ≤ maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 (optU32PayloadLen isSome))⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    m.Heap physAvail slotsAvail
  post := fun _rb rb' =>
    if bs.length + 4 + optU32PayloadLen isSome ≤ maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr
        (bs ++ CmdPure.respOptU32leBytes (if isSome ≠ 0#32 then some v else none))
        (bufPut2NewCap cap bs.length 4 (optU32PayloadLen isSome)) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length 4 (optU32PayloadLen isSome))
        (slotsAvail - bufPut2SlotsNeed cap bs.length 4 (optU32PayloadLen isSome))
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespOptU32leSpec

/-- First `frc_cmd_buf_put` chunk length in `frc_cmd_resp_opt_cstr` (`4` for `none`, `5` for `some`). -/
@[expose] public def optCstrHdrLen : Option (List (BitVec 8)) → Nat
  | none => 4
  | some _ => 5

/-- Second `frc_cmd_buf_put` chunk length in `frc_cmd_resp_opt_cstr` (`1` for `none`, `cs.length` for `some`). -/
@[expose] public def optCstrBodyLen : Option (List (BitVec 8)) → Nat
  | none => 1
  | some cs => cs.length

/-- Fit predicate for `frc_cmd_resp_opt_cstr`. -/
@[expose] public def optCstrFits (optCs : Option (List (BitVec 8))) (len maxOut : Nat) : Prop :=
  match optCs with
  | none => len + 5 ≤ maxOut
  | some cs => cs.length + 1 < 2 ^ 32 ∧ len + 5 + cs.length ≤ maxOut

public instance instDecidableOptCstrFits (optCs : Option (List (BitVec 8))) (len maxOut : Nat) :
    Decidable (optCstrFits optCs len maxOut) :=
  match optCs with
  | none => inferInstanceAs (Decidable (len + 5 ≤ maxOut))
  | some cs => inferInstanceAs (Decidable (cs.length + 1 < 2 ^ 32 ∧ len + 5 + cs.length ≤ maxOut))

/-- Spatial ownership of the optional NUL-terminated C-string argument to `frc_cmd_resp_opt_cstr`. -/
@[expose] public def optCstrPre (sPtr : BitVec 64) (dq : Dfrac) :
    Option (List (BitVec 8)) → SepProp
  | none => ⌜sPtr = 0#64⌝
  | some cs =>
    ⌜sPtr ≠ 0#64 ∧ 0#8 ∉ cs ∧ sPtr.toNat + cs.length + 1 ≤ 2 ^ 64⌝ ∗
    ptsTo sPtr dq (cs ++ [0#8])

/-- AAPCS64 contract for `frc_cmd_resp_opt_cstr(out, s, max_out)`. -/
@[expose] public def frcCmdRespOptCstrSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (optCs : Option (List (BitVec 8))) (maxOut physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdRespOptCstrStackNeed m
  pre := fun rb =>
    ⌜rb.x0 = bPtr ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (optCstrFits optCs bs.length maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length
          (optCstrHdrLen optCs) (optCstrBodyLen optCs))⌝ ∗
    FrcBufOwn m bPtr bs cap ∗
    optCstrPre rb.x1 dq optCs ∗
    m.Heap physAvail slotsAvail
  post := fun rb rb' =>
    optCstrPre rb.x1 dq optCs ∗
    if optCstrFits optCs bs.length maxOut then
      ⌜rb'.x0 = 0#64⌝ ∗
      FrcBufOwn m bPtr (bs ++ CmdPure.respOptCstrBytes optCs)
        (bufPut2NewCap cap bs.length (optCstrHdrLen optCs) (optCstrBodyLen optCs)) ∗
      m.Heap (bufPut2PhysAfter physAvail cap bs.length (optCstrHdrLen optCs) (optCstrBodyLen optCs))
        (slotsAvail - bufPut2SlotsNeed cap bs.length (optCstrHdrLen optCs) (optCstrBodyLen optCs))
    else
      ⌜rb'.x0 = 1#64⌝ ∗
      FrcBufOwn m bPtr bs cap ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdRespOptCstrSpec

/-! ## 4. Private BitVec / Alignment Helpers -/

private theorem sp_sub_aligned16 {sp : BitVec 64} {n : Nat}
    (hal : sp.toNat % 16 = 0) (hle : n ≤ sp.toNat) (hn16 : n % 16 = 0) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  have hn64 : n < 2 ^ 64 := Nat.lt_of_le_of_lt hle sp.isLt
  have hle_bv : BitVec.ofNat 64 n ≤ sp := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  omega

private theorem leBytes32_eq_u32leBytes (v : BitVec 32) :
    leBytes32 v = CmdPure.u32leBytes v := by
  unfold leBytes32 CmdPure.u32leBytes
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_solve

private theorem ofNat64_add_eq {a b : Nat} :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem add_ofNat64_add_eq (p : BitVec 64) (a b : Nat) :
    (p + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ofNat64_add_eq]

private theorem u32leBytes_ofNat_truncate64 (k : Nat) :
    CmdPure.u32leBytes (BitVec.truncate 32 (BitVec.ofNat 64 k)) =
      CmdPure.u32leBytes (BitVec.ofNat 32 k) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd k (by decide : 2 ^ 32 ∣ 2 ^ 64)]

private theorem bit63_ofNat64_false {n : Nat} (hlt : n < 2 ^ 63) :
    (BitVec.ofNat 64 n).getLsbD 63 = false := by
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  exact Nat.testBit_lt_two_pow hlt

private theorem shl1_ofNat64 {n : Nat} :
    (BitVec.ofNat 64 n <<< (1 : Nat)) = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.pow_one]
  rw [Nat.mul_comm (n % 2 ^ 64) 2, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

/-! ## 5. Proof of `frc_cmd_buf_putAtom` (`@[fn_spec "frc_cmd_buf_put"]`) -/

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private structure BufPutFramePreserved (rb0 rb : MachineRegs) : Prop where
  x23_eq : rb.x23 = rb0.x23
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  d8_eq  : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq  : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem frcBufOwn_elim_bupd {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) {bPtr : BitVec 64} {bs : List (BitVec 8)} {cap : Nat} :
    FrcBufOwn m bPtr bs cap ⊢
      |==> (∃ₛ dataPtr : BitVec 64,
        ⌜bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧
          cap ≤ Mallocng.Pure.MAX_MALLOC_REQ⌝ ∗
        ptsToU64 bPtr .full dataPtr ∗
        ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
        FrcBufBacking m dataPtr bs cap) :=
  Entails.trans (frcBufOwn_elim m) (bupd_intro _)

private theorem buf_put_double_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx R : SepProp) (post : BitVec 64 → SepProp)
    (need : Nat) (hneed63 : need < 2 ^ 63) :
    ∀ (fuel ncap : Nat) (rb : MachineRegs),
      ncap < need →
      need ≤ ncap * 2 ^ fuel →
      rb.x9 = BitVec.ofNat 64 need →
      rb.x19 = BitVec.ofNat 64 ncap →
      (∀ (rb_end : MachineRegs),
        rb_end = { rb with
          x19 := BitVec.ofNat 64 (doubleCapLoop ncap need fuel)
          pstate := subPState (BitVec.ofNat 64 (doubleCapLoop ncap need fuel)) (BitVec.ofNat 64 need) } →
        Reaches onExit (pl.atomAddr frc_cmd_buf_putAtom.id + 0x60#64)
          ((CodeAtomLoaded frc_cmd_buf_putAtom pl ∗ ctx) ∗ regsOwn rb_end ∗ R) post) →
      Reaches onExit (pl.atomAddr frc_cmd_buf_putAtom.id + 0x50#64)
        ((CodeAtomLoaded frc_cmd_buf_putAtom pl ∗ ctx) ∗ regsOwn rb ∗ R) post := by
  intro fuel
  induction fuel with
  | zero =>
    intro ncap _ hlt hreach
    simp at hreach
    omega
  | succ f ih =>
    intro ncap rb hlt hreach hx9 hx19 hcont
    have hncap63 : ncap < 2 ^ 63 := by omega
    have hbit63 : (BitVec.ofNat 64 ncap).getLsbD 63 = false := bit63_ofNat64_false hncap63
    have hloop_eq : doubleCapLoop ncap need (f + 1) = doubleCapLoop (2 * ncap) need f := by
      rw [doubleCapLoop]
      have hnot : ¬ need ≤ ncap := by omega
      simp [hnot]
    sym_branch htbz
    · rw [hx19, hbit63] at htbz
      cases htbz
    · sym_step
      sym_step
      have hubfm :
          (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then rb.x19 <<< 1
           else (rb.x19 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 63 - 1)) <<< 1) =
            BitVec.ofNat 64 (2 * ncap) := by
        change rb.x19 <<< 1 = _
        rw [hx19]; exact shl1_ofNat64
      sym_branch hlo
      · have hlt2 : 2 * ncap < need := by
          rw [hubfm, hx9] at hlo
          have h2n64 : 2 * ncap < 2 ^ 64 := by omega
          have hn64 : need < 2 ^ 64 := by omega
          bv_solve
        have hreach' : need ≤ (2 * ncap) * 2 ^ f := by
          have hmul : (2 * ncap) * 2 ^ f = ncap * 2 ^ (f + 1) := by
            rw [Nat.pow_succ]
            have := Nat.mul_assoc ncap (2 ^ f) 2
            have := Nat.mul_comm (2 ^ f) 2
            have := Nat.mul_assoc 2 ncap (2 ^ f)
            have := Nat.mul_comm 2 ncap
            omega
          omega
        apply with_cur_regs; intro rb_next
        refine Reaches.mono_pre (by sep_perm)
          (ih (2 * ncap) rb_next hlt2 hreach' hx9 hubfm ?_)
        intro rb_end hrb_end
        apply hcont rb_end
        rw [hloop_eq, hrb_end]
      · have hge2 : need ≤ 2 * ncap := by
          rw [hubfm, hx9] at hlo
          have h2n64 : 2 * ncap < 2 ^ 64 := by omega
          have hn64 : need < 2 ^ 64 := by omega
          bv_solve
        have hd_eq : doubleCapLoop (2 * ncap) need f = 2 * ncap := doubleCapLoop_of_le hge2
        apply with_cur_regs; intro rb_end
        refine Reaches.mono_pre (by sep_perm) (hcont rb_end ?_)
        dsimp only [rb_end]
        rw [hloop_eq, hd_eq, hubfm, hx9]

private theorem buf_put_tail_at_0x98 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr dataPtr : BitVec 64) (bs src : List (BitVec 8)) (newCap physAfter slotsAfter : Nat)
    (hpl : FrcCmdBufPutPlacement pl)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 48 ≤ rb0.sp.toNat)
    (hal : bPtr.toNat % 8 = 0) (hbnd : bPtr.toNat + 24 ≤ 2 ^ 64)
    (hsrc_len : src.length < 2 ^ 64)
    (hsrc_bnd : src ≠ [] → rb0.x1.toNat + src.length ≤ 2 ^ 64)
    (hfit : bs.length + src.length ≤ newCap)
    (hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hsp_eq : rb.sp = rb0.sp - 48#64)
    (hx0_eq : rb.x0 = bPtr)
    (hx1_eq : rb.x1 = rb0.x1)
    (hx2_eq : rb.x2 = BitVec.ofNat 64 src.length)
    (hx8_eq : rb.x8 = BitVec.ofNat 64 bs.length)
    (hcs_rest : BufPutFramePreserved rb0 rb) :
    Reaches onExit (pl.atomAddr frc_cmd_buf_putAtom.id + 0x98#64)
      ((FrcCmdBufPutCtx pl ∗ m.Ctx) ∗
        regsOwn rb ∗
        StackBelow (rb0.sp - 48#64) m.reallocStackNeed ∗
        ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsToU64 bPtr .full dataPtr ∗
        ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
        FrcBufBacking m dataPtr bs newCap ∗
        ptsTo rb0.x1 dq src ∗
        m.Heap physAfter slotsAfter)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (48 + m.reallocStackNeed) ∗
        ptsTo rb0.x1 dq src ∗
        ⌜rb'.x0 = 0#64⌝ ∗
        FrcBufOwn m bPtr (bs ++ src) newCap ∗
        m.Heap physAfter slotsAfter) := by
  have hcode : (FrcCmdBufPutCtx pl ∗ m.Ctx) ⊢ CodeAtomLoaded frc_cmd_buf_putAtom pl := by
    unfold FrcCmdBufPutCtx; sep_cancel
  have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  sym_branch hcbz
  · -- k = 0 (`src = []`): skip `memcpy`, jump to `+0xbc`
    rw [hx2_eq] at hcbz
    have hsrc_nil : src = [] := by
      have h0 := beq_iff_eq.mp hcbz
      have hnat := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_len] at hnat
      exact List.eq_nil_of_length_eq_zero hnat
    subst hsrc_nil
    rw [hsp_eq, hx0_eq]
    sym_steps to 0xdc
    have hlen_add : rb.x8 + rb.x2 = BitVec.ofNat 64 (bs ++ []).length := by
      rw [hx8_eq, hx2_eq]; simp
    sym_stack_free
    rw [Nat.add_comm m.reallocStackNeed 48]
    have hx23 := hcs_rest.x23_eq; have hx24 := hcs_rest.x24_eq
    have hx25 := hcs_rest.x25_eq; have hx26 := hcs_rest.x26_eq
    have hx27 := hcs_rest.x27_eq; have hx28 := hcs_rest.x28_eq
    have hd8 := hcs_rest.d8_eq; have hd9 := hcs_rest.d9_eq
    have hd10 := hcs_rest.d10_eq; have hd11 := hcs_rest.d11_eq
    have hd12 := hcs_rest.d12_eq; have hd13 := hcs_rest.d13_eq
    have hd14 := hcs_rest.d14_eq; have hd15 := hcs_rest.d15_eq
    sym_ret
    simp only [List.append_nil] at hlen_add ⊢
    rw [hlen_add]
    have hpack := frcBufOwn_intro m hal hbnd (by simpa using hfit) (dataPtr := dataPtr)
    sep_apply hpack
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · -- k > 0 (`src ≠ []`): `newCap > 0`, split `ptsToUninit`, call `memcpy`, merge `ptsTo`
    rw [hx2_eq] at hcbz
    have hsrc_ne : src ≠ [] := by
      intro hnil; subst hnil; simp at hcbz
    have hsrc_pos : 0 < src.length := List.length_pos_iff.mpr hsrc_ne
    have hnewCap_pos : 0 < newCap := by omega
    have hsrc_bnd' := hsrc_bnd hsrc_ne
    unfold FrcBufBacking
    sym_split_or
    · apply Reaches.assert_pure (φ := newCap = 0 ∧ bs = [] ∧ dataPtr = 0#64) (by sep_cancel)
      rintro ⟨hc0, _, _⟩; omega
    · apply Reaches.assert_pure
        (φ := 0 < newCap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
          newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + newCap ≤ 2 ^ 64)
        (by sep_cancel)
      rintro ⟨_, hdp_nz, hdp_al, _, hdp_bnd⟩
      have hven_memcpy : pl.veneerAt frc_cmd_buf_putAtom.id 0xac = none := hpl.ven_buf_put_memcpy
      have hmemcpy_ok : AbiCallOk onExit (pl.symAddr "memcpy") (FrcCmdBufPutCtx pl ∗ m.Ctx)
          (VerifiedLibraries.MuslRust.memcpyUninitSpec dq src) :=
        AbiCallOk.mono_ctx (by unfold FrcCmdBufPutCtx; sep_cancel)
          (VerifiedLibraries.MuslRust.memcpy_uninit_sym_ok dq src hpl.sym_memcpy)
      have hlen_bv : src.length = rb.x2.toNat := by
        rw [hx2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_len]
      have huninit_split :
          ptsToUninit (dataPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) =
            (ptsToUninit (dataPtr + rb.x8) rb.x2.toNat ∗
              ptsToUninit (dataPtr + BitVec.ofNat 64 (bs.length + src.length))
                (newCap - (bs.length + src.length))) := by
        rw [hx8_eq, ← hlen_bv]
        have hsub : newCap - bs.length = src.length + (newCap - (bs.length + src.length)) := by omega
        rw [hsub, ptsToUninit_add (by omega), add_ofNat64_add_eq]
      rw [huninit_split, ← hx1_eq]
      sym_steps 4
      have hdst_bnd : (dataPtr + rb.x8).toNat + rb.x2.toNat ≤ 2 ^ 64 := by
        rw [hx8_eq, hx2_eq]
        have hbs64 : bs.length < 2 ^ 64 := by omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hbs64, Nat.mod_eq_of_lt hsrc_len,
          Nat.mod_eq_of_lt (by omega : dataPtr.toNat + bs.length < 2 ^ 64)]
        omega
      have hsrc_bnd_bv : rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by
        rw [hx1_eq, hx2_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc_len]; exact hsrc_bnd'
      have hstack_zero : 0 ≤ m.reallocStackNeed := Nat.zero_le _
      sym_call hmemcpy_ok
      rw [hsp_eq, hx0_eq]
      sym_steps to 0xdc
      sym_stack_free
      rw [Nat.add_comm m.reallocStackNeed 48]
      have hx23 := hcs.x23_eq.trans hcs_rest.x23_eq; have hx24 := hcs.x24_eq.trans hcs_rest.x24_eq
      have hx25 := hcs.x25_eq.trans hcs_rest.x25_eq; have hx26 := hcs.x26_eq.trans hcs_rest.x26_eq
      have hx27 := hcs.x27_eq.trans hcs_rest.x27_eq; have hx28 := hcs.x28_eq.trans hcs_rest.x28_eq
      have hd8 := hcs.d8_eq.trans hcs_rest.d8_eq; have hd9 := hcs.d9_eq.trans hcs_rest.d9_eq
      have hd10 := hcs.d10_eq.trans hcs_rest.d10_eq; have hd11 := hcs.d11_eq.trans hcs_rest.d11_eq
      have hd12 := hcs.d12_eq.trans hcs_rest.d12_eq; have hd13 := hcs.d13_eq.trans hcs_rest.d13_eq
      have hd14 := hcs.d14_eq.trans hcs_rest.d14_eq; have hd15 := hcs.d15_eq.trans hcs_rest.d15_eq
      sym_ret
      have hmerge : (ptsTo dataPtr .full bs ∗ ptsTo (dataPtr + BitVec.ofNat 64 bs.length) .full src) =
          ptsTo dataPtr .full (bs ++ src) :=
        (ptsTo_append (addr := dataPtr) (dq := .full) (bs1 := bs) (bs2 := src) (by omega)).symm
      have hlen_app : (bs ++ src).length = bs.length + src.length := List.length_append
      have hadd_len : BitVec.ofNat 64 bs.length + BitVec.ofNat 64 src.length =
          BitVec.ofNat 64 (bs ++ src).length := by rw [ofNat64_add_eq, hlen_app]
      have hpack :
          (ptsToU64 bPtr .full dataPtr ∗
            ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 (bs ++ src).length) ∗
            ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 newCap) ∗
            m.Block dataPtr newCap ∗
            ptsTo dataPtr .full (bs ++ src) ∗
            ptsToUninit (dataPtr + BitVec.ofNat 64 (bs ++ src).length) (newCap - (bs ++ src).length)) ⊢
          FrcBufOwn m bPtr (bs ++ src) newCap := by
        unfold FrcBufOwn
        refine pure_sepConj_intro_left ⟨hal, hbnd, by omega⟩ ?_
        refine Entails.trans ?_ (sepOr_intro_right _ _)
        refine Entails.trans ?_ (sepExists_intro _ dataPtr)
        exact pure_sepConj_intro_left ⟨hnewCap_pos, hdp_nz, hdp_al, hnewCap_max, hdp_bnd⟩ (by sep_perm)
      rw [hx2_eq, hx8_eq, hadd_len]
      sep_rw [hmerge]
      rw [← hlen_app]
      sep_apply hpack
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

/-- `frc_cmd_buf_putAtom` satisfies `frcCmdBufPutSpec`. -/
public theorem frc_cmd_buf_put_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (src : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufPutPlacement pl) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_buf_putAtom.id)
      (FrcCmdBufPutCtx pl ∗ m.Ctx)
      (frcCmdBufPutSpec m dq bPtr bs cap src maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdBufPutSpec, frcCmdBufPutStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x2 = BitVec.ofNat 64 src.length ∧
      rb0.x3 = BitVec.ofNat 64 maxOut ∧ src.length < 2 ^ 64 ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (src ≠ [] → rb0.x1.toNat + src.length ≤ 2 ^ 64) ∧
      (bs.length + src.length ≤ maxOut →
        bufPutPhysNeed cap (bs.length + src.length) ≤ physAvail ∧
        bufPutSlotsNeed cap (bs.length + src.length) ≤ slotsAvail))
    (by sep_cancel)
  rintro ⟨hx0, hx2, hx3, hsrc_len, hmax_le, hsrc_bnd, hbudget⟩
  have hcode : (FrcCmdBufPutCtx pl ∗ m.Ctx) ⊢ CodeAtomLoaded frc_cmd_buf_putAtom pl := by
    unfold FrcCmdBufPutCtx; sep_cancel
  have hmax64 : maxOut < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_le; omega
  -- Step 1: subs x9, x3, x2; b.lo 0x14
  sym_step
  sym_branch hlo1
  · -- k > max: return 1 immediately (0 stack used!)
    have hgt : ¬ bs.length + src.length ≤ maxOut := by
      rw [hx3, hx2] at hlo1
      have : maxOut < src.length := by bv_solve
      omega
    sym_steps 1
    sym_ret
    · simp only [hgt, ↓reduceIte]
      sep_cancel
  · -- k ≤ max: unpack FrcBufOwn to load b->len at [x0, #8]
    have hk_le : src.length ≤ maxOut := by
      rw [hx3, hx2] at hlo1
      bv_solve
    sym_bupd [frcBufOwn_elim_bupd m] as dataPtr
    apply Reaches.assert_pure
      (φ := bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧
        cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
      (by sep_cancel)
    rintro ⟨hal, hbnd, hlen_cap, hcap_max⟩
    have hbs64 : bs.length < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hcap_max; omega
    have hcap64 : cap < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hcap_max; omega
    sym_steps 2
    sym_branch hls1
    · -- b->len ≤ max - k (i.e. bs.length + src.length ≤ maxOut): success path at +0x1c!
      have hfit_max : bs.length + src.length ≤ maxOut := by
        rw [hx3, hx2] at hls1
        bv_solve
      obtain ⟨hphys_need, hslots_need⟩ := hbudget hfit_max
      simp only [hfit_max, ↓reduceIte]
      sym_stack_alloc 48
      have hsp_al : (rb0.sp - 48#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
      have hstack_sub : 48 + m.reallocStackNeed - 48 = m.reallocStackNeed :=
        Nat.add_sub_cancel_left 48 m.reallocStackNeed
      have hsp_off32 : rb0.sp - 48#64 + 16#64 + 16#64 = rb0.sp - 48#64 + 32#64 := by
        rw [BitVec.add_assoc (rb0.sp - 48#64) 16#64 16#64]; rfl
      sym_steps 7
      sym_branch hls_cap
      · -- bs.length + src.length ≤ cap: no growth, jump to +0x98!
        have hno_grow : bs.length + src.length ≤ cap := by
          rw [hx2] at hls_cap
          bv_solve
        rw [nextBufCap_of_le hno_grow, bufPutPhysAfter_of_le hno_grow, bufPutSlotsNeed_of_le hno_grow,
          Nat.sub_zero]
        apply with_cur_regs; intro rb_98
        refine Reaches.mono_pre ?_
          (buf_put_tail_at_0x98 m dq bPtr dataPtr bs src cap physAvail slotsAvail hpl
            rb0 rb_98 hsp0 hsp_bound hal hbnd hsrc_len hsrc_bnd hno_grow hcap_max
            rfl hx0 rfl hx2 rfl
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        rw [hstack_sub, hsp_off32]
        sep_cancel
      · -- bs.length + src.length > cap: grow via doubling loop + realloc!
        have hgrow : cap < bs.length + src.length := by
          rw [hx2] at hls_cap
          bv_solve
        let need := bs.length + src.length
        let newCap := nextBufCap cap need
        have hneed63 : need < 2 ^ 63 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_le; omega
        have hnewCap_ge : need ≤ newCap := le_nextBufCap (by omega)
        have hnewCap_pos : 1 ≤ newCap := nextBufCap_pos_of_gt hgrow
        have hnewCap_max : newCap ≤ Mallocng.Pure.MAX_MALLOC_REQ :=
          nextBufCap_le_max_malloc_req hgrow hfit_max hmax_le
        have hnewCap_cap : cap ≤ newCap := cap_le_nextBufCap cap need
        have hphys_eq : bufPutPhysNeed cap need = Mallocng.Pure.reallocPhysCost newCap := by
          unfold bufPutPhysNeed; simp [show ¬ need ≤ cap by omega, newCap]
        have hslots_eq : bufPutSlotsNeed cap need = Mallocng.Pure.reallocSlotsCost newCap := by
          unfold bufPutSlotsNeed; simp [show ¬ need ≤ cap by omega, newCap]
        have hphys_after_eq :
            bufPutPhysAfter physAvail cap need =
              physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap := by
          unfold bufPutPhysAfter; simp [show ¬ need ≤ cap by omega, newCap]
        have hphys_need : Mallocng.Pure.reallocPhysCost newCap ≤ physAvail := hphys_eq ▸ hphys_need
        have hslots_need : Mallocng.Pure.reallocSlotsCost newCap ≤ slotsAvail := hslots_eq ▸ hslots_need
        rw [show bufPutPhysAfter physAvail cap (bs.length + src.length) =
            physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap
            from hphys_after_eq,
          show bufPutSlotsNeed cap (bs.length + src.length) = Mallocng.Pure.reallocSlotsCost newCap
            from hslots_eq]
        -- Step +0x3c..+0x4c: compute init = (cap == 0 ? 64 : cap) and branch on init >= need
        sym_steps 4
        have hinit_bv :
            (if (BitVec.ofNat 64 cap == 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 64#64)
            else BitVec.ofNat 64 cap) =
              BitVec.ofNat 64 (if cap = 0 then 64 else cap) := by
          by_cases hc0 : cap = 0
          · subst hc0; decide
          · have hne : (BitVec.ofNat 64 cap == 0#64) = false := by
              rw [beq_eq_false_iff_ne]; intro h
              have := congrArg BitVec.toNat h
              simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64] at this
              exact hc0 this
            simp [hc0, hne]
        -- Helper continuation from +0x60 (where x19 = BitVec.ofNat 64 newCap)
        have hcont_at_0x60 : ∀ (rb60 : MachineRegs),
            rb60.sp = rb0.sp - 48#64 →
            rb60.x0 = bPtr →
            rb60.x1 = rb0.x1 →
            rb60.x2 = BitVec.ofNat 64 src.length →
            rb60.x19 = BitVec.ofNat 64 newCap →
            BufPutFramePreserved rb0 rb60 →
            Reaches onExit (pl.atomAddr frc_cmd_buf_putAtom.id + 0x60#64)
              ((FrcCmdBufPutCtx pl ∗ m.Ctx) ∗
                regsOwn rb60 ∗
                StackBelow (rb0.sp - 48#64) m.reallocStackNeed ∗
                ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                ptsTo (rb0.sp - 48#64 + 32#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                ptsToU64 bPtr .full dataPtr ∗
                ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
                FrcBufBacking m dataPtr bs cap ∗
                ptsTo rb0.x1 dq src ∗
                m.Heap physAvail slotsAvail)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (48 + m.reallocStackNeed) ∗
                ptsTo rb0.x1 dq src ∗
                ⌜rb'.x0 = 0#64⌝ ∗
                FrcBufOwn m bPtr (bs ++ src) newCap ∗
                m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newCap +
                    Mallocng.Pure.freePhysRefund cap)
                  (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap)) := by
          intro rb60 hsp60 hx0_60 hx1_60 hx2_60 hx19_60 hcs60
          have hven_realloc : pl.veneerAt frc_cmd_buf_putAtom.id 0x74 = none :=
            hpl.ven_buf_put_realloc
          have hnewCap64 : newCap < 2 ^ 64 := by
            unfold Mallocng.Pure.MAX_MALLOC_REQ at hnewCap_max; omega
          have hnewCap_toNat : (BitVec.ofNat 64 newCap).toNat = newCap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewCap64]
          have hx19_toNat : rb60.x19.toNat = newCap := by rw [hx19_60, hnewCap_toNat]
          have hr_phys : Mallocng.Pure.reallocPhysCost rb60.x19.toNat ≤ physAvail := by
            rw [hx19_toNat]; exact hphys_need
          have hr_slots : Mallocng.Pure.reallocSlotsCost rb60.x19.toNat ≤ slotsAvail := by
            rw [hx19_toNat]; exact hslots_need
          unfold FrcBufBacking
          sym_split_or
          · -- cap = 0, bs = [], dataPtr = 0: call realloc_null_ok!
            apply Reaches.assert_pure (φ := cap = 0 ∧ bs = [] ∧ dataPtr = 0#64) (by sep_cancel)
            rintro ⟨hcap0, hbs0, hdp0⟩
            have href0 : Mallocng.Pure.freePhysRefund cap = 0 := by rw [hcap0]; decide
            have hm_phys : Mallocng.Pure.mallocPhysCost rb60.x19.toNat ≤ physAvail := hr_phys
            have hm_slots : Mallocng.Pure.mallocSlotsCost rb60.x19.toNat ≤ slotsAvail := by
              unfold Mallocng.Pure.reallocSlotsCost at hr_slots; omega
            have hrealloc_null := m.realloc_null_ok_in_ctx
              (ctx := FrcCmdBufPutCtx pl ∗ m.Ctx) (by sep_cancel) physAvail slotsAvail
            sym_steps 5
            sym_call hrealloc_null
            apply Reaches.assert_pure
              (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                rb_ret.x0.toNat + rb60.x19.toNat ≤ USER_VA_LIMIT ∧
                rb_ret.x0.toNat + rb60.x19.toNat ≤ 2 ^ 64)
              (by sep_cancel)
            rintro ⟨hnd_nz, hnd_al, _, hnd_bnd⟩
            rw [hx19_toNat] at hnd_bnd ⊢
            sym_branch hcbz_nd
            · exact absurd (beq_iff_eq.mp hcbz_nd) hnd_nz
            · sym_steps 7
              have hheap_mono :
                  m.Heap (physAvail - Mallocng.Pure.mallocPhysCost newCap)
                    (slotsAvail - Mallocng.Pure.mallocSlotsCost newCap) ⊢
                  m.Heap (physAvail - Mallocng.Pure.reallocPhysCost newCap +
                      Mallocng.Pure.freePhysRefund cap)
                    (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap) :=
                m.Heap_mono
                  (by rw [href0, Nat.add_zero]; exact Nat.le_refl _)
                  (by unfold Mallocng.Pure.reallocSlotsCost; omega)
              have hback :
                  (m.Block rb_ret.x0 newCap ∗ ptsToUninit rb_ret.x0 newCap) ⊢
                  FrcBufBacking m rb_ret.x0 bs newCap := by
                subst hbs0
                unfold FrcBufBacking
                refine Entails.trans ?_ (sepOr_intro_right _ _)
                refine pure_sepConj_intro_left ⟨hnewCap_pos, hnd_nz, hnd_al, hnewCap_max, hnd_bnd⟩ ?_
                simp only [List.length_nil, ptsTo_nil, BitVec.add_zero, Nat.sub_zero, emp_sepConj]
                exact Entails.rfl
              apply with_cur_regs; intro rb_98
              refine Reaches.mono_pre ?_
                (buf_put_tail_at_0x98 m dq bPtr rb_ret.x0 bs src newCap
                  (physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
                  (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap) hpl
                  rb0 rb_98 hsp0 hsp_bound hal hbnd hsrc_len hsrc_bnd hnewCap_ge hnewCap_max
                  hsp60 hx0_60 hx1_60 hx2_60 rfl
                  ⟨hcs60.x23_eq, hcs60.x24_eq, hcs60.x25_eq, hcs60.x26_eq,
                   hcs60.x27_eq, hcs60.x28_eq,
                   hcs.d8_eq.trans hcs60.d8_eq, hcs.d9_eq.trans hcs60.d9_eq,
                   hcs.d10_eq.trans hcs60.d10_eq, hcs.d11_eq.trans hcs60.d11_eq,
                   hcs.d12_eq.trans hcs60.d12_eq, hcs.d13_eq.trans hcs60.d13_eq,
                   hcs.d14_eq.trans hcs60.d14_eq, hcs.d15_eq.trans hcs60.d15_eq⟩)
              rw [hsp60, hx19_60]
              sep_apply hheap_mono
              sep_apply hback
              sep_cancel
          · -- cap > 0, dataPtr ≠ 0: call realloc_ok (`reallocGrowSpec`)!
            apply Reaches.assert_pure
              (φ := 0 < cap ∧ dataPtr ≠ 0#64 ∧ dataPtr.toNat % 16 = 0 ∧
                cap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧ dataPtr.toNat + cap ≤ 2 ^ 64)
              (by sep_cancel)
            rintro ⟨_, hdp_nz, _, _, _⟩
            have hrealloc_grow := m.realloc_ok_in_ctx
              (ctx := FrcCmdBufPutCtx pl ∗ m.Ctx) (by sep_cancel) dataPtr bs cap physAvail slotsAvail
            sym_steps 5
            sym_call hrealloc_grow
            apply Reaches.assert_pure
              (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                rb_ret.x0.toNat + rb60.x19.toNat ≤ USER_VA_LIMIT ∧
                rb_ret.x0.toNat + rb60.x19.toNat ≤ 2 ^ 64)
              (by sep_cancel)
            rintro ⟨hnd_nz, hnd_al, _, hnd_bnd⟩
            rw [hx19_toNat] at hnd_bnd ⊢
            sym_branch hcbz_nd
            · exact absurd (beq_iff_eq.mp hcbz_nd) hnd_nz
            · sym_steps 7
              have hback :
                  (m.Block rb_ret.x0 newCap ∗ ptsTo rb_ret.x0 .full bs ∗
                    ptsToUninit (rb_ret.x0 + BitVec.ofNat 64 bs.length) (newCap - bs.length)) ⊢
                  FrcBufBacking m rb_ret.x0 bs newCap := by
                unfold FrcBufBacking
                refine Entails.trans ?_ (sepOr_intro_right _ _)
                exact pure_sepConj_intro_left ⟨hnewCap_pos, hnd_nz, hnd_al, hnewCap_max, hnd_bnd⟩
                  Entails.rfl
              apply with_cur_regs; intro rb_98
              refine Reaches.mono_pre ?_
                (buf_put_tail_at_0x98 m dq bPtr rb_ret.x0 bs src newCap
                  (physAvail - Mallocng.Pure.reallocPhysCost newCap + Mallocng.Pure.freePhysRefund cap)
                  (slotsAvail - Mallocng.Pure.reallocSlotsCost newCap) hpl
                  rb0 rb_98 hsp0 hsp_bound hal hbnd hsrc_len hsrc_bnd hnewCap_ge hnewCap_max
                  hsp60 hx0_60 hx1_60 hx2_60 rfl
                  ⟨hcs60.x23_eq, hcs60.x24_eq, hcs60.x25_eq, hcs60.x26_eq,
                   hcs60.x27_eq, hcs60.x28_eq,
                   hcs.d8_eq.trans hcs60.d8_eq, hcs.d9_eq.trans hcs60.d9_eq,
                   hcs.d10_eq.trans hcs60.d10_eq, hcs.d11_eq.trans hcs60.d11_eq,
                   hcs.d12_eq.trans hcs60.d12_eq, hcs.d13_eq.trans hcs60.d13_eq,
                   hcs.d14_eq.trans hcs60.d14_eq, hcs.d15_eq.trans hcs60.d15_eq⟩)
              rw [hsp60, hx19_60]
              sep_apply hback
              sep_cancel
        sym_branch hhs
        · -- init ≥ need: skip doubling loop, go straight to +0x60!
          have hinit_ge : need ≤ (if cap = 0 then 64 else cap) := by
            rw [hinit_bv, hx2, ofNat64_add_eq] at hhs
            have hinit64 : (if cap = 0 then 64 else cap) < 2 ^ 64 := by split <;> omega
            have hneed64 : need < 2 ^ 64 := by omega
            bv_solve
          have hnew_eq : newCap = (if cap = 0 then 64 else cap) := by
            show nextBufCap cap need = _
            unfold nextBufCap
            simp [show ¬ need ≤ cap by omega, doubleCapLoop_of_le hinit_ge]
          apply with_cur_regs; intro rb_60
          refine Reaches.mono_pre ?_
            (hcont_at_0x60 rb_60 rfl hx0 rfl hx2 (by rw [hnew_eq]; exact hinit_bv)
              ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
          rw [hstack_sub, hsp_off32]
          sep_cancel
        · -- init < need: enter doubling loop at +0x50!
          have hinit_lt : (if cap = 0 then 64 else cap) < need := by
            rw [hinit_bv, hx2, ofNat64_add_eq] at hhs
            have hinit64 : (if cap = 0 then 64 else cap) < 2 ^ 64 := by split <;> omega
            have hneed64 : need < 2 ^ 64 := by omega
            bv_solve
          have hinit_pos : 1 ≤ (if cap = 0 then 64 else cap) := by split <;> omega
          have hreach : need ≤ (if cap = 0 then 64 else cap) * 2 ^ 64 := by
            have hmul : 2 ^ 64 ≤ (if cap = 0 then 64 else cap) * 2 ^ 64 :=
              Nat.le_mul_of_pos_left _ hinit_pos
            omega
          have hnew_eq : newCap = doubleCapLoop (if cap = 0 then 64 else cap) need 64 := by
            show nextBufCap cap need = _
            unfold nextBufCap
            simp [show ¬ need ≤ cap by omega]
          apply with_cur_regs; intro rb_50
          refine Reaches.mono_pre (by unfold FrcCmdBufPutCtx; rw [hstack_sub, hsp_off32]; sep_perm)
            (buf_put_double_loop (CodeAtomLoaded memcpyAtom pl ∗ m.Ctx) _ _ need hneed63
              64 (if cap = 0 then 64 else cap) rb_50 hinit_lt hreach
              (by show BitVec.ofNat 64 bs.length + rb0.x2 = _; rw [hx2, ofNat64_add_eq])
              hinit_bv ?_)
          intro rb_end hrb_end
          rw [← hnew_eq] at hrb_end
          refine Reaches.mono_pre (by unfold FrcCmdBufPutCtx; sep_cancel)
            (hcont_at_0x60 rb_end (by rw [hrb_end]) (by rw [hrb_end]; exact hx0)
              (by rw [hrb_end]) (by rw [hrb_end]; exact hx2) (by rw [hrb_end])
              ⟨by rw [hrb_end], by rw [hrb_end], by rw [hrb_end], by rw [hrb_end],
               by rw [hrb_end], by rw [hrb_end], by rw [hrb_end], by rw [hrb_end],
               by rw [hrb_end], by rw [hrb_end], by rw [hrb_end], by rw [hrb_end],
               by rw [hrb_end], by rw [hrb_end]⟩)
    · -- b->len > max - k: return 1 immediately (0 stack used!)
      have hgt : ¬ bs.length + src.length ≤ maxOut := by
        rw [hx3, hx2] at hls1
        bv_solve
      sym_steps 1
      sym_ret
      · simp only [hgt, ↓reduceIte]
        have hpack := frcBufOwn_intro m hal hbnd hlen_cap (dataPtr := dataPtr)
        sep_apply hpack
        sep_cancel

@[fn_spec "frc_cmd_buf_put"]
public theorem frc_cmd_buf_put_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (src : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufPutPlacement pl)
    (hsym : pl.symAddr "frc_cmd_buf_put" = pl.atomAddr frc_cmd_buf_putAtom.id := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_buf_put")
      (FrcCmdBufPutCtx pl ∗ m.Ctx)
      (frcCmdBufPutSpec m dq bPtr bs cap src maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_buf_put_atom_ok m dq bPtr bs cap src maxOut physAvail slotsAvail hpl

/-! ## 6. Proof of `frc_cmd_buf_frameAtom` (`@[fn_spec "frc_cmd_buf_frame"]`) -/

private theorem lsr32_eq_zero_iff {k : Nat} (hk64 : k < 2 ^ 64) :
    (BitVec.ofNat 64 k >>> (32 : Nat) == 0#64) = decide (k < 2 ^ 32) := by
  by_cases h : k < 2 ^ 32
  · simp only [h, decide_true, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.shiftRight_eq_div_pow]
    omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro heq
    have hnat := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk64,
      Nat.shiftRight_eq_div_pow] at hnat
    omega

/-- `frc_cmd_buf_frameAtom` satisfies `frcCmdBufFrameSpec`. -/
public theorem frc_cmd_buf_frame_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (payload : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_buf_frameAtom.id)
      (FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m dq bPtr bs cap payload maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdBufFrameSpec, frcCmdBufFrameStackNeed, frcCmdBufPutStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x2 = BitVec.ofNat 64 payload.length ∧
      rb0.x3 = BitVec.ofNat 64 maxOut ∧ payload.length < 2 ^ 64 ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (payload ≠ [] → rb0.x1.toNat + payload.length ≤ 2 ^ 64) ∧
      (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 payload.length))
    (by sep_cancel)
  rintro ⟨hx0, hx2, hx3, hplen64, hmax_le, hpbnd, hbudget⟩
  have hcode : (FrcCmdBufFrameCtx pl ∗ m.Ctx) ⊢ CodeAtomLoaded frc_cmd_buf_frameAtom pl := by
    unfold FrcCmdBufFrameCtx; sep_cancel
  have hmax64 : maxOut < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_le; omega
  -- +0x00..+0x0c: lsr x9, x2, #32; mov x8, x0; mov w0, #1; cbnz x9, 0x94
  sym_steps 3
  sym_branch hcbnz_hi
  · -- k ≥ 2^32: return 1 (0 stack!)
    have hge32 : ¬ payload.length < 2 ^ 32 := by
      have hsr : (BitVec.ofNat 64 payload.length >>> (32 : Nat) == 0#64) =
          decide (payload.length < 2 ^ 32) := lsr32_eq_zero_iff hplen64
      have hne : (BitVec.ofNat 64 payload.length >>> (32 : Nat) != 0#64) = true := by
        rw [← hx2]; exact hcbnz_hi
      have hbf : (BitVec.ofNat 64 payload.length >>> (32 : Nat) == 0#64) = false := by
        simpa [bne] using hne
      rw [hbf] at hsr
      intro hlt; simp [hlt] at hsr
    have hfail : ¬ (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut) :=
      fun h => hge32 h.1
    sym_ret
    simp only [hfail, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · -- k < 2^32: check max >= 4
    have hk32 : payload.length < 2 ^ 32 := by
      have hsr : (BitVec.ofNat 64 payload.length >>> (32 : Nat) == 0#64) =
          decide (payload.length < 2 ^ 32) := lsr32_eq_zero_iff hplen64
      have heq0 : (BitVec.ofNat 64 payload.length >>> (32 : Nat) != 0#64) = false := by
        rw [← hx2]; exact hcbnz_hi
      have hbt : (BitVec.ofNat 64 payload.length >>> (32 : Nat) == 0#64) = true := by
        simpa [bne] using heq0
      rw [hbt] at hsr
      exact of_decide_eq_true hsr.symm
    sym_step
    sym_branch hlo4
    · -- max < 4: return 1
      have hlt4 : maxOut < 4 := by rw [hx3] at hlo4; bv_solve
      have hfail : ¬ (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut) := by omega
      sym_ret
      simp only [hfail, ↓reduceIte]
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
    · -- max ≥ 4: check payload.length <= max - 4
      have hge4 : 4 ≤ maxOut := by rw [hx3] at hlo4; bv_solve
      sym_step
      sym_branch hlok
      · -- payload.length > max - 4: return 1
        have hgtk : maxOut - 4 < payload.length := by rw [hx3, hx2] at hlok; bv_solve
        have hfail : ¬ (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut) := by omega
        sym_ret
        simp only [hfail, ↓reduceIte]
        exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
      · -- payload.length ≤ max - 4: unpack FrcBufOwn to load b->len
        have hlek : payload.length ≤ maxOut - 4 := by rw [hx3, hx2] at hlok; bv_solve
        sym_bupd [frcBufOwn_elim_bupd m] as dataPtr
        apply Reaches.assert_pure
          (φ := bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧
            cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
          (by sep_cancel)
        rintro ⟨hal, hbnd, hlen_cap, hcap_max⟩
        have hbs64 : bs.length < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hcap_max; omega
        sym_steps 2
        sym_branch hhi_len
        · -- b->len > max - 4 - k: return 1
          have hgt_len : maxOut - 4 - payload.length < bs.length := by
            rw [hx3, hx2] at hhi_len; bv_solve
          have hfail : ¬ (payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut) := by
            omega
          sym_ret
          simp only [hfail, ↓reduceIte]
          have hpack := frcBufOwn_intro m hal hbnd hlen_cap (dataPtr := dataPtr)
          sep_apply hpack
          exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
        · -- Fits! Repack FrcBufOwn, allocate 64B stack, write hdr[4], call buf_put twice!
          have hfit : bs.length + 4 + payload.length ≤ maxOut := by
            rw [hx3, hx2] at hhi_len; bv_solve
          have hcond : payload.length < 2 ^ 32 ∧ bs.length + 4 + payload.length ≤ maxOut :=
            ⟨hk32, hfit⟩
          obtain ⟨hphys1, hphys2, hslots12⟩ := hbudget hcond
          have hslots1 : bufPutSlotsNeed cap (bs.length + 4) ≤ slotsAvail := by
            unfold bufPut2SlotsNeed at hslots12; omega
          have hslots2 :
              bufPutSlotsNeed (nextBufCap cap (bs.length + 4)) (bs.length + 4 + payload.length) ≤
                slotsAvail - bufPutSlotsNeed cap (bs.length + 4) := by
            unfold bufPut2SlotsNeed at hslots12; omega
          simp only [hcond]
          sym_stack_alloc 64
          have hsp_al : (rb0.sp - 64#64).toNat % 16 = 0 :=
            sp_sub_aligned16 hsp0 hsp_bound (by decide)
          have hstack_sub : 64 + (48 + m.reallocStackNeed) - 64 = 48 + m.reallocStackNeed :=
            Nat.add_sub_cancel_left 64 _
          stack_frame split (rb0.sp - 64#64) [12, 4, 16, 16, 16]
          sym_steps 13
          -- Prepare hdr = CmdPure.u32leBytes (BitVec.ofNat 32 payload.length) at sp' + 12
          let hdr := CmdPure.u32leBytes (BitVec.ofNat 32 payload.length)
          have hhdr_eq : leBytes32 (BitVec.truncate 32 rb0.x2) = hdr := by
            rw [hx2, leBytes32_eq_u32leBytes, u32leBytes_ofNat_truncate64]
          have hhdr_len : hdr.length = 4 := rfl
          have hhdr_ptr : rb0.sp - 64#64 + 16#64 - 4#64 = rb0.sp - 64#64 + 12#64 := by bv_solve
          have hhdr_bnd : (rb0.sp - 64#64 + 12#64).toNat + 4 ≤ 2 ^ 64 := by
            have hlt64 := rb0.sp.isLt; bv_solve
          have hven1 : pl.veneerAt frc_cmd_buf_frameAtom.id 0x60 = none := hpl.ven_buf_frame_put1
          have hput1_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_put")
              (FrcCmdBufFrameCtx pl ∗ m.Ctx)
              (frcCmdBufPutSpec m .full bPtr bs cap hdr maxOut physAvail slotsAvail) :=
            AbiCallOk.mono_ctx (by unfold FrcCmdBufFrameCtx; sep_cancel)
              (frc_cmd_buf_put_sym_ok m .full bPtr bs cap hdr maxOut physAvail slotsAvail
                hpl.toFrcCmdBufPutPlacement hpl.sym_buf_put)
          have hpack0 := frcBufOwn_intro m hal hbnd hlen_cap (dataPtr := dataPtr)
          have hbuf_repack :
              (ptsToU64 bPtr .full dataPtr ∗
                ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
                FrcBufBacking m dataPtr bs cap) ⊢
              |==> FrcBufOwn m bPtr bs cap :=
            Entails.trans hpack0 (bupd_intro _)
          sym_bupd [hbuf_repack]
          rw [hhdr_ptr, hhdr_eq, hstack_sub]
          have hfit1 : bs.length + hdr.length ≤ maxOut := by rw [hhdr_len]; omega
          have hbudget1 : bs.length + hdr.length ≤ maxOut →
              bufPutPhysNeed cap (bs.length + hdr.length) ≤ physAvail ∧
              bufPutSlotsNeed cap (bs.length + hdr.length) ≤ slotsAvail := by
            intro _; rw [hhdr_len]; exact ⟨hphys1, hslots1⟩
          have hcap1 : frcCmdBufPutStackNeed m ≤ 48 + m.reallocStackNeed := Nat.le_refl _
          have hhdr_x2 : BitVec.zeroExtend 64 (BitVec.truncate 32 4#64) = BitVec.ofNat 64 hdr.length := by
            rw [hhdr_len]; decide
          sym_call hput1_ok
          simp only [hfit1, ↓reduceIte]
          apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
          intro hr1_0
          sym_branch hcbz_r1
          · -- w0 == 0: taken! Call buf_put #2 for payload
            sym_steps 4
            let cap1 := nextBufCap cap (bs.length + 4)
            let phys1 := bufPutPhysAfter physAvail cap (bs.length + 4)
            let slots1 := slotsAvail - bufPutSlotsNeed cap (bs.length + 4)
            have hven2 : pl.veneerAt frc_cmd_buf_frameAtom.id 0x80 = none := hpl.ven_buf_frame_put2
            have hput2_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_put")
                (FrcCmdBufFrameCtx pl ∗ m.Ctx)
                (frcCmdBufPutSpec m dq bPtr (bs ++ hdr) cap1 payload maxOut phys1 slots1) :=
              AbiCallOk.mono_ctx (by unfold FrcCmdBufFrameCtx; sep_cancel)
                (frc_cmd_buf_put_sym_ok m dq bPtr (bs ++ hdr) cap1 payload maxOut phys1 slots1
                  hpl.toFrcCmdBufPutPlacement hpl.sym_buf_put)
            have hlen_app1 : (bs ++ hdr).length = bs.length + 4 := by simp [hhdr_len]
            have hfit2 : (bs ++ hdr).length + payload.length ≤ maxOut := by rw [hlen_app1]; omega
            have hbudget2 : bs.length + hdr.length + payload.length ≤ maxOut →
                bufPutPhysNeed cap1 (bs.length + hdr.length + payload.length) ≤ phys1 ∧
                bufPutSlotsNeed cap1 (bs.length + hdr.length + payload.length) ≤ slots1 := by
              intro _; rw [hhdr_len]; exact ⟨hphys2, hslots2⟩
            have hcap2 : frcCmdBufPutStackNeed m ≤ 48 + m.reallocStackNeed := Nat.le_refl _
            rw [hhdr_len]
            sym_call hput2_ok
            simp only [hhdr_len, hfit, ↓reduceIte]
            apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
            intro hr2_0
            sym_steps to 0x94
            have hhdr_uninit : ptsTo (rb0.sp - 64#64 + 12#64) .full hdr ⊢
                |==> ptsToUninit (rb0.sp - 64#64 + 12#64) 4 := by
              simpa [hhdr_len] using ptsTo_uninit_of_full (rb0.sp - 64#64 + 12#64) hdr
            sym_bupd [hhdr_uninit]
            sym_stack_free
            rw [Nat.add_comm (48 + m.reallocStackNeed) 64]
            sym_ret
            have hbytes_eq : (bs ++ hdr) ++ payload = bs ++ CmdPure.frameBytes payload := by
              rw [List.append_assoc]; rfl
            have hcap_eq : nextBufCap cap1 (bs.length + 4 + payload.length) =
                bufPut2NewCap cap bs.length 4 payload.length := rfl
            have hphys_eq : bufPutPhysAfter phys1 cap1 (bs.length + 4 + payload.length) =
                bufPut2PhysAfter physAvail cap bs.length 4 payload.length := rfl
            have hslots_eq : slots1 - bufPutSlotsNeed cap1 (bs.length + 4 + payload.length) =
                slotsAvail - bufPut2SlotsNeed cap bs.length 4 payload.length := by
              dsimp only [slots1, cap1, bufPut2SlotsNeed]; omega
            rw [hbytes_eq, hcap_eq, hphys_eq, hslots_eq]
            simp only [and_self, ↓reduceIte]
            exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
          · rw [hr1_0] at hcbz_r1; simp at hcbz_r1

@[fn_spec "frc_cmd_buf_frame"]
public theorem frc_cmd_buf_frame_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (payload : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m dq bPtr bs cap payload maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_buf_frame_atom_ok m dq bPtr bs cap payload maxOut physAvail slotsAvail hpl

/-! ## 7. Proof of `frc_cmd_resp_emptyAtom` (`@[fn_spec "frc_cmd_resp_empty"]`) -/

/-- `frc_cmd_resp_emptyAtom` satisfies `frcCmdRespEmptySpec` (tail-calls `frc_cmd_buf_frame`). -/
public theorem frc_cmd_resp_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_emptyAtom.id 0xc = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_emptyAtom.id)
      (CodeAtomLoaded frc_cmd_resp_emptyAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespEmptySpec m bPtr bs cap maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespEmptySpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 4 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 0))
    (by sep_cancel)
  rintro ⟨hx0, hx1, hmax_le, hbudget⟩
  sym_steps 3
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_emptyAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m .full bPtr bs cap [] maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap [] maxOut physAvail slotsAvail hpl hsym_frame)
  have hcond_iff : (0 < 2 ^ 32 ∧ bs.length + 4 + 0 ≤ maxOut) ↔ bs.length + 4 ≤ maxOut := by omega
  have hpts_nil : ptsTo (0#64) .full ([] : List (BitVec 8)) = emp := ptsTo_nil 0#64 .full
  have hadd_nil : m.Heap physAvail slotsAvail ⊢ |==> (ptsTo (0#64) .full ([] : List (BitVec 8)) ∗ m.Heap physAvail slotsAvail) := by
    rw [hpts_nil, emp_sepConj]; exact bupd_intro _
  sym_bupd [hadd_nil]
  sym_call hframe_ok
  by_cases h : bs.length + 4 ≤ maxOut
  · simp only [h, true_and, ↓reduceIte, CmdPure.respEmptyBytes]
    rw [hpts_nil, emp_sepConj]; exact Entails.rfl
  · simp only [h, true_and, ↓reduceIte]
    rw [hpts_nil, emp_sepConj]; exact Entails.rfl

@[fn_spec "frc_cmd_resp_empty"]
public theorem frc_cmd_resp_empty_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_empty" = pl.atomAddr frc_cmd_resp_emptyAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_emptyAtom.id 0xc = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_empty")
      (CodeAtomLoaded frc_cmd_resp_emptyAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespEmptySpec m bPtr bs cap maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_empty_atom_ok m bPtr bs cap maxOut physAvail slotsAvail hpl hsym_frame hven

/-! ## 8. Proof of `frc_cmd_resp_bytesAtom` (`@[fn_spec "frc_cmd_resp_bytes"]`) -/

/-- `frc_cmd_resp_bytesAtom` satisfies `frcCmdBufFrameSpec` (1-insn tail-call trampoline). -/
public theorem frc_cmd_resp_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (payload : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_bytesAtom.id 0x0 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_bytesAtom.id)
      (CodeAtomLoaded frc_cmd_resp_bytesAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m dq bPtr bs cap payload maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdBufFrameSpec]
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_bytesAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m dq bPtr bs cap payload maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m dq bPtr bs cap payload maxOut physAvail slotsAvail hpl hsym_frame)
  sym_call hframe_ok

@[fn_spec "frc_cmd_resp_bytes"]
public theorem frc_cmd_resp_bytes_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (payload : List (BitVec 8)) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_bytes" = pl.atomAddr frc_cmd_resp_bytesAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_bytesAtom.id 0x0 = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_bytes")
      (CodeAtomLoaded frc_cmd_resp_bytesAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m dq bPtr bs cap payload maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_bytes_atom_ok m dq bPtr bs cap payload maxOut physAvail slotsAvail hpl hsym_frame hven

/-! ## 9. Proof of `frc_cmd_resp_u8Atom` (`@[fn_spec "frc_cmd_resp_u8"]`) -/

/-- `frc_cmd_resp_u8Atom` satisfies `frcCmdRespU8Spec`. -/
public theorem frc_cmd_resp_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 8) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_u8Atom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_u8Atom.id)
      (CodeAtomLoaded frc_cmd_resp_u8Atom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespU8Spec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespU8Spec, frcCmdRespStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1.truncate 8 = v ∧ rb0.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 5 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 1))
    (by sep_cancel)
  rintro ⟨hx0, hv, hx2, hmax_le, hbudget⟩
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 32 + frcCmdBufFrameStackNeed m - 32 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 32 _
  stack_frame split (rb0.sp - 32#64) [12, 1, 3, 16]
  sym_steps 7
  have hptr : rb0.sp - 32#64 + 16#64 - 4#64 = rb0.sp - 32#64 + 12#64 := by bv_solve
  have hbnd1 : (rb0.sp - 32#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
    have hlt64 := rb0.sp.isLt; bv_solve
  have hcond_iff : (1 < 2 ^ 32 ∧ bs.length + 4 + 1 ≤ maxOut) ↔ bs.length + 5 ≤ maxOut := by omega
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_u8Atom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m .full bPtr bs cap [v] maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap [v] maxOut physAvail slotsAvail hpl hsym_frame)
  rw [hptr, hv, hstack_sub]
  sym_call hframe_ok
  sym_steps to 0x28
  have huninit1 : ptsTo (rb0.sp - 32#64 + 12#64) .full [v] ⊢
      |==> ptsToUninit (rb0.sp - 32#64 + 12#64) 1 :=
    ptsTo_uninit_of_full (rb0.sp - 32#64 + 12#64) [v]
  sym_bupd [huninit1]
  sym_stack_free
  rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
  sym_ret
  by_cases h : bs.length + 5 ≤ maxOut
  · simp only [h, true_and, ↓reduceIte, CmdPure.respU8Bytes]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · simp only [h, true_and, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_u8"]
public theorem frc_cmd_resp_u8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 8) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_u8" = pl.atomAddr frc_cmd_resp_u8Atom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_u8Atom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_u8")
      (CodeAtomLoaded frc_cmd_resp_u8Atom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespU8Spec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_u8_atom_ok m bPtr bs cap v maxOut physAvail slotsAvail hpl hsym_frame hven

/-! ## 10. Proof of `frc_cmd_resp_boolAtom` (`@[fn_spec "frc_cmd_resp_bool"]`) -/

/-- `frc_cmd_resp_boolAtom` satisfies `frcCmdRespBoolSpec`. -/
public theorem frc_cmd_resp_bool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_boolAtom.id 0x24 = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_boolAtom.id)
      (CodeAtomLoaded frc_cmd_resp_boolAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespBoolSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespBoolSpec, frcCmdRespStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1.truncate 32 = v ∧ rb0.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 5 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 1))
    (by sep_cancel)
  rintro ⟨hx0, hv, hx2, hmax_le, hbudget⟩
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 32 + frcCmdBufFrameStackNeed m - 32 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 32 _
  stack_frame split (rb0.sp - 32#64) [12, 1, 3, 16]
  sym_steps 9
  have hptr : rb0.sp - 32#64 + 16#64 - 4#64 = rb0.sp - 32#64 + 12#64 := by bv_solve
  have hbnd1 : (rb0.sp - 32#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
    have hlt64 := rb0.sp.isLt; bv_solve
  let bval : BitVec 8 := if decide (v ≠ 0#32) then 1#8 else 0#8
  have hbyte :
      BitVec.truncate 8
        (BitVec.zeroExtend 64
          (BitVec.truncate 32
            (if (BitVec.truncate 32 rb0.x1 == BitVec.truncate 32 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
            else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64))) = bval := by
    rw [hv]
    by_cases h : v = 0#32
    · subst h; decide
    · simp [bval, h]
  have hcond_iff : (1 < 2 ^ 32 ∧ bs.length + 4 + 1 ≤ maxOut) ↔ bs.length + 5 ≤ maxOut := by omega
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_boolAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m .full bPtr bs cap [bval] maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap [bval] maxOut physAvail slotsAvail hpl hsym_frame)
  rw [hptr, hbyte, hstack_sub]
  sym_call hframe_ok
  sym_steps to 0x30
  have huninit1 : ptsTo (rb0.sp - 32#64 + 12#64) .full [bval] ⊢
      |==> ptsToUninit (rb0.sp - 32#64 + 12#64) 1 :=
    ptsTo_uninit_of_full (rb0.sp - 32#64 + 12#64) [bval]
  sym_bupd [huninit1]
  sym_stack_free
  rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
  sym_ret
  by_cases h : bs.length + 5 ≤ maxOut
  · simp only [h, true_and, ↓reduceIte, CmdPure.respBoolBytes, bval]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · simp only [h, true_and, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_bool"]
public theorem frc_cmd_resp_bool_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_bool" = pl.atomAddr frc_cmd_resp_boolAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_boolAtom.id 0x24 = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_bool")
      (CodeAtomLoaded frc_cmd_resp_boolAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespBoolSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_bool_atom_ok m bPtr bs cap v maxOut physAvail slotsAvail hpl hsym_frame hven

/-! ## 11. Proof of `frc_cmd_resp_u32leAtom` & `frc_cmd_resp_i32leAtom` -/

/-- `frc_cmd_resp_u32leAtom` satisfies `frcCmdRespU32leSpec`. -/
public theorem frc_cmd_resp_u32le_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_u32leAtom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_u32leAtom.id)
      (CodeAtomLoaded frc_cmd_resp_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespU32leSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespU32leSpec, frcCmdRespStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1.truncate 32 = v ∧ rb0.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 8 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 4))
    (by sep_cancel)
  rintro ⟨hx0, hv, hx2, hmax_le, hbudget⟩
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 32 + frcCmdBufFrameStackNeed m - 32 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 32 _
  stack_frame split (rb0.sp - 32#64) [12, 4, 16]
  sym_steps 7
  have hptr : rb0.sp - 32#64 + 16#64 - 4#64 = rb0.sp - 32#64 + 12#64 := by bv_solve
  have hbnd4 : (rb0.sp - 32#64 + 12#64).toNat + 4 ≤ 2 ^ 64 := by
    have hlt64 := rb0.sp.isLt; bv_solve
  have hbytes : leBytes32 (rb0.x1.truncate 32) = CmdPure.u32leBytes v := by
    rw [hv, leBytes32_eq_u32leBytes]
  have hlen4_lt : (CmdPure.u32leBytes v).length < 2 ^ 64 := by simp [CmdPure.u32leBytes_length]
  have hbnd4' : CmdPure.u32leBytes v ≠ [] →
      (rb0.sp - 32#64 + 12#64).toNat + (CmdPure.u32leBytes v).length ≤ 2 ^ 64 := fun _ => by
    rw [CmdPure.u32leBytes_length]; exact hbnd4
  have hbudget4 : (CmdPure.u32leBytes v).length < 2 ^ 32 ∧
      bs.length + 4 + (CmdPure.u32leBytes v).length ≤ maxOut →
      bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 (CmdPure.u32leBytes v).length := fun h => by
    rw [CmdPure.u32leBytes_length] at h ⊢
    exact hbudget (by omega)
  have hcond_iff : (4 < 2 ^ 32 ∧ bs.length + 4 + 4 ≤ maxOut) ↔ bs.length + 8 ≤ maxOut := by omega
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m .full bPtr bs cap (CmdPure.u32leBytes v) maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap (CmdPure.u32leBytes v) maxOut physAvail
        slotsAvail hpl hsym_frame)
  rw [hptr, hbytes, hstack_sub]
  sym_call hframe_ok
  sym_steps to 0x28
  have huninit4 : ptsTo (rb0.sp - 32#64 + 12#64) .full (CmdPure.u32leBytes v) ⊢
      |==> ptsToUninit (rb0.sp - 32#64 + 12#64) 4 :=
    ptsTo_uninit_of_full (rb0.sp - 32#64 + 12#64) (CmdPure.u32leBytes v)
  sym_bupd [huninit4]
  sym_stack_free
  rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
  sym_ret
  by_cases h : bs.length + 8 ≤ maxOut
  · simp only [CmdPure.u32leBytes_length, h, and_true, ↓reduceIte, CmdPure.respU32leBytes]
    have hlt4 : (4 : Nat) < 4294967296 := by decide
    simp only [hlt4, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · simp only [CmdPure.u32leBytes_length, h, and_false, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_u32le"]
public theorem frc_cmd_resp_u32le_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_u32le" = pl.atomAddr frc_cmd_resp_u32leAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_u32leAtom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_u32le")
      (CodeAtomLoaded frc_cmd_resp_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespU32leSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_u32le_atom_ok m bPtr bs cap v maxOut physAvail slotsAvail hpl hsym_frame hven

/-- `frc_cmd_resp_i32leAtom` (byte-identical clone of `u32le`) satisfies `frcCmdRespI32leSpec`. -/
public theorem frc_cmd_resp_i32le_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_i32leAtom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_i32leAtom.id)
      (CodeAtomLoaded frc_cmd_resp_i32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespI32leSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespI32leSpec, frcCmdRespU32leSpec, frcCmdRespStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1.truncate 32 = v ∧ rb0.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 8 ≤ maxOut → bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 4))
    (by sep_cancel)
  rintro ⟨hx0, hv, hx2, hmax_le, hbudget⟩
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 32 + frcCmdBufFrameStackNeed m - 32 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 32 _
  stack_frame split (rb0.sp - 32#64) [12, 4, 16]
  sym_steps 7
  have hptr : rb0.sp - 32#64 + 16#64 - 4#64 = rb0.sp - 32#64 + 12#64 := by bv_solve
  have hbnd4 : (rb0.sp - 32#64 + 12#64).toNat + 4 ≤ 2 ^ 64 := by
    have hlt64 := rb0.sp.isLt; bv_solve
  have hbytes : leBytes32 (rb0.x1.truncate 32) = CmdPure.u32leBytes v := by
    rw [hv, leBytes32_eq_u32leBytes]
  have hlen4_lt : (CmdPure.u32leBytes v).length < 2 ^ 64 := by simp [CmdPure.u32leBytes_length]
  have hbnd4' : CmdPure.u32leBytes v ≠ [] →
      (rb0.sp - 32#64 + 12#64).toNat + (CmdPure.u32leBytes v).length ≤ 2 ^ 64 := fun _ => by
    rw [CmdPure.u32leBytes_length]; exact hbnd4
  have hbudget4 : (CmdPure.u32leBytes v).length < 2 ^ 32 ∧
      bs.length + 4 + (CmdPure.u32leBytes v).length ≤ maxOut →
      bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 (CmdPure.u32leBytes v).length := fun h => by
    rw [CmdPure.u32leBytes_length] at h ⊢
    exact hbudget (by omega)
  have hcond_iff : (4 < 2 ^ 32 ∧ bs.length + 4 + 4 ≤ maxOut) ↔ bs.length + 8 ≤ maxOut := by omega
  have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
      (CodeAtomLoaded frc_cmd_resp_i32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdBufFrameSpec m .full bPtr bs cap (CmdPure.u32leBytes v) maxOut physAvail slotsAvail) :=
    AbiCallOk.mono_ctx (by sep_cancel)
      (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap (CmdPure.u32leBytes v) maxOut physAvail
        slotsAvail hpl hsym_frame)
  rw [hptr, hbytes, hstack_sub]
  sym_call hframe_ok
  sym_steps to 0x28
  have huninit4 : ptsTo (rb0.sp - 32#64 + 12#64) .full (CmdPure.u32leBytes v) ⊢
      |==> ptsToUninit (rb0.sp - 32#64 + 12#64) 4 :=
    ptsTo_uninit_of_full (rb0.sp - 32#64 + 12#64) (CmdPure.u32leBytes v)
  sym_bupd [huninit4]
  sym_stack_free
  rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
  sym_ret
  by_cases h : bs.length + 8 ≤ maxOut
  · simp only [CmdPure.u32leBytes_length, h, and_true, ↓reduceIte, CmdPure.respU32leBytes]
    have hlt4 : (4 : Nat) < 4294967296 := by decide
    simp only [hlt4, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · simp only [CmdPure.u32leBytes_length, h, and_false, ↓reduceIte]
    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_i32le"]
public theorem frc_cmd_resp_i32le_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_i32le" = pl.atomAddr frc_cmd_resp_i32leAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_i32leAtom.id 0x1c = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_i32le")
      (CodeAtomLoaded frc_cmd_resp_i32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespI32leSpec m bPtr bs cap v maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_i32le_atom_ok m bPtr bs cap v maxOut physAvail slotsAvail hpl hsym_frame hven

/-! ## 12. Proof of `frc_cmd_resp_opt_u32leAtom` (`@[fn_spec "frc_cmd_resp_opt_u32le"]`) -/

private theorem ptsTo_five_bytes (base : BitVec 64) (b0 b1 b2 b3 b4 : BitVec 8) :
    (ptsTo base .full [b0] ∗ ptsTo (base + 1#64) .full [b1] ∗
      ptsTo (base + 2#64) .full [b2] ∗ ptsTo (base + 3#64) .full [b3] ∗
      ptsTo (base + 4#64) .full [b4]) =
    ptsTo base .full [b0, b1, b2, b3, b4] := by
  have h1 := ptsTo_append (addr := base + 3#64) (dq := .full) (bs1 := [b3]) (bs2 := [b4]) (by simp)
  have h2 := ptsTo_append (addr := base + 2#64) (dq := .full) (bs1 := [b2]) (bs2 := [b3, b4]) (by simp)
  have h3 := ptsTo_append (addr := base + 1#64) (dq := .full) (bs1 := [b1]) (bs2 := [b2, b3, b4]) (by simp)
  have h4 := ptsTo_append (addr := base) (dq := .full) (bs1 := [b0]) (bs2 := [b1, b2, b3, b4]) (by simp)
  have ha4 : (base + 3#64) + 1#64 = base + 4#64 := by bv_solve
  have ha3 : (base + 2#64) + 1#64 = base + 3#64 := by bv_solve
  have ha2 : (base + 1#64) + 1#64 = base + 2#64 := by bv_solve
  simp only [List.length_singleton, List.cons_append, List.nil_append] at h1 h2 h3 h4
  change ptsTo (base + 3#64) .full [b3, b4] = ptsTo (base + 3#64) .full [b3] ∗ ptsTo ((base + 3#64) + 1#64) .full [b4] at h1
  change ptsTo (base + 2#64) .full [b2, b3, b4] = ptsTo (base + 2#64) .full [b2] ∗ ptsTo ((base + 2#64) + 1#64) .full [b3, b4] at h2
  change ptsTo (base + 1#64) .full [b1, b2, b3, b4] = ptsTo (base + 1#64) .full [b1] ∗ ptsTo ((base + 1#64) + 1#64) .full [b2, b3, b4] at h3
  change ptsTo base .full [b0, b1, b2, b3, b4] = ptsTo base .full [b0] ∗ ptsTo (base + 1#64) .full [b1, b2, b3, b4] at h4
  rw [ha4] at h1; rw [ha3] at h2; rw [ha2] at h3
  rw [← h1, ← h2, ← h3, ← h4]

/-- `frc_cmd_resp_opt_u32leAtom` satisfies `frcCmdRespOptU32leSpec`. -/
public theorem frc_cmd_resp_opt_u32le_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (isSome v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_opt_u32leAtom.id 0x4c = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_opt_u32leAtom.id)
      (CodeAtomLoaded frc_cmd_resp_opt_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespOptU32leSpec m bPtr bs cap isSome v maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespOptU32leSpec, frcCmdRespStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x1.truncate 32 = isSome ∧ rb0.x2.truncate 32 = v ∧
      rb0.x3 = BitVec.ofNat 64 maxOut ∧ maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (bs.length + 4 + optU32PayloadLen isSome ≤ maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 (optU32PayloadLen isSome)))
    (by sep_cancel)
  rintro ⟨hx0, his, hv, hx3, hmax_le, hbudget⟩
  sym_stack_alloc 32
  have hsp_al : (rb0.sp - 32#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 32 + frcCmdBufFrameStackNeed m - 32 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 32 _
  stack_frame split (rb0.sp - 32#64) [16, 16]
  sym_steps 3
  sym_branch hcbz
  · -- isSome == 0: none branch (`[0#8]` at `sp' + 12`)
    have his0 : isSome = 0#32 := by rw [← his]; exact beq_iff_eq.mp hcbz
    have hplen : optU32PayloadLen isSome = 1 := by simp [optU32PayloadLen, his0]
    have hopt : (if isSome ≠ 0#32 then some v else none) = none := by simp [his0]
    stack_frame split (rb0.sp - 32#64) [12, 1, 3]
    sym_steps 3
    have hptr : rb0.sp - 32#64 + 16#64 - 4#64 = rb0.sp - 32#64 + 12#64 := by bv_solve
    have hbnd1 : (rb0.sp - 32#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
      have hlt64 := rb0.sp.isLt; bv_solve
    have hcond_iff : (1 < 2 ^ 32 ∧ bs.length + 4 + 1 ≤ maxOut) ↔ bs.length + 4 + 1 ≤ maxOut := by
      omega
    have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
        (CodeAtomLoaded frc_cmd_resp_opt_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
        (frcCmdBufFrameSpec m .full bPtr bs cap [0#8] maxOut physAvail slotsAvail) :=
      AbiCallOk.mono_ctx (by sep_cancel)
        (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap [0#8] maxOut physAvail slotsAvail hpl
          hsym_frame)
    rw [hplen] at hbudget ⊢
    rw [hopt, hptr, hstack_sub]
    sym_call hframe_ok
    sym_steps to 0x58
    have huninit1 : ptsTo (rb0.sp - 32#64 + 12#64) .full [0#8] ⊢
        |==> ptsToUninit (rb0.sp - 32#64 + 12#64) 1 :=
      ptsTo_uninit_of_full (rb0.sp - 32#64 + 12#64) [0#8]
    sym_bupd [huninit1]
    sym_stack_free
    rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
    sym_ret
    by_cases h : bs.length + 4 + 1 ≤ maxOut
    · simp only [h, true_and, ↓reduceIte, CmdPure.respOptU32leBytes]
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
    · simp only [h, true_and, ↓reduceIte]
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
  · -- isSome ≠ 0: some branch (`1#8 :: u32leBytes v` at `sp' + 4..sp' + 9`)
    have his_ne : isSome ≠ 0#32 := by rw [← his]; exact beq_eq_false_iff_ne.mp hcbz
    have hplen : optU32PayloadLen isSome = 5 := by simp [optU32PayloadLen, his_ne]
    have hopt : (if isSome ≠ 0#32 then some v else none) = some v := by simp [his_ne]
    stack_frame split (rb0.sp - 32#64) [4, 1, 1, 1, 1, 1, 7]
    sym_steps 12
    have hbnd5 : (rb0.sp - 32#64 + 4#64).toNat + 5 ≤ 2 ^ 64 := by
      have hlt64 := rb0.sp.isLt; bv_solve
    have hcond_iff : (5 < 2 ^ 32 ∧ bs.length + 4 + 5 ≤ maxOut) ↔ bs.length + 4 + 5 ≤ maxOut := by
      omega
    let pay5 : List (BitVec 8) := 1#8 :: CmdPure.u32leBytes v
    have hpay5_len : pay5.length = 5 := rfl
    have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
        (CodeAtomLoaded frc_cmd_resp_opt_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
        (frcCmdBufFrameSpec m .full bPtr bs cap pay5 maxOut physAvail slotsAvail) :=
      AbiCallOk.mono_ctx (by sep_cancel)
        (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap pay5 maxOut physAvail slotsAvail hpl
          hsym_frame)
    have hpack5 :
        (ptsTo (rb0.sp - 32#64 + 4#64) .full [1#8] ∗
          ptsTo (rb0.sp - 32#64 + 5#64) .full [v.truncate 8] ∗
          ptsTo (rb0.sp - 32#64 + 6#64) .full [(v >>> 8).truncate 8] ∗
          ptsTo (rb0.sp - 32#64 + 7#64) .full [(v >>> 16).truncate 8] ∗
          ptsTo (rb0.sp - 32#64 + 8#64) .full [(v >>> 24).truncate 8]) ⊢
        |==> ptsTo (rb0.sp - 32#64 + 4#64) .full pay5 := by
      have h5 := ptsTo_five_bytes (rb0.sp - 32#64 + 4#64) 1#8 (v.truncate 8)
        ((v >>> 8).truncate 8) ((v >>> 16).truncate 8) ((v >>> 24).truncate 8)
      have ha5 : rb0.sp - 32#64 + 4#64 + 1#64 = rb0.sp - 32#64 + 5#64 := by bv_solve
      have ha6 : rb0.sp - 32#64 + 4#64 + 2#64 = rb0.sp - 32#64 + 6#64 := by bv_solve
      have ha7 : rb0.sp - 32#64 + 4#64 + 3#64 = rb0.sp - 32#64 + 7#64 := by bv_solve
      have ha8 : rb0.sp - 32#64 + 4#64 + 4#64 = rb0.sp - 32#64 + 8#64 := by bv_solve
      rw [ha5, ha6, ha7, ha8] at h5
      exact Entails.trans (Entails.of_eq h5) (bupd_intro _)
    have hb0_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := by
      decide
    have hb1_eq : BitVec.truncate 8 rb0.x2 = v.truncate 8 := by
      rw [← hv]; bv_solve
    have hb2_eq :
        BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                BitVec.zeroExtend 64
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 8))
              else
                if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                  BitVec.zeroExtend 64 ((BitVec.truncate 32 rb0.x2).sshiftRight 8)
                else
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 8 &&&
                        BitVec.ofNat 64 (Nat.shiftLeft 1 24 - 1)))))) =
        (v >>> 8).truncate 8 := by
      change BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 8))))) = _
      rw [hv]; bv_solve
    have hb3_eq :
        BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                BitVec.zeroExtend 64
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 16))
              else
                if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                  BitVec.zeroExtend 64 ((BitVec.truncate 32 rb0.x2).sshiftRight 16)
                else
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 16 &&&
                        BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1)))))) =
        (v >>> 16).truncate 8 := by
      change BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 16))))) = _
      rw [hv]; bv_solve
    have hb4_eq :
        BitVec.truncate 8
          (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                BitVec.zeroExtend 64
                  (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 24))
              else
                if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                  BitVec.zeroExtend 64 ((BitVec.truncate 32 rb0.x2).sshiftRight 24)
                else
                  BitVec.zeroExtend 64
                    (BitVec.truncate 32
                      (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 24 &&&
                        BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1)))))) =
        (v >>> 24).truncate 8 := by
      change BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) >>> 24))))) = _
      rw [hv]; bv_solve
    have hpay5_lt : pay5.length < 2 ^ 64 := by rw [hpay5_len]; decide
    have hx2_5 : BitVec.zeroExtend 64 (BitVec.truncate 32 5#64) = BitVec.ofNat 64 pay5.length := by
      rw [hpay5_len]; decide
    have hbnd5' : pay5 ≠ [] → (rb0.sp - 32#64 + 4#64).toNat + pay5.length ≤ 2 ^ 64 := fun _ => by
      rw [hpay5_len]; exact hbnd5
    rw [hplen] at hbudget ⊢
    have hbudget5 : pay5.length < 2 ^ 32 ∧ bs.length + 4 + pay5.length ≤ maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length 4 pay5.length := fun h => by
      rw [hpay5_len] at h ⊢
      exact hbudget (by omega)
    rw [hopt, hb0_eq, hb1_eq, hb2_eq, hb3_eq, hb4_eq, hstack_sub]
    sym_bupd [hpack5]
    sym_call hframe_ok
    sym_steps to 0x58
    have huninit5 : ptsTo (rb0.sp - 32#64 + 4#64) .full pay5 ⊢
        |==> ptsToUninit (rb0.sp - 32#64 + 4#64) 5 := by
      simpa [hpay5_len] using ptsTo_uninit_of_full (rb0.sp - 32#64 + 4#64) pay5
    sym_bupd [huninit5]
    sym_stack_free
    rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 32]
    sym_ret
    by_cases h : bs.length + 4 + 5 ≤ maxOut
    · have hlt5 : (5 : Nat) < 4294967296 := by decide
      simp only [h, hpay5_len, hlt5, and_self, ↓reduceIte, CmdPure.respOptU32leBytes, pay5]
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
    · simp only [h, hpay5_len, and_false, ↓reduceIte]
      exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_opt_u32le"]
public theorem frc_cmd_resp_opt_u32le_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (isSome v : BitVec 32) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_opt_u32le" = pl.atomAddr frc_cmd_resp_opt_u32leAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven : pl.veneerAt frc_cmd_resp_opt_u32leAtom.id 0x4c = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_opt_u32le")
      (CodeAtomLoaded frc_cmd_resp_opt_u32leAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespOptU32leSpec m bPtr bs cap isSome v maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_opt_u32le_atom_ok m bPtr bs cap isSome v maxOut physAvail slotsAvail hpl
    hsym_frame hven

/-! ## 13. Proof of `frc_cmd_resp_opt_cstrAtom` (`@[fn_spec "frc_cmd_resp_opt_cstr"]`) -/

private theorem opt_cstr_strlen_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ctx R : SepProp) (post : BitVec 64 → SepProp)
    (sPtr : BitVec 64) (dq : Dfrac) :
    ∀ (rem pref : List (BitVec 8)) (rb : MachineRegs),
      0#8 ∉ rem →
      pref.length + rem.length + 1 ≤ 2 ^ 64 →
      rb.x1 = sPtr →
      rb.x8 = BitVec.ofNat 64 pref.length →
      (∀ (rb_end : MachineRegs),
        rb_end = { rb with
          x8 := BitVec.ofNat 64 (pref.length + rem.length + 1)
          x9 := 0#64 } →
        Reaches onExit (pl.atomAddr frc_cmd_resp_opt_cstrAtom.id + 0x30#64)
          ((CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ ctx) ∗ regsOwn rb_end ∗
            ptsTo sPtr dq ((pref ++ rem) ++ [0#8]) ∗ R) post) →
      Reaches onExit (pl.atomAddr frc_cmd_resp_opt_cstrAtom.id + 0x24#64)
        ((CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ ctx) ∗ regsOwn rb ∗
          ptsTo sPtr dq pref ∗
          ptsTo (sPtr + BitVec.ofNat 64 pref.length) dq (rem ++ [0#8]) ∗ R) post := by
  intro rem
  induction rem with
  | nil =>
    intro pref rb _ hlen hx1 hx8 hcont
    simp only [List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] at hlen hcont ⊢
    rw [← hx1, ← hx8]
    sym_steps 2
    sym_branch _hcbnz
    apply with_cur_regs; intro rb_end
    have hmerge : (ptsTo sPtr dq pref ∗ ptsTo (sPtr + BitVec.ofNat 64 pref.length) dq [0#8]) =
        ptsTo sPtr dq (pref ++ [0#8]) :=
      (ptsTo_append (addr := sPtr) (dq := dq) (bs1 := pref) (bs2 := [0#8]) (by simpa using hlen)).symm
    refine Reaches.mono_pre ?_ (hcont rb_end ?_)
    · rw [hx1, hx8]
      sep_rw [hmerge]
      sep_perm
    · dsimp only [rb_end]
      rw [hx8, ofNat64_add_eq]
      rfl
  | cons c rest ih =>
    intro pref rb hnn hlen hx1 hx8 hcont
    have hc_ne : c ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
    have hnn' : 0#8 ∉ rest := fun h => hnn (List.mem_cons_of_mem c h)
    have hsplit :
        ptsTo (sPtr + BitVec.ofNat 64 pref.length) dq ((c :: rest) ++ [0#8]) =
          (ptsTo (sPtr + BitVec.ofNat 64 pref.length) dq [c] ∗
            ptsTo (sPtr + BitVec.ofNat 64 (pref.length + 1)) dq (rest ++ [0#8])) := by
      have happ := ptsTo_append (addr := sPtr + BitVec.ofNat 64 pref.length) (dq := dq)
        (bs1 := [c]) (bs2 := rest ++ [0#8])
        (by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega)
      simp only [List.length_singleton, List.cons_append, List.nil_append, add_ofNat64_add_eq] at happ
      exact happ
    rw [hsplit, ← hx1, ← hx8]
    sym_steps 2
    sym_branch hcbnz
    · apply with_cur_regs; intro rb_next
      have hmerge_pref :
          (ptsTo sPtr dq pref ∗ ptsTo (sPtr + BitVec.ofNat 64 pref.length) dq [c]) =
            ptsTo sPtr dq (pref ++ [c]) :=
        (ptsTo_append (addr := sPtr) (dq := dq) (bs1 := pref) (bs2 := [c])
          (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega)).symm
      have hlen_p : (pref ++ [c]).length = pref.length + 1 := by simp
      have hx8_next : rb_next.x8 = BitVec.ofNat 64 (pref ++ [c]).length := by
        dsimp only [rb_next]; rw [hx8, ofNat64_add_eq, hlen_p]
      refine Reaches.mono_pre ?_
        (ih (pref ++ [c]) rb_next hnn'
          (by rw [hlen_p]; simp only [List.length_cons] at hlen; omega) hx1 hx8_next ?_)
      · rw [hx1, hx8, hlen_p]
        sep_rw [hmerge_pref]
        sep_perm
      · intro rb_end hrb_end
        have happ_eq : (pref ++ [c]) ++ rest = pref ++ (c :: rest) := by simp
        have hlen_eq : (pref ++ [c]).length + rest.length + 1 = pref.length + (c :: rest).length + 1 := by
          simp; omega
        rw [hlen_eq] at hrb_end
        have hpts_eq : (pref ++ [c]) ++ rest ++ [0#8] = pref ++ (c :: rest) ++ [0#8] := by simp
        rw [hpts_eq]
        exact hcont rb_end (by rw [hrb_end])
    · exfalso
      have hc0 : c = 0#8 := by bv_solve
      exact hc_ne hc0

private theorem bv64_trunc32_ofNat (n : Nat) :
    (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (by decide)

private theorem bv64_trunc8_eq_trunc32_trunc8 (x : BitVec 64) :
    BitVec.truncate 8 x = (x.truncate 32).truncate 8 := by bv_solve

private theorem bv64_shift8_trunc8 (x : BitVec 64) :
    BitVec.truncate 8 (x >>> 8) = (x.truncate 32 >>> 8).truncate 8 := by bv_solve

private theorem bv64_shift16_trunc8 (x : BitVec 64) :
    BitVec.truncate 8 (x >>> 16) = (x.truncate 32 >>> 16).truncate 8 := by bv_solve

private theorem bv64_shift24_trunc8 (x : BitVec 64) :
    BitVec.truncate 8 (x >>> 24) = (x.truncate 32 >>> 24).truncate 8 := by bv_solve

/-- `frc_cmd_resp_opt_cstrAtom` satisfies `frcCmdRespOptCstrSpec`. -/
public theorem frc_cmd_resp_opt_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (optCs : Option (List (BitVec 8))) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven_put1 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0x9c = none := by decide)
    (hven_put2 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xb4 = none := by decide)
    (hven_frame : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xcc = none := by decide) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_resp_opt_cstrAtom.id)
      (CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespOptCstrSpec m dq bPtr bs cap optCs maxOut physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdRespOptCstrSpec, frcCmdRespOptCstrStackNeed]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bPtr ∧ rb0.x2 = BitVec.ofNat 64 maxOut ∧
      maxOut ≤ Mallocng.Pure.MAX_MALLOC_REQ / 2 ∧
      (optCstrFits optCs bs.length maxOut →
        bufPut2BudgetOk physAvail slotsAvail cap bs.length
          (optCstrHdrLen optCs) (optCstrBodyLen optCs)))
    (by sep_cancel)
  rintro ⟨hx0, hx2, hmax_le, hbudget⟩
  have hmax64 : maxOut < 2 ^ 64 := by unfold Mallocng.Pure.MAX_MALLOC_REQ at hmax_le; omega
  sym_stack_alloc 80
  have hsp_al : (rb0.sp - 80#64).toNat % 16 = 0 := sp_sub_aligned16 hsp0 hsp_bound (by decide)
  have hstack_sub : 80 + frcCmdBufFrameStackNeed m - 80 = frcCmdBufFrameStackNeed m :=
    Nat.add_sub_cancel_left 80 _
  stack_frame split (rb0.sp - 80#64) [16, 16, 8, 8, 16, 16]
  sym_steps 7
  cases optCs with
  | none =>
    dsimp only [optCstrPre, optCstrFits, instDecidableOptCstrFits, optCstrHdrLen, optCstrBodyLen] at hbudget ⊢
    apply Reaches.assert_pure (φ := rb0.x1 = 0#64) (by sep_cancel)
    intro hx1_0
    sym_branch hcbz
    · -- s == NULL: taken! Write 0#8 at x29 + 0x1c (= sp' + 44), call frc_cmd_buf_frame!
      stack_frame split (rb0.sp - 80#64 + 40#64) [4, 1, 3]
      sym_steps 4
      have hbnd1 : (rb0.sp - 80#64 + 44#64).toNat + 1 ≤ 2 ^ 64 := by
        have hlt64 := rb0.sp.isLt; bv_solve
      have hcond_iff : (1 < 2 ^ 32 ∧ bs.length + 4 + 1 ≤ maxOut) ↔ bs.length + 5 ≤ maxOut := by
        omega
      have hframe_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_frame")
          (CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
          (frcCmdBufFrameSpec m .full bPtr bs cap [0#8] maxOut physAvail slotsAvail) :=
        AbiCallOk.mono_ctx (by sep_cancel)
          (frc_cmd_buf_frame_sym_ok m .full bPtr bs cap [0#8] maxOut physAvail slotsAvail hpl
            hsym_frame)
      rw [hstack_sub]
      sym_call hframe_ok
      by_cases hfit : bs.length + 5 ≤ maxOut
      · simp only [hfit, true_and, ↓reduceIte, CmdPure.respOptCstrBytes]
        apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
        intro hr0
        sym_steps to 0xec
        have huninit1 : ptsTo (rb0.sp - 80#64 + 44#64) .full [0#8] ⊢
            |==> ptsToUninit (rb0.sp - 80#64 + 44#64) 1 :=
          ptsTo_uninit_of_full (rb0.sp - 80#64 + 44#64) [0#8]
        sym_bupd [huninit1]
        sym_stack_free
        rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 80, hr0]
        sym_ret
      · simp only [hfit, true_and, ↓reduceIte]
        apply Reaches.assert_pure (φ := rb_ret.x0 = 1#64) (by sep_cancel)
        intro hr1
        sym_steps to 0xec
        have huninit1 : ptsTo (rb0.sp - 80#64 + 44#64) .full [0#8] ⊢
            |==> ptsToUninit (rb0.sp - 80#64 + 44#64) 1 :=
          ptsTo_uninit_of_full (rb0.sp - 80#64 + 44#64) [0#8]
        sym_bupd [huninit1]
        sym_stack_free
        rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 80, hr1]
        sym_ret
    · rw [hx1_0] at hcbz; simp at hcbz
  | some cs =>
    dsimp only [optCstrPre, optCstrFits, instDecidableOptCstrFits, optCstrHdrLen, optCstrBodyLen] at hbudget ⊢
    apply Reaches.assert_pure
      (φ := rb0.x1 ≠ 0#64 ∧ 0#8 ∉ cs ∧ rb0.x1.toNat + cs.length + 1 ≤ 2 ^ 64)
      (by sep_cancel)
    rintro ⟨hx1_nz, hnn, hcs_bnd⟩
    have hcs64 : cs.length + 1 ≤ 2 ^ 64 := by omega
    sym_branch hcbz
    · exact absurd (beq_iff_eq.mp hcbz) hx1_nz
    · -- s ≠ NULL: run 3-insn strlen loop!
      sym_step
      have hpts_nil : ptsTo rb0.x1 dq ([] : List (BitVec 8)) = emp := ptsTo_nil rb0.x1 dq
      have hadd0 : rb0.x1 + BitVec.ofNat 64 ([] : List (BitVec 8)).length = rb0.x1 :=
        BitVec.add_zero rb0.x1
      let R_24 : SepProp :=
        StackBelow (rb0.sp - 80#64) (frcCmdBufFrameStackNeed m) ∗
        ptsToUninit (rb0.sp - 80#64) 16 ∗
        ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsToU64 (rb0.sp - 80#64 + 32#64) .full rb0.x23 ∗
        ptsToUninit (rb0.sp - 80#64 + 40#64) 8 ∗
        ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        FrcBufOwn m bPtr bs cap ∗
        m.Heap physAvail slotsAvail
      apply with_cur_regs; intro rb_24
      refine Reaches.mono_pre ?_
        (opt_cstr_strlen_loop (FrcCmdBufFrameCtx pl ∗ m.Ctx) R_24 _ rb0.x1 dq cs [] rb_24
          hnn (by simpa using hcs64) rfl rfl ?_)
      · rw [hpts_nil, hadd0, emp_sepConj, hstack_sub]
        dsimp only [R_24]
        sep_cancel
      · intro rb_30 hrb_30
        dsimp only [R_24]
        simp only [List.length_nil, Nat.zero_add, List.nil_append] at hrb_30 ⊢
        subst hrb_30
        -- Helper for early return 1 at +0xd4 (when w20 = 1)
        have hret1_at_d4 : ∀ (rb_d4 : MachineRegs),
            ¬ (cs.length + 1 < 2 ^ 32 ∧ bs.length + 5 + cs.length ≤ maxOut) →
            rb_d4.sp = rb0.sp - 80#64 →
            rb_d4.x20.truncate 32 = 1#32 →
            rb_d4.x24 = rb0.x24 → rb_d4.x25 = rb0.x25 → rb_d4.x26 = rb0.x26 →
            rb_d4.x27 = rb0.x27 → rb_d4.x28 = rb0.x28 →
            rb_d4.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 →
            rb_d4.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 →
            rb_d4.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 →
            rb_d4.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 →
            rb_d4.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 →
            rb_d4.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 →
            rb_d4.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 →
            rb_d4.simd.v15.truncate 64 = rb0.simd.v15.truncate 64 →
            Reaches onExit (pl.atomAddr frc_cmd_resp_opt_cstrAtom.id + 0xd4#64)
              ((CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx) ∗
                regsOwn rb_d4 ∗
                StackBelow (rb0.sp - 80#64) (frcCmdBufFrameStackNeed m) ∗
                ptsToUninit (rb0.sp - 80#64) 16 ∗
                ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                ptsToU64 (rb0.sp - 80#64 + 32#64) .full rb0.x23 ∗
                ptsToUninit (rb0.sp - 80#64 + 40#64) 8 ∗
                ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
                ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
                FrcBufOwn m bPtr bs cap ∗
                ptsTo rb0.x1 dq (cs ++ [0#8]) ∗
                m.Heap physAvail slotsAvail)
              (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
                ⌜CalleeSavedPreservedFor AbiFlavor.sysv rb0 rb'⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp (80 + frcCmdBufFrameStackNeed m) ∗
                (⌜rb0.x1 ≠ 0#64 ∧ 0#8 ∉ cs ∧ rb0.x1.toNat + cs.length + 1 ≤ 2 ^ 64⌝ ∗
                  ptsTo rb0.x1 dq (cs ++ [0#8])) ∗
                if cs.length + 1 < 2 ^ 32 ∧ bs.length + 5 + cs.length ≤ maxOut then
                  ⌜rb'.x0 = 0#64⌝ ∗
                  FrcBufOwn m bPtr (bs ++ CmdPure.respOptCstrBytes (some cs))
                    (bufPut2NewCap cap bs.length 5 cs.length) ∗
                  m.Heap (bufPut2PhysAfter physAvail cap bs.length 5 cs.length)
                    (slotsAvail - bufPut2SlotsNeed cap bs.length 5 cs.length)
                else
                  ⌜rb'.x0 = 1#64⌝ ∗
                  FrcBufOwn m bPtr bs cap ∗
                  m.Heap physAvail slotsAvail) := by
          intro rb_d4 hfail hsp_d4 hw20 hx24 hx25 hx26 hx27 hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15
          have hsp_d4_al : rb_d4.sp.toNat % 16 = 0 := by rw [hsp_d4]; exact hsp_al
          rw [← hsp_d4]
          sym_steps to 0xec
          rw [hsp_d4]
          sym_stack_free
          have hsp_eq : rb0.sp - 80#64 + 80#64 = rb0.sp := by bv_solve
          rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 80, hsp_eq, hw20]
          sym_ret
          · exact ⟨hx1_nz, hnn, by omega⟩
          · simp only [hfail, ↓reduceIte]
            have hx0_1 : BitVec.zeroExtend 64 (BitVec.truncate 32
                (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| 1#64)) = 1#64 := by decide
            rw [hx0_1]
            exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))
        -- +0x30..+0x38: subs x9, x19, #5; mov w20, #1; b.lo 0xd4
        sym_steps 2
        sym_branch hlo5
        · -- max_out < 5: return 1
          have hlt5 : maxOut < 5 := by rw [hx2] at hlo5; bv_solve
          apply with_cur_regs; intro rb_d4
          refine Reaches.mono_pre (by sep_cancel)
            (hret1_at_d4 rb_d4 (by omega) rfl (by dsimp only [rb_d4]; decide)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        · -- max_out ≥ 5: +0x3c..+0x48: sub x21, x8, #1; mov w10, #-2; cmp x21, x10; b.hi 0xd4
          have hge5 : 5 ≤ maxOut := by rw [hx2] at hlo5; bv_solve
          sym_steps 3
          have hsub1 : BitVec.ofNat 64 (cs.length + 1) - 1#64 = BitVec.ofNat 64 cs.length := by
            have hlt : cs.length + 1 ≤ 2 ^ 64 := hcs64; bv_solve
          sym_branch hhi_u32
          · -- cs.length > 0xfffffffe (i.e. cs.length + 1 ≥ 2^32): return 1
            have hge32 : ¬ cs.length + 1 < 2 ^ 32 := by
              rw [hsub1] at hhi_u32
              have : cs.length < 2 ^ 64 := by omega
              bv_solve
            apply with_cur_regs; intro rb_d4
            refine Reaches.mono_pre (by sep_cancel)
              (hret1_at_d4 rb_d4 (fun h => hge32 h.1) rfl (by dsimp only [rb_d4]; decide)
                rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
          · -- cs.length + 1 < 2^32: +0x4c..+0x50: cmp x21, x9; b.hi 0xd4
            have hcs32 : cs.length + 1 < 2 ^ 32 := by
              rw [hsub1] at hhi_u32
              have : cs.length < 2 ^ 64 := by omega
              bv_solve
            sym_step
            sym_branch hhi_max
            · -- cs.length > maxOut - 5: return 1
              have hgt_m : maxOut - 5 < cs.length := by
                rw [hsub1, hx2] at hhi_max; bv_solve
              apply with_cur_regs; intro rb_d4
              refine Reaches.mono_pre (by sep_cancel)
                (hret1_at_d4 rb_d4 (by omega) rfl (by dsimp only [rb_d4]; decide)
                  rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
            · -- cs.length ≤ maxOut - 5: unpack FrcBufOwn, load out->len, compare
              have hle_m : cs.length ≤ maxOut - 5 := by
                rw [hsub1, hx2] at hhi_max; bv_solve
              sym_bupd [frcBufOwn_elim_bupd m] as dataPtr
              apply Reaches.assert_pure
                (φ := bPtr.toNat % 8 = 0 ∧ bPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧
                  cap ≤ Mallocng.Pure.MAX_MALLOC_REQ)
                (by sep_cancel)
              rintro ⟨hal, hbnd, hlen_cap, hcap_max⟩
              have hbs64 : bs.length < 2 ^ 64 := by
                unfold Mallocng.Pure.MAX_MALLOC_REQ at hcap_max; omega
              sym_steps 4
              sym_branch hhi_len
              · -- bs.length > maxOut - 5 - cs.length: repack FrcBufOwn and return 1
                have hgt_len : maxOut - 5 - cs.length < bs.length := by
                  rw [hx2] at hhi_len; bv_solve
                have hpack0 := frcBufOwn_intro m hal hbnd hlen_cap (dataPtr := dataPtr)
                have hrepack :
                    (ptsToU64 bPtr .full dataPtr ∗
                      ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
                      FrcBufBacking m dataPtr bs cap) ⊢
                    |==> FrcBufOwn m bPtr bs cap :=
                  Entails.trans hpack0 (bupd_intro _)
                sym_bupd [hrepack]
                have hcomm_buf : ∀ A B C D : SepProp, A ∗ B ∗ C ∗ D = B ∗ C ∗ (A ∗ D) :=
                  fun _ _ _ _ => by sep_perm
                rw [hcomm_buf]
                apply with_cur_regs; intro rb_d4
                refine Reaches.mono_pre (by sep_cancel)
                  (hret1_at_d4 rb_d4 (by omega) rfl (by dsimp only [rb_d4]; decide)
                    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
              · -- Fits! Write hdr[5] at [sp' + 8..sp' + 13), call buf_put twice!
                have hfit : bs.length + 5 + cs.length ≤ maxOut := by
                  rw [hx2] at hhi_len; bv_solve
                have hcond : cs.length + 1 < 2 ^ 32 ∧ bs.length + 5 + cs.length ≤ maxOut :=
                  ⟨hcs32, hfit⟩
                obtain ⟨hphys1, hphys2, hslots12⟩ := hbudget hcond
                have hslots1 : bufPutSlotsNeed cap (bs.length + 5) ≤ slotsAvail := by
                  unfold bufPut2SlotsNeed at hslots12; omega
                have hslots2 :
                    bufPutSlotsNeed (nextBufCap cap (bs.length + 5)) (bs.length + 5 + cs.length) ≤
                      slotsAvail - bufPutSlotsNeed cap (bs.length + 5) := by
                  unfold bufPut2SlotsNeed at hslots12; omega
                simp only [hcond]
                have hpack0 := frcBufOwn_intro m hal hbnd hlen_cap (dataPtr := dataPtr)
                have hrepack :
                    (ptsToU64 bPtr .full dataPtr ∗
                      ptsToU64 (bPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (bPtr + 16#64) .full (BitVec.ofNat 64 cap) ∗
                      FrcBufBacking m dataPtr bs cap) ⊢
                    |==> FrcBufOwn m bPtr bs cap :=
                  Entails.trans hpack0 (bupd_intro _)
                sym_bupd [hrepack]
                stack_frame split (rb0.sp - 80#64) [8, 1, 1, 1, 1, 1, 3]
                sym_steps 13
                let flen32 : BitVec 32 := BitVec.ofNat 32 (cs.length + 1)
                let hdr5 : List (BitVec 8) := CmdPure.u32leBytes flen32 ++ [1#8]
                have hhdr5_len : hdr5.length = 5 := rfl
                have hhdr5_lt : hdr5.length < 2 ^ 64 := by rw [hhdr5_len]; decide
                have hhdr5_x2 : BitVec.zeroExtend 64 (BitVec.truncate 32 5#64) =
                    BitVec.ofNat 64 hdr5.length := by rw [hhdr5_len]; decide
                have hhdr5_bnd : (rb0.sp - 80#64 + 8#64).toNat + 5 ≤ 2 ^ 64 := by
                  have hlt64 := rb0.sp.isLt; bv_solve
                have hhdr5_bnd' : hdr5 ≠ [] → (rb0.sp - 80#64 + 8#64).toNat + hdr5.length ≤ 2 ^ 64 :=
                  fun _ => by rw [hhdr5_len]; exact hhdr5_bnd
                have hpack5 :
                    (ptsTo (rb0.sp - 80#64 + 8#64) .full [flen32.truncate 8] ∗
                      ptsTo (rb0.sp - 80#64 + 9#64) .full [(flen32 >>> 8).truncate 8] ∗
                      ptsTo (rb0.sp - 80#64 + 10#64) .full [(flen32 >>> 16).truncate 8] ∗
                      ptsTo (rb0.sp - 80#64 + 11#64) .full [(flen32 >>> 24).truncate 8] ∗
                      ptsTo (rb0.sp - 80#64 + 12#64) .full [1#8]) ⊢
                    |==> ptsTo (rb0.sp - 80#64 + 8#64) .full hdr5 := by
                  have h5 := ptsTo_five_bytes (rb0.sp - 80#64 + 8#64) (flen32.truncate 8)
                    ((flen32 >>> 8).truncate 8) ((flen32 >>> 16).truncate 8)
                    ((flen32 >>> 24).truncate 8) 1#8
                  have ha9 : rb0.sp - 80#64 + 8#64 + 1#64 = rb0.sp - 80#64 + 9#64 := by bv_solve
                  have ha10 : rb0.sp - 80#64 + 8#64 + 2#64 = rb0.sp - 80#64 + 10#64 := by bv_solve
                  have ha11 : rb0.sp - 80#64 + 8#64 + 3#64 = rb0.sp - 80#64 + 11#64 := by bv_solve
                  have ha12 : rb0.sp - 80#64 + 8#64 + 4#64 = rb0.sp - 80#64 + 12#64 := by bv_solve
                  rw [ha9, ha10, ha11, ha12] at h5
                  exact Entails.trans (Entails.of_eq h5) (bupd_intro _)
                have hflen_trunc : (BitVec.ofNat 64 (cs.length + 1)).truncate 32 = flen32 :=
                  bv64_trunc32_ofNat (cs.length + 1)
                have hb0_eq : BitVec.truncate 8 (BitVec.ofNat 64 (cs.length + 1)) = flen32.truncate 8 := by
                  rw [bv64_trunc8_eq_trunc32_trunc8, hflen_trunc]
                have hb1_eq :
                    BitVec.truncate 8
                      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                        BitVec.ofNat 64 (cs.length + 1) >>> 8
                      else
                        if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                          (BitVec.ofNat 64 (cs.length + 1)).sshiftRight 8
                        else
                          BitVec.ofNat 64 (cs.length + 1) >>> 8 &&&
                            BitVec.ofNat 64 (Nat.shiftLeft 1 56 - 1)) =
                    (flen32 >>> 8).truncate 8 := by
                  change BitVec.truncate 8 (BitVec.ofNat 64 (cs.length + 1) >>> 8) = _
                  rw [bv64_shift8_trunc8, hflen_trunc]
                have hb2_eq :
                    BitVec.truncate 8
                      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                        BitVec.ofNat 64 (cs.length + 1) >>> 16
                      else
                        if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                          (BitVec.ofNat 64 (cs.length + 1)).sshiftRight 16
                        else
                          BitVec.ofNat 64 (cs.length + 1) >>> 16 &&&
                            BitVec.ofNat 64 (Nat.shiftLeft 1 48 - 1)) =
                    (flen32 >>> 16).truncate 8 := by
                  change BitVec.truncate 8 (BitVec.ofNat 64 (cs.length + 1) >>> 16) = _
                  rw [bv64_shift16_trunc8, hflen_trunc]
                have hb3_eq :
                    BitVec.truncate 8
                      (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then
                        BitVec.ofNat 64 (cs.length + 1) >>> 24
                      else
                        if (BitfieldOp.UBFM == BitfieldOp.SBFM) = true then
                          (BitVec.ofNat 64 (cs.length + 1)).sshiftRight 24
                        else
                          BitVec.ofNat 64 (cs.length + 1) >>> 24 &&&
                            BitVec.ofNat 64 (Nat.shiftLeft 1 40 - 1)) =
                    (flen32 >>> 24).truncate 8 := by
                  change BitVec.truncate 8 (BitVec.ofNat 64 (cs.length + 1) >>> 24) = _
                  rw [bv64_shift24_trunc8, hflen_trunc]
                have hb4_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := by
                  decide
                have hput1_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_put")
                    (CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
                    (frcCmdBufPutSpec m .full bPtr bs cap hdr5 maxOut physAvail slotsAvail) :=
                  AbiCallOk.mono_ctx (by unfold FrcCmdBufFrameCtx; sep_cancel)
                    (frc_cmd_buf_put_sym_ok m .full bPtr bs cap hdr5 maxOut physAvail slotsAvail
                      hpl.toFrcCmdBufPutPlacement hpl.sym_buf_put)
                have hstack_le : frcCmdBufPutStackNeed m ≤ frcCmdBufFrameStackNeed m := by
                  unfold frcCmdBufFrameStackNeed; omega
                have hfit1 : bs.length + hdr5.length ≤ maxOut := by rw [hhdr5_len]; omega
                have hbudget1 : bs.length + hdr5.length ≤ maxOut →
                    bufPutPhysNeed cap (bs.length + hdr5.length) ≤ physAvail ∧
                    bufPutSlotsNeed cap (bs.length + hdr5.length) ≤ slotsAvail := fun _ => by
                  rw [hhdr5_len]; exact ⟨hphys1, hslots1⟩
                rw [hb0_eq, hb1_eq, hb2_eq, hb3_eq, hb4_eq]
                sym_bupd [hpack5]
                sym_call hput1_ok
                simp only [hfit1, ↓reduceIte]
                apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
                intro hr1_0
                sym_branch hcbnz_r1
                · rw [hr1_0] at hcbnz_r1; simp at hcbnz_r1
                · -- Call buf_put #2 for cs
                  sym_steps 4
                  let cap1 := nextBufCap cap (bs.length + 5)
                  let phys1 := bufPutPhysAfter physAvail cap (bs.length + 5)
                  let slots1 := slotsAvail - bufPutSlotsNeed cap (bs.length + 5)
                  have hput2_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_buf_put")
                      (CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
                      (frcCmdBufPutSpec m dq bPtr (bs ++ hdr5) cap1 cs maxOut phys1 slots1) :=
                    AbiCallOk.mono_ctx (by unfold FrcCmdBufFrameCtx; sep_cancel)
                      (frc_cmd_buf_put_sym_ok m dq bPtr (bs ++ hdr5) cap1 cs maxOut phys1 slots1
                        hpl.toFrcCmdBufPutPlacement hpl.sym_buf_put)
                  have hcs_lt64 : cs.length < 2 ^ 64 := by omega
                  have hcs_bnd' : cs ≠ [] → rb0.x1.toNat + cs.length ≤ 2 ^ 64 := fun _ => by omega
                  have hbudget2 : bs.length + hdr5.length + cs.length ≤ maxOut →
                      bufPutPhysNeed cap1 (bs.length + hdr5.length + cs.length) ≤ phys1 ∧
                      bufPutSlotsNeed cap1 (bs.length + hdr5.length + cs.length) ≤ slots1 := fun _ => by
                    rw [hhdr5_len]; exact ⟨hphys2, hslots2⟩
                  have hcs_split :
                      ptsTo rb0.x1 dq (cs ++ [0#8]) =
                        (ptsTo rb0.x1 dq cs ∗ ptsTo (rb0.x1 + BitVec.ofNat 64 cs.length) dq [0#8]) :=
                    ptsTo_append (addr := rb0.x1) (dq := dq) (bs1 := cs) (bs2 := [0#8])
                      (by simpa using hcs64)
                  rw [hcs_split, hhdr5_len, hsub1]
                  sym_call hput2_ok
                  simp only [hhdr5_len, hfit, ↓reduceIte]
                  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
                  intro hr2_0
                  sym_steps to 0xec
                  have huninit5 : ptsTo (rb0.sp - 80#64 + 8#64) .full hdr5 ⊢
                      |==> ptsToUninit (rb0.sp - 80#64 + 8#64) 5 := by
                    simpa [hhdr5_len] using ptsTo_uninit_of_full (rb0.sp - 80#64 + 8#64) hdr5
                  sym_bupd [huninit5]
                  sym_stack_free
                  rw [Nat.add_comm (frcCmdBufFrameStackNeed m) 80, hr2_0]
                  sym_ret
                  · exact ⟨hx1_nz, hnn, by omega⟩
                  · have hbytes_eq : (bs ++ hdr5) ++ cs = bs ++ CmdPure.respOptCstrBytes (some cs) := by
                      rw [List.append_assoc]; congr 1
                    have hcap_eq : nextBufCap cap1 (bs.length + 5 + cs.length) =
                        bufPut2NewCap cap bs.length 5 cs.length := rfl
                    have hphys_eq : bufPutPhysAfter phys1 cap1 (bs.length + 5 + cs.length) =
                        bufPut2PhysAfter physAvail cap bs.length 5 cs.length := rfl
                    have hslots_eq : slots1 - bufPutSlotsNeed cap1 (bs.length + 5 + cs.length) =
                        slotsAvail - bufPut2SlotsNeed cap bs.length 5 cs.length := by
                      dsimp only [slots1, cap1, bufPut2SlotsNeed]; omega
                    rw [hbytes_eq, hcap_eq, hphys_eq, hslots_eq]
                    simp only [and_self, ↓reduceIte]
                    have hx0_0 :
                        BitVec.zeroExtend 64 (BitVec.truncate 32
                          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                            BitVec.zeroExtend 64 (BitVec.truncate 32
                              (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
                                BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))))) = 0#64 := by
                      decide
                    rw [hx0_0]
                    exact Entails.trans (bupd_intro _) (bupd_mono (by sep_cancel))

@[fn_spec "frc_cmd_resp_opt_cstr"]
public theorem frc_cmd_resp_opt_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dq : Dfrac)
    (bPtr : BitVec 64) (bs : List (BitVec 8)) (cap : Nat)
    (optCs : Option (List (BitVec 8))) (maxOut physAvail slotsAvail : Nat)
    (hpl : FrcCmdBufFramePlacement pl)
    (hsym : pl.symAddr "frc_cmd_resp_opt_cstr" = pl.atomAddr frc_cmd_resp_opt_cstrAtom.id := by decide)
    (hsym_frame : pl.symAddr "frc_cmd_buf_frame" = pl.atomAddr frc_cmd_buf_frameAtom.id := by decide)
    (hven_put1 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0x9c = none := by decide)
    (hven_put2 : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xb4 = none := by decide)
    (hven_frame : pl.veneerAt frc_cmd_resp_opt_cstrAtom.id 0xcc = none := by decide) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_resp_opt_cstr")
      (CodeAtomLoaded frc_cmd_resp_opt_cstrAtom pl ∗ FrcCmdBufFrameCtx pl ∗ m.Ctx)
      (frcCmdRespOptCstrSpec m dq bPtr bs cap optCs maxOut physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_resp_opt_cstr_atom_ok m dq bPtr bs cap optCs maxOut physAvail slotsAvail hpl
    hsym_frame hven_put1 hven_put2 hven_frame

end VerifiedLibraries.FrcCli
