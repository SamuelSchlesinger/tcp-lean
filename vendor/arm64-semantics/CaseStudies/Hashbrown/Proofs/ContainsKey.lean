/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.Hashbrown.Proofs.MapSpecs
import CaseStudies.Hashbrown.Proofs.Pure.ControlGroup
import CaseStudies.Hashbrown.Generated.ContainsKeyDecomp
import ProofLib.VDec.V2
import ProofLib.VDec.IR.SimdLib

/-!
# Machine Verification of `hashbrown_contains_key` (`CaseStudies.Hashbrown.Proofs.ContainsKey`)

Verifies `hashbrown_contains_key(&map, k)` against `hbContainsKeySpec` via ProofLib V2
(`ProofLib.VDec.V2` + `ProofLib.ABI.V2` + `ProofLib.IPM`):
- Fast exit (`items == 0`): returns `0` immediately (`m = []`, so `cliMapLookup k m = none`).
- Triangular 8-byte NEON SwissTable probe loop over `hbContainsKeyIR`, lifted directly to
  `AbiCallOk` via `VDec.V2.liftFn_abiCallOk_decompiled_noRelocs`.
-/

set_option autoImplicit false

public section

namespace CaseStudies.Hashbrown

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 AtomSep.IPM AtomSep.ObjLink
open CaseStudies.Hashbrown.Pure
open CaseStudies.Hashbrown.Generated.ContainsKeyDecomp
open VDec.IR VDec.Lift VDec.V2

/-! ## 1. Pure Probe-Termination, Refinement, & Arithmetic Lemmas -/

private theorem assocLookup_eq_cliMapLookup (k : BitVec 64) :
    ∀ m : CliMap, assocLookup k m = cliMapLookup k m
  | [] => rfl
  | (k', v') :: rest => by
    unfold assocLookup cliMapLookup
    split
    · rfl
    · exact assocLookup_eq_cliMapLookup k rest

private theorem cliMapLookup_empty_of_items_zero {entries : List BucketEntry}
    {growthLeft : Nat} {m : CliMap} (k : BitVec 64)
    (hinv : SwissTableInv entries growthLeft 0)
    (href : RefinesAssocMap entries m) :
    cliMapLookup k m = none := by
  have hcnt : entries.countP BucketEntry.isFull = 0 := by
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, hitems, _⟩
    · rfl
    · exact hitems.symm
  have hmlen : m.length = 0 := href.2.1.symm.trans hcnt
  cases m with
  | nil => rfl
  | cons _ _ => simp at hmlen

private theorem bucketEntry_count_partition :
    ∀ xs : List BucketEntry,
      xs.length =
        xs.countP BucketEntry.isFull +
        xs.countP BucketEntry.isDeleted +
        xs.countP BucketEntry.isEmpty
  | [] => rfl
  | x :: xs => by
    have ih := bucketEntry_count_partition xs
    cases x <;>
      simp [List.countP_cons, BucketEntry.isFull, BucketEntry.isDeleted, BucketEntry.isEmpty] <;>
      omega

private theorem exists_getElem_of_countP_pos {p : BucketEntry → Bool} :
    ∀ xs : List BucketEntry, 0 < xs.countP p → ∃ idx : Nat, idx < xs.length ∧ ∃ e, xs[idx]? = some e ∧ p e = true
  | [], h => by simp at h
  | x :: xs, h => by
    by_cases hx : p x = true
    · exact ⟨0, by simp, x, rfl, hx⟩
    · simp only [List.countP_cons, hx, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      obtain ⟨i, hi, e, hget, hpe⟩ := exists_getElem_of_countP_pos xs h
      exact ⟨i + 1, by simp; omega, e, hget, hpe⟩

private theorem fullCapacity_lt_pow2 {k : Nat} (hk2 : 2 ≤ k) :
    fullCapacity (2 ^ k) < 2 ^ k := by
  have hlo : 4 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk2
    omega
  unfold fullCapacity
  split
  · omega
  · split
    · omega
    · have hk4 : 4 ≤ k := by
        match k with
        | 0 | 1 | 2 | 3 => omega
        | _ + 4 => omega
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      rw [Nat.pow_add]
      have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
      change (2 ^ m * 8) / 8 * 7 < 2 ^ m * 8
      rw [Nat.mul_div_cancel _ (by omega)]
      omega

private theorem exists_empty_bucket {entries : List BucketEntry} {k growthLeft items : Nat}
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k)
    (hitems : items = entries.countP BucketEntry.isFull)
    (hcap : items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k)) :
    ∃ eIdx : Nat, eIdx < 2 ^ k ∧ entries[eIdx]? = some .empty := by
  have hpart := bucketEntry_count_partition entries
  have hlt := fullCapacity_lt_pow2 hk2
  have hpos : 0 < entries.countP BucketEntry.isEmpty := by omega
  obtain ⟨idx, hidx, e, hget, he⟩ := exists_getElem_of_countP_pos entries hpos
  cases e with
  | empty => exact ⟨idx, by omega, hget⟩
  | deleted => simp [BucketEntry.isEmpty] at he
  | full _ _ => simp [BucketEntry.isEmpty] at he

private theorem hensel_tri_identity (s d : Nat) :
    4 * (s + 1 + 2 * d) * (s + 2 + 2 * d) =
      4 * s * (s + 1) + 8 * (s + 1 + d) + 16 * (s + 1 + d) * d := by
  have h1 : (s + 1 + 2 * d) * (s + 2 + 2 * d) =
      s * (s + 1) + 2 * (s + 1 + d) + 4 * (s + 1 + d) * d := by
    have hds1 : 2 * d * s = 2 * (s * d) := by rw [Nat.mul_assoc, Nat.mul_comm d s]
    have hds2 : s * (2 * d) = 2 * (s * d) := by rw [Nat.mul_comm s (2 * d), hds1]
    have hdd1 : 2 * d * (2 * d) = 4 * (d * d) := by
      calc 2 * d * (2 * d) = 2 * (d * (2 * d)) := Nat.mul_assoc 2 d (2 * d)
        _ = 2 * (2 * (d * d)) := by rw [← Nat.mul_assoc d 2 d, Nat.mul_comm d 2, Nat.mul_assoc]
        _ = 4 * (d * d) := by rw [← Nat.mul_assoc]
    have h4sd : 4 * s * d = 4 * (s * d) := Nat.mul_assoc 4 s d
    have h4dd : 4 * d * d = 4 * (d * d) := Nat.mul_assoc 4 d d
    simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_one, Nat.one_mul,
               hds1, hds2, hdd1, h4sd, h4dd]
    omega
  calc
    4 * (s + 1 + 2 * d) * (s + 2 + 2 * d)
      = 4 * ((s + 1 + 2 * d) * (s + 2 + 2 * d)) := Nat.mul_assoc _ _ _
    _ = 4 * (s * (s + 1) + 2 * (s + 1 + d) + 4 * (s + 1 + d) * d) := by rw [h1]
    _ = 4 * s * (s + 1) + 8 * (s + 1 + d) + 16 * (s + 1 + d) * d := by
          simp only [Nat.left_distrib, ← Nat.mul_assoc]

private theorem exists_tri_step_mod :
    ∀ (m q : Nat), q < 2 ^ m → ∃ s : Nat, s < 2 ^ m ∧ (4 * s * (s + 1)) % (8 * 2 ^ m) = 8 * q
  | 0, q, hq => ⟨0, by omega, by simp [show q = 0 by omega]⟩
  | m + 1, q, hq => by
    have hH_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; omega
    obtain ⟨s, hs, hmod⟩ := exists_tri_step_mod m (q % 2 ^ m) (Nat.mod_lt q hH_pos)
    have hdiv := (Nat.div_add_mod (4 * s * (s + 1)) (8 * 2 ^ m)).symm
    rw [hmod] at hdiv
    let c := (4 * s * (s + 1)) / (8 * 2 ^ m)
    have hq_cases : q = q % 2 ^ m ∨ q = q % 2 ^ m + 2 ^ m := by
      by_cases hlt : q < 2 ^ m
      · left; exact (Nat.mod_eq_of_lt hlt).symm
      · right
        have hsub : q - 2 ^ m < 2 ^ m := by omega
        have hq_eq : q = (q - 2 ^ m) + 2 ^ m * 1 := by omega
        have hqm : q % 2 ^ m = q - 2 ^ m := by
          conv => lhs; rw [hq_eq]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsub]
        omega
    have hs_mod :
        (4 * s * (s + 1)) % (8 * 2 ^ (m + 1)) = 8 * (q % 2 ^ m) ∨
        (4 * s * (s + 1)) % (8 * 2 ^ (m + 1)) = 8 * (q % 2 ^ m) + 8 * 2 ^ m := by
      rw [hpow]
      have h16 : 8 * (2 * 2 ^ m) = 16 * 2 ^ m := by omega
      rw [h16, hdiv]
      let k := c / 2
      have hmul2 : 8 * 2 ^ m * (2 * k) = (16 * 2 ^ m) * k := by
        rw [← Nat.mul_assoc, show 8 * 2 ^ m * 2 = 16 * 2 ^ m by omega]
      have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
      rcases hc2 with hc0 | hc1
      · left
        have hc_eq : c = 2 * k := by omega
        have heq : 8 * 2 ^ m * c + 8 * (q % 2 ^ m) = 8 * (q % 2 ^ m) + (16 * 2 ^ m) * k := by
          rw [hc_eq, hmul2]; omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
      · right
        have hc_eq : c = 2 * k + 1 := by omega
        have heq : 8 * 2 ^ m * c + 8 * (q % 2 ^ m) =
            (8 * (q % 2 ^ m) + 8 * 2 ^ m) + (16 * 2 ^ m) * k := by
          rw [hc_eq, Nat.left_distrib, Nat.mul_one, hmul2]; omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt q hH_pos; omega)]
    let d := 2 ^ m - 1 - s
    have hH_eq : 2 ^ m = s + 1 + d := by omega
    let s' := 2 ^ (m + 1) - 1 - s
    have hs'_lt : s' < 2 ^ (m + 1) := by omega
    have hs'_eq1 : s' = s + 1 + 2 * d := by omega
    have hs'_eq2 : s' + 1 = s + 2 + 2 * d := by omega
    have hs'_tri :
        (4 * s' * (s' + 1)) % (8 * 2 ^ (m + 1)) =
          (4 * s * (s + 1) + 8 * 2 ^ m) % (8 * 2 ^ (m + 1)) := by
      rw [hs'_eq2, hs'_eq1, hensel_tri_identity s d, ← hH_eq, hpow]
      have h16 : 8 * (2 * 2 ^ m) = 16 * 2 ^ m := by omega
      rw [h16, Nat.add_mul_mod_self_left]
    rcases hq_cases with hq0 | hq1
    · rcases hs_mod with hm0 | hm1
      · exact ⟨s, by omega, by rw [hm0, ← hq0]⟩
      · refine ⟨s', hs'_lt, ?_⟩
        rw [hs'_tri, ← Nat.mod_add_mod, hm1, hpow]
        have hlt : 8 * q < 8 * (2 * 2 ^ m) := by omega
        have heq : 8 * (q % 2 ^ m) + 8 * 2 ^ m + 8 * 2 ^ m = 8 * q + (8 * (2 * 2 ^ m)) * 1 := by
          omega
        rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    · rcases hs_mod with hm0 | hm1
      · refine ⟨s', hs'_lt, ?_⟩
        rw [hs'_tri, ← Nat.mod_add_mod, hm0, hpow]
        have hlt : 8 * q < 8 * (2 * 2 ^ m) := by omega
        have heq : 8 * (q % 2 ^ m) + 8 * 2 ^ m = 8 * q := by omega
        rw [heq, Nat.mod_eq_of_lt hlt]
      · exact ⟨s, by omega, by rw [hm1]; omega⟩

private theorem exists_probe_empty_group {entries : List BucketEntry} {k growthLeft items : Nat}
    (hash : BitVec 64)
    (hk2 : 2 ≤ k) (hlen : entries.length = 2 ^ k)
    (hitems : items = entries.countP BucketEntry.isFull)
    (hcap : items + entries.countP BucketEntry.isDeleted + growthLeft = fullCapacity (2 ^ k)) :
    ∃ step lane : Nat,
      step < 2 ^ k ∧ lane < 8 ∧
      groupLaneByte entries (probeGroupPos hash (2 ^ k) step) lane = TAG_EMPTY := by
  by_cases hk_eq2 : k = 2
  · subst hk_eq2
    change ∃ step lane : Nat,
      step < 4 ∧ lane < 8 ∧ groupLaneByte entries (probeGroupPos hash 4 step) lane = TAG_EMPTY
    let pos := probeGroupPos hash 4 0
    have hpos : pos < 4 := Nat.mod_lt _ (by omega)
    refine ⟨0, 4 - pos, by omega, by omega, ?_⟩
    exact groupLaneByte_of_four_pad hlen (by omega) (by omega)
  · have hk3 : 3 ≤ k := by omega
    obtain ⟨eIdx, heIdx, hget⟩ := exists_empty_bucket hk2 hlen hitems hcap
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
    have hpow : 2 ^ (m + 3) = 8 * 2 ^ m := by rw [Nat.pow_add]; omega
    have hM_pos : 0 < 8 * 2 ^ m := by have := Nat.two_pow_pos m; omega
    let h0 := hash.toNat % (8 * 2 ^ m)
    have hh0 : h0 < 8 * 2 ^ m := Nat.mod_lt _ hM_pos
    let diff := (eIdx + 8 * 2 ^ m - h0) % (8 * 2 ^ m)
    have hdiff : diff < 8 * 2 ^ m := Nat.mod_lt _ hM_pos
    let q := diff / 8
    let lane := diff % 8
    have hq_lt : q < 2 ^ m := by omega
    have hlane_lt : lane < 8 := by omega
    obtain ⟨s, hs, htri⟩ := exists_tri_step_mod m q hq_lt
    refine ⟨s, lane, by rw [hpow]; omega, hlane_lt, ?_⟩
    have hidx_eq :
        (probeGroupPos hash (2 ^ (m + 3)) s + lane) % (2 ^ (m + 3)) = eIdx := by
      unfold probeGroupPos
      rw [hpow] at heIdx ⊢
      let M := 8 * 2 ^ m
      have hred : ((hash.toNat + 4 * s * (s + 1)) % M + lane) % M = (h0 + diff) % M := by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod,
            show hash.toNat % M = h0 from rfl,
            Nat.add_mod (4 * s * (s + 1)) lane M, htri,
            Nat.mod_eq_of_lt (show lane < M by omega),
            show 8 * q + lane = diff by omega,
            Nat.mod_eq_of_lt hdiff]
      rw [hred]
      by_cases hle : h0 ≤ eIdx
      · have hdiff_eq : diff = eIdx - h0 := by
          have heq : eIdx + M - h0 = (eIdx - h0) + M * 1 := by omega
          change (eIdx + M - h0) % M = eIdx - h0
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        rw [hdiff_eq, show h0 + (eIdx - h0) = eIdx by omega, Nat.mod_eq_of_lt heIdx]
      · have hdiff_eq : diff = eIdx + M - h0 := by
          change (eIdx + M - h0) % M = eIdx + M - h0
          exact Nat.mod_eq_of_lt (by omega)
        rw [hdiff_eq, show h0 + (eIdx + M - h0) = eIdx + M * 1 by omega,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt heIdx]
    have hnot_four : 2 ^ (m + 3) ≠ 4 := by rw [hpow]; have := Nat.two_pow_pos m; omega
    unfold groupLaneByte
    simp only [hlen, hnot_four, false_and, ↓reduceIte, hidx_eq, hget]
    rfl

private theorem cliMapLookup_none_of_probe_empty
    {entries : List BucketEntry} {k growthLeft items step emptyLane : Nat}
    {m : CliMap} (key : BitVec 64)
    (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items)
    (href : RefinesAssocMap entries m)
    (hempty_lt : emptyLane < 8)
    (hempty : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) step) emptyLane = TAG_EMPTY)
    (hno_empty : ∀ s l : Nat, s < step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY)
    (hno_match : ∀ s l : Nat, s ≤ step → l < 8 →
      groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l = h2Tag key →
      ∀ val : BitVec 64,
        entries[(probeGroupPos (fxHash key) (2 ^ k) s + l) % (2 ^ k)]? ≠ some (.full key val)) :
    cliMapLookup key m = none := by
  cases hlook : cliMapLookup key m with
  | none => rfl
  | some val =>
    exfalso
    have hassoc : assocLookup key m = some val := (assocLookup_eq_cliMapLookup key m).trans hlook
    obtain ⟨idx, hget⟩ := (href.2.2 key val).mp hassoc
    rcases hinv with ⟨rfl, _, _⟩ | ⟨_, _, _, _, _, _, _, hprobe⟩
    · simp at hget
    · obtain ⟨tStep, tLane, _htStep_lt, htLane_lt, hnot_pad, htIdx, htNoEmpty⟩ :=
        hprobe idx key val hget
      rw [hlen] at hnot_pad htIdx htNoEmpty
      by_cases hle : tStep ≤ step
      · have hgl : groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) tStep) tLane =
            h2Tag key := by
          unfold groupLaneByte
          simp only [hlen, hnot_pad, ↓reduceIte, htIdx, hget]
          rfl
        exact hno_match tStep tLane hle htLane_lt hgl val (by rw [htIdx]; exact hget)
      · exact htNoEmpty step emptyLane (by omega) hempty_lt hempty

private theorem allocated_of_items_ne_zero_ck {entries : List BucketEntry}
    {growthLeft items : Nat}
    (hinv : SwissTableInv entries growthLeft items) (hne : items ≠ 0) :
    ∃ k : Nat, 2 ≤ k ∧ k ≤ 30 ∧ entries.length = 2 ^ k := by
  rcases hinv with ⟨_, _, h0⟩ | ⟨k, hk2, hk30, hlen, _⟩
  · exact absurd h0 hne
  · exact ⟨k, hk2, hk30, hlen⟩

private theorem and_two_pow_sub_one_eq (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (x.toNat % 2 ^ k) := by
  have _ := hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  have hand : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hlt : i < k <;> simp [hlt, hi]
  rw [hmask, hand]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]

private theorem sub_add_of_add_eq_zero (a b c d : BitVec 64) (hd : d + c = 0#64) :
    (a - b) + d = a - (b + c) := by
  have hmid : (a - (b + c)) + (b + c) = ((a - (b + c)) + c) + b := by
    conv => lhs; arg 2; rw [BitVec.add_comm b c]
    rw [← BitVec.add_assoc]
  calc
    (a - b) + d
      = (((a - (b + c)) + (b + c)) - b) + d := by rw [BitVec.sub_add_cancel]
    _ = ((((a - (b + c)) + c) + b) - b) + d := by rw [hmid]
    _ = ((a - (b + c)) + c) + d := by rw [BitVec.add_sub_cancel]
    _ = (a - (b + c)) + (d + c) := by rw [BitVec.add_assoc, BitVec.add_comm c d]
    _ = a - (b + c) := by rw [hd, BitVec.add_zero]

private theorem inner_slot_addr_eq (ctrl : BitVec 64) {idx : Nat} :
    (ctrl - ((BitVec.ofNat 64 idx) <<< 4)) + 0xfffffffffffffff0#64 = bucketSlotAddr ctrl idx := by
  unfold bucketSlotAddr
  have hsh : ((BitVec.ofNat 64 idx) <<< 4) + 16#64 = BitVec.ofNat 64 (16 * (idx + 1)) := by
    apply BitVec.eq_of_toNat_eq
    have c16 : (16#64 : BitVec 64).toNat = 16 := rfl
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, c16, Nat.shiftLeft_eq]
    omega
  rw [sub_add_of_add_eq_zero _ _ 16#64 0xfffffffffffffff0#64 rfl, hsh]

private theorem probeGroupPos_step_succ (hash : BitVec 64) {k step : Nat}
    (hk : k ≤ 30) (hstep : step < 2 ^ k) :
    let pos := probeGroupPos hash (2 ^ k) step
    (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)) &&& BitVec.ofNat 64 (2 ^ k - 1) =
      BitVec.ofNat 64 (probeGroupPos hash (2 ^ k) (step + 1)) := by
  intro pos
  rw [and_two_pow_sub_one_eq _ hk]
  congr 1
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ hpow_pos
  have htoNat :
      (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8)).toNat =
        pos + 8 * (step + 1) := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [htoNat]
  unfold pos probeGroupPos
  rw [Nat.mod_add_mod, Nat.add_assoc]
  congr 1
  congr 1
  have htri : 4 * (step + 1) * (step + 2) = 4 * step * (step + 1) + 8 * (step + 1) := by
    simp only [Nat.left_distrib, Nat.right_distrib]
    omega
  exact htri.symm

private theorem word64OfBytesLE_readSlice_eq (bs : List (BitVec 8)) (pos : Nat) :
    Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs pos 8) 0 = leWord64 bs pos := by
  have hget : ∀ i < 8, (AtomSep.Pure.readSlice bs pos 8).getD i 0#8 = bs.getD (pos + i) 0#8 := by
    intro i hi
    simp only [List.getD_eq_getElem?_getD, AtomSep.Pure.readSlice]
    rw [List.getElem?_take_of_lt hi, List.getElem?_drop]
  unfold leWord64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  simp only [Nat.zero_add, Nat.add_zero,
    show (0 : Nat) + 4 = 4 from rfl,
    hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
    Nat.add_assoc]

private theorem clearBit8_spec {m8 : BitVec 8} {lane : Nat}
    (hlane : lane < 8) (hset : m8.getLsbD lane = true) :
    let m8' := m8 &&& ~~~(1#8 <<< lane)
    m8'.toNat < m8.toNat ∧
    ∀ l < 8, m8'.getLsbD l = (decide (l ≠ lane) && m8.getLsbD l) := by
  have hbits : ∀ l < 8, (m8 &&& ~~~(1#8 <<< lane)).getLsbD l = (decide (l ≠ lane) && m8.getLsbD l) := by
    intro l hl
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft]
    by_cases hll : l = lane
    · subst hll; simp [hl]
    · by_cases hlt : l < lane
      · simp [hl, hll, hlt]
      · have h1 : (1#8 : BitVec 8).getLsbD (l - lane) = false := by
          rw [BitVec.getLsbD]
          cases hd : l - lane with
          | zero => omega
          | succ d => simp [Nat.testBit_succ]
        simp [hl, hll, hlt, h1]
  have hle : (m8 &&& ~~~(1#8 <<< lane)).toNat ≤ m8.toNat := by
    rw [BitVec.toNat_and]; exact Nat.and_le_left
  have hne : (m8 &&& ~~~(1#8 <<< lane)) ≠ m8 := fun heq => by
    have hb := congrArg (fun x => x.getLsbD lane) heq
    rw [hbits lane hlane] at hb
    simp [hset] at hb
  exact ⟨Nat.lt_of_le_of_ne hle (fun h => hne (BitVec.eq_of_toNat_eq h)), hbits⟩

private theorem packMask8_ne_zero_exists (p : Nat → Bool) (hne : VDec.IR.packMask8 p ≠ 0#8) :
    ∃ l < 8, p l = true :=
  Classical.byContradiction fun hall => by
    apply hne
    rw [VDec.IR.packMask8_eq_zero_iff]
    intro l hl
    cases hp : p l with
    | false => rfl
    | true => exact False.elim (hall ⟨l, hl, hp⟩)

private theorem fxState_h2Tag_trunc (key : BitVec 64) :
    ((fxState key >>> 57).truncate 32).truncate 8 = h2Tag key := by
  rw [fxState_ushiftRight_57_eq_zeroExtend]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-! ## 2. Spatial Slot Focusing on `TableBucketsOwn` -/

private theorem tableBucketsPrefixOwn_focus (ctrl : BitVec 64) (entries : List BucketEntry)
    {idx : Nat} : ∀ n, idx < n →
      TableBucketsPrefixOwn ctrl entries n ⊢
        BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]?.getD .empty) ∗
        (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]?.getD .empty) -∗
          TableBucketsPrefixOwn ctrl entries n)
  | 0, h => by omega
  | n + 1, h => by
      dsimp only [TableBucketsPrefixOwn]
      by_cases heq : idx = n
      · subst heq
        iStart
        iSplitL [H1]
        · iExact H1
        · iIntros hs
          iFrame
      · iStart
        iDestruct (tableBucketsPrefixOwn_focus ctrl entries (idx := idx) n (by omega)) as [hslot hback]
        iSplitL [hslot]
        · iExact hslot
        · iIntros hslot
          iCombine hback hslot as hpair
          iDestruct (sepImp_mp
            (BucketSlotOwn (bucketSlotAddr ctrl idx) (entries[idx]?.getD .empty))
            (TableBucketsPrefixOwn ctrl entries n)) as hp
          iFrame

private theorem tableBucketsOwn_focus_key {ctrl : BitVec 64} {entries : List BucketEntry}
    {idx : Nat} {k' v' : BitVec 64}
    (hidx : idx < entries.length) (hget : entries[idx]? = some (.full k' v')) :
    TableBucketsOwn ctrl entries ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗ TableBucketsOwn ctrl entries) := by
  unfold TableBucketsOwn
  iStart
  iDestruct (tableBucketsPrefixOwn_focus ctrl entries entries.length hidx) as [hslot hback1]
  simp only [hget, Option.getD_some, BucketSlotOwn]
  have hslice : AtomSep.Pure.readSlice (leBytes64 k' ++ leBytes64 v') 0 8 = leBytes64 k' := by
    simp only [AtomSep.Pure.readSlice, List.drop_zero]
    exact List.take_left' (show (leBytes64 k').length = 8 from rfl)
  have hfocus : ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v') ⊢
      ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') ∗
      (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k') -∗
        ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k' ++ leBytes64 v')) := by
    simpa [hslice] using ptsTo_focus_ro (base := bucketSlotAddr ctrl idx)
      (addr := bucketSlotAddr ctrl idx) (dq := .full)
      (fullBs := leBytes64 k' ++ leBytes64 v') (off := 0) (len := 8)
      (by simp) (by simp)
  iDestruct (hfocus) as [hkey hback2]
  iSplitL [hkey]
  · iExact hkey
  · iIntros hkey
    iCombine hback2 hkey as hp2
    iDestruct (sepImp_mp _ _) as hslot
    iCombine hback1 hslot as hp1
    iDestruct (sepImp_mp _ _) as htbl
    iExact htbl

private abbrev allFF128 : BitVec 128 := 0xffffffffffffffffffffffffffffffff#128
private abbrev retOf (key : BitVec 64) (m : CliMap) : BitVec 64 :=
  if (cliMapLookup key m).isSome then 1#64 else 0#64
private abbrev ctrlWord (entries : List BucketEntry) (k pos : Nat) : BitVec 128 :=
  (leWord64 (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) pos).zeroExtend 128
private abbrev NoMatchAt (entries : List BucketEntry) (k pos : Nat) (key : BitVec 64) (l : Nat) : Prop :=
  groupLaneByte entries pos l = h2Tag key → ∀ val : BitVec 64,
    entries[(pos + l) % (2 ^ k)]? ≠ some (.full key val)



/-! ## 3. Machine-Level Contracts (`hb_contains_key_atom_ok` & `hb_contains_key_ok`) -/

private theorem u64MapOwn_open (block : BitVec 64 → Nat → SepProp) (mapPtr : BitVec 64)
    (entries : List BucketEntry) (m : CliMap) :
    U64MapOwn block mapPtr entries m =
      (∃ₛ h : RawMapHdr,
        ⌜mapPtr ≠ 0#64 ∧
          mapPtr.toNat % 8 = 0 ∧
          mapPtr.toNat + 32 ≤ 2 ^ 64 ∧
          SwissTableInv entries h.growthLeft.toNat h.items.toNat ∧
          RefinesAssocMap entries m⌝ ∗
        (ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
          ptsTo (mapPtr + 8#64) .full (leBytes64 h.bucketMask) ∗
          ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
          ptsTo (mapPtr + 24#64) .full (leBytes64 h.items)) ∗
        TableBackingOwn block h entries) := rfl

private theorem tableBackingOwn_allocated (block : BitVec 64 → Nat → SepProp)
    (h : RawMapHdr) (entries : List BucketEntry) {k : Nat} (hlen : entries.length = 2 ^ k) :
    TableBackingOwn block h entries =
      (⌜h.bucketMask = BitVec.ofNat 64 (2 ^ k - 1) ∧
        h.growthLeft = BitVec.ofNat 64 h.growthLeft.toNat ∧
        h.items = BitVec.ofNat 64 h.items.toNat ∧
        h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k) ≠ 0#64 ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat % 16 = 0 ∧
        h.ctrl.toNat = (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + 16 * 2 ^ k ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ USER_VA_LIMIT ∧
        (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)).toNat + tableAllocBytes (2 ^ k) ≤ 2 ^ 64⌝ ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k)) ∗
      TableBucketsOwn h.ctrl entries ∗
      ptsTo h.ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte))) := by
  have hne : entries.isEmpty = false := by
    cases entries with
    | nil => simp at hlen; have := Nat.two_pow_pos k; omega
    | cons _ _ => rfl
  unfold TableBackingOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen]

/-- Inner loop (Blocks 3 ↔ 4 → Block 8 or Block 5): scans set match-mask lanes in a group. -/
private theorem hb_contains_key_inner_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp} {ctrl key : BitVec 64} {v0 : BitVec 128} {k pos step : Nat}
    {entries : List BucketEntry} {m : CliMap}
    (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k) (hpos : pos < 2 ^ k)
    (href : RefinesAssocMap entries m)
    (hret1 : (∃ v', cliMapLookup key m = some v') →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.i64 1#64])
    (hcont : (∀ l < 8, NoMatchAt entries k pos key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      wpBlock onExit cfg hbContainsKeyIR allocaBase post 5
        [.v128 (ctrlWord entries k pos), .v128 allFF128,
         .i64 (BitVec.ofNat 64 (step * 8)), .i64 (BitVec.ofNat 64 pos),
         .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl, .v128 v0, .i64 key] tailPost) :
    ∀ (n : Nat) (curMask : BitVec 8), curMask.toNat < n → curMask ≠ 0#8 →
      (∀ l < 8, curMask.getLsbD l = true → groupLaneByte entries pos l = h2Tag key) →
      (∀ l < 8, curMask.getLsbD l = false → NoMatchAt entries k pos key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      wpBlock onExit cfg hbContainsKeyIR allocaBase post 3
        [.i64 (VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64),
         .i64 (BitVec.ofNat 64 pos), .i64 (BitVec.ofNat 64 (2 ^ k - 1)),
         .i64 ctrl, .i64 key, .v128 (ctrlWord entries k pos),
         .v128 allFF128, .i64 (BitVec.ofNat 64 (step * 8)), .v128 v0] tailPost
  | 0, _, hn, _, _, _ => by omega
  | n + 1, curMask, hn, hcur_ne, hsub, hdels => by
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      let mask64 := VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64
      let laneBv := BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits mask64)) >>> 3
      let lane := laneBv.toNat
      obtain ⟨hlane_lt, hlane_set, _, hclr⟩ := VDec.IR.rbit_clz_lsr3_msbMask_spec curMask hcur_ne
      change lane < 8 at hlane_lt
      change curMask.getLsbD lane = true at hlane_set
      have hgl := hsub lane hlane_lt hlane_set
      have hnot_pad : ¬ (entries.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8) :=
        fun ⟨hb4, hlo, hhi⟩ =>
          h2Tag_ne_tagEmpty key (hgl.symm.trans (groupLaneByte_of_four_pad hb4 hlo hhi))
      let idx := (pos + lane) % (2 ^ k)
      have hidx_lt : idx < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hctrl_idx : (entries[idx]'(by omega)).ctrlByte = h2Tag key := by
        unfold groupLaneByte at hgl; dsimp only at hgl; simp only [hnot_pad, ↓reduceIte] at hgl
        rwa [show entries[(pos + lane) % entries.length]? = some (entries[idx]'(by omega)) by
          simp only [hlen]; exact List.getElem?_eq_getElem (by omega)] at hgl
      obtain ⟨k', v', hent_eq, _⟩ := isFull_of_ctrlByte_eq_h2Tag hctrl_idx
      have hget_kv : entries[idx]? = some (.full k' v') := by
        rw [List.getElem?_eq_getElem (by omega), hent_eq]
      have haddr_eq :
          (ctrl - (((BitVec.ofNat 64 pos +
            BitVec.ofNat 64 (Arm64.countLeadingZeros (Arm64.reverseBits
              (VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64))) >>> 3) &&&
            BitVec.ofNat 64 (2 ^ k - 1)) <<< 4)) + 0xfffffffffffffff0#64 =
          bucketSlotAddr ctrl idx := by
        rw [and_two_pow_sub_one_eq _ hk30, show (BitVec.ofNat 64 pos + laneBv).toNat = pos + lane by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          change (pos % 2 ^ 64 + laneBv.toNat) % 2 ^ 64 = _; omega]
        exact inner_slot_addr_eq ctrl
      iStart
      iDestruct (tableBucketsOwn_focus_key (by omega) hget_kv) as [hslotKey hback_bk]
      wp_block
      repeat wp_pure
      rw [haddr_eq]
      wp_steps
      iCombine hback_bk hslotKey as hpair_bk
      iDestruct (sepImp_mp (ptsTo (bucketSlotAddr ctrl idx) .full (leBytes64 k'))
        (TableBucketsOwn ctrl entries)) as hbuckets
      wp_branch
      · intro hkeq
        have hk_eq : key = k' := by
          dsimp only [evalCond, envGet, Val.asFlags] at hkeq
          rw [conditionHolds_EQ_subPState, beq_iff_eq] at hkeq
          exact hkeq
        subst hk_eq
        have hlook : cliMapLookup key m = some v' :=
          (assocLookup_eq_cliMapLookup key m).symm.trans ((href.2.2 key v').mpr ⟨idx, hget_kv⟩)
        wp_steps
        refine EnvsEntails.conseq_goal VDec.V2.wpTerm_ret ?_
        dsimp only [envGetList, envGet]
        refine EnvsEntails.conseq_goal (hret1 ⟨v', hlook⟩) ?_
        iFrame
      · intro hkne
        have hk_ne : key ≠ k' := fun heq => by
          dsimp only [evalCond, envGet, Val.asFlags] at hkne
          rw [conditionHolds_EQ_subPState, heq, beq_self_eq_true] at hkne
          cases hkne
        wp_steps
        let nextMask := curMask &&& ~~~(1#8 <<< lane)
        obtain ⟨hnext_lt, hnext_bits⟩ := clearBit8_spec hlane_lt hlane_set
        change nextMask.toNat < curMask.toNat at hnext_lt
        have hclr' :
            ((VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64) - 1#64) &&&
              (VDec.IR.expandByteMask curMask &&& 0x8080808080808080#64) =
            VDec.IR.expandByteMask nextMask &&& 0x8080808080808080#64 := hclr
        have hdels' : ∀ l < 8, nextMask.getLsbD l = false → NoMatchAt entries k pos key l :=
          fun l hl hnb hgl_l val hbad => by
            rw [hnext_bits l hl] at hnb
            by_cases hll : l = lane
            · subst hll
              change entries[idx]? = some (.full key val) at hbad
              rw [hget_kv] at hbad; injection hbad with hf; injection hf with hke _
              exact hk_ne hke.symm
            · rw [decide_eq_true hll, Bool.true_and] at hnb
              exact hdels l hl hnb hgl_l val hbad
        wp_branch
        · intro hnext_nz
          have hnext_ne : nextMask ≠ 0#8 := fun hz => by
            dsimp only [evalCond, envGet, Val.asFlags] at hnext_nz
            rw [conditionHolds_NE_logicalPState, hclr',
                (VDec.IR.expandByteMask_and_msb_eq_zero_iff nextMask).mpr hz] at hnext_nz
            simp at hnext_nz
          rw [hclr']
          refine EnvsEntails.conseq_goal
            (hb_contains_key_inner_loop hk30 hlen hpos href hret1 hcont n nextMask
              (by omega) hnext_ne
              (fun l hl hnb => hsub l hl (by rw [hnext_bits l hl, Bool.and_eq_true] at hnb; exact hnb.2))
              hdels') ?_
          iFrame
        · intro hnext_z
          have hnext_zero : nextMask = 0#8 := by
            dsimp only [evalCond, envGet, Val.asFlags] at hnext_z
            rw [conditionHolds_NE_logicalPState, hclr'] at hnext_z
            exact (VDec.IR.expandByteMask_and_msb_eq_zero_iff nextMask).mp
              (by simpa [bne_iff_ne] using hnext_z)
          refine EnvsEntails.conseq_goal
            (hcont (fun l hl => hdels' l hl (by rw [hnext_zero]; simp))) ?_
          iFrame

/-- Outer triangular NEON probe loop (Blocks 2 → 3/4/5 → 6 → 2 or 7/8). -/
private theorem hb_contains_key_outer_loop {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {Frame : SepProp} {ctrl key : BitVec 64} {k growthLeft items : Nat}
    {entries : List BucketEntry} {m : CliMap}
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hlen : entries.length = 2 ^ k)
    (hinv : SwissTableInv entries growthLeft items) (href : RefinesAssocMap entries m)
    (hret0 : cliMapLookup key m = none →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.i64 0#64])
    (hret1 : (∃ v', cliMapLookup key m = some v') →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      post [.i64 1#64]) :
    ∀ (rem step : Nat) (rawPos : BitVec 64), step + rem = 2 ^ k →
      rawPos &&& BitVec.ofNat 64 (2 ^ k - 1) =
        BitVec.ofNat 64 (probeGroupPos (fxHash key) (2 ^ k) step) →
      (∀ s l : Nat, s < step → l < 8 →
        groupLaneByte entries (probeGroupPos (fxHash key) (2 ^ k) s) l ≠ TAG_EMPTY) →
      (∀ s l : Nat, s < step → l < 8 →
        NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l) →
      Frame ∗ TableBucketsOwn ctrl entries ∗
        ptsTo ctrl .full (mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)) ⊢
      wpBlock onExit cfg hbContainsKeyIR allocaBase post 2
        [.i64 rawPos, .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl,
         .v128 (VDec.IR.evalDup8b ((fxState key >>> 57).truncate 32)),
         .v128 allFF128, .i64 key, .i64 (BitVec.ofNat 64 (step * 8))] tailPost
  | 0, step, _, hrem, _, hno_empty, _ => by
      exfalso
      rcases hinv with ⟨rfl, _, _⟩ | ⟨k', _, _, hlen', hitems, hcap, _⟩
      · simp at hlen; have := Nat.two_pow_pos k; omega
      · have hk_eq : k' = k := Classical.byContradiction fun hne => by
          have := hlen'.symm.trans hlen
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;>
            have := Nat.pow_lt_pow_right (by omega : 1 < 2) hlt <;> omega
        subst hk_eq
        obtain ⟨s, l, hs, hl, hem⟩ := exists_probe_empty_group (fxHash key) hk2 hlen hitems hcap
        exact hno_empty s l (by omega) hl hem
  | rem + 1, step, rawPos, hrem, hraw, hno_empty, hno_match_prev => by
      let pos := probeGroupPos (fxHash key) (2 ^ k) step
      let v0 : BitVec 128 := VDec.IR.evalDup8b ((fxState key >>> 57).truncate 32)
      let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
      have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
      have hpos_lt : pos < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      have hb_shape : entries.length = 4 ∨ 8 ≤ entries.length :=
        if hk2' : k = 2 then Or.inl (by subst hk2'; exact hlen)
        else Or.inr (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 3 ≤ k by omega); omega)
      have hctrlBs_len : ctrlBs.length = 2 ^ k + 8 := by
        dsimp only [ctrlBs]; rw [← hlen]
        exact mirrorCtrlBytes_length (List.length_map _) hb_shape
      have hlane_ctrl : ∀ i < 8, VDec.IR.byteLane64 (leWord64 ctrlBs pos) i =
          groupLaneByte entries pos i := fun i hi => by
        change Pure.byteLane64 (leWord64 ctrlBs pos) i = _
        dsimp only [ctrlBs]; rw [← hlen]
        exact byteLane64_leWord64_mirrorCtrlBytes hb_shape (by omega) hi
      let matchMask := VDec.IR.packMask8 (fun i => groupLaneByte entries pos i == h2Tag key)
      let emptyMask := VDec.IR.packMask8 (fun i => groupLaneByte entries pos i == TAG_EMPTY)
      have hmatch_eq :
          BitVec.truncate 64 (evalCmeq8b (BitVec.zeroExtend 128 (leWord64 ctrlBs pos)) v0) &&&
            0x8080808080808080#64 =
          VDec.IR.expandByteMask matchMask &&& 0x8080808080808080#64 := by
        dsimp only [v0]
        rw [VDec.IR.evalCmeq8b_dup8b_eq, fxState_h2Tag_trunc, Pure.truncate64_zeroExtend128]
        exact congrArg (fun x => VDec.IR.expandByteMask x &&& 0x8080808080808080#64)
          (VDec.IR.packMask8_congr fun i hi => by rw [hlane_ctrl i hi])
      have hempty_eq :
          VDec.IR.evalCmeq8b (ctrlWord entries k pos) allFF128 =
            (VDec.IR.expandByteMask emptyMask).zeroExtend 128 := by
        rw [VDec.IR.evalCmeq8b_allFF_eq]
        exact congrArg (fun x => (VDec.IR.expandByteMask x).zeroExtend 128)
          (VDec.IR.packMask8_congr fun i hi => by rw [hlane_ctrl i hi]; rfl)
      have hafter :
          (∀ l < 8, NoMatchAt entries k pos key l) →
          Frame ∗ TableBucketsOwn ctrl entries ∗ ptsTo ctrl .full ctrlBs ⊢
            wpBlock onExit cfg hbContainsKeyIR allocaBase post 5
              [.v128 (ctrlWord entries k pos), .v128 allFF128,
               .i64 (BitVec.ofNat 64 (step * 8)), .i64 (BitVec.ofNat 64 pos),
               .i64 (BitVec.ofNat 64 (2 ^ k - 1)), .i64 ctrl, .v128 v0, .i64 key] tailPost := by
        intro hgroup
        have hno_match_le : ∀ s l : Nat, s ≤ step → l < 8 →
            NoMatchAt entries k (probeGroupPos (fxHash key) (2 ^ k) s) key l :=
          fun s l hs hl =>
            if hlt : s < step then hno_match_prev s l hlt hl
            else (show s = step by omega) ▸ hgroup l hl
        iStart
        wp_steps
        rw [hempty_eq]
        wp_branch
        · intro hem_nz
          dsimp only [evalCond, envGet, Val.as64] at hem_nz
          rw [VDec.IR.evalUmaxv8b_expandByteMask_zext64_bit0] at hem_nz
          have hem_ne : emptyMask ≠ 0#8 := bne_iff_ne.mp hem_nz
          obtain ⟨eLane, heLane_lt, heLane_eq⟩ := packMask8_ne_zero_exists _ hem_ne
          have hnone := cliMapLookup_none_of_probe_empty key hlen hinv href
            heLane_lt (eq_of_beq heLane_eq) hno_empty hno_match_le
          wp_steps
          refine EnvsEntails.conseq_goal VDec.V2.wpTerm_ret ?_
          dsimp only [envGetList, envGet]
          refine EnvsEntails.conseq_goal (hret0 hnone) ?_
          iFrame
        · intro hem_z
          dsimp only [evalCond, envGet, Val.as64] at hem_z
          rw [VDec.IR.evalUmaxv8b_expandByteMask_zext64_bit0] at hem_z
          have hem_zero : emptyMask = 0#8 := by simpa [bne_iff_ne] using hem_z
          wp_steps
          wp_jump
          have hstep8 : BitVec.ofNat 64 (step * 8) + 8#64 = BitVec.ofNat 64 ((step + 1) * 8) :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
          rw [hstep8]
          refine EnvsEntails.conseq_goal
            (hb_contains_key_outer_loop hk2 hk30 hlen hinv href hret0 hret1
              rem (step + 1) (BitVec.ofNat 64 pos + BitVec.ofNat 64 ((step + 1) * 8))
              (by omega) (probeGroupPos_step_succ (fxHash key) hk30 (by omega))
              (fun s l hs hl => by
                by_cases hlt : s < step
                · exact hno_empty s l hlt hl
                · have hs_eq : s = step := by omega
                  subst hs_eq; intro hbad
                  have h0 := (VDec.IR.packMask8_eq_zero_iff _).mp hem_zero l hl
                  rw [hbad, beq_self_eq_true] at h0; cases h0)
              (fun s l hs => hno_match_le s l (by omega))) ?_
          iFrame
      -- Step Block 2: load 8-byte control group & branch on match mask
      let grpBs := AtomSep.Pure.readSlice ctrlBs pos 8
      have hgrp_len : grpBs.length = 8 := by
        simp [grpBs, AtomSep.Pure.readSlice, hctrlBs_len]; omega
      have hfocus_ctrl : ptsTo ctrl .full ctrlBs ⊢
          ptsTo (ctrl + BitVec.ofNat 64 pos) .full grpBs ∗
          (ptsTo (ctrl + BitVec.ofNat 64 pos) .full grpBs -∗ ptsTo ctrl .full ctrlBs) :=
        ptsTo_focus_ro rfl (by omega)
      have hgrp_word : Arm64.word64OfBytesLE grpBs 0 = leWord64 ctrlBs pos :=
        word64OfBytesLE_readSlice_eq ctrlBs pos
      iStart
      iDestruct (hfocus_ctrl) as [hgrp hback_ctrl]
      wp_block
      wp_pure
      wp_pure
      rw [hraw]
      wp_steps
      iCombine hback_ctrl hgrp as hpair_ctrl
      iDestruct (sepImp_mp (ptsTo (ctrl + BitVec.ofNat 64 pos) .full grpBs)
        (ptsTo ctrl .full ctrlBs)) as hctrlBytes
      rw [hgrp_word]
      wp_branch
      · intro hno_m
        have hm_zero : matchMask = 0#8 := by
          dsimp only [evalCond, envGet, Val.asFlags] at hno_m
          rw [conditionHolds_EQ_logicalPState, hmatch_eq] at hno_m
          exact (VDec.IR.expandByteMask_and_msb_eq_zero_iff matchMask).mp (eq_of_beq hno_m)
        refine EnvsEntails.conseq_goal (hafter (fun l hl hgl => by
          exfalso
          have h0 := (VDec.IR.packMask8_eq_zero_iff _).mp hm_zero l hl
          rw [hgl, beq_self_eq_true] at h0; cases h0)) ?_
        iFrame
      · intro hhas_m
        have hm_ne : matchMask ≠ 0#8 := fun hz => by
          dsimp only [evalCond, envGet, Val.asFlags] at hhas_m
          rw [conditionHolds_EQ_logicalPState, hmatch_eq,
              (VDec.IR.expandByteMask_and_msb_eq_zero_iff matchMask).mpr hz] at hhas_m
          simp at hhas_m
        rw [hmatch_eq]
        refine EnvsEntails.conseq_goal
          (hb_contains_key_inner_loop hk30 hlen hpos_lt href hret1 hafter
            256 matchMask matchMask.isLt hm_ne
            (fun l hl hbit => eq_of_beq (by rwa [VDec.IR.packMask8_getLsbD _ hl] at hbit))
            (fun l hl hbit hgl => by
              exfalso
              rw [VDec.IR.packMask8_getLsbD _ hl, hgl, beq_self_eq_true] at hbit
              cases hbit)) ?_
        iFrame

/-- Atom-level contract for `hbContainsKeyAtom` (`hashbrown_contains_key`). -/
theorem hb_contains_key_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr key : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl) :
    AbiCallOk onExit (pl.atomAddr hbContainsKeyAtom.id) ctx
      (hbContainsKeySpec block mapPtr key entries m) := by
  refine VDec.V2.liftFn_abiCallOk_decompiled_noRelocs
    hbContainsKeyAtom hbContainsKeyMachCFG hbContainsKeyHints hbContainsKeyIR
    (.fn2
      (pre := fun x0 x1 => ⌜x0 = mapPtr ∧ x1 = key⌝ ∗ U64MapOwn block mapPtr entries m)
      (post := fun _ _ r0 => ⌜r0 = retOf key m⌝ ∗ U64MapOwn block mapPtr entries m))
    hcode hbContainsKey_decompiled ?_ hbContainsKey_relocs_eq
    (hchkSpec := by dsimp only [CallSpec.fn2]; decide)
  v2_start
  iDestruct H1 as %hx
  rcases hx with ⟨hx0, hx1⟩
  subst a0 a1
  iDestruct (u64MapOwn_open block mapPtr entries m) as
    ⟨%h, %hmeta, ⟨hctrl, hmask, hgl, hitems⟩, hback⟩
  have ⟨_, _, _, hinv, href⟩ := hmeta
  wp_steps
  wp_branch
  · intro hz
    have hitems0 : h.items = 0#64 := by simpa [evalCond, envGet, Val.as64, beq_iff_eq] using hz
    have hlook : cliMapLookup key m = none :=
      cliMapLookup_empty_of_items_zero key ((show h.items.toNat = 0 by rw [hitems0]; rfl) ▸ hinv) href
    wp_steps
    wp_ret
    simp only [retOf, hlook, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    iSplitL []
    · iPureIntro; decide
    · rw [u64MapOwn_open]
      iExists h
      iSplitL []
      · iPureIntro; exact hmeta
      · iFrame
  · intro hnz
    have hitems_ne : h.items ≠ 0#64 := fun h0 => by
      simp [evalCond, Val.as64, h0] at hnz
    obtain ⟨k, hk2, hk30, hlen⟩ :=
      allocated_of_items_ne_zero_ck hinv (fun hz => hitems_ne (BitVec.eq_of_toNat_eq hz))
    let ctrlBs := mirrorCtrlBytes (2 ^ k) (entries.map BucketEntry.ctrlByte)
    iDestruct (tableBackingOwn_allocated block h entries hlen) as
      ⟨%hbp, hblk, hbuckets, hctrlBytes⟩
    wp_steps
    wp_jump
    simp only [hbp.1]
    rw [show ((((((0xa95#64 &&& 0xffffffff0000ffff#64) ||| 0x27220000#64) &&& 0xffff0000ffffffff#64) |||
        0xc1b700000000#64) &&& 0xffffffffffff#64) ||| 0x517c000000000000#64) = 0x517cc1b727220a95#64 from rfl]
    let Frame : SepProp :=
      ptsTo mapPtr .full (leBytes64 h.ctrl) ∗
      ptsTo (mapPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (2 ^ k - 1))) ∗
      ptsTo (mapPtr + 16#64) .full (leBytes64 h.growthLeft) ∗
      ptsTo (mapPtr + 24#64) .full (leBytes64 h.items) ∗
      block (h.ctrl - BitVec.ofNat 64 (16 * 2 ^ k)) (tableAllocBytes (2 ^ k))
    have hpack : Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
        U64MapOwn block mapPtr entries m := by
      rw [u64MapOwn_open]
      iStart
      dsimp only [Frame]
      iDestruct H as [h0 h1 h2 h3 hb]
      iExists h
      iSplitL []
      · iPureIntro; exact hmeta
      · iSplitL [h0 h1 h2 h3]
        · rw [hbp.1]; iFrame
        · rw [tableBackingOwn_allocated block h entries hlen]
          iSplitL []
          · iPureIntro; exact hbp
          · iFrame
    have hret0 : cliMapLookup key m = none →
        Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
          (⌜(match CallSpec.listGetD (List.map abiValOfVal [.i64 0#64]) 0 (AbiVal.gpr 0#64) with
              | AbiVal.gpr v => v
              | AbiVal.simd v => BitVec.truncate 64 v) = retOf key m⌝ ∗
            U64MapOwn block mapPtr entries m) ∗ emp := by
      intro hnone
      simp only [List.map, abiValOfVal, CallSpec.listGetD, retOf, hnone, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, sepConj_emp]
      iStart
      iSplitL []
      · iPureIntro; trivial
      · iApply (hpack); iFrame
    have hret1 : (∃ v', cliMapLookup key m = some v') →
        Frame ∗ TableBucketsOwn h.ctrl entries ∗ ptsTo h.ctrl .full ctrlBs ⊢
          (⌜(match CallSpec.listGetD (List.map abiValOfVal [.i64 1#64]) 0 (AbiVal.gpr 0#64) with
              | AbiVal.gpr v => v
              | AbiVal.simd v => BitVec.truncate 64 v) = retOf key m⌝ ∗
            U64MapOwn block mapPtr entries m) ∗ emp := by
      rintro ⟨v', hsome⟩
      simp only [List.map, abiValOfVal, CallSpec.listGetD, retOf, hsome, Option.isSome_some,
        ↓reduceIte, sepConj_emp]
      iStart
      iSplitL []
      · iPureIntro; trivial
      · iApply (hpack); iFrame
    refine EnvsEntails.conseq_goal
      (hb_contains_key_outer_loop hk2 hk30 hlen hinv href hret0 hret1
        (2 ^ k) 0 (fxHash key) (by omega)
        (by rw [and_two_pow_sub_one_eq _ hk30]; unfold probeGroupPos; simp)
        (fun _ _ hs => by omega) (fun _ _ hs => by omega)) ?_
    dsimp only [Frame]
    iFrame

/-- Symbol-level contract for `hashbrown_contains_key` matching `HashbrownMapOps.contains_key_ok`. -/
@[fn_spec "hashbrown_contains_key"]
theorem hb_contains_key_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (mapPtr k : BitVec 64)
    (entries : List BucketEntry) (m : CliMap)
    (hpl : HashbrownAppPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded hbContainsKeyAtom pl) :
    AbiCallOk onExit (pl.symAddr "hashbrown_contains_key") ctx
      (hbContainsKeySpec block mapPtr k entries m) := by
  rw [hpl.sym_hb_contains]
  exact hb_contains_key_atom_ok block mapPtr k entries m hcode

end CaseStudies.Hashbrown

end
