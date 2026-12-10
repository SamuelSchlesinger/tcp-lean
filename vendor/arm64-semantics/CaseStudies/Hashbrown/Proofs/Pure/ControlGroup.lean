/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import CaseStudies.Hashbrown.Proofs.Pure.Defs

/-!
# Pure 8-Byte NEON Control-Group & Mirror-Slice Algebra (`CaseStudies.Hashbrown.Proofs.Pure.ControlGroup`)

Pure bitvector and list-slice lemmas for `hashbrown` v0.17.1 AArch64 NEON 8-byte control groups
(`Group::WIDTH = 8`):
1. `h2Tag`, `TAG_EMPTY`, `TAG_DELETED`, and `BucketEntry.ctrlByte` sign-bit / bit-0 properties,
2. `mirrorCtrlBytes` 8-byte window reads (`groupLaneByte` and `leWord64`),
3. Pure 8-lane NEON mask operations (`cmeq`, `cmlt #0`, `cmge #0`, `umaxv`), `0x8080808080808080`
   bitmask iteration (`rbit64`, `clz64`, `(m - 1) &&& m`), and `remove` leading/trailing empty
   counts,
4. `set_ctrl(idx, b)` dual-write mirror preservation (`buckets = 4` and `buckets = 2^k ≥ 8`) and
   `rehash_in_place` 8-byte `cmlt + orr #0x80` control conversion.

Imports **only** `ProofLib.Pure` and `CaseStudies.Hashbrown.Proofs.Pure.Defs`.
-/

set_option autoImplicit false

@[expose] public section

namespace CaseStudies.Hashbrown.Pure

/-! ## 1. Control-Tag Byte Properties (`h2Tag`, `TAG_EMPTY`, `TAG_DELETED`) -/

/-- `0x8080808080808080` (`BITMASK_MASK` on AArch64 NEON in `hashbrown` v0.17.1). -/
def BITMASK_MASK : BitVec 64 := 0x8080808080808080#64

theorem fxHash_ushiftRight_57_eq (k : BitVec 64) :
    fxHash k >>> 57 = fxState k >>> 57 := by
  unfold fxHash
  apply BitVec.eq_of_getLsbD_eq
  intro i _hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · rw [BitVec.getLsbD_of_ge (fxState k) (32 + (57 + i)) (by omega)]
    simp
  · rw [BitVec.getLsbD_of_ge (fxState k) (57 + i) (by omega),
        BitVec.getLsbD_of_ge (fxState k) (32 + (57 + i)) (by omega)]
    simp

theorem fxState_ushiftRight_57_eq_zeroExtend (k : BitVec 64) :
    fxState k >>> 57 = (h2Tag k).zeroExtend 64 := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h8 : i < 8
  · simp [hi, h8]
  · rw [BitVec.getLsbD_of_ge (fxState k) (57 + i) (by omega)]
    simp [hi, h8]

@[simp] theorem fxHash_ushiftRight_57_truncate8 (k : BitVec 64) :
    (fxHash k >>> 57).truncate 8 = h2Tag k := by
  rw [fxHash_ushiftRight_57_eq]; rfl

theorem h2Tag_toNat_lt (k : BitVec 64) : (h2Tag k).toNat < 128 := by
  unfold h2Tag
  have hs := (fxState k).isLt
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  omega

@[simp] theorem h2Tag_getLsbD_7 (k : BitVec 64) : (h2Tag k).getLsbD 7 = false := by
  unfold h2Tag
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  simp

@[simp] theorem h2Tag_getElem_7 (k : BitVec 64) : (h2Tag k)[7] = false :=
  h2Tag_getLsbD_7 k

@[simp] theorem h2Tag_msb (k : BitVec 64) : (h2Tag k).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact h2Tag_getLsbD_7 k

theorem h2Tag_ne_tagEmpty (k : BitVec 64) : h2Tag k ≠ TAG_EMPTY := by
  intro h
  have hm := congrArg (fun b => b.getLsbD 7) h
  rw [h2Tag_getLsbD_7] at hm
  exact Bool.false_ne_true hm

theorem h2Tag_ne_tagDeleted (k : BitVec 64) : h2Tag k ≠ TAG_DELETED := by
  intro h
  have hm := congrArg (fun b => b.getLsbD 7) h
  rw [h2Tag_getLsbD_7] at hm
  exact Bool.false_ne_true hm

theorem tagEmpty_ne_tagDeleted : TAG_EMPTY ≠ TAG_DELETED := by decide

@[simp] theorem tagEmpty_getLsbD_7 : TAG_EMPTY.getLsbD 7 = true := by decide
@[simp] theorem tagEmpty_msb : TAG_EMPTY.msb = true := by decide
@[simp] theorem tagEmpty_getLsbD_0 : TAG_EMPTY.getLsbD 0 = true := by decide
@[simp] theorem tagDeleted_getLsbD_7 : TAG_DELETED.getLsbD 7 = true := by decide
@[simp] theorem tagDeleted_msb : TAG_DELETED.msb = true := by decide
@[simp] theorem tagDeleted_getLsbD_0 : TAG_DELETED.getLsbD 0 = false := by decide

@[simp] theorem ctrlByte_getLsbD_7 (e : BucketEntry) :
    e.ctrlByte.getLsbD 7 = e.isSpecial := by
  cases e <;> simp [BucketEntry.ctrlByte, BucketEntry.isSpecial]

@[simp] theorem ctrlByte_msb (e : BucketEntry) :
    e.ctrlByte.msb = e.isSpecial := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact ctrlByte_getLsbD_7 e

@[simp] theorem ctrlByte_eq_tagEmpty_iff (e : BucketEntry) :
    e.ctrlByte = TAG_EMPTY ↔ e = .empty := by
  cases e with
  | empty => simp [BucketEntry.ctrlByte]
  | deleted =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact Ne.symm tagEmpty_ne_tagDeleted
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagEmpty k

@[simp] theorem ctrlByte_eq_tagDeleted_iff (e : BucketEntry) :
    e.ctrlByte = TAG_DELETED ↔ e = .deleted := by
  cases e with
  | empty =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact tagEmpty_ne_tagDeleted
  | deleted => simp [BucketEntry.ctrlByte]
  | full k v =>
    simp only [BucketEntry.ctrlByte, reduceCtorEq, iff_false]
    exact h2Tag_ne_tagDeleted k

theorem isFull_of_ctrlByte_eq_h2Tag {e : BucketEntry} {q : BitVec 64}
    (h : e.ctrlByte = h2Tag q) :
    ∃ k v : BitVec 64, e = .full k v ∧ h2Tag k = h2Tag q := by
  cases e with
  | empty => exact False.elim (h2Tag_ne_tagEmpty q h.symm)
  | deleted => exact False.elim (h2Tag_ne_tagDeleted q h.symm)
  | full k v => exact ⟨k, v, rfl, h⟩

/-- `LDRSB Wt, [Xn, Xm]` followed by `TBZ Wt, #31` tests bit 7 of the loaded byte. -/
@[simp] theorem signExtend32_zeroExtend64_getLsbD_31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
  simp only [show (31 : Nat) < 64 by omega, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_signExtend]
  simp [BitVec.msb_eq_getLsbD_last]

/-- `AND X12, X12, #1` on `LDRSB W12` yields `1` on `.empty` (`0xff`) and `0` on `.deleted` (`0x80`). -/
theorem special_signExtend_and_one {e : BucketEntry} (hs : e.isSpecial = true) :
    ((e.ctrlByte.signExtend 32).zeroExtend 64) &&& 1#64 =
      if e = .empty then 1#64 else 0#64 := by
  cases e with
  | empty => decide
  | deleted => decide
  | full _ _ => simp [BucketEntry.isSpecial] at hs

/-- `AND X12, X12, #1` on `LDRB W12` yields `1` on `.empty` (`0xff`) and `0` on `.deleted` (`0x80`). -/
theorem special_zeroExtend_and_one {e : BucketEntry} (hs : e.isSpecial = true) :
    (e.ctrlByte.zeroExtend 64) &&& 1#64 =
      if e = .empty then 1#64 else 0#64 := by
  cases e with
  | empty => decide
  | deleted => decide
  | full _ _ => simp [BucketEntry.isSpecial] at hs

/-! ## 2. 8-Byte Little-Endian Group Words & `mirrorCtrlBytes` Reads -/

/-- Extract byte lane `lane` (`0 ≤ lane < 8`) from a 64-bit group word. -/
def byteLane64 (w : BitVec 64) (lane : Nat) : BitVec 8 :=
  (w >>> (lane * 8)).truncate 8

/-- Little-endian 64-bit group word read from `bs` at offset `pos` (`LDR Dt, [ctrl, pos]`). -/
abbrev leWord64 (bs : List (BitVec 8)) (pos : Nat) : BitVec 64 :=
  Arm64.word64OfBytesLE bs pos

theorem byteLane64_eq_extractLsb' (w : BitVec 64) (lane : Nat) :
    byteLane64 w lane = w.extractLsb' (lane * 8) 8 := by
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb']

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [Nat.zero_add, hlt, decide_true, Bool.true_and, ↓reduceIte]

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' n m = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hlt
  have hge : ¬ (n + i < n) := by omega
  have hsub : n + i - n = i := by omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  simp only [hlt, decide_true, Bool.true_and, hge, ↓reduceIte, hsub]

private theorem extractLsb'_comp {w : Nat} (v : BitVec w) (s₁ l₁ s₂ l₂ : Nat)
    (h : s₂ + l₂ ≤ l₁) :
    (v.extractLsb' s₁ l₁).extractLsb' s₂ l₂ = v.extractLsb' (s₁ + s₂) l₂ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hl₁ : s₂ + i < l₁ := by omega
  have hassoc : s₁ + (s₂ + i) = s₁ + s₂ + i := by omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  simp only [hi, hl₁, decide_true, Bool.true_and, hassoc]

private theorem extractLsb'_word32_bytes (b3 b2 b1 b0 : BitVec 8) :
    let w := b3 ++ b2 ++ b1 ++ b0
    w.extractLsb' 0 8 = b0 ∧
    w.extractLsb' 8 8 = b1 ∧
    w.extractLsb' 16 8 = b2 ∧
    w.extractLsb' 24 8 = b3 := by
  dsimp only
  have h0 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 0 8 = b0 :=
    extractLsb'_append_lo (b3 ++ b2 ++ b1) b0
  have htop24 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 24 = b3 ++ b2 ++ b1 :=
    extractLsb'_append_hi (b3 ++ b2 ++ b1) b0
  have h8 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 8 8 = b1 := by
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 0 8 (by omega), htop24]
    exact extractLsb'_append_lo (b3 ++ b2) b1
  have htop16 : (b3 ++ b2 ++ b1).extractLsb' 8 16 = b3 ++ b2 :=
    extractLsb'_append_hi (b3 ++ b2) b1
  have h16 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 16 8 = b2 := by
    change (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 + 8) 8 = b2
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 8 8 (by omega), htop24,
        ← extractLsb'_comp (b3 ++ b2 ++ b1) 8 16 0 8 (by omega), htop16]
    exact extractLsb'_append_lo b3 b2
  have h24 : (b3 ++ b2 ++ b1 ++ b0).extractLsb' 24 8 = b3 := by
    change (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 + 16) 8 = b3
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1 ++ b0) 8 24 16 8 (by omega), htop24]
    change (b3 ++ b2 ++ b1).extractLsb' (8 + 8) 8 = b3
    rw [← extractLsb'_comp (b3 ++ b2 ++ b1) 8 16 8 8 (by omega), htop16]
    exact extractLsb'_append_hi b3 b2
  exact ⟨h0, h8, h16, h24⟩

theorem byteLane64_leWord64 (bs : List (BitVec 8)) (pos : Nat) {lane : Nat} (hlane : lane < 8) :
    byteLane64 (leWord64 bs pos) lane = bs.getD (pos + lane) 0#8 := by
  rw [byteLane64_eq_extractLsb']
  unfold leWord64 Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  let lo := (bs.getD (pos + 3) 0#8) ++ (bs.getD (pos + 2) 0#8) ++
            (bs.getD (pos + 1) 0#8) ++ (bs.getD pos 0#8)
  let hi := (bs.getD (pos + 4 + 3) 0#8) ++ (bs.getD (pos + 4 + 2) 0#8) ++
            (bs.getD (pos + 4 + 1) 0#8) ++ (bs.getD (pos + 4) 0#8)
  change (hi ++ lo).extractLsb' (lane * 8) 8 = bs.getD (pos + lane) 0#8
  have hlo32 : (hi ++ lo).extractLsb' 0 32 = lo := extractLsb'_append_lo hi lo
  have hhi32 : (hi ++ lo).extractLsb' 32 32 = hi := extractLsb'_append_hi hi lo
  obtain ⟨hl0, hl1, hl2, hl3⟩ := extractLsb'_word32_bytes
    (bs.getD (pos + 3) 0#8) (bs.getD (pos + 2) 0#8) (bs.getD (pos + 1) 0#8) (bs.getD pos 0#8)
  obtain ⟨hh0, hh1, hh2, hh3⟩ := extractLsb'_word32_bytes
    (bs.getD (pos + 4 + 3) 0#8) (bs.getD (pos + 4 + 2) 0#8)
    (bs.getD (pos + 4 + 1) 0#8) (bs.getD (pos + 4) 0#8)
  match lane, hlane with
  | 0, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 0 8 (by omega), hlo32]
    exact hl0
  | 1, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 8 8 (by omega), hlo32]
    exact hl1
  | 2, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 16 8 (by omega), hlo32]
    exact hl2
  | 3, _ =>
    rw [← extractLsb'_comp (hi ++ lo) 0 32 24 8 (by omega), hlo32]
    exact hl3
  | 4, _ =>
    change (hi ++ lo).extractLsb' (32 + 0) 8 = bs.getD (pos + 4) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 0 8 (by omega), hhi32]
    exact hh0
  | 5, _ =>
    change (hi ++ lo).extractLsb' (32 + 8) 8 = bs.getD (pos + 5) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 8 8 (by omega), hhi32]
    have hp : pos + 4 + 1 = pos + 5 := by omega
    rwa [hp] at hh1
  | 6, _ =>
    change (hi ++ lo).extractLsb' (32 + 16) 8 = bs.getD (pos + 6) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 16 8 (by omega), hhi32]
    have hp : pos + 4 + 2 = pos + 6 := by omega
    rwa [hp] at hh2
  | 7, _ =>
    change (hi ++ lo).extractLsb' (32 + 24) 8 = bs.getD (pos + 7) 0#8
    rw [← extractLsb'_comp (hi ++ lo) 32 32 24 8 (by omega), hhi32]
    have hp : pos + 4 + 3 = pos + 7 := by omega
    rwa [hp] at hh3

@[simp] theorem leWord64_replicate_tagEmpty :
    leWord64 (List.replicate 8 TAG_EMPTY) 0 = 0xffffffffffffffff#64 := by decide

theorem mirrorCtrlBytes_length {buckets : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) :
    (mirrorCtrlBytes buckets primary).length = buckets + 8 := by
  unfold mirrorCtrlBytes
  rcases hb with rfl | hb8
  · simp [hp]
  · have hne : buckets ≠ 4 := by omega
    simp [hne, hp]; omega

theorem groupLaneByte_of_ge_eight {entries : List BucketEntry} {pos lane : Nat}
    (hb : 8 ≤ entries.length) :
    groupLaneByte entries pos lane =
      (entries[(pos + lane) % entries.length]'(Nat.mod_lt _ (by omega))).ctrlByte := by
  unfold groupLaneByte
  have hne : entries.length ≠ 4 := by omega
  have hlt : (pos + lane) % entries.length < entries.length := Nat.mod_lt _ (by omega)
  simp [hne, List.getElem?_eq_getElem hlt]

theorem groupLaneByte_of_four_pad {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4) (hlo : 4 ≤ pos + lane) (hhi : pos + lane < 8) :
    groupLaneByte entries pos lane = TAG_EMPTY := by
  unfold groupLaneByte
  simp [hb, hlo, hhi]

theorem groupLaneByte_of_four_bucket {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4) (hpad : ¬ (4 ≤ pos + lane ∧ pos + lane < 8)) :
    groupLaneByte entries pos lane =
      (entries[(pos + lane) % 4]'(by omega)).ctrlByte := by
  unfold groupLaneByte
  have hlt4 : (pos + lane) % 4 < entries.length := by omega
  simp only [hb, hpad, and_false, ↓reduceIte]
  rw [List.getElem?_eq_getElem hlt4]
  rfl

theorem mirrorCtrlBytes_getElem_groupLaneByte {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 8) :
    (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte))[pos + lane]'(by
      rw [mirrorCtrlBytes_length (by simp) hb]; omega) =
      groupLaneByte entries pos lane := by
  let primary := entries.map BucketEntry.ctrlByte
  have hp : primary.length = entries.length := List.length_map _
  rcases hb with hb4 | hb8
  · by_cases hlt4 : pos + lane < 4
    · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
      rw [groupLaneByte_of_four_bucket hb4 hn]
      unfold mirrorCtrlBytes
      simp only [hb4, ↓reduceIte]
      have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp, hb4]; omega
      have h2 : pos + lane < primary.length := by simp [hp, hb4]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      have hmod : (pos + lane) % 4 = pos + lane := Nat.mod_eq_of_lt hlt4
      simp only [primary, List.getElem_map, hmod]
    · by_cases hlt8 : pos + lane < 8
      · rw [groupLaneByte_of_four_pad hb4 (by omega) hlt8]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp, hb4]; omega
        have h2 : primary.length ≤ pos + lane := by simp [hp, hb4]; omega
        rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_replicate]
      · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
        rw [groupLaneByte_of_four_bucket hb4 hn]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have hge : (primary ++ List.replicate 4 TAG_EMPTY).length ≤ pos + lane := by simp [hp, hb4]; omega
        rw [List.getElem_append_right hge]
        simp only [primary, List.getElem_map]
        congr 2
        simp only [List.length_append, List.length_map, List.length_replicate, hb4]
        omega
  · have hne : entries.length ≠ 4 := by omega
    rw [groupLaneByte_of_ge_eight hb8]
    unfold mirrorCtrlBytes
    simp only [hne, ↓reduceIte]
    by_cases hlt : pos + lane < entries.length
    · have hmod : (pos + lane) % entries.length = pos + lane := Nat.mod_eq_of_lt hlt
      have hp_lt : pos + lane < primary.length := by omega
      rw [List.getElem_append_left hp_lt]
      simp only [primary, List.getElem_map, hmod]
    · have hge : primary.length ≤ pos + lane := by omega
      have hmod : (pos + lane) % entries.length = pos + lane - entries.length := by
        have hsplit : pos + lane = (pos + lane - entries.length) + entries.length := by omega
        conv => lhs; rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_append_right hge]
      simp only [List.getElem_take, primary, List.getElem_map, hp, hmod]

theorem byteLane64_leWord64_mirrorCtrlBytes {entries : List BucketEntry} {pos lane : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length)
    (hpos : pos < entries.length) (hlane : lane < 8) :
    byteLane64 (leWord64 (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)) pos) lane =
      groupLaneByte entries pos lane := by
  rw [byteLane64_leWord64 _ _ hlane]
  have hlen : (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length =
      entries.length + 8 := mirrorCtrlBytes_length (List.length_map _) hb
  have hlt : pos + lane < (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length := by
    omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hlane

theorem readSlice_mirrorCtrlBytes_eq {entries : List BucketEntry} {pos : Nat}
    (hb : entries.length = 4 ∨ 8 ≤ entries.length) (hpos : pos < entries.length) :
    AtomSep.Pure.readSlice (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)) pos 8 =
      (List.range 8).map (groupLaneByte entries pos) := by
  have hlen : (mirrorCtrlBytes entries.length (entries.map BucketEntry.ctrlByte)).length =
      entries.length + 8 := mirrorCtrlBytes_length (List.length_map _) hb
  apply List.ext_getElem
  · rw [AtomSep.Pure.readSlice_length (by omega)]; simp
  · intro i hi1 _hi2
    rw [AtomSep.Pure.readSlice_length (by omega)] at hi1
    simp only [AtomSep.Pure.readSlice, List.getElem_take, List.getElem_drop,
               List.getElem_map, List.getElem_range]
    exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hi1

/-! ## 3. Pure 8-Lane NEON & Bitmask Evaluators (`cmeq`, `cmlt`, `cmge`, `umaxv`, `rbit`, `clz`) -/

/-- Pure 64-bit bit-reverse (`RBIT Xd, Xn`, identical loop structure to `Arm64.reverseBits`). -/
def rbit64 (bv : BitVec 64) : BitVec 64 :=
  Id.run do
    let mut acc : BitVec 64 := 0
    for i in [0:64] do
      if bv.getLsbD i then
        acc := acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))
    return acc

/-- Pure 64-bit count-leading-zeros (`CLZ Xd, Xn`, identical recursion to `Arm64.countLeadingZeros`). -/
def clz64 (bv : BitVec 64) : Nat :=
  let rec loop (k : Nat) : Nat :=
    match k with
    | 0 => 64
    | k' + 1 =>
      if bv.getLsbD k' then 64 - 1 - k'
      else loop k'
  loop 64

/-- Pure 8-bit count-leading-zeros (`0..8`) for 8-lane summary masks. -/
def clz8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 7 then 0
  else if m8.getLsbD 6 then 1
  else if m8.getLsbD 5 then 2
  else if m8.getLsbD 4 then 3
  else if m8.getLsbD 3 then 4
  else if m8.getLsbD 2 then 5
  else if m8.getLsbD 1 then 6
  else if m8.getLsbD 0 then 7
  else 8

/-- Lowest set bit (`0..7`) of an 8-bit lane mask, or `8` when `m8 = 0#8`. -/
def lowestSetBit8 (m8 : BitVec 8) : Nat :=
  if m8.getLsbD 0 then 0
  else if m8.getLsbD 1 then 1
  else if m8.getLsbD 2 then 2
  else if m8.getLsbD 3 then 3
  else if m8.getLsbD 4 then 4
  else if m8.getLsbD 5 then 5
  else if m8.getLsbD 6 then 6
  else if m8.getLsbD 7 then 7
  else 8

/-- Pack 8 booleans (`b7` MSB .. `b0` LSB) into an 8-bit mask. -/
def mkByte8 (b7 b6 b5 b4 b3 b2 b1 b0 : Bool) : BitVec 8 :=
  BitVec.ofBool b7 ++ BitVec.ofBool b6 ++
  BitVec.ofBool b5 ++ BitVec.ofBool b4 ++
  BitVec.ofBool b3 ++ BitVec.ofBool b2 ++
  BitVec.ofBool b1 ++ BitVec.ofBool b0

/-- Pack a lane predicate `0..7 → Bool` into an 8-bit mask (`bit i = pred i`). -/
def packMask8 (pred : Nat → Bool) : BitVec 8 :=
  mkByte8 (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)

/-- Expand an 8-bit lane mask to 8 bytes of `0xff` / `0x00` (`cmeq` / `cmlt` / `cmge` output). -/
def expandByteMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0xff#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0xff#8 else 0x00#8)

/-- Expand an 8-bit lane mask to 8 bytes of `0x80` / `0x00` (`& 0x8080808080808080` `BitMask`). -/
def expandHighBitMask (m8 : BitVec 8) : BitVec 64 :=
  (if m8.getLsbD 7 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 6 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 5 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 4 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 3 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 2 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 1 then 0x80#8 else 0x00#8) ++
  (if m8.getLsbD 0 then 0x80#8 else 0x00#8)

/-- Pure unary SIMD lane mapper (identical body to `Arm64.mapSimdLanes`). -/
def pureMapSimdLanes (q : Bool) (esize : Nat) (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let lane := (v >>> (i * esize)) &&& mask
      let outLane := (f lane) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure binary SIMD lane zipper (identical body to `Arm64.zipSimdLanes`). -/
def pureZipSimdLanes (q : Bool) (esize : Nat) (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) : BitVec 128 :=
  let totalBits := if q then 128 else 64
  let numLanes := totalBits / esize
  let mask : BitVec 128 := (1#128 <<< esize) - 1#128
  Id.run do
    let mut acc : BitVec 128 := 0#128
    for i in [0:numLanes] do
      let a := (vn >>> (i * esize)) &&& mask
      let b := (vm >>> (i * esize)) &&& mask
      let outLane := (f a b) &&& mask
      acc := acc ||| (outLane <<< (i * esize))
    return acc

/-- Pure 128-bit `CMLT Vd.8B, Vn.8B, #0` (identical body to `SimdStep.evalCmltZero8b`). -/
def pureCmltZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `CMGE Vd.8B, Vn.8B, #0` (identical body to `SimdStep.evalCmgeZero8b`). -/
def pureCmgeZero8b (vn : BitVec 128) : BitVec 128 :=
  pureMapSimdLanes false 8 vn (fun a => if !a.getLsbD 7 then 0xff#128 else 0#128)

/-- Pure 128-bit `UMAXV Bd, Vn.8B` (identical body to `SimdStep.evalUmaxv8b`). -/
def pureUmaxv8b (vn : BitVec 128) : BitVec 128 :=
  Id.run do
    let mut cur : BitVec 128 := 0#128
    for i in [0:8] do
      let lane := (vn >>> (i * 8)) &&& 0xff#128
      if BitVec.ult cur lane then
        cur := lane
    return cur

private theorem mkByte8_getLsbD_fin :
    ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 0 = b0 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 1 = b1 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 2 = b2 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 3 = b3 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 4 = b4 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 5 = b5 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 6 = b6 ∧
      (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0).getLsbD 7 = b7 := by decide

private theorem mkByte8_surj (m8 : BitVec 8) :
    m8 = mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
                 (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) := by
  have h := mkByte8_getLsbD_fin
    (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
    (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  match i, hi with
  | 0, _ => exact h.1.symm
  | 1, _ => exact h.2.1.symm
  | 2, _ => exact h.2.2.1.symm
  | 3, _ => exact h.2.2.2.1.symm
  | 4, _ => exact h.2.2.2.2.1.symm
  | 5, _ => exact h.2.2.2.2.2.1.symm
  | 6, _ => exact h.2.2.2.2.2.2.1.symm
  | 7, _ => exact h.2.2.2.2.2.2.2.symm

theorem packMask8_getLsbD (pred : Nat → Bool) {i : Nat} (hi : i < 8) :
    (packMask8 pred).getLsbD i = pred i := by
  have h := mkByte8_getLsbD_fin
    (pred 7) (pred 6) (pred 5) (pred 4) (pred 3) (pred 2) (pred 1) (pred 0)
  unfold packMask8
  match i, hi with
  | 0, _ => exact h.1
  | 1, _ => exact h.2.1
  | 2, _ => exact h.2.2.1
  | 3, _ => exact h.2.2.2.1
  | 4, _ => exact h.2.2.2.2.1
  | 5, _ => exact h.2.2.2.2.2.1
  | 6, _ => exact h.2.2.2.2.2.2.1
  | 7, _ => exact h.2.2.2.2.2.2.2

theorem packMask8_eq_zero_iff (pred : Nat → Bool) :
    packMask8 pred = 0#8 ↔ ∀ i : Nat, i < 8 → pred i = false := by
  constructor
  · intro h i hi
    have hb := congrArg (fun x => x.getLsbD i) h
    simpa [packMask8_getLsbD pred hi] using hb
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [packMask8_getLsbD pred hi, h i hi]
    simp

theorem packMask8_ne_zero_iff (pred : Nat → Bool) :
    packMask8 pred ≠ 0#8 ↔ ∃ i : Nat, i < 8 ∧ pred i = true := by
  constructor
  · intro hne
    exact Classical.byContradiction fun hall =>
      hne ((packMask8_eq_zero_iff pred).mpr fun i hi =>
        match hp : pred i with
        | false => rfl
        | true => False.elim (hall ⟨i, hi, hp⟩))
  · rintro ⟨i, hi, hp⟩ h0
    have hf := (packMask8_eq_zero_iff pred).mp h0 i hi
    rw [hp] at hf
    exact Bool.noConfusion hf

@[simp] theorem expandByteMask_and_bitmask (m8 : BitVec 8) :
    expandByteMask m8 &&& BITMASK_MASK = expandHighBitMask m8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) &&& BITMASK_MASK =
        expandHighBitMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem expandByteMask_eq_zero_iff (m8 : BitVec 8) :
    expandByteMask m8 = 0#64 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) = 0#64) ↔
        (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 = 0#8) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem expandHighBitMask_eq_zero_iff (m8 : BitVec 8) :
    expandHighBitMask m8 = 0#64 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      (expandHighBitMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) = 0#64) ↔
        (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0 = 0#8) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

private theorem pureMapSimdLanes_false8_unroll (v : BitVec 128) (f : BitVec 128 → BitVec 128) :
    pureMapSimdLanes false 8 v f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) := ((f ((v >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureMapSimdLanes false 8 v f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let lane := (v >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f lane) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureMapSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem pureZipSimdLanes_false8_unroll (vn vm : BitVec 128)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    pureZipSimdLanes false 8 vn vm f =
      let m : BitVec 128 := 0xff#128
      let laneOut (i : Nat) :=
        ((f ((vn >>> (i * 8)) &&& m) ((vm >>> (i * 8)) &&& m)) &&& m) <<< (i * 8)
      (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
          laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7) := by
  have h8 : pureZipSimdLanes false 8 vn vm f =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i acc =>
        let a := (vn >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let b := (vm >>> (i * 8)) &&& ((1#128 <<< 8) - 1#128)
        let outLane := (f a b) &&& ((1#128 <<< 8) - 1#128)
        Pure.pure (ForInStep.yield (acc ||| (outLane <<< (i * 8)))))) := by
    unfold pureZipSimdLanes
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
    rfl
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  rw [h8]
  simp only [hm, List.range'_succ, List.range'_zero, List.forIn_cons, List.forIn_nil,
             Id.run, pure, Pure.pure, bind, Bind.bind, BitVec.zero_or]

private theorem lane128_of_zeroExtend64 (w : BitVec 64) {i : Nat} (hi : i < 8) :
    ((w.zeroExtend 128) >>> (i * 8)) &&& 0xff#128 = (byteLane64 w i).zeroExtend 128 := by
  have _ := hi
  unfold byteLane64
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.zeroExtend_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases hj8 : j < 8
  · have h8_128 : (0xff#128).getLsbD j = true := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    have hadd : i * 8 + j < 128 := by omega
    simp only [hj, hj8, hadd, h8_128, decide_true, Bool.true_and, Bool.and_true]
  · have h8_128 : (0xff#128).getLsbD j = false := by
      have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hj, hj8]
    simp only [hj, hj8, h8_128, decide_false, Bool.false_and, Bool.and_false]

private theorem or_lanes_eq_expandByteMask (p0 p1 p2 p3 p4 p5 p6 p7 : Bool) :
    let f (b : Bool) (sh : Nat) : BitVec 128 :=
      (((if b then 0xff#128 else 0#128) &&& 0xff#128) <<< sh)
    (((((((f p0 0 ||| f p1 8) ||| f p2 16) ||| f p3 24) |||
        f p4 32) ||| f p5 40) ||| f p6 48) ||| f p7 56) =
      (expandByteMask (mkByte8 p7 p6 p5 p4 p3 p2 p1 p0)).zeroExtend 128 := by
  revert p0 p1 p2 p3 p4 p5 p6 p7
  decide +kernel

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `DUP Vm.8B, tag` produces `expandByteMask` of lane equality. -/
theorem cmeq_dup8b_eq_expandByteMask (w : BitVec 64) (tag : BitVec 8) :
    let dupTag := pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)
    pureZipSimdLanes false 8 (w.zeroExtend 128) dupTag
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == tag))).zeroExtend 128 := by
  dsimp only
  have hdup_lane : ∀ i : Nat, i < 8 →
      ((pureMapSimdLanes false 8 0#128 (fun _ => tag.zeroExtend 128)) >>> (i * 8)) &&& 0xff#128 =
        tag.zeroExtend 128 := by
    have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
        let t := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
        let m : BitVec 128 := 0xff#128
        let laneOut (k : Nat) := ((t.zeroExtend 128) &&& m) <<< (k * 8)
        let d := (((((((laneOut 0 ||| laneOut 1) ||| laneOut 2) ||| laneOut 3) |||
                     laneOut 4) ||| laneOut 5) ||| laneOut 6) ||| laneOut 7)
        ((d >>> 0) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 8) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 16) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 24) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 32) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 40) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 48) &&& 0xff#128 = t.zeroExtend 128) ∧
        ((d >>> 56) &&& 0xff#128 = t.zeroExtend 128) := by decide +kernel
    intro i hi
    rw [pureMapSimdLanes_false8_unroll, mkByte8_surj tag]
    have h := aux (tag.getLsbD 7) (tag.getLsbD 6) (tag.getLsbD 5) (tag.getLsbD 4)
      (tag.getLsbD 3) (tag.getLsbD 2) (tag.getLsbD 1) (tag.getLsbD 0)
    match i, hi with
    | 0, _ => exact h.1
    | 1, _ => exact h.2.1
    | 2, _ => exact h.2.2.1
    | 3, _ => exact h.2.2.2.1
    | 4, _ => exact h.2.2.2.2.1
    | 5, _ => exact h.2.2.2.2.2.1
    | 6, _ => exact h.2.2.2.2.2.2.1
    | 7, _ => exact h.2.2.2.2.2.2.2
  have hbeq128 : ∀ x y : BitVec 8, (x.zeroExtend 128 == y.zeroExtend 128) = (x == y) := by
    intro x y
    cases hxy : (x == y) with
    | true =>
      rw [eq_of_beq hxy]; simp
    | false =>
      have hne : x ≠ y := fun he => by simp [he] at hxy
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hdup_lane 0 (by omega), hdup_lane 1 (by omega), hdup_lane 2 (by omega), hdup_lane 3 (by omega),
    hdup_lane 4 (by omega), hdup_lane 5 (by omega), hdup_lane 6 (by omega), hdup_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMEQ Vd.8B, Vn.8B, Vm.8B` against `MOVI Vm.2D, #0xffffffffffffffff` (`TAG_EMPTY = 0xff`). -/
theorem cmeq_allOnes8b_eq_expandByteMask (w : BitVec 64) (allOnes : BitVec 128)
    (hall : allOnes.truncate 64 = 0xffffffffffffffff#64) :
    pureZipSimdLanes false 8 (w.zeroExtend 128) allOnes
      (fun a b =>
        let cond := if true then a == b else (a &&& b) != 0#128
        if cond then (1#128 <<< 8) - 1#128 else 0#128) =
      (expandByteMask (packMask8 (fun i => byteLane64 w i == TAG_EMPTY))).zeroExtend 128 := by
  have hb_lane : ∀ i : Nat, i < 8 → ((allOnes >>> (i * 8)) &&& 0xff#128) = TAG_EMPTY.zeroExtend 128 := by
    intro i hi
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth]
    by_cases hj8 : j < 8
    · have hlt64 : i * 8 + j < 64 := by omega
      have hbit := congrArg (fun v => v.getLsbD (i * 8 + j)) hall
      rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth] at hbit
      simp only [hlt64, decide_true, Bool.true_and] at hbit
      have h1 : (0xffffffffffffffff#64).getLsbD (i * 8 + j) = true := by
        have heq : (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hlt64]
      have h2 : (0xff#128).getLsbD j = true := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = true := by
        have heq : TAG_EMPTY = BitVec.allOnes 8 := rfl
        rw [heq, BitVec.getLsbD_allOnes]; simp [hj8]
      rw [h1] at hbit
      simp only [hj, hbit, h2, h3, decide_true, Bool.true_and]
    · have h2 : (0xff#128).getLsbD j = false := by
        have heq : (0xff#128 : BitVec 128) = (BitVec.allOnes 8).setWidth 128 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]; simp [hj, hj8]
      have h3 : TAG_EMPTY.getLsbD j = false := BitVec.getLsbD_of_ge TAG_EMPTY j (by omega)
      simp only [hj, h2, h3, Bool.and_false]
  have hbeq128 : ∀ x : BitVec 8, (x.zeroExtend 128 == TAG_EMPTY.zeroExtend 128) = (x == TAG_EMPTY) := by
    intro x
    cases hx : (x == TAG_EMPTY) with
    | true => rw [eq_of_beq hx]; simp
    | false =>
      have hne : x ≠ TAG_EMPTY := fun he => by simp [he] at hx
      apply beq_false_of_ne
      intro he128
      apply hne
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hbit := congrArg (fun v => v.getLsbD j) he128
      simpa [BitVec.zeroExtend_eq_setWidth, hj, show j < 128 by omega] using hbit
  rw [pureZipSimdLanes_false8_unroll]
  dsimp only [↓reduceIte]
  have hm : (1#128 <<< 8) - 1#128 = 0xff#128 := rfl
  simp only [hm,
    lane128_of_zeroExtend64 w (by omega : 0 < 8), lane128_of_zeroExtend64 w (by omega : 1 < 8),
    lane128_of_zeroExtend64 w (by omega : 2 < 8), lane128_of_zeroExtend64 w (by omega : 3 < 8),
    lane128_of_zeroExtend64 w (by omega : 4 < 8), lane128_of_zeroExtend64 w (by omega : 5 < 8),
    lane128_of_zeroExtend64 w (by omega : 6 < 8), lane128_of_zeroExtend64 w (by omega : 7 < 8),
    hb_lane 0 (by omega), hb_lane 1 (by omega), hb_lane 2 (by omega), hb_lane 3 (by omega),
    hb_lane 4 (by omega), hb_lane 5 (by omega), hb_lane 6 (by omega), hb_lane 7 (by omega),
    hbeq128]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMLT Vd.8B, Vn.8B, #0` produces `expandByteMask` of lane sign-bits (`isSpecial`). -/
theorem pureCmltZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmltZero8b vn =
      (expandByteMask (packMask8 (fun i => (byteLane64 (vn.truncate 64) i).getLsbD 7))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmltZero8b
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

/-- `CMGE Vd.8B, Vn.8B, #0` produces `expandByteMask` of clear sign-bits (`isFull`). -/
theorem pureCmgeZero8b_eq_expandByteMask (vn : BitVec 128) :
    pureCmgeZero8b vn =
      (expandByteMask (packMask8 (fun i => !(byteLane64 (vn.truncate 64) i).getLsbD 7))).zeroExtend 128 := by
  have ha_lane : ∀ i : Nat, i < 8 →
      (((vn >>> (i * 8)) &&& 0xff#128).getLsbD 7) =
        (byteLane64 (vn.truncate 64) i).getLsbD 7 := by
    intro i hi
    unfold byteLane64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
        BitVec.truncate_eq_setWidth, BitVec.truncate_eq_setWidth,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    have hlt64 : i * 8 + 7 < 64 := by omega
    have h7 : (0xff#128).getLsbD 7 = true := by decide
    simp only [hlt64, h7, show (7 : Nat) < 8 by omega, decide_true, Bool.true_and, Bool.and_true]
  unfold pureCmgeZero8b
  rw [pureMapSimdLanes_false8_unroll]
  dsimp only
  rw [ha_lane 0 (by omega), ha_lane 1 (by omega), ha_lane 2 (by omega), ha_lane 3 (by omega),
      ha_lane 4 (by omega), ha_lane 5 (by omega), ha_lane 6 (by omega), ha_lane 7 (by omega)]
  exact or_lanes_eq_expandByteMask _ _ _ _ _ _ _ _

@[simp] theorem truncate64_zeroExtend128 (v : BitVec 64) :
    (v.zeroExtend 128).truncate 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  simp only [hi, show i < 128 by omega, decide_true, Bool.true_and]

private theorem pureUmaxv8b_eq_range' (vn : BitVec 128) :
    pureUmaxv8b vn =
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) := by
  unfold pureUmaxv8b
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

private theorem rbit64_eq_range' (bv : BitVec 64) :
    rbit64 bv =
      Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc))) := by
  unfold rbit64
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure]
  rfl

/-- `UMAXV Bd, Vn.8B` on an `expandByteMask` returns `0xff#128` iff `m8 ≠ 0#8`, else `0#128`. -/
@[simp] theorem pureUmaxv8b_expandByteMask (m8 : BitVec 8) :
    pureUmaxv8b ((expandByteMask m8).zeroExtend 128) =
      if m8 == 0#8 then 0#128 else 0xff#128 := by
  rw [pureUmaxv8b_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let vn := (expandByteMask m).zeroExtend 128
      Id.run (forIn (List.range' 0 8 1) 0#128 (fun i cur =>
        let lane := (vn >>> (i * 8)) &&& 0xff#128
        if BitVec.ult cur lane then
          Pure.pure (ForInStep.yield lane)
        else
          Pure.pure (ForInStep.yield cur))) =
        if m == 0#8 then 0#128 else 0xff#128 := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

/-- `TBNZ W12, #0` after `UMAXV B2, V2.8B; FMOV W12, S2` tests `m8 ≠ 0#8`. -/
theorem umaxv_expandByteMask_bit0_iff (m8 : BitVec 8) :
    (((pureUmaxv8b ((expandByteMask m8).zeroExtend 128)).truncate 32).zeroExtend 64).getLsbD 0 = true ↔
      m8 ≠ 0#8 := by
  rw [pureUmaxv8b_expandByteMask]
  cases hm : (m8 == 0#8)
  · have hne : m8 ≠ 0#8 := fun h => by simp [h] at hm
    simp [hne]
  · rw [eq_of_beq hm]
    simp

/-! ### Bitmask Iteration & Leading/Trailing Zero Identities (8-`Bool` Kernel-Checked) -/

@[simp] theorem clz64_rbit64_expandHighBitMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandHighBitMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [rbit64_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let bv := expandHighBitMask m
      let rb := Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc)))
      (BitVec.ofNat 64 (clz64 rb)) >>> 3 =
        BitVec.ofNat 64 (lowestSetBit8 m) := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz64_rbit64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (rbit64 (expandByteMask m8)))) >>> 3 =
      BitVec.ofNat 64 (lowestSetBit8 m8) := by
  rw [rbit64_eq_range']
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      let bv := expandByteMask m
      let rb := Id.run (forIn (List.range' 0 64 1) 0#64 (fun i acc =>
        if bv.getLsbD i then
          Pure.pure (ForInStep.yield (acc ||| (BitVec.ofNat 64 1 <<< (64 - 1 - i))))
        else
          Pure.pure (ForInStep.yield acc)))
      (BitVec.ofNat 64 (clz64 rb)) >>> 3 =
        BitVec.ofNat 64 (lowestSetBit8 m) := by decide +kernel
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz64_expandByteMask_shr3 (m8 : BitVec 8) :
    (BitVec.ofNat 64 (clz64 (expandByteMask m8))) >>> 3 =
      BitVec.ofNat 64 (clz8 m8) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      (BitVec.ofNat 64 (clz64 (expandByteMask m))) >>> 3 =
        BitVec.ofNat 64 (clz8 m) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clearLowest_expandHighBitMask (m8 : BitVec 8) :
    (expandHighBitMask m8 - 1#64) &&& expandHighBitMask m8 =
      expandHighBitMask ((m8 - 1#8) &&& m8) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      (expandHighBitMask m - 1#64) &&& expandHighBitMask m =
        expandHighBitMask ((m - 1#8) &&& m) := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem lowestSetBit8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    lowestSetBit8 m8 < 8 ∧
    m8.getLsbD (lowestSetBit8 m8) = true ∧
    (∀ j : Nat, j < lowestSetBit8 m8 → m8.getLsbD j = false) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      lowestSetBit8 m < 8 ∧
      m.getLsbD (lowestSetBit8 m) = true ∧
      (∀ j : Fin 8, j.val < lowestSetBit8 m → m.getLsbD j.val = false) := by decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2, h3⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2 h3
  exact ⟨h1, h2, fun j hj => h3 ⟨j, by omega⟩ hj⟩

@[simp] theorem lowestSetBit8_zero : lowestSetBit8 0#8 = 8 := by decide

theorem lowestSetBit8_le_eight (m8 : BitVec 8) : lowestSetBit8 m8 ≤ 8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      lowestSetBit8 (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ≤ 8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem lowestSetBit8_eq_eight_iff (m8 : BitVec 8) :
    lowestSetBit8 m8 = 8 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      lowestSetBit8 m = 8 ↔ m = 0#8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem clearLowest8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    ((m8 - 1#8) &&& m8).toNat < m8.toNat ∧
    ∀ i : Nat, i < 8 →
      ((m8 - 1#8) &&& m8).getLsbD i = (decide (i ≠ lowestSetBit8 m8) && m8.getLsbD i) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      ((m - 1#8) &&& m).toNat < m.toNat ∧
      ∀ i : Fin 8,
        ((m - 1#8) &&& m).getLsbD i.val = (decide (i.val ≠ lowestSetBit8 m) && m.getLsbD i.val) := by
    decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2
  exact ⟨h1, fun i hi => h2 ⟨i, hi⟩⟩

theorem clz8_le_eight (m8 : BitVec 8) : clz8 m8 ≤ 8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      clz8 (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ≤ 8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

@[simp] theorem clz8_zero : clz8 0#8 = 8 := by decide

theorem clz8_eq_eight_iff (m8 : BitVec 8) :
    clz8 m8 = 8 ↔ m8 = 0#8 := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      clz8 m = 8 ↔ m = 0#8 := by decide
  rw [mkByte8_surj m8]
  exact aux _ _ _ _ _ _ _ _

theorem clz8_spec {m8 : BitVec 8} (hne : m8 ≠ 0#8) :
    clz8 m8 < 8 ∧
    m8.getLsbD (7 - clz8 m8) = true ∧
    (∀ j : Nat, j < clz8 m8 → m8.getLsbD (7 - j) = false) := by
  have aux : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      let m := mkByte8 b7 b6 b5 b4 b3 b2 b1 b0
      m ≠ 0#8 →
      clz8 m < 8 ∧
      m.getLsbD (7 - clz8 m) = true ∧
      (∀ j : Fin 8, j.val < clz8 m → m.getLsbD (7 - j.val) = false) := by decide
  have hm := mkByte8_surj m8
  have hne' : mkByte8 (m8.getLsbD 7) (m8.getLsbD 6) (m8.getLsbD 5) (m8.getLsbD 4)
      (m8.getLsbD 3) (m8.getLsbD 2) (m8.getLsbD 1) (m8.getLsbD 0) ≠ 0#8 := hm ▸ hne
  obtain ⟨h1, h2, h3⟩ := aux _ _ _ _ _ _ _ _ hne'
  rw [← hm] at h1 h2 h3
  exact ⟨h1, h2, fun j hj => h3 ⟨j, by omega⟩ hj⟩

/-! ## 4. `set_ctrl(idx, b)` Mirror-Write & `rehash_in_place` Conversion Lemmas -/

/-- `((idx - 8) & (buckets - 1))` offset used by `hashbrown_remove` (`group_before`) and `set_ctrl`. -/
def groupBeforeOffset (buckets idx : Nat) : Nat :=
  ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)).toNat

/-- Mirror control byte offset `((idx - 8) & (buckets - 1)) + 8` written by `set_ctrl(idx, b)`. -/
def mirrorWriteOffset (buckets idx : Nat) : Nat :=
  groupBeforeOffset buckets idx + 8

private theorem and_two_pow_sub_one_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 30) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk
  have hmask : BitVec.ofNat 64 (2 ^ k - 1) = (BitVec.allOnes k).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_allOnes]
  rw [hmask]
  have heq : x &&& (BitVec.allOnes k).setWidth 64 = (x.setWidth k).setWidth 64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
    by_cases hik : i < k
    · simp only [hi, hik, decide_true, Bool.true_and, Bool.and_true]
    · simp only [hi, hik, decide_false, Bool.false_and, Bool.and_false]
  rw [heq, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  have hlt : x.toNat % 2 ^ k < 2 ^ 64 := by
    have := Nat.mod_lt x.toNat hpow_pos
    omega
  exact Nat.mod_eq_of_lt hlt

theorem groupBeforeOffset_lt {k idx : Nat} (hk : k ≤ 30) :
    groupBeforeOffset (2 ^ k) idx < 2 ^ k := by
  unfold groupBeforeOffset
  rw [and_two_pow_sub_one_toNat _ hk]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem groupBeforeOffset_of_four {idx : Nat} (hidx : idx < 4) :
    groupBeforeOffset 4 idx = idx := by
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4]
  unfold groupBeforeOffset
  rw [and_two_pow_sub_one_toNat _ (by omega : 2 ≤ 30)]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  change ((2 ^ 64 - 8 + idx % 2 ^ 64) % 2 ^ 64) % 4 = idx
  have hidx64 : idx % 2 ^ 64 = idx := Nat.mod_eq_of_lt (by omega)
  rw [hidx64]
  have hsub : (2 ^ 64 - 8 + idx) % 2 ^ 64 = 2 ^ 64 - 8 + idx := Nat.mod_eq_of_lt (by omega)
  rw [hsub]
  omega

theorem groupBeforeOffset_of_ge_eight {k idx : Nat} (hk3 : 3 ≤ k) (hk30 : k ≤ 30)
    (hidx : idx < 2 ^ k) :
    groupBeforeOffset (2 ^ k) idx = (idx + 2 ^ k - 8) % 2 ^ k := by
  unfold groupBeforeOffset
  rw [and_two_pow_sub_one_toNat _ hk30, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hpow_ge : 8 ≤ 2 ^ k := by
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
    omega
  have hpow_le : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) hk30
  have hidx64 : idx % 2 ^ 64 = idx := Nat.mod_eq_of_lt (by omega)
  change ((2 ^ 64 - 8 + idx % 2 ^ 64) % 2 ^ 64) % 2 ^ k = (idx + 2 ^ k - 8) % 2 ^ k
  rw [hidx64]
  by_cases h8 : 8 ≤ idx
  · have hwrap : (2 ^ 64 - 8 + idx) % 2 ^ 64 = idx - 8 := by omega
    have hrhs : (idx + 2 ^ k - 8) % 2 ^ k = idx - 8 := by
      have heq : idx + 2 ^ k - 8 = (idx - 8) + 2 ^ k := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hwrap, hrhs, Nat.mod_eq_of_lt (by omega)]
  · have hnowrap : (2 ^ 64 - 8 + idx) % 2 ^ 64 = 2 ^ 64 - 8 + idx := Nat.mod_eq_of_lt (by omega)
    rw [hnowrap]
    have hm : 2 ^ 64 = 2 ^ k * 2 ^ (64 - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    cases hq : 2 ^ (64 - k) with
    | zero =>
      rw [hq, Nat.mul_zero] at hm; omega
    | succ q =>
      rw [hq] at hm
      have hdecomp : 2 ^ 64 - 8 + idx = (idx + 2 ^ k - 8) + 2 ^ k * q := by
        have hmul : 2 ^ k * (q + 1) = 2 ^ k * q + 2 ^ k := Nat.mul_succ (2 ^ k) q
        omega
      rw [hdecomp, Nat.add_mul_mod_self_left]

theorem mirrorWriteOffset_lt {k idx : Nat} (hk : k ≤ 30) :
    mirrorWriteOffset (2 ^ k) idx < 2 ^ k + 8 := by
  unfold mirrorWriteOffset
  have := groupBeforeOffset_lt (idx := idx) hk
  omega

/-- Dual-store `set_ctrl(idx, b)` at `ctrl + idx` and `ctrl + mirrorWriteOffset (2^k) idx`
    maintains `mirrorCtrlBytes (2^k) (primary.set idx b)` for all `2 ≤ k ≤ 30` (`buckets = 4` and
    `buckets ≥ 8`). -/
theorem setCtrl_mirrorCtrlBytes {k idx : Nat} {primary : List (BitVec 8)} (b : BitVec 8)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hp : primary.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    ((mirrorCtrlBytes (2 ^ k) primary).set idx b).set (mirrorWriteOffset (2 ^ k) idx) b =
      mirrorCtrlBytes (2 ^ k) (primary.set idx b) := by
  by_cases hk_eq : k = 2
  · subst hk_eq
    have hm : mirrorWriteOffset 4 idx = idx + 8 := by
      unfold mirrorWriteOffset
      rw [groupBeforeOffset_of_four hidx]
    change ((mirrorCtrlBytes 4 primary).set idx b).set (mirrorWriteOffset 4 idx) b =
      mirrorCtrlBytes 4 (primary.set idx b)
    rw [hm]
    unfold mirrorCtrlBytes
    simp only [↓reduceIte]
    have hp4 : primary.length = 4 := hp
    apply List.ext_getElem
    · simp [hp4]
    · intro j hj1 hj2
      simp only [List.length_set, List.length_append, List.length_replicate, hp4] at hj1 hj2
      rw [List.getElem_set]
      by_cases hj_hi : idx + 8 = j
      · subst hj_hi
        simp only [↓reduceIte]
        have hge : (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length ≤ idx + 8 := by
          simp [hp4]
        rw [List.getElem_append_right hge]
        have hsub : idx + 8 - (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length = idx := by
          simp [hp4]
        simp only [hsub, List.getElem_set_self]
      · simp only [hj_hi, ↓reduceIte, List.getElem_set]
        by_cases hj_lo : idx = j
        · subst hj_lo
          simp only [↓reduceIte]
          have h1 : idx < (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length := by
            simp [hp4]; omega
          have h2 : idx < (primary.set idx b).length := by simp [hp4]; omega
          rw [List.getElem_append_left h1, List.getElem_append_left h2, List.getElem_set_self]
        · simp only [hj_lo, ↓reduceIte]
          by_cases hj4 : j < 4
          · have h1 : j < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp4]; omega
            have h1' : j < (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length := by simp [hp4]; omega
            have h2 : j < primary.length := by omega
            have h2' : j < (primary.set idx b).length := by simp [hp4]; omega
            rw [List.getElem_append_left h1, List.getElem_append_left h2,
                List.getElem_append_left h1', List.getElem_append_left h2',
                List.getElem_set_ne hj_lo]
          · by_cases hj8 : j < 8
            · have h1 : j < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hp4]; omega
              have h1' : j < (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length := by simp [hp4]; omega
              have h2 : primary.length ≤ j := by omega
              have h2' : (primary.set idx b).length ≤ j := by simp [hp4]; omega
              rw [List.getElem_append_left h1, List.getElem_append_right h2,
                  List.getElem_append_left h1', List.getElem_append_right h2',
                  List.getElem_replicate, List.getElem_replicate]
            · have h1 : (primary ++ List.replicate 4 TAG_EMPTY).length ≤ j := by simp [hp4]; omega
              have h1' : (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length ≤ j := by simp [hp4]; omega
              rw [List.getElem_append_right h1, List.getElem_append_right h1']
              have hsub1 : j - (primary ++ List.replicate 4 TAG_EMPTY).length = j - 8 := by simp [hp4]
              have hsub2 : j - (primary.set idx b ++ List.replicate 4 TAG_EMPTY).length = j - 8 := by simp [hp4]
              have hne_sub : idx ≠ j - 8 := by omega
              simp only [hsub1, hsub2, List.getElem_set_ne hne_sub]
  · have hk3 : 3 ≤ k := by omega
    have hpow8 : 8 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (by omega : 0 < 2) hk3
      omega
    have hne4 : 2 ^ k ≠ 4 := by omega
    have hboff := groupBeforeOffset_of_ge_eight hk3 hk30 hidx
    unfold mirrorWriteOffset
    rw [hboff]
    unfold mirrorCtrlBytes
    simp only [hne4, ↓reduceIte]
    by_cases hidx8 : idx < 8
    · have hm : (idx + 2 ^ k - 8) % 2 ^ k + 8 = 2 ^ k + idx := by
        have hlt : idx + 2 ^ k - 8 < 2 ^ k := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [hm]
      apply List.ext_getElem
      · simp [hp]
      · intro j hj1 hj2
        simp only [List.length_set, List.length_append, List.length_take, hp] at hj1 hj2
        rw [List.getElem_set]
        by_cases hj_hi : 2 ^ k + idx = j
        · subst hj_hi
          simp only [↓reduceIte]
          have hge : (primary.set idx b).length ≤ 2 ^ k + idx := by simp [hp]
          rw [List.getElem_append_right hge]
          simp [hp]
        · simp only [hj_hi, ↓reduceIte, List.getElem_set]
          by_cases hj_lo : idx = j
          · subst hj_lo
            simp only [↓reduceIte]
            have hlt_set : idx < (primary.set idx b).length := by simp [hp, hidx]
            rw [List.getElem_append_left hlt_set, List.getElem_set_self]
          · simp only [hj_lo, ↓reduceIte]
            by_cases hj_b : j < 2 ^ k
            · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [hp, hj_b]),
                  List.getElem_set_ne hj_lo]
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hp]; omega)]
              have hne_sub : idx ≠ j - 2 ^ k := by omega
              simp only [List.getElem_take, List.length_set, hp, List.getElem_set_ne hne_sub]
    · have hm : (idx + 2 ^ k - 8) % 2 ^ k + 8 = idx := by
        have heq : idx + 2 ^ k - 8 = (idx - 8) + 2 ^ k := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hm, List.set_set]
      apply List.ext_getElem
      · simp [hp]
      · intro j hj1 hj2
        simp only [List.length_set, List.length_append, List.length_take, hp] at hj1 hj2
        rw [List.getElem_set]
        by_cases hj_eq : idx = j
        · subst hj_eq
          simp only [↓reduceIte]
          rw [List.getElem_append_left (by simp [hp, hidx]), List.getElem_set_self]
        · simp only [hj_eq, ↓reduceIte]
          by_cases hj_b : j < 2 ^ k
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [hp, hj_b]),
                List.getElem_set_ne hj_eq]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hp]; omega)]
            have hne_sub : idx ≠ j - 2 ^ k := by omega
            simp only [List.getElem_take, List.length_set, hp, List.getElem_set_ne hne_sub]

/-- Single-byte control conversion performed by `rehash_in_place`
    (`CMLT V1.8B, V1.8B, #0; ORR V1.8B, V1.8B, #0x80`):
    special bytes (`0xff`, `0x80`) become `0xff` (`TAG_EMPTY`); full `h2Tag` bytes (`< 0x80`) become
    `0x80` (`TAG_DELETED`). -/
def rehashCtrlByte (b : BitVec 8) : BitVec 8 :=
  if b.getLsbD 7 then TAG_EMPTY else TAG_DELETED

@[simp] theorem rehashCtrlByte_tagEmpty : rehashCtrlByte TAG_EMPTY = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_tagDeleted : rehashCtrlByte TAG_DELETED = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_h2Tag (k : BitVec 64) : rehashCtrlByte (h2Tag k) = TAG_DELETED := by
  simp [rehashCtrlByte]

@[simp] theorem rehashCtrlByte_ctrlByte (e : BucketEntry) :
    rehashCtrlByte e.ctrlByte = if e.isFull then TAG_DELETED else TAG_EMPTY := by
  cases e <;> simp [rehashCtrlByte, BucketEntry.ctrlByte, BucketEntry.isFull]

/-- 8-byte NEON `CMLT V1.8B, V1.8B, #0; ORR V1.8B, V1.8B, V0.8B` (`V0.8B = 0x8080808080808080`)
    maps `rehashCtrlByte` lane-wise across all 8 bytes of `w`. -/
theorem rehashCtrlWord64_leBytes64 (w : BitVec 64) :
    Arm64.leBytes64 (((pureCmltZero8b (w.zeroExtend 128)).truncate 64) ||| BITMASK_MASK) =
      (Arm64.leBytes64 w).map rehashCtrlByte := by
  rw [pureCmltZero8b_eq_expandByteMask, truncate64_zeroExtend128, truncate64_zeroExtend128]
  have hor : ∀ (b7 b6 b5 b4 b3 b2 b1 b0 : Bool),
      Arm64.leBytes64 (expandByteMask (mkByte8 b7 b6 b5 b4 b3 b2 b1 b0) ||| BITMASK_MASK) =
        [if b0 then TAG_EMPTY else TAG_DELETED,
         if b1 then TAG_EMPTY else TAG_DELETED,
         if b2 then TAG_EMPTY else TAG_DELETED,
         if b3 then TAG_EMPTY else TAG_DELETED,
         if b4 then TAG_EMPTY else TAG_DELETED,
         if b5 then TAG_EMPTY else TAG_DELETED,
         if b6 then TAG_EMPTY else TAG_DELETED,
         if b7 then TAG_EMPTY else TAG_DELETED] := by decide
  unfold packMask8
  rw [hor]
  unfold Arm64.leBytes64 rehashCtrlByte
  simp only [List.map_cons, List.map_nil,
    byteLane64_eq_extractLsb' w 0, byteLane64_eq_extractLsb' w 1,
    byteLane64_eq_extractLsb' w 2, byteLane64_eq_extractLsb' w 3,
    byteLane64_eq_extractLsb' w 4, byteLane64_eq_extractLsb' w 5,
    byteLane64_eq_extractLsb' w 6, byteLane64_eq_extractLsb' w 7]

/-- Converting `[0..8)` by `rehashCtrlByte` and `memmove`ing `[0..4)` to `[8..12)` when `buckets = 4`
    produces `mirrorCtrlBytes 4 (primary.map rehashCtrlByte)`. -/
theorem mirrorCtrlBytes_four_rehash {primary : List (BitVec 8)} (hp : primary.length = 4) :
    let init := mirrorCtrlBytes 4 primary
    let step1 := (init.take 8).map rehashCtrlByte ++ init.drop 8
    step1.take 8 ++ step1.take 4 = mirrorCtrlBytes 4 (primary.map rehashCtrlByte) := by
  dsimp only [mirrorCtrlBytes]
  simp only [↓reduceIte]
  have h8 : (primary ++ List.replicate 4 TAG_EMPTY).length = 8 := by simp [hp]
  have htake8 : (primary ++ List.replicate 4 TAG_EMPTY ++ primary).take 8 =
      primary ++ List.replicate 4 TAG_EMPTY := by
    have ht := List.take_append_length (l₁ := primary ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [h8] at ht
  have hdrop8 : (primary ++ List.replicate 4 TAG_EMPTY ++ primary).drop 8 = primary := by
    have hd := List.drop_append_length (l₁ := primary ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [h8] at hd
  rw [htake8, hdrop8, List.map_append]
  have hrep : (List.replicate 4 TAG_EMPTY).map rehashCtrlByte = List.replicate 4 TAG_EMPTY := by decide
  rw [hrep]
  have hlen1 : (primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY).length = 8 := by simp [hp]
  have hlen2 : (primary.map rehashCtrlByte).length = 4 := by simp [hp]
  have hs1 : ((primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) ++ primary).take 8 =
      primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY := by
    have ht := List.take_append_length (l₁ := primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) (l₂ := primary)
    rwa [hlen1] at ht
  have hs2 : ((primary.map rehashCtrlByte ++ List.replicate 4 TAG_EMPTY) ++ primary).take 4 =
      primary.map rehashCtrlByte := by
    rw [List.append_assoc]
    have ht := List.take_append_length (l₁ := primary.map rehashCtrlByte) (l₂ := List.replicate 4 TAG_EMPTY ++ primary)
    rwa [hlen2] at ht
  rw [hs1, hs2]

/-- Converting `[0..buckets)` by `rehashCtrlByte` and copying `[0..8)` to `[buckets..buckets+8)`
    when `8 ≤ buckets` produces `mirrorCtrlBytes buckets (primary.map rehashCtrlByte)`. -/
theorem mirrorCtrlBytes_ge_eight_rehash {buckets : Nat} {primary : List (BitVec 8)}
    (hb : 8 ≤ buckets) (hp : primary.length = buckets) :
    let mapped := primary.map rehashCtrlByte
    mapped ++ mapped.take 8 = mirrorCtrlBytes buckets mapped := by
  dsimp only [mirrorCtrlBytes]
  have hne : buckets ≠ 4 := by omega
  have _ := hp
  simp [hne]

end CaseStudies.Hashbrown.Pure

end
