/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Hash-Independent SwissTable Control-Byte & Mirror-Slice Algebra (`Pure.SwissTableControl`)

Pure bitvector and byte-slice foundations for 8-byte AArch64 NEON SwissTable control arrays
(`GROUP_WIDTH = 8`), independent of the hash function and bucket element layout:
1. Control-tag constants (`TAG_EMPTY`, `TAG_DELETED`, `TAG_FULL_MASK`, `BITMASK_MASK`) and
   hash-agnostic 7-bit `h2Tag (h : BitVec 64)` sign-bit / bit-0 properties,
2. 8-byte little-endian group word reads (`byteLane64`, `leWord64`) over mirrored `(buckets + 8)`-byte
   control arrays (`mirrorCtrlBytes`, `groupLaneByte`),
3. Dual-write control updates (`groupBeforeOffset`, `mirrorWriteOffset`, `setCtrl`) preserving
   `mirrorCtrlBytes` for all power-of-two bucket counts `2^k` (`2 ≤ k ≤ 30`), and
4. Single-byte and mirrored-slice `rehash_in_place` control-byte conversions (`rehashCtrlByte`).

Imports only `ProofLib.Pure`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure.SwissTable

/-! ## 1. Control-Tag Constants & Hash-Independent `h2Tag` Properties -/

/-- Control-group width (`8` bytes per AArch64 NEON `uint8x8_t` group). -/
@[expose] def GROUP_WIDTH : Nat := 8

/-- Empty control-byte sentinel (`0xff`: bit 7 = `1`, bit 0 = `1`). -/
@[expose] def TAG_EMPTY : BitVec 8 := 0xff#8

/-- Deleted (tombstone) control-byte sentinel (`0x80`: bit 7 = `1`, bit 0 = `0`). -/
@[expose] def TAG_DELETED : BitVec 8 := 0x80#8

/-- 7-bit payload mask (`0x7f`) for full `h2` control tags (`0x00..0x7f`, bit 7 = `0`). -/
@[expose] def TAG_FULL_MASK : BitVec 8 := 0x7f#8

/-- Per-lane high-bit mask (`0x8080808080808080`) for 8-byte NEON group bitmasks. -/
@[expose] def BITMASK_MASK : BitVec 64 := 0x8080808080808080#64

/-- Hash-independent 7-bit SwissTable `h2` control tag `(h >>> 57).truncate 8` (`0x00..0x7f`,
    with bit 7 always clear). -/
@[expose] def h2Tag (h : BitVec 64) : BitVec 8 :=
  (h >>> 57).truncate 8

/-- A control byte represents a full bucket iff its sign bit (bit 7) is clear. -/
@[expose] def isFullTag (b : BitVec 8) : Bool :=
  !b.getLsbD 7

/-- A control byte represents a special bucket (`.empty` or `.deleted`) iff its sign bit (bit 7)
    is set. -/
@[expose] def isSpecialTag (b : BitVec 8) : Bool :=
  b.getLsbD 7

theorem h2Tag_ushiftRight_57_eq_zeroExtend (h : BitVec 64) :
    h >>> 57 = (h2Tag h).zeroExtend 64 := by
  unfold h2Tag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h7 : i < 7
  · have h8 : i < 8 := by omega
    simp [hi, h8]
  · rw [BitVec.getLsbD_of_ge h (57 + i) (by omega)]
    simp

theorem h2Tag_toNat_lt (h : BitVec 64) : (h2Tag h).toNat < 128 := by
  unfold h2Tag
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow]
  have hlt : h.toNat < 2 ^ 64 := h.isLt
  have hdiv : h.toNat / 2 ^ 57 < 128 := by omega
  omega

@[simp] theorem h2Tag_getLsbD_7 (h : BitVec 64) : (h2Tag h).getLsbD 7 = false := by
  unfold h2Tag
  rw [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_of_ge h (57 + 7) (by omega)]
  simp

@[simp] theorem h2Tag_getElem_7 (h : BitVec 64) : (h2Tag h)[7] = false :=
  h2Tag_getLsbD_7 h

@[simp] theorem h2Tag_msb (h : BitVec 64) : (h2Tag h).msb = false := by
  rw [BitVec.msb_eq_getLsbD_last]
  exact h2Tag_getLsbD_7 h

@[simp] theorem h2Tag_isFullTag (h : BitVec 64) : isFullTag (h2Tag h) = true := by
  simp [isFullTag]

@[simp] theorem h2Tag_isSpecialTag (h : BitVec 64) : isSpecialTag (h2Tag h) = false := by
  simp [isSpecialTag]

@[simp] theorem h2Tag_and_tagFullMask (h : BitVec 64) :
    h2Tag h &&& TAG_FULL_MASK = h2Tag h := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and]
  by_cases h7 : i < 7
  · have hm : TAG_FULL_MASK.getLsbD i = true := by
      have heq : TAG_FULL_MASK = (BitVec.allOnes 7).setWidth 8 := rfl
      rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
      simp [hi, h7]
    simp [hm]
  · have hi7 : i = 7 := by omega
    subst hi7
    simp

theorem isFullTag_iff_and_tagFullMask (b : BitVec 8) :
    isFullTag b = true ↔ b &&& TAG_FULL_MASK = b := by
  unfold isFullTag
  constructor
  · intro h
    have hb7 : b.getLsbD 7 = false := by
      cases hb : b.getLsbD 7
      · rfl
      · rw [hb] at h; exact Bool.noConfusion h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h7 : i < 7
    · have hm : TAG_FULL_MASK.getLsbD i = true := by
        have heq : TAG_FULL_MASK = (BitVec.allOnes 7).setWidth 8 := rfl
        rw [heq, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
        simp [hi, h7]
      rw [hm, Bool.and_true]
    · have hi7 : i = 7 := by omega
      subst hi7
      rw [hb7, Bool.false_and]
  · intro heq
    have h7 := congrArg (fun x => x.getLsbD 7) heq
    have hm : TAG_FULL_MASK.getLsbD 7 = false := rfl
    rw [BitVec.getLsbD_and, hm, Bool.and_false] at h7
    rw [← h7]
    rfl

theorem isFullTag_iff_and_deleted_eq_zero (b : BitVec 8) :
    isFullTag b = true ↔ b &&& TAG_DELETED = 0#8 := by
  unfold isFullTag
  constructor
  · intro h
    have hb7 : b.getLsbD 7 = false := by
      cases hb : b.getLsbD 7
      · rfl
      · rw [hb] at h; exact Bool.noConfusion h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and]
    by_cases h7 : i < 7
    · have hm : TAG_DELETED.getLsbD i = false := by
        match i, h7 with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
      rw [hm, Bool.and_false]
      simp
    · have hi7 : i = 7 := by omega
      subst hi7
      rw [hb7, Bool.false_and]
      simp
  · intro heq
    have h7 := congrArg (fun x => x.getLsbD 7) heq
    have hm : TAG_DELETED.getLsbD 7 = true := rfl
    rw [BitVec.getLsbD_and, hm, Bool.and_true] at h7
    have h0 : (0#8 : BitVec 8).getLsbD 7 = false := rfl
    rw [h7, h0]
    rfl

theorem h2Tag_ne_tagEmpty (h : BitVec 64) : h2Tag h ≠ TAG_EMPTY := by
  intro heq
  have hb := congrArg (fun x => x.getLsbD 7) heq
  rw [h2Tag_getLsbD_7] at hb
  exact Bool.noConfusion hb

theorem h2Tag_ne_tagDeleted (h : BitVec 64) : h2Tag h ≠ TAG_DELETED := by
  intro heq
  have hb := congrArg (fun x => x.getLsbD 7) heq
  rw [h2Tag_getLsbD_7] at hb
  exact Bool.noConfusion hb

theorem tagEmpty_ne_tagDeleted : TAG_EMPTY ≠ TAG_DELETED := by decide

@[simp] theorem tagEmpty_getLsbD_7 : TAG_EMPTY.getLsbD 7 = true := rfl
@[simp] theorem tagEmpty_msb : TAG_EMPTY.msb = true := rfl
@[simp] theorem tagEmpty_getLsbD_0 : TAG_EMPTY.getLsbD 0 = true := rfl
@[simp] theorem tagEmpty_isFullTag : isFullTag TAG_EMPTY = false := rfl
@[simp] theorem tagEmpty_isSpecialTag : isSpecialTag TAG_EMPTY = true := rfl

@[simp] theorem tagDeleted_getLsbD_7 : TAG_DELETED.getLsbD 7 = true := rfl
@[simp] theorem tagDeleted_msb : TAG_DELETED.msb = true := rfl
@[simp] theorem tagDeleted_getLsbD_0 : TAG_DELETED.getLsbD 0 = false := rfl
@[simp] theorem tagDeleted_isFullTag : isFullTag TAG_DELETED = false := rfl
@[simp] theorem tagDeleted_isSpecialTag : isSpecialTag TAG_DELETED = true := rfl

/-- `LDRSB Wt, [Xn, Xm]` followed by `TBZ Wt, #31` tests bit 7 of the loaded control byte. -/
@[simp] theorem signExtend32_zeroExtend64_getLsbD_31 (b : BitVec 8) :
    ((b.signExtend 32).zeroExtend 64).getLsbD 31 = b.getLsbD 7 := by
  rw [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
  simp only [show (31 : Nat) < 64 by omega, show (31 : Nat) < 32 by omega,
             show ¬ ((31 : Nat) < 8) by omega, decide_true, Bool.true_and,
             ↓reduceIte, BitVec.msb_eq_getLsbD_last]

/-- Masking bit 0 of a sign-extended special control byte yields `1` on `TAG_EMPTY` (`0xff`)
    and `0` on `TAG_DELETED` (`0x80`). -/
theorem specialTag_signExtend_and_one {b : BitVec 8}
    (hs : b = TAG_EMPTY ∨ b = TAG_DELETED) :
    ((b.signExtend 32).zeroExtend 64) &&& 1#64 =
      if b = TAG_EMPTY then 1#64 else 0#64 := by
  rcases hs with rfl | rfl <;> decide

/-- Masking bit 0 of a zero-extended special control byte yields `1` on `TAG_EMPTY` (`0xff`)
    and `0` on `TAG_DELETED` (`0x80`). -/
theorem specialTag_zeroExtend_and_one {b : BitVec 8}
    (hs : b = TAG_EMPTY ∨ b = TAG_DELETED) :
    (b.zeroExtend 64) &&& 1#64 =
      if b = TAG_EMPTY then 1#64 else 0#64 := by
  rcases hs with rfl | rfl <;> decide

/-! ## 2. 8-Byte Little-Endian Group Words & `mirrorCtrlBytes` Slice Algebra -/

/-- Extract byte lane `lane` (`0 ≤ lane < 8`) from a 64-bit group word. -/
@[expose] def byteLane64 (w : BitVec 64) (lane : Nat) : BitVec 8 :=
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

/-- Exact `(buckets + 8)`-byte mirrored control slice `[ctrl, ctrl + buckets + 8)` maintained by
    `memset(ctrl, 0xff, buckets + 8)` and dual-write `setCtrl`:
    - when `buckets = 4`: `primary` (`[0..4)`) ++ `[0xff; 4]` (`[4..8)`) ++ `primary` (`[8..12)`),
    - when `buckets ≥ 8`: `primary` (`[0..buckets)`) ++ `primary.take 8` (`[buckets..buckets+8)`). -/
@[expose] def mirrorCtrlBytes (buckets : Nat) (primary : List (BitVec 8)) : List (BitVec 8) :=
  if buckets = 4 then
    primary ++ List.replicate 4 TAG_EMPTY ++ primary
  else
    primary ++ primary.take 8

/-- Control byte read at lane `lane < 8` of the 8-byte group starting at `pos < primary.length` in
    `mirrorCtrlBytes primary.length primary`:
    - for `primary.length = 4`: lanes `4 ≤ pos + lane < 8` read `TAG_EMPTY` padding, while all
      other lanes read `primary[(pos + lane) % 4]`;
    - for `primary.length ≥ 8`: lane `lane < 8` reads `primary[(pos + lane) % primary.length]`. -/
@[expose] def groupLaneByte (primary : List (BitVec 8)) (pos lane : Nat) : BitVec 8 :=
  let buckets := primary.length
  if buckets = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8 then
    TAG_EMPTY
  else
    (primary[(pos + lane) % buckets]?).getD TAG_EMPTY

theorem mirrorCtrlBytes_length {buckets : Nat} {primary : List (BitVec 8)}
    (hp : primary.length = buckets) (hb : buckets = 4 ∨ 8 ≤ buckets) :
    (mirrorCtrlBytes buckets primary).length = buckets + 8 := by
  unfold mirrorCtrlBytes
  rcases hb with rfl | hb8
  · simp [hp]
  · have hne : buckets ≠ 4 := by omega
    simp [hne, hp]; omega

private theorem replicate_append {α : Type _} :
    ∀ (m n : Nat) (x : α), List.replicate m x ++ List.replicate n x = List.replicate (m + n) x
  | 0, n, x => by simp
  | m + 1, n, x => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
        replicate_append m n x]

theorem mirrorCtrlBytes_replicate_empty {k : Nat} (hk2 : 2 ≤ k) :
    mirrorCtrlBytes (2 ^ k) (List.replicate (2 ^ k) TAG_EMPTY) =
      List.replicate (2 ^ k + 8) TAG_EMPTY := by
  unfold mirrorCtrlBytes
  by_cases hk : k = 2
  · subst hk
    simp only [show (2 ^ 2 : Nat) = 4 from rfl, ↓reduceIte]
    rw [replicate_append, replicate_append]
  · have hk3 : 3 ≤ k := by omega
    have hge8 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk3
    have hne4 : ¬ (2 ^ k = 4) := by omega
    simp only [hne4, ↓reduceIte, List.take_replicate, Nat.min_eq_left (by omega : 8 ≤ 2 ^ k),
      replicate_append]

theorem groupLaneByte_of_ge_eight {primary : List (BitVec 8)} {pos lane : Nat}
    (hb : 8 ≤ primary.length) :
    groupLaneByte primary pos lane =
      primary[(pos + lane) % primary.length]'(Nat.mod_lt _ (by omega)) := by
  unfold groupLaneByte
  have hne : primary.length ≠ 4 := by omega
  have hlt : (pos + lane) % primary.length < primary.length := Nat.mod_lt _ (by omega)
  simp [hne, List.getElem?_eq_getElem hlt]

theorem groupLaneByte_of_four_pad {primary : List (BitVec 8)} {pos lane : Nat}
    (hb : primary.length = 4) (hlo : 4 ≤ pos + lane) (hhi : pos + lane < 8) :
    groupLaneByte primary pos lane = TAG_EMPTY := by
  unfold groupLaneByte
  simp [hb, hlo, hhi]

theorem groupLaneByte_of_four_bucket {primary : List (BitVec 8)} {pos lane : Nat}
    (hb : primary.length = 4) (hpad : ¬ (4 ≤ pos + lane ∧ pos + lane < 8)) :
    groupLaneByte primary pos lane =
      primary[(pos + lane) % 4]'(by omega) := by
  unfold groupLaneByte
  have hlt4 : (pos + lane) % 4 < primary.length := by omega
  simp only [hb, hpad, and_false, ↓reduceIte]
  rw [List.getElem?_eq_getElem hlt4]
  rfl

theorem groupLaneByte_set {primary : List (BitVec 8)} {idx : Nat} (b : BitVec 8)
    (hidx : idx < primary.length) (pos lane : Nat) :
    groupLaneByte (primary.set idx b) pos lane =
      if primary.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8 then
        TAG_EMPTY
      else if (pos + lane) % primary.length = idx then
        b
      else
        groupLaneByte primary pos lane := by
  unfold groupLaneByte
  simp only [List.length_set]
  by_cases hpad : primary.length = 4 ∧ 4 ≤ pos + lane ∧ pos + lane < 8
  · simp [hpad]
  · simp only [hpad, ↓reduceIte]
    have hpos_len : 0 < primary.length := by omega
    have hmod_lt : (pos + lane) % primary.length < primary.length := Nat.mod_lt _ hpos_len
    by_cases heq : (pos + lane) % primary.length = idx
    · simp only [heq, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by simp [hidx]), List.getElem_set_self]
      rfl
    · simp only [heq, ↓reduceIte]
      rw [List.getElem?_eq_getElem (by simp [hmod_lt]), List.getElem?_eq_getElem hmod_lt,
          List.getElem_set_ne (Ne.symm heq)]

theorem mirrorCtrlBytes_getElem_groupLaneByte {primary : List (BitVec 8)} {pos lane : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length)
    (hpos : pos < primary.length) (hlane : lane < 8) :
    (mirrorCtrlBytes primary.length primary)[pos + lane]'(by
      rw [mirrorCtrlBytes_length rfl hb]; omega) =
      groupLaneByte primary pos lane := by
  rcases hb with hb4 | hb8
  · by_cases hlt4 : pos + lane < 4
    · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
      rw [groupLaneByte_of_four_bucket hb4 hn]
      unfold mirrorCtrlBytes
      simp only [hb4, ↓reduceIte]
      have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hb4]; omega
      have h2 : pos + lane < primary.length := by omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      have hmod : (pos + lane) % 4 = pos + lane := Nat.mod_eq_of_lt hlt4
      simp only [hmod]
    · by_cases hlt8 : pos + lane < 8
      · rw [groupLaneByte_of_four_pad hb4 (by omega) hlt8]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have h1 : pos + lane < (primary ++ List.replicate 4 TAG_EMPTY).length := by simp [hb4]; omega
        have h2 : primary.length ≤ pos + lane := by omega
        rw [List.getElem_append_left h1, List.getElem_append_right h2, List.getElem_replicate]
      · have hn : ¬ (4 ≤ pos + lane ∧ pos + lane < 8) := by omega
        rw [groupLaneByte_of_four_bucket hb4 hn]
        unfold mirrorCtrlBytes
        simp only [hb4, ↓reduceIte]
        have hge : (primary ++ List.replicate 4 TAG_EMPTY).length ≤ pos + lane := by simp [hb4]; omega
        rw [List.getElem_append_right hge]
        congr 1
        simp only [List.length_append, List.length_replicate, hb4]
        omega
  · have hne : primary.length ≠ 4 := by omega
    rw [groupLaneByte_of_ge_eight hb8]
    unfold mirrorCtrlBytes
    simp only [hne, ↓reduceIte]
    by_cases hlt : pos + lane < primary.length
    · have hmod : (pos + lane) % primary.length = pos + lane := Nat.mod_eq_of_lt hlt
      rw [List.getElem_append_left hlt]
      simp only [hmod]
    · have hge : primary.length ≤ pos + lane := by omega
      have hmod : (pos + lane) % primary.length = pos + lane - primary.length := by
        have hsplit : pos + lane = (pos + lane - primary.length) + primary.length := by omega
        conv => lhs; rw [hsplit]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [List.getElem_append_right hge]
      simp only [List.getElem_take, hmod]

theorem byteLane64_leWord64_mirrorCtrlBytes {primary : List (BitVec 8)} {pos lane : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length)
    (hpos : pos < primary.length) (hlane : lane < 8) :
    byteLane64 (leWord64 (mirrorCtrlBytes primary.length primary) pos) lane =
      groupLaneByte primary pos lane := by
  rw [byteLane64_leWord64 _ _ hlane]
  have hlen : (mirrorCtrlBytes primary.length primary).length = primary.length + 8 :=
    mirrorCtrlBytes_length rfl hb
  have hlt : pos + lane < (mirrorCtrlBytes primary.length primary).length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hlane

theorem readSlice_mirrorCtrlBytes_eq {primary : List (BitVec 8)} {pos : Nat}
    (hb : primary.length = 4 ∨ 8 ≤ primary.length) (hpos : pos < primary.length) :
    AtomSep.Pure.readSlice (mirrorCtrlBytes primary.length primary) pos 8 =
      (List.range 8).map (groupLaneByte primary pos) := by
  have hlen : (mirrorCtrlBytes primary.length primary).length = primary.length + 8 :=
    mirrorCtrlBytes_length rfl hb
  apply List.ext_getElem
  · rw [AtomSep.Pure.readSlice_length (by omega)]; simp
  · intro i hi1 _hi2
    rw [AtomSep.Pure.readSlice_length (by omega)] at hi1
    simp only [AtomSep.Pure.readSlice, List.getElem_take, List.getElem_drop,
               List.getElem_map, List.getElem_range]
    exact mirrorCtrlBytes_getElem_groupLaneByte hb hpos hi1

/-! ## 3. `setCtrl` Mirror-Write Preservation & `rehashCtrlByte` Conversion -/

/-- Bitwise `x &&& (2^k - 1)` reduces modulo `2^k` for `k ≤ 63`. -/
theorem and_bucketMask_toNat (x : BitVec 64) {k : Nat} (hk : k ≤ 63) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  have hpow_pos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow_le : 2 ^ k ≤ 2 ^ 63 := Nat.pow_le_pow_right (by omega) hk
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

/-- `((idx - 8) & (buckets - 1))` group-before offset used by deletion and `setCtrl`. -/
@[expose] def groupBeforeOffset (buckets idx : Nat) : Nat :=
  ((BitVec.ofNat 64 idx - 8#64) &&& BitVec.ofNat 64 (buckets - 1)).toNat

/-- Mirror control byte offset `((idx - 8) & (buckets - 1)) + 8` written by `setCtrl`. -/
@[expose] def mirrorWriteOffset (buckets idx : Nat) : Nat :=
  groupBeforeOffset buckets idx + 8

/-- Dual-store `setCtrl` updating both `ctrl[idx]` and its mirrored shadow at
    `ctrl[mirrorWriteOffset buckets idx]`. -/
@[expose] def setCtrl (buckets : Nat) (ctrl : List (BitVec 8)) (idx : Nat) (b : BitVec 8) :
    List (BitVec 8) :=
  (ctrl.set idx b).set (mirrorWriteOffset buckets idx) b

theorem groupBeforeOffset_lt {k idx : Nat} (hk : k ≤ 30) :
    groupBeforeOffset (2 ^ k) idx < 2 ^ k := by
  unfold groupBeforeOffset
  rw [and_bucketMask_toNat _ (by omega)]
  exact Nat.mod_lt _ (Nat.two_pow_pos k)

theorem groupBeforeOffset_of_four {idx : Nat} (hidx : idx < 4) :
    groupBeforeOffset 4 idx = idx := by
  have h4 : (4 : Nat) = 2 ^ 2 := rfl
  rw [h4]
  unfold groupBeforeOffset
  rw [and_bucketMask_toNat _ (by omega : 2 ≤ 63)]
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
  rw [and_bucketMask_toNat _ (by omega), BitVec.toNat_sub, BitVec.toNat_ofNat]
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

/-- Dual-store `setCtrl` at `idx` and `mirrorWriteOffset (2^k) idx` preserves
    `mirrorCtrlBytes (2^k) (primary.set idx b)` for every `2 ≤ k ≤ 30`. -/
theorem setCtrl_mirrorCtrlBytes {k idx : Nat} {primary : List (BitVec 8)} (b : BitVec 8)
    (hk2 : 2 ≤ k) (hk30 : k ≤ 30) (hp : primary.length = 2 ^ k) (hidx : idx < 2 ^ k) :
    setCtrl (2 ^ k) (mirrorCtrlBytes (2 ^ k) primary) idx b =
      mirrorCtrlBytes (2 ^ k) (primary.set idx b) := by
  unfold setCtrl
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
    (`convert_special_to_empty_and_full_to_deleted`):
    special bytes (`0xff`, `0x80`) become `TAG_EMPTY` (`0xff`); full `h2` bytes (`< 0x80`) become
    `TAG_DELETED` (`0x80`). -/
@[expose] def rehashCtrlByte (b : BitVec 8) : BitVec 8 :=
  if b.getLsbD 7 then TAG_EMPTY else TAG_DELETED

@[simp] theorem rehashCtrlByte_tagEmpty : rehashCtrlByte TAG_EMPTY = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_tagDeleted : rehashCtrlByte TAG_DELETED = TAG_EMPTY := by decide
@[simp] theorem rehashCtrlByte_h2Tag (h : BitVec 64) : rehashCtrlByte (h2Tag h) = TAG_DELETED := by
  simp [rehashCtrlByte]

/-- Converting `[0..8)` by `rehashCtrlByte` and mirroring `[0..4)` to `[8..12)` when `buckets = 4`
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

/-- Converting `[0..buckets)` by `rehashCtrlByte` and mirroring `[0..8)` to `[buckets..buckets+8)`
    when `8 ≤ buckets` produces `mirrorCtrlBytes buckets (primary.map rehashCtrlByte)`. -/
theorem mirrorCtrlBytes_ge_eight_rehash {buckets : Nat} {primary : List (BitVec 8)}
    (hb : 8 ≤ buckets) (hp : primary.length = buckets) :
    let mapped := primary.map rehashCtrlByte
    mapped ++ mapped.take 8 = mirrorCtrlBytes buckets mapped := by
  dsimp only [mirrorCtrlBytes]
  have hne : buckets ≠ 4 := by omega
  have _ := hp
  simp [hne]

end VerifiedLibraries.RustStd.Pure.SwissTable

end
