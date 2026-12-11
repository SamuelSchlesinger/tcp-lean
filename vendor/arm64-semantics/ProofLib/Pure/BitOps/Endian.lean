/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure
public import ProofLib.Pure.Bytes

/-!
# Pure Big-Endian Byte Codecs & Byte-Swap Algebra (`ProofLib.Pure.BitOps.Endian`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Big-endian byte/word codecs (`beBytes16`/`32`/`64`/`128`,
  `word16OfBytesBE`/`32`/`64`/`128`), byte-swap algebra (`bswap16`/`32`/`64`), endianness
  round-trips, and bitwise homomorphisms.
-/

public section

namespace AtomSep.Pure

/-! ## Big-Endian Byte Codecs -/

/-- 2-byte big-endian encoding of a 16-bit halfword. -/
@[expose] def beBytes16 (v : BitVec 16) : List (BitVec 8) :=
  [v.extractLsb' 8 8, v.extractLsb' 0 8]

/-- 4-byte big-endian encoding of a 32-bit word. -/
@[expose] def beBytes32 (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

/-- 8-byte big-endian encoding of a 64-bit doubleword. -/
@[expose] def beBytes64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
   v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

/-- 16-byte big-endian encoding of a 128-bit quadword. -/
@[expose] def beBytes128 (v : BitVec 128) : List (BitVec 8) :=
  beBytes64 (v.extractLsb' 64 64) ++ beBytes64 (v.extractLsb' 0 64)

/-- Decode a 16-bit big-endian halfword from `xs` at byte offset `off` (0-padded). -/
@[expose] def word16OfBytesBE (xs : List (BitVec 8)) (off : Nat) : BitVec 16 :=
  (xs.getD off 0#8) ++ (xs.getD (off + 1) 0#8)

/-- Decode a 32-bit big-endian word from `xs` at byte offset `off` (0-padded). -/
@[expose] def word32OfBytesBE (xs : List (BitVec 8)) (off : Nat) : BitVec 32 :=
  (xs.getD off 0#8) ++ (xs.getD (off + 1) 0#8) ++
  (xs.getD (off + 2) 0#8) ++ (xs.getD (off + 3) 0#8)

/-- Decode a 64-bit big-endian doubleword from `xs` at byte offset `off` (0-padded). -/
@[expose] def word64OfBytesBE (xs : List (BitVec 8)) (off : Nat) : BitVec 64 :=
  (word32OfBytesBE xs off) ++ (word32OfBytesBE xs (off + 4))

/-- Decode a 128-bit big-endian quadword from `xs` at byte offset `off` (0-padded). -/
@[expose] def word128OfBytesBE (xs : List (BitVec 8)) (off : Nat) : BitVec 128 :=
  (word64OfBytesBE xs off) ++ (word64OfBytesBE xs (off + 8))

@[simp] theorem beBytes16_length (v : BitVec 16) : (beBytes16 v).length = 2 := rfl
@[simp] theorem beBytes32_length (v : BitVec 32) : (beBytes32 v).length = 4 := rfl
@[simp] theorem beBytes64_length (v : BitVec 64) : (beBytes64 v).length = 8 := rfl
@[simp] theorem beBytes128_length (v : BitVec 128) : (beBytes128 v).length = 16 := rfl

theorem beBytes16_eq_reverse_leBytes16 (v : BitVec 16) :
    beBytes16 v = (Arm64.leBytes16 v).reverse := rfl

theorem beBytes32_eq_reverse_leBytes32 (v : BitVec 32) :
    beBytes32 v = (Arm64.leBytes32 v).reverse := rfl

theorem beBytes64_eq_reverse_leBytes64 (v : BitVec 64) :
    beBytes64 v = (Arm64.leBytes64 v).reverse := rfl

theorem beBytes128_eq_reverse_leBytes128 (v : BitVec 128) :
    beBytes128 v = (Arm64.leBytes128 v).reverse := by
  rw [Arm64.leBytes128, List.reverse_append, ← beBytes64_eq_reverse_leBytes64,
      ← beBytes64_eq_reverse_leBytes64]
  rfl

private theorem extractLsb'_extractLsb'_le {w : Nat} (v : BitVec w) (s₁ l₁ s₂ l₂ : Nat)
    (h : s₂ + l₂ ≤ l₁) :
    (v.extractLsb' s₁ l₁).extractLsb' s₂ l₂ = v.extractLsb' (s₁ + s₂) l₂ := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb']
  have hlt : s₂ + i < l₁ := by omega
  simp [hi, hlt, Nat.add_assoc]

private theorem extractLsb'_append_lo {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' 0 n = lo := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [BitVec.getLsbD_append, hi']

private theorem extractLsb'_append_hi {m n : Nat} (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).extractLsb' n m = hi := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  have hge : ¬ (n + i < n) := by omega
  simp [BitVec.getLsbD_append, hi', hge]

private theorem append_extractLsb'_halves {k : Nat} (v : BitVec (k + k)) :
    v.extractLsb' k k ++ v.extractLsb' 0 k = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_append]
  by_cases h : i < k
  · simp [h]
  · have hsub : i - k < k := by omega
    have hadd : k + (i - k) = i := by omega
    simp [h, hsub, hadd]

private theorem getLsbD_append4 (b3 b2 b1 b0 : BitVec 8) {i : Nat} (hi : i < 32) :
    (b3 ++ b2 ++ b1 ++ b0).getLsbD i =
      if i < 8 then b0.getLsbD i
      else if i < 16 then b1.getLsbD (i - 8)
      else if i < 24 then b2.getLsbD (i - 16)
      else b3.getLsbD (i - 24) := by
  simp only [BitVec.getLsbD_append]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · have ha : i - 8 < 8 := by omega
      simp [h1, h2, ha]
    · by_cases h3 : i < 24
      · have ha : ¬ (i - 8 < 8) := by omega
        have hc : i - 8 - 8 = i - 16 := by omega
        have hd : i - 16 < 8 := by omega
        simp [h1, h2, h3, ha, hc, hd]
      · have ha : ¬ (i - 8 < 8) := by omega
        have hb : ¬ (i - 8 - 8 < 8) := by omega
        have hc : i - 8 - 8 - 8 = i - 24 := by omega
        simp [h1, h2, h3, ha, hb, hc]

@[simp] theorem word16OfBytesBE_beBytes16 (v : BitVec 16) :
    word16OfBytesBE (beBytes16 v) 0 = v := by
  simpa [word16OfBytesBE, beBytes16] using append_extractLsb'_halves (k := 8) v

@[simp] theorem word32OfBytesBE_beBytes32 (v : BitVec 32) :
    word32OfBytesBE (beBytes32 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [word32OfBytesBE, beBytes32, List.getD_eq_getElem?_getD,
             List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  rw [getLsbD_append4 _ _ _ _ hi]
  by_cases h1 : i < 8
  · simp [h1]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega]
      · simp [h1, h2, h3, show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega]

theorem beBytes64_append (hi lo : BitVec 32) :
    beBytes64 (hi ++ lo) = beBytes32 hi ++ beBytes32 lo := by
  have heqL : ∀ s, s + 8 ≤ 32 → (hi ++ lo).extractLsb' s 8 = lo.extractLsb' s 8 := fun s hs => by
    calc (hi ++ lo).extractLsb' s 8
        = ((hi ++ lo).extractLsb' 0 32).extractLsb' s 8 := by
            rw [extractLsb'_extractLsb'_le _ 0 32 s 8 hs, Nat.zero_add]
      _ = lo.extractLsb' s 8 := by rw [extractLsb'_append_lo]
  have heqH : ∀ s, s + 8 ≤ 32 → (hi ++ lo).extractLsb' (32 + s) 8 = hi.extractLsb' s 8 :=
    fun s hs => by
      calc (hi ++ lo).extractLsb' (32 + s) 8
          = ((hi ++ lo).extractLsb' 32 32).extractLsb' s 8 := by
              rw [extractLsb'_extractLsb'_le _ 32 32 s 8 hs]
        _ = hi.extractLsb' s 8 := by rw [extractLsb'_append_hi]
  simp only [beBytes64, beBytes32, List.cons_append, List.nil_append]
  rw [heqH 24 (by omega), heqH 16 (by omega), heqH 8 (by omega), heqH 0 (by omega),
      heqL 24 (by omega), heqL 16 (by omega), heqL 8 (by omega), heqL 0 (by omega)]

theorem beBytes128_eq_append_beBytes64 (v : BitVec 128) :
    beBytes128 v = beBytes64 (v.extractLsb' 64 64) ++ beBytes64 (v.extractLsb' 0 64) := rfl

theorem beBytes128_append (hi lo : BitVec 64) :
    beBytes128 (hi ++ lo) = beBytes64 hi ++ beBytes64 lo := by
  rw [beBytes128, extractLsb'_append_hi, extractLsb'_append_lo]

@[simp] theorem word64OfBytesBE_beBytes64 (v : BitVec 64) :
    word64OfBytesBE (beBytes64 v) 0 = v := by
  have hv : v.extractLsb' 32 32 ++ v.extractLsb' 0 32 = v := append_extractLsb'_halves (k := 32) v
  have hbe : beBytes64 v = beBytes32 (v.extractLsb' 32 32) ++ beBytes32 (v.extractLsb' 0 32) := by
    rw [← beBytes64_append, hv]
  have h1 : word32OfBytesBE (beBytes32 (v.extractLsb' 32 32) ++ beBytes32 (v.extractLsb' 0 32)) 0 =
      v.extractLsb' 32 32 := by
    simpa [word32OfBytesBE, beBytes32] using word32OfBytesBE_beBytes32 (v.extractLsb' 32 32)
  have h2 : word32OfBytesBE (beBytes32 (v.extractLsb' 32 32) ++ beBytes32 (v.extractLsb' 0 32)) 4 =
      v.extractLsb' 0 32 := by
    simpa [word32OfBytesBE, beBytes32] using word32OfBytesBE_beBytes32 (v.extractLsb' 0 32)
  rw [hbe, word64OfBytesBE, h1, h2, hv]

@[simp] theorem word128OfBytesBE_beBytes128 (v : BitVec 128) :
    word128OfBytesBE (beBytes128 v) 0 = v := by
  have hv : v = v.extractLsb' 64 64 ++ v.extractLsb' 0 64 :=
    (append_extractLsb'_halves (k := 64) v).symm
  have h1 : word64OfBytesBE (beBytes64 (v.extractLsb' 64 64) ++ beBytes64 (v.extractLsb' 0 64)) 0 =
      v.extractLsb' 64 64 := by
    simpa [word64OfBytesBE, word32OfBytesBE, beBytes64] using
      word64OfBytesBE_beBytes64 (v.extractLsb' 64 64)
  have h2 : word64OfBytesBE (beBytes64 (v.extractLsb' 64 64) ++ beBytes64 (v.extractLsb' 0 64)) 8 =
      v.extractLsb' 0 64 := by
    simpa [word64OfBytesBE, word32OfBytesBE, beBytes64] using
      word64OfBytesBE_beBytes64 (v.extractLsb' 0 64)
  rw [word128OfBytesBE, beBytes128, h1, h2, ← hv]

private theorem drop_take_succ_eq_cons {α : Type} {xs : List α} {off n : Nat} (d : α)
    (h : off + (n + 1) ≤ xs.length) :
    (xs.drop off).take (n + 1) = xs.getD off d :: (xs.drop (off + 1)).take n := by
  have hlt : off < xs.length := by omega
  rw [List.drop_eq_getElem_cons hlt, List.take_succ_cons,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

theorem beBytes16_word16OfBytesBE {xs : List (BitVec 8)} {off : Nat}
    (h : off + 2 ≤ xs.length) :
    beBytes16 (word16OfBytesBE xs off) = (xs.drop off).take 2 := by
  rw [beBytes16, word16OfBytesBE, extractLsb'_append_hi, extractLsb'_append_lo,
      drop_take_succ_eq_cons 0#8 (n := 1) h,
      drop_take_succ_eq_cons 0#8 (n := 0) (by omega), List.take_zero]

theorem beBytes32_word32OfBytesBE {xs : List (BitVec 8)} {off : Nat}
    (h : off + 4 ≤ xs.length) :
    beBytes32 (word32OfBytesBE xs off) = (xs.drop off).take 4 := by
  have hb : ∀ (b0 b1 b2 b3 : BitVec 8), beBytes32 (b0 ++ b1 ++ b2 ++ b3) = [b0, b1, b2, b3] := by
    intro b0 b1 b2 b3
    simp only [beBytes32, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', getLsbD_append4 _ _ _ _ (by omega)]
      simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i < 16) by omega,
            show ¬ (24 + i < 24) by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', getLsbD_append4 _ _ _ _ (by omega)]
      simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i < 16) by omega,
            show 16 + i < 24 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', getLsbD_append4 _ _ _ _ (by omega)]
      simp [hi, show ¬ (8 + i < 8) by omega, show 8 + i < 16 by omega]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      rw [BitVec.getLsbD_extractLsb', getLsbD_append4 _ _ _ _ (by omega)]
      simp [hi]
  rw [word32OfBytesBE, hb,
      drop_take_succ_eq_cons 0#8 (n := 3) h,
      drop_take_succ_eq_cons 0#8 (n := 2) (by omega),
      drop_take_succ_eq_cons 0#8 (n := 1) (by omega),
      drop_take_succ_eq_cons 0#8 (n := 0) (by omega), List.take_zero]

theorem beBytes64_word64OfBytesBE {xs : List (BitVec 8)} {off : Nat}
    (h : off + 8 ≤ xs.length) :
    beBytes64 (word64OfBytesBE xs off) = (xs.drop off).take 8 := by
  rw [word64OfBytesBE, beBytes64_append,
      beBytes32_word32OfBytesBE (by omega), beBytes32_word32OfBytesBE (by omega)]
  simpa [readSlice] using (readSlice_split xs off 8 4 (by omega)).symm

theorem beBytes128_word128OfBytesBE {xs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ xs.length) :
    beBytes128 (word128OfBytesBE xs off) = (xs.drop off).take 16 := by
  rw [word128OfBytesBE, beBytes128_append,
      beBytes64_word64OfBytesBE (by omega), beBytes64_word64OfBytesBE (by omega)]
  simpa [readSlice] using (readSlice_split xs off 16 8 (by omega)).symm

/-! ## Byte-Swap (`bswap16`, `bswap32`, `bswap64`) -/

/-- Reverse the 2 bytes of a 16-bit halfword (`REV16`). -/
@[expose] def bswap16 (v : BitVec 16) : BitVec 16 :=
  v.extractLsb' 0 8 ++ v.extractLsb' 8 8

/-- Reverse the 4 bytes of a 32-bit word (`REV32`). -/
@[expose] def bswap32 (v : BitVec 32) : BitVec 32 :=
  v.extractLsb' 0 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 24 8

/-- Reverse the 8 bytes of a 64-bit doubleword (`REV`). -/
@[expose] def bswap64 (v : BitVec 64) : BitVec 64 :=
  bswap32 (v.extractLsb' 0 32) ++ bswap32 (v.extractLsb' 32 32)

theorem getLsbD_bswap16 (v : BitVec 16) {i : Nat} (hi : i < 16) :
    (bswap16 v).getLsbD i = v.getLsbD ((1 - i / 8) * 8 + i % 8) := by
  simp only [bswap16, BitVec.getLsbD_append]
  by_cases h : i < 8
  · simp [h, show i / 8 = 0 by omega, show i % 8 = i by omega]
  · simp [h, show i / 8 = 1 by omega, show i % 8 = i - 8 by omega, show i - 8 < 8 by omega]

theorem getLsbD_bswap32 (v : BitVec 32) {i : Nat} (hi : i < 32) :
    (bswap32 v).getLsbD i = v.getLsbD ((3 - i / 8) * 8 + i % 8) := by
  rw [bswap32, getLsbD_append4 _ _ _ _ hi]
  by_cases h1 : i < 8
  · simp [h1, show (3 - i / 8) * 8 + i % 8 = 24 + i by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show i - 8 < 8 by omega, show (3 - i / 8) * 8 + i % 8 = 16 + (i - 8) by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show i - 16 < 8 by omega,
              show (3 - i / 8) * 8 + i % 8 = 8 + (i - 16) by omega]
      · simp [h1, h2, h3, show i - 24 < 8 by omega,
              show (3 - i / 8) * 8 + i % 8 = i - 24 by omega]

theorem getLsbD_bswap64 (v : BitVec 64) {i : Nat} (hi : i < 64) :
    (bswap64 v).getLsbD i = v.getLsbD ((7 - i / 8) * 8 + i % 8) := by
  rw [bswap64, BitVec.getLsbD_append]
  by_cases h : i < 32
  · simp only [h, ↓reduceIte, getLsbD_bswap32 _ h, BitVec.getLsbD_extractLsb']
    simp [show (3 - i / 8) * 8 + i % 8 < 32 by omega,
          show 32 + ((3 - i / 8) * 8 + i % 8) = (7 - i / 8) * 8 + i % 8 by omega]
  · simp only [h, ↓reduceIte, getLsbD_bswap32 _ (show i - 32 < 32 by omega),
               BitVec.getLsbD_extractLsb']
    rw [show (3 - (i - 32) / 8) * 8 + (i - 32) % 8 = (7 - i / 8) * 8 + i % 8 by omega]
    simp [show (7 - i / 8) * 8 + i % 8 < 32 by omega]

@[simp] theorem bswap16_bswap16 (v : BitVec 16) : bswap16 (bswap16 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bswap16 _ hi, getLsbD_bswap16 _ (by omega)]; congr 1; omega

@[simp] theorem bswap32_bswap32 (v : BitVec 32) : bswap32 (bswap32 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bswap32 _ hi, getLsbD_bswap32 _ (by omega)]; congr 1; omega

@[simp] theorem bswap64_bswap64 (v : BitVec 64) : bswap64 (bswap64 v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bswap64 _ hi, getLsbD_bswap64 _ (by omega)]; congr 1; omega

@[simp] theorem bswap16_zero : bswap16 0#16 = 0#16 := by decide
@[simp] theorem bswap32_zero : bswap32 0#32 = 0#32 := by decide
@[simp] theorem bswap64_zero : bswap64 0#64 = 0#64 := by decide
@[simp] theorem bswap16_allOnes : bswap16 (BitVec.allOnes 16) = BitVec.allOnes 16 := by decide
@[simp] theorem bswap32_allOnes : bswap32 (BitVec.allOnes 32) = BitVec.allOnes 32 := by decide
@[simp] theorem bswap64_allOnes : bswap64 (BitVec.allOnes 64) = BitVec.allOnes 64 := by decide

@[simp] theorem leBytes16_bswap16 (v : BitVec 16) : Arm64.leBytes16 (bswap16 v) = beBytes16 v := by
  rw [Arm64.leBytes16, beBytes16, bswap16, extractLsb'_append_lo, extractLsb'_append_hi]

@[simp] theorem leBytes32_bswap32 (v : BitVec 32) : Arm64.leBytes32 (bswap32 v) = beBytes32 v := by
  simp only [Arm64.leBytes32, beBytes32, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_bswap32 _ (by omega)]
     simp only [hi, decide_true, Bool.true_and]; congr 1; omega)

@[simp] theorem leBytes64_bswap64 (v : BitVec 64) : Arm64.leBytes64 (bswap64 v) = beBytes64 v := by
  simp only [Arm64.leBytes64, beBytes64, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_extractLsb', getLsbD_bswap64 _ (by omega)]
     simp only [hi, decide_true, Bool.true_and]; congr 1; omega)

@[simp] theorem beBytes16_bswap16 (v : BitVec 16) : beBytes16 (bswap16 v) = Arm64.leBytes16 v := by
  rw [← leBytes16_bswap16, bswap16_bswap16]

@[simp] theorem beBytes32_bswap32 (v : BitVec 32) : beBytes32 (bswap32 v) = Arm64.leBytes32 v := by
  rw [← leBytes32_bswap32, bswap32_bswap32]

@[simp] theorem beBytes64_bswap64 (v : BitVec 64) : beBytes64 (bswap64 v) = Arm64.leBytes64 v := by
  rw [← leBytes64_bswap64, bswap64_bswap64]

theorem word16OfBytesBE_eq_bswap16_le (xs : List (BitVec 8)) (off : Nat) :
    word16OfBytesBE xs off = bswap16 (Arm64.word16OfBytesLE xs off) := by
  rw [word16OfBytesBE, bswap16, Arm64.word16OfBytesLE, extractLsb'_append_lo, extractLsb'_append_hi]

theorem word32OfBytesBE_eq_bswap32_le (xs : List (BitVec 8)) (off : Nat) :
    word32OfBytesBE xs off = bswap32 (Arm64.word32OfBytesLE xs off) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bswap32 _ hi, word32OfBytesBE, Arm64.word32OfBytesLE,
      getLsbD_append4 _ _ _ _ hi, getLsbD_append4 _ _ _ _ (by omega)]
  by_cases h1 : i < 8
  · simp [h1, show ¬ ((3 - i / 8) * 8 + i % 8 < 8) by omega,
          show ¬ ((3 - i / 8) * 8 + i % 8 < 16) by omega,
          show ¬ ((3 - i / 8) * 8 + i % 8 < 24) by omega,
          show (3 - i / 8) * 8 + i % 8 - 24 = i by omega]
  · by_cases h2 : i < 16
    · simp [h1, h2, show ¬ ((3 - i / 8) * 8 + i % 8 < 8) by omega,
            show ¬ ((3 - i / 8) * 8 + i % 8 < 16) by omega,
            show (3 - i / 8) * 8 + i % 8 < 24 by omega,
            show (3 - i / 8) * 8 + i % 8 - 16 = i - 8 by omega]
    · by_cases h3 : i < 24
      · simp [h1, h2, h3, show ¬ ((3 - i / 8) * 8 + i % 8 < 8) by omega,
              show (3 - i / 8) * 8 + i % 8 < 16 by omega,
              show (3 - i / 8) * 8 + i % 8 - 8 = i - 16 by omega]
      · rw [show (3 - i / 8) * 8 + i % 8 = i - 24 by omega]
        simp [h1, h2, h3, show i - 24 < 8 by omega]

theorem word64OfBytesBE_eq_bswap64_le (xs : List (BitVec 8)) (off : Nat) :
    word64OfBytesBE xs off = bswap64 (Arm64.word64OfBytesLE xs off) := by
  rw [word64OfBytesBE, bswap64, Arm64.word64OfBytesLE, extractLsb'_append_lo, extractLsb'_append_hi,
      word32OfBytesBE_eq_bswap32_le, word32OfBytesBE_eq_bswap32_le]

theorem bswap32_xor (a b : BitVec 32) : bswap32 (a ^^^ b) = bswap32 a ^^^ bswap32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi,
      BitVec.getLsbD_xor]

theorem bswap32_and (a b : BitVec 32) : bswap32 (a &&& b) = bswap32 a &&& bswap32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi,
      BitVec.getLsbD_and]

theorem bswap32_or (a b : BitVec 32) : bswap32 (a ||| b) = bswap32 a ||| bswap32 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi,
      BitVec.getLsbD_or]

theorem bswap32_not (a : BitVec 32) : bswap32 (~~~a) = ~~~bswap32 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_not, getLsbD_bswap32 _ hi, getLsbD_bswap32 _ hi, BitVec.getLsbD_not]
  simp [hi, show (3 - i / 8) * 8 + i % 8 < 32 by omega]

theorem bswap64_xor (a b : BitVec 64) : bswap64 (a ^^^ b) = bswap64 a ^^^ bswap64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_xor, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi,
      BitVec.getLsbD_xor]

theorem bswap64_and (a b : BitVec 64) : bswap64 (a &&& b) = bswap64 a &&& bswap64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_and, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi,
      BitVec.getLsbD_and]

theorem bswap64_or (a b : BitVec 64) : bswap64 (a ||| b) = bswap64 a ||| bswap64 b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_or, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi,
      BitVec.getLsbD_or]

theorem bswap64_not (a : BitVec 64) : bswap64 (~~~a) = ~~~bswap64 a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_not, getLsbD_bswap64 _ hi, getLsbD_bswap64 _ hi, BitVec.getLsbD_not]
  simp [hi, show (7 - i / 8) * 8 + i % 8 < 64 by omega]


theorem bswap64_eq_reverse_bytes (v : BitVec 64) :
    bswap64 v = Arm64.word64OfBytesLE (Arm64.leBytes64 v).reverse 0 := by
  rw [← beBytes64_eq_reverse_leBytes64, ← leBytes64_bswap64, word64OfBytesLE_leBytes64]


end AtomSep.Pure
