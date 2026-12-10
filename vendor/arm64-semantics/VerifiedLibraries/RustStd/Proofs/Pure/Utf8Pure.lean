/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure RFC 3629 UTF-8 Theory & `Utf8Error::valid_up_to` Helpers (`VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure`)

- **Layer / Role**: Untrusted pure proof module (`Proofs/Pure`, importing `ProofLib.Pure` only).
- **Purpose**: Self-contained RFC 3629 UTF-8 encoding (`utf8Char`, `utf8`, `ValidUtf8`), strict
  scalar-value decoder (`contBits`, `utf8Decode`) with bijection/injectivity lemmas, executable
  validator (`isCont`, `isUtf8`) proven equivalent to both `ValidUtf8` and Lean's
  `ByteArray.IsValidUTF8` / `ByteArray.validateUTF8` (`utf8ByteArray`), `UTF8_CHAR_WIDTH` table
  model (`expectedUtf8Width`, `allIndexed`), and prefix-validity / irrecoverable-suffix error
  witnesses (`Utf8ErrProp`) for `core::str::converts::from_utf8`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. RFC 3629 Encoding, Decoder, & Executable Validator -/

/-- RFC 3629 §3 shortest-form UTF-8 byte encoding of one Unicode scalar value `c : Char`. -/
@[expose] def utf8Char (c : Char) : List (BitVec 8) :=
  let n := c.toNat
  if n < 0x80 then
    [BitVec.ofNat 8 n]
  else if n < 0x800 then
    [BitVec.ofNat 8 (0xc0 + n / 64), BitVec.ofNat 8 (0x80 + n % 64)]
  else if n < 0x10000 then
    [BitVec.ofNat 8 (0xe0 + n / 4096), BitVec.ofNat 8 (0x80 + n / 64 % 64),
     BitVec.ofNat 8 (0x80 + n % 64)]
  else
    [BitVec.ofNat 8 (0xf0 + n / 262144), BitVec.ofNat 8 (0x80 + n / 4096 % 64),
     BitVec.ofNat 8 (0x80 + n / 64 % 64), BitVec.ofNat 8 (0x80 + n % 64)]

/-- RFC 3629 UTF-8 byte sequence of `cs`. -/
@[expose] def utf8 (cs : List Char) : List (BitVec 8) :=
  cs.flatMap utf8Char

/-- `bs` is well-formed UTF-8 (RFC 3629 §3–§4: shortest-form scalar values, no surrogates). -/
@[expose] def ValidUtf8 (bs : List (BitVec 8)) : Prop :=
  ∃ cs : List Char, utf8 cs = bs

/-- UTF-8 continuation byte `0x80..0xbf`. -/
@[expose] def isCont (b : BitVec 8) : Bool := 0x80#8 ≤ b && b ≤ 0xbf#8

/-- Executable RFC 3629 §4 validator (no overlong forms, surrogates, or scalars above `U+10FFFF`). -/
@[expose] def isUtf8 : List (BitVec 8) → Bool
  | [] => true
  | b0 :: r1 =>
    if b0 ≤ 0x7f#8 then isUtf8 r1 else
    match r1 with
    | [] => false
    | b1 :: r2 =>
      if 0xc2#8 ≤ b0 && b0 ≤ 0xdf#8 then isCont b1 && isUtf8 r2 else
      match r2 with
      | [] => false
      | b2 :: r3 =>
        if b0 == 0xe0#8 then 0xa0#8 ≤ b1 && isCont b1 && isCont b2 && isUtf8 r3
        else if b0 == 0xed#8 then isCont b1 && b1 ≤ 0x9f#8 && isCont b2 && isUtf8 r3
        else if 0xe1#8 ≤ b0 && b0 ≤ 0xef#8 then isCont b1 && isCont b2 && isUtf8 r3 else
        match r3 with
        | [] => false
        | b3 :: r4 =>
          if b0 == 0xf0#8 then 0x90#8 ≤ b1 && isCont b1 && isCont b2 && isCont b3 && isUtf8 r4
          else if b0 == 0xf4#8 then isCont b1 && b1 ≤ 0x8f#8 && isCont b2 && isCont b3 && isUtf8 r4
          else if 0xf1#8 ≤ b0 && b0 ≤ 0xf3#8 then isCont b1 && isCont b2 && isCont b3 && isUtf8 r4
          else false

/-- Extract the 6 payload bits of a UTF-8 continuation byte `0x80..0xbf`. -/
@[expose] def contBits (b : BitVec 8) : Option Nat :=
  if 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf then some (b.toNat - 0x80) else none

/-- Executable strict RFC 3629 UTF-8 decoder (`none` on invalid byte sequences). -/
@[expose] def utf8Decode : List (BitVec 8) → Option (List Char)
  | [] => some []
  | b0 :: rest =>
    if b0.toNat < 0x80 then
      (Char.ofNat b0.toNat :: ·) <$> utf8Decode rest
    else if 0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf then
      match rest with
      | b1 :: r => do
        let c1 ← contBits b1
        (Char.ofNat ((b0.toNat - 0xc0) * 64 + c1) :: ·) <$> utf8Decode r
      | _ => none
    else if 0xe0 ≤ b0.toNat ∧ b0.toNat ≤ 0xef then
      match rest with
      | b1 :: b2 :: r => do
        let c1 ← contBits b1
        let c2 ← contBits b2
        let v := (b0.toNat - 0xe0) * 4096 + c1 * 64 + c2
        if v < 0x800 ∨ (0xd800 ≤ v ∧ v ≤ 0xdfff) then none
        else (Char.ofNat v :: ·) <$> utf8Decode r
      | _ => none
    else if 0xf0 ≤ b0.toNat ∧ b0.toNat ≤ 0xf4 then
      match rest with
      | b1 :: b2 :: b3 :: r => do
        let c1 ← contBits b1
        let c2 ← contBits b2
        let c3 ← contBits b3
        let v := (b0.toNat - 0xf0) * 262144 + c1 * 4096 + c2 * 64 + c3
        if v < 0x10000 ∨ 0x10ffff < v then none
        else (Char.ofNat v :: ·) <$> utf8Decode r
      | _ => none
    else none

/-- `ByteArray` view of `bs : List (BitVec 8)` for `ByteArray.validateUTF8` / `ByteArray.IsValidUTF8`. -/
@[expose] def utf8ByteArray (bs : List (BitVec 8)) : ByteArray :=
  ByteArray.mk (bs.map UInt8.ofBitVec).toArray

@[simp] theorem utf8_nil : utf8 [] = [] := rfl

@[simp] theorem utf8_cons (c : Char) (cs : List Char) :
    utf8 (c :: cs) = utf8Char c ++ utf8 cs := rfl

theorem utf8_append (cs₁ cs₂ : List Char) :
    utf8 (cs₁ ++ cs₂) = utf8 cs₁ ++ utf8 cs₂ := by
  simp [utf8, List.flatMap_append]

/-! ## 2. Decoder Round-Trip & Injectivity -/

private theorem bv8_toNat_of_lt {n : Nat} (h : n < 256) : (BitVec.ofNat 8 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem bv8_ofNat_toNat (b : BitVec 8) : BitVec.ofNat 8 b.toNat = b := by
  simp

private theorem char_ofNat_toNat (c : Char) : Char.ofNat c.toNat = c := by
  rcases c with ⟨val, valid⟩
  have hv : val.toNat.isValidChar := valid
  simp [Char.ofNat, Char.ofNatAux, Char.toNat, hv]

private theorem toNat_char_ofNat {v : Nat} (hv : v.isValidChar) : (Char.ofNat v).toNat = v := by
  have _hlt : v < UInt32.size := by
    unfold Nat.isValidChar at hv
    change v < 4294967296
    omega
  simp [Char.ofNat, Char.ofNatAux, Char.toNat, hv]

private theorem contBits_byte {k : Nat} (hk : k < 64) :
    contBits (BitVec.ofNat 8 (0x80 + k)) = some k := by
  simp only [contBits, bv8_toNat_of_lt (by omega : 0x80 + k < 256)]
  have hbounds : 0x80 ≤ 0x80 + k ∧ 0x80 + k ≤ 0xbf := by omega
  simp only [hbounds, and_self, ite_true, Option.some.injEq]
  omega

private theorem contBits_eq_some {b : BitVec 8} {c : Nat} (h : contBits b = some c) :
    c < 64 ∧ b = BitVec.ofNat 8 (0x80 + c) := by
  unfold contBits at h
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [bv8_toNat_of_lt (by omega)]
    omega
  · simp at h

theorem utf8Decode_utf8Char_append (c : Char) (rest : List (BitVec 8)) :
    utf8Decode (utf8Char c ++ rest) = (c :: ·) <$> utf8Decode rest := by
  have hvalid : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  unfold utf8Char
  dsimp only
  by_cases h1 : c.toNat < 0x80
  · simp only [h1, ite_true, List.singleton_append]
    conv => lhs; unfold utf8Decode
    simp only [bv8_toNat_of_lt (by omega : c.toNat < 256), h1, ite_true, char_ofNat_toNat]
  · by_cases h2 : c.toNat < 0x800
    · simp only [h1, h2, ite_false, ite_true, List.cons_append, List.nil_append]
      conv => lhs; unfold utf8Decode
      have hb0 := bv8_toNat_of_lt (n := 0xc0 + c.toNat / 64) (by omega)
      have hn1 : ¬ (0xc0 + c.toNat / 64 < 0x80) := by omega
      have hn2 : 0xc2 ≤ 0xc0 + c.toNat / 64 ∧ 0xc0 + c.toNat / 64 ≤ 0xdf := by omega
      have hc1 : contBits (BitVec.ofNat 8 (0x80 + c.toNat % 64)) = some (c.toNat % 64) :=
        contBits_byte (by omega)
      have hval : (0xc0 + c.toNat / 64 - 0xc0) * 64 + c.toNat % 64 = c.toNat := by omega
      simp only [hb0, hn1, hn2, and_self, ite_false, ite_true, bind, Option.bind, hc1, hval,
        char_ofNat_toNat]
    · by_cases h3 : c.toNat < 0x10000
      · simp only [h1, h2, h3, ite_false, ite_true, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8Decode
        dsimp only
        have hb0 := bv8_toNat_of_lt (n := 0xe0 + c.toNat / 4096) (by omega)
        have hn1 : ¬ (0xe0 + c.toNat / 4096 < 0x80) := by omega
        have hn2 : ¬ (0xc2 ≤ 0xe0 + c.toNat / 4096 ∧ 0xe0 + c.toNat / 4096 ≤ 0xdf) := by omega
        have hn3 : 0xe0 ≤ 0xe0 + c.toNat / 4096 ∧ 0xe0 + c.toNat / 4096 ≤ 0xef := by omega
        have hc1 : contBits (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64)) = some (c.toNat / 64 % 64) :=
          contBits_byte (by omega)
        have hc2 : contBits (BitVec.ofNat 8 (0x80 + c.toNat % 64)) = some (c.toNat % 64) :=
          contBits_byte (by omega)
        have hval : (0xe0 + c.toNat / 4096 - 0xe0) * 4096 + c.toNat / 64 % 64 * 64 + c.toNat % 64 =
            c.toNat := by omega
        have hok : ¬ (c.toNat < 0x800 ∨ (0xd800 ≤ c.toNat ∧ c.toNat ≤ 0xdfff)) := by omega
        simp only [hb0, hn1, hn2, hn3, and_self, ite_false, ite_true, bind, Option.bind,
          hc1, hc2, hval, hok, char_ofNat_toNat]
      · simp only [h1, h2, h3, ite_false, List.cons_append, List.nil_append]
        conv => lhs; unfold utf8Decode
        dsimp only
        have hb0 := bv8_toNat_of_lt (n := 0xf0 + c.toNat / 262144) (by omega)
        have hn1 : ¬ (0xf0 + c.toNat / 262144 < 0x80) := by omega
        have hn2 : ¬ (0xc2 ≤ 0xf0 + c.toNat / 262144 ∧ 0xf0 + c.toNat / 262144 ≤ 0xdf) := by omega
        have hn3 : ¬ (0xe0 ≤ 0xf0 + c.toNat / 262144 ∧ 0xf0 + c.toNat / 262144 ≤ 0xef) := by omega
        have hn4 : 0xf0 ≤ 0xf0 + c.toNat / 262144 ∧ 0xf0 + c.toNat / 262144 ≤ 0xf4 := by omega
        have hc1 : contBits (BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64)) = some (c.toNat / 4096 % 64) :=
          contBits_byte (by omega)
        have hc2 : contBits (BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64)) = some (c.toNat / 64 % 64) :=
          contBits_byte (by omega)
        have hc3 : contBits (BitVec.ofNat 8 (0x80 + c.toNat % 64)) = some (c.toNat % 64) :=
          contBits_byte (by omega)
        have hval : (0xf0 + c.toNat / 262144 - 0xf0) * 262144 + c.toNat / 4096 % 64 * 4096 +
            c.toNat / 64 % 64 * 64 + c.toNat % 64 = c.toNat := by omega
        have hok : ¬ (c.toNat < 0x10000 ∨ 0x10ffff < c.toNat) := by omega
        simp only [hb0, hn1, hn2, hn3, hn4, and_self, ite_false, ite_true, bind, Option.bind,
          hc1, hc2, hc3, hval, hok, char_ofNat_toNat]

theorem utf8Decode_utf8_append :
    ∀ (cs : List Char) (rest : List (BitVec 8)),
      utf8Decode (utf8 cs ++ rest) = (cs ++ ·) <$> utf8Decode rest
  | [], rest => by
    simp only [utf8, List.flatMap_nil, List.nil_append]
    cases utf8Decode rest <;> rfl
  | c :: cs, rest => by
    change utf8Decode (utf8Char c ++ utf8 cs ++ rest) = _
    rw [List.append_assoc, utf8Decode_utf8Char_append, utf8Decode_utf8_append cs rest]
    cases utf8Decode rest <;> rfl

@[simp] theorem utf8Decode_utf8 (cs : List Char) : utf8Decode (utf8 cs) = some cs := by
  have h := utf8Decode_utf8_append cs []
  rw [List.append_nil] at h
  rw [h, show utf8Decode [] = some [] from rfl]
  change some (cs ++ []) = some cs
  rw [List.append_nil]

theorem utf8_injective {cs₁ cs₂ : List Char} (h : utf8 cs₁ = utf8 cs₂) : cs₁ = cs₂ := by
  have := congrArg utf8Decode h
  rw [utf8Decode_utf8, utf8Decode_utf8] at this
  injection this

private theorem utf8Char_eq_1 {v : Nat} {b0 : BitVec 8}
    (hv : v.isValidChar) (h1 : v < 0x80) (hb0 : BitVec.ofNat 8 v = b0) :
    utf8Char (Char.ofNat v) = [b0] := by
  unfold utf8Char; dsimp only; rw [toNat_char_ofNat hv]; simp only [h1, ite_true, hb0]

private theorem utf8Char_eq_2 {v : Nat} {b0 b1 : BitVec 8}
    (hv : v.isValidChar) (h1 : ¬ v < 0x80) (h2 : v < 0x800)
    (hb0 : BitVec.ofNat 8 (0xc0 + v / 64) = b0) (hb1 : BitVec.ofNat 8 (0x80 + v % 64) = b1) :
    utf8Char (Char.ofNat v) = [b0, b1] := by
  unfold utf8Char; dsimp only; rw [toNat_char_ofNat hv]; simp only [h1, h2, ite_false, ite_true, hb0, hb1]

private theorem utf8Char_eq_3 {v : Nat} {b0 b1 b2 : BitVec 8}
    (hv : v.isValidChar) (h1 : ¬ v < 0x80) (h2 : ¬ v < 0x800) (h3 : v < 0x10000)
    (hb0 : BitVec.ofNat 8 (0xe0 + v / 4096) = b0) (hb1 : BitVec.ofNat 8 (0x80 + v / 64 % 64) = b1)
    (hb2 : BitVec.ofNat 8 (0x80 + v % 64) = b2) :
    utf8Char (Char.ofNat v) = [b0, b1, b2] := by
  unfold utf8Char; dsimp only; rw [toNat_char_ofNat hv]
  simp only [h1, h2, h3, ite_false, ite_true, hb0, hb1, hb2]

private theorem utf8Char_eq_4 {v : Nat} {b0 b1 b2 b3 : BitVec 8}
    (hv : v.isValidChar) (h1 : ¬ v < 0x80) (h2 : ¬ v < 0x800) (h3 : ¬ v < 0x10000)
    (hb0 : BitVec.ofNat 8 (0xf0 + v / 262144) = b0) (hb1 : BitVec.ofNat 8 (0x80 + v / 4096 % 64) = b1)
    (hb2 : BitVec.ofNat 8 (0x80 + v / 64 % 64) = b2) (hb3 : BitVec.ofNat 8 (0x80 + v % 64) = b3) :
    utf8Char (Char.ofNat v) = [b0, b1, b2, b3] := by
  unfold utf8Char; dsimp only; rw [toNat_char_ofNat hv]
  simp only [h1, h2, h3, ite_false, hb0, hb1, hb2, hb3]

theorem utf8_of_utf8Decode :
    (bs : List (BitVec 8)) → (cs : List Char) → utf8Decode bs = some cs → utf8 cs = bs
  | [], cs, h => by
    change some [] = some cs at h
    injection h with h
    subst h; rfl
  | b0 :: rest, cs, h => by
    unfold utf8Decode at h
    dsimp only at h
    by_cases h1 : b0.toNat < 0x80
    · simp only [h1, ite_true] at h
      cases hr : utf8Decode rest with
      | none => rw [hr] at h; cases h
      | some cs' =>
        rw [hr] at h; injection h with h; subst h
        have hv : b0.toNat.isValidChar := Or.inl (by omega)
        change utf8Char (Char.ofNat b0.toNat) ++ utf8 cs' = b0 :: rest
        rw [utf8Char_eq_1 hv h1 (bv8_ofNat_toNat b0), utf8_of_utf8Decode rest cs' hr]; rfl
    · by_cases h2 : 0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf
      · simp only [h1, h2, and_self, ite_false, ite_true] at h
        cases rest with
        | nil => cases h
        | cons b1 r =>
          simp only [bind, Option.bind] at h
          cases hc1 : contBits b1 with
          | none => rw [hc1] at h; cases h
          | some c1 =>
            rw [hc1] at h; dsimp only at h
            cases hr : utf8Decode r with
            | none => rw [hr] at h; cases h
            | some cs' =>
              rw [hr] at h; injection h with h; subst h
              obtain ⟨hc1_lt, rfl⟩ := contBits_eq_some hc1
              have hv_valid : ((b0.toNat - 0xc0) * 64 + c1).isValidChar := Or.inl (by omega)
              have hb0_eq : BitVec.ofNat 8 (0xc0 + ((b0.toNat - 0xc0) * 64 + c1) / 64) = b0 := by
                apply BitVec.eq_of_toNat_eq; rw [bv8_toNat_of_lt (by omega)]; omega
              have hb1_eq : BitVec.ofNat 8 (0x80 + ((b0.toNat - 0xc0) * 64 + c1) % 64) =
                  BitVec.ofNat 8 (0x80 + c1) := by congr 1; omega
              change utf8Char (Char.ofNat ((b0.toNat - 0xc0) * 64 + c1)) ++ utf8 cs' = _
              rw [utf8Char_eq_2 hv_valid (by omega) (by omega) hb0_eq hb1_eq,
                  utf8_of_utf8Decode r cs' hr]
              rfl
      · by_cases h3 : 0xe0 ≤ b0.toNat ∧ b0.toNat ≤ 0xef
        · simp only [h1, h2, h3, and_self, ite_false, ite_true] at h
          rcases hrest : rest with _ | ⟨b1, _ | ⟨b2, r⟩⟩ <;> rw [hrest] at h <;> try cases h
          have _hlen : r.length < rest.length + 1 := by simp [hrest]; omega
          simp only [bind, Option.bind] at h
          cases hc1 : contBits b1 with
          | none => rw [hc1] at h; cases h
          | some c1 =>
            rw [hc1] at h; dsimp only at h
            cases hc2 : contBits b2 with
            | none => rw [hc2] at h; cases h
            | some c2 =>
              rw [hc2] at h; dsimp only at h
              by_cases hbad : (b0.toNat - 0xe0) * 4096 + c1 * 64 + c2 < 0x800 ∨
                  (0xd800 ≤ (b0.toNat - 0xe0) * 4096 + c1 * 64 + c2 ∧
                   (b0.toNat - 0xe0) * 4096 + c1 * 64 + c2 ≤ 0xdfff)
              · simp only [hbad, ite_true] at h; cases h
              · simp only [hbad, ite_false] at h
                cases hr : utf8Decode r with
                | none => rw [hr] at h; cases h
                | some cs' =>
                  rw [hr] at h; injection h with h; subst h
                  obtain ⟨hc1_lt, rfl⟩ := contBits_eq_some hc1
                  obtain ⟨hc2_lt, rfl⟩ := contBits_eq_some hc2
                  let v := (b0.toNat - 0xe0) * 4096 + c1 * 64 + c2
                  have hv_valid : v.isValidChar := by unfold Nat.isValidChar; omega
                  have hb0_eq : BitVec.ofNat 8 (0xe0 + v / 4096) = b0 := by
                    apply BitVec.eq_of_toNat_eq; rw [bv8_toNat_of_lt (by omega)]; omega
                  have hb1_eq : BitVec.ofNat 8 (0x80 + v / 64 % 64) = BitVec.ofNat 8 (0x80 + c1) := by
                    congr 1; omega
                  have hb2_eq : BitVec.ofNat 8 (0x80 + v % 64) = BitVec.ofNat 8 (0x80 + c2) := by
                    congr 1; omega
                  change utf8Char (Char.ofNat v) ++ utf8 cs' = _
                  rw [utf8Char_eq_3 hv_valid (by omega) (by omega) (by omega) hb0_eq hb1_eq hb2_eq,
                      utf8_of_utf8Decode r cs' hr]
                  rfl
        · by_cases h4 : 0xf0 ≤ b0.toNat ∧ b0.toNat ≤ 0xf4
          · simp only [h1, h2, h3, h4, and_self, ite_false, ite_true] at h
            rcases hrest : rest with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r⟩⟩⟩ <;> rw [hrest] at h <;> try cases h
            have _hlen : r.length < rest.length + 1 := by simp [hrest]; omega
            simp only [bind, Option.bind] at h
            cases hc1 : contBits b1 with
            | none => rw [hc1] at h; cases h
            | some c1 =>
              rw [hc1] at h; dsimp only at h
              cases hc2 : contBits b2 with
              | none => rw [hc2] at h; cases h
              | some c2 =>
                rw [hc2] at h; dsimp only at h
                cases hc3 : contBits b3 with
                | none => rw [hc3] at h; cases h
                | some c3 =>
                  rw [hc3] at h; dsimp only at h
                  by_cases hbad : (b0.toNat - 0xf0) * 262144 + c1 * 4096 + c2 * 64 + c3 < 0x10000 ∨
                      0x10ffff < (b0.toNat - 0xf0) * 262144 + c1 * 4096 + c2 * 64 + c3
                  · simp only [hbad, ite_true] at h; cases h
                  · simp only [hbad, ite_false] at h
                    cases hr : utf8Decode r with
                    | none => rw [hr] at h; cases h
                    | some cs' =>
                      rw [hr] at h; injection h with h; subst h
                      obtain ⟨hc1_lt, rfl⟩ := contBits_eq_some hc1
                      obtain ⟨hc2_lt, rfl⟩ := contBits_eq_some hc2
                      obtain ⟨hc3_lt, rfl⟩ := contBits_eq_some hc3
                      let v := (b0.toNat - 0xf0) * 262144 + c1 * 4096 + c2 * 64 + c3
                      have hv_valid : v.isValidChar := Or.inr ⟨by omega, by omega⟩
                      have hb0_eq : BitVec.ofNat 8 (0xf0 + v / 262144) = b0 := by
                        apply BitVec.eq_of_toNat_eq; rw [bv8_toNat_of_lt (by omega)]; omega
                      have hb1_eq : BitVec.ofNat 8 (0x80 + v / 4096 % 64) =
                          BitVec.ofNat 8 (0x80 + c1) := by congr 1; omega
                      have hb2_eq : BitVec.ofNat 8 (0x80 + v / 64 % 64) =
                          BitVec.ofNat 8 (0x80 + c2) := by congr 1; omega
                      have hb3_eq : BitVec.ofNat 8 (0x80 + v % 64) =
                          BitVec.ofNat 8 (0x80 + c3) := by congr 1; omega
                      change utf8Char (Char.ofNat v) ++ utf8 cs' = _
                      rw [utf8Char_eq_4 hv_valid (by omega) (by omega) (by omega)
                            hb0_eq hb1_eq hb2_eq hb3_eq,
                          utf8_of_utf8Decode r cs' hr]
                      rfl
          · simp only [h1, h2, h3, h4, ite_false] at h; cases h
  termination_by bs => bs.length

theorem utf8Decode_eq_some_iff (bs : List (BitVec 8)) (cs : List Char) :
    utf8Decode bs = some cs ↔ utf8 cs = bs :=
  ⟨utf8_of_utf8Decode bs cs, fun h => h ▸ utf8Decode_utf8 cs⟩

/-! ## 3. `isUtf8` ↔ `ValidUtf8` ↔ `ByteArray.validateUTF8` Equivalence -/

private theorem isCont_iff (b : BitVec 8) :
    isCont b = true ↔ 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xbf := by
  simp [isCont, BitVec.le_def]

private theorem isCont_byte {n : Nat} (h1 : 0x80 ≤ n) (h2 : n ≤ 0xbf) :
    isCont (BitVec.ofNat 8 n) = true :=
  (isCont_iff _).mpr (by rw [bv8_toNat_of_lt (by omega)]; exact ⟨h1, h2⟩)

private theorem mkChar (n : Nat) (hv : n < 0xd800 ∨ (0xdfff < n ∧ n < 0x110000)) :
    ∃ c : Char, c.toNat = n :=
  ⟨⟨UInt32.ofNatLT n (by change n < 4294967296; omega),
    by simp only [UInt32.isValidChar, Nat.isValidChar]; exact hv⟩, rfl⟩

private theorem byte_beq_true (a : Nat) (x : BitVec 8) (ha : a < 256) (h : a = x.toNat) :
    (BitVec.ofNat 8 a == x) = true := by
  simp only [beq_iff_eq]
  exact BitVec.eq_of_toNat_eq (by rw [bv8_toNat_of_lt ha, h])

private theorem byte_beq_false (a : Nat) (x : BitVec 8) (ha : a < 256) (h : a ≠ x.toNat) :
    (BitVec.ofNat 8 a == x) = false := by
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  exact h (by rw [← heq, bv8_toNat_of_lt ha])

private theorem byte_range_false (a : Nat) (lo hi : BitVec 8) (ha : a < 256)
    (h : ¬ (lo.toNat ≤ a ∧ a ≤ hi.toNat)) :
    (lo ≤ BitVec.ofNat 8 a && BitVec.ofNat 8 a ≤ hi) = false := by
  simp only [Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not,
    BitVec.le_def, bv8_toNat_of_lt ha]
  omega

private theorem byte_range_true (a : Nat) (lo hi : BitVec 8) (ha : a < 256)
    (h : lo.toNat ≤ a ∧ a ≤ hi.toNat) :
    (lo ≤ BitVec.ofNat 8 a && BitVec.ofNat 8 a ≤ hi) = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.le_def, bv8_toNat_of_lt ha]
  exact h

theorem isUtf8_utf8Char_append (c : Char) (r : List (BitVec 8)) :
    isUtf8 (utf8Char c ++ r) = isUtf8 r := by
  have hcv : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  unfold utf8Char; dsimp only
  by_cases h1 : c.toNat < 0x80
  · simp only [h1, ↓reduceIte, List.cons_append, List.nil_append]
    conv => lhs; unfold isUtf8
    simp [show BitVec.ofNat 8 c.toNat ≤ 0x7f#8 by
      rw [BitVec.le_def, bv8_toNat_of_lt (by omega)]; simp; omega]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : c.toNat < 0x800
    · simp only [h2, ↓reduceIte, List.cons_append, List.nil_append]
      conv => lhs; unfold isUtf8
      have hb0_gt : ¬ BitVec.ofNat 8 (0xc0 + c.toNat / 64) ≤ 0x7f#8 := by
        rw [BitVec.le_def, bv8_toNat_of_lt (by omega)]; simp; omega
      simp only [hb0_gt, ↓reduceIte,
        byte_range_true (0xc0 + c.toNat / 64) 0xc2#8 0xdf#8 (by omega) (by simp; omega),
        isCont_byte (n := 0x80 + c.toNat % 64) (by omega) (by omega), Bool.true_and]
    · simp only [h2, ↓reduceIte]
      by_cases h3 : c.toNat < 0x10000
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold isUtf8
        have hb0_toNat := bv8_toNat_of_lt (n := 0xe0 + c.toNat / 4096) (by omega)
        have hb1_toNat := bv8_toNat_of_lt (n := 0x80 + c.toNat / 64 % 64) (by omega)
        have hb0_gt : ¬ BitVec.ofNat 8 (0xe0 + c.toNat / 4096) ≤ 0x7f#8 := by
          rw [BitVec.le_def, hb0_toNat]; simp; omega
        have hc1 := isCont_byte (n := 0x80 + c.toNat / 64 % 64) (by omega) (by omega)
        have hc2 := isCont_byte (n := 0x80 + c.toNat % 64) (by omega) (by omega)
        simp only [hb0_gt, ↓reduceIte,
          byte_range_false (0xe0 + c.toNat / 4096) 0xc2#8 0xdf#8 (by omega) (by simp; omega),
          Bool.false_eq_true]
        by_cases he0 : c.toNat < 0x1000
        · simp [byte_beq_true (0xe0 + c.toNat / 4096) 0xe0#8 (by omega) (by simp; omega),
            show 0xa0#8 ≤ BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64) by
              rw [BitVec.le_def, hb1_toNat]; simp; omega, hc1, hc2]
        · have hbe0 := byte_beq_false (0xe0 + c.toNat / 4096) 0xe0#8 (by omega) (by simp; omega)
          by_cases hed : 0xd000 ≤ c.toNat ∧ c.toNat < 0xd800
          · simp [hbe0, byte_beq_true (0xe0 + c.toNat / 4096) 0xed#8 (by omega) (by simp; omega),
              show BitVec.ofNat 8 (0x80 + c.toNat / 64 % 64) ≤ 0x9f#8 by
                rw [BitVec.le_def, hb1_toNat]; simp; omega, hc1, hc2]
          · simp only [hbe0, byte_beq_false (0xe0 + c.toNat / 4096) 0xed#8 (by omega) (by simp; omega),
              byte_range_true (0xe0 + c.toNat / 4096) 0xe1#8 0xef#8 (by omega) (by simp; omega),
              Bool.false_eq_true, ↓reduceIte, hc1, hc2, Bool.true_and]
      · simp only [h3, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold isUtf8
        have hb0_toNat := bv8_toNat_of_lt (n := 0xf0 + c.toNat / 262144) (by omega)
        have hb1_toNat := bv8_toNat_of_lt (n := 0x80 + c.toNat / 4096 % 64) (by omega)
        have hb0_gt : ¬ BitVec.ofNat 8 (0xf0 + c.toNat / 262144) ≤ 0x7f#8 := by
          rw [BitVec.le_def, hb0_toNat]; simp; omega
        have hc1 := isCont_byte (n := 0x80 + c.toNat / 4096 % 64) (by omega) (by omega)
        have hc2 := isCont_byte (n := 0x80 + c.toNat / 64 % 64) (by omega) (by omega)
        have hc3 := isCont_byte (n := 0x80 + c.toNat % 64) (by omega) (by omega)
        simp only [hb0_gt, ↓reduceIte,
          byte_range_false (0xf0 + c.toNat / 262144) 0xc2#8 0xdf#8 (by omega) (by simp; omega),
          byte_beq_false (0xf0 + c.toNat / 262144) 0xe0#8 (by omega) (by simp; omega),
          byte_beq_false (0xf0 + c.toNat / 262144) 0xed#8 (by omega) (by simp; omega),
          byte_range_false (0xf0 + c.toNat / 262144) 0xe1#8 0xef#8 (by omega) (by simp; omega),
          Bool.false_eq_true]
        by_cases hf0 : c.toNat < 0x40000
        · simp [byte_beq_true (0xf0 + c.toNat / 262144) 0xf0#8 (by omega) (by simp; omega), hc1, hc2, hc3,
            show 0x90#8 ≤ BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64) by
              rw [BitVec.le_def, hb1_toNat]; simp; omega]
        · have hbf0 := byte_beq_false (0xf0 + c.toNat / 262144) 0xf0#8 (by omega) (by simp; omega)
          by_cases hf4 : 0x100000 ≤ c.toNat
          · simp [hbf0, byte_beq_true (0xf0 + c.toNat / 262144) 0xf4#8 (by omega) (by simp; omega),
              hc1, hc2, hc3,
              show BitVec.ofNat 8 (0x80 + c.toNat / 4096 % 64) ≤ 0x8f#8 by
                rw [BitVec.le_def, hb1_toNat]; simp; omega]
          · simp only [hbf0, byte_beq_false (0xf0 + c.toNat / 262144) 0xf4#8 (by omega) (by simp; omega),
              byte_range_true (0xf0 + c.toNat / 262144) 0xf1#8 0xf3#8 (by omega) (by simp; omega),
              Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3, Bool.true_and]

@[simp] theorem isUtf8_utf8 : ∀ cs : List Char, isUtf8 (utf8 cs) = true
  | [] => rfl
  | c :: cs => by rw [utf8_cons, isUtf8_utf8Char_append]; exact isUtf8_utf8 cs

private theorem utf8_of_isUtf8 : ∀ bs : List (BitVec 8), isUtf8 bs = true → ∃ cs : List Char, utf8 cs = bs
  | [], _ => ⟨[], rfl⟩
  | b0 :: r1, h => by
    unfold isUtf8 at h
    by_cases h1 : b0 ≤ 0x7f#8
    · simp only [h1, ↓reduceIte] at h
      have : b0.toNat ≤ 0x7f := by simpa [BitVec.le_def] using h1
      obtain ⟨c, hc⟩ := mkChar b0.toNat (by omega)
      obtain ⟨cs, hcs⟩ := utf8_of_isUtf8 r1 h
      exact ⟨c :: cs, by
        rw [utf8_cons, hcs]
        simp [utf8Char, hc, show b0.toNat < 0x80 by omega, BitVec.ofNat_toNat]⟩
    · simp only [h1, ↓reduceIte] at h
      match r1 with
      | [] => cases h
      | b1 :: r2 =>
        by_cases h2 : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = true
        · simp only [h2, ↓reduceIte, Bool.and_eq_true] at h
          have : 0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf := by
            simpa [Bool.and_eq_true, BitVec.le_def] using h2
          have := (isCont_iff b1).mp h.1
          let n := (b0.toNat - 0xc0) * 64 + (b1.toNat - 0x80)
          obtain ⟨c, hc⟩ := mkChar n (by omega)
          obtain ⟨cs, hcs⟩ := utf8_of_isUtf8 r2 h.2
          refine ⟨c :: cs, ?_⟩
          rw [utf8_cons, hcs]
          simp only [utf8Char, hc, show ¬ n < 0x80 by omega, show n < 0x800 by omega,
            ↓reduceIte, List.cons_append, List.nil_append]
          rw [show 0xc0 + n / 64 = b0.toNat by omega, show 0x80 + n % 64 = b1.toNat by omega,
            bv8_ofNat_toNat, bv8_ofNat_toNat]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
          match r2 with
          | [] => cases h
          | b2 :: r3 =>
            have step3 (hb0 : 0xe0 ≤ b0.toNat ∧ b0.toNat ≤ 0xef) (hb1 : isCont b1 = true)
                (hb2 : isCont b2 = true) (hr3 : isUtf8 r3 = true)
                (hv : let n := (b0.toNat - 0xe0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
                      0x800 ≤ n ∧ (n < 0xd800 ∨ (0xdfff < n ∧ n < 0x10000))) :
                ∃ cs : List Char, utf8 cs = b0 :: b1 :: b2 :: r3 := by
              have := (isCont_iff b1).mp hb1
              have := (isCont_iff b2).mp hb2
              let n := (b0.toNat - 0xe0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
              obtain ⟨c, hc⟩ := mkChar n (by omega)
              obtain ⟨cs, hcs⟩ := utf8_of_isUtf8 r3 hr3
              refine ⟨c :: cs, ?_⟩
              rw [utf8_cons, hcs]
              simp only [utf8Char, hc, show ¬ n < 0x80 by omega, show ¬ n < 0x800 by omega,
                show n < 0x10000 by omega, ↓reduceIte, List.cons_append, List.nil_append]
              rw [show 0xe0 + n / 4096 = b0.toNat by omega,
                show 0x80 + n / 64 % 64 = b1.toNat by omega,
                show 0x80 + n % 64 = b2.toNat by omega,
                bv8_ofNat_toNat, bv8_ofNat_toNat, bv8_ofNat_toNat]
            by_cases he0 : (b0 == 0xe0#8) = true
            · simp only [he0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
              have : b0.toNat = 0xe0 := by rcases beq_iff_eq.mp he0 with rfl; rfl
              have : 0xa0 ≤ b1.toNat := by simpa [BitVec.le_def] using h.1.1.1
              have := (isCont_iff b1).mp h.1.1.2
              have := (isCont_iff b2).mp h.1.2
              exact step3 (by omega) h.1.1.2 h.1.2 h.2 (by dsimp only; omega)
            · simp only [he0, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hed : (b0 == 0xed#8) = true
              · simp only [hed, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
                have : b0.toNat = 0xed := by rcases beq_iff_eq.mp hed with rfl; rfl
                have : b1.toNat ≤ 0x9f := by simpa [BitVec.le_def] using h.1.1.2
                have := (isCont_iff b1).mp h.1.1.1
                have := (isCont_iff b2).mp h.1.2
                exact step3 (by omega) h.1.1.1 h.1.2 h.2 (by dsimp only; omega)
              · simp only [hed, Bool.false_eq_true, ↓reduceIte] at h
                by_cases he1 : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = true
                · simp only [he1, ↓reduceIte, Bool.and_eq_true] at h
                  have : 0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xef := by
                    simpa [Bool.and_eq_true, BitVec.le_def] using he1
                  have : b0.toNat ≠ 0xed := fun hc =>
                    beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hed)
                      (BitVec.eq_of_toNat_eq (by simpa using hc))
                  have := (isCont_iff b1).mp h.1.1
                  have := (isCont_iff b2).mp h.1.2
                  exact step3 (by omega) h.1.1 h.1.2 h.2 (by dsimp only; omega)
                · simp only [he1, Bool.false_eq_true, ↓reduceIte] at h
                  match r3 with
                  | [] => cases h
                  | b3 :: r4 =>
                    have step4 (hb0 : 0xf0 ≤ b0.toNat ∧ b0.toNat ≤ 0xf4) (hb1 : isCont b1 = true)
                        (hb2 : isCont b2 = true) (hb3 : isCont b3 = true) (hr4 : isUtf8 r4 = true)
                        (hv : let n := (b0.toNat - 0xf0) * 262144 + (b1.toNat - 0x80) * 4096 +
                                       (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
                              0x10000 ≤ n ∧ n < 0x110000) :
                        ∃ cs : List Char, utf8 cs = b0 :: b1 :: b2 :: b3 :: r4 := by
                      have := (isCont_iff b1).mp hb1
                      have := (isCont_iff b2).mp hb2
                      have := (isCont_iff b3).mp hb3
                      let n := (b0.toNat - 0xf0) * 262144 + (b1.toNat - 0x80) * 4096 +
                               (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
                      obtain ⟨c, hc⟩ := mkChar n (by omega)
                      obtain ⟨cs, hcs⟩ := utf8_of_isUtf8 r4 hr4
                      refine ⟨c :: cs, ?_⟩
                      rw [utf8_cons, hcs]
                      simp only [utf8Char, hc, show ¬ n < 0x80 by omega, show ¬ n < 0x800 by omega,
                        show ¬ n < 0x10000 by omega, ↓reduceIte, List.cons_append, List.nil_append]
                      rw [show 0xf0 + n / 262144 = b0.toNat by omega,
                        show 0x80 + n / 4096 % 64 = b1.toNat by omega,
                        show 0x80 + n / 64 % 64 = b2.toNat by omega,
                        show 0x80 + n % 64 = b3.toNat by omega,
                        bv8_ofNat_toNat, bv8_ofNat_toNat,
                        bv8_ofNat_toNat, bv8_ofNat_toNat]
                    by_cases hf0 : (b0 == 0xf0#8) = true
                    · simp only [hf0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
                      have : b0.toNat = 0xf0 := by rcases beq_iff_eq.mp hf0 with rfl; rfl
                      have : 0x90 ≤ b1.toNat := by simpa [BitVec.le_def] using h.1.1.1.1
                      have := (isCont_iff b1).mp h.1.1.1.2
                      have := (isCont_iff b2).mp h.1.1.2
                      have := (isCont_iff b3).mp h.1.2
                      exact step4 (by omega) h.1.1.1.2 h.1.1.2 h.1.2 h.2 (by dsimp only; omega)
                    · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases hf4 : (b0 == 0xf4#8) = true
                      · simp only [hf4, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
                        have : b0.toNat = 0xf4 := by rcases beq_iff_eq.mp hf4 with rfl; rfl
                        have : b1.toNat ≤ 0x8f := by simpa [BitVec.le_def] using h.1.1.1.2
                        have := (isCont_iff b1).mp h.1.1.1.1
                        have := (isCont_iff b2).mp h.1.1.2
                        have := (isCont_iff b3).mp h.1.2
                        exact step4 (by omega) h.1.1.1.1 h.1.1.2 h.1.2 h.2 (by dsimp only; omega)
                      · simp only [hf4, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases hf1 : (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = true
                        · simp only [hf1, ↓reduceIte, Bool.and_eq_true] at h
                          have : 0xf1 ≤ b0.toNat ∧ b0.toNat ≤ 0xf3 := by
                            simpa [Bool.and_eq_true, BitVec.le_def] using hf1
                          have := (isCont_iff b1).mp h.1.1.1
                          have := (isCont_iff b2).mp h.1.1.2
                          have := (isCont_iff b3).mp h.1.2
                          exact step4 (by omega) h.1.1.1 h.1.1.2 h.1.2 h.2 (by dsimp only; omega)
                        · simp only [hf1, Bool.false_eq_true, ↓reduceIte] at h

/-- Executable `isUtf8` agrees with the constructive RFC 3629 UTF-8 encoder `utf8`. -/
theorem isUtf8_eq_true_iff (bs : List (BitVec 8)) :
    isUtf8 bs = true ↔ ∃ cs : List Char, utf8 cs = bs :=
  ⟨utf8_of_isUtf8 bs, fun ⟨cs, h⟩ => h ▸ isUtf8_utf8 cs⟩

theorem validUtf8_iff_isUtf8 (bs : List (BitVec 8)) : ValidUtf8 bs ↔ isUtf8 bs = true :=
  (isUtf8_eq_true_iff bs).symm

theorem isUtf8_append {a b : List (BitVec 8)} (ha : isUtf8 a = true) (hb : isUtf8 b = true) :
    isUtf8 (a ++ b) = true := by
  obtain ⟨cs₁, rfl⟩ := (isUtf8_eq_true_iff a).mp ha
  obtain ⟨cs₂, rfl⟩ := (isUtf8_eq_true_iff b).mp hb
  exact (isUtf8_eq_true_iff _).mpr ⟨cs₁ ++ cs₂, utf8_append cs₁ cs₂⟩

theorem isUtf8_of_append_left {a b : List (BitVec 8)}
    (ha : isUtf8 a = true) (hab : isUtf8 (a ++ b) = true) :
    isUtf8 b = true := by
  obtain ⟨cs₁, rfl⟩ := (isUtf8_eq_true_iff a).mp ha
  obtain ⟨cs, hcs⟩ := (isUtf8_eq_true_iff (utf8 cs₁ ++ b)).mp hab
  have hdec : utf8Decode (utf8 cs₁ ++ b) = some cs := (utf8Decode_eq_some_iff _ cs).mpr hcs
  rw [utf8Decode_utf8_append] at hdec
  cases hb : utf8Decode b with
  | none => simp [hb] at hdec
  | some cs₂ => exact (isUtf8_eq_true_iff b).mpr ⟨cs₂, utf8_of_utf8Decode b cs₂ hb⟩

@[simp] theorem isUtf8_append_of_valid_left {a : List (BitVec 8)} (ha : isUtf8 a = true)
    (b : List (BitVec 8)) :
    isUtf8 (a ++ b) = isUtf8 b := by
  cases hb : isUtf8 b
  · apply Bool.eq_false_iff.mpr; intro hab
    exact absurd (isUtf8_of_append_left ha hab) (by simp [hb])
  · exact isUtf8_append ha hb

private theorem map_toBitVec_ofBitVec :
    ∀ (bs : List (BitVec 8)), (bs.map UInt8.ofBitVec).map UInt8.toBitVec = bs
  | [] => rfl
  | _ :: tl => congrArg (_ :: ·) (map_toBitVec_ofBitVec tl)

private theorem map_ofBitVec_inj {bs₁ bs₂ : List (BitVec 8)}
    (h : bs₁.map UInt8.ofBitVec = bs₂.map UInt8.ofBitVec) : bs₁ = bs₂ := by
  have := congrArg (List.map UInt8.toBitVec) h
  rwa [map_toBitVec_ofBitVec, map_toBitVec_ofBitVec] at this

private theorem uint8_ofBitVec_byte_add (a k : Nat) :
    UInt8.ofBitVec (BitVec.ofNat 8 (k + a)) = UInt8.ofNat (a + k) :=
  congrArg UInt8.ofNat (Nat.add_comm k a)

private theorem utf8Char_map_ofBitVec (c : Char) :
    (utf8Char c).map UInt8.ofBitVec = String.utf8EncodeChar c := by
  have hcv : c.toNat < 0xd800 ∨ (0xdfff < c.toNat ∧ c.toNat < 0x110000) := c.valid
  have htn : c.val.toNat = c.toNat := rfl
  unfold utf8Char
  rw [String.utf8EncodeChar.eq_1 c, htn]
  dsimp only
  by_cases h1 : c.toNat < 128
  · have h1' : c.toNat ≤ 127 := by omega
    simp only [h1, h1', ↓reduceIte, List.map_cons, List.map_nil]
    rfl
  · have h1' : ¬ (c.toNat ≤ 127) := by omega
    by_cases h2 : c.toNat < 2048
    · have h2' : c.toNat ≤ 2047 := by omega
      simp only [h1, h1', h2, h2', ↓reduceIte, List.map_cons, List.map_nil]
      have hm0 : c.toNat / 64 % 32 = c.toNat / 64 := Nat.mod_eq_of_lt (by omega)
      rw [hm0]
      exact List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
        List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _, rfl⟩⟩
    · have h2' : ¬ (c.toNat ≤ 2047) := by omega
      by_cases h3 : c.toNat < 65536
      · have h3' : c.toNat ≤ 65535 := by omega
        simp only [h1, h1', h2, h2', h3, h3', ↓reduceIte, List.map_cons, List.map_nil]
        have hm0 : c.toNat / 4096 % 16 = c.toNat / 4096 := Nat.mod_eq_of_lt (by omega)
        rw [hm0]
        exact List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
          List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
            List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _, rfl⟩⟩⟩
      · have h3' : ¬ (c.toNat ≤ 65535) := by omega
        simp only [h1, h1', h2, h2', h3, h3', ↓reduceIte, List.map_cons, List.map_nil]
        have hm0 : c.toNat / 262144 % 8 = c.toNat / 262144 := Nat.mod_eq_of_lt (by omega)
        rw [hm0]
        exact List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
          List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
            List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _,
              List.cons_eq_cons.mpr ⟨uint8_ofBitVec_byte_add _ _, rfl⟩⟩⟩⟩

private theorem utf8_map_ofBitVec :
    ∀ (cs : List Char), (utf8 cs).map UInt8.ofBitVec = cs.flatMap String.utf8EncodeChar
  | [] => rfl
  | c :: cs => by
    rw [utf8_cons, List.map_append, List.flatMap_cons, utf8Char_map_ofBitVec, utf8_map_ofBitVec cs]

theorem utf8ByteArray_isValidUTF8_iff_validUtf8 (bs : List (BitVec 8)) :
    (utf8ByteArray bs).IsValidUTF8 ↔ ValidUtf8 bs := by
  unfold utf8ByteArray ValidUtf8
  constructor
  · rintro ⟨cs, hba⟩
    rw [List.utf8Encode.eq_1] at hba
    have hlist : bs.map UInt8.ofBitVec = cs.flatMap String.utf8EncodeChar := by
      have hd := congrArg (fun x : ByteArray => x.data.toList) hba
      rw [List.toList_data_toByteArray] at hd
      exact hd
    rw [← utf8_map_ofBitVec cs] at hlist
    exact ⟨cs, (map_ofBitVec_inj hlist).symm⟩
  · rintro ⟨cs, rfl⟩
    refine ⟨cs, ?_⟩
    rw [List.utf8Encode.eq_1, ← utf8_map_ofBitVec cs]
    exact congrArg ByteArray.mk List.data_toByteArray.symm

theorem utf8ByteArray_isValidUTF8_iff_isUtf8 (bs : List (BitVec 8)) :
    (utf8ByteArray bs).IsValidUTF8 ↔ isUtf8 bs = true :=
  (utf8ByteArray_isValidUTF8_iff_validUtf8 bs).trans (validUtf8_iff_isUtf8 bs)

theorem validateUTF8_utf8ByteArray_eq_isUtf8 (bs : List (BitVec 8)) :
    (utf8ByteArray bs).validateUTF8 = isUtf8 bs := by
  apply Bool.eq_iff_iff.mpr
  exact ByteArray.validateUTF8_eq_true_iff.trans (utf8ByteArray_isValidUTF8_iff_isUtf8 bs)

theorem non_ascii_of_isUtf8_false :
    ∀ {bs : List (BitVec 8)}, isUtf8 bs = false → ∃ b ∈ bs, 128 ≤ b.toNat
  | [], h => Bool.noConfusion h
  | b0 :: tl, h => by
    by_cases hb0 : b0.toNat < 128
    · have hle : b0 ≤ 0x7f#8 := BitVec.le_def.mpr (by change b0.toNat ≤ 127; omega)
      unfold isUtf8 at h
      simp only [hle, ↓reduceIte] at h
      obtain ⟨b, hmem, hge⟩ := non_ascii_of_isUtf8_false h
      exact ⟨b, List.mem_cons_of_mem b0 hmem, hge⟩
    · exact ⟨b0, List.mem_cons_self, by omega⟩

/-! ## 4. Indexed Byte-Table Lookup, `UTF8_CHAR_WIDTH`, & Width-Dispatched Step Lemmas -/

/-- Walk a byte list in `O(N)` checking `p (base + i) xs[i]`. -/
@[expose] def allIndexed (p : Nat → BitVec 8 → Bool) : List (BitVec 8) → Nat → Bool
  | [], _ => true
  | b :: bs, i => p i b && allIndexed p bs (i + 1)

theorem allIndexed_getElem {p : Nat → BitVec 8 → Bool} :
    ∀ (xs : List (BitVec 8)) (base i : Nat) (h : i < xs.length),
      allIndexed p xs base = true → p (base + i) (xs[i]'h) = true
  | [], _, _, h, _ => by simp at h
  | b :: bs, base, 0, _, hall => by
    simp only [allIndexed, Bool.and_eq_true] at hall; simpa using hall.1
  | _ :: bs, base, i + 1, h, hall => by
    simp only [allIndexed, Bool.and_eq_true] at hall
    have ih := allIndexed_getElem bs (base + 1) i (Nat.lt_of_succ_lt_succ h) hall.2
    rwa [show base + 1 + i = base + (i + 1) by omega] at ih

/-- Expected `UTF8_CHAR_WIDTH[b]` entry (`1` ASCII, `2` `0xC2..0xDF`, `3` `0xE0..0xEF`,
    `4` `0xF0..0xF4`, `0` invalid/continuation). -/
@[expose] def expectedUtf8Width (b : Nat) : Nat :=
  if b ≤ 0x7f then 1
  else if 0xc2 ≤ b ∧ b ≤ 0xdf then 2
  else if 0xe0 ≤ b ∧ b ≤ 0xef then 3
  else if 0xf0 ≤ b ∧ b ≤ 0xf4 then 4
  else 0

theorem ofAllByte8Forall {p : BitVec 8 → Prop} [DecidablePred p]
    (hall : (List.range 16).all (fun hi =>
      (List.range 16).all (fun lo =>
        decide (p (BitVec.ofNat 8 (16 * hi + lo))))) = true) :
    ∀ (b : BitVec 8), p b := by
  intro b
  have hhi : b.toNat / 16 ∈ List.range 16 := List.mem_range.mpr (by have := b.isLt; omega)
  have hlo : b.toNat % 16 ∈ List.range 16 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp hall (b.toNat / 16) hhi
  have h2 := of_decide_eq_true (List.all_eq_true.mp h1 (b.toNat % 16) hlo)
  have heq : 16 * (b.toNat / 16) + b.toNat % 16 = b.toNat := Nat.div_add_mod b.toNat 16
  rwa [heq, BitVec.ofNat_toNat] at h2

local macro "utf8_byte8_decide " b:term : tactic =>
  `(tactic| (generalize ($b : BitVec 8) = b_tmp; revert b_tmp; exact ofAllByte8Forall (by decide)))

theorem byteSign7FalseLt128 {b : BitVec 8} (h : b.getLsbD 7 = false) : b.toNat < 128 := by
  have hle : b ≤ 0x7f#8 := by revert h; utf8_byte8_decide b
  have htn := BitVec.le_def.mp hle
  have h7f : (0x7f#8 : BitVec 8).toNat = 127 := rfl; omega

theorem byteSign7TrueNotLe7f {b : BitVec 8} (h : b.getLsbD 7 = true) : ¬ (b ≤ 0x7f#8) := by
  revert h; utf8_byte8_decide b

theorem isUtf8_cons_ascii {b : BitVec 8} {r : List (BitVec 8)} (hb : b.toNat < 128) :
    isUtf8 (b :: r) = isUtf8 r := by
  have hle : b ≤ 0x7f#8 := BitVec.le_def.mpr (by
    have h7f : (0x7f#8 : BitVec 8).toNat = 127 := rfl; omega)
  conv => lhs; unfold isUtf8
  simp [hle]

theorem isUtf8_append_ascii :
    ∀ {a r : List (BitVec 8)}, (∀ b ∈ a, b.toNat < 128) → isUtf8 (a ++ r) = isUtf8 r
  | [], _, _ => rfl
  | b :: a, r, ha => by
    rw [List.cons_append, isUtf8_cons_ascii (ha b List.mem_cons_self)]
    exact isUtf8_append_ascii (fun x hx => ha x (List.mem_cons_of_mem b hx))

theorem isUtf8_singleton_non_ascii {b0 : BitVec 8} (h0 : ¬ (b0 ≤ 0x7f#8)) :
    isUtf8 [b0] = false := by unfold isUtf8; simp [h0]

theorem isUtf8_width0_false {b0 : BitVec 8}
    (h0 : ¬ (b0 ≤ 0x7f#8)) (hw : expectedUtf8Width b0.toNat = 0) (r1 : List (BitVec 8)) :
    isUtf8 (b0 :: r1) = false := by
  have h_not2 : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not3a : (b0 == 0xe0#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not3b : (b0 == 0xed#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not3c : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not4a : (b0 == 0xf0#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not4b : (b0 == 0xf4#8) = false := by revert h0 hw; utf8_byte8_decide b0
  have h_not4c : (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = false := by revert h0 hw; utf8_byte8_decide b0
  rcases r1 with _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, r4⟩⟩⟩
  · unfold isUtf8; simp [h0]
  · unfold isUtf8; simp [h0, h_not2]
  · unfold isUtf8; simp [h0, h_not2, h_not3a, h_not3b, h_not3c]
  · conv => lhs; unfold isUtf8
    simp [h0, h_not2, h_not3a, h_not3b, h_not3c, h_not4a, h_not4b, h_not4c]

theorem isUtf8_width2_eq {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 2) (r2 : List (BitVec 8)) :
    isUtf8 (b0 :: b1 :: r2) = (isCont b1 && isUtf8 r2) := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  have h2 : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = true := by revert hw; utf8_byte8_decide b0
  conv => lhs; unfold isUtf8
  simp [h0, h2]

theorem isUtf8_width3_eq {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 3) (r2 : List (BitVec 8)) :
    isUtf8 (b0 :: b1 :: r2) =
      let ok1 :=
        if b0 == 0xe0#8 then 0xa0#8 ≤ b1 && isCont b1
        else if b0 == 0xed#8 then isCont b1 && b1 ≤ 0x9f#8
        else isCont b1
      match r2 with
      | [] => false
      | b2 :: r3 => ok1 && isCont b2 && isUtf8 r3 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  have h2 : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = false := by revert hw; utf8_byte8_decide b0
  have h3 : (b0 != 0xe0#8 → (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = true) := by
    revert hw; utf8_byte8_decide b0
  cases r2 with
  | nil => conv => lhs; unfold isUtf8; simp [h0, h2]
  | cons b2 r3 =>
    conv => lhs; unfold isUtf8
    by_cases he0 : (b0 == 0xe0#8) = true
    · simp [h0, h2, he0, Bool.and_assoc]
    · have he0f : (b0 == 0xe0#8) = false := Bool.eq_false_iff.mpr he0
      have h3t : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = true := h3 (by simpa [bne] using he0f)
      by_cases hed : (b0 == 0xed#8) = true
      · simp [h0, h2, he0f, hed, Bool.and_assoc]
      · have hedf : (b0 == 0xed#8) = false := Bool.eq_false_iff.mpr hed
        simp [h0, h2, he0f, hedf, h3t, Bool.and_assoc]

theorem isUtf8_width4_eq {b0 b1 : BitVec 8}
    (hw : expectedUtf8Width b0.toNat = 4) (r2 : List (BitVec 8)) :
    isUtf8 (b0 :: b1 :: r2) =
      let ok1 :=
        if b0 == 0xf0#8 then 0x90#8 ≤ b1 && isCont b1
        else if b0 == 0xf4#8 then isCont b1 && b1 ≤ 0x8f#8
        else isCont b1
      match r2 with
      | [] => false
      | _ :: [] => false
      | b2 :: b3 :: r4 => ok1 && isCont b2 && isCont b3 && isUtf8 r4 := by
  have h0 : ¬ (b0 ≤ 0x7f#8) := by revert hw; utf8_byte8_decide b0
  have h2 : (0xc2#8 ≤ b0 && b0 ≤ 0xdf#8) = false := by revert hw; utf8_byte8_decide b0
  have h3a : (b0 == 0xe0#8) = false := by revert hw; utf8_byte8_decide b0
  have h3b : (b0 == 0xed#8) = false := by revert hw; utf8_byte8_decide b0
  have h3c : (0xe1#8 ≤ b0 && b0 ≤ 0xef#8) = false := by revert hw; utf8_byte8_decide b0
  have h4 : (b0 != 0xf0#8 → b0 != 0xf4#8 → (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = true) := by
    revert hw; utf8_byte8_decide b0
  rcases r2 with _ | ⟨b2, _ | ⟨b3, r4⟩⟩
  · conv => lhs; unfold isUtf8; simp [h0, h2]
  · conv => lhs; unfold isUtf8; simp [h0, h2, h3a, h3b, h3c]
  · conv => lhs; unfold isUtf8
    by_cases hf0 : (b0 == 0xf0#8) = true
    · simp [h0, h2, h3a, h3b, h3c, hf0, Bool.and_assoc]
    · have hf0f : (b0 == 0xf0#8) = false := Bool.eq_false_iff.mpr hf0
      by_cases hf4 : (b0 == 0xf4#8) = true
      · simp [h0, h2, h3a, h3b, h3c, hf0f, hf4, Bool.and_assoc]
      · have hf4f : (b0 == 0xf4#8) = false := Bool.eq_false_iff.mpr hf4
        have h4t : (0xf1#8 ≤ b0 && b0 ≤ 0xf3#8) = true :=
          h4 (by simpa [bne] using hf0f) (by simpa [bne] using hf4f)
        simp [h0, h2, h3a, h3b, h3c, hf0f, hf4f, h4t, Bool.and_assoc]

/-! ## 5. Prefix-Validity & `Utf8Error::valid_up_to` (`Utf8ErrProp`) -/

/-- Exact pure semantic content of `core::str::from_utf8(inBytes) == Err(e)` with
    `e.valid_up_to() == idx`:
    - `idx < inBytes.length`,
    - `inBytes.take idx` is valid UTF-8,
    - `inBytes.drop idx` (and `inBytes` itself) is invalid UTF-8, and
    - whenever `4 ≤ inBytes.length - idx`, `inBytes.drop idx` is an irrecoverably invalid prefix
      for every suffix `tail`. -/
@[expose] def Utf8ErrProp (inBytes : List (BitVec 8)) (idx : Nat) : Prop :=
  idx < inBytes.length ∧
  isUtf8 (inBytes.take idx) = true ∧
  isUtf8 (inBytes.drop idx) = false ∧
  (4 ≤ inBytes.length - idx → ∀ tail : List (BitVec 8), isUtf8 (inBytes.drop idx ++ tail) = false)

theorem Utf8ErrProp.isUtf8_false {inBytes : List (BitVec 8)} {idx : Nat}
    (h : Utf8ErrProp inBytes idx) :
    isUtf8 inBytes = false := by
  rcases h with ⟨_, htk, hdr, _⟩
  rw [← List.take_append_drop idx inBytes, isUtf8_append_of_valid_left htk, hdr]

theorem isUtf8_drop_of_take {inBytes : List (BitVec 8)} {idx : Nat}
    (htk : isUtf8 (inBytes.take idx) = true) :
    isUtf8 (inBytes.drop idx) = isUtf8 inBytes := by
  conv => rhs; rw [← List.take_append_drop idx inBytes, isUtf8_append_of_valid_left htk]

theorem isUtf8_take_step {inBytes : List (BitVec 8)} {idx k : Nat}
    (htk : isUtf8 (inBytes.take idx) = true)
    (hchunk : isUtf8 ((inBytes.drop idx).take k) = true) :
    isUtf8 (inBytes.take (idx + k)) = true := by
  rw [List.take_add, isUtf8_append_of_valid_left htk, hchunk]

theorem isUtf8_take_ascii1 {inBytes : List (BitVec 8)} {idx : Nat}
    (hlt : idx < inBytes.length) (hs : (inBytes[idx]'hlt).getLsbD 7 = false)
    (htk : isUtf8 (inBytes.take idx) = true) :
    isUtf8 (inBytes.take (idx + 1)) = true := by
  apply isUtf8_take_step htk
  rw [List.drop_eq_getElem_cons hlt, List.take]
  exact isUtf8_cons_ascii (byteSign7FalseLt128 hs)

theorem utf8ErrProp_of_eof {inBytes : List (BitVec 8)} {idx : Nat}
    (hlt : idx < inBytes.length) (hle3 : inBytes.length - idx ≤ 3)
    (htk : isUtf8 (inBytes.take idx) = true)
    (hdr : isUtf8 (inBytes.drop idx) = false) :
    Utf8ErrProp inBytes idx :=
  ⟨hlt, htk, hdr, fun h4 => absurd h4 (by omega)⟩

theorem utf8ErrProp_of_irrec {inBytes : List (BitVec 8)} {idx : Nat}
    (hlt : idx < inBytes.length)
    (htk : isUtf8 (inBytes.take idx) = true)
    (hirr : ∀ tail : List (BitVec 8), isUtf8 (inBytes.drop idx ++ tail) = false) :
    Utf8ErrProp inBytes idx :=
  ⟨hlt, htk, by simpa using hirr [], fun _ => hirr⟩

end VerifiedLibraries.RustStd.Pure

end
