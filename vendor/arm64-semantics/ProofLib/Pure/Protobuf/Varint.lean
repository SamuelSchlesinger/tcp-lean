/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure
public import ProofLib.Pure.Bytes
public import ProofLib.Pure.Slice

/-!
# Pure Protocol Buffers Wire Types & LEB128 Varints (`ProofLib.Pure.Protobuf.Varint`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: `WireType`, canonical 1–10 byte unsigned LEB128 varint encoding (`encodeVarint`),
  permissive 1–10 byte varint decoding (`decodeVarint`), round-trip and prefix-freeness theorems,
  and canonicality vs. overlong characterization (`IsCanonicalVarint`).
-/

set_option autoImplicit false

@[expose] public section

namespace AtomSep.Pure.Protobuf

/-! ## Private Bitvector & Arithmetic Helpers -/

private theorem and_shiftLeft_eq_zero_of_lt {w : Nat} {lo hi : BitVec w} {k : Nat}
    (hlo : lo.toNat < 2 ^ k) :
    lo &&& (hi <<< k) = 0#w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi_w
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero]
  by_cases hik : i < k
  · simp [hik]
  · have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
    have hlt : lo.toNat < 2 ^ i := Nat.lt_of_lt_of_le hlo hpow
    have hbit : lo.getLsbD i = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow hlt]
    simp [hbit]

private theorem toNat_or_shiftLeft_of_lt {w : Nat} {lo hi : BitVec w} {k : Nat}
    (hlo : lo.toNat < 2 ^ k) (hhi : lo.toNat + hi.toNat * 2 ^ k < 2 ^ w) :
    (lo ||| (hi <<< k)).toNat = lo.toNat + hi.toNat * 2 ^ k := by
  rw [← BitVec.add_eq_or_of_and_eq_zero lo (hi <<< k) (and_shiftLeft_eq_zero_of_lt hlo)]
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft]
  have hshift_lt : hi.toNat * 2 ^ k < 2 ^ w := by omega
  have hmod1 : (hi.toNat <<< k) % 2 ^ w = hi.toNat * 2 ^ k := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt hshift_lt
  rw [hmod1]
  exact Nat.mod_eq_of_lt hhi

private theorem toNat_and_0x7f (b : BitVec 8) :
    (b &&& 0x7f#8).toNat = b.toNat % 128 := by
  rw [BitVec.toNat_and]
  change b.toNat &&& (2 ^ 7 - 1) = b.toNat % 128
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem toNat_and_0x07 (b : BitVec 8) :
    (b &&& 0x07#8).toNat = b.toNat % 8 := by
  rw [BitVec.toNat_and]
  change b.toNat &&& (2 ^ 3 - 1) = b.toNat % 8
  rw [Nat.and_two_pow_sub_one_eq_mod]

private theorem and_0x7f_of_lt_0x80 {b : BitVec 8} (hb : b < 0x80#8) :
    b &&& 0x7f#8 = b := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_0x7f]
  have hlt : b.toNat < 128 := by simpa [BitVec.lt_def] using hb
  omega

private theorem toNat_cont_byte (b : BitVec 8) :
    (((b &&& 0x7f#8) ||| 0x80#8)).toNat = b.toNat % 128 + 128 := by
  have h80 : (0x80#8 : BitVec 8) = 1#8 <<< 7 := rfl
  rw [h80]
  have hlo : (b &&& 0x7f#8).toNat < 2 ^ 7 := by
    rw [toNat_and_0x7f]; omega
  have hsum : (b &&& 0x7f#8).toNat + (1#8 : BitVec 8).toNat * 2 ^ 7 < 2 ^ 8 := by
    rw [toNat_and_0x7f]; change b.toNat % 128 + 1 * 128 < 256; omega
  have h := toNat_or_shiftLeft_of_lt hlo hsum
  rw [toNat_and_0x7f] at h
  simpa using h

/-! ## Wire Types (`WireType`) -/

/-- Protocol Buffers binary wire types (codes `0..5`; wire codes `6` and `7` are invalid). -/
inductive WireType where
  | varint
  | sixtyFourBit
  | lengthDelimited
  | startGroup
  | endGroup
  | thirtyTwoBit
  deriving DecidableEq, Repr, Inhabited

/-- 3-bit wire code (`0#8..5#8`) of a `WireType`. -/
def WireType.toCode : WireType → BitVec 8
  | .varint          => 0#8
  | .sixtyFourBit    => 1#8
  | .lengthDelimited => 2#8
  | .startGroup      => 3#8
  | .endGroup        => 4#8
  | .thirtyTwoBit    => 5#8

/-- `UInt8` wire code (`0..5`) of a `WireType`. -/
def WireType.toUInt8 (wt : WireType) : UInt8 :=
  UInt8.ofBitVec wt.toCode

/-- Parse a `WireType` from the low 3 bits (`b &&& 0x07#8`) of a byte (`0..5` valid; `6, 7`
    yield `none`). -/
def WireType.ofLow3? (b : BitVec 8) : Option WireType :=
  match b &&& 0x07#8 with
  | 0#8 => some .varint
  | 1#8 => some .sixtyFourBit
  | 2#8 => some .lengthDelimited
  | 3#8 => some .startGroup
  | 4#8 => some .endGroup
  | 5#8 => some .thirtyTwoBit
  | _   => none

@[simp] theorem WireType.ofLow3?_toCode (wt : WireType) :
    WireType.ofLow3? wt.toCode = some wt := by
  cases wt <;> rfl

theorem WireType.toCode_lt_6 (wt : WireType) :
    wt.toCode < 6#8 := by
  cases wt <;> decide

theorem WireType.toCode_toNat_lt_6 (wt : WireType) :
    wt.toCode.toNat < 6 := by
  cases wt <;> decide

theorem WireType.toCode_injective {wt₁ wt₂ : WireType} (h : wt₁.toCode = wt₂.toCode) :
    wt₁ = wt₂ := by
  cases wt₁ <;> cases wt₂ <;> cases h <;> rfl

private theorem low3_cases (b : BitVec 8) :
    b &&& 0x07#8 = 0#8 ∨ b &&& 0x07#8 = 1#8 ∨ b &&& 0x07#8 = 2#8 ∨ b &&& 0x07#8 = 3#8 ∨
    b &&& 0x07#8 = 4#8 ∨ b &&& 0x07#8 = 5#8 ∨ b &&& 0x07#8 = 6#8 ∨ b &&& 0x07#8 = 7#8 := by
  have hlt : (b &&& 0x07#8).toNat < 8 := by rw [toNat_and_0x07]; omega
  have heq : ∀ k : Nat, (b &&& 0x07#8).toNat = k → b &&& 0x07#8 = BitVec.ofNat 8 k := by
    intro k hk
    apply BitVec.eq_of_toNat_eq
    rw [hk, BitVec.toNat_ofNat]
    omega
  rcases h : (b &&& 0x07#8).toNat with _ | _ | _ | _ | _ | _ | _ | _ | n
  · exact Or.inl (heq 0 h)
  · exact Or.inr (Or.inl (heq 1 h))
  · exact Or.inr (Or.inr (Or.inl (heq 2 h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (heq 3 h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq 4 h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq 5 h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (heq 6 h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (heq 7 h)))))))
  · omega

theorem WireType.ofLow3?_eq_some_iff (b : BitVec 8) (wt : WireType) :
    WireType.ofLow3? b = some wt ↔ b &&& 0x07#8 = wt.toCode := by
  unfold WireType.ofLow3?
  rcases low3_cases b with h | h | h | h | h | h | h | h <;> rw [h] <;> cases wt <;> decide

/-! ## Canonical `encodeVarint` & Permissive 1–10 Byte `decodeVarint` -/

/-- Fuel-bounded LEB128 encoder helper (`fuel = 9` covers all 64-bit unsigned integers in 1..10
    bytes by structural recursion). -/
def encodeVarintAux : Nat → BitVec 64 → List (BitVec 8)
  | 0, v => [v.setWidth 8]
  | fuel + 1, v =>
      if v < 0x80#64 then
        [v.setWidth 8]
      else
        ((v.setWidth 8 &&& 0x7f#8) ||| 0x80#8) :: encodeVarintAux fuel (v >>> 7)

/-- Canonical minimal-length 1..10 byte unsigned LEB128 encoding of `v : BitVec 64`. -/
def encodeVarint (v : BitVec 64) : List (BitVec 8) :=
  encodeVarintAux 9 v

/-- Imperative 1..10 byte LEB128 decoder loop (`i = 0..9` via `fuel = 9 - i`, `shift = 7 * i`):
    - At bytes `0..8` (`fuel = 8..0` + 1), accumulates `(b &&& 0x7f).setWidth 64 <<< shift` and
      returns `some (acc', rest)` as soon as `b < 0x80#8`.
    - At the 10th byte (`fuel = 0`, `shift = 63`), requires `b < 0x02#8` (`b ≤ 1#8`) so bit 63 does
      not overflow 64 bits; returns `none` if `b ≥ 0x02#8` or input ends prematurely. -/
def decodeVarintLoop : Nat → Nat → BitVec 64 → List (BitVec 8) →
    Option (BitVec 64 × List (BitVec 8))
  | _, _, _, [] => none
  | 0, shift, acc, b :: rest =>
      if b < 0x02#8 then
        some (acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift), rest)
      else
        none
  | fuel + 1, shift, acc, b :: rest =>
      let acc' := acc ||| ((b &&& 0x7f#8).setWidth 64 <<< shift)
      if b < 0x80#8 then
        some (acc', rest)
      else
        decodeVarintLoop fuel (shift + 7) acc' rest

/-- Permissive 1..10 byte unsigned LEB128 varint decoder accepting canonical encodings and
    overlong zero-padded encodings up to 10 bytes whose 10th byte satisfies `b < 0x02#8`. -/
def decodeVarint (bs : List (BitVec 8)) : Option (BitVec 64 × List (BitVec 8)) :=
  decodeVarintLoop 9 0 0#64 bs

/-- Structural right-nested characterization of `decodeVarintLoop` (eliminates `shift`/`acc` for
    inductive proofs while remaining definitionally simple). -/
def decodeVarintAux : Nat → List (BitVec 8) → Option (BitVec 64 × List (BitVec 8))
  | _, [] => none
  | 0, b :: rest =>
      if b < 0x02#8 then
        some (b.setWidth 64, rest)
      else
        none
  | fuel + 1, b :: rest =>
      if b < 0x80#8 then
        some (b.setWidth 64, rest)
      else
        match decodeVarintAux fuel rest with
        | none => none
        | some (hi, rest') => some ((b &&& 0x7f#8).setWidth 64 ||| (hi <<< 7), rest')

theorem decodeVarintLoop_eq_aux (fuel shift : Nat) (acc : BitVec 64) (bs : List (BitVec 8)) :
    decodeVarintLoop fuel shift acc bs =
      (decodeVarintAux fuel bs).map
        (fun (p : BitVec 64 × List (BitVec 8)) => (acc ||| (p.1 <<< shift), p.2)) := by
  induction fuel generalizing shift acc bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      unfold decodeVarintLoop decodeVarintAux
      by_cases hb : b < 0x02#8
      · have hb80 : b < 0x80#8 := by
          have : b.toNat < 2 := by simpa [BitVec.lt_def] using hb
          simpa [BitVec.lt_def] using (by omega : b.toNat < 128)
        simp [hb, and_0x7f_of_lt_0x80 hb80]
      · simp [hb]
  | succ k ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      unfold decodeVarintLoop decodeVarintAux
      by_cases hb : b < 0x80#8
      · simp [hb, and_0x7f_of_lt_0x80 hb]
      · simp only [hb, ↓reduceIte, ih]
        cases hdec : decodeVarintAux k rest with
        | none => rfl
        | some p =>
          rcases p with ⟨hi, rest'⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
          rw [BitVec.shiftLeft_or_distrib, ← BitVec.shiftLeft_add, Nat.add_comm 7 shift,
              BitVec.or_assoc]

theorem decodeVarint_eq_aux (bs : List (BitVec 8)) :
    decodeVarint bs = decodeVarintAux 9 bs := by
  rw [decodeVarint, decodeVarintLoop_eq_aux]
  cases decodeVarintAux 9 bs with
  | none => rfl
  | some p => simp

@[simp] theorem decodeVarint_nil : decodeVarint [] = none := rfl

/-- Fast-path 1-byte characterization (`b.toNat < 128`): a leading byte with MSB clear decodes
    immediately in 1 byte to `(b.setWidth 64, rest)`. -/
theorem decodeVarint_cons_of_lt_128 {b : BitVec 8} (hb : b.toNat < 128) (rest : List (BitVec 8)) :
    decodeVarint (b :: rest) = some (b.setWidth 64, rest) := by
  have hb80 : b < 0x80#8 := by simpa [BitVec.lt_def] using hb
  rw [decodeVarint_eq_aux]
  unfold decodeVarintAux
  simp [hb80]

theorem decodeVarint_cons_of_lt_0x80 {b : BitVec 8} (hb : b < 0x80#8) (rest : List (BitVec 8)) :
    decodeVarint (b :: rest) = some (b.setWidth 64, rest) :=
  decodeVarint_cons_of_lt_128 (by simpa [BitVec.lt_def] using hb) rest

theorem encodeVarint_of_lt_0x80 {v : BitVec 64} (hv : v < 0x80#64) :
    encodeVarint v = [v.setWidth 8] := by
  unfold encodeVarint encodeVarintAux
  simp [hv]

private theorem encodeVarintAux_fuel_irrel (k : Nat) (v : BitVec 64)
    (hv : v.toNat < 2 ^ (7 * (k + 1))) :
    encodeVarintAux k v = encodeVarintAux (k + 1) v := by
  induction k generalizing v with
  | zero =>
    have hv80 : v < 0x80#64 := by
      have : v.toNat < 128 := by simpa using hv
      simpa [BitVec.lt_def] using this
    unfold encodeVarintAux
    simp [hv80]
  | succ k ih =>
    unfold encodeVarintAux
    by_cases hv80 : v < 0x80#64
    · simp [hv80]
    · simp only [hv80, ↓reduceIte, List.cons.injEq, true_and]
      apply ih
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ (7 * (k + 1 + 1)) = 2 ^ (7 * (k + 1)) * 128 := by
        rw [show 7 * (k + 1 + 1) = 7 * (k + 1) + 7 by omega, Nat.pow_add]
      rw [hpow] at hv
      change v.toNat / 128 < 2 ^ (7 * (k + 1))
      omega

/-- Fuel-free one-step unfolding equation for `encodeVarint`. -/
theorem encodeVarint_unfold (v : BitVec 64) :
    encodeVarint v =
      if v < 0x80#64 then
        [v.setWidth 8]
      else
        ((v.setWidth 8 &&& 0x7f#8) ||| 0x80#8) :: encodeVarint (v >>> 7) := by
  rw [encodeVarint, show (9 : Nat) = 8 + 1 from rfl, encodeVarintAux]
  by_cases hv80 : v < 0x80#64
  · simp [hv80]
  · simp only [hv80, ↓reduceIte, List.cons.injEq, true_and]
    rw [encodeVarint]
    apply encodeVarintAux_fuel_irrel 8 (v >>> 7)
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have hvlt := v.isLt
    change v.toNat / 128 < 2 ^ 63
    omega

private theorem encodeVarintAux_length_bounds (k : Nat) (v : BitVec 64) :
    1 ≤ (encodeVarintAux k v).length ∧ (encodeVarintAux k v).length ≤ k + 1 := by
  induction k generalizing v with
  | zero => simp [encodeVarintAux]
  | succ k ih =>
    unfold encodeVarintAux
    by_cases hv : v < 0x80#64
    · simp [hv]
    · have ⟨h1, h2⟩ := ih (v >>> 7)
      simp only [hv, ↓reduceIte, List.length_cons]
      omega

theorem encodeVarint_length_pos (v : BitVec 64) :
    1 ≤ (encodeVarint v).length :=
  (encodeVarintAux_length_bounds 9 v).1

theorem encodeVarint_length_le_10 (v : BitVec 64) :
    (encodeVarint v).length ≤ 10 :=
  (encodeVarintAux_length_bounds 9 v).2

theorem encodeVarint_length_bounds (v : BitVec 64) :
    1 ≤ (encodeVarint v).length ∧ (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_length_bounds 9 v

@[simp] theorem encodeVarint_ne_nil (v : BitVec 64) :
    encodeVarint v ≠ [] := by
  have h := encodeVarint_length_pos v
  intro hnil
  simp [hnil] at h

/-! ## Canonical Round-Trip & Prefix-Freeness -/

private theorem decodeVarintAux_encodeVarintAux_append (k : Nat) (v : BitVec 64)
    (rest : List (BitVec 8)) (hv : v.toNat < 2 ^ (7 * k + 1)) :
    decodeVarintAux k (encodeVarintAux k v ++ rest) = some (v, rest) := by
  induction k generalizing v with
  | zero =>
    have hv2 : v.toNat < 2 := by simpa using hv
    have hb2 : v.setWidth 8 < 0x02#8 := by
      rw [BitVec.lt_def, BitVec.toNat_setWidth]
      change v.toNat % 256 < 2
      omega
    have hext : (v.setWidth 8).setWidth 64 = v := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
      omega
    simp [encodeVarintAux, decodeVarintAux, hb2, hext]
  | succ k ih =>
    unfold encodeVarintAux
    by_cases hv80 : v < 0x80#64
    · have hv128 : v.toNat < 128 := by simpa [BitVec.lt_def] using hv80
      have hb80 : v.setWidth 8 < 0x80#8 := by
        rw [BitVec.lt_def, BitVec.toNat_setWidth]
        change v.toNat % 256 < 128
        omega
      have hext : (v.setWidth 8).setWidth 64 = v := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
        omega
      simp [hv80, decodeVarintAux, hb80, hext]
    · simp only [hv80, ↓reduceIte, List.cons_append]
      let b : BitVec 8 := (v.setWidth 8 &&& 0x7f#8) ||| 0x80#8
      have hb_not_lt : ¬ (b < 0x80#8) := by
        rw [BitVec.lt_def]
        have hc := toNat_cont_byte (v.setWidth 8)
        have h7f : (v.setWidth 8 &&& 0x7f#8) &&& 0x7f#8 = v.setWidth 8 &&& 0x7f#8 := by
          rw [BitVec.and_assoc]; rfl
        have hb_tonat : b.toNat = (v.setWidth 8).toNat % 128 + 128 := by
          simpa [b, h7f] using hc
        change ¬ (b.toNat < 128)
        omega
      have hv_shr : (v >>> 7).toNat < 2 ^ (7 * k + 1) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (7 * (k + 1) + 1) = 2 ^ (7 * k + 1) * 128 := by
          rw [show 7 * (k + 1) + 1 = (7 * k + 1) + 7 by omega, Nat.pow_add]
        rw [hpow] at hv
        change v.toNat / 128 < 2 ^ (7 * k + 1)
        omega
      unfold decodeVarintAux
      simp only [show ((v.setWidth 8 &&& 0x7f#8) ||| 0x80#8) = b from rfl, hb_not_lt, ↓reduceIte,
        ih (v >>> 7) hv_shr, Option.some.injEq, Prod.mk.injEq, and_true]
      apply BitVec.eq_of_toNat_eq
      have hb7f : (b &&& 0x7f#8).toNat = v.toNat % 128 := by
        rw [toNat_and_0x7f]
        have hc := toNat_cont_byte (v.setWidth 8)
        have h7f : (v.setWidth 8 &&& 0x7f#8) &&& 0x7f#8 = v.setWidth 8 &&& 0x7f#8 := by
          rw [BitVec.and_assoc]; rfl
        have hb_tonat : b.toNat = (v.setWidth 8).toNat % 128 + 128 := by
          simpa [b, h7f] using hc
        rw [hb_tonat, BitVec.toNat_setWidth]
        omega
      have hlo : ((b &&& 0x7f#8).setWidth 64).toNat < 2 ^ 7 := by
        rw [BitVec.toNat_setWidth, hb7f]
        omega
      have hvlt := v.isLt
      have hsum : ((b &&& 0x7f#8).setWidth 64).toNat + (v >>> 7).toNat * 2 ^ 7 < 2 ^ 64 := by
        rw [BitVec.toNat_setWidth, hb7f, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        change (v.toNat % 128) % 2 ^ 64 + (v.toNat / 128) * 128 < 2 ^ 64
        omega
      rw [toNat_or_shiftLeft_of_lt hlo hsum, BitVec.toNat_setWidth, hb7f,
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      change (v.toNat % 128) % 2 ^ 64 + (v.toNat / 128) * 128 = v.toNat
      omega

/-- Canonical round-trip with arbitrary trailing bytes: `decodeVarint` recovers `(v, rest)` from
    `encodeVarint v ++ rest`. -/
@[simp] theorem decodeVarint_encodeVarint_append (v : BitVec 64) (rest : List (BitVec 8)) :
    decodeVarint (encodeVarint v ++ rest) = some (v, rest) := by
  rw [decodeVarint_eq_aux, encodeVarint]
  exact decodeVarintAux_encodeVarintAux_append 9 v rest v.isLt

@[simp] theorem decodeVarint_encodeVarint (v : BitVec 64) :
    decodeVarint (encodeVarint v) = some (v, []) := by
  simpa using decodeVarint_encodeVarint_append v []

/-- Prefix-freeness (self-delimiting property) of canonical `encodeVarint`. -/
theorem encodeVarint_prefix_injective {v₁ v₂ : BitVec 64} {r₁ r₂ : List (BitVec 8)}
    (h : encodeVarint v₁ ++ r₁ = encodeVarint v₂ ++ r₂) :
    v₁ = v₂ ∧ r₁ = r₂ := by
  have hdec := congrArg decodeVarint h
  rw [decodeVarint_encodeVarint_append, decodeVarint_encodeVarint_append] at hdec
  injection hdec with hp
  exact Prod.mk.inj hp

theorem encodeVarint_injective {v₁ v₂ : BitVec 64}
    (h : encodeVarint v₁ = encodeVarint v₂) :
    v₁ = v₂ :=
  (encodeVarint_prefix_injective (r₁ := []) (r₂ := []) (by simpa using h)).1

/-! ## Decreasing Length & Consumed-Prefix Decomposition -/

private theorem decodeVarintAux_consumed {k : Nat} {bs rest : List (BitVec 8)} {v : BitVec 64}
    (hk : k ≤ 9) (h : decodeVarintAux k bs = some (v, rest)) :
    ∃ consumed,
      bs = consumed ++ rest ∧
      1 ≤ consumed.length ∧
      consumed.length ≤ k + 1 ∧
      v.toNat < 2 ^ (7 * k + 1) ∧
      ∀ rest', decodeVarintAux k (consumed ++ rest') = some (v, rest') := by
  induction k generalizing bs v with
  | zero =>
    cases bs with
    | nil => simp [decodeVarintAux] at h
    | cons b tail =>
      unfold decodeVarintAux at h
      by_cases hb : b < 0x02#8
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨ rfl, rfl ⟩
        refine ⟨[b], rfl, by simp, by simp, ?_, ?_⟩
        · have hb2 : b.toNat < 2 := by simpa [BitVec.lt_def] using hb
          rw [BitVec.toNat_setWidth]
          omega
        · intro rest'
          simp [decodeVarintAux, hb]
      · simp [hb] at h
  | succ k ih =>
    cases bs with
    | nil => simp [decodeVarintAux] at h
    | cons b tail =>
      unfold decodeVarintAux at h
      by_cases hb : b < 0x80#8
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨ rfl, rfl ⟩
        refine ⟨[b], rfl, by simp, by simp, ?_, ?_⟩
        · have hb128 : b.toNat < 128 := by simpa [BitVec.lt_def] using hb
          have hpow : 128 ≤ 2 ^ (7 * (k + 1) + 1) := by
            change 2 ^ 7 ≤ 2 ^ (7 * (k + 1) + 1)
            exact Nat.pow_le_pow_right (by decide) (by omega)
          have hmod : (b.setWidth 64).toNat = b.toNat := by
            rw [BitVec.toNat_setWidth]
            change b.toNat % 2 ^ 64 = b.toNat
            omega
          rw [hmod]
          exact Nat.lt_of_lt_of_le hb128 hpow
        · intro rest'
          simp [decodeVarintAux, hb]
      · simp only [hb, ↓reduceIte] at h
        cases hsub : decodeVarintAux k tail with
        | none => simp [hsub] at h
        | some p =>
          rcases p with ⟨hi, rest'⟩
          simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ rfl, rfl ⟩
          obtain ⟨c, htail, hc1, hc2, hhi_lt, hreplay⟩ := ih (by omega) hsub
          refine ⟨b :: c, by simp [htail], by simp, by simp; omega, ?_, ?_⟩
          · have hlo : ((b &&& 0x7f#8).setWidth 64).toNat < 2 ^ 7 := by
              rw [BitVec.toNat_setWidth, toNat_and_0x7f]
              omega
            have hpow_hi : 2 ^ (7 * (k + 1) + 1) = 2 ^ (7 * k + 1) * 128 := by
              rw [show 7 * (k + 1) + 1 = (7 * k + 1) + 7 by omega, Nat.pow_add]
            have hle64 : 2 ^ (7 * (k + 1) + 1) ≤ 2 ^ 64 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hsum : ((b &&& 0x7f#8).setWidth 64).toNat + hi.toNat * 2 ^ 7 < 2 ^ (7 * (k + 1) + 1) := by
              change ((b &&& 0x7f#8).setWidth 64).toNat + hi.toNat * 128 < 2 ^ (7 * (k + 1) + 1)
              omega
            rw [toNat_or_shiftLeft_of_lt hlo (Nat.lt_of_lt_of_le hsum hle64)]
            exact hsum
          · intro rest₂
            simp [decodeVarintAux, hb, hreplay rest₂]

/-- Prefix decomposition of a successful `decodeVarint` call: `bs` splits into `consumed ++ rest`
    with `1 ≤ consumed.length ≤ 10`, and `consumed` decodes to `v` independently of any suffix. -/
theorem decodeVarint_eq_some_consumed {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) :
    ∃ consumed,
      bs = consumed ++ rest ∧
      1 ≤ consumed.length ∧
      consumed.length ≤ 10 ∧
      ∀ rest', decodeVarint (consumed ++ rest') = some (v, rest') := by
  rw [decodeVarint_eq_aux] at h
  obtain ⟨c, hbs, h1, h2, _, hrep⟩ := decodeVarintAux_consumed (by omega) h
  refine ⟨c, hbs, h1, h2, fun rest' => ?_⟩
  rw [decodeVarint_eq_aux]
  exact hrep rest'

/-- Prefix decomposition of `decodeVarint` (`1 ≤ consumed.length ≤ 10`). -/
theorem decodeVarint_prefix {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) :
    ∃ consumed, bs = consumed ++ rest ∧ 1 ≤ consumed.length ∧ consumed.length ≤ 10 := by
  obtain ⟨c, hbs, h1, h2, _⟩ := decodeVarint_eq_some_consumed h
  exact ⟨c, hbs, h1, h2⟩

/-- Decreasing-length and 10-byte bound for `decodeVarint`. -/
theorem decodeVarint_length_bounds {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) :
    rest.length < bs.length ∧ bs.length - rest.length ≤ 10 := by
  obtain ⟨c, rfl, h1, h2⟩ := decodeVarint_prefix h
  simp only [List.length_append]
  omega

theorem decodeVarint_length_lt {bs rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint bs = some (v, rest)) :
    rest.length < bs.length :=
  (decodeVarint_length_bounds h).1

/-! ## Canonicality Predicate (`IsCanonicalVarint`) vs. Overlong Encodings -/

/-- `consumed` is the canonical minimal-length LEB128 encoding of `v`: `decodeVarint` decodes
    `consumed` completely to `v` and either `consumed` is 1 byte long or its terminating byte is
    non-zero (ruling out trailing zero-value continuation groups). -/
def IsCanonicalVarint (consumed : List (BitVec 8)) (v : BitVec 64) : Prop :=
  decodeVarint consumed = some (v, []) ∧
    (consumed.length = 1 ∨ consumed.getLast? ≠ some 0#8)

private theorem encodeVarintAux_last_nonzero (k : Nat) (v : BitVec 64)
    (hv : v.toNat < 2 ^ (7 * k + 1)) :
    (encodeVarintAux k v).length = 1 ∨ (encodeVarintAux k v).getLast? ≠ some 0#8 := by
  induction k generalizing v with
  | zero =>
    left; rfl
  | succ k ih =>
    unfold encodeVarintAux
    by_cases hv80 : v < 0x80#64
    · left; simp [hv80]
    · right
      simp only [hv80, ↓reduceIte]
      have hv128 : 128 ≤ v.toNat := by
        have : ¬ v.toNat < 128 := by simpa [BitVec.lt_def] using hv80
        omega
      have hv_shr_pos : 0 < (v >>> 7).toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        change 0 < v.toNat / 128
        omega
      have hv_shr_lt : (v >>> 7).toNat < 2 ^ (7 * k + 1) := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ (7 * (k + 1) + 1) = 2 ^ (7 * k + 1) * 128 := by
          rw [show 7 * (k + 1) + 1 = (7 * k + 1) + 7 by omega, Nat.pow_add]
        rw [hpow] at hv
        change v.toNat / 128 < 2 ^ (7 * k + 1)
        omega
      rcases htail : encodeVarintAux k (v >>> 7) with _ | ⟨c0, cs⟩
      · have hpos := (encodeVarintAux_length_bounds k (v >>> 7)).1
        simp [htail] at hpos
      · rw [List.getLast?_cons_cons]
        rcases ih (v >>> 7) hv_shr_lt with hlen1 | hlast
        · rw [htail] at hlen1
          have hcs : cs = [] := by
            cases cs with
            | nil => rfl
            | cons _ _ => simp at hlen1
          subst hcs
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
          -- Single byte `encodeVarintAux k (v >>> 7) = [c0]` has `c0 = (v >>> 7).setWidth 8`
          have hc0 : c0 = (v >>> 7).setWidth 8 := by
            cases k with
            | zero =>
              simp [encodeVarintAux] at htail
              exact htail.symm
            | succ k' =>
              unfold encodeVarintAux at htail
              by_cases hlt : (v >>> 7) < 0x80#64
              · simp [hlt] at htail
                exact htail.symm
              · simp only [hlt, ↓reduceIte, List.cons.injEq] at htail
                have hpos' := (encodeVarintAux_length_bounds k' ((v >>> 7) >>> 7)).1
                rw [htail.2] at hpos'
                simp at hpos'
          have hlt256 : (v >>> 7).toNat < 256 := by
            cases k with
            | zero =>
              have : (v >>> 7).toNat < 2 := by simpa using hv_shr_lt
              omega
            | succ k' =>
              unfold encodeVarintAux at htail
              by_cases hlt : (v >>> 7) < 0x80#64
              · have : (v >>> 7).toNat < 128 := by simpa [BitVec.lt_def] using hlt
                omega
              · simp only [hlt, ↓reduceIte, List.cons.injEq] at htail
                have hpos' := (encodeVarintAux_length_bounds k' ((v >>> 7) >>> 7)).1
                rw [htail.2] at hpos'
                simp at hpos'
          intro hzero
          have htonat := congrArg BitVec.toNat (hc0.symm.trans hzero)
          rw [BitVec.toNat_setWidth] at htonat
          change (v >>> 7).toNat % 256 = 0 at htonat
          omega
        · rwa [htail] at hlast

theorem isCanonicalVarint_encodeVarint (v : BitVec 64) :
    IsCanonicalVarint (encodeVarint v) v :=
  ⟨decodeVarint_encodeVarint v, encodeVarintAux_last_nonzero 9 v v.isLt⟩

private theorem decodeVarintAux_canonical_of_last {k : Nat} {consumed rest : List (BitVec 8)}
    {v : BitVec 64} (hk : k ≤ 9)
    (h : decodeVarintAux k (consumed ++ rest) = some (v, rest))
    (hcanon : consumed.length = 1 ∨ consumed.getLast? ≠ some 0#8) :
    consumed = encodeVarintAux k v := by
  induction k generalizing consumed v with
  | zero =>
    obtain ⟨c, heq, hc1, _, _, _⟩ := decodeVarintAux_consumed hk h
    have hc_eq : consumed = c := List.append_cancel_right heq
    subst hc_eq
    cases consumed with
    | nil => simp at hc1
    | cons b cs =>
      simp only [List.cons_append, decodeVarintAux] at h
      by_cases hb : b < 0x02#8
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨ rfl, hrest ⟩
        have hcs : cs = [] :=
          List.append_cancel_right (as := cs) (bs := rest) (cs := []) (by simpa using hrest)
        subst hcs
        have hb2 : b.toNat < 2 := by simpa [BitVec.lt_def] using hb
        have hset : (b.setWidth 64).setWidth 8 = b := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
          omega
        simp [encodeVarintAux, hset]
      · simp [hb] at h
  | succ k ih =>
    obtain ⟨c, heq, hc1, _, _, _⟩ := decodeVarintAux_consumed hk h
    have hc_eq : consumed = c := List.append_cancel_right heq
    subst hc_eq
    cases consumed with
    | nil => simp at hc1
    | cons b cs =>
      simp only [List.cons_append] at h
      unfold decodeVarintAux at h
      by_cases hb : b < 0x80#8
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨ rfl, hrest ⟩
        have hcs : cs = [] :=
          List.append_cancel_right (as := cs) (bs := rest) (cs := []) (by simpa using hrest)
        subst hcs
        have hb128 : b.toNat < 128 := by simpa [BitVec.lt_def] using hb
        have hv80 : b.setWidth 64 < 0x80#64 := by
          rw [BitVec.lt_def, BitVec.toNat_setWidth]
          change b.toNat % 2 ^ 64 < 128
          omega
        have hset : (b.setWidth 64).setWidth 8 = b := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth]
          omega
        simp [encodeVarintAux, hv80, hset]
      · simp only [hb, ↓reduceIte] at h
        cases hsub : decodeVarintAux k (cs ++ rest) with
        | none => simp [hsub] at h
        | some p =>
          rcases p with ⟨hi, rest'⟩
          simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨ rfl, rfl ⟩
          obtain ⟨c', hc'_eq, hc'1, _, hhi_lt, _⟩ := decodeVarintAux_consumed (by omega) hsub
          have hcs_eq : cs = c' := List.append_cancel_right hc'_eq
          subst hcs_eq
          have hlen_gt1 : (b :: cs).length ≠ 1 := by
            rw [List.length_cons]; omega
          have hlast_ne : (b :: cs).getLast? ≠ some 0#8 := by
            rcases hcanon with h1 | h2
            · exact absurd h1 hlen_gt1
            · exact h2
          have hcs_ne : cs ≠ [] := by
            intro hnil; simp [hnil] at hc'1
          have hcs_last_ne : cs.getLast? ≠ some 0#8 := by
            rcases cs with _ | ⟨c0, cs'⟩
            · exact absurd rfl hcs_ne
            · rwa [List.getLast?_cons_cons] at hlast_ne
          have hcs_enc : cs = encodeVarintAux k hi :=
            ih (by omega) hsub (Or.inr hcs_last_ne)
          have hhi_nonzero : hi ≠ 0#64 := by
            intro hhi0
            subst hhi0
            have henc0 : encodeVarintAux k 0#64 = [0#8] := by
              cases k <;> simp [encodeVarintAux]
            rw [hcs_enc, henc0] at hcs_last_ne
            exact hcs_last_ne rfl
          have hlo : ((b &&& 0x7f#8).setWidth 64).toNat < 2 ^ 7 := by
            rw [BitVec.toNat_setWidth, toNat_and_0x7f]; omega
          have hv_tonat :
              (((b &&& 0x7f#8).setWidth 64 ||| (hi <<< 7))).toNat =
                b.toNat % 128 + hi.toNat * 128 := by
            have hpow_hi : 2 ^ (7 * (k + 1) + 1) = 2 ^ (7 * k + 1) * 128 := by
              rw [show 7 * (k + 1) + 1 = (7 * k + 1) + 7 by omega, Nat.pow_add]
            have hle64 : 2 ^ (7 * (k + 1) + 1) ≤ 2 ^ 64 :=
              Nat.pow_le_pow_right (by omega) (by omega)
            have hsum : ((b &&& 0x7f#8).setWidth 64).toNat + hi.toNat * 2 ^ 7 < 2 ^ 64 := by
              rw [BitVec.toNat_setWidth, toNat_and_0x7f]
              change (b.toNat % 128) % 2 ^ 64 + hi.toNat * 128 < 2 ^ 64
              omega
            rw [toNat_or_shiftLeft_of_lt hlo hsum, BitVec.toNat_setWidth, toNat_and_0x7f]
            change (b.toNat % 128) % 2 ^ 64 + hi.toNat * 128 = b.toNat % 128 + hi.toNat * 128
            omega
          have hhi_pos : 0 < hi.toNat := by
            cases Nat.eq_zero_or_pos hi.toNat with
            | inl h0 =>
              exfalso
              apply hhi_nonzero
              apply BitVec.eq_of_toNat_eq
              simpa using h0
            | inr hpos => exact hpos
          let v := (b &&& 0x7f#8).setWidth 64 ||| (hi <<< 7)
          have hv_not_lt : ¬ (v < 0x80#64) := by
            rw [BitVec.lt_def]
            change ¬ (v.toNat < 128)
            rw [hv_tonat]
            omega
          have hv_shr : v >>> 7 = hi := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            change v.toNat / 128 = hi.toNat
            rw [hv_tonat]
            omega
          have hb_rec : ((v.setWidth 8 &&& 0x7f#8) ||| 0x80#8) = b := by
            apply BitVec.eq_of_toNat_eq
            rw [toNat_cont_byte, BitVec.toNat_setWidth]
            change ((v.toNat % 256) % 128) + 128 = b.toNat
            rw [hv_tonat]
            have hb_ge : 128 ≤ b.toNat := by
              have : ¬ b.toNat < 128 := by simpa [BitVec.lt_def] using hb
              omega
            have hb_lt := b.isLt
            omega
          rw [show (b &&& 0x7f#8).setWidth 64 ||| (hi <<< 7) = v from rfl]
          unfold encodeVarintAux
          simp [hv_not_lt, hv_shr, hb_rec, hcs_enc]

private theorem decodeVarintAux_canonical_iff {k : Nat} {consumed rest : List (BitVec 8)}
    {v : BitVec 64} (hk : k ≤ 9)
    (h : decodeVarintAux k (consumed ++ rest) = some (v, rest)) :
    consumed = encodeVarintAux k v ↔
      (consumed.length = 1 ∨ consumed.getLast? ≠ some 0#8) := by
  constructor
  · rintro rfl
    obtain ⟨_, _, _, _, hv_lt, _⟩ := decodeVarintAux_consumed hk h
    exact encodeVarintAux_last_nonzero k v hv_lt
  · exact decodeVarintAux_canonical_of_last hk h

/-- Exact canonicality characterization under `decodeVarint (consumed ++ rest) = some (v, rest)`:
    `consumed = encodeVarint v` iff either `consumed` is 1 byte long or its last byte is non-zero. -/
theorem decodeVarint_canonical_iff {consumed rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint (consumed ++ rest) = some (v, rest)) :
    consumed = encodeVarint v ↔
      (consumed.length = 1 ∨ consumed.getLast? ≠ some 0#8) := by
  rw [decodeVarint_eq_aux] at h
  exact decodeVarintAux_canonical_iff (by omega) h

/-- Equivalence between `IsCanonicalVarint consumed v` and `consumed = encodeVarint v`. -/
theorem isCanonicalVarint_iff_eq_encodeVarint (consumed : List (BitVec 8)) (v : BitVec 64) :
    IsCanonicalVarint consumed v ↔ consumed = encodeVarint v := by
  constructor
  · rintro ⟨hdec, hcanon⟩
    have hdec' : decodeVarint (consumed ++ []) = some (v, []) := by simpa using hdec
    exact (decodeVarint_canonical_iff hdec').2 hcanon
  · rintro rfl
    exact isCanonicalVarint_encodeVarint v

/-- Overlong varint encodings (`1 < consumed.length` with trailing byte `0#8`) are never equal to
    the canonical `encodeVarint v`. -/
theorem decodeVarint_overlong_ne_encodeVarint {consumed rest : List (BitVec 8)} {v : BitVec 64}
    (h : decodeVarint (consumed ++ rest) = some (v, rest))
    (hlen : 1 < consumed.length) (hlast : consumed.getLast? = some 0#8) :
    consumed ≠ encodeVarint v := by
  rw [ne_eq, decodeVarint_canonical_iff h]
  rintro (h1 | hne)
  · omega
  · exact hne hlast


end AtomSep.Pure.Protobuf
