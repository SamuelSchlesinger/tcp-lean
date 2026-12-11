/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure.Protobuf.Varint

/-!
# Pure Protocol Buffers Field Keys, Length-Delimited Slices, & `skipField` (`ProofLib.Pure.Protobuf.Fields`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Field key / tag encoding (`encodeKey`/`decodeKey`), length-delimited payload
  framing (`encodeLenDelim`/`decodeLenDelim`), and bounded-depth unknown-field skipping
  (`skipField`/`skipFieldWithTag`) with round-trip theorems.
-/

set_option autoImplicit false

@[expose] public section

namespace AtomSep.Pure.Protobuf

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


private theorem toNat_and_0x07 (b : BitVec 8) :
    (b &&& 0x07#8).toNat = b.toNat % 8 := by
  rw [BitVec.toNat_and]
  change b.toNat &&& (2 ^ 3 - 1) = b.toNat % 8
  rw [Nat.and_two_pow_sub_one_eq_mod]


/-! ## Field Key / Tag & Length-Delimited Combinators -/

/-- Minimum valid Protocol Buffers field tag (`1`). -/
def minTag : UInt32 := 1

/-- Maximum valid Protocol Buffers field tag (`2 ^ 29 - 1 = 536,870,911`). -/
def maxTag : UInt32 := 0x1fffffff

/-- Valid Protocol Buffers field tag range (`1 ≤ tag.toNat < 2 ^ 29`). -/
def ValidTag (tag : UInt32) : Prop :=
  1 ≤ tag.toNat ∧ tag.toNat < 2 ^ 29

/-- Encode a Protocol Buffers field key `(tag << 3) | wire_type` as a canonical varint. -/
def encodeKey (tag : UInt32) (wt : WireType) : List (BitVec 8) :=
  encodeVarint ((tag.toBitVec.setWidth 64 <<< 3) ||| wt.toCode.setWidth 64)

/-- Decode a Protocol Buffers field key `(tag, wire_type)` from `bs`, enforcing:
    1. Key varint fits in `u32` (`val >>> 32 == 0#64`),
    2. Field number `tag = (val.setWidth 32 >>> 3)` is non-zero (`tag ≠ 0`), and
    3. Low 3 bits of `val` form a valid `WireType` (`0..5`). -/
def decodeKey (bs : List (BitVec 8)) : Option (UInt32 × WireType × List (BitVec 8)) :=
  match decodeVarint bs with
  | none => none
  | some (val, rest) =>
      if val >>> 32 == 0#64 then
        let tag : UInt32 := UInt32.ofBitVec (val.setWidth 32 >>> 3)
        if tag == 0 then
          none
        else
          match WireType.ofLow3? (val.setWidth 8) with
          | none => none
          | some wt => some (tag, wt, rest)
      else
        none

@[simp] theorem decodeKey_nil : decodeKey [] = none := rfl

/-- Round-trip of `encodeKey` and `decodeKey` for any valid field tag (`1 ≤ tag < 2 ^ 29`). -/
theorem decodeKey_encodeKey_append {tag : UInt32} (wt : WireType) (rest : List (BitVec 8))
    (hmin : 1 ≤ tag.toNat) (hmax : tag.toNat < 2 ^ 29) :
    decodeKey (encodeKey tag wt ++ rest) = some (tag, wt, rest) := by
  unfold decodeKey encodeKey
  rw [decodeVarint_encodeVarint_append]
  let val : BitVec 64 := (tag.toBitVec.setWidth 64 <<< 3) ||| wt.toCode.setWidth 64
  have hwt_lt : wt.toCode.toNat < 6 := wt.toCode_toNat_lt_6
  have hval_tonat : val.toNat = wt.toCode.toNat + tag.toNat * 8 := by
    have hcomm : val = wt.toCode.setWidth 64 ||| (tag.toBitVec.setWidth 64 <<< 3) :=
      BitVec.or_comm _ _
    rw [hcomm]
    have hlo : (wt.toCode.setWidth 64).toNat < 2 ^ 3 := by
      rw [BitVec.toNat_setWidth]; omega
    have hsum : (wt.toCode.setWidth 64).toNat + (tag.toBitVec.setWidth 64).toNat * 2 ^ 3 < 2 ^ 64 := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, UInt32.toNat_toBitVec]
      omega
    rw [toNat_or_shiftLeft_of_lt hlo hsum, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
        UInt32.toNat_toBitVec]
    omega
  have hval_lt32 : val.toNat < 2 ^ 32 := by omega
  have hhi0 : (val >>> 32 == 0#64) = true := by
    rw [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change val.toNat / 2 ^ 32 = 0
    omega
  have htag_rec : UInt32.ofBitVec (val.setWidth 32 >>> 3) = tag := by
    rw [← UInt32.ofBitVec_toBitVec tag]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth,
        UInt32.toNat_toBitVec]
    change (val.toNat % 2 ^ 32) / 8 = tag.toNat
    omega
  have htag_ne0 : (tag == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    have : tag.toNat = 0 := by simpa using congrArg UInt32.toNat h0
    omega
  have hwt_rec : WireType.ofLow3? (val.setWidth 8) = some wt := by
    rw [WireType.ofLow3?_eq_some_iff]
    apply BitVec.eq_of_toNat_eq
    rw [toNat_and_0x07, BitVec.toNat_setWidth]
    change (val.toNat % 256) % 8 = wt.toCode.toNat
    omega
  dsimp only [show ((tag.toBitVec.setWidth 64 <<< 3) ||| wt.toCode.setWidth 64) = val from rfl]
  rw [hhi0, htag_rec, htag_ne0, hwt_rec]
  rfl

theorem decodeKey_encodeKey {tag : UInt32} (wt : WireType)
    (hmin : 1 ≤ tag.toNat) (hmax : tag.toNat < 2 ^ 29) :
    decodeKey (encodeKey tag wt) = some (tag, wt, []) := by
  simpa using decodeKey_encodeKey_append wt [] hmin hmax

theorem encodeKey_prefix_injective {tag₁ tag₂ : UInt32} {wt₁ wt₂ : WireType}
    {r₁ r₂ : List (BitVec 8)}
    (hmin₁ : 1 ≤ tag₁.toNat) (hmax₁ : tag₁.toNat < 2 ^ 29)
    (hmin₂ : 1 ≤ tag₂.toNat) (hmax₂ : tag₂.toNat < 2 ^ 29)
    (h : encodeKey tag₁ wt₁ ++ r₁ = encodeKey tag₂ wt₂ ++ r₂) :
    tag₁ = tag₂ ∧ wt₁ = wt₂ ∧ r₁ = r₂ := by
  have hdec := congrArg decodeKey h
  rw [decodeKey_encodeKey_append wt₁ r₁ hmin₁ hmax₁,
      decodeKey_encodeKey_append wt₂ r₂ hmin₂ hmax₂] at hdec
  injection hdec with hp
  rcases Prod.mk.inj hp with ⟨rfl, hp2⟩
  rcases Prod.mk.inj hp2 with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem decodeKey_length_bounds {bs rest : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (h : decodeKey bs = some (tag, wt, rest)) :
    rest.length < bs.length ∧ bs.length - rest.length ≤ 10 := by
  unfold decodeKey at h
  cases hdec : decodeVarint bs with
  | none => rw [hdec] at h; cases h
  | some p =>
    rcases p with ⟨val, rest'⟩
    rw [hdec] at h
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases hwt : WireType.ofLow3? (val.setWidth 8) with
        | none => rw [hwt] at h; cases h
        | some wt' =>
          rw [hwt] at h
          injection h with hp
          rcases Prod.mk.inj hp with ⟨_, hp2⟩
          rcases Prod.mk.inj hp2 with ⟨_, rfl⟩
          exact decodeVarint_length_bounds hdec
    · cases h

theorem decodeKey_length_lt {bs rest : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (h : decodeKey bs = some (tag, wt, rest)) :
    rest.length < bs.length :=
  (decodeKey_length_bounds h).1

theorem decodeKey_validTag {bs rest : List (BitVec 8)} {tag : UInt32} {wt : WireType}
    (h : decodeKey bs = some (tag, wt, rest)) :
    ValidTag tag := by
  unfold decodeKey at h
  cases hdec : decodeVarint bs with
  | none => rw [hdec] at h; cases h
  | some p =>
    rcases p with ⟨val, rest'⟩
    rw [hdec] at h
    dsimp only at h
    split at h
    · rename_i hhi
      split at h
      · cases h
      · rename_i htag0
        cases hwt : WireType.ofLow3? (val.setWidth 8) with
        | none => rw [hwt] at h; cases h
        | some wt' =>
          rw [hwt] at h
          injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, _⟩
          let t : UInt32 := UInt32.ofBitVec (val.setWidth 32 >>> 3)
          have hne0 : t ≠ 0 := by
            intro h0
            apply htag0
            exact beq_iff_eq.mpr h0
          have hpos : 1 ≤ t.toNat := by
            cases Nat.eq_zero_or_pos t.toNat with
            | inl ht0 =>
              exfalso
              apply hne0
              have hbv : t.toBitVec = 0#32 := by
                apply BitVec.eq_of_toNat_eq
                simpa [UInt32.toNat_toBitVec] using ht0
              rw [← UInt32.ofBitVec_toBitVec t, hbv]
              rfl
            | inr hpos => exact hpos
          have hmax : t.toNat < 2 ^ 29 := by
            change (val.setWidth 32 >>> 3).toNat < 2 ^ 29
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
            have hlt32 := (val.setWidth 32).isLt
            change (val.setWidth 32).toNat / 8 < 2 ^ 29
            omega
          exact ⟨hpos, hmax⟩
    · cases h

/-- Length-delimited payload encoding: canonical varint byte-length prefix followed by `payload`. -/
def encodeLenDelim (payload : List (BitVec 8)) : List (BitVec 8) :=
  encodeVarint (BitVec.ofNat 64 payload.length) ++ payload

/-- Length-delimited payload decoding: decodes varint `len` and splits off `len.toNat` bytes if
    available. -/
def decodeLenDelim (bs : List (BitVec 8)) :
    Option (List (BitVec 8) × List (BitVec 8)) :=
  match decodeVarint bs with
  | none => none
  | some (len, rest) =>
      if len.toNat ≤ rest.length then
        some (rest.take len.toNat, rest.drop len.toNat)
      else
        none

@[simp] theorem decodeLenDelim_nil : decodeLenDelim [] = none := rfl

/-- Round-trip of `encodeLenDelim` and `decodeLenDelim` whenever `payload.length < 2 ^ 64`. -/
theorem decodeLenDelim_encodeLenDelim_append {payload : List (BitVec 8)} (rest : List (BitVec 8))
    (hlen : payload.length < 2 ^ 64) :
    decodeLenDelim (encodeLenDelim payload ++ rest) = some (payload, rest) := by
  unfold decodeLenDelim encodeLenDelim
  rw [List.append_assoc, decodeVarint_encodeVarint_append]
  have htonat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hlen
  simp [htonat]

theorem decodeLenDelim_encodeLenDelim {payload : List (BitVec 8)}
    (hlen : payload.length < 2 ^ 64) :
    decodeLenDelim (encodeLenDelim payload) = some (payload, []) := by
  simpa using decodeLenDelim_encodeLenDelim_append [] hlen

theorem encodeLenDelim_prefix_injective {p₁ p₂ r₁ r₂ : List (BitVec 8)}
    (h₁ : p₁.length < 2 ^ 64) (h₂ : p₂.length < 2 ^ 64)
    (h : encodeLenDelim p₁ ++ r₁ = encodeLenDelim p₂ ++ r₂) :
    p₁ = p₂ ∧ r₁ = r₂ := by
  have hdec := congrArg decodeLenDelim h
  rw [decodeLenDelim_encodeLenDelim_append r₁ h₁,
      decodeLenDelim_encodeLenDelim_append r₂ h₂] at hdec
  injection hdec with hp
  exact Prod.mk.inj hp

theorem decodeLenDelim_length_lt {bs payload rest : List (BitVec 8)}
    (h : decodeLenDelim bs = some (payload, rest)) :
    rest.length < bs.length ∧ payload.length + rest.length < bs.length := by
  unfold decodeLenDelim at h
  cases hdec : decodeVarint bs with
  | none => simp [hdec] at h
  | some p =>
    rcases p with ⟨len, rest₀⟩
    simp only [hdec] at h
    by_cases hle : len.toNat ≤ rest₀.length
    · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlt₀ := decodeVarint_length_lt hdec
      simp only [List.length_take, List.length_drop]
      omega
    · simp [hle] at h

/-! ## Bounded-Depth Unknown-Field Skipping (`skipField`) -/

/-- Default recursion budget (`100`) used for nested group/message skipping. -/
def recursionLimit : Nat := 100

/-- Fuel-bounded inner loop for skipping a `.startGroup` body using a nested-field skipper `step`.
    `fuel = bs.length` always suffices because every `decodeKey` step consumes at least one byte
    and nested `step` calls never increase buffer length. -/
def skipGroupLoop
    (step : UInt32 → WireType → List (BitVec 8) → Option (List (BitVec 8)))
    (expectedTag : Option UInt32) :
    Nat → List (BitVec 8) → Option (List (BitVec 8))
  | 0, _ => none
  | fuel + 1, bs =>
      match decodeKey bs with
      | none => none
      | some (innerTag, innerWt, rest₁) =>
          match innerWt with
          | .endGroup =>
              match expectedTag with
              | some tag => if innerTag == tag then some rest₁ else none
              | none => some rest₁
          | _ =>
              match step innerTag innerWt rest₁ with
              | none => none
              | some rest₂ => skipGroupLoop step expectedTag fuel rest₂

/-- Core bounded-depth field skipper parameterized by an optional outer group tag (`some tag` when
    the caller decoded `(tag, .startGroup)` and requires matching `(tag, .endGroup)`; `none` when
    invoked without an outer tag via `skipField`). -/
def skipFieldCore :
    Option UInt32 → WireType → Nat → List (BitVec 8) → Option (List (BitVec 8))
  | _, _, 0, _ => none
  | expectedTag, wt, depth + 1, bs =>
      match wt with
      | .varint =>
          match decodeVarint bs with
          | some (_, rest) => some rest
          | none => none
      | .sixtyFourBit =>
          if 8 ≤ bs.length then some (bs.drop 8) else none
      | .lengthDelimited =>
          match decodeLenDelim bs with
          | some (_, rest) => some rest
          | none => none
      | .startGroup =>
          skipGroupLoop (fun innerTag innerWt s => skipFieldCore (some innerTag) innerWt depth s)
            expectedTag bs.length bs
      | .endGroup => none
      | .thirtyTwoBit =>
          if 4 ≤ bs.length then some (bs.drop 4) else none

/-- Skip one encoded field value of wire type `wt` within recursion budget `depth` (`depth = 0`
    returns `none`; `.endGroup` at top level returns `none`). -/
def skipField (wt : WireType) (depth : Nat) (bs : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  skipFieldCore none wt depth bs

/-- Tag-checked unknown-field skipper: identical to `skipField` on `.varint`, `.sixtyFourBit`,
    `.lengthDelimited`, `.thirtyTwoBit`, and `.endGroup`, and on `.startGroup` additionally enforces
    that the closing `.endGroup` carries `innerTag == tag`. -/
def skipFieldWithTag (wt : WireType) (tag : UInt32) (depth : Nat)
    (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  skipFieldCore (some tag) wt depth bs

@[simp] theorem skipField_zero (wt : WireType) (bs : List (BitVec 8)) :
    skipField wt 0 bs = none := rfl

@[simp] theorem skipFieldWithTag_zero (wt : WireType) (tag : UInt32) (bs : List (BitVec 8)) :
    skipFieldWithTag wt tag 0 bs = none := rfl

@[simp] theorem skipField_endGroup (depth : Nat) (bs : List (BitVec 8)) :
    skipField .endGroup depth bs = none := by
  cases depth <;> rfl

@[simp] theorem skipFieldWithTag_endGroup (tag : UInt32) (depth : Nat) (bs : List (BitVec 8)) :
    skipFieldWithTag .endGroup tag depth bs = none := by
  cases depth <;> rfl

theorem skipFieldWithTag_eq_skipField_of_ne_startGroup {wt : WireType} (h : wt ≠ .startGroup)
    (tag : UInt32) (depth : Nat) (bs : List (BitVec 8)) :
    skipFieldWithTag wt tag depth bs = skipField wt depth bs := by
  cases depth with
  | zero => rfl
  | succ d =>
    cases wt <;> first | rfl | exact absurd rfl h

private theorem skipGroupLoop_length_lt
    {step : UInt32 → WireType → List (BitVec 8) → Option (List (BitVec 8))}
    (hstep : ∀ t w s r, step t w s = some r → r.length ≤ s.length)
    (expectedTag : Option UInt32) (fuel : Nat) {bs rest : List (BitVec 8)}
    (h : skipGroupLoop step expectedTag fuel bs = some rest) :
    rest.length < bs.length := by
  induction fuel generalizing bs with
  | zero => simp [skipGroupLoop] at h
  | succ f ih =>
    unfold skipGroupLoop at h
    cases hkey : decodeKey bs with
    | none => rw [hkey] at h; cases h
    | some p =>
      rcases p with ⟨innerTag, innerWt, rest₁⟩
      have hlt₁ := decodeKey_length_lt hkey
      rw [hkey] at h
      dsimp only at h
      split at h
      · cases expectedTag with
        | none =>
          injection h with hEq
          subst hEq
          exact hlt₁
        | some tag =>
          by_cases htag : innerTag == tag
          · simp only [htag, ↓reduceIte, Option.some.injEq] at h
            subst h
            exact hlt₁
          · simp [htag] at h
      · cases hst : step innerTag innerWt rest₁ with
        | none => rw [hst] at h; cases h
        | some rest₂ =>
          rw [hst] at h
          dsimp only at h
          have hle₂ := hstep innerTag innerWt rest₁ rest₂ hst
          have hlt₃ := ih h
          omega

private theorem skipFieldCore_length_lt (expectedTag : Option UInt32) (wt : WireType)
    (depth : Nat) {bs rest : List (BitVec 8)}
    (h : skipFieldCore expectedTag wt depth bs = some rest) :
    rest.length < bs.length := by
  induction depth generalizing expectedTag wt bs rest with
  | zero => simp [skipFieldCore] at h
  | succ d ih =>
    unfold skipFieldCore at h
    cases wt with
    | varint =>
      cases hdec : decodeVarint bs with
      | none => simp [hdec] at h
      | some p =>
        simp only [hdec, Option.some.injEq] at h
        subst h
        exact decodeVarint_length_lt hdec
    | sixtyFourBit =>
      by_cases h8 : 8 ≤ bs.length
      · simp only [h8, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp; omega
      · simp [h8] at h
    | lengthDelimited =>
      cases hdec : decodeLenDelim bs with
      | none => simp [hdec] at h
      | some p =>
        simp only [hdec, Option.some.injEq] at h
        subst h
        exact (decodeLenDelim_length_lt hdec).1
    | startGroup =>
      exact skipGroupLoop_length_lt
        (fun t w s r hr => Nat.le_of_lt (ih (some t) w hr))
        expectedTag bs.length h
    | endGroup =>
      simp at h
    | thirtyTwoBit =>
      by_cases h4 : 4 ≤ bs.length
      · simp only [h4, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp; omega
      · simp [h4] at h

/-- `skipField` strictly decreases input byte length whenever it succeeds. -/
theorem skipField_length_lt {wt : WireType} {depth : Nat} {bs rest : List (BitVec 8)}
    (h : skipField wt depth bs = some rest) :
    rest.length < bs.length :=
  skipFieldCore_length_lt none wt depth h

/-- `skipField` never increases input byte length (`rest.length ≤ bs.length`). -/
theorem skipField_length_le {wt : WireType} {depth : Nat} {bs rest : List (BitVec 8)}
    (h : skipField wt depth bs = some rest) :
    rest.length ≤ bs.length :=
  Nat.le_of_lt (skipField_length_lt h)

theorem skipFieldWithTag_length_lt {wt : WireType} {tag : UInt32} {depth : Nat}
    {bs rest : List (BitVec 8)}
    (h : skipFieldWithTag wt tag depth bs = some rest) :
    rest.length < bs.length :=
  skipFieldCore_length_lt (some tag) wt depth h

theorem skipFieldWithTag_length_le {wt : WireType} {tag : UInt32} {depth : Nat}
    {bs rest : List (BitVec 8)}
    (h : skipFieldWithTag wt tag depth bs = some rest) :
    rest.length ≤ bs.length :=
  Nat.le_of_lt (skipFieldWithTag_length_lt h)

private theorem skipGroupLoop_fuel_irrel
    {step : UInt32 → WireType → List (BitVec 8) → Option (List (BitVec 8))}
    (hstep : ∀ t w s r, step t w s = some r → r.length ≤ s.length)
    (expectedTag : Option UInt32) (f₁ f₂ : Nat) (bs : List (BitVec 8))
    (hf₁ : bs.length ≤ f₁) (hf₂ : bs.length ≤ f₂) :
    skipGroupLoop step expectedTag f₁ bs = skipGroupLoop step expectedTag f₂ bs := by
  induction f₁ generalizing f₂ bs with
  | zero =>
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs
    cases f₂ <;> rfl
  | succ f₁ ih =>
    cases bs with
    | nil =>
      cases f₂ <;> rfl
    | cons b tail =>
      cases f₂ with
      | zero => simp at hf₂
      | succ f₂ =>
        unfold skipGroupLoop
        cases hkey : decodeKey (b :: tail) with
        | none => rfl
        | some p =>
          rcases p with ⟨innerTag, innerWt, rest₁⟩
          have hlt₁ := decodeKey_length_lt hkey
          dsimp only
          split
          · rfl
          · cases hst : step innerTag innerWt rest₁ with
            | none => rfl
            | some rest₂ =>
              have hle₂ := hstep innerTag innerWt rest₁ rest₂ hst
              exact ih f₂ rest₂ (by simp at hf₁ hlt₁; omega) (by simp at hf₂ hlt₁; omega)

/-- Fuel-free one-step unfolding equation for `.startGroup` skipping in `skipFieldWithTag`. -/
theorem skipFieldWithTag_startGroup_unfold (tag : UInt32) (d : Nat) (bs : List (BitVec 8)) :
    skipFieldWithTag .startGroup tag (d + 1) bs =
      match decodeKey bs with
      | none => none
      | some (innerTag, innerWt, rest₁) =>
          match innerWt with
          | .endGroup => if innerTag == tag then some rest₁ else none
          | _ =>
              match skipFieldWithTag innerWt innerTag d rest₁ with
              | none => none
              | some rest₂ => skipFieldWithTag .startGroup tag (d + 1) rest₂ := by
  cases bs with
  | nil => rfl
  | cons b tail =>
    change skipGroupLoop (fun innerTag innerWt s => skipFieldWithTag innerWt innerTag d s)
        (some tag) (tail.length + 1) (b :: tail) = _
    unfold skipGroupLoop
    cases hkey : decodeKey (b :: tail) with
    | none => rfl
    | some p =>
      rcases p with ⟨innerTag, innerWt, rest₁⟩
      have hlt₁ := decodeKey_length_lt hkey
      dsimp only
      split
      · rfl
      · cases hst : skipFieldWithTag innerWt innerTag d rest₁ with
        | none => rfl
        | some rest₂ =>
          have hle₂ := skipFieldWithTag_length_le hst
          exact skipGroupLoop_fuel_irrel
            (fun t w s r hr => skipFieldWithTag_length_le hr)
            (some tag) tail.length rest₂.length rest₂
            (by simp at hlt₁; omega) (Nat.le_refl _)

/-! ## `skipField` Round-Trip Lemmas on Encoded Fields -/

/-- `skipField .varint` skips a canonical varint at any positive recursion depth. -/
theorem skipField_encodeVarint_append {depth : Nat} (v : BitVec 64) (rest : List (BitVec 8))
    (hdepth : 0 < depth) :
    skipField .varint depth (encodeVarint v ++ rest) = some rest := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨d, rfl⟩
  simp [skipField, skipFieldCore, decodeVarint_encodeVarint_append]

/-- `skipField .sixtyFourBit` skips any 8-byte fixed field at any positive recursion depth. -/
theorem skipField_sixtyFourBit_append {depth : Nat} {fixed : List (BitVec 8)}
    (rest : List (BitVec 8)) (hdepth : 0 < depth) (hlen : fixed.length = 8) :
    skipField .sixtyFourBit depth (fixed ++ rest) = some rest := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨d, rfl⟩
  simp [skipField, skipFieldCore, ← hlen]

/-- `skipField .sixtyFourBit` skips `Arm64.leBytes64 v` at any positive recursion depth. -/
theorem skipField_encodeFixed64_append {depth : Nat} (v : BitVec 64) (rest : List (BitVec 8))
    (hdepth : 0 < depth) :
    skipField .sixtyFourBit depth (Arm64.leBytes64 v ++ rest) = some rest :=
  skipField_sixtyFourBit_append rest hdepth (AtomSep.Pure.leBytes64_length v)

/-- `skipField .thirtyTwoBit` skips any 4-byte fixed field at any positive recursion depth. -/
theorem skipField_thirtyTwoBit_append {depth : Nat} {fixed : List (BitVec 8)}
    (rest : List (BitVec 8)) (hdepth : 0 < depth) (hlen : fixed.length = 4) :
    skipField .thirtyTwoBit depth (fixed ++ rest) = some rest := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨d, rfl⟩
  simp [skipField, skipFieldCore, ← hlen]

/-- `skipField .thirtyTwoBit` skips `Arm64.leBytes32 v` at any positive recursion depth. -/
theorem skipField_encodeFixed32_append {depth : Nat} (v : BitVec 32) (rest : List (BitVec 8))
    (hdepth : 0 < depth) :
    skipField .thirtyTwoBit depth (Arm64.leBytes32 v ++ rest) = some rest :=
  skipField_thirtyTwoBit_append rest hdepth (AtomSep.Pure.leBytes32_length v)

/-- `skipField .lengthDelimited` skips `encodeLenDelim payload` at any positive recursion depth
    whenever `payload.length < 2 ^ 64`. -/
theorem skipField_encodeLenDelim_append {depth : Nat} {payload : List (BitVec 8)}
    (rest : List (BitVec 8)) (hdepth : 0 < depth) (hlen : payload.length < 2 ^ 64) :
    skipField .lengthDelimited depth (encodeLenDelim payload ++ rest) = some rest := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨d, rfl⟩
  simp [skipField, skipFieldCore, decodeLenDelim_encodeLenDelim_append rest hlen]

/-- `skipFieldWithTag .startGroup` skips an empty group closed by matching `encodeKey tag .endGroup`
    at any positive recursion depth. -/
theorem skipFieldWithTag_emptyGroup_append {depth : Nat} {tag : UInt32} (rest : List (BitVec 8))
    (hdepth : 0 < depth) (hmin : 1 ≤ tag.toNat) (hmax : tag.toNat < 2 ^ 29) :
    skipFieldWithTag .startGroup tag depth (encodeKey tag .endGroup ++ rest) = some rest := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : depth ≠ 0) with ⟨d, rfl⟩
  rw [skipFieldWithTag_startGroup_unfold, decodeKey_encodeKey_append .endGroup rest hmin hmax]
  simp

end AtomSep.Pure.Protobuf
