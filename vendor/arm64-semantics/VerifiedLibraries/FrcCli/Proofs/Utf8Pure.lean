/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure 9-State RFC 3629 UTF-8 DFA Model (`VerifiedLibraries.FrcCli.Proofs.Utf8Pure`)

Defines the 9-state RFC 3629 UTF-8 DFA (`utf8Step`, states `0..8` with `utf8Accept = 0` and
`utf8Reject = 8`), its streaming fold `utf8Fold`, whole-slice validator `utf8Valid`, and NUL-free
C-string validator `utf8ValidCstr`, and proves exact bidirectional equivalence with RFC 3629
Unicode scalar-value encoding (`utf8Valid_iff_exists_scalars`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli.Utf8Pure

/-- Accepting ground state (`FRC_UTF8_ACCEPT = 0`). -/
@[expose] public def utf8Accept : BitVec 8 := 0#8

/-- Absorbing rejection state (`FRC_UTF8_REJECT = 8`). -/
@[expose] public def utf8Reject : BitVec 8 := 8#8

/-- Single-byte transition function of the 9-state RFC 3629 UTF-8 DFA (`0..8`).
    Any out-of-range state `>= 8` transitions to `utf8Reject` (`8`). -/
@[expose] public def utf8Step (st b : BitVec 8) : BitVec 8 :=
  let v := b.toNat
  match st.toNat with
  | 0 =>
    if v ≤ 0x7f then 0#8
    else if 0xc2 ≤ v && v ≤ 0xdf then 1#8
    else if v == 0xe0 then 3#8
    else if (0xe1 ≤ v && v ≤ 0xec) || (0xee ≤ v && v ≤ 0xef) then 2#8
    else if v == 0xed then 4#8
    else if v == 0xf0 then 6#8
    else if 0xf1 ≤ v && v ≤ 0xf3 then 5#8
    else if v == 0xf4 then 7#8
    else 8#8
  | 1 => if 0x80 ≤ v && v ≤ 0xbf then 0#8 else 8#8
  | 2 => if 0x80 ≤ v && v ≤ 0xbf then 1#8 else 8#8
  | 3 => if 0xa0 ≤ v && v ≤ 0xbf then 1#8 else 8#8
  | 4 => if 0x80 ≤ v && v ≤ 0x9f then 1#8 else 8#8
  | 5 => if 0x80 ≤ v && v ≤ 0xbf then 2#8 else 8#8
  | 6 => if 0x90 ≤ v && v ≤ 0xbf then 2#8 else 8#8
  | 7 => if 0x80 ≤ v && v ≤ 0x8f then 2#8 else 8#8
  | _ => 8#8

/-- Fold `utf8Step` across a byte sequence starting from `st`. -/
@[expose] public def utf8Fold (st : BitVec 8) (bs : List (BitVec 8)) : BitVec 8 :=
  bs.foldl utf8Step st

/-- `true` iff `bs` is well-formed RFC 3629 UTF-8. -/
@[expose] public def utf8Valid (bs : List (BitVec 8)) : Bool :=
  utf8Fold utf8Accept bs == utf8Accept

/-- `true` iff `bs` is well-formed RFC 3629 UTF-8 and contains no NUL (`0x00`) bytes. -/
@[expose] public def utf8ValidCstr (bs : List (BitVec 8)) : Bool :=
  utf8Valid bs && !bs.contains 0#8

/-- RFC 3629 Unicode scalar value predicate (`U+0000..U+D7FF` or `U+E000..U+10FFFF`). -/
@[expose] public def isUnicodeScalar (cp : Nat) : Prop :=
  cp ≤ 0x10FFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF)

/-- Canonical RFC 3629 UTF-8 byte encoding of a Unicode scalar value `cp`. -/
@[expose] public def encodeUtf8Scalar (cp : Nat) : List (BitVec 8) :=
  if cp ≤ 0x7F then
    [BitVec.ofNat 8 cp]
  else if cp ≤ 0x7FF then
    [BitVec.ofNat 8 (0xC0 + cp / 64),
     BitVec.ofNat 8 (0x80 + cp % 64)]
  else if cp ≤ 0xFFFF then
    [BitVec.ofNat 8 (0xE0 + cp / 4096),
     BitVec.ofNat 8 (0x80 + (cp / 64) % 64),
     BitVec.ofNat 8 (0x80 + cp % 64)]
  else
    [BitVec.ofNat 8 (0xF0 + cp / 262144),
     BitVec.ofNat 8 (0x80 + (cp / 4096) % 64),
     BitVec.ofNat 8 (0x80 + (cp / 64) % 64),
     BitVec.ofNat 8 (0x80 + cp % 64)]

public theorem utf8Step_reject (b : BitVec 8) :
    utf8Step 8#8 b = 8#8 := rfl

public theorem utf8Step_le_eight (st b : BitVec 8) :
    (utf8Step st b).toNat ≤ 8 := by
  unfold utf8Step
  dsimp only
  split
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split
            · decide
            · split
              · decide
              · split
                · decide
                · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · split <;> decide
  · decide

public theorem utf8Fold_nil (st : BitVec 8) : utf8Fold st [] = st := rfl

public theorem utf8Fold_cons (st b : BitVec 8) (bs : List (BitVec 8)) :
    utf8Fold st (b :: bs) = utf8Fold (utf8Step st b) bs := rfl

public theorem utf8Fold_append (st : BitVec 8) (xs ys : List (BitVec 8)) :
    utf8Fold st (xs ++ ys) = utf8Fold (utf8Fold st xs) ys := by
  unfold utf8Fold
  exact List.foldl_append

public theorem utf8Fold_reject (bs : List (BitVec 8)) :
    utf8Fold 8#8 bs = 8#8 := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    rw [utf8Fold_cons, utf8Step_reject]
    exact ih

public theorem utf8ValidCstr_iff (bs : List (BitVec 8)) :
    utf8ValidCstr bs = true ↔ utf8Valid bs = true ∧ 0#8 ∉ bs := by
  unfold utf8ValidCstr
  simp [Bool.and_eq_true]

private theorem utf8Fold_encodeUtf8Scalar {cp : Nat} (h : isUnicodeScalar cp) :
    utf8Fold utf8Accept (encodeUtf8Scalar cp) = utf8Accept := by
  obtain ⟨hle, hns⟩ := h
  unfold encodeUtf8Scalar utf8Accept
  by_cases h1 : cp ≤ 0x7F
  · simp only [h1, ↓reduceIte, utf8Fold_cons, utf8Fold_nil, utf8Step]
    have hb : (BitVec.ofNat 8 cp).toNat = cp := by
      rw [BitVec.toNat_ofNat]; omega
    simp [hb, h1]
  · by_cases h2 : cp ≤ 0x7FF
    · simp only [h1, h2, ↓reduceIte, utf8Fold_cons, utf8Fold_nil, utf8Step]
      have hb0 : (BitVec.ofNat 8 (0xC0 + cp / 64)).toNat = 0xC0 + cp / 64 := by
        rw [BitVec.toNat_ofNat]; omega
      have hb1 : (BitVec.ofNat 8 (0x80 + cp % 64)).toNat = 0x80 + cp % 64 := by
        rw [BitVec.toNat_ofNat]; omega
      have h0c : 0xc2 ≤ 0xC0 + cp / 64 ∧ 0xC0 + cp / 64 ≤ 0xdf := by omega
      have h1c : 0x80 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 0xbf := by omega
      have h0gt : ¬ (0xC0 + cp / 64 ≤ 0x7f) := by omega
      simp [hb0, hb1, h0gt, h0c.1, h0c.2, h1c.1, h1c.2]
    · by_cases h3 : cp ≤ 0xFFFF
      · simp only [h1, h2, h3, ↓reduceIte, utf8Fold_cons, utf8Fold_nil]
        have hb0 : (BitVec.ofNat 8 (0xE0 + cp / 4096)).toNat = 0xE0 + cp / 4096 := by
          rw [BitVec.toNat_ofNat]; omega
        have hb1 : (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)).toNat = 0x80 + (cp / 64) % 64 := by
          rw [BitVec.toNat_ofNat]; omega
        have hb2 : (BitVec.ofNat 8 (0x80 + cp % 64)).toNat = 0x80 + cp % 64 := by
          rw [BitVec.toNat_ofNat]; omega
        have h2c : 0x80 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 0xbf := by omega
        have hst2 : utf8Step 1#8 (BitVec.ofNat 8 (0x80 + cp % 64)) = 0#8 := by
          unfold utf8Step; rw [hb2]; simp [h2c.1, h2c.2]
        by_cases he0 : cp / 4096 = 0
        · have h1c : 0xa0 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 0xbf := by omega
          have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xE0 + cp / 4096)) = 3#8 := by
            unfold utf8Step; rw [hb0, he0]; decide
          have hst1 : utf8Step 3#8 (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)) = 1#8 := by
            unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
          rw [hst0, hst1, hst2]
        · by_cases hed : cp / 4096 = 0xD
          · have h1c : 0x80 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 0x9f := by omega
            have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xE0 + cp / 4096)) = 4#8 := by
              unfold utf8Step; rw [hb0, hed]; decide
            have hst1 : utf8Step 4#8 (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)) = 1#8 := by
              unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
            rw [hst0, hst1, hst2]
          · have h1c : 0x80 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 0xbf := by omega
            have hmid : (0xe1 ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 0xec) ∨
                (0xee ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 0xef) := by omega
            have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xE0 + cp / 4096)) = 2#8 := by
              unfold utf8Step
              rw [hb0]
              have hnot1 : ¬ (0xE0 + cp / 4096 ≤ 0x7f) := by omega
              have hnot2 : ¬ (0xc2 ≤ 0xE0 + cp / 4096 ∧ 0xE0 + cp / 4096 ≤ 0xdf) := by omega
              have hnot3 : 0xE0 + cp / 4096 ≠ 0xe0 := by omega
              rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> (simp [hnot1, hnot2, ha, hb]; omega)
            have hst1 : utf8Step 2#8 (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)) = 1#8 := by
              unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
            rw [hst0, hst1, hst2]
      · simp only [h1, h2, h3, ↓reduceIte, utf8Fold_cons, utf8Fold_nil]
        have hb0 : (BitVec.ofNat 8 (0xF0 + cp / 262144)).toNat = 0xF0 + cp / 262144 := by
          rw [BitVec.toNat_ofNat]; omega
        have hb1 : (BitVec.ofNat 8 (0x80 + (cp / 4096) % 64)).toNat =
            0x80 + (cp / 4096) % 64 := by rw [BitVec.toNat_ofNat]; omega
        have hb2 : (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)).toNat =
            0x80 + (cp / 64) % 64 := by rw [BitVec.toNat_ofNat]; omega
        have hb3 : (BitVec.ofNat 8 (0x80 + cp % 64)).toNat = 0x80 + cp % 64 := by
          rw [BitVec.toNat_ofNat]; omega
        have h2c : 0x80 ≤ 0x80 + (cp / 64) % 64 ∧ 0x80 + (cp / 64) % 64 ≤ 0xbf := by omega
        have h3c : 0x80 ≤ 0x80 + cp % 64 ∧ 0x80 + cp % 64 ≤ 0xbf := by omega
        have hst2 : utf8Step 2#8 (BitVec.ofNat 8 (0x80 + (cp / 64) % 64)) = 1#8 := by
          unfold utf8Step; rw [hb2]; simp [h2c.1, h2c.2]
        have hst3 : utf8Step 1#8 (BitVec.ofNat 8 (0x80 + cp % 64)) = 0#8 := by
          unfold utf8Step; rw [hb3]; simp [h3c.1, h3c.2]
        by_cases hf0 : cp / 262144 = 0
        · have h1c : 0x90 ≤ 0x80 + (cp / 4096) % 64 ∧ 0x80 + (cp / 4096) % 64 ≤ 0xbf := by omega
          have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xF0 + cp / 262144)) = 6#8 := by
            unfold utf8Step; rw [hb0, hf0]; decide
          have hst1 : utf8Step 6#8 (BitVec.ofNat 8 (0x80 + (cp / 4096) % 64)) = 2#8 := by
            unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
          rw [hst0, hst1, hst2, hst3]
        · by_cases hf4 : cp / 262144 = 4
          · have h1c : 0x80 ≤ 0x80 + (cp / 4096) % 64 ∧ 0x80 + (cp / 4096) % 64 ≤ 0x8f := by omega
            have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xF0 + cp / 262144)) = 7#8 := by
              unfold utf8Step; rw [hb0, hf4]; decide
            have hst1 : utf8Step 7#8 (BitVec.ofNat 8 (0x80 + (cp / 4096) % 64)) = 2#8 := by
              unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
            rw [hst0, hst1, hst2, hst3]
          · have h1c : 0x80 ≤ 0x80 + (cp / 4096) % 64 ∧ 0x80 + (cp / 4096) % 64 ≤ 0xbf := by omega
            have hmid : 0xf1 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xf3 := by omega
            have hst0 : utf8Step 0#8 (BitVec.ofNat 8 (0xF0 + cp / 262144)) = 5#8 := by
              unfold utf8Step; rw [hb0]
              have hn1 : ¬ (0xF0 + cp / 262144 ≤ 0x7f) := by omega
              have hn2 : ¬ (0xc2 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xdf) := by omega
              have hn3 : 0xF0 + cp / 262144 ≠ 0xe0 := by omega
              have hn4 : ¬ ((0xe1 ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xec) ∨
                  (0xee ≤ 0xF0 + cp / 262144 ∧ 0xF0 + cp / 262144 ≤ 0xef)) := by omega
              have hn5 : 0xF0 + cp / 262144 ≠ 0xed := by omega
              have hn6 : 0xF0 + cp / 262144 ≠ 0xf0 := by omega
              simp [hn1, hn2, hn3, hn4, hn5, hmid.1, hmid.2]; omega
            have hst1 : utf8Step 5#8 (BitVec.ofNat 8 (0x80 + (cp / 4096) % 64)) = 2#8 := by
              unfold utf8Step; rw [hb1]; simp [h1c.1, h1c.2]
            rw [hst0, hst1, hst2, hst3]

private theorem utf8_decode_step_aux :
    ∀ (n : Nat) (bs : List (BitVec 8)), bs.length ≤ n →
      utf8Fold utf8Accept bs = utf8Accept →
      ∃ cps : List Nat, (∀ c ∈ cps, isUnicodeScalar c) ∧
        (cps.map encodeUtf8Scalar).flatten = bs
  | 0, [], _, _ => ⟨[], by simp, rfl⟩
  | 0, _ :: _, hlen, _ => by simp at hlen
  | n + 1, [], _, _ => ⟨[], by simp, rfl⟩
  | n + 1, b0 :: rest, hlen, hacc => by
    have hfold : utf8Fold (utf8Step 0#8 b0) rest = 0#8 := hacc
    by_cases h1 : b0.toNat ≤ 0x7f
    · have hst : utf8Step 0#8 b0 = 0#8 := by unfold utf8Step; simp [h1]
      rw [hst] at hfold
      obtain ⟨cps, hsc, hflat⟩ := utf8_decode_step_aux n rest (by simpa using hlen) hfold
      refine ⟨b0.toNat :: cps, ?_, ?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact ⟨by omega, by omega⟩
        · exact hsc c hc'
      · simp only [List.map_cons, List.flatten_cons, encodeUtf8Scalar, h1, ↓reduceIte,
          BitVec.ofNat_toNat, BitVec.setWidth_eq, List.cons_append, List.nil_append, hflat]
    · by_cases h2 : 0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf
      · have hst : utf8Step 0#8 b0 = 1#8 := by
          unfold utf8Step; simp [h1, h2.1, h2.2]
        rw [hst] at hfold
        cases rest with
        | nil => simp [utf8Fold] at hfold
        | cons b1 tail =>
          rw [utf8Fold_cons] at hfold
          by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf
          · have hst1 : utf8Step 1#8 b1 = 0#8 := by unfold utf8Step; simp [hb1.1, hb1.2]
            rw [hst1] at hfold
            obtain ⟨cps, hsc, hflat⟩ := utf8_decode_step_aux n tail (by simp at hlen; omega) hfold
            let cp := (b0.toNat - 0xC0) * 64 + (b1.toNat - 0x80)
            have hcp_sc : isUnicodeScalar cp := ⟨by omega, by omega⟩
            refine ⟨cp :: cps, ?_, ?_⟩
            · intro c hc
              rcases List.mem_cons.mp hc with hceq | hc'
              · exact hceq ▸ hcp_sc
              · exact hsc c hc'
            · simp only [List.map_cons, List.flatten_cons, hflat]
              have hne1 : ¬ (cp ≤ 0x7F) := by omega
              have hle2 : cp ≤ 0x7FF := by omega
              have he0 : BitVec.ofNat 8 (0xC0 + cp / 64) = b0 := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
              have he1 : BitVec.ofNat 8 (0x80 + cp % 64) = b1 := by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
              simp [encodeUtf8Scalar, hne1, hle2, he0, he1]
          · have hst1 : utf8Step 1#8 b1 = 8#8 := by
              unfold utf8Step; simp [show ¬(0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf) from hb1]
            rw [hst1, utf8Fold_reject] at hfold; contradiction
      · by_cases h3 : 0xe0 ≤ b0.toNat ∧ b0.toNat ≤ 0xef
        · cases rest with
          | nil =>
            have hst_ne : utf8Step 0#8 b0 ≠ 0#8 := by
              unfold utf8Step
              by_cases he0 : b0.toNat = 0xe0
              · simp [he0]
              · by_cases hed : b0.toNat = 0xed
                · simp [hed]
                · have hmid : (0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xec) ∨
                    (0xee ≤ b0.toNat ∧ b0.toNat ≤ 0xef) := by omega
                  rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h1, h2, he0, ha, hb]
            exact absurd hfold hst_ne
          | cons b1 rest1 =>
            cases rest1 with
            | nil =>
              rw [utf8Fold_cons, utf8Fold_nil] at hfold
              have hst1 : (utf8Step (utf8Step 0#8 b0) b1).toNat ≠ 0 := by
                by_cases he0 : b0.toNat = 0xe0
                · have hst0 : utf8Step 0#8 b0 = 3#8 := by unfold utf8Step; simp [he0]
                  rw [hst0]; exact (by decide : ∀ x : BitVec 8, (utf8Step 3#8 x).toNat ≠ 0) b1
                · by_cases hed : b0.toNat = 0xed
                  · have hst0 : utf8Step 0#8 b0 = 4#8 := by unfold utf8Step; simp [hed]
                    rw [hst0]; exact (by decide : ∀ x : BitVec 8, (utf8Step 4#8 x).toNat ≠ 0) b1
                  · have hmid : (0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xec) ∨
                      (0xee ≤ b0.toNat ∧ b0.toNat ≤ 0xef) := by omega
                    have hst0 : utf8Step 0#8 b0 = 2#8 := by
                      unfold utf8Step
                      rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h1, h2, he0, ha, hb]
                    rw [hst0]; exact (by decide : ∀ x : BitVec 8, (utf8Step 2#8 x).toNat ≠ 0) b1
              exact absurd (congrArg BitVec.toNat hfold) hst1
            | cons b2 tail =>
              rw [utf8Fold_cons, utf8Fold_cons] at hfold
              have hb1_ok :
                  ((b0.toNat = 0xe0 ∧ 0xa0 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf) ∨
                   (b0.toNat = 0xed ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9f) ∨
                   (b0.toNat ≠ 0xe0 ∧ b0.toNat ≠ 0xed ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf)) ∧
                  utf8Step (utf8Step 0#8 b0) b1 = 1#8 := by
                by_cases he0 : b0.toNat = 0xe0
                · have h0 : utf8Step 0#8 b0 = 3#8 := by unfold utf8Step; simp [he0]
                  rw [h0] at hfold ⊢
                  by_cases hb1 : 0xa0 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf
                  · exact ⟨Or.inl ⟨he0, hb1⟩, by unfold utf8Step; simp [hb1.1, hb1.2]⟩
                  · have hr : utf8Step 3#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                    rw [hr, utf8Step_reject, utf8Fold_reject] at hfold; contradiction
                · by_cases hed : b0.toNat = 0xed
                  · have h0 : utf8Step 0#8 b0 = 4#8 := by unfold utf8Step; simp [hed]
                    rw [h0] at hfold ⊢
                    by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x9f
                    · exact ⟨Or.inr (Or.inl ⟨hed, hb1⟩), by unfold utf8Step; simp [hb1.1, hb1.2]⟩
                    · have hr : utf8Step 4#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                      rw [hr, utf8Step_reject, utf8Fold_reject] at hfold; contradiction
                  · have hmid : (0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xec) ∨
                      (0xee ≤ b0.toNat ∧ b0.toNat ≤ 0xef) := by omega
                    have h0 : utf8Step 0#8 b0 = 2#8 := by
                      unfold utf8Step
                      rcases hmid with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [h1, h2, he0, ha, hb]
                    rw [h0] at hfold ⊢
                    by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf
                    · exact ⟨Or.inr (Or.inr ⟨he0, hed, hb1⟩), by unfold utf8Step; simp [hb1.1, hb1.2]⟩
                    · have hr : utf8Step 2#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                      rw [hr, utf8Step_reject, utf8Fold_reject] at hfold; contradiction
              rw [hb1_ok.2] at hfold
              by_cases hb2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xbf
              · have hst2 : utf8Step 1#8 b2 = 0#8 := by unfold utf8Step; simp [hb2.1, hb2.2]
                rw [hst2] at hfold
                obtain ⟨cps, hsc, hflat⟩ := utf8_decode_step_aux n tail (by simp at hlen; omega) hfold
                let cp := (b0.toNat - 0xE0) * 4096 + (b1.toNat - 0x80) * 64 + (b2.toNat - 0x80)
                have hcp_bounds : 0x800 ≤ cp ∧ cp ≤ 0xFFFF ∧ ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) := by
                  rcases hb1_ok.1 with ⟨he0, h1a, h1b⟩ | ⟨hed, h1a, h1b⟩ | ⟨hne0, hned, h1a, h1b⟩ <;> omega
                have hcp_sc : isUnicodeScalar cp := ⟨by omega, hcp_bounds.2.2⟩
                refine ⟨cp :: cps, ?_, ?_⟩
                · intro c hc
                  rcases List.mem_cons.mp hc with hceq | hc'
                  · exact hceq ▸ hcp_sc
                  · exact hsc c hc'
                · simp only [List.map_cons, List.flatten_cons, hflat]
                  have hne1 : ¬ (cp ≤ 0x7F) := by omega
                  have hne2 : ¬ (cp ≤ 0x7FF) := by omega
                  have he0 : BitVec.ofNat 8 (0xE0 + cp / 4096) = b0 := by
                    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                  have he1 : BitVec.ofNat 8 (0x80 + (cp / 64) % 64) = b1 := by
                    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                  have he2 : BitVec.ofNat 8 (0x80 + cp % 64) = b2 := by
                    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                  simp [encodeUtf8Scalar, hne1, hne2, hcp_bounds.2.1, he0, he1, he2]
              · have hr : utf8Step 1#8 b2 = 8#8 := by unfold utf8Step; simp [hb2]
                rw [hr, utf8Fold_reject] at hfold; contradiction
        · by_cases h4 : 0xf0 ≤ b0.toNat ∧ b0.toNat ≤ 0xf4
          · have hst0 : utf8Step 0#8 b0 =
                if b0.toNat = 0xf0 then 6#8 else if b0.toNat = 0xf4 then 7#8 else 5#8 := by
              unfold utf8Step
              by_cases hf0 : b0.toNat = 0xf0
              · simp [hf0]
              · by_cases hf4 : b0.toNat = 0xf4
                · simp [hf4]
                · have hm : 0xf1 ≤ b0.toNat ∧ b0.toNat ≤ 0xf3 := by omega
                  have hn1 : ¬ (b0.toNat ≤ 0x7f) := by omega
                  have hn2 : ¬ (0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf) := by omega
                  have hn3 : b0.toNat ≠ 0xe0 := by omega
                  have hn4 : ¬ ((0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xec) ∨
                      (0xee ≤ b0.toNat ∧ b0.toNat ≤ 0xef)) := by omega
                  have hn5 : b0.toNat ≠ 0xed := by omega
                  simp [hf0, hf4, hm.1, hm.2, hn1, hn2, hn3, hn4, hn5]
            cases rest with
            | nil =>
              rw [hst0] at hfold
              split at hfold <;> try contradiction
              split at hfold <;> contradiction
            | cons b1 rest1 =>
              rw [hst0, utf8Fold_cons] at hfold
              have hb1_ok :
                  ((b0.toNat = 0xf0 ∧ 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf) ∨
                   (b0.toNat = 0xf4 ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8f) ∨
                   (0xf1 ≤ b0.toNat ∧ b0.toNat ≤ 0xf3 ∧ 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf)) ∧
                  utf8Step (if b0.toNat = 0xf0 then 6#8 else if b0.toNat = 0xf4 then 7#8 else 5#8) b1 = 2#8 := by
                by_cases hf0 : b0.toNat = 0xf0
                · simp only [hf0, ↓reduceIte] at hfold
                  by_cases hb1 : 0x90 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf
                  · exact ⟨Or.inl ⟨hf0, hb1⟩, by simp only [hf0, ↓reduceIte]; unfold utf8Step; simp [hb1.1, hb1.2]⟩
                  · have hr : utf8Step 6#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                    rw [hr, utf8Fold_reject] at hfold; contradiction
                · rw [ite_eq_right_iff.mpr (fun h => absurd h hf0)] at hfold ⊢
                  by_cases hf4 : b0.toNat = 0xf4
                  · simp only [hf4, ↓reduceIte] at hfold
                    by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0x8f
                    · exact ⟨Or.inr (Or.inl ⟨hf4, hb1⟩), by simp only [hf4, ↓reduceIte]; unfold utf8Step; simp [hb1.1, hb1.2]⟩
                    · have hr : utf8Step 7#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                      rw [hr, utf8Fold_reject] at hfold; contradiction
                  · rw [ite_eq_right_iff.mpr (fun h => absurd h hf4)] at hfold ⊢
                    by_cases hb1 : 0x80 ≤ b1.toNat ∧ b1.toNat ≤ 0xbf
                    · exact ⟨Or.inr (Or.inr ⟨by omega, by omega, hb1⟩), by unfold utf8Step; simp [hb1.1, hb1.2]⟩
                    · have hr : utf8Step 5#8 b1 = 8#8 := by unfold utf8Step; simp [hb1]
                      rw [hr, utf8Fold_reject] at hfold; contradiction
              rw [hb1_ok.2] at hfold
              cases rest1 with
              | nil => simp [utf8Fold] at hfold
              | cons b2 rest2 =>
                rw [utf8Fold_cons] at hfold
                by_cases hb2 : 0x80 ≤ b2.toNat ∧ b2.toNat ≤ 0xbf
                · have hst2 : utf8Step 2#8 b2 = 1#8 := by unfold utf8Step; simp [hb2.1, hb2.2]
                  rw [hst2] at hfold
                  cases rest2 with
                  | nil => simp [utf8Fold] at hfold
                  | cons b3 tail =>
                    rw [utf8Fold_cons] at hfold
                    by_cases hb3 : 0x80 ≤ b3.toNat ∧ b3.toNat ≤ 0xbf
                    · have hst3 : utf8Step 1#8 b3 = 0#8 := by unfold utf8Step; simp [hb3.1, hb3.2]
                      rw [hst3] at hfold
                      obtain ⟨cps, hsc, hflat⟩ := utf8_decode_step_aux n tail (by simp at hlen; omega) hfold
                      let cp := (b0.toNat - 0xF0) * 262144 + (b1.toNat - 0x80) * 4096 +
                                (b2.toNat - 0x80) * 64 + (b3.toNat - 0x80)
                      have hcp_bounds : 0x10000 ≤ cp ∧ cp ≤ 0x10FFFF := by
                        rcases hb1_ok.1 with ⟨hf0, h1a, h1b⟩ | ⟨hf4, h1a, h1b⟩ | ⟨h0a, h0b, h1a, h1b⟩ <;> omega
                      have hcp_sc : isUnicodeScalar cp := ⟨hcp_bounds.2, by omega⟩
                      refine ⟨cp :: cps, ?_, ?_⟩
                      · intro c hc
                        rcases List.mem_cons.mp hc with hceq | hc'
                        · exact hceq ▸ hcp_sc
                        · exact hsc c hc'
                      · simp only [List.map_cons, List.flatten_cons, hflat]
                        have hne1 : ¬ (cp ≤ 0x7F) := by omega
                        have hne2 : ¬ (cp ≤ 0x7FF) := by omega
                        have hne3 : ¬ (cp ≤ 0xFFFF) := by omega
                        have he0 : BitVec.ofNat 8 (0xF0 + cp / 262144) = b0 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                        have he1 : BitVec.ofNat 8 (0x80 + (cp / 4096) % 64) = b1 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                        have he2 : BitVec.ofNat 8 (0x80 + (cp / 64) % 64) = b2 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                        have he3 : BitVec.ofNat 8 (0x80 + cp % 64) = b3 := by
                          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; omega
                        simp [encodeUtf8Scalar, hne1, hne2, hne3, he0, he1, he2, he3]
                    · have hr : utf8Step 1#8 b3 = 8#8 := by unfold utf8Step; simp [hb3]
                      rw [hr, utf8Fold_reject] at hfold; contradiction
                · have hr : utf8Step 2#8 b2 = 8#8 := by unfold utf8Step; simp [hb2]
                  rw [hr, utf8Fold_reject] at hfold; contradiction
          · have hr : utf8Step 0#8 b0 = 8#8 := by
              unfold utf8Step
              have : ¬(b0.toNat ≤ 0x7f) ∧ ¬(0xc2 ≤ b0.toNat ∧ b0.toNat ≤ 0xdf) ∧
                  b0.toNat ≠ 0xe0 ∧
                  ¬((0xe1 ≤ b0.toNat ∧ b0.toNat ≤ 0xec) ∨ (0xee ≤ b0.toNat ∧ b0.toNat ≤ 0xef)) ∧
                  b0.toNat ≠ 0xed ∧ b0.toNat ≠ 0xf0 ∧
                  ¬(0xf1 ≤ b0.toNat ∧ b0.toNat ≤ 0xf3) ∧ b0.toNat ≠ 0xf4 := by omega
              simp [this.1, this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1,
                this.2.2.2.2.2.1, this.2.2.2.2.2.2.1, this.2.2.2.2.2.2.2]
            rw [hr, utf8Fold_reject] at hfold; contradiction

/-- Exact soundness & completeness of the 9-state RFC 3629 UTF-8 DFA:
    `utf8Valid bs = true` iff `bs` is the concatenation of canonical UTF-8 encodings of Unicode
    scalar values (`U+0000..U+D7FF`, `U+E000..U+10FFFF`). -/
public theorem utf8Valid_iff_exists_scalars (bs : List (BitVec 8)) :
    utf8Valid bs = true ↔
      ∃ cps : List Nat, (∀ c ∈ cps, isUnicodeScalar c) ∧
        (cps.map encodeUtf8Scalar).flatten = bs := by
  unfold utf8Valid
  rw [beq_iff_eq]
  constructor
  · exact utf8_decode_step_aux bs.length bs (Nat.le_refl _)
  · rintro ⟨cps, hsc, rfl⟩
    induction cps with
    | nil => rfl
    | cons cp tl ih =>
      simp only [List.map_cons, List.flatten_cons, utf8Fold_append]
      rw [utf8Fold_encodeUtf8Scalar (hsc cp (by simp))]
      exact ih (fun c hc => hsc c (List.mem_cons_of_mem _ hc))

end VerifiedLibraries.FrcCli.Utf8Pure
