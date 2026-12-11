/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Solvers.EncCursor
public import Specs.Codec.Enc

/-!
# Regression Tests for `enc_cursor_solve`, `cursor_solve`, & `enc_cursor_norm`

Positive, negative (`#guard_msgs`), custom-encoder extensibility, multi-goal scoping, and
strict axiom-cone (`#print axioms`) tests for `ProofLib.Solvers.EncCursor`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.EncCursorSolverTest

open Specs.Codec AtomSep.Solvers

/-! ## 1. `Specs.Codec.Enc` Combinators (Intro, Inversion, Uniqueness, Inclusion) -/

def sampleFrame (tag : BitVec 8) (payload : Bytes) : Enc Unit := do
  Enc.check (payload.length ≤ 255)
  Enc.checkCanon (tag ≠ 0#8)
  Enc.limit (payload.length ≤ 64)
  Enc.emit [tag]
  Enc.emit [BitVec.ofNat 8 payload.length]
  Enc.emit payload

theorem enc_emit_seq_intro (tag : BitVec 8) (payload : Bytes)
    (h1 : payload.length ≤ 255) (h2 : tag ≠ 0#8) (h3 : payload.length ≤ 64) :
    (sampleFrame tag payload).runs { canon := true, lim := true } ()
      ([tag] ++ [BitVec.ofNat 8 payload.length] ++ payload) := by
  enc_cursor_solve [sampleFrame]

theorem enc_emit_seq_inv (tag : BitVec 8) (payload w : Bytes)
    (h : (sampleFrame tag payload).runs { canon := true, lim := true } () w) :
    payload.length ≤ 64 ∧ tag ≠ 0#8 ∧ w = tag :: BitVec.ofNat 8 payload.length :: payload := by
  enc_cursor_solve [sampleFrame]

theorem enc_canonical_unique (tag : BitVec 8) (payload w₁ w₂ : Bytes)
    (h₁ : (sampleFrame tag payload).runs { canon := true, lim := false } () w₁)
    (h₂ : (sampleFrame tag payload).runs { canon := true, lim := false } () w₂) :
    w₁ = w₂ := by
  enc_cursor_solve [sampleFrame]

theorem enc_permissive_inclusion (tag : BitVec 8) (payload w : Bytes)
    (h : (sampleFrame tag payload).runs { canon := true, lim := true } () w) :
    (sampleFrame tag payload).runs { canon := false, lim := false } () w := by
  enc_cursor_solve [sampleFrame]

def samplePickCanon (n : Nat) : Enc Unit := do
  let pad ← Enc.pickCanon 0 (fun p => p ≤ 3)
  Enc.emit (List.replicate pad 0#8)
  Enc.emit [BitVec.ofNat 8 n]

theorem enc_pickCanon_canonical_unique (n : Nat) (w₁ w₂ : Bytes)
    (h₁ : (samplePickCanon n).runs { canon := true, lim := false } () w₁)
    (h₂ : (samplePickCanon n).runs { canon := true, lim := false } () w₂) :
    w₁ = w₂ := by
  enc_cursor_solve [samplePickCanon]

theorem enc_pickCanon_permissive_witness (n : Nat) :
    (samplePickCanon n).runs { canon := false, lim := false } ()
      ([0#8, 0#8, BitVec.ofNat 8 n]) := by
  enc_cursor_norm [samplePickCanon]
  exact ⟨2, by omega, by rfl⟩

def sampleCapture (body : Enc Unit) : Enc Unit := do
  let ((), sub) ← Enc.capture body
  Enc.emit ([BitVec.ofNat 8 sub.length] ++ sub)

theorem enc_capture_roundtrip (bs w : Bytes)
    (h : (sampleCapture (Enc.emit bs)).runs { canon := false, lim := false } () w) :
    w = BitVec.ofNat 8 bs.length :: bs := by
  enc_cursor_solve [sampleCapture]

theorem enc_fail_reject (ctx : EncCtx) (bs w : Bytes) :
    ¬ ((Enc.emit bs >>= fun _ => (Enc.fail : Enc Unit)).runs ctx () w) := by
  intro h
  enc_cursor_solve

theorem enc_ofFn_encodeBy_inv (ctx : EncCtx) (dec : Bytes → Option Nat) (n : Nat) (w : Bytes)
    (h : (Enc.ofFn (Enc.encodeBy dec)).runs ctx n w) :
    dec w = some n := by
  enc_cursor_solve

theorem enc_orElse_intro_left (ctx : EncCtx) (bs₁ bs₂ : Bytes) :
    (Enc.emit bs₁ <|> Enc.emit bs₂).runs ctx () bs₁ := by
  enc_cursor_norm
  exact Or.inl trivial

theorem enc_abstract_bind_intro (ctx : EncCtx) (m₁ m₂ : Enc Unit) (w₁ w₂ : Bytes)
    (h₁ : m₁.runs ctx () w₁) (h₂ : m₂.runs ctx () w₂) :
    (m₁ >>= fun _ => m₂).runs ctx () (w₁ ++ w₂) := by
  enc_cursor_solve

/-! ## 2. Prefix-Cursor & Wire-Framing Algebra (`cursor_solve`) -/

theorem cursor_append_cancel_left (w₁ r₁ w₂ r₂ : Bytes)
    (h : w₁ ++ r₁ = w₂ ++ r₂) (h1 : w₁.length = 4) (h2 : w₂.length = 4) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  cursor_solve

theorem cursor_append_cancel_right (w₁ r₁ w₂ r₂ : Bytes)
    (h : w₁ ++ r₁ = w₂ ++ r₂) (h1 : r₁.length = 8) (h2 : r₂.length = 8) :
    w₁ = w₂ ∧ r₁ = r₂ := by
  cursor_solve

theorem cursor_append_cancel_same_prefix (w r₁ r₂ : Bytes)
    (h : w ++ r₁ = w ++ r₂) :
    r₁ = r₂ := by
  cursor_solve

theorem cursor_take_drop_three_part (hdr payload crc : Bytes) (hh : hdr.length = 4) :
    (hdr ++ payload ++ crc).take 4 = hdr ∧
    ((hdr ++ payload ++ crc).drop 4).take payload.length = payload ∧
    ((hdr ++ payload ++ crc).drop 4).drop payload.length = crc := by
  cursor_solve

theorem cursor_option_bind_inv {α β : Type}
    (p₁ : Bytes → Option (α × Bytes))
    (p₂ : α → Bytes → Option (β × Bytes))
    (buf rest : Bytes) (b : β)
    (h : (p₁ buf >>= fun x => p₂ x.1 x.2) = some (b, rest))
    (hdet : ∀ a mid, p₁ buf = some (a, mid) → p₂ a mid = some (b, rest) → rest.length ≤ buf.length) :
    rest.length ≤ buf.length := by
  enc_cursor_norm
  exact hdet _ _ ‹_› ‹_›

theorem cursor_except_bind_inv {ε α β : Type}
    (p₁ : Bytes → Except ε (α × Bytes))
    (p₂ : α → Bytes → Except ε (β × Bytes))
    (buf rest : Bytes) (b : β)
    (h : (p₁ buf >>= fun x => p₂ x.1 x.2) = Except.ok (b, rest))
    (hdet : ∀ a mid, p₁ buf = Except.ok (a, mid) → p₂ a mid = Except.ok (b, rest) → rest.length ≤ buf.length) :
    rest.length ≤ buf.length := by
  enc_cursor_norm
  exact hdet _ _ ‹_› ‹_›

theorem cursor_prefix_telescoping {α β : Type}
    (p₁ : Bytes → Option (α × Bytes))
    (p₂ : Bytes → Option (β × Bytes))
    (w₁ w₂ rest : Bytes) (a : α) (b : β)
    (h₁ : ∀ r, p₁ (w₁ ++ r) = some (a, r))
    (h₂ : ∀ r, p₂ (w₂ ++ r) = some (b, r)) :
    (p₁ (w₁ ++ w₂ ++ rest) >>= fun x => p₂ x.2 >>= fun y => some ((x.1, y.1), y.2)) =
      some ((a, b), rest) := by
  cursor_solve

/-! ## 3. Custom Sealed Relational Encoder Extensibility (`enc_cursor_solve [rules...]`) -/

structure CustomEnc where
  valid : Bytes → Prop

def customEmit (bs : Bytes) : CustomEnc := ⟨fun w => w = bs⟩
def customSeq (a b : CustomEnc) : CustomEnc :=
  ⟨fun w => ∃ w₁ w₂, a.valid w₁ ∧ b.valid w₂ ∧ w = w₁ ++ w₂⟩

theorem customEmit_valid_iff (bs w : Bytes) :
    (customEmit bs).valid w ↔ w = bs := Iff.rfl

theorem customSeq_valid_iff (a b : CustomEnc) (w : Bytes) :
    (customSeq a b).valid w ↔ ∃ w₁ w₂, a.valid w₁ ∧ b.valid w₂ ∧ w = w₁ ++ w₂ := Iff.rfl

theorem custom_enc_extensible (h p c w : Bytes)
    (hv : (customSeq (customEmit h) (customSeq (customEmit p) (customEmit c))).valid w) :
    w = h ++ p ++ c := by
  enc_cursor_solve [customSeq_valid_iff, customEmit_valid_iff]

/-! ## 4. Multi-Goal Scoping & Negative `#guard_msgs` Tests -/

theorem enc_cursor_multi_goal_scoped (bs₁ bs₂ : Bytes) :
    (Enc.emit bs₁).runs { canon := true } () bs₁ ∧
    (bs₁ ++ bs₂).take bs₁.length = bs₁ := by
  constructor
  · enc_cursor_solve
  · cursor_solve

/--
error: enc_cursor_solve: could not close goal
  w₁ = w₂
-/
#guard_msgs in
theorem enc_cursor_fail_unmatched_len (w₁ r₁ w₂ r₂ : Bytes)
    (h : w₁ ++ r₁ = w₂ ++ r₂) : w₁ = w₂ := by
  cursor_solve

/--
error: enc_cursor_solve: could not close goal
  10 ≤ 5
-/
#guard_msgs in
theorem enc_cursor_fail_unsat_check (ctx : EncCtx) :
    (Enc.check (10 ≤ 5)).runs ctx () [] := by
  enc_cursor_solve

/-! ## 5. Strict Axiom Cone Audit (Zero `ofReduceBool`, Zero `sorryAx`) -/

/--
info: 'ProofLib.Testing.EncCursorSolverTest.enc_emit_seq_inv' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms enc_emit_seq_inv

/--
info: 'ProofLib.Testing.EncCursorSolverTest.cursor_prefix_telescoping' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms cursor_prefix_telescoping

end ProofLib.Testing.EncCursorSolverTest

end
