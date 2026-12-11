/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module


/-!
# Pure Constant-Time Masking & Selection (`ProofLib.Pure.BitOps.Mask`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, `Init` only, enforced by
  `pure-import-boundary`).
- **Purpose**: Branchless constant-time bitmasking, selection, and swap combinators (`ctMask`,
  `ctSelect`, `ctSelectXor`, `ctSwap`) and their algebraic equivalences.
-/

public section

namespace AtomSep.Pure

/-! ## Constant-Time Masking & Selection -/

/-- All-ones (`true`) or all-zeros (`false`) constant-time bitmask of width `w`. -/
@[expose] def ctMask {w : Nat} (b : Bool) : BitVec w :=
  if b then BitVec.allOnes w else 0#w

/-- Bitwise constant-time select (`a` where `m` is `1`, `b` where `m` is `0`). -/
@[expose] def ctSelect {w : Nat} (m a b : BitVec w) : BitVec w :=
  (a &&& m) ||| (b &&& ~~~m)

/-- XOR-mask constant-time select (`b ^^^ ((a ^^^ b) &&& m)`). -/
@[expose] def ctSelectXor {w : Nat} (m a b : BitVec w) : BitVec w :=
  b ^^^ ((a ^^^ b) &&& m)

/-- Bitwise constant-time conditional swap under mask `m`. -/
@[expose] def ctSwap {w : Nat} (m a b : BitVec w) : BitVec w × BitVec w :=
  (ctSelect m b a, ctSelect m a b)

theorem ctSelect_eq_ctSelectXor {w : Nat} (m a b : BitVec w) :
    ctSelect m a b = ctSelectXor m a b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ctSelect, ctSelectXor, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases m.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl

@[simp] theorem ctSelect_allOnes {w : Nat} (a b : BitVec w) :
    ctSelect (BitVec.allOnes w) a b = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [ctSelect, hi]

@[simp] theorem ctSelect_zero {w : Nat} (a b : BitVec w) :
    ctSelect 0#w a b = b := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [ctSelect, hi]

@[simp] theorem ctSelect_ctMask {w : Nat} (c : Bool) (a b : BitVec w) :
    ctSelect (ctMask c) a b = if c then a else b := by
  cases c <;> simp [ctMask]

@[simp] theorem ctSelect_self {w : Nat} (m a : BitVec w) :
    ctSelect m a a = a := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [ctSelect, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hi, decide_true, Bool.true_and]
  cases m.getLsbD i <;> cases a.getLsbD i <;> rfl

theorem ctMask_eq_neg_bool {w : Nat} (b : Bool) :
    (0#w - if b then 1#w else 0#w) = ctMask b := by
  cases b
  · simp [ctMask]
  · simp only [↓reduceIte, ctMask, BitVec.zero_sub]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_neg, BitVec.toNat_allOnes]
    cases w with
    | zero => simp
    | succ n =>
      have h1 : 1 < 2 ^ (n + 1) := by
        have := Nat.one_le_two_pow (n := n)
        omega
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem ctSwap_ctMask {w : Nat} (c : Bool) (a b : BitVec w) :
    ctSwap (ctMask c) a b = if c then (b, a) else (a, b) := by
  cases c <;> simp [ctSwap, ctMask]

@[simp] theorem ctSwap_involutive {w : Nat} (m a b : BitVec w) :
    let p := ctSwap m a b
    ctSwap m p.1 p.2 = (a, b) := by
  simp only [ctSwap, Prod.mk.injEq]
  constructor <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [ctSelect, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
                hi, decide_true, Bool.true_and]
     cases m.getLsbD i <;> cases a.getLsbD i <;> cases b.getLsbD i <;> rfl)

end AtomSep.Pure
