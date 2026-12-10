/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Helpers for `Io::Error`, `RawVecInner`, and `Sync::Once` (`VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure`)

Pure constants, lookup tables, capacity-growth arithmetic, and bitvector lemmas for:
- `std::sys::io::error::unix::{is_interrupted, decode_error_kind}`,
- `alloc::raw_vec::RawVecInner::{finish_grow, do_reserve_and_handle}`,
- `std::sys::sync::once::futex::Once::call`.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd.Pure

/-! ## 1. `std::sys::io::error::unix` Constants & Lookup Table -/

/-- Linux `EINTR` errno (`4`). -/
def EINTR : BitVec 32 := 4#32

/-- `std::io::ErrorKind::Interrupted` discriminant (`35 = 0x23`). -/
def ERROR_KIND_INTERRUPTED : BitVec 8 := 0x23#8

/-- `std::io::ErrorKind::ArgumentListTooLong` (`E2BIG = 7`, jump slot `b = 1`, discriminant `34 = 0x22`). -/
def ERROR_KIND_ARG_LIST_TOO_LONG : BitVec 8 := 0x22#8

/-- `std::io::ErrorKind::Uncategorized` discriminant (`42 = 0x2a`). -/
def ERROR_KIND_UNCATEGORIZED : BitVec 8 := 0x2a#8

/-- Exact 122-byte `.rodata` jump-slot table for `decode_error_kind` (`errno - 1 ∈ 0..121`). -/
def decodeErrorKindTable : List (BitVec 8) :=
  [ 0x00#8, 0x3a#8, 0x4a#8, 0x2e#8, 0x4a#8, 0x4a#8, 0x01#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x24#8, 0x2a#8, 0x00#8, 0x4a#8, 0x4a#8, 0x1e#8,
    0x22#8, 0x16#8, 0x4a#8, 0x20#8, 0x34#8, 0x32#8, 0x04#8, 0x04#8,
    0x4a#8, 0x3c#8, 0x42#8, 0x40#8, 0x10#8, 0x30#8, 0x44#8, 0x14#8,
    0x4a#8, 0x4a#8, 0x2c#8, 0x1a#8, 0x4a#8, 0x02#8, 0x0e#8, 0x46#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x02#8, 0x4a#8,
    0x4a#8, 0x1c#8, 0x26#8, 0x38#8, 0x28#8, 0x4a#8, 0x06#8, 0x12#8,
    0x4a#8, 0x4a#8, 0x3e#8, 0x4a#8, 0x4a#8, 0x48#8, 0x0c#8, 0x4a#8,
    0x36#8, 0x4a#8, 0x0a#8, 0x08#8, 0x4a#8, 0x4a#8, 0x4a#8, 0x4a#8,
    0x4a#8, 0x18#8 ]

/-- `ErrorKind` discriminants for the 38 even jump slots `b = 2 * k` (`k ∈ 0..37`). -/
def decodeErrorKindEvenVals : List (BitVec 8) :=
  [ 0x01#8, 0x24#8, 0x28#8, 0x06#8, 0x13#8, 0x27#8, 0x02#8, 0x10#8,
    0x19#8, 0x03#8, 0x0b#8, 0x1f#8, 0x1a#8, 0x21#8, 0x08#8, 0x1c#8,
    0x0e#8, 0x0c#8, 0x0d#8, 0x09#8, 0x05#8, 0x26#8, 0x1e#8, 0x23#8,
    0x11#8, 0x14#8, 0x0f#8, 0x04#8, 0x0a#8, 0x00#8, 0x1d#8, 0x07#8,
    0x18#8, 0x1b#8, 0x20#8, 0x12#8, 0x16#8, 0x2a#8 ]

/-- Maps a jump-slot byte `b` from `decodeErrorKindTable` to its `io::ErrorKind` discriminant. -/
def decodeErrorKindFromSlot (b : BitVec 8) : BitVec 8 :=
  if b == 1#8 then ERROR_KIND_ARG_LIST_TOO_LONG
  else decodeErrorKindEvenVals.getD (b.toNat / 2) ERROR_KIND_UNCATEGORIZED

/-- Pure model of `std::sys::io::error::unix::decode_error_kind(errno : i32) -> ErrorKind`. -/
def decodeErrorKind (errno : BitVec 32) : BitVec 8 :=
  let idx := (errno - 1#32).toNat
  if idx ≤ 121 then decodeErrorKindFromSlot (decodeErrorKindTable.getD idx 0#8)
  else ERROR_KIND_UNCATEGORIZED

@[simp] theorem decodeErrorKindTable_length : decodeErrorKindTable.length = 122 := rfl
@[simp] theorem decodeErrorKindEvenVals_length : decodeErrorKindEvenVals.length = 38 := rfl
@[simp] theorem decodeErrorKind_eintr : decodeErrorKind EINTR = ERROR_KIND_INTERRUPTED := rfl
@[simp] theorem decodeErrorKind_four : decodeErrorKind 4#32 = 0x23#8 := rfl
@[simp] theorem decodeErrorKind_zero : decodeErrorKind 0#32 = 0x2a#8 := rfl

private theorem decodeErrorKindTable_slot_fin (i : Fin 122) :
    let b := decodeErrorKindTable.getD i.val 0#8
    b = 1#8 ∨ (b.toNat ≤ 74 ∧ b.toNat % 2 = 0) := by
  revert i; decide

theorem decodeErrorKindTable_slot_valid {idx : Nat} (hidx : idx < 122) :
    let b := decodeErrorKindTable.getD idx 0#8
    b = 1#8 ∨ ∃ k : Fin 38, b = BitVec.ofNat 8 (2 * k.val) := by
  have h := decodeErrorKindTable_slot_fin ⟨idx, hidx⟩
  dsimp only at h ⊢
  rcases h with h1 | ⟨hle, heven⟩
  · exact Or.inl h1
  · refine Or.inr ⟨⟨(decodeErrorKindTable.getD idx 0#8).toNat / 2, by omega⟩, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega

/-! ## 2. `std::sys::sync::once::futex::Once` State Constants -/

/-- `Once` completed state (`0`). -/
def ONCE_COMPLETE : BitVec 32 := 0#32

/-- `Once` running state (`1`, no queued waiters). -/
def ONCE_RUNNING : BitVec 32 := 1#32

/-- `Once` poisoned state (`2`). -/
def ONCE_POISONED : BitVec 32 := 2#32

/-- `Once` initial incomplete state (`3`). -/
def ONCE_INCOMPLETE : BitVec 32 := 3#32

/-- `Once` queued-waiters bit (`4`). -/
def ONCE_QUEUED : BitVec 32 := 4#32

/-! ## 3. `RawVecInner` Growth Arithmetic (`Vec<u8>`) -/

/-- Minimum non-zero `RawVec` capacity for 1-byte elements (`MIN_NON_ZERO_CAP = 8`). -/
def MIN_NON_ZERO_CAP_U8 : Nat := 8

/-- Exact new capacity selected by `RawVecInner::do_reserve_and_handle` for `elem_size = 1`:
    `max(max(len + additional, 2 * oldCap), 8)`. -/
def rawVecGrowCap (oldCap reqCap : Nat) : Nat :=
  Nat.max (Nat.max reqCap (2 * oldCap)) MIN_NON_ZERO_CAP_U8

theorem rawVecGrowCap_ge_req (oldCap reqCap : Nat) :
    reqCap ≤ rawVecGrowCap oldCap reqCap := by
  unfold rawVecGrowCap MIN_NON_ZERO_CAP_U8
  exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCap_ge_double (oldCap reqCap : Nat) :
    2 * oldCap ≤ rawVecGrowCap oldCap reqCap := by
  unfold rawVecGrowCap MIN_NON_ZERO_CAP_U8
  exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)

theorem rawVecGrowCap_ge_eight (oldCap reqCap : Nat) :
    8 ≤ rawVecGrowCap oldCap reqCap := by
  unfold rawVecGrowCap MIN_NON_ZERO_CAP_U8
  exact Nat.le_max_right _ _

theorem rawVecGrowCap_pos (oldCap reqCap : Nat) :
    1 ≤ rawVecGrowCap oldCap reqCap := by
  have h := rawVecGrowCap_ge_eight oldCap reqCap
  omega

theorem rawVecGrowCap_gt_old (oldCap reqCap : Nat) :
    oldCap < rawVecGrowCap oldCap reqCap := by
  have h2 := rawVecGrowCap_ge_double oldCap reqCap
  have h8 := rawVecGrowCap_ge_eight oldCap reqCap
  omega

theorem rawVecGrowCap_le_of_bounds {oldCap reqCap bound : Nat}
    (hreq : reqCap ≤ bound) (hdbl : 2 * oldCap ≤ bound) (hmin : 8 ≤ bound) :
    rawVecGrowCap oldCap reqCap ≤ bound := by
  unfold rawVecGrowCap MIN_NON_ZERO_CAP_U8
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hreq, hdbl⟩, hmin⟩

/-- Upper bound `2^63 - align` (`isize::MAX + 1 - align`) checked in `RawVecInner::finish_grow`:
    for any `size ≤ 2 ^ 62` (including `MAX_MALLOC_REQ = 20 GiB`) and `align ≤ 16`,
    `size ≤ (0x8000000000000000#64 - BitVec.ofNat 64 align).toNat`. -/
theorem size_le_isize_max_sub_align {size align : Nat}
    (hsize : size ≤ 2 ^ 62) (halign : align ≤ 16) :
    size ≤ (0x8000000000000000#64 - BitVec.ofNat 64 align).toNat := by
  have ha_lt : align < 2 ^ 64 := by
    have : 16 < 2 ^ 64 := by decide
    exact Nat.lt_of_le_of_lt halign this
  have ha_val : (BitVec.ofNat 64 align).toNat = align := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ha_lt
  have ha_le : (BitVec.ofNat 64 align).toNat ≤ (0x8000000000000000#64).toNat := by
    rw [ha_val]
    have : 16 ≤ (0x8000000000000000#64).toNat := by decide
    exact Nat.le_trans halign this
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr ha_le), ha_val]
  have h62 : 2 ^ 62 + 16 ≤ (0x8000000000000000#64).toNat := by decide
  exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add hsize halign) h62)

end VerifiedLibraries.RustStd.Pure
end
