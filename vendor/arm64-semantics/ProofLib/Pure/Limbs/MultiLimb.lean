/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Pure.Bytes
public import ProofLib.Pure.Limbs.Word

/-!
# Pure Multi-Limb Arithmetic, Arbitrary-Length Byte Codecs, & Radix Carries (`ProofLib.Pure.Limbs.MultiLimb`)

- **Layer / Role**: Untrusted pure proof library (`ProofLib.Pure`, enforced by
  `pure-import-boundary`).
- **Purpose**: Abstract-base `N`-limb values (`limbsVal`, `limbs64Val`), generic `N`-limb
  arithmetic (`addLimbs64`, `subLimbs64`, `mulScalarLimbs64`, `mulAddLimbs64`), arbitrary-length
  LE/BE byte-list codecs (`natOfBytesLE`/`BE`, `bytesLEOfNat`/`BE`), and radix-`2^r` carry chains.
-/

public section

namespace AtomSep.Pure

/-! ## 4. Abstract-Base `N`-Limb Value (`limbsVal`, `limbs64Val`) -/

/-- Little-endian radix-`B` interpretation of a limb list (keeps `B` abstract). -/
@[expose] def limbsVal (B : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + B * limbsVal B xs

/-- Little-endian `2^64`-radix value of a list of 64-bit limbs. -/
@[expose] def limbs64Val (xs : List (BitVec 64)) : Nat :=
  limbsVal (2 ^ 64) (xs.map BitVec.toNat)

@[simp] theorem limbsVal_nil (B : Nat) : limbsVal B [] = 0 := rfl

@[simp] theorem limbsVal_cons (B x : Nat) (xs : List Nat) :
    limbsVal B (x :: xs) = x + B * limbsVal B xs := rfl

@[simp] theorem limbsVal_singleton (B x : Nat) : limbsVal B [x] = x := by simp

/-- Concatenation law for `limbsVal`. -/
theorem limbsVal_append (B : Nat) (xs ys : List Nat) :
    limbsVal B (xs ++ ys) = limbsVal B xs + B ^ xs.length * limbsVal B ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, limbsVal_cons, List.length_cons, ih, Nat.mul_add]
    rw [Nat.pow_succ' (m := B), Nat.mul_assoc, Nat.add_assoc]

@[simp] theorem limbsVal_replicate_zero (B n : Nat) :
    limbsVal B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

private theorem add_mul_lt_mul {B M x y : Nat} (hx : x < B) (hy : y < M) :
    x + B * y < B * M := by
  have h1 : x + B * y < B + B * y := Nat.add_lt_add_right hx _
  have h2 : B + B * y = B * (y + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  exact Nat.lt_of_lt_of_le (h2 ▸ h1) (Nat.mul_le_mul_left B hy)

/-- Strict upper bound for canonical `< B` limbs. -/
theorem limbsVal_lt {B : Nat} (xs : List Nat) (h : ∀ x ∈ xs, x < B) :
    limbsVal B xs < B ^ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [limbsVal_cons, List.length_cons]
    rw [Nat.pow_succ' (m := B)]
    exact add_mul_lt_mul (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Strict upper bound for `limbs64Val`. -/
theorem limbs64Val_lt (xs : List (BitVec 64)) :
    limbs64Val xs < (2 ^ 64) ^ xs.length := by
  unfold limbs64Val
  simpa using limbsVal_lt (B := 2 ^ 64) (xs.map BitVec.toNat) (by
    intro y hy; rcases List.mem_map.mp hy with ⟨v, _, rfl⟩; exact v.isLt)

private theorem add_mul_mod_mul {B M x v : Nat} (hx : x < B) (hM : 0 < M) :
    (x + B * v) % (B * M) = x + B * (v % M) := by
  have hdecomp : x + B * v = (x + B * (v % M)) + (B * M) * (v / M) := by
    have hdm : v = M * (v / M) + v % M := (Nat.div_add_mod v M).symm
    conv => lhs; rw [hdm]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm ((B * M) * _), Nat.add_assoc]
  rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (add_mul_lt_mul hx (Nat.mod_lt v hM))]

/-- Low `k` limbs via `mod B^k`. -/
theorem limbsVal_mod_pow {B : Nat} (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x < B) :
    limbsVal B xs % B ^ k = limbsVal B (xs.take k) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp [Nat.mod_one]
    | succ k =>
      have hx : x < B := h x (List.mem_cons_self ..)
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      simp only [limbsVal_cons, List.take_succ_cons]
      rw [Nat.pow_succ' (m := B), add_mul_mod_mul hx (Nat.pow_pos hB),
          ih k (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- High limbs above index `k` via `div B^k`. -/
theorem limbsVal_div_pow {B : Nat} (xs : List Nat) (k : Nat) (h : ∀ x ∈ xs, x < B) :
    limbsVal B xs / B ^ k = limbsVal B (xs.drop k) := by
  induction xs generalizing k with
  | nil => simp
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hx : x < B := h x (List.mem_cons_self ..)
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le x) hx
      simp only [limbsVal_cons, List.drop_succ_cons]
      rw [Nat.pow_succ' (m := B), ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hx, Nat.zero_add]
      exact ih k (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Uniqueness of canonical `< B` limb representations of equal length. -/
theorem limbsVal_ext {B : Nat} {xs ys : List Nat} (hlen : xs.length = ys.length)
    (hx : ∀ x ∈ xs, x < B) (hy : ∀ y ∈ ys, y < B)
    (hval : limbsVal B xs = limbsVal B ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hx0 : x < B := hx x (List.mem_cons_self ..)
      have hy0 : y < B := hy y (List.mem_cons_self ..)
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le x) hx0
      simp only [limbsVal_cons] at hval
      have hmod := congrArg (· % B) hval
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hx0, Nat.mod_eq_of_lt hy0] at hmod
      have hdiv := congrArg (· / B) hval
      rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt hx0, Nat.div_eq_of_lt hy0, Nat.zero_add, Nat.zero_add] at hdiv
      rw [hmod, ih (Nat.succ.inj hlen) (fun a ha => hx a (List.mem_cons_of_mem _ ha))
          (fun a ha => hy a (List.mem_cons_of_mem _ ha)) hdiv]

@[simp] theorem limbs64Val_nil : limbs64Val [] = 0 := rfl

@[simp] theorem limbs64Val_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    limbs64Val (x :: xs) = x.toNat + 2 ^ 64 * limbs64Val xs := rfl

@[simp] theorem limbs64Val_singleton (x : BitVec 64) : limbs64Val [x] = x.toNat := by
  simp [limbs64Val]

/-- Concatenation law for `limbs64Val`. -/
theorem limbs64Val_append (xs ys : List (BitVec 64)) :
    limbs64Val (xs ++ ys) = limbs64Val xs + (2 ^ 64) ^ xs.length * limbs64Val ys := by
  unfold limbs64Val; rw [List.map_append, limbsVal_append, List.length_map]

/-! ## 5. Generic `N`-Limb Arithmetic (`addLimbs64`, `subLimbs64`, `mulScalarLimbs64`, `mulAddLimbs64`) -/

/-- Multi-limb addition with carry-in, returning `(sumLimbs, carryOut)`. -/
@[expose] def addLimbs64 (xs ys : List (BitVec 64)) (cin : Bool := false) :
    List (BitVec 64) × Bool :=
  match xs, ys with
  | [], _ | _, [] => ([], cin)
  | x :: xs, y :: ys =>
    let (s, c1) := adc64 x y cin
    let (rest, cout) := addLimbs64 xs ys c1
    (s :: rest, cout)

/-- Multi-limb subtraction with borrow-in, returning `(diffLimbs, borrowOut)`. -/
@[expose] def subLimbs64 (xs ys : List (BitVec 64)) (bin : Bool := false) :
    List (BitVec 64) × Bool :=
  match xs, ys with
  | [], _ | _, [] => ([], bin)
  | x :: xs, y :: ys =>
    let (d, b1) := sbb64 x y bin
    let (rest, bout) := subLimbs64 xs ys b1
    (d :: rest, bout)

/-- Multi-limb scalar multiplication `xs * k + carry`, returning `(prodLimbs, carryOut)`. -/
@[expose] def mulScalarLimbs64 (xs : List (BitVec 64)) (k : BitVec 64)
    (carry : BitVec 64 := 0#64) : List (BitVec 64) × BitVec 64 :=
  match xs with
  | [] => ([], carry)
  | x :: xs =>
    let (lo, hi) := mac64 carry x k
    let (rest, cout) := mulScalarLimbs64 xs k hi
    (lo :: rest, cout)

/-- Multi-limb multiply-accumulate `acc + xs * k + carry` (schoolbook / CIOS inner loop). -/
@[expose] def mulAddLimbs64 (acc xs : List (BitVec 64)) (k : BitVec 64)
    (carry : BitVec 64 := 0#64) : List (BitVec 64) × BitVec 64 :=
  match acc, xs with
  | [], _ | _, [] => ([], carry)
  | a :: acc, x :: xs =>
    let (lo, hi) := macCarry64 a x k carry
    let (rest, cout) := mulAddLimbs64 acc xs k hi
    (lo :: rest, cout)

@[simp] theorem addLimbs64_length (xs ys : List (BitVec 64)) (cin : Bool) :
    (addLimbs64 xs ys cin).1.length = min xs.length ys.length := by
  induction xs generalizing ys cin with
  | nil => simp [addLimbs64]
  | cons x xs ih => cases ys with
    | nil => simp [addLimbs64]
    | cons y ys => simp only [addLimbs64, List.length_cons, ih]; omega

@[simp] theorem subLimbs64_length (xs ys : List (BitVec 64)) (bin : Bool) :
    (subLimbs64 xs ys bin).1.length = min xs.length ys.length := by
  induction xs generalizing ys bin with
  | nil => simp [subLimbs64]
  | cons x xs ih => cases ys with
    | nil => simp [subLimbs64]
    | cons y ys => simp only [subLimbs64, List.length_cons, ih]; omega

@[simp] theorem mulScalarLimbs64_length (xs : List (BitVec 64)) (k carry : BitVec 64) :
    (mulScalarLimbs64 xs k carry).1.length = xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons x xs ih => simp [mulScalarLimbs64, ih]

@[simp] theorem mulAddLimbs64_length (acc xs : List (BitVec 64)) (k carry : BitVec 64) :
    (mulAddLimbs64 acc xs k carry).1.length = min acc.length xs.length := by
  induction acc generalizing xs carry with
  | nil => simp [mulAddLimbs64]
  | cons a acc ih => cases xs with
    | nil => simp [mulAddLimbs64]
    | cons x xs => simp only [mulAddLimbs64, List.length_cons, ih]; omega

/-- Exact value identity for `addLimbs64` on equal-length limb lists. -/
theorem addLimbs64_val {xs ys : List (BitVec 64)} (hlen : xs.length = ys.length) (cin : Bool) :
    limbs64Val (addLimbs64 xs ys cin).1 +
        (addLimbs64 xs ys cin).2.toNat * (2 ^ 64) ^ xs.length =
      limbs64Val xs + limbs64Val ys + cin.toNat := by
  induction xs generalizing ys cin with
  | nil => cases ys with | nil => simp [addLimbs64] | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hadc := adc64_val x y cin
      have hih := ih (Nat.succ.inj hlen) (adc64 x y cin).2
      simp only [addLimbs64, limbs64Val_cons, List.length_cons]
      rw [Nat.pow_succ' (m := 2 ^ 64), Nat.mul_left_comm _ (2 ^ 64), Nat.add_assoc, ← Nat.mul_add, hih]
      omega

/-- Exact value identity for `subLimbs64` on equal-length limb lists. -/
theorem subLimbs64_val {xs ys : List (BitVec 64)} (hlen : xs.length = ys.length) (bin : Bool) :
    limbs64Val (subLimbs64 xs ys bin).1 + limbs64Val ys + bin.toNat =
      limbs64Val xs + (subLimbs64 xs ys bin).2.toNat * (2 ^ 64) ^ xs.length := by
  induction xs generalizing ys bin with
  | nil => cases ys with | nil => simp [subLimbs64] | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hsbb := sbb64_val x y bin
      have hih := congrArg (2 ^ 64 * ·) (ih (Nat.succ.inj hlen) (sbb64 x y bin).2)
      simp only [Nat.mul_add] at hih
      simp only [subLimbs64, limbs64Val_cons, List.length_cons]
      rw [Nat.pow_succ' (m := 2 ^ 64), Nat.mul_left_comm _ (2 ^ 64)]
      omega

/-- Exact value identity for `mulScalarLimbs64`. -/
theorem mulScalarLimbs64_val (xs : List (BitVec 64)) (k carry : BitVec 64) :
    limbs64Val (mulScalarLimbs64 xs k carry).1 +
        (mulScalarLimbs64 xs k carry).2.toNat * (2 ^ 64) ^ xs.length =
      limbs64Val xs * k.toNat + carry.toNat := by
  induction xs generalizing carry with
  | nil => simp [mulScalarLimbs64]
  | cons x xs ih =>
    have hmac := mac64_val carry x k
    have hih := ih (mac64 carry x k).2
    simp only [mulScalarLimbs64, limbs64Val_cons, List.length_cons]
    rw [Nat.pow_succ' (m := 2 ^ 64), Nat.mul_left_comm _ (2 ^ 64), Nat.add_assoc, ← Nat.mul_add, hih,
        Nat.add_mul, Nat.mul_assoc]
    omega

/-- Exact value identity for `mulAddLimbs64` on equal-length limb lists. -/
theorem mulAddLimbs64_val {acc xs : List (BitVec 64)} (hlen : acc.length = xs.length)
    (k carry : BitVec 64) :
    limbs64Val (mulAddLimbs64 acc xs k carry).1 +
        (mulAddLimbs64 acc xs k carry).2.toNat * (2 ^ 64) ^ acc.length =
      limbs64Val acc + limbs64Val xs * k.toNat + carry.toNat := by
  induction acc generalizing xs carry with
  | nil => cases xs with | nil => simp [mulAddLimbs64] | cons _ _ => simp at hlen
  | cons a acc ih =>
    cases xs with
    | nil => simp at hlen
    | cons x xs =>
      have hmac := macCarry64_val a x k carry
      have hih := ih (Nat.succ.inj hlen) (macCarry64 a x k carry).2
      simp only [mulAddLimbs64, limbs64Val_cons, List.length_cons]
      rw [Nat.pow_succ' (m := 2 ^ 64), Nat.mul_left_comm _ (2 ^ 64), Nat.add_assoc, ← Nat.mul_add, hih,
          Nat.add_mul, Nat.mul_assoc]
      omega

/-! ## 6. Arbitrary-Length LE/BE Byte-List Codecs -/

/-- Interpret an arbitrary-length little-endian byte list as a `Nat`. -/
@[expose] def natOfBytesLE (bs : List (BitVec 8)) : Nat :=
  limbsVal 256 (bs.map BitVec.toNat)

/-- Interpret an arbitrary-length big-endian byte list as a `Nat`. -/
@[expose] def natOfBytesBE (bs : List (BitVec 8)) : Nat :=
  natOfBytesLE bs.reverse

/-- Encode a `Nat` into a `len`-byte little-endian byte list (mod `256^len`). -/
@[expose] def bytesLEOfNat : Nat → Nat → List (BitVec 8)
  | 0, _ => []
  | len + 1, n => BitVec.ofNat 8 n :: bytesLEOfNat len (n / 256)

/-- Encode a `Nat` into a `len`-byte big-endian byte list (mod `256^len`). -/
@[expose] def bytesBEOfNat (len n : Nat) : List (BitVec 8) :=
  (bytesLEOfNat len n).reverse

@[simp] theorem natOfBytesLE_nil : natOfBytesLE [] = 0 := rfl

@[simp] theorem natOfBytesLE_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    natOfBytesLE (b :: bs) = b.toNat + 256 * natOfBytesLE bs := rfl

@[simp] theorem bytesLEOfNat_length (len n : Nat) : (bytesLEOfNat len n).length = len := by
  induction len generalizing n with
  | zero => rfl
  | succ len ih => simp [bytesLEOfNat, ih]

@[simp] theorem bytesBEOfNat_length (len n : Nat) : (bytesBEOfNat len n).length = len := by
  simp [bytesBEOfNat]

/-- Strict upper bound for `natOfBytesLE`. -/
theorem natOfBytesLE_lt (bs : List (BitVec 8)) : natOfBytesLE bs < 256 ^ bs.length := by
  unfold natOfBytesLE
  simpa using limbsVal_lt (B := 256) (bs.map BitVec.toNat) (by
    intro y hy; rcases List.mem_map.mp hy with ⟨v, _, rfl⟩; exact v.isLt)

/-- Strict upper bound for `natOfBytesBE`. -/
theorem natOfBytesBE_lt (bs : List (BitVec 8)) : natOfBytesBE bs < 256 ^ bs.length := by
  simpa [natOfBytesBE] using natOfBytesLE_lt bs.reverse

/-- Concatenation law for `natOfBytesLE`. -/
theorem natOfBytesLE_append (xs ys : List (BitVec 8)) :
    natOfBytesLE (xs ++ ys) = natOfBytesLE xs + 256 ^ xs.length * natOfBytesLE ys := by
  unfold natOfBytesLE; rw [List.map_append, limbsVal_append, List.length_map]

/-- Concatenation law for `natOfBytesBE`. -/
theorem natOfBytesBE_append (xs ys : List (BitVec 8)) :
    natOfBytesBE (xs ++ ys) = natOfBytesBE xs * 256 ^ ys.length + natOfBytesBE ys := by
  unfold natOfBytesBE
  rw [List.reverse_append, natOfBytesLE_append, List.length_reverse,
      Nat.mul_comm (256 ^ ys.length), Nat.add_comm]

/-- Roundtrip `natOfBytesLE (bytesLEOfNat len n) = n % 256 ^ len`. -/
theorem natOfBytesLE_bytesLEOfNat (len n : Nat) :
    natOfBytesLE (bytesLEOfNat len n) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [bytesLEOfNat, Nat.mod_one]
  | succ len ih =>
    simp only [bytesLEOfNat, natOfBytesLE_cons, ih, BitVec.toNat_ofNat]
    rw [Nat.pow_succ' (m := 256)]
    have hmod := add_mul_mod_mul (Nat.mod_lt n (by omega : 0 < 256))
      (Nat.pow_pos (by omega : 0 < 256) (n := len)) (v := n / 256)
    rw [Nat.mod_add_div] at hmod
    exact hmod.symm

/-- Roundtrip `natOfBytesBE (bytesBEOfNat len n) = n % 256 ^ len`. -/
theorem natOfBytesBE_bytesBEOfNat (len n : Nat) :
    natOfBytesBE (bytesBEOfNat len n) = n % 256 ^ len := by
  simp [natOfBytesBE, bytesBEOfNat, natOfBytesLE_bytesLEOfNat]

/-- Exact byte-list inverse for `natOfBytesLE`. -/
theorem bytesLEOfNat_natOfBytesLE (bs : List (BitVec 8)) :
    bytesLEOfNat bs.length (natOfBytesLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, natOfBytesLE_cons, bytesLEOfNat]
    have hb := b.isLt
    have hhd : BitVec.ofNat 8 (b.toNat + 256 * natOfBytesLE bs) = b := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat]
      change (b.toNat + 256 * natOfBytesLE bs) % 256 = b.toNat
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    have htl : (b.toNat + 256 * natOfBytesLE bs) / 256 = natOfBytesLE bs := by
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add]
    rw [hhd, htl, ih]

/-- Exact byte-list inverse for `natOfBytesBE`. -/
theorem bytesBEOfNat_natOfBytesBE (bs : List (BitVec 8)) :
    bytesBEOfNat bs.length (natOfBytesBE bs) = bs := by
  unfold bytesBEOfNat natOfBytesBE
  have hlen : bs.length = bs.reverse.length := List.length_reverse.symm
  rw [hlen, bytesLEOfNat_natOfBytesLE, List.reverse_reverse]

private theorem toNat_extractLsb'_8 (x : BitVec 64) (s : Nat) :
    (x.extractLsb' s 8).toNat = (x.toNat / 2 ^ s) % 256 := by
  unfold BitVec.extractLsb'
  rw [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-- Bridge from 8-byte `Arm64.leBytes64` to `natOfBytesLE`. -/
theorem natOfBytesLE_leBytes64 (x : BitVec 64) :
    natOfBytesLE (Arm64.leBytes64 x) = x.toNat := by
  have hx := x.isLt
  simp only [natOfBytesLE, Arm64.leBytes64, limbsVal, List.map, toNat_extractLsb'_8]
  omega

/-- Bridge from concatenated 64-bit little-endian limbs (`xs.flatMap Arm64.leBytes64`) to
`limbs64Val xs`. -/
theorem natOfBytesLE_flatMap_leBytes64 (xs : List (BitVec 64)) :
    natOfBytesLE (xs.flatMap Arm64.leBytes64) = limbs64Val xs := by
  have h256 : 256 ^ 8 = 2 ^ 64 := by
    change (2 ^ 8) ^ 8 = 2 ^ 64; rw [← Nat.pow_mul]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, natOfBytesLE_append, natOfBytesLE_leBytes64, ih]
    change x.toNat + 256 ^ 8 * limbs64Val xs = x.toNat + 2 ^ 64 * limbs64Val xs
    rw [h256]

/-! ## 7. Generic Radix-`2^r` Carry Propagation -/

/-- Single radix-`2^r` carry propagation step returning `(limb', carryOut)`. -/
@[expose] def carryStepRadix (r : Nat) (x carry : Nat) : Nat × Nat :=
  ((x + carry) % 2 ^ r, (x + carry) / 2 ^ r)

/-- Multi-limb radix-`2^r` carry propagation chain returning `(normalizedLimbs, carryOut)`. -/
@[expose] def carryChainRadix (r : Nat) (xs : List Nat) (carry : Nat := 0) : List Nat × Nat :=
  match xs with
  | [] => ([], carry)
  | x :: xs =>
    let (lo, c1) := carryStepRadix r x carry
    let (rest, cout) := carryChainRadix r xs c1
    (lo :: rest, cout)

@[simp] theorem carryChainRadix_length (r : Nat) (xs : List Nat) (carry : Nat) :
    (carryChainRadix r xs carry).1.length = xs.length := by
  induction xs generalizing carry with
  | nil => rfl
  | cons x xs ih => simp [carryChainRadix, ih]

/-- Value conservation for radix-`2^r` carry propagation (keeps `2^r` abstract). -/
theorem carryChainRadix_val (r : Nat) (xs : List Nat) (carry : Nat) :
    limbsVal (2 ^ r) (carryChainRadix r xs carry).1 +
        (carryChainRadix r xs carry).2 * (2 ^ r) ^ xs.length =
      limbsVal (2 ^ r) xs + carry := by
  induction xs generalizing carry with
  | nil => simp [carryChainRadix]
  | cons x xs ih =>
    simp only [carryChainRadix, carryStepRadix, limbsVal_cons, List.length_cons]
    rw [Nat.pow_succ' (m := 2 ^ r), Nat.mul_left_comm _ (2 ^ r), Nat.add_assoc, ← Nat.mul_add,
        ih ((x + carry) / 2 ^ r), Nat.mul_add, ← Nat.add_assoc,
        Nat.add_right_comm _ (2 ^ r * limbsVal (2 ^ r) xs), Nat.mod_add_div]
    omega

/-- Every output limb of `carryChainRadix r` is strictly less than `2^r`. -/
theorem carryChainRadix_lt (r : Nat) (xs : List Nat) (carry : Nat) :
    ∀ y ∈ (carryChainRadix r xs carry).1, y < 2 ^ r := by
  induction xs generalizing carry with
  | nil => intro y hy; simp [carryChainRadix] at hy
  | cons x xs ih =>
    intro y hy
    simp only [carryChainRadix, carryStepRadix, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact Nat.mod_lt _ (Nat.two_pow_pos r)
    · exact ih _ y hy

end AtomSep.Pure
