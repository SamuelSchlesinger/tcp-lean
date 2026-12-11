/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Pure.Model
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecHelpersPure

/-!
# Layout-Parametric `RawVec<T>` & `Vec<T>` Spatial Ownership (`VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn`)

Reusable separation-logic ownership predicates and framing combinators for heap-backed Rust
`RawVec<T>` and `Vec<T>` values across arbitrary element layouts `(elemAlign, elemSize)` and
arbitrary allocator block tokens `block : BitVec 64 → Nat → SepProp`:
1. `RawVecLayout` and `RustVecFieldOffsets` (default `(cap=0, ptr=8, len=16)` or custom field
   offsets);
2. Byte-level heap ownership `RustVecBufOwn`, 16-byte `RustRawVecAt` (`(cap, ptr)`), and 24-byte
   `RustVecAtPtr` / `RustVecAt` / `RustVecAtLayout` (`(cap, ptr, len)`), plus `u8` specializations
   (`RustVecU8BufOwn`, `RustVecU8AtPtr`, `RustVecU8At`, `RustVecU8ExactAt`, `RustOptVecU8At`);
3. Borrow, spare-capacity carving, split, push, extend, clear, truncate, reclaim, and header-split
   framing lemmas (`borrow_bytes`, `borrow_spare`, `borrow_slice_mut`, `split_spare`,
   `extend_bytes`, `push_u8`, `clear`, `truncate`, `reclaim_uninit`, `split_rawVec`, `of_rawVec`);
4. Typed element arrays `RustElemArrayOwn` & `RustTypedVecBufOwn` / `RustTypedRawVecAt` /
   `RustTypedVecAt` with generic flat-byte materialization and restoration lemmas for `realloc`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep

/-! ## 1. Element & Struct Layout Descriptors -/

/-- Non-ZST element layout `(elemAlign, elemSize)` for a Rust `RawVec<T>` / `Vec<T>`. -/
structure RawVecLayout where
  elemAlign : Nat
  elemSize  : Nat
  deriving DecidableEq, Repr

/-- Standard 1-byte element layout `(1, 1)` for `Vec<u8>`. -/
@[expose] def RawVecLayout.u8 : RawVecLayout := ⟨1, 1⟩

/-- Valid fast-path non-ZST element layout (`1 ≤ elemSize`, power-of-two `elemAlign ≤ 16`,
    `elemAlign ≤ elemSize`, `elemAlign ∣ elemSize`). -/
@[expose] def RawVecLayout.Valid (L : RawVecLayout) : Prop :=
  1 ≤ L.elemSize ∧
  Pure.IsPow2Align16 L.elemAlign ∧
  L.elemAlign ≤ L.elemSize ∧
  L.elemSize % L.elemAlign = 0

theorem RawVecLayout.u8_valid : RawVecLayout.u8.Valid :=
  ⟨by decide, Or.inl rfl, by decide, by decide⟩

/-- Parameterized field offsets for a 24-byte in-memory `Vec<T>` struct holding `(cap, ptr, len)`. -/
structure RustVecFieldOffsets where
  capOff : Nat
  ptrOff : Nat
  lenOff : Nat
  deriving DecidableEq, Repr

/-- Standard Rust `Vec<T>` AArch64 layout `[cap : u64, ptr : u64, len : u64]` (`0, 8, 16`). -/
@[expose] def RustVecFieldOffsets.standard : RustVecFieldOffsets := ⟨0, 8, 16⟩

/-! ## 2. Byte-Level `RustVecBufOwn`, `RustRawVecAt`, and `RustVecAt` -/

/-- Layout-parametric heap-buffer ownership for a `RawVec<T>` / `Vec<T>` with element size
    `elemSize`, capacity `cap` (in elements), buffer pointer `ptr`, initialized byte prefix `bs`
    (`bs.length ≤ elemSize * cap`), and allocator token `block : BitVec 64 → Nat → SepProp`:
    - `cap = 0`: `bs = []`, `ptr ≠ 0#64`, `ptr.toNat < 2 ^ 63` (zero heap allocation);
    - `0 < cap`: 16-byte aligned `ptr` with `ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT`,
      initialized prefix `ptsTo ptr .full bs`, uninitialized spare capacity
      `ptsToUninit (ptr + bs.length) (elemSize * cap - bs.length)`, and `block ptr (elemSize * cap)`. -/
@[expose] def RustVecBufOwn (block : BitVec 64 → Nat → SepProp) (elemSize cap : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜bs.length ≤ elemSize * cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
    (0 < cap → ptr.toNat % 16 = 0 ∧
      ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + elemSize * cap ≤ 2 ^ 64)⌝ ∗
  if 0 < cap then
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
    block ptr (elemSize * cap)
  else
    ⌜bs = []⌝

/-- In-memory 16-byte `RawVec<T>` struct `[cap : u64, ptr : u64]` at `selfPtr`, paired with
    `RustVecBufOwn`. -/
@[expose] def RustRawVecAt (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (selfPtr + 8#64) .full ptr ∗
  RustVecBufOwn block elemSize cap ptr bs maxReq

/-- In-memory 24-byte `Vec<T>` struct `[cap : u64, ptr : u64, len : u64]` at `vecPtr` with
    explicit `(cap, ptr)` and initialized byte prefix `bs` (`bs.length = elemSize * len`). -/
@[expose] def RustVecAtPtr (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
    bs.length = elemSize * len⌝ ∗
  ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (vecPtr + 8#64) .full ptr ∗
  ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
  RustVecBufOwn block elemSize cap ptr bs maxReq

/-- Existential-`(cap, ptr)` 24-byte `Vec<T>` at `vecPtr` (`[cap, ptr, len]`). -/
@[expose] def RustVecAt (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (vecPtr : BitVec 64) (len : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64),
    RustVecAtPtr block elemSize vecPtr cap ptr len bs maxReq

/-- Parameterized-layout 24-byte `Vec<T>` at `vecPtr` for non-standard field permutations
    `ofs : RustVecFieldOffsets`. -/
@[expose] def RustVecAtLayout (ofs : RustVecFieldOffsets)
    (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
    bs.length = elemSize * len⌝ ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.capOff) .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.ptrOff) .full ptr ∗
  ptsToU64 (vecPtr + BitVec.ofNat 64 ofs.lenOff) .full (BitVec.ofNat 64 len) ∗
  RustVecBufOwn block elemSize cap ptr bs maxReq

/-- `Vec<u8>` buffer ownership (`elemSize = 1`). -/
abbrev RustVecU8BufOwn (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  RustVecBufOwn block 1 cap ptr bs maxReq

/-- In-memory `Vec<u8>` at `vecPtr` with exposed `(cap, ptr)`. -/
abbrev RustVecU8AtPtr (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  RustVecAtPtr block 1 vecPtr cap ptr bs.length bs maxReq

/-- In-memory `Vec<u8>` at `vecPtr` with existential `(cap, ptr)`. -/
abbrev RustVecU8At (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  RustVecAt block 1 vecPtr bs.length bs maxReq

/-- Exact-capacity `Vec<u8>` (`cap = bs.length`) at `vecPtr`. -/
@[expose] def RustVecU8ExactAt (block : BitVec 64 → Nat → SepProp) (vecPtr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ ptr : BitVec 64,
    RustVecU8AtPtr block vecPtr bs.length ptr bs maxReq

/-- Niche-encoded `Option<Vec<u8>>` (`cap == usize::MAX` for `None`) at `optPtr`. -/
@[expose] def RustOptVecU8At (block : BitVec 64 → Nat → SepProp) (optPtr : BitVec 64)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : Option (List (BitVec 8)) → SepProp
  | none =>
    ⌜optPtr ≠ 0#64 ∧ optPtr.toNat % 8 = 0 ∧ optPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 optPtr .full 0xffff_ffff_ffff_ffff#64 ∗
    ptsToUninit (optPtr + 8#64) 16
  | some bs => RustVecU8At block optPtr bs maxReq

theorem RustVecAtLayout.standard_eq (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (vecPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (len : Nat) (bs : List (BitVec 8))
    (maxReq : Nat) :
    RustVecAtLayout .standard block elemSize vecPtr cap ptr len bs maxReq =
      RustVecAtPtr block elemSize vecPtr cap ptr len bs maxReq := by
  unfold RustVecAtLayout RustVecAtPtr RustVecFieldOffsets.standard
  simp only [BitVec.add_zero]

theorem RustVecU8ExactAt.to_vecAt {block : BitVec 64 → Nat → SepProp} {vecPtr : BitVec 64}
    {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecU8ExactAt block vecPtr bs maxReq ⊢ RustVecU8At block vecPtr bs maxReq := by
  unfold RustVecU8ExactAt RustVecU8At RustVecAt
  refine sepExists_elim fun ptr => ?_
  refine Entails.trans ?_
    (sepExists_intro (fun cap => ∃ₛ p, RustVecAtPtr block 1 vecPtr cap p bs.length bs maxReq) bs.length)
  exact sepExists_intro (fun p => RustVecAtPtr block 1 vecPtr bs.length p bs.length bs maxReq) ptr

/-! ## 3. `RustVecBufOwn` Reductions, Framing, Borrow, Push, & Reclaim Lemmas -/

@[simp] theorem RustVecBufOwn.zero_eq (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (ptr : BitVec 64) (bs : List (BitVec 8)) (maxReq : Nat) :
    RustVecBufOwn block elemSize 0 ptr bs maxReq =
      (⌜bs.length ≤ 0 ∧ 0 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < 0 → ptr.toNat % 16 = 0 ∧ ptr.toNat + 0 ≤ USER_VA_LIMIT ∧ ptr.toNat + 0 ≤ 2 ^ 64)⌝ ∗
       ⌜bs = []⌝) := by
  unfold RustVecBufOwn
  simp only [Nat.mul_zero, Nat.lt_irrefl, ↓reduceIte]

theorem RustVecBufOwn.pos_eq {block : BitVec 64 → Nat → SepProp} {elemSize cap : Nat}
    (hpos : 0 < cap) (ptr : BitVec 64) (bs : List (BitVec 8)) {maxReq : Nat} :
    RustVecBufOwn block elemSize cap ptr bs maxReq =
      (⌜bs.length ≤ elemSize * cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧
          ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + elemSize * cap ≤ 2 ^ 64)⌝ ∗
       ptsTo ptr .full bs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
       block ptr (elemSize * cap)) := by
  unfold RustVecBufOwn
  simp only [hpos, ↓reduceIte]

/-- Empty dangling `Vec::new()` buffer (`cap = 0`, `ptr = elemAlign`, `bs = []`) for any
    `1 ≤ align < 2 ^ 63`. -/
theorem RustVecBufOwn.new_dangling (block : BitVec 64 → Nat → SepProp) (elemSize : Nat)
    (ptr : BitVec 64 := 1#64) (hptr_nz : ptr ≠ 0#64 := by decide)
    (hptr_lt : ptr.toNat < 2 ^ 63 := by decide)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    emp ⊢ RustVecBufOwn block elemSize 0 ptr [] maxReq := by
  rw [RustVecBufOwn.zero_eq]
  refine pure_sepConj_intro_left ?_ ?_
  · exact ⟨Nat.le_refl 0, Nat.zero_le maxReq, hptr_nz, hptr_lt, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · exact pure_intro rfl

/-- Construct `RustVecBufOwn` for a freshly allocated buffer (`0 < cap`, `bs = []`). -/
theorem RustVecBufOwn.of_alloc (block : BitVec 64 → Nat → SepProp) {elemSize cap : Nat}
    {ptr : BitVec 64} {maxReq : Nat}
    (hcap : 0 < cap) (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (hreq : elemSize * cap ≤ maxReq) (hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT) :
    (ptsToUninit ptr (elemSize * cap) ∗ block ptr (elemSize * cap)) ⊢
      RustVecBufOwn block elemSize cap ptr [] maxReq := by
  rw [RustVecBufOwn.pos_eq hcap]
  have hlt63 : ptr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hbnd64 : ptr.toNat + elemSize * cap ≤ 2 ^ 64 :=
    Nat.le_trans hva (by decide)
  refine pure_sepConj_intro_left ⟨Nat.zero_le _, hreq, hne, hlt63, fun _ => ⟨hal, hva, hbnd64⟩⟩ ?_
  simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
  exact Entails.rfl

theorem RustVecBufOwn.mono_block {b1 b2 : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hb : ∀ p n, b1 p n ⊢ b2 p n) :
    RustVecBufOwn b1 elemSize cap ptr bs maxReq ⊢ RustVecBufOwn b2 elemSize cap ptr bs maxReq := by
  unfold RustVecBufOwn
  by_cases hpos : 0 < cap
  · simp only [hpos, ↓reduceIte]
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hb ptr (elemSize * cap))))
  · simp only [hpos, ↓reduceIte]
    exact Entails.rfl

theorem RustVecBufOwn.mono_maxReq {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {m1 m2 : Nat}
    (hm : m1 ≤ m2) :
    RustVecBufOwn block elemSize cap ptr bs m1 ⊢ RustVecBufOwn block elemSize cap ptr bs m2 := by
  unfold RustVecBufOwn
  refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hpos⟩ => ?_
  exact pure_sepConj_intro_left ⟨hlen, Nat.le_trans hreq hm, hne, hlt, hpos⟩ Entails.rfl

theorem RustVecBufOwn.pure_facts {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      ⌜bs.length ≤ elemSize * cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        0 < ptr.toNat ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧
          ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + elemSize * cap ≤ 2 ^ 64)⌝ := by
  unfold RustVecBufOwn
  refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hpos⟩ => ?_
  exact pure_intro ⟨hlen, hreq, hne, AtomSep.ABI.Rust.ptr_pos_of_ne_zero hne, hlt, hpos⟩

/-- Bridge `RustVecU8BufOwn` (`elemSize = 1`) into `AtomSep.ABI.Rust.RustVecBufOwn`. -/
theorem RustVecBufOwn.toAtomSep {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecU8BufOwn block cap ptr bs maxReq ⊢ AtomSep.ABI.Rust.RustVecBufOwn block cap ptr bs := by
  unfold RustVecU8BufOwn RustVecBufOwn AtomSep.ABI.Rust.RustVecBufOwn
  refine pure_sepConj_elim_left fun ⟨hlen, _, hne, hlt, hpos⟩ => ?_
  by_cases hc0 : cap = 0
  · subst hc0
    simp only [Nat.lt_irrefl, ↓reduceIte]
    refine pure_elim fun hbs => ?_
    exact pure_intro ⟨hbs, hne, hlt⟩
  · have hpos' : 0 < cap := Nat.pos_of_ne_zero hc0
    obtain ⟨_, hva, _⟩ := hpos hpos'
    simp only [hc0, hpos', ↓reduceIte, Nat.one_mul] at hlen hva ⊢
    have hcap63 : cap < 2 ^ 63 := AtomSep.ABI.Rust.len_of_user_va_lt_two_pow_63 hva
    exact pure_sepConj_intro_left
      ⟨hlen, AtomSep.ABI.Rust.ptr_pos_of_ne_zero hne, hva, hlt, hcap63⟩ Entails.rfl

/-- Reclaim a live `RustVecBufOwn` (`0 < cap`) back into `ptsToUninit ptr (elemSize * cap) ∗
    block ptr (elemSize * cap)` via basic update `|==>` prior to `__rust_dealloc` / `free`. -/
theorem RustVecBufOwn.reclaim_uninit {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hcap : 0 < cap) :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      |==> (⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ elemSize * cap ≤ maxReq ∧
          ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + elemSize * cap ≤ 2 ^ 64⌝ ∗
        ptsToUninit ptr (elemSize * cap) ∗ block ptr (elemSize * cap)) := by
  rw [RustVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, _, hpos⟩ => ?_
  obtain ⟨hal, hva, hbnd64⟩ := hpos hcap
  have hsum : bs.length + (elemSize * cap - bs.length) = elemSize * cap := by omega
  have hle64 : bs.length + (elemSize * cap - bs.length) ≤ 2 ^ 64 := by omega
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  refine bupd_mono ?_
  refine pure_sepConj_intro_left ⟨hne, hal, hreq, hva, hbnd64⟩ ?_
  rw [← sepConj_assoc, ← ptsToUninit_add hle64, hsum]
  exact Entails.rfl

/-- Clear a `RustVecBufOwn` back to `bs = []` without deallocating its backing storage. -/
theorem RustVecBufOwn.clear {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      |==> RustVecBufOwn block elemSize cap ptr [] maxReq := by
  by_cases hpos : 0 < cap
  · rw [RustVecBufOwn.pos_eq hpos, RustVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
    obtain ⟨hal, hva, hbnd64⟩ := hok hpos
    have hsum : bs.length + (elemSize * cap - bs.length) = elemSize * cap := by omega
    have hle64 : bs.length + (elemSize * cap - bs.length) ≤ 2 ^ 64 := by omega
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    refine pure_sepConj_intro_left ⟨Nat.zero_le _, hreq, hne, hlt, hok⟩ ?_
    simp only [List.length_nil, Nat.sub_zero, ptsTo_nil, emp_sepConj, BitVec.add_zero]
    rw [← sepConj_assoc, ← ptsToUninit_add hle64, hsum]
    exact Entails.rfl
  · obtain rfl : cap = 0 := by omega
    rw [RustVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun hp => pure_elim fun hbs => ?_
    subst hbs
    rw [RustVecBufOwn.zero_eq]
    exact Entails.trans (pure_sepConj_intro_left hp (pure_intro rfl)) (bupd_intro _)

/-- Truncate a `RustVecBufOwn` to its `k`-byte prefix `bs.take k` (`k ≤ bs.length`). -/
theorem RustVecBufOwn.truncate {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (k : Nat) (hk : k ≤ bs.length) :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      |==> RustVecBufOwn block elemSize cap ptr (bs.take k) maxReq := by
  by_cases hpos : 0 < cap
  · rw [RustVecBufOwn.pos_eq hpos, RustVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
    obtain ⟨hal, hva, hbnd64⟩ := hok hpos
    have htake_len : (bs.take k).length = k := List.length_take_of_le hk
    have hdrop_len : (bs.drop k).length = bs.length - k := List.length_drop
    have hsplit_le : (bs.take k).length + (bs.drop k).length ≤ 2 ^ 64 := by omega
    have hmerge_le : (bs.drop k).length + (elemSize * cap - bs.length) ≤ 2 ^ 64 := by omega
    have hmerge_sum : (bs.drop k).length + (elemSize * cap - bs.length) =
        elemSize * cap - (bs.take k).length := by omega
    have haddr_eq : (ptr + BitVec.ofNat 64 k) + BitVec.ofNat 64 (bs.length - k) =
        ptr + BitVec.ofNat 64 bs.length := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le hk]
    have hbytes_eq : bs = bs.take k ++ bs.drop k := (List.take_append_drop k bs).symm
    have hpts_split : ptsTo ptr .full bs =
        (ptsTo ptr .full (bs.take k) ∗
          ptsTo (ptr + BitVec.ofNat 64 (bs.take k).length) .full (bs.drop k)) := by
      conv => lhs; rw [hbytes_eq]
      exact ptsTo_append hsplit_le
    rw [hpts_split]
    refine Entails.trans
      (by sep_perm :
        (ptsTo ptr .full (bs.take k) ∗ ptsTo (ptr + BitVec.ofNat 64 (bs.take k).length) .full (bs.drop k)) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
          block ptr (elemSize * cap) ⊢
        ptsTo (ptr + BitVec.ofNat 64 (bs.take k).length) .full (bs.drop k) ∗
          (ptsTo ptr .full (bs.take k) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
            block ptr (elemSize * cap))) ?_
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ (bs.drop k))) ?_
    refine Entails.trans (bupd_frame_r _ _) ?_
    refine bupd_mono ?_
    refine pure_sepConj_intro_left ⟨by omega, hreq, hne, hlt, hok⟩ ?_
    refine Entails.trans
      (by sep_perm :
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.take k).length) (bs.drop k).length ∗
          (ptsTo ptr .full (bs.take k) ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
            block ptr (elemSize * cap)) ⊢
        ptsTo ptr .full (bs.take k) ∗
          (ptsToUninit (ptr + BitVec.ofNat 64 (bs.take k).length) (bs.drop k).length ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length)) ∗
          block ptr (elemSize * cap)) ?_
    rw [hdrop_len] at hmerge_le
    rw [htake_len, hdrop_len] at hmerge_sum ⊢
    rw [← haddr_eq, ← ptsToUninit_add hmerge_le, hmerge_sum]
    exact Entails.rfl
  · obtain rfl : cap = 0 := by omega
    rw [RustVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun hp => pure_elim fun hbs => ?_
    subst hbs
    simp only [List.take_nil]
    rw [RustVecBufOwn.zero_eq]
    exact Entails.trans (pure_sepConj_intro_left hp (pure_intro rfl)) (bupd_intro _)

/-- Borrow the initialized byte slice `ptsTo ptr .full bs` from `RustVecBufOwn` with a magic wand
    restoring `RustVecBufOwn` for any same-length replacement `bs'`. -/
theorem RustVecBufOwn.borrow_bytes {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      (ptsTo ptr .full bs ∗
        ∀ₛ bs', (⌜bs'.length = bs.length⌝ ∗ ptsTo ptr .full bs') -∗
          RustVecBufOwn block elemSize cap ptr bs' maxReq) := by
  by_cases hpos : 0 < cap
  · rw [RustVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
    refine sepConj_mono_right _ ?_
    refine sepForall_intro fun bs' => sepImp_intro ?_
    refine Entails.trans
      (by sep_perm :
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
          block ptr (elemSize * cap)) ∗
        (⌜bs'.length = bs.length⌝ ∗ ptsTo ptr .full bs') ⊢
        ⌜bs'.length = bs.length⌝ ∗
          (ptsTo ptr .full bs' ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
            block ptr (elemSize * cap))) ?_
    refine pure_sepConj_elim_left fun hlen' => ?_
    rw [RustVecBufOwn.pos_eq hpos, ← hlen']
    exact pure_sepConj_intro_left ⟨by omega, hreq, hne, hlt, hok⟩ Entails.rfl
  · obtain rfl : cap = 0 := by omega
    rw [RustVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun hp => pure_elim fun hbs => ?_
    subst hbs
    rw [ptsTo_nil, emp_sepConj]
    refine sepForall_intro fun bs' => sepImp_intro ?_
    rw [emp_sepConj]
    refine pure_sepConj_elim_left fun hlen' => ?_
    have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero hlen'
    subst hbs'
    rw [ptsTo_nil, RustVecBufOwn.zero_eq]
    exact pure_sepConj_intro_left hp (pure_intro rfl)

/-- Borrow `&mut [u8]` (`AtomSep.ABI.Rust.RustSliceOwn .full`) from `RustVecBufOwn` with a magic
    wand restoring `RustVecBufOwn` after in-place byte mutation. -/
theorem RustVecBufOwn.borrow_slice_mut {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hva0 : cap = 0 → ptr.toNat ≤ USER_VA_LIMIT) :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      (AtomSep.ABI.Rust.RustSliceOwn .full ptr (BitVec.ofNat 64 bs.length) bs ∗
        ∀ₛ bs',
          (⌜bs'.length = bs.length⌝ ∗
            AtomSep.ABI.Rust.RustSliceOwn .full ptr (BitVec.ofNat 64 bs.length) bs') -∗
          RustVecBufOwn block elemSize cap ptr bs' maxReq) := by
  by_cases hpos : 0 < cap
  · rw [RustVecBufOwn.pos_eq hpos]
    refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
    obtain ⟨hal, hva, hbnd64⟩ := hok hpos
    have hlim64 : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hlen_lt64 : bs.length < 2 ^ 64 := by omega
    have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_lt64]
    refine sepConj_mono
      (pure_sepConj_intro_left ⟨hne, by omega, hlen_toNat.symm⟩ Entails.rfl) ?_
    refine sepForall_intro fun bs' => sepImp_intro ?_
    unfold AtomSep.ABI.Rust.RustSliceOwn
    refine Entails.trans
      (by sep_perm :
        (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
          block ptr (elemSize * cap)) ∗
        (⌜bs'.length = bs.length⌝ ∗
          ⌜ptr ≠ 0#64 ∧ ptr.toNat + bs'.length ≤ USER_VA_LIMIT ∧
            bs'.length = (BitVec.ofNat 64 bs.length).toNat⌝ ∗
          ptsTo ptr .full bs') ⊢
        ⌜bs'.length = bs.length⌝ ∗
          (⌜ptr ≠ 0#64 ∧ ptr.toNat + bs'.length ≤ USER_VA_LIMIT ∧
            bs'.length = (BitVec.ofNat 64 bs.length).toNat⌝ ∗
           (ptsTo ptr .full bs' ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (elemSize * cap - bs.length) ∗
            block ptr (elemSize * cap)))) ?_
    refine pure_sepConj_elim_left fun hlen' => pure_sepConj_elim_left fun _ => ?_
    rw [RustVecBufOwn.pos_eq hpos, ← hlen']
    exact pure_sepConj_intro_left ⟨by omega, hreq, hne, hlt, hok⟩ Entails.rfl
  · obtain rfl : cap = 0 := by omega
    rw [RustVecBufOwn.zero_eq]
    refine pure_sepConj_elim_left fun hp => pure_elim fun hbs => ?_
    subst hbs
    have hva : ptr.toNat ≤ USER_VA_LIMIT := hva0 rfl
    have hne : ptr ≠ 0#64 := hp.2.2.1
    refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
    refine sepConj_mono (AtomSep.ABI.Rust.RustSliceOwn.empty_intro .full hne hva) ?_
    refine sepForall_intro fun bs' => sepImp_intro ?_
    rw [emp_sepConj]
    refine pure_sepConj_elim_left fun hlen' => ?_
    have hbs' : bs' = [] := List.eq_nil_of_length_eq_zero hlen'
    subst hbs'
    unfold AtomSep.ABI.Rust.RustSliceOwn
    refine pure_sepConj_elim_left fun _ => ?_
    rw [ptsTo_nil, RustVecBufOwn.zero_eq]
    exact pure_sepConj_intro_left hp (pure_intro rfl)

/-- Split `n` bytes off the front of the uninitialized spare capacity of `RustVecBufOwn`
    (`0 < cap`, `n ≤ elemSize * cap - bs.length`). -/
theorem RustVecBufOwn.split_spare {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hcap : 0 < cap) (n : Nat) (hn : bs.length + n ≤ elemSize * cap) :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      (⌜bs.length + n ≤ elemSize * cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧
        ptr.toNat < 2 ^ 63 ∧ ptr.toNat % 16 = 0 ∧
        ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧ ptr.toNat + elemSize * cap ≤ 2 ^ 64⌝ ∗
       ptsTo ptr .full bs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 bs.length) n ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + n)) (elemSize * cap - (bs.length + n)) ∗
       block ptr (elemSize * cap)) := by
  rw [RustVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun ⟨hlen, hreq, hne, hlt, hok⟩ => ?_
  obtain ⟨hal, hva, hbnd64⟩ := hok hcap
  have hsum : n + (elemSize * cap - (bs.length + n)) = elemSize * cap - bs.length := by omega
  have hle64 : n + (elemSize * cap - (bs.length + n)) ≤ 2 ^ 64 := by omega
  have haddr : (ptr + BitVec.ofNat 64 bs.length) + BitVec.ofNat 64 n =
      ptr + BitVec.ofNat 64 (bs.length + n) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  refine pure_sepConj_intro_left ⟨hn, hreq, hne, hlt, hal, hva, hbnd64⟩ ?_
  rw [← hsum, ptsToUninit_add hle64, haddr]
  sep_perm

/-- Borrow `n` spare bytes `ptsToUninit (ptr + bs.length) n` from `RustVecBufOwn` with a magic
    wand that appends any initialized `extra : List (BitVec 8)` (`extra.length = n`) to produce
    `RustVecBufOwn block elemSize cap ptr (bs ++ extra) maxReq`. -/
theorem RustVecBufOwn.borrow_spare {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat}
    (hcap : 0 < cap) (n : Nat) (hn : bs.length + n ≤ elemSize * cap) :
    RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      (ptsToUninit (ptr + BitVec.ofNat 64 bs.length) n ∗
        ∀ₛ extra, (⌜extra.length = n⌝ ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra) -∗
          RustVecBufOwn block elemSize cap ptr (bs ++ extra) maxReq) := by
  refine Entails.trans (RustVecBufOwn.split_spare hcap n hn) ?_
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, hlt, hal, hva, hbnd64⟩ => ?_
  refine Entails.trans
    (by sep_perm :
      ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 bs.length) n ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + n)) (elemSize * cap - (bs.length + n)) ∗
        block ptr (elemSize * cap) ⊢
      ptsToUninit (ptr + BitVec.ofNat 64 bs.length) n ∗
        (ptsTo ptr .full bs ∗
          ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + n)) (elemSize * cap - (bs.length + n)) ∗
          block ptr (elemSize * cap))) ?_
  refine sepConj_mono_right _ (sepForall_intro fun extra => sepImp_intro ?_)
  refine Entails.trans
    (by sep_perm :
      (ptsTo ptr .full bs ∗
        ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + n)) (elemSize * cap - (bs.length + n)) ∗
        block ptr (elemSize * cap)) ∗
      (⌜extra.length = n⌝ ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra) ⊢
      ⌜extra.length = n⌝ ∗
        ((ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra) ∗
          ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + n)) (elemSize * cap - (bs.length + n)) ∗
          block ptr (elemSize * cap))) ?_
  refine pure_sepConj_elim_left fun hextra => ?_
  rw [RustVecBufOwn.pos_eq hcap]
  have happ_le : bs.length + extra.length ≤ 2 ^ 64 := by omega
  refine pure_sepConj_intro_left ⟨by simp [hextra]; omega, hreq, hne, hlt, fun _ => ⟨hal, hva, hbnd64⟩⟩ ?_
  rw [ptsTo_append happ_le, List.length_append, hextra]
  exact Entails.rfl

/-- Combine initialized prefix `bs` + newly written suffix `extra` + remaining spare bytes back
    into `RustVecBufOwn block elemSize cap ptr (bs ++ extra)`. -/
theorem RustVecBufOwn.extend_bytes {block : BitVec 64 → Nat → SepProp}
    {elemSize cap : Nat} {ptr : BitVec 64} {bs extra : List (BitVec 8)} {maxReq : Nat}
    (hcap : 0 < cap) (hlen : bs.length + extra.length ≤ elemSize * cap)
    (hreq : elemSize * cap ≤ maxReq) (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT) :
    (ptsTo ptr .full bs ∗
      ptsTo (ptr + BitVec.ofNat 64 bs.length) .full extra ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + extra.length))
        (elemSize * cap - (bs.length + extra.length)) ∗
      block ptr (elemSize * cap)) ⊢
      RustVecBufOwn block elemSize cap ptr (bs ++ extra) maxReq := by
  have hlt63 : ptr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hbnd64 : ptr.toNat + elemSize * cap ≤ 2 ^ 64 := Nat.le_trans hva (by decide)
  have happ_le : bs.length + extra.length ≤ 2 ^ 64 := by omega
  rw [RustVecBufOwn.pos_eq hcap]
  refine pure_sepConj_intro_left ⟨by simp; omega, hreq, hne, hlt63, fun _ => ⟨hal, hva, hbnd64⟩⟩ ?_
  rw [ptsTo_append happ_le, List.length_append]
  sep_perm

/-- Push a single byte `b` onto a `Vec<u8>` buffer (`elemSize = 1`, `bs.length < cap`). -/
theorem RustVecBufOwn.push_u8 {block : BitVec 64 → Nat → SepProp}
    {cap : Nat} {ptr : BitVec 64} {bs : List (BitVec 8)} {maxReq : Nat} (b : BitVec 8)
    (hcap : 0 < cap) (hlen : bs.length < cap) (hreq : cap ≤ maxReq)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0) (hva : ptr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo ptr .full bs ∗
      ptsToU8 (ptr + BitVec.ofNat 64 bs.length) .full b ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (bs.length + 1)) (cap - (bs.length + 1)) ∗
      block ptr cap) ⊢
      RustVecU8BufOwn block cap ptr (bs ++ [b]) maxReq := by
  simpa [RustVecU8BufOwn, ptsToU8, Nat.one_mul] using
    RustVecBufOwn.extend_bytes (block := block) (elemSize := 1) (cap := cap) (ptr := ptr)
      (bs := bs) (extra := [b]) (maxReq := maxReq) hcap (by simp; omega) (by simpa using hreq)
      hne hal (by simpa using hva)

/-! ## 4. Header Framing (`RustRawVecAt` ↔ `RustVecAtPtr`, Header Reclaim) -/

theorem rustRawVec_ptsToU64_pair_eq (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) =
      ptsTo addr .full (leBytes64 a ++ leBytes64 b) := by
  unfold ptsToU64
  rw [ptsTo_append (by simp)]
  simp only [AtomSep.Pure.leBytes64_length]

theorem ptsToU64_pair_reclaim_uninit (addr a b : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) ⊢ |==> ptsToUninit addr 16 := by
  rw [rustRawVec_ptsToU64_pair_eq]
  have hlen : (leBytes64 a ++ leBytes64 b).length = 16 := by simp
  simpa [hlen] using ptsTo_uninit_of_full addr (leBytes64 a ++ leBytes64 b)

theorem ptsToU64_triple_reclaim_uninit (addr a b c : BitVec 64) :
    (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗ ptsToU64 (addr + 16#64) .full c) ⊢
      |==> ptsToUninit addr 24 := by
  have h1 : ptsTo addr .full ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b ∗
        ptsToU64 (addr + 16#64) .full c) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp)]
    simp only [List.length_append, AtomSep.Pure.leBytes64_length]
    unfold ptsToU64
    rw [sepConj_assoc]
  rw [← h1]
  have hlen : ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c).length = 24 := by simp
  simpa [hlen] using ptsTo_uninit_of_full addr ((leBytes64 a ++ leBytes64 b) ++ leBytes64 c)

/-- Split `RustVecAtPtr` into its 16-byte `RustRawVecAt` prefix (`&mut vec.buf`) and `len` word
    at `vecPtr + 16#64` (standard call boundary for `RawVecInner::do_reserve_and_handle` and
    `RawVec<T>::grow_one`). -/
theorem RustVecAtPtr.split_rawVec {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    {maxReq : Nat} :
    RustVecAtPtr block elemSize vecPtr cap ptr len bs maxReq ⊢
      (⌜vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = elemSize * len⌝ ∗
       RustRawVecAt block elemSize vecPtr cap ptr bs maxReq ∗
       ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len)) := by
  unfold RustVecAtPtr RustRawVecAt
  refine pure_sepConj_elim_left fun ⟨hnz, hal, hbnd, hlen⟩ => ?_
  refine pure_sepConj_intro_left ⟨hbnd, hlen⟩ ?_
  refine Entails.trans
    (by sep_perm :
      ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len) ∗
        RustVecBufOwn block elemSize cap ptr bs maxReq ⊢
      (ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (vecPtr + 8#64) .full ptr ∗
        RustVecBufOwn block elemSize cap ptr bs maxReq) ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len)) ?_
  exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hnz, hal, by omega⟩ Entails.rfl)

/-- Reassemble `RustVecAtPtr` from `RustRawVecAt` and the `len` word at `vecPtr + 16#64`. -/
theorem RustVecAtPtr.of_rawVec {block : BitVec 64 → Nat → SepProp} {elemSize : Nat}
    {vecPtr : BitVec 64} {cap : Nat} {ptr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    {maxReq : Nat} (hbnd : vecPtr.toNat + 24 ≤ 2 ^ 64) (hlen : bs.length = elemSize * len) :
    (RustRawVecAt block elemSize vecPtr cap ptr bs maxReq ∗
      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 len)) ⊢
      RustVecAtPtr block elemSize vecPtr cap ptr len bs maxReq := by
  unfold RustRawVecAt RustVecAtPtr
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hnz, hal, _⟩ => ?_
  refine pure_sepConj_intro_left ⟨hnz, hal, hbnd, hlen⟩ ?_
  sep_perm

/-! ## 5. Typed Element Arrays (`RustElemArrayOwn`) & `RustTypedVecBufOwn` -/

/-- Strided spatial ownership over `xs : List α` with stride `elemSize` starting at `base`. -/
@[expose] def RustElemArrayOwn {α : Type} (elemSize : Nat)
    (elemOwn : BitVec 64 → α → SepProp) (base : BitVec 64) : List α → SepProp
  | [] => emp
  | x :: rest =>
    elemOwn base x ∗ RustElemArrayOwn elemSize elemOwn (base + BitVec.ofNat 64 elemSize) rest

theorem RustElemArrayOwn.append {α : Type} (elemSize : Nat)
    (elemOwn : BitVec 64 → α → SepProp) (base : BitVec 64) (xs ys : List α) :
    RustElemArrayOwn elemSize elemOwn base (xs ++ ys) =
      (RustElemArrayOwn elemSize elemOwn base xs ∗
        RustElemArrayOwn elemSize elemOwn (base + BitVec.ofNat 64 (elemSize * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, RustElemArrayOwn,
      emp_sepConj, BitVec.add_zero]
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, RustElemArrayOwn]
    rw [ih (base + BitVec.ofNat 64 elemSize), sepConj_assoc]
    congr 2
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

theorem RustElemArrayOwn.snoc {α : Type} (elemSize : Nat)
    (elemOwn : BitVec 64 → α → SepProp) (base : BitVec 64) (xs : List α) (x : α) :
    (RustElemArrayOwn elemSize elemOwn base xs ∗
      elemOwn (base + BitVec.ofNat 64 (elemSize * xs.length)) x) =
      RustElemArrayOwn elemSize elemOwn base (xs ++ [x]) := by
  rw [RustElemArrayOwn.append]
  simp only [RustElemArrayOwn, sepConj_emp]

/-- Flat byte concatenation of `xs` using per-element witness list `ws`. -/
@[expose] def flatElemBytes {α W : Type} (elemBytes : α → W → List (BitVec 8)) :
    List α → List W → List (BitVec 8)
  | x :: xs, w :: ws => elemBytes x w ++ flatElemBytes elemBytes xs ws
  | _, _ => []

/-- Separated non-contiguous heap ownership associated with each element in `xs` / `ws`. -/
@[expose] def ElemRestListOwn {α W : Type} (elemRest : α → W → SepProp) :
    List α → List W → SepProp
  | [], [] => emp
  | x :: xs, w :: ws => elemRest x w ∗ ElemRestListOwn elemRest xs ws
  | _, _ => ⌜False⌝

theorem flatElemBytes_length {α W : Type} (elemSize : Nat)
    (elemBytes : α → W → List (BitVec 8)) (wf : W → Prop)
    (hsize : ∀ x w, wf w → (elemBytes x w).length = elemSize)
    (xs : List α) (ws : List W) (hlen : ws.length = xs.length) (hall : ∀ w ∈ ws, wf w) :
    (flatElemBytes elemBytes xs ws).length = elemSize * xs.length := by
  induction xs generalizing ws with
  | nil =>
    cases ws with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      have hw := hall w (List.mem_cons_self ..)
      have hrec := ih ws' (by simp at hlen; exact hlen)
        (fun y hy => hall y (List.mem_cons_of_mem w hy))
      dsimp only [flatElemBytes]
      rw [List.length_append, hsize x w hw, hrec, List.length_cons, Nat.mul_succ]
      omega

/-- Generic flat-byte materialization for `RustElemArrayOwn` prior to `realloc`:
    given a per-element materialization lemma turning `elemOwn p x` into
    `ptsTo p .full (elemBytes x w) ∗ elemRest x w` (for a fresh witness `w` satisfying `wf w`),
    materializes the entire array into contiguous `ptsTo base .full (flatElemBytes elemBytes xs ws)`
    plus `ElemRestListOwn elemRest xs ws`. -/
theorem RustElemArrayOwn.reaches_materialize {α W : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} (elemSize : Nat)
    (elemOwn : BitVec 64 → α → SepProp)
    (elemBytes : α → W → List (BitVec 8))
    (elemRest : α → W → SepProp)
    (wf : W → Prop)
    (hsize : ∀ x w, wf w → (elemBytes x w).length = elemSize)
    (hmat : ∀ (p : BitVec 64) (x : α) (R : SepProp) (post : BitVec 64 → SepProp),
      (∀ w, wf w → Reaches onExit pc (ptsTo p .full (elemBytes x w) ∗ elemRest x w ∗ R) post) →
      Reaches onExit pc (elemOwn p x ∗ R) post)
    (base : BitVec 64) (xs : List α) {R : SepProp} {post : BitVec 64 → SepProp}
    (hbnd : elemSize * xs.length ≤ 2 ^ 64)
    (hk : ∀ ws : List W, ws.length = xs.length → (∀ w ∈ ws, wf w) →
      (flatElemBytes elemBytes xs ws).length = elemSize * xs.length →
      Reaches onExit pc
        (ptsTo base .full (flatElemBytes elemBytes xs ws) ∗ ElemRestListOwn elemRest xs ws ∗ R)
        post) :
    Reaches onExit pc (RustElemArrayOwn elemSize elemOwn base xs ∗ R) post := by
  induction xs generalizing base R with
  | nil =>
    dsimp only [RustElemArrayOwn]
    refine Reaches.mono_pre ?_ (hk [] rfl (by intro _ h; cases h) rfl)
    dsimp only [flatElemBytes, ElemRestListOwn]
    simp only [ptsTo_nil, emp_sepConj]
    exact Entails.rfl
  | cons x rest ih =>
    rw [List.length_cons, Nat.mul_succ] at hbnd
    dsimp only [RustElemArrayOwn]
    rw [sepConj_assoc]
    refine hmat base x _ _ fun w hw => ?_
    refine Reaches.mono_pre
      (by sep_perm :
        (ptsTo base .full (elemBytes x w) ∗ elemRest x w ∗
          RustElemArrayOwn elemSize elemOwn (base + BitVec.ofNat 64 elemSize) rest ∗ R) ⊢
        RustElemArrayOwn elemSize elemOwn (base + BitVec.ofNat 64 elemSize) rest ∗
          (ptsTo base .full (elemBytes x w) ∗ elemRest x w ∗ R)) ?_
    have hrest_bnd : elemSize * rest.length ≤ 2 ^ 64 := by omega
    refine ih (base + BitVec.ofNat 64 elemSize) hrest_bnd fun ws hws hall_ws hlen_ws => ?_
    have hlen_w : (elemBytes x w).length = elemSize := hsize x w hw
    have happ_le : (elemBytes x w).length + (flatElemBytes elemBytes rest ws).length ≤ 2 ^ 64 := by
      omega
    have hlen_cons : (flatElemBytes elemBytes (x :: rest) (w :: ws)).length =
        elemSize * (x :: rest).length := by
      dsimp only [flatElemBytes]
      rw [List.length_append, hlen_w, hlen_ws, List.length_cons, Nat.mul_succ]
      omega
    have hall_cons : ∀ y ∈ w :: ws, wf y := fun y hy =>
      (List.mem_cons.mp hy).elim (fun e => e ▸ hw) (hall_ws y)
    refine Reaches.mono_pre ?_ (hk (w :: ws) (by simp [hws]) hall_cons hlen_cons)
    dsimp only [flatElemBytes, ElemRestListOwn]
    rw [ptsTo_append happ_le, hlen_w]
    sep_perm

/-- Generic flat-byte restoration for `RustElemArrayOwn` after `realloc`, turning contiguous
    `ptsTo base .full (flatElemBytes elemBytes xs ws) ∗ ElemRestListOwn elemRest xs ws` back into
    `|==> RustElemArrayOwn elemSize elemOwn base xs`. -/
theorem RustElemArrayOwn.restore_bupd {α W : Type} (elemSize elemAlign : Nat)
    (elemOwn : BitVec 64 → α → SepProp)
    (elemBytes : α → W → List (BitVec 8))
    (elemRest : α → W → SepProp)
    (wf : W → Prop)
    (hsize : ∀ x w, wf w → (elemBytes x w).length = elemSize)
    (hal_dvd : elemSize % elemAlign = 0)
    (hrest : ∀ (p : BitVec 64) (x : α) (w : W),
      wf w → p ≠ 0#64 → p.toNat % elemAlign = 0 → p.toNat + elemSize ≤ 2 ^ 64 →
      (ptsTo p .full (elemBytes x w) ∗ elemRest x w) ⊢ |==> elemOwn p x)
    (base : BitVec 64) (xs : List α) (ws : List W)
    (hlen : ws.length = xs.length) (hall : ∀ w ∈ ws, wf w)
    (hnz : base ≠ 0#64) (hal : base.toNat % elemAlign = 0)
    (hbnd : base.toNat + elemSize * xs.length ≤ 2 ^ 64) :
    (ptsTo base .full (flatElemBytes elemBytes xs ws) ∗ ElemRestListOwn elemRest xs ws) ⊢
      |==> RustElemArrayOwn elemSize elemOwn base xs := by
  induction xs generalizing base ws with
  | nil =>
    cases ws with
    | nil =>
      dsimp only [flatElemBytes, ElemRestListOwn, RustElemArrayOwn]
      rw [ptsTo_nil, emp_sepConj]
      exact bupd_intro _
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ws with
    | nil => simp at hlen
    | cons w ws' =>
      rw [List.length_cons, Nat.mul_succ] at hbnd
      have hw : wf w := hall w (List.mem_cons_self ..)
      have hall_ws : ∀ y ∈ ws', wf y := fun y hy => hall y (List.mem_cons_of_mem w hy)
      have hws_len : ws'.length = rest.length := by simp at hlen; exact hlen
      cases rest with
      | nil =>
        cases ws' with
        | nil =>
          dsimp only [flatElemBytes, ElemRestListOwn, RustElemArrayOwn]
          rw [List.append_nil, sepConj_emp, sepConj_emp]
          simp only [List.length_nil, Nat.mul_zero, Nat.zero_add] at hbnd
          exact hrest base x w hw hnz hal hbnd
        | cons _ _ => simp at hws_len
      | cons x2 rest2 =>
        have hlen_w : (elemBytes x w).length = elemSize := hsize x w hw
        have hlen_rest := flatElemBytes_length elemSize elemBytes wf hsize (x2 :: rest2) ws'
          hws_len hall_ws
        have happ_le : (elemBytes x w).length +
            (flatElemBytes elemBytes (x2 :: rest2) ws').length ≤ 2 ^ 64 := by
          omega
        have helem_lt64 : elemSize < 2 ^ 64 := by
          have hbase_pos : 0 < base.toNat := AtomSep.ABI.Rust.ptr_pos_of_ne_zero hnz
          omega
        have hadd_toNat : (base + BitVec.ofNat 64 elemSize).toNat = base.toNat + elemSize := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt helem_lt64]
          have hpos_rest : 1 ≤ (x2 :: rest2).length := by simp
          have hmul_ge : elemSize ≤ elemSize * (x2 :: rest2).length :=
            Nat.le_mul_of_pos_right elemSize hpos_rest
          exact Nat.mod_eq_of_lt (by omega)
        have hnz_next : base + BitVec.ofNat 64 elemSize ≠ 0#64 := fun heq => by
          have hz : (base + BitVec.ofNat 64 elemSize).toNat = 0 := by rw [heq]; rfl
          have hbase_pos : 0 < base.toNat := AtomSep.ABI.Rust.ptr_pos_of_ne_zero hnz
          omega
        have hal_next : (base + BitVec.ofNat 64 elemSize).toNat % elemAlign = 0 := by
          rw [hadd_toNat, Nat.add_mod, hal, hal_dvd]; simp
        dsimp only [flatElemBytes, ElemRestListOwn, RustElemArrayOwn]
        rw [ptsTo_append happ_le, hlen_w]
        refine Entails.trans
          (by sep_perm :
            ((ptsTo base .full (elemBytes x w) ∗
                ptsTo (base + BitVec.ofNat 64 elemSize) .full
                  (flatElemBytes elemBytes (x2 :: rest2) ws')) ∗
              (elemRest x w ∗ ElemRestListOwn elemRest (x2 :: rest2) ws')) ⊢
            (ptsTo base .full (elemBytes x w) ∗ elemRest x w) ∗
              (ptsTo (base + BitVec.ofNat 64 elemSize) .full
                (flatElemBytes elemBytes (x2 :: rest2) ws') ∗
                ElemRestListOwn elemRest (x2 :: rest2) ws')) ?_
        have hrec := ih (base + BitVec.ofNat 64 elemSize) ws' hws_len hall_ws hnz_next hal_next
          (by rw [hadd_toNat]; omega)
        exact Entails.trans
          (sepConj_mono (hrest base x w hw hnz hal (by omega)) hrec)
          (bupd_sepConj _ _)

/-- Typed heap-buffer ownership for a `RawVec<T>` / `Vec<T>` holding logical elements `xs : List α`
    with element stride `elemSize` and element ownership `elemOwn`. -/
@[expose] def RustTypedVecBufOwn {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemOwn : BitVec 64 → α → SepProp)
    (cap : Nat) (ptr : BitVec 64) (xs : List α)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜xs.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
    (0 < cap → ptr.toNat % 16 = 0 ∧
      ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
      ptr.toNat + elemSize * cap ≤ 2 ^ 64)⌝ ∗
  if 0 < cap then
    RustElemArrayOwn elemSize elemOwn ptr xs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
    block ptr (elemSize * cap)
  else
    ⌜xs = []⌝

/-- Typed 16-byte `RawVec<T>` struct `[cap, ptr]` paired with `RustTypedVecBufOwn`. -/
@[expose] def RustTypedRawVecAt {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemOwn : BitVec 64 → α → SepProp)
    (selfPtr : BitVec 64) (cap : Nat) (ptr : BitVec 64) (xs : List α)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
  ptsToU64 (selfPtr + 8#64) .full ptr ∗
  RustTypedVecBufOwn block elemSize elemOwn cap ptr xs maxReq

/-- Typed 24-byte `Vec<T>` struct `[cap, ptr, len]` paired with `RustTypedVecBufOwn`. -/
@[expose] def RustTypedVecAt {α : Type} (block : BitVec 64 → Nat → SepProp)
    (elemSize : Nat) (elemOwn : BitVec 64 → α → SepProp)
    (vecPtr : BitVec 64) (xs : List α)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ (cap : Nat) (ptr : BitVec 64),
    ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 xs.length) ∗
    RustTypedVecBufOwn block elemSize elemOwn cap ptr xs maxReq

theorem RustTypedVecBufOwn.pos_eq {α : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemOwn : BitVec 64 → α → SepProp}
    {cap : Nat} (hpos : 0 < cap) (ptr : BitVec 64) (xs : List α) {maxReq : Nat} :
    RustTypedVecBufOwn block elemSize elemOwn cap ptr xs maxReq =
      (⌜xs.length ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        (0 < cap → ptr.toNat % 16 = 0 ∧
          ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
          ptr.toNat + elemSize * cap ≤ 2 ^ 64)⌝ ∗
       RustElemArrayOwn elemSize elemOwn ptr xs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) (elemSize * (cap - xs.length)) ∗
       block ptr (elemSize * cap)) := by
  unfold RustTypedVecBufOwn
  simp only [hpos, ↓reduceIte]

/-- Carve one spare element slot `ptsToUninit (ptr + elemSize * xs.length) elemSize` from
    `RustTypedVecBufOwn` when `xs.length < cap`. -/
theorem RustTypedVecBufOwn.split_spare_one {α : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemOwn : BitVec 64 → α → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List α} {maxReq : Nat}
    (hlt_len : xs.length < cap) :
    RustTypedVecBufOwn block elemSize elemOwn cap ptr xs maxReq ⊢
      (⌜xs.length + 1 ≤ cap ∧ elemSize * cap ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat < 2 ^ 63 ∧
        ptr.toNat % 16 = 0 ∧ ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT ∧
        ptr.toNat + elemSize * cap ≤ 2 ^ 64⌝ ∗
       RustElemArrayOwn elemSize elemOwn ptr xs ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * xs.length)) elemSize ∗
       ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
         (elemSize * (cap - (xs.length + 1))) ∗
       block ptr (elemSize * cap)) := by
  have hpos : 0 < cap := by omega
  rw [RustTypedVecBufOwn.pos_eq hpos]
  refine pure_sepConj_elim_left fun ⟨_, hreq, hne, hlt, hok⟩ => ?_
  obtain ⟨hal, hva, hbnd64⟩ := hok hpos
  have hsum : elemSize + elemSize * (cap - (xs.length + 1)) = elemSize * (cap - xs.length) := by
    have h1 : cap - xs.length = 1 + (cap - (xs.length + 1)) := by omega
    rw [h1, Nat.mul_add, Nat.mul_one]
  have hle64 : elemSize + elemSize * (cap - (xs.length + 1)) ≤ 2 ^ 64 := by
    have : elemSize * (cap - xs.length) ≤ elemSize * cap := Nat.mul_le_mul_left _ (by omega)
    omega
  have haddr : (ptr + BitVec.ofNat 64 (elemSize * xs.length)) + BitVec.ofNat 64 elemSize =
      ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  refine pure_sepConj_intro_left ⟨by omega, hreq, hne, hlt, hal, hva, hbnd64⟩ ?_
  rw [← hsum, ptsToUninit_add hle64, haddr]
  sep_perm

/-- Complete a typed `Vec<T>::push` by appending `elemOwn (ptr + elemSize * xs.length) x` into
    `RustTypedVecBufOwn block elemSize elemOwn cap ptr (xs ++ [x])`. -/
theorem RustTypedVecBufOwn.push_elem {α : Type} {block : BitVec 64 → Nat → SepProp}
    {elemSize : Nat} {elemOwn : BitVec 64 → α → SepProp}
    {cap : Nat} {ptr : BitVec 64} {xs : List α} {maxReq : Nat} (x : α)
    (hlt_len : xs.length < cap) (hreq : elemSize * cap ≤ maxReq)
    (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT) :
    (RustElemArrayOwn elemSize elemOwn ptr xs ∗
      elemOwn (ptr + BitVec.ofNat 64 (elemSize * xs.length)) x ∗
      ptsToUninit (ptr + BitVec.ofNat 64 (elemSize * (xs.length + 1)))
        (elemSize * (cap - (xs.length + 1))) ∗
      block ptr (elemSize * cap)) ⊢
      RustTypedVecBufOwn block elemSize elemOwn cap ptr (xs ++ [x]) maxReq := by
  have hpos : 0 < cap := by omega
  have hlt63 : ptr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hbnd64 : ptr.toNat + elemSize * cap ≤ 2 ^ 64 := Nat.le_trans hva (by decide)
  rw [RustTypedVecBufOwn.pos_eq hpos]
  refine pure_sepConj_intro_left ⟨by simp; omega, hreq, hne, hlt63, fun _ => ⟨hal, hva, hbnd64⟩⟩ ?_
  rw [List.length_append, List.length_singleton, ← RustElemArrayOwn.snoc]
  sep_perm

end VerifiedLibraries.RustStd

end
