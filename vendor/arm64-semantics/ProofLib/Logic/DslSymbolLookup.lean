/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import Specs.Dsl.Linux
public import ProofLib.Process.FastElf
public import ProofLib.Logic.DslBridge

/-!
# Fast Kernel Symbol-Lookup Certificates for `Specs.Dsl.findSymbolAddr?`

Provides a fast byte-level kernel checker `fastCheckSymbol` over raw `List (BitVec 8)` ELF images
using `ProofLib.Process.FastElf`'s 4 KiB-strided `fastDropBytes` and `d64B` combinators, together
with its soundness theorem `findSymbolAddr_of_fastCheckSymbol`.

Given `hparse : ElfImage.parse elfBytes = .ok img`, discharging
`Specs.Dsl.findSymbolAddr? img sym = some addr` reduces to a single `by decide` (or `rfl`) check on
`fastCheckSymbol elfBytes targetBytes addr = true`, avoiding O(|ELF|) cons-list traversal and
string allocation during kernel reduction.
-/

set_option autoImplicit false

namespace AtomSep.DslBridge

open Arm64 Arm64.Process AtomSep.Process

private theorem except_ite_err_ok_sym {ε α : Type} {c : Prop} [Decidable c]
    {msg : ε} {k : Except ε α} {v : α}
    (h : (if c then Except.error msg else k) = Except.ok v) :
    ¬ c ∧ k = Except.ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_bind_ok_sym {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {v : β}
    (h : (m >>= f) = Except.ok v) :
    ∃ x, m = Except.ok x ∧ f x = Except.ok v := by
  cases m with
  | error _ => cases h
  | ok x => exact ⟨x, rfl, h⟩

private theorem char_ofNat_toNat_lt256 {n : Nat} (hn : n < 256) : (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

private theorem char_ofNat_bv8_inj {a b : BitVec 8}
    (h : Char.ofNat a.toNat = Char.ofNat b.toNat) : a = b := by
  have h1 := char_ofNat_toNat_lt256 a.isLt
  have h2 := char_ofNat_toNat_lt256 b.isLt
  exact BitVec.eq_of_toNat_eq (by rw [← h1, ← h2, h])

private theorem list_map_char_ofNat_bv8_inj {xs ys : List (BitVec 8)}
    (h : xs.map (fun b => Char.ofNat b.toNat) = ys.map (fun b => Char.ofNat b.toNat)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      injection h with h1 h2
      rw [char_ofNat_bv8_inj h1, ih h2]

private theorem string_ofList_inj {cs1 cs2 : List Char}
    (h : String.ofList cs1 = String.ofList cs2) : cs1 = cs2 := by
  have := congrArg String.toList h
  simpa only [String.toList_ofList] using this

public section

/-- Byte-level exact NUL-terminated C-string match against `target` within `rem` bytes. -/
@[expose] def cstrMatches : Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | _ + 1, b :: _, [] => b == 0#8
  | rem + 1, b :: bs, t :: ts =>
    b != 0#8 && b == t && cstrMatches rem bs ts

/-- Byte-level disequality witness between a NUL-terminated C-string and `target` within `rem` bytes. -/
@[expose] def cstrDiffers : Nat → List (BitVec 8) → List (BitVec 8) → Bool
  | 0, _, _ => false
  | _ + 1, [], _ => false
  | _ + 1, b :: _, [] => b != 0#8
  | rem + 1, b :: bs, t :: ts =>
    if b == 0#8 then true
    else if b != t then true
    else cstrDiffers rem bs ts

/-- Drop 256 bytes in four `d64B` hops without branch overhead. -/
@[expose] noncomputable def d256B (xs : List (BitVec 8)) : List (BitVec 8) :=
  d64B (d64B (d64B (d64B xs)))

/-- Balanced binary index of 256-byte-strided tails of a `.strtab` byte list for `O(log N)`
    symbol-name lookup during kernel reduction. -/
inductive TailTree where
  | empty
  | leaf (tail : List (BitVec 8))
  | node (left right : TailTree)

/-- Build a depth-`d` `TailTree` over `xs` in one linear pass (`256 * 2 ^ d` bytes covered). -/
@[expose] noncomputable def buildTailTree : Nat → List (BitVec 8) → TailTree × List (BitVec 8)
  | _, [] => (.empty, [])
  | 0, xs => (.leaf xs, d256B xs)
  | d + 1, xs =>
    match buildTailTree d xs with
    | (l, xs1) =>
      match buildTailTree d xs1 with
      | (r, xs2) => (.node l r, xs2)

/-- `O(d)` lookup of `xs.drop (256 * idx)` inside a depth-`d` `TailTree` (`half = 2 ^ d / 2`). -/
@[expose] def lookupTailTree : Nat → Nat → TailTree → Nat → List (BitVec 8)
  | _, _, .empty, _ => []
  | 0, _, .leaf xs, _ => xs
  | d + 1, half, .node l r, idx =>
    if idx < half then lookupTailTree d (half / 2) l idx
    else lookupTailTree d (half / 2) r (idx - half)
  | _, _, _, _ => []

/-- `O(log N)` drop into `strtab` using prebuilt depth-12 `TailTree` (1 MiB fast path). -/
@[expose] noncomputable def tailTreeDrop (tree : TailTree) (strtab : List (BitVec 8))
    (off : Nat) : List (BitVec 8) :=
  if off < 1048576 then
    fastDropBytes (off % 256) (lookupTailTree 12 2048 tree (off / 256))
  else
    fastDropBytes off strtab

/-- Outcome of scanning a slice of `SHT_SYMTAB` entries for `target` at address `expected`. -/
inductive FastSymScanResult where
  | foundMatch
  | foundMismatch
  | notFound
  | failed
  deriving DecidableEq

/-- Fast byte-level scan of `n` `SHT_SYMTAB` entries checking whether the first `STT_FUNC`
    entry matching `target` has `st_value = expected` (or `target` is absent from all `n` entries). -/
@[expose] noncomputable def fastFindSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64) :
    Nat → List (BitVec 8) → FastSymScanResult
  | 0, _ => .notFound
  | n + 1, sym =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindSymEntry tree strtab strSize target expected n nextSym
      else if stName ≥ strSize then
        .failed
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if BitVec.ofNat 64 (listReadU64LE sym 8) == expected then .foundMatch else .foundMismatch
        else if cstrDiffers rem s target then
          fastFindSymEntry tree strtab strSize target expected n nextSym
        else
          .failed
    else
      fastFindSymEntry tree strtab strSize target expected n nextSym

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries confirming that at least one defined
    `STT_FUNC` entry matches `target` and every matching entry has `st_value = expected` (failing
    closed on any conflicting address for `target`). -/
@[expose] noncomputable def fastFindUnambigSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64)
    (found : Bool) : Nat → List (BitVec 8) → Bool
  | 0, _ => found
  | n + 1, sym =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if BitVec.ofNat 64 (listReadU64LE sym 8) == expected then
            fastFindUnambigSymEntry tree strtab strSize target expected true n nextSym
          else
            false
        else if cstrDiffers rem s target then
          fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym
        else
          false
    else
      fastFindUnambigSymEntry tree strtab strSize target expected found n nextSym

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` defines `target` with `STT_FUNC`
    address `expected` (global/weak symbols checked first; `STB_LOCAL` fallback requires every
    local entry named `target` to agree on `expected`). -/
@[expose] noncomputable def fastCheckSymbol (bytes : List (BitVec 8))
    (target : List (BitVec 8)) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (shOffset, shSize, shLink, shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 then false
      else
        withNat (shSize / 24) fun totalEntries =>
        if shInfo > totalEntries || shLink ≥ eShnum then false
        else
          withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
          withNat (listReadU32LE strSh 4) fun strType =>
          withNat (listReadU64LE strSh 24) fun strOffset =>
          withNat (listReadU64LE strSh 32) fun strSize =>
          if strType != 3 then false
          else
            withList (fastDropBytes (shOffset + shInfo * 24) bytes) fun globalSymtab =>
            withList (fastDropBytes strOffset bytes) fun strtab =>
            match buildTailTree 12 strtab with
            | (tree, _) =>
              match fastFindSymEntry tree strtab strSize target expected
                  (totalEntries - shInfo) globalSymtab with
              | .foundMatch => true
              | .notFound =>
                withList (fastDropBytes shOffset bytes) fun localSymtab =>
                fastFindUnambigSymEntry tree strtab strSize target expected false shInfo localSymtab
              | _ => false

end

private theorem cstrMatches_sound :
    ∀ (rem : Nat) (s target : List (BitVec 8)) (acc : List Char),
      cstrMatches rem s target = true →
      readStrtabCString rem s acc =
        some (String.ofList (acc.reverse ++ target.map (fun b => Char.ofNat b.toNat)))
  | 0, _, _, _, h => by simp [cstrMatches] at h
  | _ + 1, [], _, _, h => by simp [cstrMatches] at h
  | _ + 1, b :: bs, [], acc, h => by
    simp only [cstrMatches] at h
    simp [readStrtabCString, h]
  | rem + 1, b :: bs, t :: ts, acc, h => by
    simp only [cstrMatches, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
    rcases h with ⟨⟨hne, rfl⟩, hrest⟩
    have hfalse : (b == 0#8) = false := beq_false_of_ne hne
    unfold readStrtabCString
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    rw [cstrMatches_sound rem bs ts (Char.ofNat b.toNat :: acc) hrest]
    simp [List.reverse_cons, List.append_assoc]

private theorem readStrtabCString_differs :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char) (name : String),
      readStrtabCString rem s acc = some name →
      ∃ bs : List (BitVec 8),
        name = String.ofList (acc.reverse ++ bs.map (fun b => Char.ofNat b.toNat)) ∧
        (∀ target : List (BitVec 8), cstrDiffers rem s target = true → bs ≠ target)
  | 0, _, _, _, h => by simp [readStrtabCString] at h
  | _ + 1, [], _, _, h => by simp [readStrtabCString] at h
  | rem + 1, b :: bs, acc, name, h => by
    unfold readStrtabCString at h
    cases hb : (b == 0#8) with
    | true =>
      simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨[], by simp, fun target hd => ?_⟩
      cases target with
      | nil =>
        have hb0 : b = 0#8 := beq_iff_eq.mp hb
        simp [cstrDiffers, hb0] at hd
      | cons _ _ => intro hc; cases hc
    | false =>
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨bs', hname, hdiff⟩ :=
        readStrtabCString_differs rem bs (Char.ofNat b.toNat :: acc) name h
      refine ⟨b :: bs', ?_, fun target hd => ?_⟩
      · rw [hname]; simp [List.reverse_cons, List.append_assoc]
      · cases target with
        | nil => intro hc; cases hc
        | cons t ts =>
          simp only [cstrDiffers, hb, Bool.false_eq_true, ↓reduceIte] at hd
          by_cases hbt : b = t
          · subst hbt
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
            intro hc; injection hc with _ hts
            exact hdiff ts hd hts
          · intro hc; injection hc with hb'; exact hbt hb'

private theorem cstrDiffers_sound {rem : Nat} {s target : List (BitVec 8)} {name : String}
    (hread : readStrtabCString rem s [] = some name)
    (hdiff : cstrDiffers rem s target = true) :
    name ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat)) := by
  obtain ⟨bs, hname, hne⟩ := readStrtabCString_differs rem s [] name hread
  intro heq
  rw [hname, List.reverse_nil, List.nil_append] at heq
  exact hne target hdiff (list_map_char_ofNat_bv8_inj (string_ofList_inj heq))

private theorem parseSymtabEntries_prefix (strtab : List (BitVec 8)) (strSize : Nat) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      ∃ tail, syms = acc.reverse ++ tail
  | 0, _, acc, syms, h => by
    simp only [parseSymtabEntries, Except.ok.injEq] at h
    exact ⟨[], by rw [← h, List.append_nil]⟩
  | n + 1, sym, acc, syms, h => by
    unfold parseSymtabEntries at h
    dsimp only at h
    split at h
    · split at h
      · exact parseSymtabEntries_prefix strtab strSize n (sym.drop 24) acc syms h
      · split at h
        · cases h
        · cases hr : readStrtabCString (strSize - listReadU32LE sym 0)
            (strtab.drop (listReadU32LE sym 0)) [] with
          | none => rw [hr] at h; cases h
          | some name =>
            rw [hr] at h
            obtain ⟨tail, ht⟩ :=
              parseSymtabEntries_prefix strtab strSize n (sym.drop 24)
                ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms h
            exact ⟨(name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: tail, by
              rw [ht, List.reverse_cons, List.append_assoc]; rfl⟩
    · exact parseSymtabEntries_prefix strtab strSize n (sym.drop 24) acc syms h

private theorem list_find?_append_of_none {α : Type} {p : α → Bool} {xs ys : List α}
    (h : ∀ x ∈ xs, p x = false) :
    (xs ++ ys).find? p = ys.find? p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem d256B_eq (xs : List (BitVec 8)) : d256B xs = xs.drop 256 := by
  simp only [d256B, d64B_eq, List.drop_drop]

private theorem buildTailTree_snd :
    ∀ (d : Nat) (xs : List (BitVec 8)), (buildTailTree d xs).2 = xs.drop (256 * 2 ^ d)
  | _, [] => by simp [buildTailTree]
  | 0, x :: xs => by
    change d256B (x :: xs) = (x :: xs).drop 256
    exact d256B_eq _
  | d + 1, x :: xs => by
    have h1 := buildTailTree_snd d (x :: xs)
    have h2 := buildTailTree_snd d (buildTailTree d (x :: xs)).2
    change (buildTailTree d (buildTailTree d (x :: xs)).2).2 = _
    rw [h2, h1, List.drop_drop]
    congr 1
    rw [Nat.pow_succ]; omega

private theorem lookupTailTree_build :
    ∀ (d : Nat) (xs : List (BitVec 8)) (idx : Nat),
      idx < 2 ^ d →
      lookupTailTree d (2 ^ d / 2) (buildTailTree d xs).1 idx = xs.drop (256 * idx)
  | _, [], _, _ => by simp [buildTailTree, lookupTailTree]
  | 0, x :: xs, idx, hidx => by
    have h0 : idx = 0 := by omega
    subst h0
    rfl
  | d + 1, x :: xs, idx, hidx => by
    have hpow : 2 ^ (d + 1) / 2 = 2 ^ d := by
      rw [Nat.pow_succ]; omega
    change (if idx < 2 ^ (d + 1) / 2 then
        lookupTailTree d ((2 ^ (d + 1) / 2) / 2) (buildTailTree d (x :: xs)).1 idx
      else
        lookupTailTree d ((2 ^ (d + 1) / 2) / 2) (buildTailTree d (buildTailTree d (x :: xs)).2).1
          (idx - 2 ^ (d + 1) / 2)) = (x :: xs).drop (256 * idx)
    rw [hpow]
    by_cases hlt : idx < 2 ^ d
    · simp only [hlt, ↓reduceIte]
      exact lookupTailTree_build d (x :: xs) idx hlt
    · simp only [hlt, ↓reduceIte]
      have hidx' : idx - 2 ^ d < 2 ^ d := by rw [Nat.pow_succ] at hidx; omega
      rw [lookupTailTree_build d (buildTailTree d (x :: xs)).2 (idx - 2 ^ d) hidx',
        buildTailTree_snd, List.drop_drop]
      congr 1; omega

private theorem tailTreeDrop_build (strtab : List (BitVec 8)) (off : Nat) :
    tailTreeDrop (buildTailTree 12 strtab).1 strtab off = strtab.drop off := by
  unfold tailTreeDrop
  by_cases hlt : off < 1048576
  · simp only [hlt, ↓reduceIte, fastDropBytes_eq_drop]
    have hdiv : off / 256 < 2 ^ 12 := by omega
    have hlu := lookupTailTree_build 12 strtab (off / 256) hdiv
    change (lookupTailTree 12 (2 ^ 12 / 2) (buildTailTree 12 strtab).1 (off / 256)).drop (off % 256) = _
    rw [hlu, List.drop_drop]
    congr 1; omega
  · simp only [hlt, ↓reduceIte, fastDropBytes_eq_drop]

private theorem list_find?_append_of_some {α : Type} {p : α → Bool} {xs ys : List α} {x : α}
    (h : xs.find? p = some x) :
    (xs ++ ys).find? p = some x :=
  List.find?_eq_some_iff_append.mpr <| by
    obtain ⟨hpx, as, bs, hxs, hnone⟩ := List.find?_eq_some_iff_append.mp h
    exact ⟨hpx, as, bs ++ ys, by rw [hxs, List.append_assoc, List.cons_append], hnone⟩

private theorem fastFindSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected n sym = .foundMatch →
      (syms.find? (fun p => p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat)))).map
        Prod.snd = some expected
  | 0, _, _, _, _, _, hf => by simp [fastFindSymEntry] at hf
  | n + 1, sym, acc, syms, hacc, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            split at hf
            · rename_i heq
              have heq' : BitVec.ofNat 64 (listReadU64LE sym 8) = expected := beq_iff_eq.mp heq
              have hread := cstrMatches_sound (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target [] hmatch
              simp only [List.reverse_nil, List.nil_append] at hread
              rw [hread, heq'] at hparse
              obtain ⟨tail, hsyms⟩ :=
                parseSymtabEntries_prefix strtab strSize n (sym.drop 24)
                  ((targetStr, expected) :: acc) syms hparse
              rw [hsyms, List.reverse_cons, List.append_assoc]
              have hnone : ∀ p ∈ acc.reverse, (p.1 == targetStr) = false := by
                intro p hp
                exact beq_false_of_ne (hacc p (List.mem_reverse.mp hp))
              rw [list_find?_append_of_none hnone]
              simp
            · cases hf
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindSymEntry_sound strtab strSize target expected n (sym.drop 24)
                  ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ hparse hf
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hne
                · exact hacc p hp'

private theorem fastFindSymEntry_notFound_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected n sym = .notFound →
      ∀ p ∈ syms, p.1 ≠ String.ofList (target.map (fun b => Char.ofNat b.toNat))
  | 0, _, acc, syms, hacc, hparse, _ => by
    simp only [parseSymtabEntries, Except.ok.injEq] at hparse
    subst hparse
    intro p hp
    exact hacc p (List.mem_reverse.mp hp)
  | n + 1, sym, acc, syms, hacc, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24) acc syms hacc hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            split at hf <;> cases hf
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindSymEntry_notFound_sound strtab strSize target expected n (sym.drop 24)
                  ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ hparse hf
                intro p hp
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hne
                · exact hacc p hp'

private theorem fastFindUnambigSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc syms : List (String × BitVec 64)),
      (∀ p ∈ acc, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) → p.2 = expected) →
      (found = true →
        ∃ p ∈ acc, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) ∧ p.2 = expected) →
      parseSymtabEntries strtab strSize n sym acc = .ok syms →
      fastFindUnambigSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected found n sym = true →
      (∀ q ∈ syms, q.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) → q.2 = expected) ∧
      (∃ p ∈ syms, p.1 = String.ofList (target.map (fun b => Char.ofNat b.toNat)) ∧ p.2 = expected)
  | 0, _, found, acc, syms, hagree, hfound, hparse, hf => by
    simp only [parseSymtabEntries, Except.ok.injEq] at hparse
    simp only [fastFindUnambigSymEntry] at hf
    subst hparse
    refine ⟨fun q hq => hagree q (List.mem_reverse.mp hq), ?_⟩
    obtain ⟨p, hp, hname, hval⟩ := hfound hf
    exact ⟨p, List.mem_reverse.mpr hp, hname, hval⟩
  | n + 1, sym, found, acc, syms, hagree, hfound, hparse, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindUnambigSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold parseSymtabEntries at hparse
    dsimp only at hparse hf
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hparse hf
      exact fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
        found acc syms hagree hfound hparse hf
    | true =>
      simp only [hc1, ↓reduceIte] at hparse hf
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hparse hf
        exact fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
          found acc syms hagree hfound hparse hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hparse hf
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hparse hf
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            cases hval : (BitVec.ofNat 64 (listReadU64LE sym 8) == expected) with
            | false => simp [hval] at hf
            | true =>
              simp only [hval, ↓reduceIte] at hf
              have hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] = some targetStr := by
                simpa [targetStr] using cstrMatches_sound (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) target [] hmatch
              rw [hread] at hparse
              have hvalEq : BitVec.ofNat 64 (listReadU64LE sym 8) = expected := beq_iff_eq.mp hval
              refine fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
                true ((targetStr, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ ?_ hparse hf
              · intro p hp hp1
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact hvalEq
                · exact hagree p hp' hp1
              · intro _
                exact ⟨(targetStr, BitVec.ofNat 64 (listReadU64LE sym 8)), List.mem_cons_self, rfl, hvalEq⟩
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              cases hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (strtab.drop (listReadU32LE sym 0)) [] with
              | none => rw [hread] at hparse; cases hparse
              | some name =>
                rw [hread] at hparse
                have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
                refine fastFindUnambigSymEntry_sound strtab strSize target expected n (sym.drop 24)
                  found ((name, BitVec.ofNat 64 (listReadU64LE sym 8)) :: acc) syms ?_ ?_ hparse hf
                · intro p hp hp1
                  rcases List.mem_cons.mp hp with rfl | hp'
                  · exact absurd hp1 hne
                  · exact hagree p hp' hp1
                · intro hf'
                  obtain ⟨p, hp, hp1, hp2⟩ := hfound hf'
                  exact ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩

private theorem find?_filterUnambiguousSymbols_of_agree {syms : List (String × BitVec 64)}
    {sym : String} {expected : BitVec 64}
    (hagree : ∀ q ∈ syms, q.1 = sym → q.2 = expected)
    (hex : ∃ p ∈ syms, p.1 = sym ∧ p.2 = expected) :
    ((filterUnambiguousSymbols syms).find? (fun p => p.1 == sym)).map Prod.snd = some expected := by
  cases hfind : (filterUnambiguousSymbols syms).find? (fun p => p.1 == sym) with
  | none =>
    obtain ⟨p, hp, hp1, hp2⟩ := hex
    have hfilt : p ∈ filterUnambiguousSymbols syms := by
      unfold filterUnambiguousSymbols
      refine List.mem_filter.mpr ⟨hp, List.all_eq_true.mpr fun q hq => ?_⟩
      by_cases hq1 : q.1 = p.1
      · have hq2 : q.2 = expected := hagree q hq (hq1.trans hp1)
        simp [hq2, hp2]
      · simp [bne_iff_ne, hq1]
    have hfalse := List.find?_eq_none.mp hfind p hfilt
    simp [hp1] at hfalse
  | some r =>
    have hr_mem : r ∈ syms := (List.mem_filter.mp (List.mem_of_find?_eq_some hfind)).1
    have hr_name : r.1 = sym := by simpa using List.find?_some hfind
    simp [hagree r hr_mem hr_name]

private theorem fastFindSymtabShdr_eq_local :
    ∀ (n : Nat) (sh : List (BitVec 8)),
      fastFindSymtabShdr n sh = findSymtabShdr n sh
  | 0, _ => rfl
  | n + 1, sh => by
    simp only [fastFindSymtabShdr, findSymtabShdr, withNat_eq, withList_eq, d64B_eq]
    by_cases h : (listReadU32LE sh 4 == 2) = true
    · simp [h]
    · simp [h, fastFindSymtabShdr_eq_local n (sh.drop 64)]

public theorem elfImage_parse_symbols {elfBytes : List (BitVec 8)} {img : ElfImage}
    (hparse : ElfImage.parse elfBytes = .ok img) :
    parseSymtab elfBytes elfBytes.length (listReadU64LE elfBytes 40)
      (listReadU16LE elfBytes 58) (listReadU16LE elfBytes 60) = .ok img.symbols := by
  unfold ElfImage.parse at hparse
  dsimp only at hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
  obtain ⟨_, _, hrest⟩ := except_bind_ok_sym hparse
  obtain ⟨syms, hsym, hfinal⟩ := except_bind_ok_sym hrest
  have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
  subst hfinal
  exact hsym

public section

/-- Soundness of `fastCheckSymbol`: derives `Specs.Dsl.findSymbolAddr? img sym = some expected`
    from `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckSymbol = true`. -/
theorem findSymbolAddr_of_fastCheckSymbol {elfBytes : List (BitVec 8)} {img : ElfImage}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckSymbol elfBytes target expected = true) :
    Specs.Dsl.findSymbolAddr? img
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) = some expected := by
  have hsym := elfImage_parse_symbols hparse
  unfold fastCheckSymbol at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_local] at hcheck
  unfold parseSymtab at hsym
  dsimp only at hsym hcheck
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hsh0] at hcheck
  | false =>
    simp only [hsh0, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsym hcheck
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hshent] at hcheck
    | false =>
      simp only [hshent, Bool.false_eq_true, ↓reduceIte] at hsym hcheck
      have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨shOffset, shSize, shLink, shInfo, shEntsize⟩
        simp only [hfind] at hsym hcheck
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
        cases h24 : (shEntsize != 24 || shSize % 24 != 0) with
        | true => simp [h24] at hcheck
        | false =>
          simp only [h24, Bool.false_eq_true, ↓reduceIte] at hcheck
          cases hinf : (decide (shInfo > shSize / 24) || decide (shLink ≥ listReadU16LE elfBytes 60)) with
          | true => simp [hinf] at hcheck
          | false =>
            simp only [hinf, Bool.false_eq_true, ↓reduceIte] at hcheck
            split at hcheck
            · cases hcheck
            · obtain ⟨gsyms, hg, hsym2⟩ := except_bind_ok_sym hsym
              obtain ⟨lsyms, hl, hpure⟩ := except_bind_ok_sym hsym2
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hpure
              have hdrop_link : (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) =
                  elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64) := List.drop_drop
              rw [hdrop_link] at hg hl hcheck
              unfold Specs.Dsl.findSymbolAddr?
              rw [← hpure]
              cases hglob : fastFindSymEntry
                  (buildTailTree 12 (elfBytes.drop (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 24))).1
                  (elfBytes.drop (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 24))
                  (listReadU64LE (elfBytes.drop (listReadU64LE elfBytes 40 + shLink * 64)) 32)
                  target expected (shSize / 24 - shInfo) (elfBytes.drop (shOffset + shInfo * 24)) with
              | foundMatch =>
                have hfg := fastFindSymEntry_sound _ _ target expected _ _ [] gsyms
                  (fun _ h => nomatch h) hg hglob
                cases hgf : gsyms.find? (fun p => p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat))) with
                | none => rw [hgf] at hfg; cases hfg
                | some pair =>
                  rw [list_find?_append_of_some hgf]
                  simpa [hgf] using hfg
              | notFound =>
                rw [hglob] at hcheck
                have habsent := fastFindSymEntry_notFound_sound _ _ target expected _ _ [] gsyms
                  (fun _ h => nomatch h) hg hglob
                have hnone : ∀ p ∈ gsyms,
                    (p.1 == String.ofList (target.map (fun b => Char.ofNat b.toNat))) = false :=
                  fun p hp => beq_false_of_ne (habsent p hp)
                rw [list_find?_append_of_none hnone]
                obtain ⟨hagree, hex⟩ := fastFindUnambigSymEntry_sound _ _ target expected _ _
                  false [] lsyms (fun _ h => nomatch h) (fun h => by cases h) hl hcheck
                exact find?_filterUnambiguousSymbols_of_agree hagree hex
              | foundMismatch => rw [hglob] at hcheck; cases hcheck
              | failed => rw [hglob] at hcheck; cases hcheck

end

/-! ## Fast `.rodata` Segment Checker for `elfFrozenDom` -/

public section

/-- Walk `n` 56-byte program headers checking if any `PT_LOAD` segment produces a `Perm.ro` region
    starting at `segStart` of byte length `segLen`. -/
@[expose] noncomputable def fastFindRoSegment (segStart segLen : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => false
  | n + 1, ph =>
    withNat (listReadU32LE ph 0) fun pType =>
    withNat (listReadU32LE ph 4) fun pFlags =>
    withNat (listReadU64LE ph 16) fun pVaddr =>
    withNat (listReadU64LE ph 40) fun pMemsz =>
    if pType == 1 && pMemsz != 0 &&
       ((pFlags &&& 4) != 0) && ((pFlags &&& 2) == 0) && ((pFlags &&& 1) == 0) &&
       pageAlignDown pVaddr == segStart &&
       Arm64.Process.pageAlignUp (pVaddr + pMemsz) - pageAlignDown pVaddr == segLen then
      true
    else
      withList (fastDropBytes 56 ph) fun nextPh =>
      fastFindRoSegment segStart segLen n nextPh

/-- Fast kernel checker verifying that `bytes` has a `Perm.ro` `PT_LOAD` segment covering
    `[segStart, segStart + segLen)`. -/
@[expose] noncomputable def fastHasRoSegment (bytes : List (BitVec 8))
    (segStart segLen : Nat) : Bool :=
  withNat (listReadU64LE bytes 32) fun ePhoff =>
  withNat (listReadU16LE bytes 56) fun ePhnum =>
  withList (fastDropBytes ePhoff bytes) fun phTable =>
  fastFindRoSegment segStart segLen ePhnum phTable

end

private theorem insertRegionSorted_mem_self_or (reg : Snapshot.Region) :
    ∀ (regs : List Snapshot.Region),
      reg ∈ insertRegionSorted reg regs ∧ (∀ r ∈ regs, r ∈ insertRegionSorted reg regs)
  | [] => ⟨List.mem_cons_self, fun _ h => nomatch h⟩
  | q :: qs => by
    unfold insertRegionSorted
    split
    · exact ⟨List.mem_cons_self, fun r hr => List.mem_cons_of_mem _ hr⟩
    · have ih := insertRegionSorted_mem_self_or reg qs
      refine ⟨List.mem_cons_of_mem _ ih.1, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih.2 r hr')

private theorem parseProgramHeader_preserves_mem (bytes : List (BitVec 8))
    (fileSize ePhoff ePhBytes : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (h : parseProgramHeader bytes fileSize ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ accRegs, r ∈ regs' := by
  unfold parseProgramHeader at h; dsimp only at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · rw [h0] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at h0; rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (listReadU32LE ph 0 == 2) = true
  · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h2; rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (listReadU32LE ph 0 == 3) = true
  · rw [h3] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h3; rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (listReadU32LE ph 0 == 6) = true
  · rw [h6] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at h6; rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hst : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [hst] at h; simp only [↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at hst; rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hign : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || listReadU32LE ph 0 == 0x70000002) = true
  · rw [hign] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  simp only [Bool.not_eq_true] at hign; rw [hign] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (listReadU32LE ph 0 == 1) = true
  · rw [h1] at h; simp only [↓reduceIte] at h
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · rw [hmz] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ fun _ hr => hr
    simp only [Bool.not_eq_true] at hmz; rw [hmz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact (insertRegionSorted_mem_self_or _ accRegs).2
  · simp only [Bool.not_eq_true] at h1; rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem parseProgramHeaders_preserves_mem (bytes : List (BitVec 8))
    (fileSize ePhoff ePhBytes : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      parseProgramHeaders bytes fileSize ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      ∀ r ∈ accRegs, r ∈ regs'
  | 0, _, accRegs, _, _, _, _, _, h => by
    simp only [parseProgramHeaders, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ fun _ hr => hr
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', h => by
    unfold parseProgramHeaders at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    intro r hr
    exact parseProgramHeaders_preserves_mem bytes fileSize ePhoff ePhBytes n (phTable.drop 56)
      r1 regs' p1 phdr' m1 mx' h2 r (parseProgramHeader_preserves_mem _ _ _ _ _ _ _ _ _ _ _ h1 r hr)

private theorem parseProgramHeader_ro_seg (bytes : List (BitVec 8))
    (ePhoff ePhBytes segStart segLen : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (h1 : listReadU32LE ph 0 = 1)
    (hmz : listReadU64LE ph 40 ≠ 0)
    (hr : (listReadU32LE ph 4 &&& 4) ≠ 0)
    (hw : (listReadU32LE ph 4 &&& 2) = 0)
    (hx : (listReadU32LE ph 4 &&& 1) = 0)
    (hstart : pageAlignDown (listReadU64LE ph 16) = segStart)
    (hlen : Arm64.Process.pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) -
      pageAlignDown (listReadU64LE ph 16) = segLen)
    (h : parseProgramHeader bytes bytes.length ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∃ reg ∈ regs', reg.perm = Perm.ro ∧ reg.start.toNat = segStart ∧ reg.bytes.length = segLen := by
  unfold parseProgramHeader at h; dsimp only at h
  have h1b : (listReadU32LE ph 0 == 1) = true := beq_iff_eq.mpr h1
  have h0b : (listReadU32LE ph 0 == 0) = false := by rw [h1]; rfl
  have h2b : (listReadU32LE ph 0 == 2) = false := by rw [h1]; rfl
  have h3b : (listReadU32LE ph 0 == 3) = false := by rw [h1]; rfl
  have h6b : (listReadU32LE ph 0 == 6) = false := by rw [h1]; rfl
  have hstb : (listReadU32LE ph 0 == 0x6474e551) = false := by rw [h1]; rfl
  have hignb : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || listReadU32LE ph 0 == 0x70000002) = false := by
    rw [h1]; rfl
  have hmzb : (listReadU64LE ph 40 == 0) = false := beq_false_of_ne hmz
  simp only [h0b, h2b, h3b, h6b, hstb, hignb, h1b, hmzb, Bool.false_eq_true, ↓reduceIte] at h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨hfle, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨_, h⟩ := except_ite_err_ok_sym h
  have ⟨hro_eq, h⟩ := except_ite_err_ok_sym h
  have ⟨h48, h⟩ := except_ite_err_ok_sym h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  refine ⟨_, (insertRegionSorted_mem_self_or _ accRegs).1, ?_, ?_, ?_⟩
  · have hrb : (listReadU32LE ph 4 &&& 4 != 0) = true := bne_iff_ne.mpr hr
    have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [hw]
    have hxb : (listReadU32LE ph 4 &&& 1 != 0) = false := by simp [hx]
    simp only [hrb, hwb, hxb]; rfl
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have h1d : pageAlignDown (listReadU64LE ph 16) ≤ listReadU64LE ph 16 := by
        unfold pageAlignDown Obj.pageSize; omega
      have h2u : listReadU64LE ph 16 + listReadU64LE ph 40 ≤
          Arm64.Process.pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) := by
        unfold Arm64.Process.pageAlignUp Obj.pageSize; omega
      omega), hstart]
  · have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [hw]
    have hfm_eq : listReadU64LE ph 32 = listReadU64LE ph 40 := by
      simp only [hwb, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hro_eq
      omega
    have hfm_b : (listReadU64LE ph 32 == listReadU64LE ph 40) = true := beq_iff_eq.mpr hfm_eq
    simp only [hfm_b, ↓reduceIte]
    have hlen_fn : ∀ (rs fs : Nat),
        (if (rs - Nat.min rs (bytes.length - fs) == 0) = true then
          (bytes.drop fs).take (Nat.min rs (bytes.length - fs))
        else
          (bytes.drop fs).take (Nat.min rs (bytes.length - fs)) ++
            List.replicate (rs - Nat.min rs (bytes.length - fs)) 0#8).length = rs := by
      intro rs fs
      have h1m : Nat.min rs (bytes.length - fs) ≤ rs := Nat.min_le_left _ _
      have h2m : Nat.min rs (bytes.length - fs) ≤ bytes.length - fs := Nat.min_le_right _ _
      by_cases hpad : (rs - Nat.min rs (bytes.length - fs) == 0) = true
      · simp only [hpad, ↓reduceIte, List.length_take, List.length_drop]
        simp only [beq_iff_eq] at hpad
        omega
      · simp only [Bool.not_eq_true] at hpad
        simp only [hpad, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_take,
          List.length_drop, List.length_replicate]
        omega
    rw [hlen_fn, hlen]

private theorem fastFindRoSegment_sound (bytes : List (BitVec 8))
    (ePhoff ePhBytes segStart segLen : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      parseProgramHeaders bytes bytes.length ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      fastFindRoSegment segStart segLen n phTable = true →
      ∃ reg ∈ regs', reg.perm = Perm.ro ∧ reg.start.toNat = segStart ∧ reg.bytes.length = segLen
  | 0, _, _, _, _, _, _, _, _, hf => by simp [fastFindRoSegment] at hf
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', h, hf => by
    unfold fastFindRoSegment at hf
    simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hf
    unfold parseProgramHeaders at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    split at hf
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨ht, hmz⟩, hr⟩, hw⟩, hx⟩, hstart⟩, hlen⟩
      obtain ⟨reg, hrm, hperm, hs, hl⟩ :=
        parseProgramHeader_ro_seg bytes ePhoff ePhBytes segStart segLen phTable
          accRegs r1 accPhdr p1 accMax m1 ht hmz hr hw hx hstart hlen h1
      exact ⟨reg, parseProgramHeaders_preserves_mem _ _ _ _ _ _ _ _ _ _ _ _ h2 reg hrm, hperm, hs, hl⟩
    · exact fastFindRoSegment_sound bytes ePhoff ePhBytes segStart segLen n (phTable.drop 56)
        r1 regs' p1 phdr' m1 mx' h2 hf

public section

/-- Any address inside a verified `Perm.ro` `PT_LOAD` segment lies in `elfFrozenDom img`. -/
theorem elfFrozenDom_of_fastHasRoSegment {elfBytes : List (BitVec 8)} {img : ElfImage}
    {segStart segLen : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastHasRoSegment elfBytes segStart segLen = true) :
    ∀ a : BitVec 64, segStart ≤ a.toNat → a.toNat < segStart + segLen →
      elfFrozenDom img a = true := by
  have hph : ∃ phdr maxEnd,
      parseProgramHeaders elfBytes elfBytes.length (listReadU64LE elfBytes 32)
        (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 = .ok (img.segments, phdr, maxEnd) := by
    unfold ElfImage.parse at hparse; dsimp only at hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    obtain ⟨⟨regs, phdr, maxEnd⟩, h1, hrest⟩ := except_bind_ok_sym hparse
    obtain ⟨_, _, hfinal⟩ := except_bind_ok_sym hrest
    have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
    subst hfinal
    exact ⟨phdr, maxEnd, h1⟩
  obtain ⟨phdr, maxEnd, hph⟩ := hph
  unfold fastHasRoSegment at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hcheck
  obtain ⟨reg, hmem, hperm, hstart, hlen⟩ :=
    fastFindRoSegment_sound elfBytes (listReadU64LE elfBytes 32)
      (listReadU16LE elfBytes 56 * 56) segStart segLen (listReadU16LE elfBytes 56)
      (elfBytes.drop (listReadU64LE elfBytes 32)) [] img.segments 0#64 phdr 0 maxEnd hph hcheck
  intro a hlo hhi
  unfold elfFrozenDom
  rw [List.any_eq_true]
  refine ⟨reg, hmem, ?_⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨Or.inr hperm, by omega, by omega⟩

/-- Walk `n` 56-byte program headers checking that every non-writable `PT_LOAD` segment ends at or
    below `hi`. -/
@[expose] noncomputable def fastCheckFrozenBelow (hi : Nat) : Nat → List (BitVec 8) → Bool
  | 0, _ => true
  | n + 1, ph =>
    withNat (listReadU32LE ph 0) fun pType =>
    withNat (listReadU32LE ph 4) fun pFlags =>
    withNat (listReadU64LE ph 16) fun pVaddr =>
    withNat (listReadU64LE ph 40) fun pMemsz =>
    let ok :=
      if pType == 1 && pMemsz != 0 && ((pFlags &&& 2) == 0) then
        decide (Arm64.Process.pageAlignUp (pVaddr + pMemsz) ≤ hi)
      else true
    ok && withList (fastDropBytes 56 ph) (fastCheckFrozenBelow hi n)

/-- Fast kernel checker verifying that every `Perm.rx` / `Perm.ro` `PT_LOAD` segment in `bytes`
    ends at or below `hi`. -/
@[expose] noncomputable def fastAllFrozenBelow (bytes : List (BitVec 8)) (hi : Nat) : Bool :=
  withNat (listReadU64LE bytes 32) fun ePhoff =>
  withNat (listReadU16LE bytes 56) fun ePhnum =>
  withList (fastDropBytes ePhoff bytes) fun phTable =>
  fastCheckFrozenBelow hi ePhnum phTable

end

private theorem insertRegionSorted_mem_elim {reg : Snapshot.Region} {regs : List Snapshot.Region}
    {r : Snapshot.Region} (hr : r ∈ insertRegionSorted reg regs) :
    r = reg ∨ r ∈ regs := by
  induction regs with
  | nil => simpa [insertRegionSorted] using hr
  | cons q qs ih =>
    unfold insertRegionSorted at hr
    split at hr
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest
    · rcases List.mem_cons.mp hr with rfl | hrest
      · exact Or.inr List.mem_cons_self
      · rcases ih hrest with rfl | hq
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hq)

private theorem parseProgramHeader_frozen_below (bytes : List (BitVec 8))
    (ePhoff ePhBytes hi : Nat) (ph : List (BitVec 8))
    (accRegs regs' : List Snapshot.Region) (accPhdr phdr' : BitVec 64) (accMax mx' : Nat)
    (hacc : ∀ r ∈ accRegs, (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi)
    (hok : (if (listReadU32LE ph 0 == 1 && listReadU64LE ph 40 != 0 && (listReadU32LE ph 4 &&& 2 == 0)) = true then
      decide (Arm64.Process.pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) ≤ hi) else true) = true)
    (h : parseProgramHeader bytes bytes.length ph ePhoff ePhBytes accRegs accPhdr accMax =
      .ok (regs', phdr', mx')) :
    ∀ r ∈ regs', (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi := by
  unfold parseProgramHeader at h; dsimp only at h
  by_cases h0 : (listReadU32LE ph 0 == 0) = true
  · rw [h0] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h0; rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h2 : (listReadU32LE ph 0 == 2) = true
  · rw [h2] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h2; rw [h2] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h3 : (listReadU32LE ph 0 == 3) = true
  · rw [h3] at h; simp only [↓reduceIte] at h; cases h
  simp only [Bool.not_eq_true] at h3; rw [h3] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h6 : (listReadU32LE ph 0 == 6) = true
  · rw [h6] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at h6; rw [h6] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hst : (listReadU32LE ph 0 == 0x6474e551) = true
  · rw [hst] at h; simp only [↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hst; rw [hst] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases hign : (listReadU32LE ph 0 == 4 || listReadU32LE ph 0 == 7 ||
      listReadU32LE ph 0 == 0x6474e550 || listReadU32LE ph 0 == 0x6474e552 ||
      listReadU32LE ph 0 == 0x6474e553 || listReadU32LE ph 0 == 0x70000002) = true
  · rw [hign] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  simp only [Bool.not_eq_true] at hign; rw [hign] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (listReadU32LE ph 0 == 1) = true
  · rw [h1] at h; simp only [↓reduceIte] at h
    by_cases hmz : (listReadU64LE ph 40 == 0) = true
    · rw [hmz] at h; simp only [↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.1 ▸ hacc
    simp only [Bool.not_eq_true] at hmz; rw [hmz] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨hfle, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨_, h⟩ := except_ite_err_ok_sym h; have ⟨_, h⟩ := except_ite_err_ok_sym h
    have ⟨hro_eq, h⟩ := except_ite_err_ok_sym h; have ⟨h48, h⟩ := except_ite_err_ok_sym h
    simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    intro r hr hrxro
    rw [← h.1] at hr
    rcases insertRegionSorted_mem_elim hr with rfl | hq
    · have hw0 : (listReadU32LE ph 4 &&& 2 == 0) = true := by
        have hw_f : (listReadU32LE ph 4 &&& 2 != 0) = false := by
          rcases hrxro with hrx | hro
          · exact congrArg Perm.w hrx
          · exact congrArg Perm.w hro
        simpa [bne] using hw_f
      have hmz_ne : (listReadU64LE ph 40 != 0) = true := by simp [bne, hmz]
      simp only [h1, hmz_ne, hw0, Bool.and_self, ↓reduceIte, decide_eq_true_eq] at hok
      have hwb : (listReadU32LE ph 4 &&& 2 != 0) = false := by simp [bne, hw0]
      have hfm_eq : listReadU64LE ph 32 = listReadU64LE ph 40 := by
        simp only [hwb, Bool.not_false, Bool.and_true, decide_eq_true_eq] at hro_eq
        omega
      have hfm_b : (listReadU64LE ph 32 == listReadU64LE ph 40) = true := beq_iff_eq.mpr hfm_eq
      dsimp only
      have h1d : pageAlignDown (listReadU64LE ph 16) ≤ listReadU64LE ph 16 := by
        unfold pageAlignDown Obj.pageSize; omega
      have h2u : listReadU64LE ph 16 + listReadU64LE ph 40 ≤
          Arm64.Process.pageAlignUp (listReadU64LE ph 16 + listReadU64LE ph 40) := by
        unfold Arm64.Process.pageAlignUp Obj.pageSize; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      simp only [hfm_b, ↓reduceIte]
      have hlen_fn : ∀ (rs fs : Nat),
          (if (rs - Nat.min rs (bytes.length - fs) == 0) = true then
            (bytes.drop fs).take (Nat.min rs (bytes.length - fs))
          else
            (bytes.drop fs).take (Nat.min rs (bytes.length - fs)) ++
              List.replicate (rs - Nat.min rs (bytes.length - fs)) 0#8).length = rs := by
        intro rs fs
        have h1m : Nat.min rs (bytes.length - fs) ≤ rs := Nat.min_le_left _ _
        have h2m : Nat.min rs (bytes.length - fs) ≤ bytes.length - fs := Nat.min_le_right _ _
        by_cases hpad : (rs - Nat.min rs (bytes.length - fs) == 0) = true
        · simp only [hpad, ↓reduceIte, List.length_take, List.length_drop]
          simp only [beq_iff_eq] at hpad; omega
        · simp only [Bool.not_eq_true] at hpad
          simp only [hpad, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_take,
            List.length_drop, List.length_replicate]; omega
      rw [hlen_fn]; omega
    · exact hacc r hq hrxro
  · simp only [Bool.not_eq_true] at h1; rw [h1] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h; cases h

private theorem fastCheckFrozenBelow_sound (bytes : List (BitVec 8))
    (ePhoff ePhBytes hi : Nat) :
    ∀ (n : Nat) (phTable : List (BitVec 8)) (accRegs regs' : List Snapshot.Region)
      (accPhdr phdr' : BitVec 64) (accMax mx' : Nat),
      (∀ r ∈ accRegs, (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi) →
      parseProgramHeaders bytes bytes.length ePhoff ePhBytes n phTable accRegs accPhdr accMax =
        .ok (regs', phdr', mx') →
      fastCheckFrozenBelow hi n phTable = true →
      ∀ r ∈ regs', (r.perm = Perm.rx ∨ r.perm = Perm.ro) → r.start.toNat + r.bytes.length ≤ hi
  | 0, _, accRegs, _, _, _, _, _, hacc, h, _ => by
    simp only [parseProgramHeaders, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1 ▸ hacc
  | n + 1, phTable, accRegs, regs', accPhdr, phdr', accMax, mx', hacc, h, hf => by
    unfold fastCheckFrozenBelow at hf
    simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hf
    have ⟨hf1, hf2⟩ := (Bool.and_eq_true _ _).mp hf
    unfold parseProgramHeaders at h
    obtain ⟨⟨r1, p1, m1⟩, h1, h2⟩ := except_bind_ok_sym h
    exact fastCheckFrozenBelow_sound bytes ePhoff ePhBytes hi n (phTable.drop 56)
      r1 regs' p1 phdr' m1 mx'
      (parseProgramHeader_frozen_below bytes ePhoff ePhBytes hi phTable accRegs r1 accPhdr p1
        accMax m1 hacc hf1 h1)
      h2 hf2

public section

/-- Soundness of `fastAllFrozenBelow`: every `Perm.rx` or `Perm.ro` segment in `img.segments`
    lies strictly below `hi`. -/
theorem frozenSegments_below_of_fastAllFrozenBelow {elfBytes : List (BitVec 8)} {img : ElfImage}
    {hi : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastAllFrozenBelow elfBytes hi = true) :
    ∀ reg ∈ img.segments, (reg.perm = Perm.rx ∨ reg.perm = Perm.ro) →
      reg.start.toNat + reg.bytes.length ≤ hi := by
  have hph : ∃ phdr maxEnd,
      parseProgramHeaders elfBytes elfBytes.length (listReadU64LE elfBytes 32)
        (listReadU16LE elfBytes 56 * 56) (listReadU16LE elfBytes 56)
        (elfBytes.drop (listReadU64LE elfBytes 32)) [] 0#64 0 = .ok (img.segments, phdr, maxEnd) := by
    unfold ElfImage.parse at hparse; dsimp only at hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    have ⟨_, hparse⟩ := except_ite_err_ok_sym hparse
    obtain ⟨⟨regs, phdr, maxEnd⟩, h1, hrest⟩ := except_bind_ok_sym hparse
    obtain ⟨_, _, hfinal⟩ := except_bind_ok_sym hrest
    have ⟨_, hfinal⟩ := except_ite_err_ok_sym hfinal
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hfinal
    subst hfinal
    exact ⟨phdr, maxEnd, h1⟩
  obtain ⟨phdr, maxEnd, hph⟩ := hph
  unfold fastAllFrozenBelow at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop] at hcheck
  exact fastCheckFrozenBelow_sound elfBytes (listReadU64LE elfBytes 32)
    (listReadU16LE elfBytes 56 * 56) hi (listReadU16LE elfBytes 56)
    (elfBytes.drop (listReadU64LE elfBytes 32)) [] img.segments 0#64 phdr 0 maxEnd
    (fun _ h => nomatch h) hph hcheck

end

/-! ## Fast Full-`.symtab` Unique Raw & Rust v0 Symbol Checkers (`fastCheckUniqueSym`, `fastCheckRustSym`) -/

private theorem readStrtabCString_isSome_of_last_zero_local :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char),
      0 < rem →
      (s.drop (rem - 1)).head? = some 0#8 →
      ∃ name : String, readStrtabCString rem s acc = some name
  | 0, _, _, hpos, _ => absurd hpos (Nat.lt_irrefl 0)
  | 1, [], _, _, hlast => by simp at hlast
  | 1, b :: bs, acc, _, hlast => by
    simp only [Nat.sub_self, List.drop_zero, List.head?_cons, Option.some.injEq] at hlast
    subst hlast
    exact ⟨String.ofList acc.reverse, by simp [readStrtabCString]⟩
  | k + 2, [], _, _, hlast => by simp at hlast
  | k + 2, b :: bs, acc, _, hlast => by
    unfold readStrtabCString
    by_cases hb : (b == 0#8) = true
    · exact ⟨String.ofList acc.reverse, by simp [hb]⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hlast' : (bs.drop ((k + 1) - 1)).head? = some 0#8 := by
        simpa [Nat.add_sub_cancel, List.drop_succ_cons] using hlast
      exact readStrtabCString_isSome_of_last_zero_local (k + 1) bs (Char.ofNat b.toNat :: acc)
        (Nat.succ_pos k) hlast'

public section

/-- Read a NUL-terminated `.strtab` entry directly into `List Char` without `String` UTF-8
    encoding overhead during kernel reduction. -/
@[expose] def readStrtabChars : Nat → List (BitVec 8) → List Char → Option (List Char)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | rem + 1, b :: bs, acc =>
    if b == 0#8 then some acc.reverse
    else readStrtabChars rem bs (Char.ofNat b.toNat :: acc)

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries (`STB_LOCAL` + `STB_GLOBAL`/`STB_WEAK`),
    confirming that **exactly one** defined `STT_FUNC` entry equals `target` and has
    `st_value = expected`. -/
@[expose] noncomputable def fastFindUniqueSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (target : List (BitVec 8)) (expected : BitVec 64) :
    Nat → List (BitVec 8) → Bool → Bool
  | 0, _, found => found
  | n + 1, sym, found =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        withNat (strSize - stName) fun rem =>
        if cstrMatches rem s target then
          if found then false
          else
            BitVec.ofNat 64 (listReadU64LE sym 8) == expected &&
            fastFindUniqueSymEntry tree strtab strSize target expected n nextSym true
        else if cstrDiffers rem s target then
          fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found
        else
          false
    else
      fastFindUniqueSymEntry tree strtab strSize target expected n nextSym found

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` (across all `STB_LOCAL`,
    `STB_GLOBAL`, and `STB_WEAK` entries) defines **uniquely** one `STT_FUNC` symbol with raw name
    `target` and address `expected`. -/
@[expose] noncomputable def fastCheckUniqueSym (bytes : List (BitVec 8))
    (target : List (BitVec 8)) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shLink ≥ eShnum then false
      else
        withNat (shSize / 24) fun totalEntries =>
        withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
        withNat (listReadU32LE strSh 4) fun strType =>
        withNat (listReadU64LE strSh 24) fun strOffset =>
        withNat (listReadU64LE strSh 32) fun strSize =>
        if strType != 3 || strSize == 0 then false
        else
          withList (fastDropBytes shOffset bytes) fun symtab =>
          withList (fastDropBytes strOffset bytes) fun strtab =>
          match buildTailTree 12 strtab with
          | (tree, _) =>
            if (tailTreeDrop tree strtab (strSize - 1)).head? != some 0#8 then false
            else
              fastFindUniqueSymEntry tree strtab strSize target expected totalEntries symtab false

/-- Fast byte-level scan of all `n` `SHT_SYMTAB` entries (`STB_LOCAL` + `STB_GLOBAL`/`STB_WEAK`),
    confirming that **exactly one** defined `STT_FUNC` entry demangles via
    `Specs.Dsl.demangleRustV0Chars` to `targetChars` with `st_value = expected`. Non-`_R` entries
    are short-circuited in O(1) at the byte level without allocating characters or invoking the
    demangler. -/
@[expose] noncomputable def fastFindRustSymEntry (tree : TailTree) (strtab : List (BitVec 8))
    (strSize : Nat) (targetChars : List Char) (expected : BitVec 64) :
    Nat → List (BitVec 8) → Bool → Bool
  | 0, _, found => found
  | n + 1, sym, found =>
    withList (fastDropBytes 24 sym) fun nextSym =>
    if (listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0 then
      withNat (listReadU32LE sym 0) fun stName =>
      if stName == 0 then
        fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
      else if stName ≥ strSize then
        false
      else
        withList (tailTreeDrop tree strtab stName) fun s =>
        match s with
        | 0x5f#8 :: 0x52#8 :: _ =>
          withNat (strSize - stName) fun rem =>
          match readStrtabChars rem s [] with
          | none => false
          | some cs =>
            if Specs.Dsl.demangleRustV0Chars cs == some targetChars then
              if found then false
              else
                BitVec.ofNat 64 (listReadU64LE sym 8) == expected &&
                fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym true
            else
              fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
        | _ =>
          fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found
    else
      fastFindRustSymEntry tree strtab strSize targetChars expected n nextSym found

/-- Fast kernel checker verifying that `SHT_SYMTAB` in `bytes` (across all `STB_LOCAL`,
    `STB_GLOBAL`, and `STB_WEAK` entries) defines **uniquely** one `STT_FUNC` symbol whose Rust v0
    demangled path (`Specs.Dsl.demangleRustV0`) equals `rustPath` at address `expected`. -/
@[expose] noncomputable def fastCheckRustSym (bytes : List (BitVec 8))
    (rustPath : String) (expected : BitVec 64) : Bool :=
  withNat (listReadU64LE bytes 40) fun eShoff =>
  withNat (listReadU16LE bytes 58) fun eShentsize =>
  withNat (listReadU16LE bytes 60) fun eShnum =>
  if eShnum == 0 || eShentsize != 64 then false
  else
    withList (fastDropBytes eShoff bytes) fun shTable =>
    match fastFindSymtabShdr eShnum shTable with
    | none => false
    | some (shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shLink ≥ eShnum then false
      else
        withNat (shSize / 24) fun totalEntries =>
        withList (fastDropBytes (shLink * 64) shTable) fun strSh =>
        withNat (listReadU32LE strSh 4) fun strType =>
        withNat (listReadU64LE strSh 24) fun strOffset =>
        withNat (listReadU64LE strSh 32) fun strSize =>
        if strType != 3 || strSize == 0 then false
        else
          withList (fastDropBytes shOffset bytes) fun symtab =>
          withList (fastDropBytes strOffset bytes) fun strtab =>
          match buildTailTree 12 strtab with
          | (tree, _) =>
            if (tailTreeDrop tree strtab (strSize - 1)).head? != some 0#8 then false
            else
              withList rustPath.toList fun targetChars =>
              fastFindRustSymEntry tree strtab strSize targetChars expected totalEntries
                symtab false

end

private theorem readStrtabCString_eq_map_chars :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc : List Char),
      readStrtabCString rem s acc = (readStrtabChars rem s acc).map String.ofList
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | rem + 1, b :: bs, acc => by
    unfold readStrtabCString readStrtabChars
    split
    · rfl
    · exact readStrtabCString_eq_map_chars rem bs (Char.ofNat b.toNat :: acc)

private theorem readStrtabChars_prefix_len :
    ∀ (rem : Nat) (s : List (BitVec 8)) (acc cs : List Char),
      readStrtabChars rem s acc = some cs →
      ∃ tail, cs = acc.reverse ++ tail
  | 0, _, _, _, h => by simp [readStrtabChars] at h
  | _ + 1, [], _, _, h => by simp [readStrtabChars] at h
  | rem + 1, b :: bs, acc, cs, h => by
    unfold readStrtabChars at h
    split at h
    · injection h with h; exact ⟨[], by rw [← h, List.append_nil]⟩
    · obtain ⟨tail, ht⟩ := readStrtabChars_prefix_len rem bs (Char.ofNat b.toNat :: acc) cs h
      exact ⟨Char.ofNat b.toNat :: tail, by rw [ht, List.reverse_cons, List.append_assoc]; rfl⟩

private theorem demangleRustV0Chars_of_ne (c0 c1 : Char) (tail : List Char)
    (h : c0 ≠ '_' ∨ c1 ≠ 'R') :
    Specs.Dsl.demangleRustV0Chars (c0 :: c1 :: tail) = none := by
  unfold Specs.Dsl.demangleRustV0Chars
  split
  · next _ _ heq =>
    injection heq with h0 hrest
    injection hrest with h1 _
    rcases h with hne | hne
    · exact absurd h0 hne
    · exact absurd h1 hne
  · rfl

private theorem demangleRustV0_eq_none_of_not_prefix_R {rem : Nat} {s : List (BitVec 8)}
    {name : String}
    (hread : readStrtabCString rem s [] = some name)
    (hnot : ∀ b0 b1 bs, s = b0 :: b1 :: bs → ¬ (b0 = 0x5f#8 ∧ b1 = 0x52#8)) :
    Specs.Dsl.demangleRustV0 name = none := by
  rw [readStrtabCString_eq_map_chars] at hread
  cases hc : readStrtabChars rem s [] with
  | none => rw [hc] at hread; cases hread
  | some cs =>
    rw [hc] at hread
    simp only [Option.map_some, Option.some.injEq] at hread
    subst hread
    unfold Specs.Dsl.demangleRustV0
    rw [String.toList_ofList]
    have hnone : Specs.Dsl.demangleRustV0Chars cs = none := by
      cases rem with
      | zero => simp [readStrtabChars] at hc
      | succ rem1 =>
        cases s with
        | nil => simp [readStrtabChars] at hc
        | cons b0 bs =>
          unfold readStrtabChars at hc
          cases hb0 : (b0 == 0#8) with
          | true =>
            simp only [hb0, ↓reduceIte, List.reverse_nil, Option.some.injEq] at hc
            subst hc; rfl
          | false =>
            simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hc
            cases rem1 with
            | zero => simp [readStrtabChars] at hc
            | succ rem2 =>
              cases bs with
              | nil => simp [readStrtabChars] at hc
              | cons b1 bs' =>
                unfold readStrtabChars at hc
                cases hb1 : (b1 == 0#8) with
                | true =>
                  simp only [hb1, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append,
                    Option.some.injEq] at hc
                  subst hc
                  simp [Specs.Dsl.demangleRustV0Chars]
                | false =>
                  simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hc
                  obtain ⟨tail, ht⟩ := readStrtabChars_prefix_len rem2 bs'
                    [Char.ofNat b1.toNat, Char.ofNat b0.toNat] cs hc
                  simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                    List.cons_append] at ht
                  subst ht
                  have hne := hnot b0 b1 bs' rfl
                  have hchar : Char.ofNat b0.toNat ≠ '_' ∨ Char.ofNat b1.toNat ≠ 'R' := by
                    by_cases h0 : b0 = 0x5f#8
                    · right
                      have h1 : b1 ≠ 0x52#8 := fun h => hne ⟨h0, h⟩
                      intro heq
                      apply h1
                      have hnat : b1.toNat = 0x52 := by
                        have := congrArg Char.toNat heq
                        rw [char_ofNat_toNat_lt256 b1.isLt] at this
                        exact this
                      exact BitVec.eq_of_toNat_eq hnat
                    · left
                      intro heq
                      apply h0
                      have hnat : b0.toNat = 0x5f := by
                        have := congrArg Char.toNat heq
                        rw [char_ofNat_toNat_lt256 b0.isLt] at this
                        exact this
                      exact BitVec.eq_of_toNat_eq hnat
                  exact demangleRustV0Chars_of_ne _ _ tail hchar
    simp [hnone]

private theorem demangleRustV0_ofList_beq_iff (cs : List Char) (rustPath : String) :
    (Specs.Dsl.demangleRustV0 (String.ofList cs) == some rustPath) =
      (Specs.Dsl.demangleRustV0Chars cs == some rustPath.toList) := by
  unfold Specs.Dsl.demangleRustV0
  rw [String.toList_ofList]
  cases h : Specs.Dsl.demangleRustV0Chars cs with
  | none => rfl
  | some out =>
    simp only [Option.map_some]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Option.some.injEq]
    constructor
    · intro heq
      have := congrArg String.toList heq
      simpa only [String.toList_ofList] using this
    · intro heq
      rw [heq, String.ofList_toList]

private theorem fastFindUniqueSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (target : List (BitVec 8)) (expected : BitVec 64)
    (hstr : (strtab.drop (strSize - 1)).head? = some 0#8) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc : List (BitVec 64)),
      ((found = false ∧ acc = []) ∨ (found = true ∧ acc = [expected])) →
      fastFindUniqueSymEntry (buildTailTree 12 strtab).1 strtab strSize target expected
        n sym found = true →
      Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
        (fun name => name == String.ofList (target.map (fun b => Char.ofNat b.toNat)))
        n sym acc = some [expected]
  | 0, _, found, acc, hacc, hf => by
    unfold fastFindUniqueSymEntry at hf
    subst hf
    rcases hacc with ⟨hfalse, _⟩ | ⟨_, rfl⟩
    · cases hfalse
    · rfl
  | n + 1, sym, found, acc, hacc, hf => by
    let targetStr := String.ofList (target.map (fun b => Char.ofNat b.toNat))
    unfold fastFindUniqueSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold Specs.Dsl.symtabMatchingFuncAddrs
    dsimp only at hf ⊢
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr n (sym.drop 24)
        found acc hacc hf
    | true =>
      simp only [hc1, ↓reduceIte] at hf ⊢
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hf ⊢
        exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr n (sym.drop 24)
          found acc hacc hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hf ⊢
          cases hmatch : cstrMatches (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target with
          | true =>
            simp only [hmatch, ↓reduceIte] at hf
            have hread := cstrMatches_sound (strSize - listReadU32LE sym 0)
              (strtab.drop (listReadU32LE sym 0)) target [] hmatch
            simp only [List.reverse_nil, List.nil_append] at hread
            rw [hread]
            dsimp only
            simp only [beq_self_eq_true, ↓reduceIte]
            cases found with
            | true => simp at hf
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
              rcases hacc with ⟨_, rfl⟩ | ⟨habs, _⟩
              · rw [hf.1]
                exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr
                  n (sym.drop 24) true [expected] (Or.inr ⟨rfl, rfl⟩) hf.2
              · cases habs
          | false =>
            simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hf
            cases hdiff : cstrDiffers (strSize - listReadU32LE sym 0)
                (strtab.drop (listReadU32LE sym 0)) target with
            | false => simp [hdiff] at hf
            | true =>
              simp only [hdiff, ↓reduceIte] at hf
              have hdrop_last :
                  ((strtab.drop (listReadU32LE sym 0)).drop
                    ((strSize - listReadU32LE sym 0) - 1)).head? = some 0#8 := by
                rw [List.drop_drop,
                  show listReadU32LE sym 0 + (strSize - listReadU32LE sym 0 - 1) = strSize - 1
                    by omega]
                exact hstr
              obtain ⟨name, hread⟩ := readStrtabCString_isSome_of_last_zero_local
                (strSize - listReadU32LE sym 0) (strtab.drop (listReadU32LE sym 0)) []
                (by omega) hdrop_last
              rw [hread]
              have hne : name ≠ targetStr := cstrDiffers_sound hread hdiff
              have hbeq : (name == targetStr) = false := beq_false_of_ne hne
              dsimp only
              change Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
                  (fun name => name == targetStr) n (sym.drop 24)
                  (if (name == targetStr) = true then BitVec.ofNat 64 (listReadU64LE sym 8) :: acc
                   else acc) = some [expected]
              rw [hbeq]
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact fastFindUniqueSymEntry_sound strtab strSize target expected hstr
                n (sym.drop 24) found acc hacc hf

private theorem fastFindRustSymEntry_sound (strtab : List (BitVec 8)) (strSize : Nat)
    (rustPath : String) (expected : BitVec 64)
    (hstr : (strtab.drop (strSize - 1)).head? = some 0#8) :
    ∀ (n : Nat) (sym : List (BitVec 8)) (found : Bool) (acc : List (BitVec 64)),
      ((found = false ∧ acc = []) ∨ (found = true ∧ acc = [expected])) →
      fastFindRustSymEntry (buildTailTree 12 strtab).1 strtab strSize rustPath.toList expected
        n sym found = true →
      Specs.Dsl.symtabMatchingFuncAddrs strtab strSize
        (fun name => Specs.Dsl.demangleRustV0 name == some rustPath)
        n sym acc = some [expected]
  | 0, _, found, acc, hacc, hf => by
    unfold fastFindRustSymEntry at hf
    subst hf
    rcases hacc with ⟨hfalse, _⟩ | ⟨_, rfl⟩
    · cases hfalse
    · rfl
  | n + 1, sym, found, acc, hacc, hf => by
    unfold fastFindRustSymEntry at hf
    simp only [withList_eq, withNat_eq, fastDropBytes_eq_drop, tailTreeDrop_build] at hf
    unfold Specs.Dsl.symtabMatchingFuncAddrs
    dsimp only at hf ⊢
    cases hc1 : ((listGetByte sym 4 &&& 0xf) == 2 && listReadU16LE sym 6 != 0) with
    | false =>
      simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hf ⊢
      exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr n (sym.drop 24)
        found acc hacc hf
    | true =>
      simp only [hc1, ↓reduceIte] at hf ⊢
      cases hc2 : (listReadU32LE sym 0 == 0) with
      | true =>
        simp only [hc2, ↓reduceIte] at hf ⊢
        exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr n (sym.drop 24)
          found acc hacc hf
      | false =>
        simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hf ⊢
        by_cases hge : listReadU32LE sym 0 ≥ strSize
        · simp [hge] at hf
        · simp only [hge, ↓reduceIte] at hf ⊢
          have hdrop_last :
              ((strtab.drop (listReadU32LE sym 0)).drop
                ((strSize - listReadU32LE sym 0) - 1)).head? = some 0#8 := by
            rw [List.drop_drop,
              show listReadU32LE sym 0 + (strSize - listReadU32LE sym 0 - 1) = strSize - 1
                by omega]
            exact hstr
          split at hf
          · next s' hseq =>
            rw [hseq] at hf ⊢
            cases hch : readStrtabChars (strSize - listReadU32LE sym 0)
                (0x5f#8 :: 0x52#8 :: s') [] with
            | none => rw [hch] at hf; cases hf
            | some cs =>
              rw [hch] at hf
              have hread : readStrtabCString (strSize - listReadU32LE sym 0)
                  (0x5f#8 :: 0x52#8 :: s') [] = some (String.ofList cs) := by
                rw [readStrtabCString_eq_map_chars, hch]; rfl
              rw [hread]
              dsimp only
              rw [demangleRustV0_ofList_beq_iff]
              cases hdem : (Specs.Dsl.demangleRustV0Chars cs == some rustPath.toList) with
              | true =>
                simp only [hdem, ↓reduceIte] at hf ⊢
                cases found with
                | true => simp at hf
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf
                  rcases hacc with ⟨_, rfl⟩ | ⟨habs, _⟩
                  · rw [hf.1]
                    exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
                      n (sym.drop 24) true [expected] (Or.inr ⟨rfl, rfl⟩) hf.2
                  · cases habs
              | false =>
                simp only [hdem, Bool.false_eq_true, ↓reduceIte] at hf ⊢
                exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
                  n (sym.drop 24) found acc hacc hf
          · next hnotR =>
            obtain ⟨name, hread⟩ := readStrtabCString_isSome_of_last_zero_local
              (strSize - listReadU32LE sym 0) (strtab.drop (listReadU32LE sym 0)) []
              (by omega) hdrop_last
            rw [hread]
            have hdem_none : Specs.Dsl.demangleRustV0 name = none := by
              refine demangleRustV0_eq_none_of_not_prefix_R hread ?_
              intro b0 b1 bs hseq hpair
              rcases hpair with ⟨rfl, rfl⟩
              exact hnotR bs hseq
            dsimp only
            rw [hdem_none]
            have hneNone : ((none : Option String) == some rustPath) = false := rfl
            rw [hneNone]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact fastFindRustSymEntry_sound strtab strSize rustPath expected hstr
              n (sym.drop 24) found acc hacc hf

private theorem parseSymtab_shdr_bounds {elfBytes : List (BitVec 8)} {img : ElfImage}
    {shOffset shSize shLink shInfo shEntsize : Nat}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hsh0 : (listReadU16LE elfBytes 60 == 0) = false)
    (hshent : (listReadU16LE elfBytes 58 != 64) = false)
    (hfind : findSymtabShdr (listReadU16LE elfBytes 60)
      (elfBytes.drop (listReadU64LE elfBytes 40)) =
      some (shOffset, shSize, shLink, shInfo, shEntsize)) :
    ¬ (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 > elfBytes.length) ∧
    ¬ (shOffset + shSize > elfBytes.length) ∧
    ¬ (listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
        listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
        elfBytes.length) := by
  have hsym := elfImage_parse_symbols hparse
  unfold parseSymtab at hsym
  dsimp only at hsym
  simp only [hsh0, hshent, Bool.false_eq_true, ↓reduceIte] at hsym
  have ⟨h1, hsym⟩ := except_ite_err_ok_sym hsym
  rw [hfind] at hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨h2, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨_, hsym⟩ := except_ite_err_ok_sym hsym
  have ⟨h3, _⟩ := except_ite_err_ok_sym hsym
  exact ⟨h1, h2, h3⟩

public section

/-- Soundness of `fastCheckUniqueSym`: derives
    `Specs.Dsl.findUniqueSymAddr? elfBytes sym = some expected` from
    `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckUniqueSym = true`. -/
theorem findUniqueSymAddr_of_fastCheckUniqueSym {elfBytes : List (BitVec 8)} {img : ElfImage}
    {target : List (BitVec 8)} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckUniqueSym elfBytes target expected = true) :
    Specs.Dsl.findUniqueSymAddr? elfBytes
      (String.ofList (target.map (fun b => Char.ofNat b.toNat))) = some expected := by
  unfold fastCheckUniqueSym at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_local,
    tailTreeDrop_build] at hcheck
  unfold Specs.Dsl.findUniqueSymAddr? Specs.Dsl.findUniqueFuncAddrBy?
  dsimp only at hcheck ⊢
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hsh0] at hcheck
  | false =>
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hsh0, hshent] at hcheck
    | false =>
      simp only [hsh0, hshent, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨shOffset, shSize, shLink, shInfo, shEntsize⟩
        have ⟨hb1, hb2, hb3⟩ := parseSymtab_shdr_bounds hparse hsh0 hshent hfind
        have hb1f : decide (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 >
            elfBytes.length) = false := decide_eq_false hb1
        have hb2f : decide (shOffset + shSize > elfBytes.length) = false := decide_eq_false hb2
        have hb3f : decide (
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
            elfBytes.length) = false := decide_eq_false hb3
        simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
        simp only [hfind] at hcheck
        cases hent : (shEntsize != 24) with
        | true => simp [hent] at hcheck
        | false =>
          cases hmod : (shSize % 24 != 0) with
          | true => simp [hent, hmod] at hcheck
          | false =>
            cases hlink : decide (shLink ≥ listReadU16LE elfBytes 60) with
            | true => simp [hent, hmod, hlink] at hcheck
            | false =>
              simp only [hent, hmod, hb2f, hlink, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte] at hcheck ⊢
              generalize (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) = strSh
                at hb3f hcheck ⊢
              cases hst : (listReadU32LE strSh 4 != 3) with
              | true => rw [hst] at hcheck; simp at hcheck
              | false =>
                cases hssz : (listReadU64LE strSh 32 == 0) with
                | true => rw [hst, hssz] at hcheck; simp at hcheck
                | false =>
                  simp only [hst, hssz, hb3f, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte] at hcheck ⊢
                  cases hlast : (((elfBytes.drop (listReadU64LE strSh 24)).drop
                      (listReadU64LE strSh 32 - 1)).head? != some 0#8) with
                  | true => rw [hlast] at hcheck; simp at hcheck
                  | false =>
                    rw [hlast] at hcheck
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                    have hlastEq : ((elfBytes.drop (listReadU64LE strSh 24)).drop
                        (listReadU64LE strSh 32 - 1)).head? = some 0#8 := by
                      simpa [bne] using hlast
                    rw [fastFindUniqueSymEntry_sound _ _ target expected hlastEq _ _ false []
                      (Or.inl ⟨rfl, rfl⟩) hcheck]

/-- Soundness of `fastCheckRustSym`: derives
    `Specs.Dsl.findRustSymAddr? elfBytes rustPath = some expected` from
    `ElfImage.parse elfBytes = .ok img` and a fast kernel check `fastCheckRustSym = true`. -/
theorem findRustSymAddr_of_fastCheckRustSym {elfBytes : List (BitVec 8)} {img : ElfImage}
    {rustPath : String} {expected : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hcheck : fastCheckRustSym elfBytes rustPath expected = true) :
    Specs.Dsl.findRustSymAddr? elfBytes rustPath = some expected := by
  unfold fastCheckRustSym at hcheck
  simp only [withNat_eq, withList_eq, fastDropBytes_eq_drop, fastFindSymtabShdr_eq_local,
    tailTreeDrop_build] at hcheck
  unfold Specs.Dsl.findRustSymAddr? Specs.Dsl.findUniqueFuncAddrBy?
  dsimp only at hcheck ⊢
  cases hsh0 : (listReadU16LE elfBytes 60 == 0) with
  | true => simp [hsh0] at hcheck
  | false =>
    cases hshent : (listReadU16LE elfBytes 58 != 64) with
    | true => simp [hsh0, hshent] at hcheck
    | false =>
      simp only [hsh0, hshent, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hcheck ⊢
      cases hfind : findSymtabShdr (listReadU16LE elfBytes 60)
          (elfBytes.drop (listReadU64LE elfBytes 40)) with
      | none => simp [hfind] at hcheck
      | some tup =>
        rcases tup with ⟨shOffset, shSize, shLink, shInfo, shEntsize⟩
        have ⟨hb1, hb2, hb3⟩ := parseSymtab_shdr_bounds hparse hsh0 hshent hfind
        have hb1f : decide (listReadU64LE elfBytes 40 + listReadU16LE elfBytes 60 * 64 >
            elfBytes.length) = false := decide_eq_false hb1
        have hb2f : decide (shOffset + shSize > elfBytes.length) = false := decide_eq_false hb2
        have hb3f : decide (
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 24 +
            listReadU64LE ((elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64)) 32 >
            elfBytes.length) = false := decide_eq_false hb3
        simp only [hb1f, Bool.false_eq_true, ↓reduceIte]
        simp only [hfind] at hcheck
        cases hent : (shEntsize != 24) with
        | true => simp [hent] at hcheck
        | false =>
          cases hmod : (shSize % 24 != 0) with
          | true => simp [hent, hmod] at hcheck
          | false =>
            cases hlink : decide (shLink ≥ listReadU16LE elfBytes 60) with
            | true => simp [hent, hmod, hlink] at hcheck
            | false =>
              simp only [hent, hmod, hb2f, hlink, Bool.false_or, Bool.false_eq_true,
                ↓reduceIte] at hcheck ⊢
              generalize (elfBytes.drop (listReadU64LE elfBytes 40)).drop (shLink * 64) = strSh
                at hb3f hcheck ⊢
              cases hst : (listReadU32LE strSh 4 != 3) with
              | true => rw [hst] at hcheck; simp at hcheck
              | false =>
                cases hssz : (listReadU64LE strSh 32 == 0) with
                | true => rw [hst, hssz] at hcheck; simp at hcheck
                | false =>
                  simp only [hst, hssz, hb3f, Bool.false_or, Bool.false_eq_true,
                    ↓reduceIte] at hcheck ⊢
                  cases hlast : (((elfBytes.drop (listReadU64LE strSh 24)).drop
                      (listReadU64LE strSh 32 - 1)).head? != some 0#8) with
                  | true => rw [hlast] at hcheck; simp at hcheck
                  | false =>
                    rw [hlast] at hcheck
                    simp only [Bool.false_eq_true, ↓reduceIte] at hcheck
                    have hlastEq : ((elfBytes.drop (listReadU64LE strSh 24)).drop
                        (listReadU64LE strSh 32 - 1)).head? = some 0#8 := by
                      simpa [bne] using hlast
                    rw [fastFindRustSymEntry_sound _ _ rustPath expected hlastEq _ _ false []
                      (Or.inl ⟨rfl, rfl⟩) hcheck]

end

end AtomSep.DslBridge
