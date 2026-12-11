/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

/-!
# Pure Lean Rust v0 Symbol Demangler (`Specs.Dsl.RustDemangle`)

- **Role:** Opt-in library specification helper (`Lib::Specs`, `Role::Spec`, `Init`-only, `0`
  `ProofLib` / `Iris` imports, `0` theorems). Isolated via `LIBRARY_SPEC_MODULES`.
- **Purpose:** Implements the RFC 2603 Rust v0 symbol demangler (`demangleRustV0`), producing the
  canonical `{:#}` (alternate / hash-free) output of `rustc-demangle`: crate `StableCrateId`
  hashes, `impl`-block paths/disambiguators, and instantiating-crate suffixes are omitted,
  byte-offset backreferences (`B<base62>_`) are expanded, and ThinLTO `.llvm.<HEX>` suffixes are
  stripped.
- **Fail-closed behavior:** Accepts only `_R`-prefixed RFC 2603 v0 symbols and returns `none` on
  non-v0 names (such as C symbols or legacy `_ZN...` names), malformed syntax, out-of-bounds
  backreferences, or recursion depth exceeding `v0MaxDepth`.
- **Kernel-reduction design:** Fuel-bounded recursors use `@Nat.rec` directly (avoiding `Nat.brecOn`
  course-of-values tuples) and operate purely on `List Char` literals (avoiding kernel `String.toList`
  UTF-8 decoding during internal steps).
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl

/-! ## Character Predicates & Base Conversion Helpers -/

/-- Maximum grammar recursion depth matching `rustc-demangle`'s `MAX_DEPTH`. -/
def v0MaxDepth : Nat := 500

/-- Maximum decoded Punycode identifier length matching `rustc-demangle`'s `SMALL_PUNYCODE_LEN`. -/
def v0MaxPunycodeLen : Nat := 128

/-- Upper bound `2^64` for RFC 2603 `u64` integer checks. -/
def v0U64Limit : Nat := 18446744073709551616

/-- True iff `c` is an ASCII uppercase letter `'A'..'Z'`. -/
def v0IsUpper (c : Char) : Bool :=
  'A' ≤ c && c ≤ 'Z'

/-- True iff `c` is an ASCII lowercase letter `'a'..'z'`. -/
def v0IsLower (c : Char) : Bool :=
  'a' ≤ c && c ≤ 'z'

/-- True iff `c` is an allowed ThinLTO `.llvm.` suffix character (`0-9`, `A-F`, `@`). -/
def v0IsLlvmHex (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('A' ≤ c && c ≤ 'F') || c == '@'

/-- True iff `c` is ASCII alphanumeric or ASCII punctuation (`0x21..=0x7E`), matching
    `rustc-demangle`'s `is_symbol_like` predicate for trailing `.suffix` words. -/
def v0IsSymbolLike (c : Char) : Bool :=
  0x21 ≤ c.toNat && c.toNat ≤ 0x7E

/-- Decode a decimal digit `'0'..'9'`. -/
def v0Digit10? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- Decode a lowercase hexadecimal nibble `'0'..'9' | 'a'..'f'`. -/
def v0HexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else none

/-- Decode an RFC 2603 base-62 digit (`0-9` → `0..9`, `a-z` → `10..35`, `A-Z` → `36..61`). -/
def v0Digit62? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'z' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'Z' then some (36 + (c.toNat - 'A'.toNat))
  else none

/-- Render a natural number in base 10 via `@Nat.rec` (`fuel` digits). -/
def v0NatToDecAux : Nat → Nat → List Char → List Char :=
  @Nat.rec (fun _ => Nat → List Char → List Char)
    (fun _ acc => acc)
    (fun _ ih n acc =>
      let d := Char.ofNat ('0'.toNat + (n % 10))
      if n < 10 then d :: acc
      else ih (n / 10) (d :: acc))

/-- Render a `Nat` (`< 10^32`) as decimal characters. -/
def v0NatToDec (n : Nat) : List Char :=
  v0NatToDecAux 32 n []

/-- Render a nibble `0..15` as lowercase hex. -/
def v0HexChar (d : Nat) : Char :=
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

/-- Render a natural number in lowercase base 16 via `@Nat.rec`. -/
def v0NatToHexAux : Nat → Nat → List Char → List Char :=
  @Nat.rec (fun _ => Nat → List Char → List Char)
    (fun _ acc => acc)
    (fun _ ih n acc =>
      let d := v0HexChar (n % 16)
      if n < 16 then d :: acc
      else ih (n / 16) (d :: acc))

/-- Render a `Nat` (`< 16^16`) as lowercase hexadecimal characters. -/
def v0NatToHex (n : Nat) : List Char :=
  v0NatToHexAux 16 n []

/-- Match the `"llvm."` tail immediately following `'.'`. -/
def v0MatchLlvmTail : List Char → Option (List Char)
  | 'l' :: 'l' :: 'v' :: 'm' :: '.' :: rest => some rest
  | _ => none

/-- Strip a trailing ThinLTO `.llvm.<HEX/@>` suffix (matching `rustc-demangle`'s first-match
    `.llvm.` rule). Uses single-element recursion to avoid multi-element `List.brecOn`. -/
def v0StripLlvmSuffix : List Char → List Char
  | [] => []
  | c :: cs =>
    if c == '.' then
      match v0MatchLlvmTail cs with
      | some rest => if rest.all v0IsLlvmHex then [] else c :: cs
      | none => c :: v0StripLlvmSuffix cs
    else c :: v0StripLlvmSuffix cs

/-! ## Punycode (RFC 3492) & Const-String Decoding -/

/-- Insert `c` at 0-based index `idx` in `xs`. -/
def v0InsertAt : Nat → Char → List Char → List Char :=
  @Nat.rec (fun _ => Char → List Char → List Char)
    (fun c xs => c :: xs)
    (fun _ ih c xs =>
      match xs with
      | [] => [c]
      | x :: rest => x :: ih c rest)

/-- Split a Punycode payload on its last `'_'` into `(ascii, punycode)`. -/
def v0SplitLastUnderscore (cs : List Char) : List Char × List Char :=
  let rec go : List Char → List Char → List Char × List Char
    | [], acc => ([], acc)
    | '_' :: rest, acc => (rest.reverse, acc)
    | c :: rest, acc => go rest (c :: acc)
  go cs.reverse []

/-- Decode one RFC 3492 Punycode delta from `rem`. -/
def v0PunycodeDelta (bias : Nat) :
    List Char → Nat → Nat → Nat → Option (Nat × List Char)
  | [], _, _, _ => none
  | c :: cs, delta, w, k =>
    let d? : Option Nat :=
      if 'a' ≤ c && c ≤ 'z' then some (c.toNat - 'a'.toNat)
      else if '0' ≤ c && c ≤ '9' then some (26 + (c.toNat - '0'.toNat))
      else none
    match d? with
    | none => none
    | some d =>
      let k' := k + 36
      let t :=
        if k' ≤ bias + 1 then 1
        else if k' ≥ bias + 26 then 26
        else k' - bias
      let delta' := delta + d * w
      if delta' ≥ v0U64Limit then none
      else if d < t then some (delta', cs)
      else
        let w' := w * (36 - t)
        if w' ≥ v0U64Limit then none
        else v0PunycodeDelta bias cs delta' w' k'

/-- RFC 3492 bias adaptation step. -/
def v0PunycodeAdapt (delta len : Nat) (first : Bool) : Nat :=
  let d0 := if first then delta / 700 else delta / 2
  let d1 := d0 + d0 / len
  @Nat.rec (fun _ => Nat → Nat → Nat)
    (fun d k => k + (36 * d) / (d + 38))
    (fun _ ih d k => if d > 455 then ih (d / 35) (k + 36) else k + (36 * d) / (d + 38))
    32 d1 0

/-- Decode RFC 3492 Punycode up to `v0MaxPunycodeLen` characters via `@Nat.rec`, returning `none`
    on overflow or invalid input (triggering the `punycode{...}` fallback). -/
def v0PunycodeLoop :
    Nat → List Char → List Char → Nat → Nat → Nat → Nat → Bool → Option (List Char) :=
  @Nat.rec (fun _ => List Char → List Char → Nat → Nat → Nat → Nat → Bool → Option (List Char))
    (fun _ _ _ _ _ _ _ => none)
    (fun _ ih puny out len bias i n first =>
      if len ≥ v0MaxPunycodeLen then none
      else
        match v0PunycodeDelta bias puny 0 1 0 with
        | none => none
        | some (delta, rest) =>
          let len' := len + 1
          let i' := i + delta
          if i' ≥ v0U64Limit then none
          else
            let n' := n + i' / len'
            let idx := i' % len'
            if n' > 0x10FFFF || (0xD800 ≤ n' && n' ≤ 0xDFFF) then none
            else
              let out' := v0InsertAt idx (Char.ofNat n') out
              match rest with
              | [] => some out'
              | _ =>
                let bias' := v0PunycodeAdapt delta len' first
                ih rest out' len' bias' (idx + 1) n' false)

/-- Render an RFC 2603 Punycode identifier matching `rustc-demangle`'s `Ident::fmt`. -/
def v0DecodePunycodeIdent (ascii puny : List Char) : List Char :=
  let decoded? :=
    if puny.isEmpty || ascii.length > v0MaxPunycodeLen then none
    else v0PunycodeLoop v0MaxPunycodeLen puny ascii ascii.length 72 0 0x80 true
  match decoded? with
  | some cs => cs
  | none =>
    let body := if ascii.isEmpty then puny else ascii ++ ['-'] ++ puny
    ['p', 'u', 'n', 'y', 'c', 'o', 'd', 'e', '{'] ++ body ++ ['}']

/-- Parse hex nibbles into `Option Nat` if they fit in `u64` (stripping leading `'0'`s). -/
def v0HexToU64? (nibbles : List Char) : Option Nat :=
  let trimmed := nibbles.dropWhile (· == '0')
  if trimmed.length > 16 then none
  else
    let rec go : List Char → Nat → Option Nat
      | [], acc => some acc
      | c :: cs, acc =>
        match v0HexNibble? c with
        | some d => go cs (acc * 16 + d)
        | none => none
    go trimmed 0

/-- Convert an even-length list of hex nibbles into bytes (`List Nat`) using single-element
    structural recursion. -/
def v0HexToBytesAux : List Char → Option Nat → List Nat → Option (List Nat)
  | [], none, acc => some acc.reverse
  | [], some _, _ => none
  | c :: cs, none, acc =>
    match v0HexNibble? c with
    | some h => v0HexToBytesAux cs (some h) acc
    | none => none
  | c :: cs, some h, acc =>
    match v0HexNibble? c with
    | some l => v0HexToBytesAux cs none ((h * 16 + l) :: acc)
    | none => none

/-- Convert an even-length list of hex nibbles into bytes (`List Nat`). -/
def v0HexToBytes? (nibbles : List Char) : Option (List Nat) :=
  v0HexToBytesAux nibbles none []

/-- Strictly validate and decode RFC 3629 UTF-8 bytes into Unicode scalar `Char`s via `@Nat.rec`
    (avoiding 4-element `List.brecOn` blowup during kernel reduction). -/
def v0DecodeUtf8Fuel : Nat → List Nat → List Char → Option (List Char) :=
  @Nat.rec (fun _ => List Nat → List Char → Option (List Char))
    (fun bs acc => match bs with | [] => some acc.reverse | _ => none)
    (fun _ ih bs acc =>
      match bs with
      | [] => some acc.reverse
      | b0 :: rest =>
        if b0 ≤ 0x7F then
          ih rest (Char.ofNat b0 :: acc)
        else if 0xC2 ≤ b0 && b0 ≤ 0xDF then
          match rest with
          | b1 :: r1 =>
            if 0x80 ≤ b1 && b1 ≤ 0xBF then
              ih r1 (Char.ofNat ((b0 % 32) * 64 + (b1 % 64)) :: acc)
            else none
          | _ => none
        else if 0xE0 ≤ b0 && b0 ≤ 0xEF then
          match rest with
          | b1 :: b2 :: r2 =>
            let b1Ok :=
              if b0 == 0xE0 then 0xA0 ≤ b1 && b1 ≤ 0xBF
              else if b0 == 0xED then 0x80 ≤ b1 && b1 ≤ 0x9F
              else 0x80 ≤ b1 && b1 ≤ 0xBF
            if b1Ok && 0x80 ≤ b2 && b2 ≤ 0xBF then
              ih r2 (Char.ofNat ((b0 % 16) * 4096 + (b1 % 64) * 64 + (b2 % 64)) :: acc)
            else none
          | _ => none
        else if 0xF0 ≤ b0 && b0 ≤ 0xF4 then
          match rest with
          | b1 :: b2 :: b3 :: r3 =>
            let b1Ok :=
              if b0 == 0xF0 then 0x90 ≤ b1 && b1 ≤ 0xBF
              else if b0 == 0xF4 then 0x80 ≤ b1 && b1 ≤ 0x8F
              else 0x80 ≤ b1 && b1 ≤ 0xBF
            if b1Ok && 0x80 ≤ b2 && b2 ≤ 0xBF && 0x80 ≤ b3 && b3 ≤ 0xBF then
              let cp := (b0 % 8) * 262144 + (b1 % 64) * 4096 + (b2 % 64) * 64 + (b3 % 64)
              ih r3 (Char.ofNat cp :: acc)
            else none
          | _ => none
        else none)

/-- Strictly validate and decode RFC 3629 UTF-8 bytes into Unicode scalar `Char`s. -/
def v0DecodeUtf8? (bs : List Nat) : Option (List Char) :=
  v0DecodeUtf8Fuel bs.length bs []

/-- Escape a single character matching Rust's `char::escape_debug` inside a `quote`-delimited
    character or string literal. -/
def v0EscapeDebugChar (quote c : Char) : List Char :=
  let n := c.toNat
  if c == '\t' then ['\\', 't']
  else if c == '\r' then ['\\', 'r']
  else if c == '\n' then ['\\', 'n']
  else if c == '\\' then ['\\', '\\']
  else if n == 0 then ['\\', '0']
  else if c == '\'' then if quote == '"' then ['\''] else ['\\', '\'']
  else if c == '"' then if quote == '\'' then ['"'] else ['\\', '"']
  else if 0x20 ≤ n && n ≤ 0x7E then [c]
  else if n < 0x20 || n == 0x7F || (0x80 ≤ n && n ≤ 0x9F) then
    ['\\', 'u', '{'] ++ v0NatToHex n ++ ['}']
  else [c]

/-- Render a quoted, debug-escaped sequence of characters. -/
def v0QuoteEscapedChars (quote : Char) (cs : List Char) : List Char :=
  let rec go : List Char → List Char → List Char
    | [], acc => (quote :: acc).reverse
    | c :: rest, acc => go rest (List.reverseAux (v0EscapeDebugChar quote c) acc)
  go cs [quote]

/-! ## RFC 2603 Basic Types & Parser State -/

/-- RFC 2603 single-character primitive type tags (as `List Char` for zero kernel `String.toList`). -/
def v0BasicType? : Char → Option (List Char)
  | 'b' => some ['b', 'o', 'o', 'l']
  | 'c' => some ['c', 'h', 'a', 'r']
  | 'e' => some ['s', 't', 'r']
  | 'u' => some ['(', ')']
  | 'a' => some ['i', '8']
  | 's' => some ['i', '1', '6']
  | 'l' => some ['i', '3', '2']
  | 'x' => some ['i', '6', '4']
  | 'n' => some ['i', '1', '2', '8']
  | 'i' => some ['i', 's', 'i', 'z', 'e']
  | 'h' => some ['u', '8']
  | 't' => some ['u', '1', '6']
  | 'm' => some ['u', '3', '2']
  | 'y' => some ['u', '6', '4']
  | 'o' => some ['u', '1', '2', '8']
  | 'j' => some ['u', 's', 'i', 'z', 'e']
  | 'f' => some ['f', '3', '2']
  | 'd' => some ['f', '6', '4']
  | 'z' => some ['!']
  | 'p' => some ['_']
  | 'v' => some ['.', '.', '.']
  | _ => none

/-- Cursor and output state for RFC 2603 v0 demangling over ASCII character stream `inner`. -/
structure V0State where
  /-- Current byte offset into `inner` (maintained alongside `rem` for O(1) backref checks). -/
  pos : Nat
  /-- Unconsumed suffix `inner.drop pos`. -/
  rem : List Char
  /-- Reversed output character buffer. -/
  out : List Char
  /-- `false` when skipping `impl`-block paths or the instantiating-crate suffix. -/
  printing : Bool
  /-- Number of lifetimes bound by enclosing `for<...>` binders (`G`). -/
  boundLifetimes : Nat

namespace V0State

def emitChar (c : Char) (st : V0State) : V0State :=
  if st.printing then { st with out := c :: st.out } else st

def emitChars (cs : List Char) (st : V0State) : V0State :=
  if st.printing then { st with out := List.reverseAux cs st.out } else st

def eat (c : Char) (st : V0State) : Bool × V0State :=
  match st.rem with
  | c' :: cs =>
    if c' == c then (true, { st with pos := st.pos + 1, rem := cs })
    else (false, st)
  | [] => (false, st)

def next (st : V0State) : Option (Char × V0State) :=
  match st.rem with
  | [] => none
  | c :: cs => some (c, { st with pos := st.pos + 1, rem := cs })

end V0State

/-! ## Low-Level Token Parsers -/

/-- Consume a base-62 integer terminated by `'_'` (`<digits>_` → `base62(digits) + 1`). -/
def v0ParseInt62Loop (acc : Nat) : List Char → Nat → Option (Nat × Nat × List Char)
  | [], _ => none
  | '_' :: cs, pos =>
    if acc + 1 < v0U64Limit then some (acc + 1, pos + 1, cs) else none
  | c :: cs, pos =>
    match v0Digit62? c with
    | none => none
    | some d =>
      let nextAcc := acc * 62 + d
      if nextAcc < v0U64Limit then v0ParseInt62Loop nextAcc cs (pos + 1) else none

/-- Parse an RFC 2603 base-62 integer (`_` → `0`, `<digits>_` → `base62(digits) + 1`). -/
def v0ParseInt62 (st : V0State) : Option (Nat × V0State) :=
  match st.rem with
  | '_' :: cs => some (0, { st with pos := st.pos + 1, rem := cs })
  | _ =>
    match v0ParseInt62Loop 0 st.rem st.pos with
    | some (v, pos', rem') => some (v, { st with pos := pos', rem := rem' })
    | none => none

/-- Parse an optional tag-prefixed base-62 integer (absent → `0`, `<tag><int62>` → `int62 + 1`). -/
def v0ParseOptInt62 (tag : Char) (st : V0State) : Option (Nat × V0State) :=
  match st.rem with
  | c :: cs =>
    if c == tag then
      match v0ParseInt62 { st with pos := st.pos + 1, rem := cs } with
      | some (v, st') => if v + 1 < v0U64Limit then some (v + 1, st') else none
      | none => none
    else some (0, st)
  | [] => some (0, st)

/-- Parse a lowercase hex nibble sequence terminated by `'_'`. -/
def v0ParseHexNibblesLoop (acc : List Char) :
    List Char → Nat → Option (List Char × Nat × List Char)
  | [], _ => none
  | '_' :: cs, pos => some (acc.reverse, pos + 1, cs)
  | c :: cs, pos =>
    match v0HexNibble? c with
    | some _ => v0ParseHexNibblesLoop (c :: acc) cs (pos + 1)
    | none => none

/-- Parse a `'_'`-terminated sequence of lowercase hex nibbles. -/
def v0ParseHexNibbles (st : V0State) : Option (List Char × V0State) :=
  match v0ParseHexNibblesLoop [] st.rem st.pos with
  | some (nibbles, pos', rem') => some (nibbles, { st with pos := pos', rem := rem' })
  | none => none

/-- Consume decimal digits up to `limit`. -/
def v0ParseDecLoop (limit acc : Nat) : List Char → Nat → Option (Nat × Nat × List Char)
  | [], pos => some (acc, pos, [])
  | c :: cs, pos =>
    match v0Digit10? c with
    | none => some (acc, pos, c :: cs)
    | some d =>
      let nextAcc := acc * 10 + d
      if nextAcc ≤ limit then v0ParseDecLoop limit nextAcc cs (pos + 1) else none

/-- Take exactly `n` characters from `cs` via `@Nat.rec`, failing if `cs` is shorter than `n`. -/
def v0TakeExact : Nat → List Char → List Char → Option (List Char × List Char) :=
  @Nat.rec (fun _ => List Char → List Char → Option (List Char × List Char))
    (fun cs acc => some (acc.reverse, cs))
    (fun _ ih cs acc =>
      match cs with
      | [] => none
      | c :: rest => ih rest (c :: acc))

/-- Parse an RFC 2603 identifier `[u]<dec-len>[_]<bytes>`, returning `(decodedChars, isPunycode)`. -/
def v0ParseIdent (innerLen : Nat) (st : V0State) : Option (List Char × Bool × V0State) := do
  let (isPuny, st1) := st.eat 'u'
  let (d0Char, st2) ← st1.next
  let d0 ← v0Digit10? d0Char
  let (len, st3) ←
    if d0 == 0 then some (0, st2)
    else
      match v0ParseDecLoop innerLen d0 st2.rem st2.pos with
      | some (n, pos', rem') => some (n, { st2 with pos := pos', rem := rem' })
      | none => none
  let (_, st4) := st3.eat '_'
  let (raw, rem') ← v0TakeExact len st4.rem []
  let st5 : V0State := { st4 with pos := st4.pos + len, rem := rem' }
  if isPuny then
    let (ascii, puny) := v0SplitLastUnderscore raw
    if puny.isEmpty then none
    else some (v0DecodePunycodeIdent ascii puny, true, st5)
  else
    some (raw, false, st5)

/-- Format a lifetime index `lt` (`0` → `'_`, `1..` → de Bruijn index into `boundLifetimes`). -/
def v0EmitLifetime (lt : Nat) (st : V0State) : Option V0State :=
  if !st.printing then some st
  else if lt == 0 then some (st.emitChars ['\'', '_'])
  else if lt ≤ st.boundLifetimes then
    let idx := st.boundLifetimes - lt
    if idx < 26 then
      some ((st.emitChar '\'').emitChar (Char.ofNat ('a'.toNat + idx)))
    else
      some ((st.emitChars ['\'', '_']).emitChars (v0NatToDec idx))
  else none

/-- Emit `for<'a, ...> ` for `n` newly bound lifetimes via `@Nat.rec`. -/
def v0EmitBinderHeader : Nat → Bool → V0State → Option V0State :=
  @Nat.rec (fun _ => Bool → V0State → Option V0State)
    (fun _ st => some st)
    (fun _ ih first st => do
      let st1 := if first then st else st.emitChars [',', ' ']
      let st2 := { st1 with boundLifetimes := st1.boundLifetimes + 1 }
      let st3 ← v0EmitLifetime 1 st2
      ih false st3)

/-- Optionally enter a late-bound lifetime binder (`G<int62>`), running `f` in scope. -/
def v0InBinder (f : V0State → Option V0State) (st : V0State) : Option V0State := do
  let (n, st1) ← v0ParseOptInt62 'G' st
  if !st1.printing then
    f st1
  else if n == 0 then
    f st1
  else if n > 1024 then
    none
  else
    let saved := st1.boundLifetimes
    let st2 ← v0EmitBinderHeader n true (st1.emitChars ['f', 'o', 'r', '<'])
    let st3 ← f (st2.emitChars ['>', ' '])
    some { st3 with boundLifetimes := saved }

/-- Parse an `'E'`-terminated list via `@Nat.rec`, returning `(state, count)`. -/
def v0ParseSepList (item : V0State → Option V0State) (sep : List Char) :
    Nat → V0State → Nat → Option (V0State × Nat) :=
  @Nat.rec (fun _ => V0State → Nat → Option (V0State × Nat))
    (fun _ _ => none)
    (fun _ ih st count =>
      let (done, st1) := st.eat 'E'
      if done then some (st1, count)
      else do
        let st2 := if count == 0 then st1 else st1.emitChars sep
        let st3 ← item st2
        ih st3 (count + 1))

/-- Emit an unsigned integer const leaf in `{:#}` alternate mode (no type suffix). -/
def v0ParseConstUint (st : V0State) : Option V0State := do
  let (nibbles, st1) ← v0ParseHexNibbles st
  match v0HexToU64? nibbles with
  | some v => some (st1.emitChars (v0NatToDec v))
  | none => some ((st1.emitChars ['0', 'x']).emitChars nibbles)

/-- Parse and emit a hex-encoded UTF-8 const string literal `"..."`. -/
def v0ParseConstStrLit (st : V0State) : Option V0State := do
  let (nibbles, st1) ← v0ParseHexNibbles st
  let bytes ← v0HexToBytes? nibbles
  let chars ← v0DecodeUtf8? bytes
  some (st1.emitChars (v0QuoteEscapedChars '"' chars))

/-- Parse a backref offset after `'B'` (at byte position `st.pos - 1`), validate `target < sStart`,
    and if `st.printing` evaluate `f` at `inner.drop target` before restoring the outer cursor. -/
def v0RunBackref (inner : List Char) (f : V0State → Option V0State) (st : V0State) :
    Option V0State := do
  let sStart := st.pos - 1
  let (target, stAfter) ← v0ParseInt62 st
  if target ≥ sStart then none
  else if !stAfter.printing then some stAfter
  else
    let stRef : V0State := { stAfter with pos := target, rem := inner.drop target }
    let stDone ← f stRef
    some { stDone with pos := stAfter.pos, rem := stAfter.rem }

/-- Parse `'p'`-prefixed associated-type / associated-const bindings on a `dyn` trait object. -/
def v0ParseDynBindings (innerLen : Nat) (parseTy parseCst : V0State → Option V0State) :
    Nat → V0State → Bool → Option (V0State × Bool) :=
  @Nat.rec (fun _ => V0State → Bool → Option (V0State × Bool))
    (fun _ _ => none)
    (fun _ ih st isOpen =>
      let (hasP, st1) := st.eat 'p'
      if !hasP then some (st1, isOpen)
      else do
        let st2 := if isOpen then st1.emitChars [',', ' '] else st1.emitChar '<'
        let (name, _, st3) ← v0ParseIdent innerLen st2
        let st4 := (st3.emitChars name).emitChars [' ', '=', ' ']
        let (isK, st5) := st4.eat 'K'
        let st6 ← if isK then parseCst st5 else parseTy st5
        ih st6 true)

/-- Parse the `'E'`-terminated tail of an `'O'` or-pattern (`pat1 | pat2 | ...`). -/
def v0ParseOrPatTail (parseP : V0State → Option V0State) : Nat → V0State → Option V0State :=
  @Nat.rec (fun _ => V0State → Option V0State)
    (fun _ => none)
    (fun _ ih st =>
      let (done, st1) := st.eat 'E'
      if done then some st1
      else do
        let st2 ← parseP (st1.emitChars [' ', '|', ' '])
        ih st2)

/-! ## RFC 2603 Grammar Evaluator (`V0Rule`, `v0EvalStep`, `v0Eval`) -/

/-- Non-terminal selector for `@Nat.rec` structural recursion over `depth : Nat`. -/
inductive V0Rule where
  | path (inValue : Bool)
  | genericArg
  | type
  | pathOpenGenerics
  | dynTrait
  | pat
  | const (inValue : Bool)

/-- One non-recursive step of the RFC 2603 grammar evaluator, taking recursive evaluator `ih`. -/
def v0EvalStep (inner : List Char) (innerLen : Nat)
    (ih : V0Rule → V0State → Option (V0State × Bool))
    (rule : V0Rule) (st : V0State) : Option (V0State × Bool) :=
  let run (r : V0Rule) (s : V0State) : Option V0State :=
    (ih r s).map Prod.fst
  match rule with
  | .path inValue => do
    let (tag, st1) ← st.next
    match tag with
    | 'C' => do
      let (_, st2) ← v0ParseOptInt62 's' st1
      let (name, _, st3) ← v0ParseIdent innerLen st2
      some (st3.emitChars name, false)
    | 'N' => do
      let (nsChar, st2) ← st1.next
      let ns? ←
        if v0IsUpper nsChar then some (some nsChar)
        else if v0IsLower nsChar then some none
        else none
      let st3 ← run (.path inValue) st2
      let (dis, st4) ← v0ParseOptInt62 's' st3
      let (name, _, st5) ← v0ParseIdent innerLen st4
      match ns? with
      | some ns =>
        let st6 := st5.emitChars [':', ':', '{']
        let st7 :=
          match ns with
          | 'C' => st6.emitChars ['c', 'l', 'o', 's', 'u', 'r', 'e']
          | 'S' => st6.emitChars ['s', 'h', 'i', 'm']
          | _ => st6.emitChar ns
        let st8 := if name.isEmpty then st7 else (st7.emitChar ':').emitChars name
        some (((st8.emitChar '#').emitChars (v0NatToDec dis)).emitChar '}', false)
      | none =>
        if name.isEmpty then some (st5, false)
        else some ((st5.emitChars [':', ':']).emitChars name, false)
    | 'M' | 'X' | 'Y' => do
      let st2 ←
        if tag == 'Y' then some st1
        else do
          let (_, stA) ← v0ParseOptInt62 's' st1
          let savedPrint := stA.printing
          let stB ← run (.path false) { stA with printing := false }
          some { stB with printing := savedPrint }
      let st3 ← run .type (st2.emitChar '<')
      let st4 ←
        if tag == 'M' then some st3
        else run (.path false) (st3.emitChars [' ', 'a', 's', ' '])
      some (st4.emitChar '>', false)
    | 'I' => do
      let st2 ← run (.path inValue) st1
      let st3 := if inValue then st2.emitChars [':', ':', '<'] else st2.emitChar '<'
      let (st4, _) ←
        v0ParseSepList (run .genericArg) [',', ' '] (innerLen + 1) st3 0
      some (st4.emitChar '>', false)
    | 'B' => do
      let st2 ← v0RunBackref inner (run (.path inValue)) st1
      some (st2, false)
    | _ => none
  | .genericArg =>
    let (isL, st1) := st.eat 'L'
    if isL then do
      let (lt, st2) ← v0ParseInt62 st1
      let st3 ← v0EmitLifetime lt st2
      some (st3, false)
    else
      let (isK, st2) := st.eat 'K'
      if isK then do
        let st3 ← run (.const false) st2
        some (st3, false)
      else do
        let st3 ← run .type st
        some (st3, false)
  | .type => do
    let (isSplat, st0) := st.eat 'w'
    let st0 := if isSplat then st0.emitChars ['#', '[', 's', 'p', 'l', 'a', 't', ']', ' '] else st0
    let (tag, st1) ← st0.next
    match v0BasicType? tag with
    | some ty => some (st1.emitChars ty, false)
    | none =>
      match tag with
      | 'R' | 'Q' => do
        let st2 := st1.emitChar '&'
        let (hasL, st3) := st2.eat 'L'
        let st4 ←
          if hasL then do
            let (lt, stA) ← v0ParseInt62 st3
            if lt != 0 then do
              let stB ← v0EmitLifetime lt stA
              some (stB.emitChar ' ')
            else some stA
          else some st3
        let st5 := if tag == 'Q' then st4.emitChars ['m', 'u', 't', ' '] else st4
        let st6 ← run .type st5
        some (st6, false)
      | 'P' | 'O' => do
        let st2 :=
          if tag == 'P' then st1.emitChars ['*', 'c', 'o', 'n', 's', 't', ' ']
          else st1.emitChars ['*', 'm', 'u', 't', ' ']
        let st3 ← run .type st2
        some (st3, false)
      | 'A' | 'S' => do
        let st2 ← run .type (st1.emitChar '[')
        let st3 ←
          if tag == 'A' then run (.const true) (st2.emitChars [';', ' '])
          else some st2
        some (st3.emitChar ']', false)
      | 'T' => do
        let (st2, count) ←
          v0ParseSepList (run .type) [',', ' '] (innerLen + 1) (st1.emitChar '(') 0
        let st3 := if count == 1 then st2.emitChar ',' else st2
        some (st3.emitChar ')', false)
      | 'F' => do
        let stRes ←
          v0InBinder (fun stB => do
            let (isUnsafe, st2) := stB.eat 'U'
            let (hasAbi, st3) := st2.eat 'K'
            let (abi?, st4) ←
              if hasAbi then
                let (isC, stA) := st3.eat 'C'
                if isC then some (some ['C'], stA)
                else do
                  let (id, isPuny, stB') ← v0ParseIdent innerLen st3
                  if id.isEmpty || isPuny then none
                  else some (some (id.map fun c => if c == '_' then '-' else c), stB')
              else some (none, st3)
            let st5 :=
              if isUnsafe then st4.emitChars ['u', 'n', 's', 'a', 'f', 'e', ' '] else st4
            let st6 :=
              match abi? with
              | some abi =>
                ((st5.emitChars ['e', 'x', 't', 'e', 'r', 'n', ' ', '"']).emitChars abi).emitChars
                  ['"', ' ']
              | none => st5
            let (st7, _) ←
              v0ParseSepList (run .type) [',', ' '] (innerLen + 1)
                (st6.emitChars ['f', 'n', '(']) 0
            let st8 := st7.emitChar ')'
            let (isUnit, st9) := st8.eat 'u'
            if isUnit then some st9
            else run .type (st9.emitChars [' ', '-', '>', ' '])) st1
        some (stRes, false)
      | 'D' => do
        let st2 ←
          v0InBinder (fun stB => do
            let (stT, _) ←
              v0ParseSepList (run .dynTrait) [' ', '+', ' '] (innerLen + 1) stB 0
            some stT) (st1.emitChars ['d', 'y', 'n', ' '])
        let (hasL, st3) := st2.eat 'L'
        if !hasL then none
        else do
          let (lt, st4) ← v0ParseInt62 st3
          let st5 ←
            if lt != 0 then v0EmitLifetime lt (st4.emitChars [' ', '+', ' '])
            else some st4
          some (st5, false)
      | 'B' => do
        let st2 ← v0RunBackref inner (run .type) st1
        some (st2, false)
      | 'W' => do
        let st2 ← run .type st1
        let st3 ← run .pat (st2.emitChars [' ', 'i', 's', ' '])
        some (st3, false)
      | _ => do
        let st2 ← run (.path false) st0
        some (st2, false)
  | .pathOpenGenerics =>
    let (isB, st1) := st.eat 'B'
    if isB then do
      let sStart := st1.pos - 1
      let (target, stAfter) ← v0ParseInt62 st1
      if target ≥ sStart then none
      else if !stAfter.printing then some (stAfter, false)
      else
        let stRef : V0State := { stAfter with pos := target, rem := inner.drop target }
        let (stDone, isOpen) ← ih .pathOpenGenerics stRef
        some ({ stDone with pos := stAfter.pos, rem := stAfter.rem }, isOpen)
    else
      let (isI, st2) := st.eat 'I'
      if isI then do
        let st3 ← run (.path false) st2
        let (st4, _) ←
          v0ParseSepList (run .genericArg) [',', ' '] (innerLen + 1) (st3.emitChar '<') 0
        some (st4, true)
      else do
        let st3 ← run (.path false) st
        some (st3, false)
  | .dynTrait => do
    let (st1, isOpen) ← ih .pathOpenGenerics st
    let (st2, isOpen') ←
      v0ParseDynBindings innerLen (run .type) (run (.const false)) (innerLen + 1) st1 isOpen
    some (if isOpen' then st2.emitChar '>' else st2, false)
  | .pat => do
    let (tag, st1) ← st.next
    match tag with
    | 'R' => do
      let st2 ← run (.const false) st1
      let st3 ← run (.const false) (st2.emitChars ['.', '.', '='])
      some (st3, false)
    | 'O' => do
      let st2 ← run .pat st1
      let st3 ← v0ParseOrPatTail (run .pat) (innerLen + 1) st2
      some (st3, false)
    | 'N' => some (st1.emitChars ['!', 'n', 'u', 'l', 'l'], false)
    | _ => none
  | .const inValue => do
    let (tag, st1) ← st.next
    let openBrace (s : V0State) : V0State := if inValue then s else s.emitChar '{'
    let closeBrace (s : V0State) : V0State := if inValue then s else s.emitChar '}'
    match tag with
    | 'p' => some (st1.emitChar '_', false)
    | 'h' | 't' | 'm' | 'y' | 'o' | 'j' => do
      let st2 ← v0ParseConstUint st1
      some (st2, false)
    | 'a' | 's' | 'l' | 'x' | 'n' | 'i' => do
      let (isNeg, st2) := st1.eat 'n'
      let st3 ← v0ParseConstUint (if isNeg then st2.emitChar '-' else st2)
      some (st3, false)
    | 'b' => do
      let (nibbles, st2) ← v0ParseHexNibbles st1
      match v0HexToU64? nibbles with
      | some 0 => some (st2.emitChars ['f', 'a', 'l', 's', 'e'], false)
      | some 1 => some (st2.emitChars ['t', 'r', 'u', 'e'], false)
      | _ => none
    | 'c' => do
      let (nibbles, st2) ← v0ParseHexNibbles st1
      let v ← v0HexToU64? nibbles
      if v > 0x10FFFF || (0xD800 ≤ v && v ≤ 0xDFFF) then none
      else some (st2.emitChars (v0QuoteEscapedChars '\'' [Char.ofNat v]), false)
    | 'e' => do
      let st2 ← v0ParseConstStrLit ((openBrace st1).emitChar '*')
      some (closeBrace st2, false)
    | 'R' | 'Q' =>
      let (isStr, st2) := if tag == 'R' then st1.eat 'e' else (false, st1)
      if isStr then do
        let st3 ← v0ParseConstStrLit st2
        some (st3, false)
      else do
        let st3 := (openBrace st1).emitChar '&'
        let st4 := if tag == 'Q' then st3.emitChars ['m', 'u', 't', ' '] else st3
        let st5 ← run (.const true) st4
        some (closeBrace st5, false)
    | 'A' => do
      let (st2, _) ←
        v0ParseSepList (run (.const true)) [',', ' '] (innerLen + 1)
          ((openBrace st1).emitChar '[') 0
      some (closeBrace (st2.emitChar ']'), false)
    | 'T' => do
      let (st2, count) ←
        v0ParseSepList (run (.const true)) [',', ' '] (innerLen + 1)
          ((openBrace st1).emitChar '(') 0
      let st3 := if count == 1 then st2.emitChar ',' else st2
      some (closeBrace (st3.emitChar ')'), false)
    | 'V' => do
      let st2 ← run (.path true) (openBrace st1)
      let (kind, st3) ← st2.next
      let st4 ←
        match kind with
        | 'U' => some st3
        | 'T' => do
          let (stA, _) ←
            v0ParseSepList (run (.const true)) [',', ' '] (innerLen + 1)
              (st3.emitChar '(') 0
          some (stA.emitChar ')')
        | 'S' => do
          let (stA, _) ←
            v0ParseSepList (fun stF => do
              let (_, stF1) ← v0ParseOptInt62 's' stF
              let (fname, _, stF2) ← v0ParseIdent innerLen stF1
              run (.const true) ((stF2.emitChars fname).emitChars [':', ' ']))
              [',', ' '] (innerLen + 1) (st3.emitChars [' ', '{', ' ']) 0
          some (stA.emitChars [' ', '}'])
        | _ => none
      some (closeBrace st4, false)
    | 'B' => do
      let st2 ← v0RunBackref inner (run (.const inValue)) st1
      some (st2, false)
    | _ => none

/-- Evaluate one RFC 2603 grammar non-terminal via `@Nat.rec` (O(1) per recursion step in kernel). -/
def v0Eval (inner : List Char) (innerLen : Nat) :
    Nat → V0Rule → V0State → Option (V0State × Bool) :=
  @Nat.rec (fun _ => V0Rule → V0State → Option (V0State × Bool))
    (fun _ _ => none)
    (fun _ ih rule st => v0EvalStep inner innerLen ih rule st)

/-! ## Top-Level Entry Points (`demangleRustV0Chars`, `demangleRustV0`) -/

/-- Demangle an RFC 2603 Rust v0 symbol given as `List Char` into its `{:#}` canonical path
    (`List Char`), or `none` if the input is not a valid `_R`-prefixed Rust v0 symbol. -/
def demangleRustV0Chars : List Char → Option (List Char)
  | '_' :: 'R' :: rest =>
    let inner := v0StripLlvmSuffix rest
    match inner with
    | [] => none
    | c0 :: _ =>
      if !v0IsUpper c0 || !inner.all (fun c => c.toNat < 128) then none
      else
        let innerLen := inner.length
        let init : V0State :=
          { pos := 0, rem := inner, out := [], printing := true, boundLifetimes := 0 }
        match v0Eval inner innerLen v0MaxDepth (.path true) init with
        | none => none
        | some (st1, _) =>
          let st2? : Option V0State :=
            match st1.rem with
            | c :: _ =>
              if v0IsUpper c then
                match v0Eval inner innerLen v0MaxDepth (.path false) { st1 with printing := false } with
                | some (stI, _) => some { stI with printing := true }
                | none => none
              else some st1
            | [] => some st1
          match st2? with
          | none => none
          | some st2 =>
            match st2.rem with
            | [] => some st2.out.reverse
            | '.' :: suf =>
              if suf.all v0IsSymbolLike then
                some (List.reverseAux ('.' :: suf) st2.out).reverse
              else none
            | _ => none
  | _ => none

/-- Demangle an RFC 2603 Rust v0 symbol (`_R...`) into its canonical `{:#}` (hash-free) Rust item
    path matching `rustc-demangle`, or `none` if `s` is not a valid `_R`-prefixed Rust v0 symbol. -/
def demangleRustV0 (s : String) : Option String :=
  (demangleRustV0Chars s.toList).map String.ofList

end Specs.Dsl
