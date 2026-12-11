/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import Specs.Dsl.Core
public import Specs.Dsl.RustDemangle

/-!
# Linux User-Space AArch64 Subroutine Specifications (`Specs.Dsl.Linux`)

- **Role:** Opt-in Linux library specification wrapper (`Lib::Specs`, `Role::Spec`, `0` `ProofLib` /
  `Iris` imports, `0` theorems). Isolated via `LIBRARY_SPEC_MODULES`.
- **Purpose:** Specializes `Specs.Dsl.Core` to Linux user-space `State` and `Program.pureMem`,
  adding Linux entry well-formedness (`WellFormedEntry`: `UserVaMapped ∧ SigStateInv`), the
  Linux `subroutine_ok` judgment (via `subroutine_ok_with .sysv Program.pureMem`), and static ELF64
  library bindings (`ElfCodeLoaded`, `findSymbolAddr?`, `findUniqueSymAddr?`, `findRustSymAddr?`,
  `ElfLib`).
-/

set_option autoImplicit false

@[expose] public section

namespace Specs.Dsl

open Arm64 Arm64.Process
open scoped Specs.Dsl

/-! ## Linux User-Space Entry Well-Formedness (`WellFormedEntry`) -/

/-- Canonical 48-bit user virtual-address mapping invariant: every mapped byte in `m` lies
    strictly below `USER_VA_LIMIT` (`2 ^ 48`). -/
def UserVaMapped (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < USER_VA_LIMIT

/-- Per-thread signal-mask invariant across `.Running` states: every pending signal bit is
    blocked in `s.sigMask`, and at most `SIGABRT_MASK` (`0x20#64`) is ever pending. -/
def SigStateInv (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧
  (s.sigPending &&& ~~~SIGABRT_MASK) = 0#64

/-- Entry well-formedness required for AArch64 Linux user-space execution (`Program.pureMem`):
    canonical 48-bit user virtual addresses (`UserVaMapped s.mem`) and signal-mask invariant
    (`SigStateInv s`). -/
def WellFormedEntry (s : State) : Prop :=
  UserVaMapped s.mem ∧ SigStateInv s

/-! ## Linux Relational Specifications (`Spec`, `subroutine_ok`) -/

/-- Separation-logic specification over Linux `State`, parameterized by logical ghost state `α`. -/
abbrev Spec (α : Type := Unit) : Type := SpecFor LinuxOsState LinuxVmMeta α

/-- Linux specification parameterized by the load (base) address `BitVec 64` of the image. -/
abbrev BaseSpec (α : Type := Unit) : Type := BaseSpecFor LinuxOsState LinuxVmMeta α

/-- Lift either a position-independent `Spec α` or a base-parameterized `BaseSpec α` into a
    `BaseSpec α`. -/
abbrev ToBaseSpec (σ : Type) (α : outParam Type) := ToBaseSpecFor LinuxOsState LinuxVmMeta σ α

/-- Terminal outcome of a Linux subroutine execution from entry state `s0` to final state `sf`
    with caller frame `R` under `AbiPolicy.sysv`. -/
def SubroutineOutcome {α : Type} (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  SubroutineOutcomeWith .sysv spec x R s0 sf

/-- Framed total-correctness Linux AAPCS64 subroutine Hoare triple under `Program.pureMem`:
    specializes `subroutine_ok_with` to `AbiPolicy.sysv`, `Program.pureMem`, and
    `WellFormedEntry`. -/
def subroutine_ok {α : Type} (codeLoaded : Memory → Prop) (entry_pc : BitVec 64)
    (spec : Spec α) : Prop :=
  subroutine_ok_with .sysv Program.pureMem codeLoaded entry_pc spec WellFormedEntry

/-! ## Static ELF64 Code Loading & Symbol Contracts (`ElfCodeLoaded`, `ElfLib`) -/

/-- Every read-execute (`Perm.rx`) and read-only (`Perm.ro`) `PT_LOAD` segment of `img` is mapped
    in memory `m` with matching permissions, `isLazyFree = false`, and exact bytes. -/
def ElfCodeLoaded (img : ElfImage) (m : Memory) : Prop :=
  ∀ reg ∈ img.segments, reg.perm = Perm.rx ∨ reg.perm = Perm.ro →
    ∀ i : Nat, (hi : i < reg.bytes.length) →
      let a := reg.start + BitVec.ofNat 64 i
      m.perm a = some reg.perm ∧ m.isLazyFree a = false ∧ m.read8 a = reg.bytes[i]'hi

/-- Look up the virtual address of defined function symbol `sym` in a parsed `ElfImage`.
    Global/weak definitions take precedence over `STB_LOCAL` entries; names that exist only as
    `STB_LOCAL` at two or more distinct addresses are omitted during parsing and fail closed
    (`none`). -/
def findSymbolAddr? (img : ElfImage) (sym : String) : Option (BitVec 64) :=
  (img.symbols.find? fun p => p.1 == sym).map Prod.snd

/-- Scan `n` 24-byte `SHT_SYMTAB` entries (covering both `STB_LOCAL` and `STB_GLOBAL`/`STB_WEAK`)
    for defined `STT_FUNC` entries (`(st_info &&& 0xf) == 2`, `st_shndx != 0`, `st_name != 0`)
    whose `.strtab` name satisfies `pred`, accumulating all matching `st_value` addresses.
    Returns `none` if any defined `STT_FUNC` entry has an out-of-bounds or unterminated name. -/
def symtabMatchingFuncAddrs (strtab : List (BitVec 8)) (strSize : Nat)
    (pred : String → Bool) :
    Nat → List (BitVec 8) → List (BitVec 64) → Option (List (BitVec 64))
  | 0, _, acc => some acc.reverse
  | n + 1, symBytes, acc =>
    let nextSym := symBytes.drop 24
    if (listGetByte symBytes 4 &&& 0xf) == 2 && listReadU16LE symBytes 6 != 0 then
      let stName := listReadU32LE symBytes 0
      if stName == 0 then
        symtabMatchingFuncAddrs strtab strSize pred n nextSym acc
      else if stName ≥ strSize then
        none
      else
        match readStrtabCString (strSize - stName) (strtab.drop stName) [] with
        | none => none
        | some name =>
          let acc' :=
            if pred name then BitVec.ofNat 64 (listReadU64LE symBytes 8) :: acc
            else acc
          symtabMatchingFuncAddrs strtab strSize pred n nextSym acc'
    else
      symtabMatchingFuncAddrs strtab strSize pred n nextSym acc

/-- Resolve the unique defined `STT_FUNC` symbol across all `SHT_SYMTAB` entries (`STB_LOCAL`,
    `STB_GLOBAL`, `STB_WEAK`) in ELF64 binary `bytes` whose raw `.strtab` name satisfies `pred`.
    Fails closed (`none`) when 0 or ≥2 entries match, or when symbol/string tables are malformed. -/
def findUniqueFuncAddrBy? (bytes : List (BitVec 8)) (pred : String → Bool) :
    Option (BitVec 64) :=
  let fileSize := bytes.length
  let eShoff := listReadU64LE bytes 40
  let eShentsize := listReadU16LE bytes 58
  let eShnum := listReadU16LE bytes 60
  if eShnum == 0 || eShentsize != 64 || eShoff + eShnum * 64 > fileSize then
    none
  else
    let shTable := bytes.drop eShoff
    match findSymtabShdr eShnum shTable with
    | none => none
    | some (shOffset, shSize, shLink, _shInfo, shEntsize) =>
      if shEntsize != 24 || shSize % 24 != 0 || shOffset + shSize > fileSize || shLink ≥ eShnum then
        none
      else
        let totalEntries := shSize / 24
        let strSh := shTable.drop (shLink * 64)
        let strType := listReadU32LE strSh 4
        let strOffset := listReadU64LE strSh 24
        let strSize := listReadU64LE strSh 32
        if strType != 3 || strOffset + strSize > fileSize then
          none
        else
          match symtabMatchingFuncAddrs (bytes.drop strOffset) strSize pred
              totalEntries (bytes.drop shOffset) [] with
          | some [addr] => some addr
          | _ => none

/-- Look up the unique defined `STT_FUNC` symbol with exact raw `.strtab` name `sym` across all
    `SHT_SYMTAB` entries (including `STB_LOCAL` hidden/static functions). Fails closed (`none`)
    when 0 or ≥2 entries match. -/
def findUniqueSymAddr? (bytes : List (BitVec 8)) (sym : String) : Option (BitVec 64) :=
  findUniqueFuncAddrBy? bytes (fun name => name == sym)

/-- Look up the unique defined `STT_FUNC` symbol across all `SHT_SYMTAB` entries (including
    `STB_LOCAL` monomorphized functions) whose RFC 2603 Rust v0 demangled path (`demangleRustV0`,
    matching `rustc-demangle` `{:#}`) equals `rustPath`. Fails closed (`none`) when 0 or ≥2
    entries match. -/
def findRustSymAddr? (bytes : List (BitVec 8)) (rustPath : String) : Option (BitVec 64) :=
  findUniqueFuncAddrBy? bytes (fun name => demangleRustV0 name == some rustPath)

/-- A static AArch64 ELF64 binary viewed as a library of callable symbols. -/
structure ElfLib where
  /-- Raw ELF64 (`ET_EXEC`) bytes (typically embedded via `file_bytes% ... sha256 ...`). -/
  bytes : List (BitVec 8)

namespace ElfLib

/-- Symbol `sym` in `lib` satisfies `spec` (either `Spec α` or `BaseSpec α`, evaluated at
    `img.phdrVaddr` when base-parameterized) under `Program.pureMem`. -/
def subroutineOk {σ α : Type} [ToBaseSpec σ α] (lib : ElfLib) (sym : String) (spec : σ) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findSymbolAddr? img sym = some entry ∧
    subroutine_ok (ElfCodeLoaded img) entry (ToBaseSpecFor.toBaseSpec spec img.phdrVaddr)

/-- Unique raw-name symbol `sym` across all `.symtab` entries (including `STB_LOCAL` hidden/static
    functions) in `lib` satisfies `spec` under `Program.pureMem`. Fails closed if `sym` is missing
    or ambiguous. -/
def uniqueSubroutineOk {σ α : Type} [ToBaseSpec σ α] (lib : ElfLib) (sym : String)
    (spec : σ) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findUniqueSymAddr? lib.bytes sym = some entry ∧
    subroutine_ok (ElfCodeLoaded img) entry (ToBaseSpecFor.toBaseSpec spec img.phdrVaddr)

/-- Unique Rust v0 symbol with canonical `{:#}` demangled path `rustPath` across all `.symtab`
    entries (including `STB_LOCAL` monomorphized functions) in `lib` satisfies `spec` under
    `Program.pureMem`. Fails closed if `rustPath` is missing or ambiguous. -/
def rustSubroutineOk {σ α : Type} [ToBaseSpec σ α] (lib : ElfLib) (rustPath : String)
    (spec : σ) : Prop :=
  ∃ img entry,
    ElfImage.parse lib.bytes = .ok img ∧
    findRustSymAddr? lib.bytes rustPath = some entry ∧
    subroutine_ok (ElfCodeLoaded img) entry (ToBaseSpecFor.toBaseSpec spec img.phdrVaddr)

end ElfLib

end Specs.Dsl
