/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Specs.Dsl
import ProofLib.Logic.DslBridge
import ProofLib.Logic.DslSymbolLookup
import ProofLib.Process.FastElf

/-!
# Regression & Soundness Tests for `Specs.Dsl.RustDemangle` & Full-`.symtab` Unique Lookup

Verifies:
1. Kernel-reducible (`rfl`) RFC 2603 Rust v0 demangling (`Specs.Dsl.demangleRustV0`) across inherent
   and trait `impl`s, backreferences, instantiating crates, Punycode UTF-8 identifiers, closures,
   `dyn` trait projections, pattern types, splat, const generics, ThinLTO `.llvm.` suffixes,
   trailing `.0.0` suffixes, and fail-closed rejection of non-`_R` / malformed names.
2. Full-`.symtab` (`STB_LOCAL` + `STB_GLOBAL` + `STB_WEAK`) unique-match lookup
   (`Specs.Dsl.findUniqueSymAddr?`, `Specs.Dsl.findRustSymAddr?`), including fail-closed `none`
   on duplicate raw names and duplicate demangled Rust paths across distinct crate hashes.
3. Soundness of `AtomSep.DslBridge.fastCheckUniqueSym` and `AtomSep.DslBridge.fastCheckRustSym`
   (`findUniqueSymAddr_of_fastCheckUniqueSym`, `findRustSymAddr_of_fastCheckRustSym`) and
   `abiCallOk_to_elfLib_uniqueSubroutineOk` / `abiCallOk_to_elfLib_rustSubroutineOk`.
-/

set_option autoImplicit false

namespace ProofLib.Testing.RustDemangleTests

open Arm64 Arm64.Process AtomSep AtomSep.DslBridge AtomSep.Process Specs.Dsl

/-! ## 1. Pure Kernel `demangleRustV0` Vectors -/

section
set_option maxRecDepth 8192

example :
    demangleRustV0
      "_RNvMs0_NtCsjRxIGG87aor_6aes_kw3kwpINtB5_6AesKwpNtCs3oRaCpcLd3a_3aes6Aes128E8wrap_keyCsehjzaT2p3BK_13aes_kw_rs_cli" =
    some "<aes_kw::kwp::AesKwp<aes::Aes128>>::wrap_key" := rfl

example :
    demangleRustV0
      "_RNvXs8_Cs3oRaCpcLd3a_3aesNtB5_6Aes128NtCslYeCr5GAo2Q_13crypto_common7KeyInit3new" =
    some "<aes::Aes128 as crypto_common::KeyInit>::new" := rfl

example :
    demangleRustV0
      "_RNvXs14_Cs3oRaCpcLd3a_3aesNtB6_6Aes256NtCslYeCr5GAo2Q_13crypto_common7KeyInit3new" =
    some "<aes::Aes256 as crypto_common::KeyInit>::new" := rfl

example : demangleRustV0 "_RNvC6_123foo3bar" = some "123foo::bar" := rfl
example : demangleRustV0 "_RC4f128" = some "f128" := rfl

example :
    demangleRustV0 "_RNqCs4fqI2P2rA04_11utf8_identsu30____7hkackfecea1cbdathfdh9hlq6y" =
    some "utf8_idents::საჭმელად_გემრიელი_სადილი" := rfl

example :
    demangleRustV0 "_RNCNCNgCs6DXkGYLi8lr_2cc5spawn00B5_" =
    some "cc::spawn::{closure#0}::{closure#0}" := rfl

example :
    demangleRustV0
      "_RINbNbCskIICzLVDPPb_5alloc5alloc8box_freeDINbNiB4_5boxed5FnBoxuEp6OutputuEL_ECs1iopQbuBiw2_3std" =
    some "alloc::alloc::box_free::<dyn alloc::boxed::FnBox<(), Output = ()>>" := rfl

example :
    demangleRustV0 "_RMC0DNtC5krate5Traitp1NKj0_EL_" =
    some "<dyn krate::Trait<N = 0>>" := rfl

example : demangleRustV0 "_RMC0WmRm1_m9_" = some "<u32 is 1..=9>" := rfl
example : demangleRustV0 "_RMC0WmORm1_m2_Rm5_m6_E" = some "<u32 is 1..=2 | 5..=6>" := rfl

example :
    demangleRustV0
      "_RNvMNtCs5CcWRJzwAYz_4core6optionINtB2_6OptionFwTlEEuE6unwrapCsiksvdpJ6Jnj_14splat_mangling" =
    some "<core::option::Option<fn(#[splat] (i32,))>>::unwrap" := rfl

example :
    demangleRustV0 "_RMC0INtC8arrayvec8ArrayVechKj7b_E" =
    some "<arrayvec::ArrayVec<u8, 123>>" := rfl

example : demangleRustV0 "_RIC0Kanb_E" = some "::<-11>" := rfl
example : demangleRustV0 "_RIC0Koff00ff00ff00ff00ff_E" = some "::<0xff00ff00ff00ff00ff>" := rfl
example : demangleRustV0 "_RIC0Kb0_E" = some "::<false>" := rfl
example : demangleRustV0 "_RIC0Kb1_E" = some "::<true>" := rfl
example : demangleRustV0 "_RIC0Kc76_E" = some "::<'v'>" := rfl
example : demangleRustV0 "_RIC0KRe616263_E" = some "::<\"abc\">" := rfl
example : demangleRustV0 "_RIC0KAh1_h2_h3_EE" = some "::<{[1, 2, 3]}>" := rfl
example : demangleRustV0 "_RIC0KTj0_EE" = some "::<{(0,)}>" := rfl
example :
    demangleRustV0 "_RIC0KVNvINtNtC4core6option6OptionjE4SomeTj0_EE" =
    some "::<{core::option::Option::<usize>::Some(0)}>" := rfl

example : demangleRustV0 "_RC3foo.llvm.9D1C9369" = some "foo" := rfl
example : demangleRustV0 "_RC3foo.llvm.9D1C9369@@16" = some "foo" := rfl
example :
    demangleRustV0
      "_RNvNtNtNtNtCs92dm3009vxr_4rand4rngs7adapter9reseeding4fork23FORK_HANDLER_REGISTERED.0.0" =
    some "rand::rngs::adapter::reseeding::fork::FORK_HANDLER_REGISTERED.0.0" := rfl

-- Fail-closed negative cases: non-`_R`, C symbols, legacy Rust symbols, malformed syntax
example : demangleRustV0 "main" = none := rfl
example : demangleRustV0 "RC4_set_key" = none := rfl
example : demangleRustV0 "_ZN4testE" = none := rfl
example : demangleRustV0 "_R" = none := rfl
example : demangleRustV0 "_Ra" = none := rfl
example : demangleRustV0 "_RC999foo" = none := rfl
example : demangleRustV0 "_RMC0WmORm1_m2_Rm5_m6_" = none := rfl
example : demangleRustV0 "_RC3foo!bad" = none := rfl

end

/-! ## 2. Synthetic Static ELF64 With `STB_LOCAL`, `STB_GLOBAL`, Rust v0 & Ambiguous Symbols -/

private def u16le (n : Nat) : List (BitVec 8) :=
  [BitVec.ofNat 8 (n % 256), BitVec.ofNat 8 ((n / 256) % 256)]

private def u32le (n : Nat) : List (BitVec 8) :=
  u16le (n % 65536) ++ u16le ((n / 65536) % 65536)

private def u64le (n : Nat) : List (BitVec 8) :=
  u32le (n % 4294967296) ++ u32le ((n / 4294967296) % 4294967296)

private def mkPhdr (pType pFlags pOffset pVaddr pFilesz pMemsz pAlign : Nat) : List (BitVec 8) :=
  u32le pType ++ u32le pFlags ++ u64le pOffset ++ u64le pVaddr ++
  u64le pVaddr ++ u64le pFilesz ++ u64le pMemsz ++ u64le pAlign

private def mkShdr (shName shType shFlags shAddr shOffset shSize shLink shInfo shAlign shEntsize : Nat) :
    List (BitVec 8) :=
  u32le shName ++ u32le shType ++ u64le shFlags ++ u64le shAddr ++
  u64le shOffset ++ u64le shSize ++ u32le shLink ++ u32le shInfo ++
  u64le shAlign ++ u64le shEntsize

private def mkSym (stName stInfo stOther stShndx stValue stSize : Nat) : List (BitVec 8) :=
  u32le stName ++ [BitVec.ofNat 8 stInfo, BitVec.ofNat 8 stOther] ++ u16le stShndx ++
  u64le stValue ++ u64le stSize

private def rawLocalRustSym : String :=
  "_RNvMs0_NtCsjRxIGG87aor_6my_lib3modINtB5_6WidgetNtCs3oRaCpcLd3a_3dep5AlphaE7processCsehjzaT2p3BK_9app_crate"

private def rawGlobalRustSym : String :=
  "_RNvXs8_Cs3oRaCpcLd3a_3depNtB5_5AlphaNtCslYeCr5GAo2Q_5iface4Init3new"

private def rawDupRustSymA : String := "_RNvCs1111_5duplb3foo"
private def rawDupRustSymB : String := "_RNvCs2222_5duplb3foo"

private def strtabEntries : List String :=
  [ "hidden_helper"
  , "dup_static"
  , rawLocalRustSym
  , rawDupRustSymA
  , rawDupRustSymB
  , rawGlobalRustSym
  , "public_c_fn" ]

/-- Concatenate NUL-terminated entries after an initial leading NUL byte. -/
private def buildStrtab (xs : List String) : List (BitVec 8) :=
  [0x00#8] ++ xs.foldr (fun s acc => bytesOfString s ++ [0x00#8] ++ acc) []

/-- Byte offset of the `k`-th entry (0-based) in `buildStrtab strtabEntries`. -/
private def strtabOff : Nat → List String → Nat → Nat
  | 0, _, off => off
  | k + 1, s :: ss, off => strtabOff k ss (off + s.toList.length + 1)
  | _, [], off => off

private def sampleStrtab : List (BitVec 8) := buildStrtab strtabEntries

private def offHidden : Nat := strtabOff 0 strtabEntries 1
private def offDupStatic : Nat := strtabOff 1 strtabEntries 1
private def offLocalRust : Nat := strtabOff 2 strtabEntries 1
private def offDupRustA : Nat := strtabOff 3 strtabEntries 1
private def offDupRustB : Nat := strtabOff 4 strtabEntries 1
private def offGlobalRust : Nat := strtabOff 5 strtabEntries 1
private def offPublicC : Nat := strtabOff 6 strtabEntries 1

/-- `.symtab` with `sh_info = 9` (entries `0..8` are `STB_LOCAL`, `9..10` are `STB_GLOBAL`):
    - 0: null
    - 1: `STB_LOCAL` `STT_FUNC` `hidden_helper` @ `0x401000` (unique)
    - 2: `STB_LOCAL` `STT_FUNC` `dup_static` @ `0x401010` (duplicate #1)
    - 3: `STB_LOCAL` `STT_FUNC` `dup_static` @ `0x401020` (duplicate #2)
    - 4: `STB_LOCAL` `STT_FUNC` `rawLocalRustSym` @ `0x401040` (unique Rust v0 local)
    - 5: `STB_LOCAL` `STT_OBJECT` `rawLocalRustSym` @ `0x402000` (non-func, ignored)
    - 6: `STB_LOCAL` `STT_FUNC` `rawLocalRustSym` `SHN_UNDEF` (undefined, ignored)
    - 7: `STB_LOCAL` `STT_FUNC` `rawDupRustSymA` @ `0x4010c0` (ambiguous Rust #1)
    - 8: `STB_LOCAL` `STT_FUNC` `rawDupRustSymB` @ `0x4010d0` (ambiguous Rust #2)
    - 9: `STB_GLOBAL` `STT_FUNC` `rawGlobalRustSym` @ `0x401080` (unique Rust v0 global)
    - 10: `STB_GLOBAL` `STT_FUNC` `public_c_fn` @ `0x4010f0` (unique global C fn) -/
private def sampleSymtab : List (BitVec 8) :=
  mkSym 0 0 0 0 0 0 ++
  mkSym offHidden 0x02 0 1 0x401000 16 ++
  mkSym offDupStatic 0x02 0 1 0x401010 16 ++
  mkSym offDupStatic 0x02 0 1 0x401020 16 ++
  mkSym offLocalRust 0x02 0 1 0x401040 32 ++
  mkSym offLocalRust 0x01 0 1 0x402000 8 ++
  mkSym offLocalRust 0x02 0 0 0 0 ++
  mkSym offDupRustA 0x02 0 1 0x4010c0 16 ++
  mkSym offDupRustB 0x02 0 1 0x4010d0 16 ++
  mkSym offGlobalRust 0x12 0 1 0x401080 32 ++
  mkSym offPublicC 0x12 0 1 0x4010f0 16

/-- Minimal valid static AArch64 `ET_EXEC` ELF64 carrying `sampleSymtab` and `sampleStrtab`:
    - `0x0000..0x0040`: ELF64 header (`e_entry = 0x401000`, `e_phoff = 64`, `e_phnum = 1`,
      `e_shoff = 0x1000`, `e_shnum = 3`)
    - `0x0040..0x0078`: 1 `PT_LOAD` (`PF_R | PF_X`, `p_offset = 0`, `p_vaddr = 0x401000`,
      `p_filesz = p_memsz = 0x1000`)
    - `0x0078..0x1000`: zero padding (single page)
    - `0x1000..0x10c0`: 3 section headers (0: null, 1: `SHT_SYMTAB`, 2: `SHT_STRTAB`)
    - `0x10c0..`: `sampleSymtab` followed immediately by `sampleStrtab`. -/
private def sampleRustElf : List (BitVec 8) :=
  let shOff : Nat := 0x1000
  let symOff : Nat := shOff + 3 * 64
  let symSize : Nat := sampleSymtab.length
  let strOff : Nat := symOff + symSize
  let strSize : Nat := sampleStrtab.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8] ++
    List.replicate 8 0#8 ++
    u16le 2 ++ u16le 183 ++ u32le 1 ++
    u64le 0x401000 ++ u64le 64 ++ u64le shOff ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 1 ++
    u16le 64 ++ u16le 3 ++ u16le 0
  let phdr := mkPhdr 1 5 0 0x401000 0x1000 0x1000 0x1000
  let pad := List.replicate (0x1000 - (ehdr.length + phdr.length)) 0#8
  let shdrs :=
    mkShdr 0 0 0 0 0 0 0 0 0 0 ++
    mkShdr 0 2 0 0 symOff symSize 2 9 8 24 ++
    mkShdr 0 3 0 0 strOff strSize 0 0 1 0
  ehdr ++ phdr ++ pad ++ shdrs ++ sampleSymtab ++ sampleStrtab

private def sampleRustElfDesc : FastElfDesc :=
  { entry := 0x401000#64
    phdrVaddr := 0x401040#64
    phent := 56
    phnum := 1
    segments :=
      [ { start := 0x401000#64, perm := Perm.rx, regionSize := 0x1000,
          fileStart := 0, fileLen := 0x1000, padLen := 0, nonAnonLen := 0x1000 } ]
    brkStart := 0x402000#64 }

/-- Compact ELF64 header + section headers + `.symtab` + `.strtab` (short duplicate symbols,
    no 4 KiB padding) for fast direct kernel `rfl` tests of fail-closed `none` cases. -/
private def miniStrtab : List (BitVec 8) :=
  buildStrtab ["dup", "_RC1a", "_RCs1_1a", "ok"]

private def miniSymtab : List (BitVec 8) :=
  mkSym 0 0 0 0 0 0 ++
  mkSym 1 0x02 0 1 0x401000 8 ++
  mkSym 1 0x02 0 1 0x401010 8 ++
  mkSym 5 0x02 0 1 0x401020 8 ++
  mkSym 11 0x02 0 1 0x401030 8 ++
  mkSym 20 0x12 0 1 0x401040 8

private def miniSymElf : List (BitVec 8) :=
  let shOff : Nat := 64
  let symOff : Nat := shOff + 3 * 64
  let symSize : Nat := miniSymtab.length
  let strOff : Nat := symOff + symSize
  let strSize : Nat := miniStrtab.length
  let ehdr : List (BitVec 8) :=
    [0x7f#8, 0x45#8, 0x4c#8, 0x46#8, 2#8, 1#8, 1#8, 0#8] ++
    List.replicate 8 0#8 ++
    u16le 2 ++ u16le 183 ++ u32le 1 ++
    u64le 0x401000 ++ u64le 0 ++ u64le shOff ++
    u32le 0 ++ u16le 64 ++ u16le 56 ++ u16le 0 ++
    u16le 64 ++ u16le 3 ++ u16le 0
  let shdrs :=
    mkShdr 0 0 0 0 0 0 0 0 0 0 ++
    mkShdr 0 2 0 0 symOff symSize 2 5 8 24 ++
    mkShdr 0 3 0 0 strOff strSize 0 0 1 0
  ehdr ++ shdrs ++ miniSymtab ++ miniStrtab

section
set_option maxRecDepth 65536

private theorem sampleRustElf_fastCheck_ok :
    fastCheckElfDesc sampleRustElf sampleRustElfDesc = true :=
  Eq.refl true

private theorem sampleRustElf_parse :
    ∃ img, ElfImage.parse sampleRustElf = .ok img := by
  obtain ⟨syms, hparse⟩ := ElfImage.exists_parse_of_fastCheckDesc sampleRustElf_fastCheck_ok
  exact ⟨_, hparse⟩

/-! ## 3. Direct & Fast-Checker Soundness Tests on `sampleRustElf` & `miniSymElf` -/

-- Unique STB_LOCAL C function: resolved via `findUniqueSymAddr?` and `fastCheckUniqueSym`.
theorem test_unique_local_c_sym :
    findUniqueSymAddr? sampleRustElf "hidden_helper" = some 0x401000#64 := by
  obtain ⟨img, hparse⟩ := sampleRustElf_parse
  exact findUniqueSymAddr_of_fastCheckUniqueSym hparse (target := bytesOfString "hidden_helper")
    (Eq.refl true)

-- Unique STB_GLOBAL C function: also resolved via `findUniqueSymAddr?`.
theorem test_unique_global_c_sym :
    findUniqueSymAddr? sampleRustElf "public_c_fn" = some 0x4010f0#64 := by
  obtain ⟨img, hparse⟩ := sampleRustElf_parse
  exact findUniqueSymAddr_of_fastCheckUniqueSym hparse (target := bytesOfString "public_c_fn")
    (Eq.refl true)

-- Duplicate STB_LOCAL C static function fails closed (`none` / `false`).
example : findUniqueSymAddr? miniSymElf "dup" = none := rfl
example : findUniqueSymAddr? miniSymElf "ok" = some 0x401040#64 := rfl
example : fastCheckUniqueSym sampleRustElf (bytesOfString "dup_static") 0x401010#64 = false :=
  Eq.refl false

-- Unique STB_LOCAL monomorphized Rust v0 symbol (ignoring STT_OBJECT and SHN_UNDEF collisions).
theorem test_unique_local_rust_sym :
    findRustSymAddr? sampleRustElf "<my_lib::mod::Widget<dep::Alpha>>::process" =
      some 0x401040#64 := by
  obtain ⟨img, hparse⟩ := sampleRustElf_parse
  exact findRustSymAddr_of_fastCheckRustSym hparse (Eq.refl true)

-- Unique STB_GLOBAL Rust v0 trait impl symbol.
theorem test_unique_global_rust_sym :
    findRustSymAddr? sampleRustElf "<dep::Alpha as iface::Init>::new" = some 0x401080#64 := by
  obtain ⟨img, hparse⟩ := sampleRustElf_parse
  exact findRustSymAddr_of_fastCheckRustSym hparse (Eq.refl true)

-- Ambiguous Rust v0 symbol (two distinct crate hashes demangling to `"a"` / `"duplb::foo"`) fails closed.
example : findRustSymAddr? miniSymElf "a" = none := rfl
example : fastCheckRustSym sampleRustElf "duplb::foo" 0x4010c0#64 = false := Eq.refl false

-- Non-Rust and missing symbols return `none`.
example : findRustSymAddr? miniSymElf "ok" = none := rfl
example : findRustSymAddr? miniSymElf "missing" = none := rfl

-- End-to-end `ElfLib.{uniqueSubroutineOk, rustSubroutineOk}` smoke checks.
theorem test_elfLib_unique_and_rust_subroutineOk {α : Type} (spec : Specs.Dsl.Spec α)
    (hsub : ∀ img, ElfImage.parse sampleRustElf = .ok img →
      subroutine_ok (ElfCodeLoaded img) 0x401000#64 spec ∧
      subroutine_ok (ElfCodeLoaded img) 0x401040#64 spec) :
    (ElfLib.mk sampleRustElf).uniqueSubroutineOk "hidden_helper" spec ∧
    (ElfLib.mk sampleRustElf).rustSubroutineOk "<my_lib::mod::Widget<dep::Alpha>>::process" spec := by
  obtain ⟨img, hparse⟩ := sampleRustElf_parse
  obtain ⟨h1, h2⟩ := hsub img hparse
  exact ⟨⟨img, 0x401000#64, hparse, test_unique_local_c_sym, h1⟩,
         ⟨img, 0x401040#64, hparse, test_unique_local_rust_sym, h2⟩⟩

end

end ProofLib.Testing.RustDemangleTests
