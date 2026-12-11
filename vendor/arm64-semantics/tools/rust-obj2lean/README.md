# `rust-obj2lean`

## 1. Introduction

`rust-obj2lean` is the host Rust CLI and library that bridges compiled AArch64 ELF64 relocatable object files (`.o`) and linked static ELF64 executables into fine-grained `AtomSep.ObjLink` atoms and kernel-checked `PT_LOAD` slice witnesses. Given a [`translation.toml`](#translationtoml) configuration for a Rust crate workspace or C library, it:

1. **Orchestrates deterministic AArch64 compilation (`[OUTSIDE TCB]`)**: compiles Rust crates (`cargo rustc --target aarch64-unknown-linux-gnu -- --emit=obj`) or C translation units and static archives (`zig cc -target aarch64-linux-musl` with [`NATIVE_CFLAGS`](#sysroot-objects-sysroot_objects-and-pure-c-libraries-native_objects) including `-ffunction-sections -fdata-sections`) and selects reachable sections from sysroot `.rlib`s (`untrusted_driver/`).
2. **Parses ELF64 `.o` bytes (`[TCB]`)**: parses allocated ELF64 sections, symbol tables, and `RELA` relocations (`trusted_extractor/`, optionally emitting pre-link `<ObjName>ExtractedObj.lean` directly from `.o` bytes) and verifies symbol-collision invariants.
3. **Extracts fine-grained `AtomSep.ObjLink` atoms and ELF64 `PT_LOAD` slice witnesses (`[OUTSIDE TCB]`)**: emits standalone per-section `@[expose] def <ident>Atom : AtomSep.ObjLink.CodeAtom` / `ObjDataAtom` declarations and `ExportDef` entries (`untrusted_atoms/`), and matches surviving atoms in a linked static AArch64 ELF64 binary to emit `LinkPlacement` + `O(|atom|)` `include_bytes%` `checkPhdrSliceCodeAtom` / `checkPhdrSliceRODataAtom` / `checkPhdrBssDataAtom` `by decide` theorems.

Downstream specifications and proofs depend **only** on the individual function, `.rodata` constant, or `.bss` entry atoms they touch, never on monolithic whole-`.o` blobs.

### Module Architecture

By keeping build-driver orchestration (`untrusted_driver/`), fine-grained `AtomSep.ObjLink` atom extraction and ELF64 witness emission (`untrusted_atoms/`), DWARF layout inspection (`untrusted_dwarf/`), and `*Index.json` metadata (`untrusted_index/`) outside the TCB, the Trusted Computing Base (`trusted_common` + `trusted_extractor` + `lib.rs`) is restricted to pure in-memory ELF64 `.o` parsing, symbol disambiguation & collision checking, and pre-link `Obj.ExtractedObj` emission. Unit tests live in separate `tests.rs` files classified as `[testing]` by `tcb-map`:

| Module / File | Trust Role | Responsibility |
| :--- | :--- | :--- |
| [`src/main.rs`](./src/main.rs) | `[OUTSIDE TCB]` (`[infra]`) | Thin binary entry point delegating to `untrusted_driver::pipeline::cli_main`. |
| [`src/lib.rs`](./src/lib.rs) | `[TCB]` (module glue only) | Declares the module tree; contains no logic. |
| [`src/tests.rs`](./src/tests.rs) | `[TEST ONLY]` (`[testing]`) | Crate-level tests: `translation.toml` loading, `--check` diffing, C archive extraction, and `[tcb]` import isolation. |
| [`src/trusted_common/mod.rs`](./src/trusted_common/mod.rs) | **`[TCB]`** | Core relocatable ELF64 & relocation IR (`SecKind`, `RelocType`, `ObjReloc`, `ComdatGroup`, `ObjSection`, `SymSection`, `SymKind`, `SymBind`, `ObjSymbol`, `ObjObject`), `ExternKind`/`ExternDecl`/`Extraction`, `ObjModuleMeta`, `lean_string_lit`, and `sha256_hex`. |
| [`src/trusted_extractor/mod.rs`](./src/trusted_extractor/mod.rs) | **`[TCB]`** | Pure in-memory ELF64 AArch64 `.o` byte parser (`parse_elf_rel`, `parse_object_with`, `parse_c_object`, `Trim`) and symbol disambiguation & collision checks (`disambiguate_symbol_names`, `check_name_collisions`). |
| [`src/trusted_extractor/extracted_obj.rs`](./src/trusted_extractor/extracted_obj.rs) | **`[TCB]`** | Pre-link `<ObjName>ExtractedObj.lean` (`List Obj.ExtractedObj`) and `.bin` sidecar emitter directly from `Extraction::objects` (`--extracted-obj` / `[atoms] emit_extracted_obj = true`). |
| [`src/trusted_extractor/tests.rs`](./src/trusted_extractor/tests.rs) | `[TEST ONLY]` (`[testing]`) | Unit tests for `trusted_extractor` and Q1 extern synthesis. |
| [`src/untrusted_atoms/mod.rs`](./src/untrusted_atoms/mod.rs) | `[OUTSIDE TCB]` (`[proof]`) | Fine-grained `AtomSep.ObjLink` IR (`AtomIdIr`, `TargetRefIr`, `RelocSiteIr`, `CodeAtomIr`, `DataKindIr`, `DataAtomIr`, `ExportDefIr`, `AtomBundle`), `bind_strong_exports`, and `cone` reachability pruning. |
| [`src/untrusted_atoms/aarch64_reloc.rs`](./src/untrusted_atoms/aarch64_reloc.rs) | `[OUTSIDE TCB]` (`[proof]`) | Pure AArch64 instruction/relocation codecs (`NOP`, `patch_reloc_word`, `code_reloc_in_range`, branch/ADRP/ADR/LDR/ADD decoders, `__AArch64AbsLongThunk` 16-byte veneer builder). |
| [`src/untrusted_atoms/extract.rs`](./src/untrusted_atoms/extract.rs) | `[OUTSIDE TCB]` (`[proof]`) | Per-section atom extraction (`extract_atoms`, `extract_atoms_from_objects`) mapping each allocatable section to a `CodeAtomIr` or `DataAtomIr` with `AtomId := ⟨unit, idx⟩`. |
| [`src/untrusted_atoms/emit.rs`](./src/untrusted_atoms/emit.rs) | `[OUTSIDE TCB]` (`[proof]`) | Standalone per-atom Lean emitter (`emit_atoms_module`) with inline byte literals for small atoms and companion `.bin` + `include_bytes%` slices for large atoms. |
| [`src/untrusted_atoms/elf_placement.rs`](./src/untrusted_atoms/elf_placement.rs) | `[OUTSIDE TCB]` (`[proof]`) | ELF64 binary matcher (`match_elf_placement`) and `LinkPlacement` + `PT_LOAD` slice witness emitter (`emit_elf_placement_module`), handling `--gc-sections`, `STB_LOCAL` / anonymous `.rodata` propagation, `>128 MiB` veneers, GOT & `ADRP+ADD -> NOP+ADR` relaxations, undefined weak symbols, and scattered `.bss` globals. |
| [`src/untrusted_atoms/tests.rs`](./src/untrusted_atoms/tests.rs) | `[TEST ONLY]` (`[testing]`) | Unit and end-to-end tests for atom extraction, `bind_strong_exports`, `cone`, synthetic ELF64 veneers/relaxations, `zig cc -Wl,--gc-sections`, and real static ELF binaries. |
| [`src/untrusted_driver/config.rs`](./src/untrusted_driver/config.rs) | `[OUTSIDE TCB]` (`[infra]`) | `clap` CLI (`Cli`, `CommandName`), `translation.toml` serde schema & validator (`load_config`, `load_configs`, `select_configs`, `apply_overrides`), and deterministic compiler flags (`DETERMINISTIC_CODEGEN_FLAGS`, `NATIVE_CFLAGS`). |
| [`src/untrusted_driver/mod.rs`](./src/untrusted_driver/mod.rs) | `[OUTSIDE TCB]` (`[infra]`) | Build driver (`Toolchain`, `build_crate_object`, `extract_native_object`), `[upstream]` git/symlink management, reproducible path remapping (`path_remaps`, `check_no_host_paths`), `.rlib`/`.a` archive unpacking, and `root_section_closure`. |
| [`src/untrusted_driver/externs.rs`](./src/untrusted_driver/externs.rs) | `[OUTSIDE TCB]` (`[infra]`) | Q1 `ExternDecl` synthesis (`needed_externs`, `resolve_externs_with_config`, `check_extern_collisions`) consumed by `snapshot-link` and `spec-oracle`. |
| [`src/untrusted_driver/pipeline.rs`](./src/untrusted_driver/pipeline.rs) | `[OUTSIDE TCB]` (`[infra]`) | Top-level CLI dispatch (`export`, `print-cflags`, `layout`), `generate_config` pipeline sequencing, and `--check` diffing. |
| [`src/untrusted_dwarf/`](./src/untrusted_dwarf/mod.rs) | `[OUTSIDE TCB]` (`[infra]`) | Pure `gimli` DWARF reader (`mod.rs`), `rust-obj2lean layout` subcommand ([`cli.rs`](./src/untrusted_dwarf/cli.rs)), and tests ([`tests.rs`](./src/untrusted_dwarf/tests.rs)). |
| [`src/untrusted_index/mod.rs`](./src/untrusted_index/mod.rs) | `[OUTSIDE TCB]` (`[infra]`) | `*Index.json` symbol/function-index serde schema and `load_symbol_indices` helper used by `spec-coverage` and `untrusted_dwarf`. |

---

## 2. Trusted Components (`[TCB]`)

The `[TCB]` modules (`trusted_common`, `trusted_extractor`, and `lib.rs`) parse in-memory ELF64 `.o` byte slices into `ObjObject` / `Extraction` records, verify defined-symbol collision invariants, and optionally emit pre-link `<ObjName>ExtractedObj.lean` modules (`List Obj.ExtractedObj`) directly from `.o` bytes without invoking a static linker. Both `tcb-map` (`tcb-rust-import`) and [`src/tests.rs`](./src/tests.rs) statically verify that `[TCB]` modules never reference `untrusted_*` modules, `std::process::Command`, `cargo_metadata`, `ArchiveFile`, `root_section_closure`, instruction decoding, or `theorem ` declarations.

### 2.1 `trusted_common` — Core ELF & Relocation IR ([`src/trusted_common/mod.rs`](./src/trusted_common/mod.rs))

- **Section Classification (`SecKind`, `ALLOWED_SHF`, `is_relro_data`)**: Classifies allocated ELF sections (`SHF_ALLOC`, excluding `.eh_frame`) into `Text` (`SHT_PROGBITS`, `SHF_EXECINSTR`, non-writable, non-TLS), `Rodata` (read-only `SHT_PROGBITS`, read-only `SHT_NOTE`, `.data.rel.ro*`, and `SHT_INIT_ARRAY`/`SHT_FINI_ARRAY`/`SHT_PREINIT_ARRAY`), `Data` (writable `SHT_PROGBITS`), `Bss` (writable `SHT_NOBITS`), `Tdata` (`SHF_TLS` `SHT_PROGBITS`), and `Tbss` (`SHF_TLS` `SHT_NOBITS`).
- **AArch64 Relocation IR (`RelocType`, `ObjReloc`)**: Maps raw ELF `R_AARCH64_*` numbers to typed variants (`Call26`, `Jump26`, `Condbr19`, `Tstbr14`, `LdPrelLo19`, `AdrPrelLo21`, `AdrPrelPgHi21`, `AdrPrelPgHi21Nc`, `AddAbsLo12Nc`, `Ldst{8,16,32,64,128}AbsLo12Nc`, `Abs64`, `Abs32`, `Prel64`, `Prel32`, `Plt32`, `AdrGotPage`, `Ld64GotLo12Nc`, `Tlsie*`, `Tlsle*`, `Tlsdesc*`, etc.), preserving unknown codes as `RelocType::Other(u32)` so emitters fail closed.
- **Relocatable Object IR (`ObjSection`, `ObjSymbol`, `ComdatGroup`, `ObjObject`)**: Holds 1-to-1 extracted sections with sorted `ObjReloc`s, symbol table entries (raw mangled `.strtab` names and demangled names), `SHT_GROUP` COMDAT group headers, and raw `.o` bytes for SHA-256 provenance.

### 2.2 `trusted_extractor` — Pure ELF64 `.o` Parser & Collision Checker ([`src/trusted_extractor/mod.rs`](./src/trusted_extractor/mod.rs))

1. **ELF64 Relocatable Object Parsing (`parse_elf_rel`, `parse_object`, `parse_object_with`, `parse_c_object`)**:
   - Enforces little-endian 64-bit ELF (`ELFCLASS64`, `ELFDATA2LSB`) relocatable objects (`ET_REL`) targeting `EM_AARCH64` with a non-empty `SHT_SYMTAB`.
   - Rejects `.gcc_except_table*` unwinding sections, invalid alignments, `SHT_NOBITS` sections carrying relocations, out-of-range symbol indices, and out-of-range section offsets.
   - When an optional `Trim` mask is supplied for a sysroot `.rlib` object, `parse_object_with` fails closed if any kept relocation references a `STB_LOCAL` symbol in a dropped section.
2. **Symbol Disambiguation & Collision Checks (`disambiguate_symbol_names`, `check_name_collisions`)**:
   - Disambiguates distinct `raw_name`s that demangle identically and `STB_LOCAL` symbols (` [<obj_name>]`), then verifies unique defined names across objects.

---

## 3. Untrusted Components (`[OUTSIDE TCB]`)

### 3.1 Fine-Grained `AtomSep.ObjLink` Atom & ELF64 Placement Emitter ([`src/untrusted_atoms/`](./src/untrusted_atoms/mod.rs))

1. **Per-Section Atom Extraction ([`extract.rs`](./src/untrusted_atoms/extract.rs))**:
   - Compiled with `-ffunction-sections -fdata-sections`, each allocatable executable section becomes a standalone `CodeAtomIr` (`AtomSep.ObjLink.CodeAtom`) and each allocatable `.rodata.*` / `.data.rel.ro.*` / `.data.*` / `.bss.*` section becomes a standalone `DataAtomIr` (`AtomSep.ObjLink.ObjDataAtom` with `DataKind` `.rodata`, `.data`, or `.bss`), keyed by collision-free `AtomId := ⟨unit_name, section_idx⟩` (`.tdata`/`.tbss` TLS sections are recorded in `skipped_tls` and skipped cleanly).
   - Relocations targeting `STB_LOCAL` or `STT_SECTION` symbols resolve directly to `TargetRef.atom ⟨unit, sec_idx⟩ (sym_off + addend)`. Relocations targeting global/weak symbols emit `TargetRef.sym raw_name is_weak`, with optional intra-bundle strong binding (`bind_strong_exports`) for non-boundary strong `ExportDef`s and fine-grained export reachability pruning (`AtomBundle::cone`).
2. **Standalone Per-Atom Lean Emission ([`emit.rs`](./src/untrusted_atoms/emit.rs))**:
   - Emits each atom as its own `@[expose] def <ident>Atom` declaration (using inline `[0x...#8, ...]` byte literals up to `inline_bytes_threshold` and companion `<Stem>.bin` + `include_bytes%` slices for larger payloads) plus per-export `@[expose] def <ident>Export : AtomSep.ObjLink.ExportDef` declarations so downstream proofs import and unfold only the exact atoms they touch.
3. **ELF64 Binary Placement & `PT_LOAD` Slice Witness ([`elf_placement.rs`](./src/untrusted_atoms/elf_placement.rs))**:
   - Matches surviving atoms in a linked static AArch64 ELF64 executable (`object::read::elf::ElfFile64`), handling `ld.lld --gc-sections` dead-atom stripping, `STB_LOCAL` / duplicate symbol names and anonymous `.rodata.cst*`/`.L*` pools via relocation-implied address propagation, `__AArch64AbsLongThunk_<sym>` 16-byte veneers and 4-byte `B` trampolines, GOT slots, `GOT -> ADRP+ADD / NOP+ADR` and `ADRP+ADD -> NOP+ADR` linker relaxations, undefined weak symbols (`symAddr = 0`), and scattered/reordered `.bss` globals.
   - Pre-validates exact Rust mirrors of `AtomSep.ObjLink.checkPhdrSliceCodeAtom`, `checkPhdrSliceRODataAtom`, and `checkPhdrBssDataAtom` before emitting `<ObjName>Placement.lean` with `O(header)` + `O(|atom|)` `include_bytes%` slices proved by `decide`.

### 3.2 Build Driver, Config Loader & Extern Synthesis ([`src/untrusted_driver/`](./src/untrusted_driver/mod.rs))

#### External symbols

Undefined symbols of extracted `.o` objects are classified under the Q1 rule (`externs.rs`, used by `snapshot-link` and `spec-oracle`):

- **functions** (`kind := .func`) — referenced by `CALL26`/`JUMP26` or address-taking relocations (`ADRP`/`ADD`, `ABS64`, GOT);
- **data objects** (`kind := .object`) — referenced by load/store or data relocations;
- **TLS** (`kind := .tls`) — referenced by initial-exec TLS relocations (`R_AARCH64_TLSIE_ADR_GOTTPREL_PAGE21` / `R_AARCH64_TLSIE_LD64_GOTTPREL_LO12_NC`).

#### `translation.toml`

```toml
obj_name = "my_lib"
namespace_prefix = "CaseStudies.MyLib"
hashed_inputs = ["Cargo.toml", "Cargo.lock", "src/lib.rs"]

[atoms]
atoms_file = "Generated/MyLibAtoms.lean"
placement_file = "Generated/MyLibPlacement.lean"
elf = "Implementation/build/my_lib.elf"
exports = ["my_lib_init", "my_lib_step"]
bind_strong_exports = true
cone_only = true
```

#### Sysroot objects (`[[sysroot_objects]]`) and pure-C libraries (`[[native_objects]]`)

Each `translation.toml` configures a **Rust** library (`crates` plus optional `[[sysroot_objects]]`), a **pure-C** library (`[native_compiler]` plus `[[native_objects]]`, `c_sources`, `c_objects`, or `c_archives`), or a **mixed Rust + C** library. Native objects are compiled with `NATIVE_CFLAGS` (`untrusted_driver/config.rs`: `-target aarch64-linux-musl -O2 -fno-pic -fno-jump-tables -fno-common -ffunction-sections -fdata-sections`, no unwind tables, stack protector, or auto-vectorization; query via `rust-obj2lean print-cflags`).

---

## 4. Usage

```sh
# Export fine-grained AtomSep.ObjLink atoms (and optional ELF64 placement witness) or verify with --check:
cargo run --release --locked --manifest-path tools/Cargo.toml --bin rust-obj2lean -- \
  --config CaseStudies/<Campaign>/Implementation/translation.toml [--elf <bin>] [--check]

# Print verification-friendly C compiler flags for external build scripts:
cargo run --release --locked --manifest-path tools/Cargo.toml --bin rust-obj2lean -- print-cflags

# Inspect DWARF struct/union layouts:
cargo run --release --locked --manifest-path tools/Cargo.toml --bin rust-obj2lean -- \
  layout <file.o | *Index.json | translation.toml> [NAME_FILTER] [--lean]

# Run the unit and end-to-end test suite:
cargo test --locked --manifest-path tools/Cargo.toml -p rust-obj2lean
```
