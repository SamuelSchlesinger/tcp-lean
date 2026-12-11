/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import Arm64.Trusted.Surface.IncludeBytes

/-!
# `impl/rust` — AtomSep.ObjLink Atoms

- **Crate directory**: `impl/rust/build` (../build.sh sha256:5c509e251e741922, ../Cargo.toml sha256:f9370c34ce038697, ../src/lib.rs sha256:55b03fb345e9202d)
- **Native compiler**: zig 0.16.0 (`zig cc`)
- **Object `tcprs.o` (prebuilt)**: prebuilt `tcprs.o` (1072 bytes, sha256 7a365629303a4296a5a2e6f04d134dda327c0f14860e07ae15d157d1eb4e4e55); 2 sections (`.text`, `.text.tcp_exec`), 5 symbols, 0 relocations
- **Compile flags (CFLAGS)**: `-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident`
- **Externs**: 0 functions, 0 objects, 0 TLS; definitions looked up in 0 dependency rlibs and 0 sysroot rlibs
- **Toolchain**: rustc 1.98.1 (48a229cea 2026-09-01) / binary: rustc / commit-hash: 48a229ceaefd4985c50990b14116b6d856af0985 / commit-date: 2026-09-01 / host: x86_64-unknown-linux-gnu / release: 1.98.1 / LLVM version: 22.1.8
- **Exporter (TCB)**: `tools/rust-obj2lean/src/{trusted_common,trusted_extractor}` sha256 9c1a9d2507b400e5a266ba1314cde1051e57eb680b7ff31acbd4897f5d627ea1
- **Translation config**: `../../impl/rust/build/translation.toml` sha256 7f3c89375f4776a1d3f68060eafdb6c37e0a787c393647c9cf65c19a3f3e9f39
- **Command (build script `../build.sh`)**: `CC='zig cc' CXX='zig c++' AR='zig ar' RANLIB='zig ranlib' CFLAGS='-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident' CXXFLAGS='-target aarch64-linux-musl -mcpu=generic -O2 -g0 -fno-pic -fno-pie -fno-stack-protector -fno-asynchronous-unwind-tables -fno-unwind-tables -fno-vectorize -fno-slp-vectorize -fno-jump-tables -fno-common -ffunction-sections -fdata-sections -fno-ident -std=c++17 -fno-exceptions -fno-rtti -fno-threadsafe-statics -fno-c++-static-destructors -fno-aligned-allocation' sh ../build.sh`
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace TcpImpl

@[expose] def tcprs_text_s0AtomId : AtomSep.ObjLink.AtomId := ⟨"tcprs", 0⟩
@[expose] def tcp_execAtomId : AtomSep.ObjLink.AtomId := ⟨"tcprs", 1⟩

@[expose] def tcprs_text_s0Atom : AtomSep.ObjLink.CodeAtom :=
  { id := tcprs_text_s0AtomId
    debugName := ".text"
    align := 4
    bytes := []
    relocs := []  }

@[expose] def tcp_execAtom : AtomSep.ObjLink.CodeAtom :=
  { id := tcp_execAtomId
    debugName := ".text.tcp_exec"
    align := 4
    bytes := include_bytes% "Atoms.bin" 0 284
    relocs := []  }

@[expose] def tcp_execExport : AtomSep.ObjLink.ExportDef :=
  { name := "tcp_exec", atom := tcp_execAtomId, offset := 0, weak := false }

end TcpImpl
end
