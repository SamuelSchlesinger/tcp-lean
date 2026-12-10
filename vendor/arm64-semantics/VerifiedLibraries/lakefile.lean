/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

import Lake
open Lake DSL
open System (FilePath)

open Lean Elab Command in
elab "include_lake_file " rel:str : command => do
  let curDir := (System.FilePath.mk (← read).fileName).parent.getD "."
  let path := curDir / rel.getString
  let src ← IO.FS.readFile path
  let env ← getEnv
  let ictx := Parser.mkInputContext src path.toString
  let mut pstate : Parser.ModuleParserState := {}
  let scope := (← get).scopes.head!
  while !ictx.atEnd pstate.pos do
    let (stx, pstate', msgs) := Parser.parseCommand ictx { env, options := scope.opts } pstate (← get).messages
    modify fun s => { s with messages := msgs }
    pstate := pstate'
    if Parser.isTerminalCommand stx then break
    withReader (fun ctx => { ctx with fileName := path.toString, fileMap := ictx.fileMap }) do
      elabCommandTopLevel stx

include_lake_file "../scripts/LakeExports.lean"

structure SubLibExport where
  subDir : String
  stampName : String
  genModPrefix : String
  specs : Array ExportTargetSpec

def subLibExports : Array SubLibExport := #[
  { subDir := "Musl"
    stampName := "rustExports"
    genModPrefix := "VerifiedLibraries.Musl.Generated"
    specs := #[
      { name := "musl"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslAtoms.lean",
          "Generated/MuslAtoms.bin"
        ] }
    ] },
  { subDir := "MuslRust"
    stampName := "rustExports_musl_rust"
    genModPrefix := "VerifiedLibraries.MuslRust.Generated"
    specs := #[
      { name := "musl_rust"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MuslRustAtoms.lean",
          "Generated/MuslRustAtoms.bin"
        ] }
    ] },
  { subDir := "Mallocng"
    stampName := "rustExports_mallocng"
    genModPrefix := "VerifiedLibraries.Mallocng.Generated"
    specs := #[
      { name := "mallocng"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/MallocngAtoms.lean",
          "Generated/MallocngAtoms.bin"
        ] }
    ] },
  { subDir := "RustStd"
    stampName := "rustExports_rust_std"
    genModPrefix := "VerifiedLibraries.RustStd.Generated"
    specs := #[
      { name := "rust_std"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/RustStdAtoms.lean",
          "Generated/RustStdAtoms.bin"
        ] }
    ] },
  { subDir := "FrcCli"
    stampName := "rustExports_frc_cli"
    genModPrefix := "VerifiedLibraries.FrcCli.Generated"
    specs := #[
      { name := "frc_cli"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh",
          "Implementation/frc_cli.c",
          "Implementation/frc_cli.h",
          "Implementation/frc_subcmds.c",
          "Implementation/frc_cmd_helpers.h",
          "Implementation/frc_cmd_helpers.c",
          "Implementation/frc_handles.h",
          "Implementation/frc_handles.c",
          "Implementation/frc_utf8.h",
          "Implementation/frc_utf8.c"
        ]
        outputs := #[
          "Generated/FrcCliAtoms.lean",
          "Generated/FrcCliAtoms.bin"
        ] }
    ] },
  { subDir := "CxxAbi"
    stampName := "rustExports_cxx_abi"
    genModPrefix := "VerifiedLibraries.CxxAbi.Generated"
    specs := #[
      { name := "cxx_abi"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/cxx_abi.cc"
        ]
        outputs := #[
          "Generated/CxxAbiAtoms.lean"
        ] }
    ] },
  { subDir := "Libcxx"
    stampName := "rustExports_libcxx"
    genModPrefix := "VerifiedLibraries.Libcxx.Generated"
    specs := #[
      { name := "libcxx"
        config := "Implementation/translation.toml"
        inputs := #[
          "Implementation/translation.toml",
          "Implementation/build.sh"
        ]
        outputs := #[
          "Generated/LibcxxAtoms.lean",
          "Generated/LibcxxAtoms.bin"
        ] }
    ] }
]

package «verified-libraries» where
  version := v!"0.1.0"
  srcDir := ".."
  packagesDir := "../.lake/packages"
  leanOptions := standardLeanOptions
  weakLeanArgs := leanMemoryCapArgs
  moreGlobalServerArgs := leanMemoryCapArgs

require arm64 from "../Arm64"
require prooflib from "../ProofLib"

target rustExports pkg : Array FilePath := Job.async do
  setTraceCaption "rustExports"
  let repoRoot := pkg.dir / ".."
  let genRelDir := "Generated"
  let buildDir := pkg.dir / ".lake" / "build"
  let mut allOutFiles : Array FilePath := #[]
  for entry in subLibExports do
    let libDir := pkg.dir / entry.subDir
    let libOutputs := entry.specs.foldl (fun acc s => acc ++ s.outputs) #[]
    let (depTrace, outFiles) ←
      ensureRustExports libDir entry.specs entry.stampName #["none"] repoRoot genRelDir entry.genModPrefix buildDir
    addTrace depTrace
    let (decTrace, decFiles, decRelOutputs) ←
      ensureDecompiles libDir "Proofs/Build/decompile.toml" depTrace entry.stampName repoRoot genRelDir buildDir
    addTrace decTrace
    let knownOutputs := libOutputs ++ decRelOutputs
    cleanupStaleGeneratedFiles (libDir / "Generated") genRelDir knownOutputs
    let outTrace ← computeRelativeFilesTrace libDir s!"outputs:{entry.subDir}" knownOutputs
    addTrace outTrace
    allOutFiles := allOutFiles ++ outFiles ++ decFiles
  return allOutFiles

@[«module_facet»] def generatedInputFacet : ModuleFacetDecl :=
  mkGeneratedInputFacet `VerifiedLibraries.Musl.Generated

lean_lib Generated where
  roots := #[`VerifiedLibraries.Musl.Generated.MuslAtoms,
             `VerifiedLibraries.MuslRust.Generated.MuslRustAtoms,
             `VerifiedLibraries.Mallocng.Generated.MallocngAtoms,
             `VerifiedLibraries.RustStd.Generated.RustStdAtoms,
             `VerifiedLibraries.FrcCli.Generated.FrcCliAtoms,
             `VerifiedLibraries.CxxAbi.Generated.CxxAbiAtoms,
             `VerifiedLibraries.Libcxx.Generated.LibcxxAtoms]
  globs := #[.submodules `VerifiedLibraries.Musl.Generated,
             .submodules `VerifiedLibraries.MuslRust.Generated,
             .submodules `VerifiedLibraries.Mallocng.Generated,
             .submodules `VerifiedLibraries.RustStd.Generated,
             .submodules `VerifiedLibraries.FrcCli.Generated,
             .submodules `VerifiedLibraries.CxxAbi.Generated,
             .submodules `VerifiedLibraries.Libcxx.Generated]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.Musl» where
  roots := #[`VerifiedLibraries.Musl]
  globs := #[.one `VerifiedLibraries.Musl, .submodules `VerifiedLibraries.Musl.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.MuslRust» where
  roots := #[`VerifiedLibraries.MuslRust]
  globs := #[.one `VerifiedLibraries.MuslRust, .submodules `VerifiedLibraries.MuslRust.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.Mallocng» where
  roots := #[`VerifiedLibraries.Mallocng]
  globs := #[.one `VerifiedLibraries.Mallocng, .submodules `VerifiedLibraries.Mallocng.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.RustStd» where
  roots := #[`VerifiedLibraries.RustStd]
  globs := #[.one `VerifiedLibraries.RustStd, .submodules `VerifiedLibraries.RustStd.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.FrcCli» where
  roots := #[`VerifiedLibraries.FrcCli]
  globs := #[.one `VerifiedLibraries.FrcCli, .submodules `VerifiedLibraries.FrcCli.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.CxxAbi» where
  roots := #[`VerifiedLibraries.CxxAbi]
  globs := #[.one `VerifiedLibraries.CxxAbi, .submodules `VerifiedLibraries.CxxAbi.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]

@[default_target]
lean_lib «VerifiedLibraries.Libcxx» where
  roots := #[`VerifiedLibraries.Libcxx]
  globs := #[.one `VerifiedLibraries.Libcxx, .submodules `VerifiedLibraries.Libcxx.Proofs]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩]
