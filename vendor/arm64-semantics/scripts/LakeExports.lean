/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

/-!
# Shared Lake Export & Memory Policy Helpers (`scripts/LakeExports.lean`)

Included by the root `lakefile.lean` and by per-case-study `CaseStudies/<Lib>/lakefile.lean`
files via `include_lake_file`. Provides:
- `ExportTargetSpec`, `shardOutputs`, `exportToolInputs`, `ensureRustExports`, `ensureDecompiles`:
  incremental `rust-obj2lean` export generation, `.code.bin`/`.data.bin` input trace tracking, and
  TOML-driven out-of-source `arm64-decompile` generation (`Proofs/Build/decompile.toml`).
- `sanitizePackageBuildDir`: evicts out-of-sync `.olean`/`.trace` artifacts.
- `leanMaxMemMb`, `leanMemoryCapArgs`, `standardLeanOptions`: adaptive `-M` memory cap and
  canonical compiler/linter options.
-/

/-- Per-target translation specification for incremental `rust-obj2lean` regeneration. -/
structure ExportTargetSpec where
  name : String
  config : String
  inputs : Array String
  outputs : Array String

/-- Downloads and checksum-verifies the upstream sources under `third_party/`. -/
def fetchUpstreamScript : String := "scripts/fetch-upstream-sources.sh"

/-- Shared `rust-obj2lean` tool inputs, relative to the repository root directory. -/
def exportToolInputs : Array String := #[
  fetchUpstreamScript,
  "tools/Cargo.toml",
  "tools/Cargo.lock",
  "tools/rust-obj2lean/Cargo.toml",
  "tools/rust-obj2lean/src/lib.rs",
  "tools/rust-obj2lean/src/main.rs",
  "tools/rust-obj2lean/src/trusted_common/mod.rs",
  "tools/rust-obj2lean/src/trusted_extractor/mod.rs",
  "tools/rust-obj2lean/src/trusted_extractor/extracted_obj.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/mod.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/aarch64_reloc.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/cxx_demangle.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/extract.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/emit.rs",
  "tools/rust-obj2lean/src/untrusted_atoms/elf_placement.rs",
  "tools/rust-obj2lean/src/untrusted_driver/mod.rs",
  "tools/rust-obj2lean/src/untrusted_driver/config.rs",
  "tools/rust-obj2lean/src/untrusted_driver/externs.rs",
  "tools/rust-obj2lean/src/untrusted_driver/pipeline.rs"
]

/-- Expand a generated lemma module stem into its barrel `.lean` file plus `n` shard `.lean` files. -/
def shardOutputs (stem : String) (n : Nat) : Array String :=
  #[s!"{stem}.lean"] ++ (Array.range n).map (fun i => s!"{stem}Shard{i}.lean")

/-- `rustc --version`, or `none` when `rustc` cannot be run at all. -/
def rustcVersion? : IO (Option String) := do
  try
    let out ← IO.Process.output {cmd := "rustc", args := #["--version"]}
    return if out.exitCode == 0 then some out.stdout.trimAscii.toString else none
  catch _ =>
    return none

/-- Compute a Lake `BuildTrace` for a file relative to `dir` (normalizing `\r\n` to `\n` for UTF-8
text files via `Hash.ofText` and falling back to `computeBinFileHash` for binary files). -/
def computeRelativeFileTrace (dir : FilePath) (rel : String) : IO BuildTrace := do
  let path := dir / rel
  let hash ← match (← IO.FS.readFile path |>.toBaseIO) with
    | .ok text => pure (Hash.ofText text)
    | .error _ => computeBinFileHash path
  let mtime ← getMTime path
  return { caption := rel, hash, mtime }

/-- Compute a Lake `BuildTrace` for an array of files relative to `dir`, grouped under `caption`. -/
def computeRelativeFilesTrace (dir : FilePath) (caption : String) (files : Array String) :
    IO BuildTrace := do
  files.foldlM (init := .nil caption) fun acc rel => do
    return acc.mix (← computeRelativeFileTrace dir rel)

/-- Pure `BuildTrace` for the active `rustc --version` string. -/
def rustcBuildTrace (rustc : String) : BuildTrace :=
  .ofHash (pureHash rustc) s!"rustc: {rustc}"

/-- Normalized value of `RUST_OBJ2LEAN_PERTURB_BYTES` (`"0"` when unset or empty). -/
def perturbBytesEnv : IO String := do
  match ← IO.getEnv "RUST_OBJ2LEAN_PERTURB_BYTES" with
  | some v =>
    let t := v.trimAscii.toString
    return if t.isEmpty then "0" else t
  | none => return "0"

/-- Pure `BuildTrace` for `RUST_OBJ2LEAN_PERTURB_BYTES` when non-zero, mixed into input traces
so switching between normal and perturbed layouts invalidates cached exports. -/
def perturbBuildTrace (perturbBytes : String) : BuildTrace :=
  .ofHash (pureHash s!"RUST_OBJ2LEAN_PERTURB_BYTES={perturbBytes}")
    s!"perturb: {perturbBytes}"

/-- Optional comma- or whitespace-separated list of `ExportTargetSpec.name`s to perturb when
`RUST_OBJ2LEAN_PERTURB_BYTES` is non-zero (`RUST_OBJ2LEAN_PERTURB_TARGETS`). When empty or
unset, all targets in `specs` are perturbed. -/
def perturbTargetsEnv : IO (Array String) := do
  match ← IO.getEnv "RUST_OBJ2LEAN_PERTURB_TARGETS" with
  | some v =>
    let parts := (v.replace "," " ").splitOn " "
    return (parts.filterMap fun p =>
      let t := p.trimAscii.toString
      if t.isEmpty then none else some t).toArray
  | none => return #[]

/--
Run `scripts/fetch-upstream-sources.sh` for `targets` (all default targets when empty) and
return the environment that points `rust-obj2lean` at the verified git checkouts it reports.

The `*_NO_CLONE` variables make `rust-obj2lean` fail rather than fall back to cloning (or to a
`~/sw/<name>` checkout) should a checkout ever not be found, so only verified code is compiled.
-/
def fetchUpstreamSources (repoRoot : FilePath) (targets : Array String) :
    IO (Array (String × Option String)) := do
  let baseEnv : Array (String × Option String) :=
    #[("ZLIB_NO_CLONE", some "1"),
      ("HASHBROWN_NO_CLONE", some "1")]
  if targets == #["none"] then
    return baseEnv
  let out ← IO.Process.output {
    cmd := "bash"
    args := #[(repoRoot / fetchUpstreamScript).toString, "--print-env"] ++ targets
    cwd := repoRoot
  }
  unless out.stderr.isEmpty do IO.eprint out.stderr
  if out.exitCode != 0 then
    throw <| IO.userError <|
      s!"{fetchUpstreamScript} failed with exit code {out.exitCode}: an upstream source " ++
      "could not be downloaded or did not match its pinned SHA-256 checksum (see above)."
  let mut env := baseEnv
  for line in out.stdout.splitOn "\n" do
    match line.splitOn "=" with
    | key :: rest@(_ :: _) => env := env.push (key, some ("=".intercalate rest))
    | _ => pure ()
  return env

/-- Write `content` to a temporary file in `path`'s parent directory, then rename it over `path`
so any hardlink at `path` is unlinked rather than truncated in place. -/
def writeFileAtomic (path : FilePath) (content : String) : IO Unit := do
  if let some parent := path.parent then
    IO.FS.createDirAll parent
  let pid ← IO.Process.getPID
  let tmpPath : FilePath := ⟨s!"{path}.tmp.{pid}"⟩
  removeFileIfExists tmpPath
  try
    IO.FS.writeFile tmpPath content
    IO.FS.rename tmpPath path
  catch e =>
    removeFileIfExists tmpPath
    throw e

/-- Extract relative `<genRelDir>/<Mod>.lean` paths imported by a generated `.lean` file. -/
def generatedImportsOfFile (path : FilePath) (genRelDir : String := "Examples/Generated")
    (genModPrefix : String := "Examples.Generated") : IO (Array String) := do
  unless path.extension == some "lean" && (← path.pathExists) do
    return #[]
  let text ← try IO.FS.readFile path catch _ => return #[]
  let mut out : Array String := #[]
  let pubPfx := s!"public import {genModPrefix}."
  let impPfx := s!"import {genModPrefix}."
  for rawLine in text.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.startsWith "/-!" || line.startsWith "@[" || line.startsWith "namespace " then
      break
    let rest? :=
      if line.startsWith pubPfx then
        some (line.drop pubPfx.length).trimAscii.toString
      else if line.startsWith impPfx then
        some (line.drop impPfx.length).trimAscii.toString
      else
        none
    if let some modSuffix := rest? then
      if !modSuffix.isEmpty then
        let relPath := s!"{genRelDir}/" ++ (modSuffix.replace "." "/") ++ ".lean"
        unless out.contains relPath do
          out := out.push relPath
  return out

/--
Regenerate `specs` outputs unless they are already up to date, returning the Lake `BuildTrace` of
all consumed inputs (`exportToolInputs`, per-target `spec.inputs`, and `rustc --version` when
available) together with the generated output `FilePath`s.

Warm-path behavior:
- Checks `outputsExist` and `inputsExist` (`exportToolInputs` and `spec.inputs`) before calling
  `fetchUpstreamSources`, so warm cached builds never spawn `scripts/fetch-upstream-sources.sh` or
  `cargo` and skip the script's lockfile and auxiliary re-checks on non-tracked upstream trees
  (e.g. `hashbrown` `cmp` when `fetchTargets = #[]`, whose files are not export inputs).
- When `LAKE_TRUST_CACHED_RUST_EXPORTS` is unset, `rustcVersion?` still probes `rustc --version`
  in `IO` for the `rustc` fingerprint; in sandboxes where executing `rustc` is denied (`landrun`),
  the `IO` error is caught before lifting to `JobM` (`rustcOpt = none`), falling back to the
  `.inputs.stamp` fast path.
- All optional `.trace` backfills and empty-`dirtySpecs` top-level trace/stamp self-healing run
  inside `IO`-typed `try ... catch` helpers so read-only subpackage `.lake/build` mounts never lift
  an `IO.Error` into `JobM`.
-/
def ensureRustExports (dir : FilePath) (specs : Array ExportTargetSpec)
    (stampName : String := "rustExports") (fetchTargets : Array String := #[])
    (repoRoot : FilePath := dir) (genRelDir : String := "Examples/Generated")
    (genModPrefix : String := "Examples.Generated")
    (buildDir : FilePath := dir / ".lake" / "build") :
    JobM (BuildTrace × Array FilePath) := do
  let allFilesExist (base : FilePath) (files : Array String) : IO Bool := do
    for rel in files do
      unless ← (base / rel).pathExists do
        return false
    return true
  let allExist (files : Array String) : IO Bool := do
    for output in files do
      let p := dir / output
      unless ← p.pathExists do
        return false
      for imp in (← generatedImportsOfFile p genRelDir genModPrefix) do
        unless ← (dir / imp).pathExists do
          return false
    return true
  let stampMatches (p : FilePath) (expected : String) : IO Bool := do
    if ← p.pathExists then
      let text ← try IO.FS.readFile p catch _ => return false
      return text.trimAscii.toString == expected
    else
      return false
  let traceMatches (p : FilePath) (expected : Hash) : JobM Bool := do
    match (← readTraceFile p) with
    | .ok data => return data.depHash == expected
    | _ => return false
  let allInputsExist : IO Bool := do
    unless ← allFilesExist repoRoot exportToolInputs do
      return false
    for spec in specs do
      unless ← allFilesExist dir spec.inputs do
        return false
    return true
  let allRelOutputs : Array String := specs.foldl (fun acc s => acc ++ s.outputs) #[]
  let allOutputPaths := allRelOutputs.map fun rel => dir / FilePath.mk rel
  let outputsExist ← allExist allRelOutputs
  let inputsExist ← allInputsExist
  -- Fetch and SHA-256-verify upstream sources upfront only when an output or tracked input is
  -- missing on disk, so warm builds with matching stamps do not run `fetch-upstream-sources.sh`.
  let mut upstreamEnv? : Option (Array (String × Option String)) := none
  if !outputsExist || !inputsExist then
    upstreamEnv? := some (← fetchUpstreamSources repoRoot fetchTargets)
  let perturbBytes ← perturbBytesEnv
  let perturbTargets ← perturbTargetsEnv
  let specPerturbBytes (spec : ExportTargetSpec) : String :=
    if perturbBytes != "0" && (perturbTargets.isEmpty || perturbTargets.contains spec.name) then
      perturbBytes
    else
      "0"
  let computeTraces :
      IO (Array (ExportTargetSpec × BuildTrace × BuildTrace × String) × BuildTrace × String) := do
    let baseToolTrace ← computeRelativeFilesTrace repoRoot "rust-obj2lean" exportToolInputs
    let specTraces ← specs.mapM fun spec => do
      let specFilesTrace ← computeRelativeFilesTrace dir s!"inputs:{spec.name}" spec.inputs
      let sp := specPerturbBytes spec
      let specToolTrace := if sp == "0" then
        baseToolTrace
      else
        baseToolTrace.mix (perturbBuildTrace sp)
      let tInputsTrace := (BuildTrace.nil s!"target:{spec.name}").mix specToolTrace |>.mix specFilesTrace
      return (spec, specFilesTrace, tInputsTrace, sp)
    let topToolTrace := if perturbBytes != "0" && perturbTargets.isEmpty then
      baseToolTrace.mix (perturbBuildTrace perturbBytes)
    else
      baseToolTrace
    let inputsTrace := specTraces.foldl (init := (BuildTrace.nil stampName).mix topToolTrace)
      fun acc (spec, specFilesTrace, _, sp) =>
        let acc' := acc.mix specFilesTrace
        if sp != "0" && !perturbTargets.isEmpty then
          acc'.mix (perturbBuildTrace s!"{spec.name}:{sp}")
        else
          acc'
    return (specTraces, inputsTrace, inputsTrace.hash.hex)
  let (specTraces0, inputsTrace0, inputsFp0) ← computeTraces
  let mut specTraces := specTraces0
  let mut inputsTrace := inputsTrace0
  let mut inputsFp := inputsFp0
  let genDir := dir / FilePath.mk genRelDir
  let genInputsStamp := genDir / s!".{stampName}.inputs.stamp"
  let genStamp := genDir / s!".{stampName}.stamp"
  let buildStamp := buildDir / s!"{stampName}.stamp"
  let buildTraceFile := buildDir / s!"{stampName}.trace"
  let trustCached := (← IO.getEnv "LAKE_TRUST_CACHED_RUST_EXPORTS") == some "true"
  let rustcOpt ← if trustCached && outputsExist then pure none else rustcVersion?
  -- Catch filesystem errors inside `IO` before `MonadLift IO JobM` can log an error to the job.
  let writeTraceBestEffort (traceFile : FilePath) (trace : BuildTrace) (outputs : Array String)
      (overwrite : Bool := false) : IO Unit := do
    if overwrite || !(← traceFile.pathExists) then
      try
        IO.FS.createDirAll buildDir
        writeBuildTrace traceFile trace outputs {}
      catch _ =>
        pure ()
  let writeStampBestEffort (stampFile : FilePath) (content : String) : IO Unit := do
    try
      writeFileAtomic stampFile content
    catch _ =>
      pure ()
  let ensureTraceWritten (trace : BuildTrace) : IO Unit :=
    writeTraceBestEffort buildTraceFile trace allRelOutputs
  if outputsExist && (trustCached || rustcOpt.isNone) && (← stampMatches genInputsStamp inputsFp) then
    let trace := match rustcOpt with | some r => inputsTrace.mix (rustcBuildTrace r) | none => inputsTrace
    ensureTraceWritten trace
    return (trace, allOutputPaths)
  -- Check if only a subset of targets need regeneration when `trustCached` or `rustcOpt.isNone`
  if trustCached || rustcOpt.isNone then
    let mut allTargetsCached := true
    for (spec, _, tInputsTrace, _) in specTraces do
      let tOutExist ← allExist spec.outputs
      let tGenInputsStamp := genDir / s!".{stampName}.{spec.name}.inputs.stamp"
      unless tOutExist && (← stampMatches tGenInputsStamp tInputsTrace.hash.hex) do
        allTargetsCached := false
    if allTargetsCached then
      let trace := match rustcOpt with | some r => inputsTrace.mix (rustcBuildTrace r) | none => inputsTrace
      ensureTraceWritten trace
      return (trace, allOutputPaths)
  let some rustc ←
      (match rustcOpt with
      | some r => pure (some r)
      | none => if trustCached && outputsExist then rustcVersion? else pure none)
    | error <|
        "`rustc` is not on PATH.\n" ++
        "This repository compiles its Rust sources to AArch64 machine code and exports the\n" ++
        "result to Lean as part of the build, so a Rust toolchain (with the\n" ++
        "aarch64-unknown-linux-gnu target and the LLVM binutils) is required. See the\n" ++
        "'Prerequisites' section of README.md."
  let rustcTrace := rustcBuildTrace rustc
  let mut fullTrace := inputsTrace.mix rustcTrace
  let mut fingerprint := fullTrace.hash.hex
  if outputsExist && ((← traceMatches buildTraceFile fullTrace.hash) ||
      (← stampMatches buildStamp fingerprint) || (← stampMatches genStamp fingerprint)) then
    ensureTraceWritten fullTrace
    if !(← stampMatches genInputsStamp inputsFp) then
      writeStampBestEffort genInputsStamp inputsFp
    return (fullTrace, allOutputPaths)
  -- Determine which individual targets are dirty
  let collectDirtySpecs (curSpecTraces : Array (ExportTargetSpec × BuildTrace × BuildTrace × String)) :
      JobM (Array (ExportTargetSpec × BuildTrace × String × String × String)) := do
    let mut dirty : Array (ExportTargetSpec × BuildTrace × String × String × String) := #[]
    for (spec, _, tInputsTrace, sp) in curSpecTraces do
      let tOutExist ← allExist spec.outputs
      let tTrace := tInputsTrace.mix rustcTrace
      let tInputsFp := tInputsTrace.hash.hex
      let tFp := tTrace.hash.hex
      let tTraceFile := buildDir / s!"{stampName}.{spec.name}.trace"
      let tBuildStamp := buildDir / s!"{stampName}.{spec.name}.stamp"
      let tGenStamp := genDir / s!".{stampName}.{spec.name}.stamp"
      let tGenInputsStamp := genDir / s!".{stampName}.{spec.name}.inputs.stamp"
      let tUpToDate ← if tOutExist then
        pure ((← traceMatches tTraceFile tTrace.hash) ||
              (← stampMatches tBuildStamp tFp) ||
              (← stampMatches tGenStamp tFp) ||
              ((trustCached || rustcOpt.isNone) && (← stampMatches tGenInputsStamp tInputsFp)))
      else
        pure false
      if tUpToDate then
        writeTraceBestEffort tTraceFile tTrace spec.outputs
      else
        dirty := dirty.push (spec, tTrace, tFp, tInputsFp, sp)
    return dirty
  let mut dirtySpecs ← collectDirtySpecs specTraces
  if dirtySpecs.isEmpty then
    writeTraceBestEffort buildTraceFile fullTrace allRelOutputs (overwrite := true)
    writeStampBestEffort buildStamp fingerprint
    writeStampBestEffort genStamp fingerprint
    writeStampBestEffort genInputsStamp inputsFp
    return (fullTrace, allOutputPaths)
  let upstreamEnv ← match upstreamEnv? with
    | some env => pure env
    | none =>
      let env ← fetchUpstreamSources repoRoot fetchTargets
      if fetchTargets != #["none"] then
        let (st, it, ifp) ← computeTraces
        specTraces := st
        inputsTrace := it
        inputsFp := ifp
        fullTrace := inputsTrace.mix rustcTrace
        fingerprint := fullTrace.hash.hex
        dirtySpecs ← collectDirtySpecs specTraces
      pure env
  let iniPos ← getLogPos
  if !dirtySpecs.isEmpty then
    updateAction .build
    IO.FS.createDirAll genDir
    -- Do not pre-delete outputs before running `rust-obj2lean` so its `write_if_changed` check
    -- preserves existing `.lean` mtimes when generated output text is unchanged.
    let manifest := repoRoot / "tools" / "Cargo.toml"
    let mut distinctPerturbs : Array String := #[]
    for (_, _, _, _, sp) in dirtySpecs do
      unless distinctPerturbs.contains sp do
        distinctPerturbs := distinctPerturbs.push sp
    for sp in distinctPerturbs do
      let mut args : Array String := #[
        "run", "--release", "--quiet", "--locked",
        "--manifest-path", manifest.toString,
        "--bin", "rust-obj2lean",
        "--",
        "--out-dir", dir.toString,
        "--module-prefix", genModPrefix
      ]
      if sp != "0" then
        args := args.push "--perturb-layout"
        args := args.push sp
      for (spec, _, _, _, specSp) in dirtySpecs do
        if specSp == sp then
          args := args.push "--config"
          args := args.push (dir / spec.config).toString
      let out ← IO.Process.output {
        cmd := "cargo"
        args := args
        cwd := repoRoot
        env := upstreamEnv.push ("RUST_OBJ2LEAN_PERTURB_BYTES", some sp)
      }
      unless out.stdout.isEmpty do IO.eprint out.stdout
      unless out.stderr.isEmpty do IO.eprint out.stderr
      if out.exitCode != 0 then
        unless out.stderr.isEmpty do logError out.stderr
        for (spec, _, _, _, _) in dirtySpecs do
          for output in spec.outputs do
            let p := dir / output
            for imp in (← generatedImportsOfFile p genRelDir genModPrefix) do
              removeFileIfExists (dir / imp)
            if ← p.pathExists then
              IO.FS.removeFile p
        error s!"rust-obj2lean failed with exit code {out.exitCode}"
    for (spec, _, _, _, _) in dirtySpecs do
      for output in spec.outputs do
        let p := dir / output
        unless ← p.pathExists do
          error s!"rust-obj2lean succeeded for target '{spec.name}', but expected output is missing: {p}"
        for imp in (← generatedImportsOfFile p genRelDir genModPrefix) do
          let impPath := dir / imp
          unless ← impPath.pathExists do
            error s!"rust-obj2lean succeeded for target '{spec.name}', but imported output is missing: {impPath}"
    let buildLog := (← getLog).takeFrom iniPos
    IO.FS.createDirAll buildDir
    for (spec, tTrace, tFp, tInputsFp, _) in dirtySpecs do
      writeBuildTrace (buildDir / s!"{stampName}.{spec.name}.trace") tTrace spec.outputs buildLog
      writeFileAtomic (buildDir / s!"{stampName}.{spec.name}.stamp") tFp
      writeFileAtomic (genDir / s!".{stampName}.{spec.name}.stamp") tFp
      writeFileAtomic (genDir / s!".{stampName}.{spec.name}.inputs.stamp") tInputsFp
  let buildLog := (← getLog).takeFrom iniPos
  writeTraceBestEffort buildTraceFile fullTrace allRelOutputs (overwrite := true)
  writeStampBestEffort buildStamp fingerprint
  IO.FS.createDirAll genDir
  writeStampBestEffort genStamp fingerprint
  writeStampBestEffort genInputsStamp inputsFp
  return (fullTrace, allOutputPaths)

/-- Per-binary placement specification for incremental `rust-obj2lean place-elf` regeneration. -/
structure ElfPlacementSpec where
  name : String
  elf : String
  elfSha256 : String
  placementOut : String
  prefixIdent : String
  placementNamespace : String := ""
  requireExports : Array String := #[]
  carveUnwindTables : Bool := false
  units : Array String

/--
Regenerate `rust-obj2lean place-elf` witnesses in `specs` unless they are already up to date,
honoring `LAKE_TRUST_CACHED_RUST_EXPORTS=true` and `.inputs.stamp` / `.stamp` files in `genRelDir`
so warm CI shards (`verify-examples*`, `verify-all-examples`) never invoke `cargo`, `rustc`, or `zig`.
-/
def ensureElfPlacements (dir : FilePath) (specs : Array ElfPlacementSpec)
    (depTrace : BuildTrace) (stampName : String := "rustExports")
    (repoRoot : FilePath := dir) (genRelDir : String := "Generated")
    (buildDir : FilePath := dir / ".lake" / "build")
    (fetchTargets : Array String := #["none"]) :
    JobM (BuildTrace × Array FilePath) := do
  let stampMatches (p : FilePath) (expected : String) : IO Bool := do
    if ← p.pathExists then
      let text ← try IO.FS.readFile p catch _ => return false
      return text.trimAscii.toString == expected
    else
      return false
  let writeStampBestEffort (stampFile : FilePath) (content : String) : IO Unit := do
    try writeFileAtomic stampFile content catch _ => pure ()
  let baseToolTrace ← computeRelativeFilesTrace repoRoot "rust-obj2lean" exportToolInputs
  let perturbBytes ← perturbBytesEnv
  let toolTrace := if perturbBytes == "0" then baseToolTrace else baseToolTrace.mix (perturbBuildTrace perturbBytes)
  let genDir := dir / FilePath.mk genRelDir
  let trustCached := (← IO.getEnv "LAKE_TRUST_CACHED_RUST_EXPORTS") == some "true"
  let allExist ← specs.allM fun s => (dir / FilePath.mk s.placementOut).pathExists
  let rustcOpt ← if trustCached && allExist then pure none else rustcVersion?
  let mut combinedTrace : BuildTrace := .nil s!"{stampName}:place-elf"
  let mut outPaths : Array FilePath := #[]
  let mut upstreamEnv? : Option (Array (String × Option String)) := none
  for spec in specs do
    let outPath := dir / FilePath.mk spec.placementOut
    outPaths := outPaths.push outPath
    let elfTrace ← computeRelativeFileTrace dir spec.elf
    let argsKey :=
      s!"place-elf:{spec.elf}:{spec.elfSha256}:{spec.placementOut}:{spec.prefixIdent}:" ++
      s!"{spec.placementNamespace}:{spec.requireExports}:{spec.units}" ++
      (if spec.carveUnwindTables then ":carve-unwind-tables" else "")
    let mut pInputsTrace :=
      (BuildTrace.nil s!"place-elf:{spec.name}").mix toolTrace
        |>.mix elfTrace
        |>.mix (.ofHash (pureHash argsKey) s!"args:{spec.name}")
    for u in spec.units do
      match u.splitOn "=" with
      | cfgRaw :: rest@(_ :: _) =>
        let cfgRel := cfgRaw.trimAscii.toString
        if ← (repoRoot / cfgRel).pathExists then
          pInputsTrace := pInputsTrace.mix (← computeRelativeFileTrace repoRoot cfgRel)
        let rhs := "=".intercalate rest
        let atomsMod := ((rhs.splitOn ":").headD "").trimAscii.toString
        if !atomsMod.isEmpty then
          let modStem := atomsMod.replace "." "/"
          for ext in #[".lean", ".bin"] do
            let rel := modStem ++ ext
            if ← (repoRoot / rel).pathExists then
              pInputsTrace := pInputsTrace.mix (← computeRelativeFileTrace repoRoot rel)
      | _ => pure ()
    let pInputsFp := pInputsTrace.hash.hex
    let pGenInputsStamp := genDir / s!".{stampName}.place_elf.{spec.name}.inputs.stamp"
    let pGenStamp := genDir / s!".{stampName}.place_elf.{spec.name}.stamp"
    let pBuildStamp := buildDir / s!"{stampName}.place_elf.{spec.name}.stamp"
    let outExists ← outPath.pathExists
    if outExists && (trustCached || rustcOpt.isNone) && (← stampMatches pGenInputsStamp pInputsFp) then
      let tr := match rustcOpt with | some r => pInputsTrace.mix (rustcBuildTrace r) | none => pInputsTrace
      combinedTrace := combinedTrace.mix tr
    else
      let some rustc ←
          (match rustcOpt with
          | some r => pure (some r)
          | none => if trustCached && outExists then rustcVersion? else pure none)
        | error "`rustc` is not on PATH (required to run `rust-obj2lean place-elf`)."
      let pFullTrace := pInputsTrace.mix (rustcBuildTrace rustc)
      let pFp := pFullTrace.hash.hex
      if outExists && ((← stampMatches pBuildStamp pFp) || (← stampMatches pGenStamp pFp)) then
        if !(← stampMatches pGenInputsStamp pInputsFp) then
          writeStampBestEffort pGenInputsStamp pInputsFp
        combinedTrace := combinedTrace.mix pFullTrace
      else
        updateAction .build
        IO.FS.createDirAll genDir
        let upstreamEnv ← match upstreamEnv? with
          | some env => pure env
          | none =>
            let env ← fetchUpstreamSources repoRoot fetchTargets
            upstreamEnv? := some env
            pure env
        let manifest := repoRoot / "tools" / "Cargo.toml"
        let mut args : Array String := #[
          "run", "--release", "--quiet", "--locked",
          "--manifest-path", manifest.toString,
          "--bin", "rust-obj2lean",
          "--",
          "place-elf",
          "--elf", (dir / FilePath.mk spec.elf).toString,
          "--elf-sha256", spec.elfSha256,
          "--placement-out", outPath.toString,
          "--prefix", spec.prefixIdent
        ]
        if !spec.placementNamespace.isEmpty then
          args := args ++ #["--placement-namespace", spec.placementNamespace]
        for req in spec.requireExports do
          args := args ++ #["--require-export", req]
        if spec.carveUnwindTables then
          args := args.push "--carve-unwind-tables"
        for u in spec.units do
          args := args ++ #["--unit", u]
        let out ← IO.Process.output { cmd := "cargo", args := args, cwd := repoRoot, env := upstreamEnv }
        unless out.stdout.isEmpty do IO.eprint out.stdout
        unless out.stderr.isEmpty do IO.eprint out.stderr
        if out.exitCode != 0 then
          unless out.stderr.isEmpty do logError out.stderr
          error s!"rust-obj2lean place-elf ({spec.name}) failed with exit code {out.exitCode}"
        unless ← outPath.pathExists do
          error s!"rust-obj2lean place-elf succeeded for '{spec.name}', but expected output is missing: {outPath}"
        IO.FS.createDirAll buildDir
        writeStampBestEffort pBuildStamp pFp
        writeStampBestEffort pGenStamp pFp
        writeStampBestEffort pGenInputsStamp pInputsFp
        combinedTrace := combinedTrace.mix pFullTrace
  return (combinedTrace, outPaths)

/-- Recursively collect sorted file paths with extension `ext` under `root / relDir`,
returning paths relative to `root` (with `/` separators). -/
partial def collectRelativeFilesWithExt (root : FilePath) (relDir : String) (ext : String) :
    IO (Array String) := do
  let rec walk (curDir : FilePath) (curRel : String) (acc : Array String) : IO (Array String) := do
    unless ← curDir.pathExists do return acc
    let mut out := acc
    let entries ← try curDir.readDir catch _ => pure #[]
    let sorted := entries.qsort (fun a b => a.fileName < b.fileName)
    for entry in sorted do
      let nextRel := if curRel.isEmpty then entry.fileName else s!"{curRel}/{entry.fileName}"
      if ← entry.path.isDir then
        out ← walk entry.path nextRel out
      else if entry.path.extension == some ext then
        out := out.push nextRel
    return out
  walk (root / FilePath.mk relDir) relDir #[]

/-- Extract sorted unique `atoms = "..."` relative paths from a `decompile.toml` file. -/
def decompileConfigAtomPaths (cfgPath : FilePath) : IO (Array String) := do
  let text ← try IO.FS.readFile cfgPath catch _ => return #[]
  let mut out : Array String := #[]
  for rawLine in text.splitOn "\n" do
    let line := rawLine.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then
      continue
    match line.splitOn "=" with
    | key :: rhsParts@(_ :: _) =>
      if key.trimAscii.toString == "atoms" then
        let rhs := ("=".intercalate rhsParts).trimAscii.toString
        if rhs.startsWith "\"" then
          let afterOpen := (rhs.drop 1).toString
          match afterOpen.splitOn "\"" with
          | rel :: _ :: _ =>
            if !rel.isEmpty && !out.contains rel then
              out := out.push rel
          | _ => pure ()
    | _ => pure ()
  return out.qsort (· < ·)

/-- Compute a `rustc`-independent `BuildTrace` over upstream `.inputs.stamp` files in `genDir`
and the generated atom files (plus companion `.bin` sidecars) referenced by `cfgPath`. -/
def computeDecompileDepInputsTrace (dir genDir cfgPath : FilePath) (stampName : String) :
    IO BuildTrace := do
  let mut tr : BuildTrace := .nil s!"{stampName}:decompile-deps"
  let mainInputsStamp := s!".{stampName}.inputs.stamp"
  let placePrefix := s!".{stampName}.place_elf."
  if ← genDir.pathExists then
    let entries ← try genDir.readDir catch _ => pure #[]
    let stampNames := (entries.filterMap fun e =>
      let fn := e.fileName
      if fn == mainInputsStamp || (fn.startsWith placePrefix && fn.endsWith ".inputs.stamp") then
        some fn
      else
        none).qsort (· < ·)
    for fn in stampNames do
      tr := tr.mix (← computeRelativeFileTrace genDir fn)
  let atomRels ← decompileConfigAtomPaths cfgPath
  for rel in atomRels do
    let atomPath := dir / FilePath.mk rel
    if ← atomPath.pathExists then
      tr := tr.mix (← computeRelativeFileTrace dir rel)
    for ext in #["bin", "code.bin", "data.bin"] do
      let binRel := (FilePath.mk rel).withExtension ext |>.toString
      if ← (dir / FilePath.mk binRel).pathExists then
        tr := tr.mix (← computeRelativeFileTrace dir binRel)
  return tr

/--
Regenerate out-of-source VDec `*Decomp.lean` modules declared in `configRel`
(default `"Proofs/Build/decompile.toml"`) unless they are already up to date, returning
`(trace, outputPaths, relativeOutputPaths)`.

When `dir / configRel` does not exist, returns an empty trace and empty output arrays with zero
overhead and no `cargo`/`rustc` invocation. Honors `LAKE_TRUST_CACHED_RUST_EXPORTS=true` and
`.inputs.stamp` / `.stamp` / `.outputs` files under `genRelDir` so warm CI shards never invoke
`cargo` or `rustc`.

`genInputsStamp` intentionally hashes only `rustc`-independent inputs (`toolTrace`, `cfgTrace`,
upstream `.inputs.stamp` files, and referenced atom files), whereas `buildStamp` / `genStamp`
hash `fullTrace` (which also mixes `depTrace` and `rustcBuildTrace`). This keeps `.inputs.stamp`
identical between `rustc`-enabled core builds and `LAKE_TRUST_CACHED_RUST_EXPORTS=true` shard
runners without `rustc` on `PATH`.
-/
def ensureDecompiles (dir : FilePath) (configRel : String := "Proofs/Build/decompile.toml")
    (depTrace : BuildTrace) (stampName : String := "rustExports")
    (repoRoot : FilePath := dir) (genRelDir : String := "Generated")
    (buildDir : FilePath := dir / ".lake" / "build") :
    JobM (BuildTrace × Array FilePath × Array String) := do
  let cfgPath := dir / FilePath.mk configRel
  let genDir := dir / FilePath.mk genRelDir
  let manifestFile := genDir / s!".{stampName}.decompile.outputs"
  let genInputsStamp := genDir / s!".{stampName}.decompile.inputs.stamp"
  let genStamp := genDir / s!".{stampName}.decompile.stamp"
  let buildStamp := buildDir / s!"{stampName}.decompile.stamp"
  unless ← cfgPath.pathExists do
    removeFileIfExists manifestFile
    removeFileIfExists genInputsStamp
    removeFileIfExists genStamp
    removeFileIfExists buildStamp
    return (.nil s!"{stampName}:decompile", #[], #[])
  let stampMatches (p : FilePath) (expected : String) : IO Bool := do
    if ← p.pathExists then
      let text ← try IO.FS.readFile p catch _ => return false
      return text.trimAscii.toString == expected
    else
      return false
  let writeStampBestEffort (stampFile : FilePath) (content : String) : IO Unit := do
    try writeFileAtomic stampFile content catch _ => pure ()
  let readManifestOutputs : IO (Option (Array String)) := do
    if !(← manifestFile.pathExists) then return none
    let text ← try IO.FS.readFile manifestFile catch _ => return none
    let lines := (text.splitOn "\n").filterMap fun l =>
      let t := l.trimAscii.toString
      if t.isEmpty then none else some t
    if lines.isEmpty then return none
    return some lines.toArray
  let allOutputsExist (rels : Array String) : IO Bool := do
    for rel in rels do
      unless ← (dir / FilePath.mk rel).pathExists do
        return false
    return true
  let decompRsFiles ← collectRelativeFilesWithExt repoRoot "tools/arm64-decompile/src" "rs"
  let toolInputs : Array String := #[
    "tools/Cargo.toml",
    "tools/Cargo.lock",
    "tools/arm64-decompile/Cargo.toml"
  ] ++ decompRsFiles ++ exportToolInputs
  let toolTrace ← computeRelativeFilesTrace repoRoot "arm64-decompile" toolInputs
  let cfgTrace ← computeRelativeFileTrace dir configRel
  let depInputsTrace ← computeDecompileDepInputsTrace dir genDir cfgPath stampName
  let inputsTrace :=
    (BuildTrace.nil s!"{stampName}:decompile").mix toolTrace
      |>.mix depInputsTrace
      |>.mix cfgTrace
  let inputsFp := inputsTrace.hash.hex
  let trustCached := (← IO.getEnv "LAKE_TRUST_CACHED_RUST_EXPORTS") == some "true"
  let cachedRels? ← readManifestOutputs
  let outputsExist ← match cachedRels? with
    | some rels => allOutputsExist rels
    | none => pure false
  let rustcOpt ← if trustCached && outputsExist then pure none else rustcVersion?
  if let some rels := cachedRels? then
    if outputsExist then
      if (trustCached || rustcOpt.isNone) && (← stampMatches genInputsStamp inputsFp) then
        let tr := match rustcOpt with
          | some r => inputsTrace.mix depTrace |>.mix (rustcBuildTrace r)
          | none => inputsTrace.mix depTrace
        return (tr, rels.map fun rel => dir / FilePath.mk rel, rels)
      if let some rustc := rustcOpt then
        let fullTrace := inputsTrace.mix depTrace |>.mix (rustcBuildTrace rustc)
        let fp := fullTrace.hash.hex
        if (← stampMatches buildStamp fp) || (← stampMatches genStamp fp) then
          if !(← stampMatches genInputsStamp inputsFp) then
            writeStampBestEffort genInputsStamp inputsFp
          return (fullTrace, rels.map fun rel => dir / FilePath.mk rel, rels)
  let some rustc ←
      (match rustcOpt with
      | some r => pure (some r)
      | none => if trustCached && outputsExist then rustcVersion? else pure none)
    | error "`rustc` is not on PATH (required to run `arm64-decompile --config`)."
  let fullTrace := inputsTrace.mix depTrace |>.mix (rustcBuildTrace rustc)
  let fp := fullTrace.hash.hex
  updateAction .build
  IO.FS.createDirAll genDir
  let manifest := repoRoot / "tools" / "Cargo.toml"
  let args : Array String := #[
    "run", "--release", "--quiet", "--locked",
    "--manifest-path", manifest.toString,
    "--bin", "arm64-decompile",
    "--",
    "--config", cfgPath.toString,
    "--base-dir", dir.toString,
    "--out-manifest", manifestFile.toString,
    "--quiet"
  ]
  let out ← IO.Process.output { cmd := "cargo", args := args, cwd := repoRoot }
  unless out.stdout.isEmpty do IO.eprint out.stdout
  unless out.stderr.isEmpty do IO.eprint out.stderr
  if out.exitCode != 0 then
    unless out.stderr.isEmpty do logError out.stderr
    error s!"arm64-decompile --config {configRel} failed with exit code {out.exitCode}"
  let some rels ← readManifestOutputs
    | error s!"arm64-decompile succeeded for '{configRel}', but output manifest is missing or empty: {manifestFile}"
  for rel in rels do
    let p := dir / FilePath.mk rel
    unless ← p.pathExists do
      error s!"arm64-decompile succeeded for '{configRel}', but expected output is missing: {p}"
  IO.FS.createDirAll buildDir
  writeStampBestEffort buildStamp fp
  writeStampBestEffort genStamp fp
  writeStampBestEffort genInputsStamp inputsFp
  return (fullTrace, rels.map fun rel => dir / FilePath.mk rel, rels)

/-- Check whether the binary header (first 128 bytes) of `oleanFile` embeds `expectedGithash`.
Lake 5.0 writes synthetic `.trace` files (`"synthetic": true`, `"inputs": []`) when restoring
modules from `~/.lake/cache`; those traces omit `Lean.githash`, whereas every `.olean` binary
header embeds the producing Lean compiler's 40-character ASCII `githash`. -/
def oleanHeaderHasGithash (oleanFile : FilePath) (expectedGithash : String) : IO Bool := do
  if expectedGithash.isEmpty then
    return false
  try
    let h ← IO.FS.Handle.mk oleanFile .read
    let hdr ← h.read 128
    let needle := expectedGithash.toUTF8
    if needle.isEmpty || hdr.size < needle.size then
      return false
    let limit := hdr.size - needle.size + 1
    for i in [0 : limit] do
      let mut ok := true
      for j in [0 : needle.size] do
        if hdr[i + j]! != needle[j]! then
          ok := false
          break
      if ok then
        return true
    return false
  catch _ =>
    return false

/-- Verify that every module in `pkgBuildDir/lib/lean` has matching `.olean`, `.olean.hash`,
`.ilean`, `.ilean.hash`, `.trace`, and `ir/*.c` artifacts produced by the active Lean toolchain
(`Lean.githash`, checked either in `.trace` or in the `.olean` binary header for Lake 5.0
synthetic cache traces), and evict any out-of-sync module artifacts. -/
partial def sanitizePackageBuildDir (pkgBuildDir : FilePath) : IO Unit := do
  let libLeanDir := pkgBuildDir / "lib" / "lean"
  let irDir := pkgBuildDir / "ir"
  unless ← libLeanDir.pathExists do return
  let rec walk (curLibDir : FilePath) (relDir : FilePath) : IO Unit := do
    let entries ← try curLibDir.readDir catch _ => pure #[]
    for entry in entries do
      let p := entry.path
      let m? ← try some <$> p.symlinkMetadata catch _ => pure none
      if m?.any (·.type == .symlink) then
        unless ← p.pathExists do
          removeFileIfExists p
        continue
      if ← p.isDir then
        let nextRel := if relDir.toString.isEmpty then
          FilePath.mk entry.fileName
        else
          relDir / entry.fileName
        walk p nextRel
      else if p.extension == some "olean" ||
              (p.extension == some "trace" && !entry.fileName.endsWith ".so.trace" && !entry.fileName.endsWith ".a.trace") then
        let baseStem := (FilePath.mk entry.fileName).withExtension ""
        let relStem := if relDir.toString.isEmpty then baseStem else relDir / baseStem
        let oleanFile := p.withExtension "olean"
        let oleanServerFile := p.withExtension "olean.server"
        let oleanPrivateFile := p.withExtension "olean.private"
        let oleanHashFile := p.withExtension "olean.hash"
        let oleanServerHashFile := p.withExtension "olean.server.hash"
        let oleanPrivateHashFile := p.withExtension "olean.private.hash"
        let ileanFile := p.withExtension "ilean"
        let ileanHashFile := p.withExtension "ilean.hash"
        let traceFile := p.withExtension "trace"
        let cFile := (irDir / relStem).withExtension "c"
        let cHashFile := (irDir / relStem).withExtension "c.hash"
        let irFile := p.withExtension "ir"
        let irHashFile := p.withExtension "ir.hash"
        let irSigFile := p.withExtension "ir.sig"
        let irSigHashFile := p.withExtension "ir.sig.hash"
        let nonEmptyIfExists (fp : FilePath) : IO Bool := do
          if !(← fp.pathExists) then return true
          return (← try (fun m => m.byteSize != 0) <$> fp.metadata catch _ => pure false)
        let nonEmptyRequired (fp : FilePath) : IO Bool := do
          if !(← fp.pathExists) then return false
          return (← try (fun m => m.byteSize != 0) <$> fp.metadata catch _ => pure false)
        -- Note: `scripts/ci/package-artifacts.sh` (`restore_ilean_stubs`) intentionally materializes
        -- 0-byte stubs for `*.ilean`, `*/Testing/*.olean.private`, and `ir/*.c` when unpacking shard
        -- archives in `verify-all-examples`, so those three check `.pathExists` (or allow 0-byte
        -- `.olean.private`) while `.olean`, `.olean.server`, `.ir`, `.ir.sig`, `.hash`, and `.trace`
        -- must never be 0-byte truncated files.
        let allExist ← do
          pure ((← nonEmptyRequired oleanFile) && (← nonEmptyRequired oleanHashFile) &&
                (← ileanFile.pathExists) && (← nonEmptyRequired ileanHashFile) &&
                (← nonEmptyRequired traceFile) && (← cFile.pathExists) &&
                (← nonEmptyIfExists oleanServerFile) &&
                (← nonEmptyIfExists irFile) && (← nonEmptyIfExists irSigFile))
        let valid ← if allExist then do
          let oleanHash := (← try IO.FS.readFile oleanHashFile catch _ => pure "").trimAscii.toString
          let traceText ← try IO.FS.readFile traceFile catch _ => pure ""
          let hashOk := !oleanHash.isEmpty && (traceText.splitOn s!"\"{oleanHash}.olean\"").length > 1
          if !hashOk then
            pure false
          else if (traceText.splitOn Lean.githash).length > 1 then
            pure true
          else
            let isSyntheticTrace :=
              (traceText.splitOn "\"synthetic\": true").length > 1 ||
              (traceText.splitOn "\"synthetic\":true").length > 1
            if isSyntheticTrace then
              oleanHeaderHasGithash oleanFile Lean.githash
            else
              pure false
        else
          pure false
        unless valid do
          removeFileIfExists oleanFile
          removeFileIfExists oleanServerFile
          removeFileIfExists oleanPrivateFile
          removeFileIfExists oleanHashFile
          removeFileIfExists oleanServerHashFile
          removeFileIfExists oleanPrivateHashFile
          removeFileIfExists ileanFile
          removeFileIfExists ileanHashFile
          removeFileIfExists traceFile
          removeFileIfExists irFile
          removeFileIfExists irHashFile
          removeFileIfExists irSigFile
          removeFileIfExists irSigHashFile
          removeFileIfExists cFile
          removeFileIfExists cHashFile
  walk libLeanDir (FilePath.mk "")

/-- Adaptive Lean per-process memory cap (`-M`, in MiB), evaluated on every Lake run.
Canonical policy: `scripts/lean-mem-policy`. -/
unsafe def leanMaxMemMbImpl (_ : Unit) : Nat :=
  unsafeBaseIO do
    let env? (k : String) : BaseIO (Option String) := do
      match ← IO.getEnv k with
      | some v => let t := v.trimAscii.toString; pure (if t.isEmpty then none else some t)
      | none => pure none
    if let some v ← env? "LEAN_MAX_MEM_MB" then
      if let some n := v.toNat? then
        if n > 0 then return n
    let ci ← env? "CI"
    let gha ← env? "GITHUB_ACTIONS"
    let isCi := [ci, gha].any fun
      | some v => v != "false" && v != "0"
      | none => false
    if isCi then return 12288
    let avail? : Option Nat ← (do
      let content ← IO.FS.readFile "/proc/meminfo"
      let line? := (content.splitOn "\n").find? fun (l : String) =>
        l.startsWith "MemAvailable:"
      pure <| line?.bind fun line =>
        (((line.splitOn " ").filter fun (t : String) => t != "").drop 1).head?.bind
          String.toNat?).catchExceptions fun _ => pure none
    match avail? with
    | none => return 12288
    | some availKb =>
      let scaled := (availKb - 8 * 1024 * 1024) * 4 / 10 / 1024
      return min 32768 (max 12288 scaled)

@[implemented_by leanMaxMemMbImpl] opaque leanMaxMemMb : Unit → Nat

def leanMemoryCapArgs : Array String := #["-M", toString (leanMaxMemMb ())]

/-- Standard compiler and linter options shared by root and case-study Lake packages. -/
def standardLeanOptions : Array LeanOption := #[
  ⟨`warningAsError, true⟩,
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`weak.linter.unreachableTactic, false⟩,
  ⟨`weak.linter.unnecessarySeqFocus, false⟩
]

/-- Whether `text` mentions the module whose last component is `name` (as `.<name>` followed by a
non-identifier character or the end of `text`). -/
def mentionsModuleComponent (text name : String) : Bool :=
  let parts := text.splitOn s!".{name}"
  parts.length > 1 && (parts.drop 1).any fun rest =>
    match rest.toList.head? with
    | none => true
    | some c => !(c.isAlphanum || c == '_' || c == '\'')

/-- Remove stale files and subdirectories in `genDir` (`dir / genRelDir`) that are neither in
`knownOutputs` nor companion files of a known output: `.code.bin`, `.data.bin`, `.json`, and the
`Shard*.lean` modules that the output's `.lean` file still references (a shard left over from an
earlier, differently split generation is removed). Recurses into known subdirectories (such as
sharded `<Stem>Decomp/{Meta,Shard*}.lean` directories) and removes obsolete ones. -/
partial def cleanupStaleGeneratedFiles (genDir : FilePath) (genRelDir : String)
    (knownOutputs : Array String) : IO Unit := do
  let prefixWithSlash := s!"{genRelDir}/"
  let knownLeanStems := knownOutputs.filterMap fun out =>
    if out.startsWith prefixWithSlash && out.endsWith ".lean" then
      let inner := (out.dropPrefix prefixWithSlash).toString
      if !inner.contains '/' then
        some ((inner.dropSuffix ".lean").toString)
      else
        none
    else
      none
  if ← genDir.pathExists then
    let mut mainText : Array (String × Option String) := #[]
    for stem in knownLeanStems do
      let p := genDir / s!"{stem}.lean"
      let text? ← if ← p.pathExists then some <$> IO.FS.readFile p else pure none
      mainText := mainText.push (stem, text?)
    for entry in (← genDir.readDir) do
      let fname := entry.fileName
      if fname.startsWith "." then
        continue
      let rel := s!"{genRelDir}/{fname}"
      if ← entry.path.isDir then
        let subPfx := s!"{rel}/"
        if knownOutputs.any (·.startsWith subPfx) then
          cleanupStaleGeneratedFiles entry.path rel knownOutputs
        else
          removeDirAllIfExists entry.path
      else
        let isKnownCompanion := mainText.any fun (stem, text?) =>
          fname.startsWith s!"{stem}." ||
            (fname.endsWith ".lean" && fname.startsWith s!"{stem}Shard" &&
              match text? with
              | none => true
              | some text => mentionsModuleComponent text (fname.dropSuffix ".lean").toString)
        if !knownOutputs.contains rel && !isKnownCompanion then
          try IO.FS.removeFile entry.path catch _ => pure ()

/-- Extract relative file paths referenced by `<kw> "<path>"` term elaborations in `text`
(ignoring inline-code docstrings `` `<kw> "..."` `` and `"<kw> "` syntax declarations). -/
def extractTermElabPaths (kw : String) (text : String) : Array String := Id.run do
  let parts := text.splitOn kw
  if parts.length ≤ 1 then
    return #[]
  let mut out : Array String := #[]
  for i in [1:parts.length] do
    let prev := parts[i - 1]!
    let part := parts[i]!
    if prev.endsWith "`" || prev.endsWith "\"" then
      continue
    let trimmed := part.trimAsciiStart.toString
    if trimmed.startsWith "\"" then
      let rest := (trimmed.drop 1).toString
      if let some rel := rest.splitOn "\"" |>.head? then
        if !rel.isEmpty && !rel.contains '\n' && !out.contains rel then
          out := out.push rel
  return out

/-- Extract relative file paths referenced by `snapshot% "<path>"` term elaborations in `text`. -/
def extractSnapshotPaths (text : String) : Array String :=
  extractTermElabPaths "snapshot%" text

/-- Extract relative file paths referenced by `elf_image% "<path>"` or
`file_bytes% "<path>" sha256 "<hex>"` term elaborations in `text`. -/
def extractElfImagePaths (text : String) : Array String := Id.run do
  let mut out := extractTermElabPaths "elf_image%" text
  for rel in extractTermElabPaths "file_bytes%" text do
    if !out.contains rel then
      out := out.push rel
  return out

/-- Mix a sidecar file's `BuildTrace` into a module's input `BuildTrace`. -/
def mixSidecarFileTrace (caption : String) (trace : BuildTrace) (path : FilePath) :
    LogIO BuildTrace := do
  let sideTrace ← computeTrace path
  if trace.inputs.isEmpty then
    return (BuildTrace.nil caption).mix trace |>.mix sideTrace
  else
    return trace.mix sideTrace

/-- `mod` is compiler output: some proper prefix of its name ends in `Generated` (`<P>.Generated.*`,
but not the checked-in `<P>.Generated` anchor itself). -/
def isGeneratedModuleName (mod : Lean.Name) : Bool :=
  match mod.componentsRev with
  | _ :: pfx => pfx.contains `Generated
  | [] => false

/-- Build a `ModuleFacetDecl` for `Module.inputFacet` that ensures the owning package's
`target rustExports` runs before Lake reads any generated module (`isGeneratedModuleName`) of a
package that declares one, mixes companion `.code.bin` / `.data.bin` hashes into generated modules'
input traces, and mixes any `snapshot% "<file>.snapshot.json"` (plus its `.bin` sidecar) or
`elf_image% "<file>.elf"` into the input trace of modules that embed process snapshots or ELF images.

Lake keeps one `Module.inputFacet` per workspace (the last package to declare it wins), so the
facet must not depend on which package declares it: every package that includes this file
declares the same facet, and it dispatches on `mod.pkg`. `_genRoot` is unused and kept so
existing lakefiles keep elaborating. -/
def mkGeneratedInputFacet (_genRoot : Lean.Name := .anonymous) : ModuleFacetDecl :=
  .mk Module.inputFacet <| mkFacetJobConfig (buildable := false) fun mod => do
    if isGeneratedModuleName mod.name && (mod.pkg.findTargetDecl? `rustExports).isSome then
      (← (mod.pkg.target `rustExports).fetch).bindM (sync := true) fun _ => do
        (← Module.inputFacetConfig.run mod).mapM (sync := true) fun input => do
          let mut trace := input.trace
          for ext in #["bin", "code.bin", "data.bin"] do
            let binPath := input.path.withExtension ext
            if ← binPath.pathExists then
              trace ← mixSidecarFileTrace input.trace.caption trace binPath
          setTrace trace
          return {input with trace}
    else
      (← Module.inputFacetConfig.run mod).mapM (sync := true) fun input => do
        let text ← try IO.FS.readFile input.path catch _ => pure ""
        let snapRels := extractSnapshotPaths text
        let elfRels := extractElfImagePaths text
        if snapRels.isEmpty && elfRels.isEmpty then
          return input
        let dir := input.path.parent.getD "."
        let mut trace := input.trace
        for rel in snapRels do
          let p : FilePath := rel
          let jsonPath := if p.isAbsolute then p else dir / p
          if ← jsonPath.pathExists then
            trace ← mixSidecarFileTrace input.trace.caption trace jsonPath
            let binPath := jsonPath.withExtension "bin"
            if ← binPath.pathExists then
              trace ← mixSidecarFileTrace input.trace.caption trace binPath
            else
              trace := trace.mix (.ofHash (pureHash s!"missing:{binPath}") binPath.toString)
            if let some snapDir := jsonPath.parent then
              if ← snapDir.pathExists then
                let entries ← snapDir.readDir
                let extraBins := entries.filterMap fun e =>
                  if e.path != binPath && e.path.extension == some "bin" then some e.path else none
                for bp in extraBins.qsort (fun a b => a.toString < b.toString) do
                  trace ← mixSidecarFileTrace input.trace.caption trace bp
          else
            trace := trace.mix (.ofHash (pureHash s!"missing:{jsonPath}") jsonPath.toString)
        for rel in elfRels do
          let p : FilePath := rel
          let elfPath := if p.isAbsolute then p else dir / p
          if ← elfPath.pathExists then
            trace ← mixSidecarFileTrace input.trace.caption trace elfPath
          else
            trace := trace.mix (.ofHash (pureHash s!"missing:{elfPath}") elfPath.toString)
        setTrace trace
        return {input with trace}


