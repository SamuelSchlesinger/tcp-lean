/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Testing.SealingTests
public import ProofLib.Testing.Wave0Tests
public import ProofLib.Testing.FastElfCodecTest
public import ProofLib.Testing.FastDataBytesSortedTest
public import ProofLib.Testing.P5TacticsTest
public import ProofLib.Testing.VmBrkMadviseTests
public import ProofLib.Testing.AxiomAudit
public import ProofLib.Testing.TrustedClosure
public import ProofLib.Testing.FrictionUpgradesTest
public import ProofLib.Testing.FrictionUpgradesWave2Test
public import ProofLib.Testing.BlockChunkTest
public import ProofLib.Testing.ProstCodecTest
public import ProofLib.Testing.RustReprTest
public import ProofLib.Testing.SubAtomSimdStackStopTest
public import ProofLib.Testing.PartialLoopTests
public import ProofLib.Testing.SepFrameScalingTests
public import ProofLib.Testing.Compat
public import ProofLib.Testing.VmGib2DisjointTests
public import ProofLib.Testing.ComparatorPerfTests
public import ProofLib.Testing.AdvSimdFpTests
public import ProofLib.Testing.CrossModuleSymExecTest
public import ProofLib.Testing.StructPackCrossModFixtures
public import ProofLib.Testing.CoreAndCarveTests
public import ProofLib.Testing.StaticCarveSmoke
public import ProofLib.Testing.StepperAndFpTests
public import ProofLib.Testing.StepperPerfBench
public import ProofLib.Testing.StepperSmoke
public import ProofLib.Testing.DslBridgeTests
public import ProofLib.Testing.RustDemangleTests
public import ProofLib.Testing.BvRedesignTest
public import ProofLib.Testing.BvReflectionBench
public import ProofLib.Testing.BvSmtTest
public import ProofLib.Testing.SliceSmtTest
public import ProofLib.Testing.SpatialPlannerTest
public import ProofLib.Testing.LimbSmtTest
public import ProofLib.Testing.ListSliceSolverTest
public import ProofLib.Testing.NatAlgebraSolverTest
public import ProofLib.Testing.CondAndListSumSolverTest
public import ProofLib.Testing.EncCursorSolverTest
public import ProofLib.Testing.VDec.AtomicsFramesTests
public import ProofLib.Testing.VDec.Smoke
public import ProofLib.Testing.VDec.FnLiftTests
public import ProofLib.Testing.VDec.IrBvTests
public import ProofLib.Testing.VDec.ExtractTests
public import ProofLib.Testing.VDec.StateExtractTests
public import ProofLib.Testing.VDec.Wave4ExtractTests
public import ProofLib.Testing.VDec.Wave5Tests
public import ProofLib.Testing.VDec.Wave6Tests
public import ProofLib.Testing.VDec.Wave7Tests
public import ProofLib.Testing.VDec.HighIRTests
public import ProofLib.Testing.VDec.JumpTableTests
public import ProofLib.Testing.VDec.LensTests
public import ProofLib.Testing.VDec.MonadicExtractTests
public import ProofLib.Testing.VDec.TransferTests
public import ProofLib.Testing.VDec.CyclicPureEmitTests
public import ProofLib.Testing.VDec.CrossOpt.ClassifyTests
public import ProofLib.Testing.VDec.CrossOpt.ScoreTests
public import ProofLib.Testing.VDec.CrossOptTests
public import ProofLib.Testing.VDec.AutoEquivTests
public import ProofLib.Testing.VDec.InvSynthTests
public import ProofLib.Testing.VDec.CompilerCapstoneTests
public import ProofLib.Testing.VDec.BroadLangTests
public import ProofLib.Testing.VDec.Wave1RetroTests
public import ProofLib.Testing.VDec.LiftCeilingU1U3U6Tests
public import ProofLib.Testing.VDec.GenericNeonLd1Tests
public import ProofLib.Testing.VDec.MonoReuseTests
public import ProofLib.Testing.VDec.FrameRelaxTests
public import ProofLib.Testing.VDec.StackProbeLoopTests
public import ProofLib.Testing.VDec.CallPreserveDAndUndefTests
public import ProofLib.Testing.VDec.HighLiftTests
public import ProofLib.Testing.VDec.CodegenFixesTests
public import ProofLib.Testing.VDec.ErgonomicsTests
public import ProofLib.Testing.VDec.BatchV0762Tests
public import ProofLib.Testing.VDec.HighRoiBatchTests
public import ProofLib.Testing.VDec.Wave2DecompileTests
public import ProofLib.Testing.VDec.Wave2InfraTests
public import ProofLib.Testing.VDec.FnStackArgsTests
public import ProofLib.Testing.VDec.NeonSimdVDecTests
public import ProofLib.Testing.VDec.StuckExitCallIndirectVregTests
public import ProofLib.Testing.VDec.IrTacticsPerfTests
public import ProofLib.Testing.VDec.LiftMacroV2Tests
public import ProofLib.Testing.VDec.MProgAutoTests
public import ProofLib.Testing.VDec.MProgTheoryTests
public import ProofLib.Testing.VDec.Wave7ErgonomicsTests
public import ProofLib.Testing.FulminateTests
public import ProofLib.Testing.AbiFlavorTests
public import ProofLib.Testing.OsPortableModelTests
public import ProofLib.Testing.IpmTests
public import ProofLib.Testing.IpmDslTests
public import ProofLib.Testing.AbiV2Tests
public import ProofLib.Testing.VDec.VDecV2Tests
public import ProofLib.Testing.Effects.Specs
public import ProofLib.Testing.Effects.Soundness
public import ProofLib.Testing.Effects.DitProofs
public import ProofLib.Testing.Effects.CtUpperProof
public import ProofLib.Testing.Effects.CatEquivProof
public import ProofLib.Testing.Effects.ResourcesTest
public import ProofLib.Testing.PlacementTransportTests
public import ProofLib.Testing.BitOpsLimbsTests
public import ProofLib.Testing.StackFrameBvSolvePerfTests

/-!
# ProofLib Regression & Soundness Test Umbrella (`ProofLib.Testing`)

- **Layer / Role**: Untrusted regression test umbrella (`ProofLib:Testing`).
- **Purpose**: Re-exports all `ProofLib` regression, tactic, codec, virtual-memory, sealing,
  axiom-audit, and trusted-closure test suites built by `lake build Testing`.
-/
