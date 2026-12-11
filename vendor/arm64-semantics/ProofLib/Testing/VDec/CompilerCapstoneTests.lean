/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicBridge
public import ProofLib.VDec.Extract.Bridge
public import ProofLib.VDec.Transfer.AutoEquiv
public import ProofLib.VDec.Transfer.Imperative
public import ProofLib.VDec.High.Lens
public import ProofLib.VDec.High.Control
import ProofLib.VDec.Lift.FnCert
import ProofLib.VDec.High.Fuse
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics

/-!
# Compiler-Scale VDec Capstone Verification Suite (`ProofLib.Testing.VDec.CompilerCapstoneTests`)

End-to-end Lean 4 kernel capstone exercising all five VDec verification pillars together on real
Clang `-O2 -g` (`zig cc -target aarch64-linux-musl -mcpu=generic+lse -O2`) AArch64 `CodeAtom`s
compiled from a multi-pass bytecode IR optimizer pipeline, each certified by
`checkFnDecompiled ... = true` (`by decide +kernel`) and lifted to closed `AtomSep.AbiCallOk`
theorems with strict `[propext, Classical.choice, Quot.sound]` axiom pins:

1. **Shared `O(F)` Struct Lenses & Codecs**:
   - `IrInst` (5 fields, 32B) via `StructSchema` + `writeOptPatches` `StructCodec`.
   - `PassStats` (4 fields, 32B) via `StructSchema` + `FieldLens`es + `StructCodec`.
2. **Real `-O2` 10-Arm Jump-Table `switch` (`eval_opcode_switch_abiCallOk`)**:
   - Real Clang `-O2` `.rodata` jump-table `eval_opcode_switchAtom` (38 insns) + 10-byte `.rodata`
     table `eval_opcode_switchTableAtom`, discharging `.rodata` from `RODataAtomLoaded` in `ctx`.
3. **Real `-O2` SC Atomic Metric Counter (`bump_atomic_metric_abiCallOk`)**:
   - Real Clang `-O2` `ldaddal x1, x0, [x0]; ret` (`bump_atomic_metricAtom`) via `MProg.atomicRmw`.
4. **Automated `VDec-TV` Monomorphized Clone Transfer (`fold_lane_clone_equiv`,
   `fold_lane_i64_transfer_abiCallOk`)**:
   - Real `-O2` monomorphized lane helpers `fold_lane_u64Atom` & `fold_lane_i64Atom`: equivalence
     closed in 2 lines via `vdec_tv_pure` and transferred via `liftFnAtom_autoEquiv_pure_reg`.
5. **Real `-O2` Mutating Pass Loop with Synthesized Houdini Invariant
   (`pass_loop_capstone_abiCallOk`)**:
   - Real `-O2` `const_fold_passAtom` mutating `PassStats.checksumLens` while preserving
     `PassStats.passTagLens`, `PassStats.foldedLens`, and `PassStats.rewrittenLens` via
     `readFieldRW_writeFieldRW_of_schema_ne`, verbatim Houdini invariant, `n.toNat` measure, and
     `VDec.Transfer.whileStepM_ok`.
6. **Compositional Interprocedural Pipeline (`ir_pipeline_capstone_abiCallOk`)**:
   - Real `-O2` `run_ir_core_stageAtom` (16 insns, 3 direct `BL` call sites) composing the verified
     `eval_opcode_switch_abiCallOk`, `fold_lane_i64_transfer_abiCallOk`, and
     `bump_atomic_metric_abiCallOk` callees through `CalleeEnv` (`MProg.doCall`) and
     `calleeAbiEnv_3` into one closed top-level `AtomSep.AbiCallOk`.
-/

public section

set_option autoImplicit false

namespace VDec.Testing.CompilerCapstone

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High
open VDec.Transfer

/-! ## Shared Helpers -/

private abbrev capstoneCalleeSymLocs : List (Loc × SymVal) :=
  [(.gpr 19#5, .savedCallee .x19), (.gpr 20#5, .savedCallee .x20),
   (.gpr 21#5, .savedCallee .x21), (.gpr 22#5, .savedCallee .x22),
   (.gpr 23#5, .savedCallee .x23), (.gpr 24#5, .savedCallee .x24),
   (.gpr 25#5, .savedCallee .x25), (.gpr 26#5, .savedCallee .x26),
   (.gpr 27#5, .savedCallee .x27), (.gpr 28#5, .savedCallee .x28),
   (.gpr 29#5, .savedCallee .x29), (.gpr 30#5, .savedCallee .x30)]

private def mkBin (ssaLocs : List (Loc × Ty)) : FnBlockInHint :=
  { spOff := 0, symLocs := capstoneCalleeSymLocs, ssaLocs := ssaLocs, hasFlags := false }

private theorem readOptBytes_map_some :
    ∀ bs : List (BitVec 8), readOptBytes (bs.map some) = some bs
  | [] => rfl
  | _ :: rest => by simp [readOptBytes, readOptBytes_map_some rest]

private theorem readRW1_hit (p v : BitVec 64) :
    readRWRegions [RWRegion.init p (Arm64.leBytes64 v)] p .X64 = .hit (Arm64.leBytes64 v) := by
  have htake : (Arm64.leBytes64 v).take 8 = Arm64.leBytes64 v :=
    List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readRWRegions, RWRegion.init, List.length_map, AtomSep.Pure.leBytes64_length,
    BitVec.sub_self, BitVec.toNat_zero, MemWidth.bytes, Nat.zero_add, Nat.le_refl, decide_true,
    ↓reduceIte, readOptSlice, List.drop_zero, ← List.map_take, htake, readOptBytes_map_some]

private theorem writeRW1_some (p v w : BitVec 64) :
    writeRWRegions [RWRegion.init p (Arm64.leBytes64 v)] p (Arm64.leBytes64 w) =
      some [RWRegion.init p (Arm64.leBytes64 w)] := by
  have hdrop : ((Arm64.leBytes64 v).map some).drop 8 = [] :=
    List.drop_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [writeRWRegions, RWRegion.init, List.length_map, AtomSep.Pure.leBytes64_length,
    BitVec.sub_self, BitVec.toNat_zero, Nat.zero_add, Nat.le_refl, decide_true, ↓reduceIte,
    writeOptSlice, List.take_zero, List.nil_append, hdrop, List.append_nil]

private theorem abiCallOk_conseq_ctx
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {spec target : AbiSpec}
    (hneed : spec.stackNeed ≤ target.stackNeed)
    (hpre : ∀ rb, ctx ∗ target.pre rb ⊢ spec.pre rb)
    (hpost : ∀ rb rb', spec.post rb rb' ⊢ target.post rb rb')
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx target := by
  intro rb cap hsp hle
  have hdup :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) ⊢
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ spec.pre rb) := by
    conv => lhs; rw [pers_dup ctx]
    have hperm :
        ((ctx ∗ ctx) ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ target.pre rb) =
          ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗ (ctx ∗ target.pre rb)) := by sep_perm
    rw [hperm]
    exact Entails.trans (sepConj_mono_right _ (hpre rb)) (by sep_perm)
  refine Reaches.conseq hdup
    (fun _ => sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hpost rb rb')))))
    (hok rb cap hsp (Nat.le_trans hneed hle))

private theorem readMemRegions_head_byte (base : BitVec 64) (bs : List (BitVec 8))
    (rest : List ReadRegion) (i : Nat) (hi : i < bs.length) (h64 : i < 2 ^ 64) :
    readMemRegions ((base, bs) :: rest) (base + BitVec.ofNat 64 i) .B8 = some [bs[i]] := by
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    rw [show base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i by bv_omega]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64]
  simp only [readMemRegions, hsub, MemWidth.bytes]
  have hle : i + 1 ≤ bs.length := by omega
  simp only [decide_eq_true hle, ↓reduceIte]
  congr 1
  simp only [AtomSep.Pure.readSlice]
  cases hd : bs.drop i with
  | nil =>
    have := congrArg List.length hd
    simp only [List.length_drop, List.length_nil] at this
    omega
  | cons b tl =>
    have hb : b = bs[i] := by
      have h0 : (bs.drop i)[0]'(by rw [hd]; simp) = b := by simp [hd]
      simpa [List.getElem_drop] using h0.symm
    simp [hb]

private theorem bitvec_and63_toNat (b : BitVec 64) : (b &&& 63#64).toNat = b.toNat % 64 := by
  have : (b &&& 63#64).toNat = b.toNat % 2 ^ 6 := by
    simpa [BitVec.toNat_and] using Nat.and_two_pow_sub_one_eq_mod b.toNat 6
  simpa using this

private theorem condHolds_ne_subPState_one (x : BitVec 64) :
    Arm64.ConditionHolds .NE (subPState x 1#64) = !(x == 1#64) := by
  simp [Arm64.ConditionHolds, subPState_z]

/-- Read the `j`-th little-endian 64-bit word from a raw byte buffer. -/
@[expose] def u64At (bs : List (BitVec 8)) (j : Nat) : BitVec 64 :=
  Arm64.word64OfBytesLE (AtomSep.Pure.readSlice bs (8 * j) 8) 0

/-- Pure functional reference sum of `count` consecutive 64-bit little-endian words starting at
    word index `start`. -/
@[expose] def sumU64Slice (bs : List (BitVec 8)) : Nat → Nat → BitVec 64
  | _, 0 => 0#64
  | start, k + 1 => u64At bs start + sumU64Slice bs (start + 1) k

private theorem affine_ptr_nat {base0 cur n0 n : BitVec 64}
    (hnoWrap : base0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hle_ptr : base0 ≤ cur) (hle_n : n ≤ n0)
    (haff : cur + 8#64 * n = base0 + 8#64 * n0) :
    cur.toNat + 8 * n.toNat = base0.toNat + 8 * n0.toNat ∧
    (cur - base0).toNat = 8 * (n0.toNat - n.toNat) ∧
    cur = base0 + BitVec.ofNat 64 (8 * (n0.toNat - n.toNat)) := by
  have hcurLt : cur.toNat < 2 ^ 64 := cur.isLt
  have hle_ptrN : base0.toNat ≤ cur.toNat := BitVec.le_def.mp hle_ptr
  have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
  have htoNat := congrArg BitVec.toNat haff
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat] at htoNat
  have h8mod : 8 % 2 ^ 64 = 8 := by decide
  rw [h8mod] at htoNat
  have h8n : (8 * n.toNat) % 2 ^ 64 = 8 * n.toNat := Nat.mod_eq_of_lt (by omega)
  have h8n0 : (8 * n0.toNat) % 2 ^ 64 = 8 * n0.toNat := Nat.mod_eq_of_lt (by omega)
  have hrhs : (base0.toNat + 8 * n0.toNat) % 2 ^ 64 = base0.toNat + 8 * n0.toNat :=
    Nat.mod_eq_of_lt hnoWrap
  rw [h8n, h8n0, hrhs] at htoNat
  have hsum : cur.toNat + 8 * n.toNat = base0.toNat + 8 * n0.toNat := by
    by_cases hlt : cur.toNat + 8 * n.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hlt] at htoNat; exact htoNat
    · have hlt2 : cur.toNat + 8 * n.toNat - 2 ^ 64 < 2 ^ 64 := by omega
      have hmod : (cur.toNat + 8 * n.toNat) % 2 ^ 64 = cur.toNat + 8 * n.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hmod] at htoNat
      omega
  have hdiff : (cur - base0).toNat = 8 * (n0.toNat - n.toNat) := by
    rw [BitVec.toNat_sub_of_le hle_ptr]; omega
  have hcurEq : cur = base0 + BitVec.ofNat 64 (8 * (n0.toNat - n.toNat)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hsum, hdiff, hcurEq⟩

private theorem affine_ptr_step {base0 cur n0 n : BitVec 64}
    (hnoWrap : base0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hle_ptr : base0 ≤ cur) (hle_n : n ≤ n0)
    (haff : cur + 8#64 * n = base0 + 8#64 * n0)
    (hn : n ≠ 0#64) :
    ((cur + 8#64) - base0) % 8#64 = 0#64 ∧
    base0 ≤ cur + 8#64 ∧
    n - 1#64 ≤ n0 ∧
    (cur + 8#64) + 8#64 * (n - 1#64) = base0 + 8#64 * n0 ∧
    (n - 1#64).toNat < n.toNat ∧
    (n - 1#64).toNat = n.toNat - 1 := by
  have ⟨hsum, _, _⟩ := affine_ptr_nat hnoWrap hle_ptr hle_n haff
  have hle_ptrN : base0.toNat ≤ cur.toNat := BitVec.le_def.mp hle_ptr
  have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hle_n
  have hnPos : 0 < n.toNat :=
    Nat.pos_of_ne_zero fun h0 => hn (BitVec.eq_of_toNat_eq (by simp [h0]))
  have h1le : 1#64 ≤ n := BitVec.le_def.mpr (by simp only [BitVec.toNat_ofNat]; omega)
  have hsubNat : (n - 1#64).toNat = n.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le h1le]; rfl
  have hcur8Nat : (cur + 8#64).toNat = cur.toNat + 8 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8, Nat.mod_eq_of_lt (by omega)]
  have hle_ptr' : base0 ≤ cur + 8#64 := BitVec.le_def.mpr (by omega)
  have hmod' : ((cur + 8#64) - base0) % 8#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_umod, BitVec.toNat_sub_of_le hle_ptr', hcur8Nat]
    simp only [BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8]
    have hmul : cur.toNat + 8 - base0.toNat = 8 * (n0.toNat - n.toNat + 1) := by omega
    rw [hmul, Nat.mul_mod_right]
  have hle_n' : n - 1#64 ≤ n0 := BitVec.le_def.mpr (by omega)
  have haff' : (cur + 8#64) + 8#64 * (n - 1#64) = base0 + 8#64 * n0 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, hcur8Nat, hsubNat, BitVec.toNat_ofNat]
    have h8 : 8 % 2 ^ 64 = 8 := by decide
    rw [h8]
    have h1 : (8 * (n.toNat - 1)) % 2 ^ 64 = 8 * (n.toNat - 1) := Nat.mod_eq_of_lt (by omega)
    have h2 : (8 * n0.toNat) % 2 ^ 64 = 8 * n0.toNat := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnoWrap]
    omega
  exact ⟨hmod', hle_ptr', hle_n', haff', by omega, hsubNat⟩

private theorem readElem64_to_readStateMem (ro : List ReadRegion) (base : BitVec 64)
    (obs : List (Option (BitVec 8))) (rest : List RWRegion) (i : Nat) (v : BitVec 64)
    (hi : 8 * i + 8 ≤ obs.length) (hoff : 8 * i < 2 ^ 64)
    (hval : readElem64 obs i = some v) :
    ∃ bs, readStateMem ro ((base, obs) :: rest) (base + BitVec.ofNat 64 (8 * i)) .X64 = some bs ∧
      Arm64.word64OfBytesLE bs 0 = v := by
  have hsub : (base + BitVec.ofNat 64 (8 * i) - base).toNat = 8 * i := by
    rw [show base + BitVec.ofNat 64 (8 * i) - base = BitVec.ofNat 64 (8 * i) by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff]
  dsimp only [readElem64, readOptField, FieldLens.u64] at hval
  cases hbytes : readOptBytes (readOptSlice obs (8 * i) 8) with
  | none => simp [hbytes] at hval
  | some bs =>
    simp only [hbytes, Arm64.MemWidth.bytes, hi, decide_true, ↓reduceIte, Option.map_some] at hval
    injection hval with hval
    refine ⟨bs, ?_, hval⟩
    simp only [readStateMem, readRWRegions, hsub, Arm64.MemWidth.bytes, hi, decide_true,
      ↓reduceIte, hbytes]

private theorem readStateMem_ro_disjoint_rw
    (roBase rwBase : BitVec 64) (dq : Dfrac) (roBytes : List (BitVec 8))
    (obs : List (Option (BitVec 8))) (i : Nat)
    (hi : 8 * i + 8 ≤ roBytes.length)
    (hroWrap : roBase.toNat + roBytes.length < 2 ^ 64)
    (hrwWrap : rwBase.toNat + obs.length < 2 ^ 64)
    (hdisj : rwBase.toNat + obs.length ≤ roBase.toNat ∨ roBase.toNat + roBytes.length ≤ rwBase.toNat) :
    readStateMem (sepRegionsToMem [(roBase, dq, roBytes)]) [(rwBase, obs)]
      (roBase + BitVec.ofNat 64 (8 * i)) .X64 =
      some (AtomSep.Pure.readSlice roBytes (8 * i) 8) := by
  let addr := roBase + BitVec.ofNat 64 (8 * i)
  have haddrNat : addr.toNat = roBase.toNat + 8 * i := by
    dsimp only [addr]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hmiss : ¬ ((addr - rwBase).toNat + 8 ≤ obs.length) := by
    by_cases hle : rwBase ≤ addr
    · have hleN : rwBase.toNat ≤ addr.toNat := BitVec.le_def.mp hle
      rw [BitVec.toNat_sub_of_le hle]
      rcases hdisj with h1 | h2 <;> omega
    · have hltN : addr.toNat < rwBase.toNat := BitVec.not_le.mp hle
      have hsub : (addr - rwBase).toNat = 2 ^ 64 + addr.toNat - rwBase.toNat := by
        rw [BitVec.toNat_sub]
        have hlt2 : 2 ^ 64 - rwBase.toNat + addr.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt2]
        omega
      omega
  have hoff : (addr - roBase).toNat = 8 * i := by
    have hsub : addr - roBase = BitVec.ofNat 64 (8 * i) := by dsimp only [addr]; bv_omega
    rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  change readStateMem (sepRegionsToMem [(roBase, dq, roBytes)]) [(rwBase, obs)] addr .X64 =
      some (AtomSep.Pure.readSlice roBytes (8 * i) 8)
  simp only [readStateMem, readRWRegions, Arm64.MemWidth.bytes, hmiss, decide_false,
    Bool.false_eq_true, ↓reduceIte, sepRegionsToMem, List.map_cons, List.map_nil,
    readMemRegions, hoff, hi, decide_true]

/-! ## Pillar 1: Shared `O(F)` Struct Lenses & Codecs (`IrInst`, `PassStats`) -/

/-- Typed layout for bytecode IR instruction `struct IrInst` (32 bytes, 5 fields). -/
structure IrInst where
  dst : BitVec 64
  src1 : BitVec 64
  src2 : BitVec 64
  op : BitVec 32
  flags : BitVec 32
  deriving DecidableEq, Repr, Inhabited

namespace IrInst

@[expose] def dstLens : FieldLens (BitVec 64) := FieldLens.u64 0
@[expose] def src1Lens : FieldLens (BitVec 64) := FieldLens.u64 8
@[expose] def src2Lens : FieldLens (BitVec 64) := FieldLens.u64 16
@[expose] def opLens : FieldLens (BitVec 32) := FieldLens.u32 24
@[expose] def flagsLens : FieldLens (BitVec 32) := FieldLens.u32 28

@[expose] def schema : StructSchema where
  size := 32
  spans := [dstLens.span, src1Lens.span, src2Lens.span, opLens.span, flagsLens.span]

theorem schema_valid : schema.isSortedNonOverlapping = true := by decide +kernel

theorem dst_flags_disjoint : dstLens.span.disjoint flagsLens.span = true :=
  StructSchema.disjoint_of_ne schema schema_valid (i := 0) (j := 4)
    (by decide) (by decide) (by decide)

theorem op_flags_disjoint : opLens.span.disjoint flagsLens.span = true :=
  StructSchema.disjoint_of_ne schema schema_valid (i := 3) (j := 4)
    (by decide) (by decide) (by decide)

@[expose] def codec : StructCodec IrInst where
  size := 32
  decode := fun obs => do
    let dst ← readOptField dstLens obs
    let src1 ← readOptField src1Lens obs
    let src2 ← readOptField src2Lens obs
    let op ← readOptField opLens obs
    let flags ← readOptField flagsLens obs
    some { dst := dst, src1 := src1, src2 := src2, op := op, flags := flags }
  encode := fun s =>
    writeOptPatches (List.replicate 32 (none : Option (BitVec 8))) [
      FieldPatch.ofLens dstLens s.dst,
      FieldPatch.ofLens src1Lens s.src1,
      FieldPatch.ofLens src2Lens s.src2,
      FieldPatch.ofLens opLens s.op,
      FieldPatch.ofLens flagsLens s.flags
    ]
  encode_len := fun _ =>
    (writeOptPatches_length _ _ schema schema_valid rfl
      (by rw [List.length_replicate]; exact Nat.le_refl _)).trans List.length_replicate
  decode_encode := fun s => by
    let obs0 : List (Option (BitVec 8)) := List.replicate 32 none
    let ps : List FieldPatch := [
      FieldPatch.ofLens dstLens s.dst,
      FieldPatch.ofLens src1Lens s.src1,
      FieldPatch.ofLens src2Lens s.src2,
      FieldPatch.ofLens opLens s.op,
      FieldPatch.ofLens flagsLens s.flags
    ]
    have hlen0 : schema.size ≤ obs0.length := by
      rw [List.length_replicate]; exact Nat.le_refl _
    have hps_len : ps.length = 5 := rfl
    have hr0 := readOptField_writeOptPatches_at obs0 ps schema schema_valid rfl hlen0 dstLens s.dst 0 (by rw [hps_len]; decide) rfl
    have hr1 := readOptField_writeOptPatches_at obs0 ps schema schema_valid rfl hlen0 src1Lens s.src1 1 (by rw [hps_len]; decide) rfl
    have hr2 := readOptField_writeOptPatches_at obs0 ps schema schema_valid rfl hlen0 src2Lens s.src2 2 (by rw [hps_len]; decide) rfl
    have hr3 := readOptField_writeOptPatches_at obs0 ps schema schema_valid rfl hlen0 opLens s.op 3 (by rw [hps_len]; decide) rfl
    have hr4 := readOptField_writeOptPatches_at obs0 ps schema schema_valid rfl hlen0 flagsLens s.flags 4 (by rw [hps_len]; decide) rfl
    change (do
      let dst ← readOptField dstLens (writeOptPatches obs0 ps)
      let src1 ← readOptField src1Lens (writeOptPatches obs0 ps)
      let src2 ← readOptField src2Lens (writeOptPatches obs0 ps)
      let op ← readOptField opLens (writeOptPatches obs0 ps)
      let flags ← readOptField flagsLens (writeOptPatches obs0 ps)
      some { dst := dst, src1 := src1, src2 := src2, op := op, flags := flags }) = some s
    rw [hr0, hr1, hr2, hr3, hr4]
    rfl

end IrInst

/-- Typed layout for pass telemetry `struct PassStats` (32 bytes, 4 fields). -/
structure PassStats where
  folded : BitVec 64
  rewritten : BitVec 64
  checksum : BitVec 64
  passTag : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace PassStats

@[expose] def foldedLens : FieldLens (BitVec 64) := FieldLens.u64 0
@[expose] def rewrittenLens : FieldLens (BitVec 64) := FieldLens.u64 8
@[expose] def checksumLens : FieldLens (BitVec 64) := FieldLens.u64 16
@[expose] def passTagLens : FieldLens (BitVec 64) := FieldLens.u64 24

@[expose] def schema : StructSchema where
  size := 32
  spans := [foldedLens.span, rewrittenLens.span, checksumLens.span, passTagLens.span]

theorem schema_valid : schema.isSortedNonOverlapping = true := by decide +kernel

theorem checksum_passTag_disjoint : checksumLens.span.disjoint passTagLens.span = true :=
  StructSchema.disjoint_of_ne schema schema_valid (i := 2) (j := 3)
    (by decide) (by decide) (by decide)

@[expose] def encodeRaw (s : PassStats) : List (BitVec 8) :=
  Arm64.leBytes64 s.folded ++ Arm64.leBytes64 s.rewritten ++
    Arm64.leBytes64 s.checksum ++ Arm64.leBytes64 s.passTag

theorem encodeRaw_length (s : PassStats) : (encodeRaw s).length = 32 := by
  simp [encodeRaw, AtomSep.Pure.leBytes64_length]

private theorem encodeRaw_take8 (a b c d : BitVec 64) :
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d).take 8 =
      Arm64.leBytes64 a := by
  simp only [List.append_assoc]
  rw [List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
  exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])

private theorem encodeRaw_drop8 (a b c d : BitVec 64) :
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d).drop 8 =
      Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d := by
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
  simp [AtomSep.Pure.leBytes64_length]

private theorem encodeRaw_drop16 (a b c d : BitVec 64) :
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d).drop 16 =
      Arm64.leBytes64 c ++ Arm64.leBytes64 d := by
  rw [show (16 : Nat) = 8 + 8 from rfl, ← List.drop_drop, encodeRaw_drop8]
  simp only [List.append_assoc]
  rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
  simp [AtomSep.Pure.leBytes64_length]

private theorem encodeRaw_drop24 (a b c d : BitVec 64) :
    (Arm64.leBytes64 a ++ Arm64.leBytes64 b ++ Arm64.leBytes64 c ++ Arm64.leBytes64 d).drop 24 =
      Arm64.leBytes64 d := by
  rw [show (24 : Nat) = 16 + 8 from rfl, ← List.drop_drop, encodeRaw_drop16]
  rw [List.drop_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
  simp [AtomSep.Pure.leBytes64_length]

@[expose] def codec : StructCodec PassStats :=
  StructCodec.ofBytes 32
    (fun bs =>
      if bs.length == 32 then
        some {
          folded := Arm64.word64OfBytesLE (bs.take 8) 0
          rewritten := Arm64.word64OfBytesLE ((bs.drop 8).take 8) 0
          checksum := Arm64.word64OfBytesLE ((bs.drop 16).take 8) 0
          passTag := Arm64.word64OfBytesLE (bs.drop 24) 0
        }
      else none)
    encodeRaw
    encodeRaw_length
    (fun s => by
      have hlen := encodeRaw_length s
      have h0 : (encodeRaw s).take 8 = Arm64.leBytes64 s.folded := encodeRaw_take8 _ _ _ _
      have h1 : ((encodeRaw s).drop 8).take 8 = Arm64.leBytes64 s.rewritten := by
        dsimp only [encodeRaw]
        rw [encodeRaw_drop8, List.append_assoc,
          List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
          List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
      have h2 : ((encodeRaw s).drop 16).take 8 = Arm64.leBytes64 s.checksum := by
        dsimp only [encodeRaw]
        rw [encodeRaw_drop16,
          List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
          List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
      have h3 : (encodeRaw s).drop 24 = Arm64.leBytes64 s.passTag := encodeRaw_drop24 _ _ _ _
      simp [hlen, h0, h1, h2, h3, AtomSep.Pure.word64OfBytesLE_leBytes64])

theorem encode_length (s : PassStats) : (codec.encode s).length = 32 :=
  codec.encode_len s

theorem readOptField_checksumLens (s : PassStats) :
    readOptField checksumLens (codec.encode s) = some s.checksum := by
  have hlen := encodeRaw_length s
  have hdrop : ((encodeRaw s).map some).drop 16 =
      (Arm64.leBytes64 s.checksum ++ Arm64.leBytes64 s.passTag).map some := by
    rw [← List.map_drop]; dsimp only [encodeRaw]; rw [encodeRaw_drop16]
  have htake : ((Arm64.leBytes64 s.checksum ++ Arm64.leBytes64 s.passTag).map some).take 8 =
      (Arm64.leBytes64 s.checksum).map some := by
    rw [List.map_append, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readOptField, checksumLens, FieldLens.u64, Arm64.MemWidth.bytes, codec,
    StructCodec.ofBytes, readOptSlice, hdrop, htake, readOptBytes_map_some, Option.map_some,
    AtomSep.Pure.word64OfBytesLE_leBytes64, List.length_map, hlen]
  rfl

theorem readOptField_passTagLens (s : PassStats) :
    readOptField passTagLens (codec.encode s) = some s.passTag := by
  have hlen := encodeRaw_length s
  have hdrop : ((encodeRaw s).map some).drop 24 = (Arm64.leBytes64 s.passTag).map some := by
    rw [← List.map_drop]; dsimp only [encodeRaw]; rw [encodeRaw_drop24]
  have htake : ((Arm64.leBytes64 s.passTag).map some).take 8 =
      (Arm64.leBytes64 s.passTag).map some :=
    List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  simp only [readOptField, passTagLens, FieldLens.u64, Arm64.MemWidth.bytes, codec,
    StructCodec.ofBytes, readOptSlice, hdrop, htake, readOptBytes_map_some, Option.map_some,
    AtomSep.Pure.word64OfBytesLE_leBytes64, List.length_map, hlen]
  rfl

theorem writeOptField_checksumLens (s : PassStats) (newSum : BitVec 64) :
    writeOptField checksumLens (codec.encode s) newSum =
      codec.encode { s with checksum := newSum } := by
  have htake16 : ((encodeRaw s).map some).take 16 =
      (Arm64.leBytes64 s.folded ++ Arm64.leBytes64 s.rewritten).map some := by
    rw [← List.map_take]
    refine congrArg (List.map some) ?_
    dsimp only [encodeRaw]
    rw [List.append_assoc (Arm64.leBytes64 s.folded ++ Arm64.leBytes64 s.rewritten),
      List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length])]
    exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])
  have hdrop24 : ((encodeRaw s).map some).drop 24 = (Arm64.leBytes64 s.passTag).map some := by
    rw [← List.map_drop]; dsimp only [encodeRaw]; rw [encodeRaw_drop24]
  simp only [writeOptField, checksumLens, FieldLens.u64, codec, StructCodec.ofBytes,
    writeOptSlice, List.length_map, AtomSep.Pure.leBytes64_length, htake16, hdrop24]
  simp only [encodeRaw, List.map_append, List.append_assoc]

end PassStats

/-! ## Pillar 2: Real Clang `-O2` 10-Arm Jump-Table `switch` (`eval_opcode_switch`) -/

@[expose] def eval_opcode_switchAtomId : AtomId := ⟨"mini_ir_pass", 1⟩
@[expose] def eval_opcode_switchTableAtomId : AtomId := ⟨"mini_ir_pass", 2⟩
@[expose] def bump_atomic_metricAtomId : AtomId := ⟨"mini_ir_pass", 3⟩
@[expose] def fold_lane_u64AtomId : AtomId := ⟨"mini_ir_pass", 4⟩
@[expose] def fold_lane_i64AtomId : AtomId := ⟨"mini_ir_pass", 5⟩
@[expose] def const_fold_passAtomId : AtomId := ⟨"mini_ir_pass", 9⟩
@[expose] def run_ir_core_stageAtomId : AtomId := ⟨"mini_ir_pass", 27⟩

/-- Real Clang `-O2` 10-byte `.rodata` jump table for `eval_opcode_switch`. -/
@[expose] def eval_opcode_switchTableAtom : ObjDataAtom :=
  { id := eval_opcode_switchTableAtomId
    debugName := ".rodata.eval_opcode_switch"
    kind := .rodata
    align := 1
    size := 10
    bytes := [0x00#8, 0x10#8, 0x09#8, 0x0c#8, 0x02#8, 0x12#8, 0x16#8, 0x0e#8, 0x1b#8, 0x04#8]
    relocs := [] }

/-- Real Clang `-O2` 10-arm `.rodata` jump-table `eval_opcode_switch(op, a, b)` (38 insns). -/
@[expose] def eval_opcode_switchAtom : CodeAtom :=
  { id := eval_opcode_switchAtomId
    debugName := ".text.eval_opcode_switch"
    align := 4
    bytes := [
      0x1f#8, 0x24#8, 0x00#8, 0xf1#8, 0xe8#8, 0x03#8, 0x00#8, 0x54#8,
      0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8,
      0x89#8, 0x00#8, 0x00#8, 0x10#8, 0x0a#8, 0x69#8, 0x60#8, 0x38#8,
      0x29#8, 0x09#8, 0x0a#8, 0x8b#8, 0x20#8, 0x01#8, 0x1f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x28#8, 0x04#8, 0x01#8, 0x8b#8, 0x49#8, 0x08#8, 0x02#8, 0x8b#8,
      0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x00#8, 0x05#8, 0x00#8, 0x91#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x28#8, 0x08#8, 0x00#8, 0x91#8,
      0x00#8, 0x7d#8, 0x02#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x40#8, 0x7c#8, 0x01#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0x8a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x28#8, 0x24#8, 0xc2#8, 0x9a#8, 0xa9#8, 0x01#8, 0x80#8, 0x52#8,
      0x00#8, 0x01#8, 0x09#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0x40#8, 0x00#8, 0x01#8, 0xcb#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8,
      0xe0#8, 0xdd#8, 0x97#8, 0x52#8, 0xa0#8, 0xd5#8, 0xbb#8, 0x72#8,
      0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x28#8, 0x20#8, 0xc2#8, 0x9a#8,
      0x00#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x8, kind := .adrpHi21, target := .atom eval_opcode_switchTableAtomId 0, addend := 0 },
      { offset := 0xc, kind := .addLo12, target := .atom eval_opcode_switchTableAtomId 0, addend := 0 }
    ] }

/-- Exact 10-arm + default functional specification of `eval_opcode_switch(op, a, b)`. -/
@[expose] def evalOpcodeSpec (op a b : BitVec 64) : BitVec 64 :=
  match op.toNat with
  | 0 => a + b
  | 1 => a &&& b
  | 2 => (a + 2#64) * b
  | 3 => a * b
  | 4 => a ^^^ b
  | 5 => (a >>> (b &&& 63#64).toNat) ^^^ 13#64
  | 6 => b - a
  | 7 => a ||| b
  | 8 => (a <<< (b &&& 63#64).toNat) + 7#64
  | 9 => a * 3#64 + b * 5#64 + 1#64
  | _ => 0xdeadbeef#64

private def eval_sw_b0 : List (BitVec 8) := [0x1f#8, 0x24#8, 0x00#8, 0xf1#8, 0xe8#8, 0x03#8, 0x00#8, 0x54#8]
private def eval_sw_b1 : List (BitVec 8) := [0x08#8, 0x00#8, 0x00#8, 0x90#8, 0x08#8, 0x01#8, 0x00#8, 0x91#8, 0x89#8, 0x00#8, 0x00#8, 0x10#8, 0x0a#8, 0x69#8, 0x60#8, 0x38#8, 0x29#8, 0x09#8, 0x0a#8, 0x8b#8, 0x20#8, 0x01#8, 0x1f#8, 0xd6#8]
private def eval_sw_b2 : List (BitVec 8) := [0x40#8, 0x00#8, 0x01#8, 0x8b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b3 : List (BitVec 8) := [0x40#8, 0x00#8, 0x01#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b4 : List (BitVec 8) := [0x28#8, 0x04#8, 0x01#8, 0x8b#8, 0x49#8, 0x08#8, 0x02#8, 0x8b#8, 0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x00#8, 0x05#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b5 : List (BitVec 8) := [0x28#8, 0x08#8, 0x00#8, 0x91#8, 0x00#8, 0x7d#8, 0x02#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b6 : List (BitVec 8) := [0x40#8, 0x7c#8, 0x01#8, 0x9b#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b7 : List (BitVec 8) := [0x40#8, 0x00#8, 0x01#8, 0xaa#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b8 : List (BitVec 8) := [0x40#8, 0x00#8, 0x01#8, 0x8a#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b9 : List (BitVec 8) := [0x28#8, 0x24#8, 0xc2#8, 0x9a#8, 0xa9#8, 0x01#8, 0x80#8, 0x52#8, 0x00#8, 0x01#8, 0x09#8, 0xca#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b10 : List (BitVec 8) := [0x40#8, 0x00#8, 0x01#8, 0xcb#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b11 : List (BitVec 8) := [0xe0#8, 0xdd#8, 0x97#8, 0x52#8, 0xa0#8, 0xd5#8, 0xbb#8, 0x72#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
private def eval_sw_b12 : List (BitVec 8) := [0x28#8, 0x20#8, 0xc2#8, 0x9a#8, 0x00#8, 0x1d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def eval_sw_m0 : FnMachBlock :=
  { startOff := 0, insts := [{ inst := .addSubImm .W64 .SUBS .xzr (.gpr 0#5) 9#12 false }],
    term := some { inst := .bCond .HI 0x7c#64 } }
private def eval_sw_m1 : FnMachBlock :=
  { startOff := 8
    insts := [
      { inst := .nop, reloc := .adrpAdd 0 (.atom eval_opcode_switchTableAtomId 0) 0 (.gpr 8#5) },
      { inst := .adr false (.gpr 9#5) 0x10#64, reloc := .adrAnchor 32 },
      { inst := .ldr .W32 .B8 false (.gpr 10#5) (.RegOffset (.gpr 8#5) (.gpr 0#5) .UXTX 0) },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 9#5) (.gpr 10#5) .LSL 2 }]
    term := some { inst := .br (.gpr 9#5), reloc := .jumpTable [(0x0#64, 32), (0x10#64, 96), (0x9#64, 68), (0xc#64, 80), (0x2#64, 40), (0x12#64, 104), (0x16#64, 120), (0xe#64, 88), (0x1b#64, 140), (0x4#64, 48)] } }
private def eval_sw_m2 : FnMachBlock :=
  { startOff := 32, insts := [{ inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m3 : FnMachBlock :=
  { startOff := 40, insts := [{ inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m4 : FnMachBlock :=
  { startOff := 48
    insts := [
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 1#5) (.gpr 1#5) .LSL 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 9#5) (.gpr 2#5) (.gpr 2#5) .LSL 2 },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 1#12 false }]
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m5 : FnMachBlock :=
  { startOff := 68
    insts := [
      { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 1#5) 2#12 false },
      { inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 8#5) (.gpr 2#5) .xzr }]
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m6 : FnMachBlock :=
  { startOff := 80, insts := [{ inst := .dataProc3 .W64 .MADD (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .xzr }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m7 : FnMachBlock :=
  { startOff := 88, insts := [{ inst := .logicalShift .W64 .ORR (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m8 : FnMachBlock :=
  { startOff := 96, insts := [{ inst := .logicalShift .W64 .AND (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m9 : FnMachBlock :=
  { startOff := 104
    insts := [
      { inst := .dataProc2 .W64 .LSRV (.gpr 8#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .moveWide .W32 .MOVZ (.gpr 9#5) 0xd#16 0 },
      { inst := .logicalShift .W64 .EOR (.gpr 0#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 }]
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m10 : FnMachBlock :=
  { startOff := 120, insts := [{ inst := .addSubShift .W64 .SUB (.gpr 0#5) (.gpr 2#5) (.gpr 1#5) .LSL 0 }],
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m11 : FnMachBlock :=
  { startOff := 128
    insts := [
      { inst := .moveWide .W32 .MOVZ (.gpr 0#5) 0xbeef#16 0 },
      { inst := .moveWide .W32 .MOVK (.gpr 0#5) 0xdead#16 16 }]
    term := some { inst := .ret (.gpr 30#5) } }
private def eval_sw_m12 : FnMachBlock :=
  { startOff := 140
    insts := [
      { inst := .dataProc2 .W64 .LSLV (.gpr 8#5) (.gpr 1#5) (.gpr 2#5) },
      { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 7#12 false }]
    term := some { inst := .ret (.gpr 30#5) } }

private def eval_opcode_switchMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [(.atom eval_opcode_switchTableAtomId 0, 0, 0)]
    blocks := [eval_sw_m0, eval_sw_m1, eval_sw_m2, eval_sw_m3, eval_sw_m4, eval_sw_m5,
      eval_sw_m6, eval_sw_m7, eval_sw_m8, eval_sw_m9, eval_sw_m10, eval_sw_m11, eval_sw_m12] }

private def eval_opcode_switchHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    retRegs := [(.gpr 0#5, .i64)]
    blockIns := [
      mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 0#5, .i64), (.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [(.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 2#5, .i64), (.gpr 1#5, .i64)],
      mkBin [],
      mkBin [(.gpr 1#5, .i64), (.gpr 2#5, .i64)]
    ] }

private def eval_sw_ir0 : BasicBlock :=
  { params := [.i64, .i64, .i64]
    ops := [.pure (.const64 0x9#64) [], .pure .sub64 [3, 0], .pure .subFlags64 [4, 1]]
    term := .condBr (.flags .HI 0) 11 [] 1 [5, 3, 4] }
private def eval_sw_ir1 : BasicBlock :=
  { params := [.i64, .i64, .i64]
    ops := [.pure (.symAddr 0 0) [], .pure .add64 [0, 3], .load .B8 false false 0, .pure .zext32to64 [0]]
    term := .switch 0 [(0x0#64, 2, [5, 4]), (0x10#64, 8, [5, 4]), (0x9#64, 5, [4, 5]),
      (0xc#64, 6, [5, 4]), (0x2#64, 3, [5, 4]), (0x12#64, 9, [4, 5]), (0x16#64, 10, [5, 4]),
      (0xe#64, 7, [5, 4]), (0x1b#64, 12, [4, 5]), (0x4#64, 4, [4, 5])] }
private def eval_sw_ir2 : BasicBlock := { params := [.i64, .i64], ops := [.pure .add64 [1, 0]], term := .ret [0] }
private def eval_sw_ir3 : BasicBlock := { params := [.i64, .i64], ops := [.pure .xor64 [1, 0]], term := .ret [0] }
private def eval_sw_ir4 : BasicBlock :=
  { params := [.i64, .i64]
    ops := [.pure (.shl64Imm 1) [1], .pure .add64 [2, 0], .pure (.shl64Imm 2) [2],
      .pure .add64 [3, 0], .pure .add64 [2, 0], .pure (.const64 0x1#64) [], .pure .add64 [1, 0]]
    term := .ret [0] }
private def eval_sw_ir5 : BasicBlock :=
  { params := [.i64, .i64], ops := [.pure (.const64 0x2#64) [], .pure .add64 [2, 0], .pure .mul64 [0, 2]], term := .ret [0] }
private def eval_sw_ir6 : BasicBlock := { params := [.i64, .i64], ops := [.pure .mul64 [1, 0]], term := .ret [0] }
private def eval_sw_ir7 : BasicBlock := { params := [.i64, .i64], ops := [.pure .or64 [1, 0]], term := .ret [0] }
private def eval_sw_ir8 : BasicBlock := { params := [.i64, .i64], ops := [.pure .and64 [1, 0]], term := .ret [0] }
private def eval_sw_ir9 : BasicBlock :=
  { params := [.i64, .i64], ops := [.pure .lsr64 [1, 0], .pure (.const32 0xd#32) [], .pure .zext32to64 [0], .pure .xor64 [2, 0]], term := .ret [0] }
private def eval_sw_ir10 : BasicBlock := { params := [.i64, .i64], ops := [.pure .sub64 [1, 0]], term := .ret [0] }
private def eval_sw_ir11 : BasicBlock :=
  { params := [], ops := [.pure (.const32 0xbeef#32) [], .pure (.const32 0xffff#32) [], .pure .and32 [1, 0],
      .pure (.const32 0xdead0000#32) [], .pure .or32 [1, 0], .pure .zext32to64 [0]], term := .ret [0] }
private def eval_sw_ir12 : BasicBlock :=
  { params := [.i64, .i64], ops := [.pure .shl64 [1, 0], .pure (.const64 0x7#64) [], .pure .add64 [1, 0]], term := .ret [0] }

private def eval_opcode_switchIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [.i64], allocas := []
    blocks := [eval_sw_ir0, eval_sw_ir1, eval_sw_ir2, eval_sw_ir3, eval_sw_ir4, eval_sw_ir5,
      eval_sw_ir6, eval_sw_ir7, eval_sw_ir8, eval_sw_ir9, eval_sw_ir10, eval_sw_ir11, eval_sw_ir12] }

private def eval_sw_offs : List Nat := [0, 8, 32, 40, 48, 68, 80, 88, 96, 104, 120, 128, 140]
private def eval_sw_chunks : List (List (BitVec 8) × List (BitVec 8)) :=
  [([], eval_sw_b0), ([], eval_sw_b1), ([], eval_sw_b2), ([], eval_sw_b3), ([], eval_sw_b4),
   ([], eval_sw_b5), ([], eval_sw_b6), ([], eval_sw_b7), ([], eval_sw_b8), ([], eval_sw_b9),
   ([], eval_sw_b10), ([], eval_sw_b11), ([], eval_sw_b12)]

private theorem eval_opcode_switch_decompiled :
    checkFnDecompiled eval_opcode_switchAtom eval_opcode_switchMachCFG
      eval_opcode_switchHints eval_opcode_switchIR = true :=
  checkFnDecompiled_of_perBlock eval_sw_chunks [] eval_sw_offs (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
        (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
          (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
            (.cons (by decide +kernel) .nil)))))))))))))
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
      (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
        (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
          (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel)
            (.cons (by decide +kernel) .nil)))))))))))))

private theorem eval_opcode_switch_all64 : eval_opcode_switchHints.allBlockIn64 = true := by
  decide +kernel

private theorem eval_opcode_arm9_arith (a b : BitVec 64) :
    a + (a <<< 1) + (b + (b <<< 2)) + 1#64 = a * 3#64 + b * 5#64 + 1#64 := by
  have ha : a + (a <<< 1) = a * 3#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h1 : a.toNat <<< 1 = a.toNat * 2 := by rw [Nat.shiftLeft_eq]
    rw [h1, Nat.add_mod_mod]; congr 1; omega
  have hb : b + (b <<< 2) = b * 5#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have h2 : b.toNat <<< 2 = b.toNat * 4 := by rw [Nat.shiftLeft_eq]
    rw [h2, Nat.add_mod_mod]; congr 1; omega
  rw [ha, hb]

private theorem eval_opcode_switch_eval_spec (symAddr : SymId → BitVec 64) (roAddr : BitVec 64)
    (hro : symAddr 0 = roAddr) (op a b : BitVec 64) :
    evalPure { fn := eval_opcode_switchIR, maxFuel := 13 } symAddr
      [(roAddr, eval_opcode_switchTableAtom.bytes)] [.i64 op, .i64 a, .i64 b] =
      some [.i64 (evalOpcodeSpec op a b)] := by
  dsimp only [evalPure]
  rw [evalPureFuel_succ_blk (blk := eval_sw_ir0) rfl]
  dsimp only [eval_sw_ir0]
  ir_pure_blk_ops
  ir_pure_blk_term
  have hcond : Arm64.ConditionHolds .HI (subPState op 0x9#64) = decide (9 < op.toNat) := by
    simp only [Arm64.ConditionHolds, subPState_c, subPState_z]
    by_cases hgt : 9 < op.toNat
    · have hle : (0x9#64 : BitVec 64) ≤ op := BitVec.le_def.mpr (by simp; omega)
      have hne : op ≠ 0x9#64 := fun heq => by subst heq; simp at hgt
      simp [hle, beq_eq_false_iff_ne.mpr hne, hgt]
    · by_cases heq : op = 0x9#64
      · subst heq; simp
      · have hne9 : op.toNat ≠ 9 := fun h => heq (BitVec.eq_of_toNat_eq (by simp [h]))
        have hnotle : ¬ ((0x9#64 : BitVec 64) ≤ op) := by
          rw [BitVec.le_def]; simp; omega
        simp [hnotle, hgt]
  simp only [hcond]
  by_cases hgt : 9 < op.toNat
  · simp only [hgt, decide_true, ↓reduceIte]
    rw [evalPureFuel_succ_blk (blk := eval_sw_ir11) rfl]
    dsimp only [eval_sw_ir11]
    ir_pure_blk_ops
    unfold evalOpcodeSpec
    match hop : op.toNat with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
    | _ + 10 => rfl
  · simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [evalPureFuel_succ_blk (blk := eval_sw_ir1) rfl]
    dsimp only [eval_sw_ir1]
    ir_pure_blk_ops
    rw [hro, show roAddr + BitVec.ofInt 64 0 = roAddr by bv_omega]
    dsimp only [evalPureOps, envGet, Val.as64]
    have hlt10 : op.toNat < 10 := by omega
    have hopEq : op = BitVec.ofNat 64 op.toNat := BitVec.eq_of_toNat_eq (by simp)
    have hread : readMemRegions [(roAddr, eval_opcode_switchTableAtom.bytes)] (roAddr + op) .B8 =
        some [eval_opcode_switchTableAtom.bytes[op.toNat]'(by simp [eval_opcode_switchTableAtom]; omega)] := by
      conv => lhs; rw [hopEq]
      exact readMemRegions_head_byte roAddr eval_opcode_switchTableAtom.bytes [] op.toNat
        (by simp [eval_opcode_switchTableAtom]; omega) (by omega)
    dsimp only [evalOpcodeSpec]
    match hop : op.toNat with
    | 0 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 2 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir2) rfl]
      dsimp only [eval_sw_ir2]; ir_pure_blk_ops
      change some [Val.i64 (b + a)] = some [Val.i64 (a + b)]
      congr 3; exact BitVec.add_comm b a
    | 1 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 8 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir8) rfl]
      dsimp only [eval_sw_ir8]; ir_pure_blk_ops
      change some [Val.i64 (b &&& a)] = some [Val.i64 (a &&& b)]
      congr 3; exact BitVec.and_comm b a
    | 2 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 5 [.i64 a, .i64 b] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir5) rfl]
      dsimp only [eval_sw_ir5]; ir_pure_blk_ops; ir_pure_blk_ret
    | 3 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 6 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir6) rfl]
      dsimp only [eval_sw_ir6]; ir_pure_blk_ops
      change some [Val.i64 (b * a)] = some [Val.i64 (a * b)]
      congr 3; exact BitVec.mul_comm b a
    | 4 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 3 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir3) rfl]
      dsimp only [eval_sw_ir3]; ir_pure_blk_ops
      change some [Val.i64 (b ^^^ a)] = some [Val.i64 (a ^^^ b)]
      congr 3; exact BitVec.xor_comm b a
    | 5 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 9 [.i64 a, .i64 b] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir9) rfl]
      dsimp only [eval_sw_ir9]; ir_pure_blk_ops
      change some [Val.i64 ((a >>> (b.toNat % 64)) ^^^ (0xd#32).zeroExtend 64)] =
        some [Val.i64 ((a >>> (b &&& 63#64).toNat) ^^^ 13#64)]
      rw [bitvec_and63_toNat]; rfl
    | 6 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 10 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir10) rfl]
      dsimp only [eval_sw_ir10]; ir_pure_blk_ops; ir_pure_blk_ret
    | 7 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 7 [.i64 b, .i64 a] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir7) rfl]
      dsimp only [eval_sw_ir7]; ir_pure_blk_ops
      change some [Val.i64 (b ||| a)] = some [Val.i64 (a ||| b)]
      congr 3; exact BitVec.or_comm b a
    | 8 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 12 [.i64 a, .i64 b] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir12) rfl]
      dsimp only [eval_sw_ir12]; ir_pure_blk_ops
      change some [Val.i64 ((a <<< (b.toNat % 64)) + 7#64)] =
        some [Val.i64 ((a <<< (b &&& 63#64).toNat) + 7#64)]
      rw [bitvec_and63_toNat]
    | 9 =>
      simp only [hop] at hread; rw [hread]
      change evalPureFuel eval_opcode_switchIR symAddr [(roAddr, eval_opcode_switchTableAtom.bytes)] 11 4 [.i64 a, .i64 b] = _
      rw [evalPureFuel_succ_blk (blk := eval_sw_ir4) rfl]
      dsimp only [eval_sw_ir4]; ir_pure_blk_ops
      change some [Val.i64 (a + (a <<< 1) + (b + (b <<< 2)) + 1#64)] =
        some [Val.i64 (a * 3#64 + b * 5#64 + 1#64)]
      congr 3; exact eval_opcode_arm9_arith a b
    | _ + 10 => omega

/-- End-to-end `AtomSep.AbiCallOk` for the real Clang `-O2` 10-arm `.rodata` jump-table
    `eval_opcode_switchAtom`, pulling `.rodata` from persistent `RODataAtomLoaded` in `ctx`. -/
theorem eval_opcode_switch_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctxCode : ctx ⊢ CodeAtomLoaded eval_opcode_switchAtom pl)
    (hctxRo : ctx ⊢ RODataAtomLoaded eval_opcode_switchTableAtom pl) :
    AbiCallOk onExit (pl.atomAddr eval_opcode_switchAtom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => evalOpcodeSpec rb.x0 rb.x1 rb.x2)) := by
  have hbase := liftFnAtom_extractPure_sound (onExit := onExit)
    eval_opcode_switchAtom eval_opcode_switchMachCFG eval_opcode_switchHints
    eval_opcode_switchIR { fn := eval_opcode_switchIR, maxFuel := 13 } 3
    (fun _ => True)
    (fun _ => [(pl.atomAddr eval_opcode_switchTableAtomId, .discarded,
      eval_opcode_switchTableAtom.bytes)])
    (fun rb => evalOpcodeSpec rb.x0 rb.x1 rb.x2)
    hctxCode eval_opcode_switch_decompiled eval_opcode_switch_all64 rfl rfl rfl
    (by decide +kernel) {}
    (fun rb _ => by
      rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl]
      exact eval_opcode_switch_eval_spec
        (symAddrOfSigs pl eval_opcode_switchMachCFG.symSigs)
        (pl.atomAddr eval_opcode_switchTableAtomId)
        (by
          change pl.atomAddr eval_opcode_switchTableAtomId + BitVec.ofNat 64 0 =
            pl.atomAddr eval_opcode_switchTableAtomId
          bv_omega)
        rb.x0 rb.x1 rb.x2)
  refine abiCallOk_conseq_ctx (Nat.le_refl 0) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only [pureAbiSpec, pureRegAbiSpec, regionsOwn]
    refine Entails.trans (sepConj_mono_left _ (Entails.trans hctxRo roDataAtomLoaded_noRelocs)) ?_
    exact Entails.trans (by sep_perm) (sepConj_mono_right _ (by sep_perm))
  · dsimp only [pureAbiSpec, pureRegAbiSpec, regionsOwn]
    exact sepConj_elim_left _ _

/-! ## Pillar 3: Real Clang `-O2` SC Atomic Metric Counter (`bump_atomic_metric`) -/

/-- Real Clang `-O2` SC atomic fetch-add `bump_atomic_metric(counter, delta)`:
    `ldaddal x1, x0, [x0]; ret` (2 insns). -/
@[expose] def bump_atomic_metricAtom : CodeAtom :=
  { id := bump_atomic_metricAtomId
    debugName := ".text.bump_atomic_metric"
    align := 4
    bytes := [0x00#8, 0x00#8, 0xe1#8, 0xf8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]
    relocs := [] }

/-- ABI contract for `bump_atomic_metric(counter, delta)`: atomically adds `delta` to `*counter`
    with SC ordering and returns the previous value `v`. -/
@[expose] def bumpAtomicMetricAbiSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre rb := ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 v)
  post rb rb' := ⌜rb'.x0 = v⌝ ∗ ptsTo rb.x0 .full (Arm64.leBytes64 (v + rb.x1))

private def bump_atomic_metricMachCFG : FnMachCFG :=
  { entry := 0, symSigs := []
    blocks := [{
      startOff := 0
      insts := [{ inst := .atomicRmw .ADD .X64 true true (.gpr 1#5) (.gpr 0#5) (.gpr 0#5) }]
      term := some { inst := .ret (.gpr 30#5) } }] }

private def bump_atomic_metricHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    retRegs := [(.gpr 0#5, .i64)]
    blockIns := [mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]] }

private def bump_atomic_metricIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
    blocks := [{ params := [.i64, .i64], ops := [.atomicRmw .ADD .X64 true 1 0], term := .ret [0] }] }

private theorem bump_atomic_metric_decompiled :
    checkFnDecompiled bump_atomic_metricAtom bump_atomic_metricMachCFG
      bump_atomic_metricHints bump_atomic_metricIR = true :=
  checkFnDecompiled_of_perBlock [([], bump_atomic_metricAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)

private theorem bump_atomic_metric_monadic_eq (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p0 p1 : BitVec 64) :
    evalMonadicFuel bump_atomic_metricIR symAddr ab 1 0 [.i64 p0, .i64 p1] =
      .atomicRmwOp .ADD .X64 p0 p1 (fun bs => .ret [.i64 (Arm64.word64OfBytesLE bs 0)]) := rfl

/-- End-to-end `AtomSep.AbiCallOk` for real Clang `-O2` `bump_atomic_metricAtom` (`ldaddal`). -/
theorem bump_atomic_metric_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ CodeAtomLoaded bump_atomic_metricAtom pl)
    (v : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr bump_atomic_metricAtom.id) ctx (bumpAtomicMetricAbiSpec v) := by
  refine liftFnAtom_monadic_sound bump_atomic_metricAtom bump_atomic_metricMachCFG
    bump_atomic_metricHints bump_atomic_metricIR (calleeEnvEmpty pl [])
    (bumpAtomicMetricAbiSpec v) 2 1
    (fun _ => []) (fun rb => [RWRegion.init rb.x0 (Arm64.leBytes64 v)])
    (fun rb => ⌜MemWidth.X64.isAligned rb.x0 = true⌝ ∗ emp) (fun _ => 1)
    hctx bump_atomic_metric_decompiled (by decide +kernel) rfl rfl rfl rfl {}
    calleeAbiEnv_empty ?_ ?_
  · intro rb; dsimp only [bumpAtomicMetricAbiSpec]
    refine pure_sepConj_elim_left fun hal => Entails.trans ?_ (bupd_intro _)
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
    exact Entails.trans (ptsTo_to_rwBytesOwn rb.x0 (Arm64.leBytes64 v))
      (Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm))
  · intro rb ab
    rw [show readCallArgVals rb 2 = [.i64 rb.x0, .i64 rb.x1] from rfl,
      show bump_atomic_metricIR.entry = 0 from rfl, bump_atomic_metric_monadic_eq,
      show bump_atomic_metricIR.allocas = [] from rfl]
    simp only [allocasToRWRegions, List.nil_append]
    have hrmwEq : encodeAtomicRmwBytes .ADD .X64 (Arm64.leBytes64 v) (.i64 rb.x1) =
        Arm64.leBytes64 (v + rb.x1) := by
      simp [encodeAtomicRmwBytes, decodeUnsigned64, Arm64.evalAtomicOp, encodeStoreVal, Val.as64,
        AtomSep.Pure.word64OfBytesLE_leBytes64]
    refine .pure_left fun hal => .atomicRmwOp hal (readRW1_hit rb.x0 v)
      (by rw [hrmwEq]; exact writeRW1_some rb.x0 v (v + rb.x1)) (.ret ?_)
    rw [AtomSep.Pure.word64OfBytesLE_leBytes64]
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, abiCallPost, bumpAtomicMetricAbiSpec,
      allocasUninit, sepConj_emp]
    rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1] = { x0 := rb.x0, x1 := rb.x1 } from rfl]
    exact Entails.trans (rwBytesOwn_to_ptsTo rb.x0 _)
      (Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (bupd_intro _))

/-! ## Pillar 4: Automated `VDec-TV` Monomorphized Clone Transfer (`fold_lane_u64` ↔ `fold_lane_i64`) -/

/-- Pure specification shared across monomorphized lane helpers `fold_lane_{u64,i64,ptr}`. -/
@[expose] def foldLaneSpec (a b : BitVec 64) : BitVec 64 :=
  (a ^^^ (b + 7#64)) + ((a &&& b) + 3#64)

/-- Real Clang `-O2` `fold_lane_u64(a, b)` (6 insns). -/
@[expose] def fold_lane_u64Atom : CodeAtom :=
  { id := fold_lane_u64AtomId
    debugName := ".text.fold_lane_u64"
    align := 4
    bytes := [
      0x28#8, 0x1c#8, 0x00#8, 0x91#8, 0x29#8, 0x00#8, 0x00#8, 0x8a#8,
      0x08#8, 0x01#8, 0x00#8, 0xca#8, 0x28#8, 0x01#8, 0x08#8, 0x8b#8,
      0x00#8, 0x0d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [] }

/-- Real Clang `-O2` `fold_lane_i64(a, b)` (6 insns, monomorphized clone of `fold_lane_u64`). -/
@[expose] def fold_lane_i64Atom : CodeAtom :=
  { id := fold_lane_i64AtomId
    debugName := ".text.fold_lane_i64"
    align := 4
    bytes := [
      0x28#8, 0x1c#8, 0x00#8, 0x91#8, 0x29#8, 0x00#8, 0x00#8, 0x8a#8,
      0x08#8, 0x01#8, 0x00#8, 0xca#8, 0x28#8, 0x01#8, 0x08#8, 0x8b#8,
      0x00#8, 0x0d#8, 0x00#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [] }

private def foldLaneMachCFG : FnMachCFG :=
  { entry := 0, symSigs := []
    blocks := [{
      startOff := 0
      insts := [
        { inst := .addSubImm .W64 .ADD (.gpr 8#5) (.gpr 1#5) 7#12 false },
        { inst := .logicalShift .W64 .AND (.gpr 9#5) (.gpr 1#5) (.gpr 0#5) .LSL 0 },
        { inst := .logicalShift .W64 .EOR (.gpr 8#5) (.gpr 8#5) (.gpr 0#5) .LSL 0 },
        { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 9#5) (.gpr 8#5) .LSL 0 },
        { inst := .addSubImm .W64 .ADD (.gpr 0#5) (.gpr 8#5) 3#12 false }]
      term := some { inst := .ret (.gpr 30#5) } }] }

private def foldLaneHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    retRegs := [(.gpr 0#5, .i64)]
    blockIns := [mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64)]] }

private def foldLaneIR0 : BasicBlock :=
  { params := [.i64, .i64]
    ops := [.pure (.const64 0x7#64) [], .pure .add64 [1, 0], .pure .and64 [2, 3],
      .pure .xor64 [1, 4], .pure .add64 [1, 0], .pure (.const64 0x3#64) [], .pure .add64 [1, 0]]
    term := .ret [0] }

private def foldLaneIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64], retTys := [.i64], allocas := []
    blocks := [foldLaneIR0] }

private theorem fold_lane_u64_decompiled :
    checkFnDecompiled fold_lane_u64Atom foldLaneMachCFG foldLaneHints foldLaneIR = true :=
  checkFnDecompiled_of_perBlock [([], fold_lane_u64Atom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)

private theorem fold_lane_i64_decompiled :
    checkFnDecompiled fold_lane_i64Atom foldLaneMachCFG foldLaneHints foldLaneIR = true :=
  checkFnDecompiled_of_perBlock [([], fold_lane_i64Atom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)

private theorem foldLane_all64 : foldLaneHints.allBlockIn64 = true := by decide +kernel

@[expose] def fold_lane_u64Pure (a b : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := b + 0x7#64
  let v4 : BitVec 64 := b &&& a
  let v5 : BitVec 64 := v3 ^^^ a
  let v6 : BitVec 64 := v4 + v5
  v6 + 0x3#64

@[expose] def fold_lane_i64Pure (a b : BitVec 64) : BitVec 64 :=
  let v3 : BitVec 64 := b + 0x7#64
  let v4 : BitVec 64 := b &&& a
  let v5 : BitVec 64 := v3 ^^^ a
  let v6 : BitVec 64 := v4 + v5
  v6 + 0x3#64

private theorem fold_lane_u64Pure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (a b : BitVec 64) :
    evalPureFuel foldLaneIR symAddr mem 1 0 [.i64 a, .i64 b] =
      some [.i64 (fold_lane_u64Pure a b)] := by
  rw [evalPureFuel_succ_blk (blk := foldLaneIR0) rfl]
  dsimp only [foldLaneIR0, fold_lane_u64Pure]
  ir_pure_blk_ops
  ir_pure_blk_ret

private theorem fold_lane_i64Pure_eq (symAddr : SymId → BitVec 64) (mem : List ReadRegion)
    (a b : BitVec 64) :
    evalPureFuel foldLaneIR symAddr mem 1 0 [.i64 a, .i64 b] =
      some [.i64 (fold_lane_i64Pure a b)] :=
  fold_lane_u64Pure_eq symAddr mem a b

private theorem fold_lane_u64Pure_eq_spec (a b : BitVec 64) :
    fold_lane_u64Pure a b = foldLaneSpec a b := by
  dsimp only [fold_lane_u64Pure, foldLaneSpec]
  rw [BitVec.and_comm b a, BitVec.xor_comm (b + 7#64) a,
    BitVec.add_comm (a &&& b) (a ^^^ (b + 7#64)), BitVec.add_assoc]

/-- Direct `AtomSep.AbiCallOk` for the source representative `fold_lane_u64Atom`. -/
theorem fold_lane_u64_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded fold_lane_u64Atom pl) :
    AbiCallOk onExit (pl.atomAddr fold_lane_u64Atom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => foldLaneSpec rb.x0 rb.x1)) :=
  liftFnAtom_autoEquiv_pure_reg
    fold_lane_u64Atom foldLaneMachCFG foldLaneHints foldLaneIR 2
    (fun _ => True) (fun rb => foldLaneSpec rb.x0 rb.x1)
    (fun rb => fold_lane_u64Pure rb.x0 rb.x1) (fun _ => 1)
    hctx fold_lane_u64_decompiled foldLane_all64 rfl rfl rfl {}
    (fun rb _ => fold_lane_u64Pure_eq (symAddrOfSigs pl foldLaneMachCFG.symSigs) [] rb.x0 rb.x1)
    (fun rb _ => (fold_lane_u64Pure_eq_spec rb.x0 rb.x1).symm)

/-- 2-line automated `VDec-TV` clone equivalence between `fold_lane_u64Pure` and
    `fold_lane_i64Pure`, discharged by `vdec_tv_pure`. -/
theorem fold_lane_clone_equiv (a b : BitVec 64) :
    fold_lane_u64Pure a b = fold_lane_i64Pure a b := by
  dsimp only [fold_lane_u64Pure, fold_lane_i64Pure]
  vdec_tv_pure

/-- Automated `VDec-TV` monomorphized clone transfer onto `fold_lane_i64Atom` via
    `liftFnAtom_autoEquiv_pure_reg` and `fold_lane_clone_equiv`. -/
theorem fold_lane_i64_transfer_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded fold_lane_i64Atom pl) :
    AbiCallOk onExit (pl.atomAddr fold_lane_i64Atom.id) ctx
      (pureRegAbiSpec 0 (fun _ => True) (fun rb => foldLaneSpec rb.x0 rb.x1)) :=
  liftFnAtom_autoEquiv_pure_reg
    fold_lane_i64Atom foldLaneMachCFG foldLaneHints foldLaneIR 2
    (fun _ => True) (fun rb => foldLaneSpec rb.x0 rb.x1)
    (fun rb => fold_lane_i64Pure rb.x0 rb.x1) (fun _ => 1)
    hctx fold_lane_i64_decompiled foldLane_all64 rfl rfl rfl {}
    (fun rb _ => fold_lane_i64Pure_eq (symAddrOfSigs pl foldLaneMachCFG.symSigs) [] rb.x0 rb.x1)
    (fun rb _ => (fold_lane_u64Pure_eq_spec rb.x0 rb.x1).symm.trans (fold_lane_clone_equiv rb.x0 rb.x1))

/-! ## Pillar 5: Real Clang `-O2` Mutating Pass Loop with Synthesized Houdini Invariant (`const_fold_pass`) -/

/-- Real Clang `-O2` mutating IR pass loop `const_fold_pass(stats, vals, n)` (8 insns):
    accumulates `vals[0..n)` into `stats->checksum` (`+0x10`) while preserving
    `stats->folded` (`+0x00`), `stats->rewritten` (`+0x08`), and `stats->pass_tag` (`+0x18`). -/
@[expose] def const_fold_passAtom : CodeAtom :=
  { id := const_fold_passAtomId
    debugName := ".text.const_fold_pass"
    align := 4
    bytes := [
      0xe2#8, 0x00#8, 0x00#8, 0xb4#8, 0x08#8, 0x08#8, 0x40#8, 0xf9#8,
      0x29#8, 0x84#8, 0x40#8, 0xf8#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8,
      0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x08#8, 0x08#8, 0x00#8, 0xf9#8,
      0x81#8, 0xff#8, 0xff#8, 0x54#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [] }

private def cf_b0 : List (BitVec 8) := [0xe2#8, 0x00#8, 0x00#8, 0xb4#8]
private def cf_b1 : List (BitVec 8) := [0x08#8, 0x08#8, 0x40#8, 0xf9#8]
private def cf_b2 : List (BitVec 8) := [0x29#8, 0x84#8, 0x40#8, 0xf8#8, 0x42#8, 0x04#8, 0x00#8, 0xf1#8, 0x08#8, 0x01#8, 0x09#8, 0x8b#8, 0x08#8, 0x08#8, 0x00#8, 0xf9#8, 0x81#8, 0xff#8, 0xff#8, 0x54#8]
private def cf_b3 : List (BitVec 8) := [0xc0#8, 0x03#8, 0x5f#8, 0xd6#8]

private def cf_m0 : FnMachBlock := { startOff := 0, insts := [], term := some { inst := .cbz .W64 false (.gpr 2#5) 0x1c#64 } }
private def cf_m1 : FnMachBlock := { startOff := 4, insts := [{ inst := .ldr .W64 .X64 false (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) }], term := none }
private def cf_m2 : FnMachBlock :=
  { startOff := 8
    insts := [
      { inst := .ldr .W64 .X64 false (.gpr 9#5) (.PostIndex (.gpr 1#5) 0x8#64) },
      { inst := .addSubImm .W64 .SUBS (.gpr 2#5) (.gpr 2#5) 1#12 false },
      { inst := .addSubShift .W64 .ADD (.gpr 8#5) (.gpr 8#5) (.gpr 9#5) .LSL 0 },
      { inst := .str .X64 (.gpr 8#5) (.Offset (.gpr 0#5) 0x10#64) }]
    term := some { inst := .bCond .NE 0xfffffffffffffff0#64 } }
private def cf_m3 : FnMachBlock := { startOff := 28, insts := [], term := some { inst := .ret (.gpr 30#5) } }

private def const_fold_passMachCFG : FnMachCFG :=
  { entry := 0, symSigs := [], blocks := [cf_m0, cf_m1, cf_m2, cf_m3] }

private def const_fold_passHints : FnHints :=
  { layout := { frameSize := 0, maxCalleeStack := 0, regions := [] }
    retRegs := []
    blockIns := [
      mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64)],
      mkBin [(.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 8#5, .i64), (.gpr 0#5, .i64)],
      mkBin []
    ] }

private def cf_ir0 : BasicBlock := { params := [.i64, .i64, .i64], ops := [], term := .condBr (.eqZero64 0) 3 [] 1 [2, 1, 0] }
private def cf_ir1 : BasicBlock :=
  { params := [.i64, .i64, .i64]
    ops := [.pure (.const64 0x10#64) [], .pure .add64 [3, 0], .load .X64 false true 0]
    term := .jump 2 [4, 3, 0, 5] }
private def cf_ir2 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64]
    ops := [.pure (.const64 0x8#64) [], .pure .add64 [4, 0], .load .X64 false true 5,
      .pure (.const64 0x1#64) [], .pure .sub64 [6, 0], .pure .subFlags64 [7, 1],
      .pure .add64 [7, 3], .pure (.const64 0x10#64) [], .pure .add64 [8, 0], .store .X64 0 2]
    term := .condBr (.flags .NE 3) 2 [7, 4, 2, 9] 3 [] }
private def cf_ir3 : BasicBlock := { params := [], ops := [], term := .ret [] }

private def const_fold_passIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64], retTys := [], allocas := []
    blocks := [cf_ir0, cf_ir1, cf_ir2, cf_ir3] }

private theorem const_fold_pass_decompiled :
    checkFnDecompiled const_fold_passAtom const_fold_passMachCFG
      const_fold_passHints const_fold_passIR = true :=
  checkFnDecompiled_of_perBlock [([], cf_b0), ([], cf_b1), ([], cf_b2), ([], cf_b3)] [] [0, 4, 8, 28]
    (by decide +kernel)
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))
    (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) (.cons (by decide +kernel) .nil))))

private theorem const_fold_pass_all64 : const_fold_passHints.allBlockIn64 = true := by decide +kernel

/-- Verbatim Houdini-synthesized invariant for `const_fold_pass(stats, vals, n)` (all 8 clauses
    synthesized and Z3-verified by `arm64-decompile --synth-invariants`): unchanged `stats`,
    preserved `PassStats.{foldedLens, rewrittenLens, passTagLens}` across writes to `checksumLens`,
    and the stride-8 affine pointer/counter relation on `vals` and `n`. -/
@[expose] def constFoldSynthInv (ro : List ReadRegion) (rw0 : List RWRegion)
    (stats0 vals0 n0 stats vals n : BitVec 64) (rw : List RWRegion) : Prop :=
  stats = stats0 ∧
  readFieldRW PassStats.foldedLens ro rw stats =
    readFieldRW PassStats.foldedLens ro rw0 stats0 ∧
  readFieldRW PassStats.rewrittenLens ro rw stats =
    readFieldRW PassStats.rewrittenLens ro rw0 stats0 ∧
  readFieldRW PassStats.passTagLens ro rw stats =
    readFieldRW PassStats.passTagLens ro rw0 stats0 ∧
  (vals - vals0) % 8#64 = 0#64 ∧
  vals0 ≤ vals ∧
  n ≤ n0 ∧
  vals + 8#64 * n = vals0 + 8#64 * n0

/-- Synthesized decreasing termination measure `n.toNat`. -/
@[expose] def constFoldMeas (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) : Nat :=
  st.2.2.1.toNat

/-- Base-case initiation of the synthesized Houdini invariant for `const_fold_pass`. -/
theorem constFold_inv_init (ro : List ReadRegion) (rw0 : List RWRegion)
    (stats0 vals0 n0 : BitVec 64) :
    constFoldSynthInv ro rw0 stats0 vals0 n0 stats0 vals0 n0 rw0 :=
  ⟨rfl, rfl, rfl, rfl, by simp, BitVec.le_refl _, BitVec.le_refl _, rfl⟩

/-- Inductive step and measure decrease of `constFoldSynthInv`, discharging `PassStats.foldedLens`,
    `PassStats.rewrittenLens`, and `PassStats.passTagLens` preservation via
    `VDec.High.readFieldRW_writeFieldRW_of_schema_ne`. -/
theorem constFold_inv_step {ro : List ReadRegion} {rw0 rest rw' : List RWRegion}
    {stats0 vals0 n0 stats vals n curSum newSum : BitVec 64}
    {obs : List (Option (BitVec 8))}
    (hnoWrap : vals0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hsize : PassStats.schema.size ≤ obs.length)
    (hinv : constFoldSynthInv ro rw0 stats0 vals0 n0 stats vals n ((stats0, obs) :: rest))
    (hn : n ≠ 0#64)
    (hwrite : writeFieldRW PassStats.checksumLens ((stats0, obs) :: rest) stats newSum = some rw') :
    constFoldSynthInv ro rw0 stats0 vals0 n0 stats (vals + 8#64) (n - 1#64) rw' ∧
    constFoldMeas (stats, vals + 8#64, n - 1#64, newSum) <
      constFoldMeas (stats, vals, n, curSum) := by
  rcases hinv with ⟨hstats, hfold, hrew, htag, _, hle_v, hle_n, haff⟩
  subst hstats
  have hframeFold := readFieldRW_writeFieldRW_of_schema_ne
    PassStats.schema PassStats.schema_valid PassStats.foldedLens PassStats.checksumLens
    (i := 0) (j := 2) (by decide) (by decide) rfl rfl (by decide)
    ro stats obs rest newSum hsize (by decide)
  have hframeRew := readFieldRW_writeFieldRW_of_schema_ne
    PassStats.schema PassStats.schema_valid PassStats.rewrittenLens PassStats.checksumLens
    (i := 1) (j := 2) (by decide) (by decide) rfl rfl (by decide)
    ro stats obs rest newSum hsize (by decide)
  have hframeTag := readFieldRW_writeFieldRW_of_schema_ne
    PassStats.schema PassStats.schema_valid PassStats.passTagLens PassStats.checksumLens
    (i := 3) (j := 2) (by decide) (by decide) rfl rfl (by decide)
    ro stats obs rest newSum hsize (by decide)
  rw [hwrite, Option.bind_some] at hframeFold hframeRew hframeTag
  have ⟨hmod', hle_v', hle_n', haff', hlt, _⟩ :=
    affine_ptr_step hnoWrap hle_v hle_n haff hn
  exact ⟨⟨rfl, hframeFold.trans hfold, hframeRew.trans hrew, hframeTag.trans htag,
    hmod', hle_v', hle_n', haff'⟩, hlt⟩

private def constFoldStep (st : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) :
    MProg (LoopStep (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) (List Val)) :=
  let (stats, vals, n, acc) := st
  if n == 0#64 then
    pure (.done [])
  else do
    let bs ← MProg.load vals .X64
    let v : BitVec 64 := Arm64.word64OfBytesLE bs 0
    let acc' : BitVec 64 := acc + v
    MProg.store (stats + 0x10#64) (Arm64.leBytes64 acc')
    pure (.cont (stats, vals + 8#64, n - 1#64, acc'))

private theorem const_fold_blk3_eval (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (fuel : Nat) :
    evalMonadicFuel const_fold_passIR symAddr ab (fuel + 1) 3 [] = .ret [] := by
  rw [evalMonadicFuel_succ_blk (blk := cf_ir3) rfl]
  simp only [cf_ir3, evalMonadicOps_nil, MProg.ret_bind, envGetList]

private theorem const_fold_blk2_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) :
    ∀ (r : Nat) (stats vals n acc : BitVec 64), n.toNat = r + 1 →
      evalMonadicFuel const_fold_passIR symAddr ab (r + 2) 2
        [.i64 vals, .i64 n, .i64 acc, .i64 stats] =
      whileStepM constFoldStep (r + 2) (stats, vals, n, acc)
  | 0, stats, vals, n, acc, hn => by
    have hn1 : n = 1#64 := BitVec.eq_of_toNat_eq (by simp [hn])
    subst hn1
    rw [evalMonadicFuel_succ_blk (blk := cf_ir2) rfl]
    simp only [cf_ir2, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, const_fold_blk3_eval]
    simp only [whileStepM, constFoldStep, BitVec.sub_self,
      MProg.load, MProg.store]
    have hne : ((1#64 : BitVec 64) == 0#64) = false := by decide
    simp only [hne, Bool.false_eq_true, ↓reduceIte,
      Pure.pure]
    refine congrArg (MProg.readMem vals .X64) (funext fun bs => ?_)
    refine congrArg (MProg.writeMem (stats + 0x10#64) (Arm64.leBytes64 (acc + Arm64.word64OfBytesLE bs 0))) ?_
    simp
  | r + 1, stats, vals, n, acc, hn => by
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hn
    have hne1 : (n == 1#64) = false := by
      apply beq_false_of_ne; intro h1; subst h1; simp at hn
    have hsub : (n - 1#64).toNat = r + 1 := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp [hn]
    rw [evalMonadicFuel_succ_blk (blk := cf_ir2) rfl]
    simp only [cf_ir2, evalMonadicOps_load_step, evalMonadicOps_pure_step,
      evalMonadicOps_store_step, evalMonadicOps_nil, evalPureOp, evalCond, envGet, envGetList,
      Val.as64, decodeLoadVal, encodeStoreVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.readMem_bind, MProg.writeMem_bind,
      MProg.ret_bind, condHolds_ne_subPState_one, hne1, Bool.not_false, ↓reduceIte]
    simp only [whileStepM, constFoldStep, hne0, Bool.false_eq_true, ↓reduceIte,
      MProg.load, MProg.store, Pure.pure]
    refine congrArg (MProg.readMem vals .X64) (funext fun bs => ?_)
    refine congrArg (MProg.writeMem (stats + 0x10#64) (Arm64.leBytes64 (acc + Arm64.word64OfBytesLE bs 0))) ?_
    exact const_fold_blk2_eq_whileStepM symAddr ab r stats (vals + 8#64) (n - 1#64)
      (acc + Arm64.word64OfBytesLE bs 0) hsub

private theorem const_fold_pass_eval_eq_whileStepM (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (stats vals n : BitVec 64) :
    evalMonadicFuel const_fold_passIR symAddr ab (n.toNat + 3) 0 [.i64 stats, .i64 vals, .i64 n] =
      if n == 0#64 then
        .ret []
      else
        (MProg.load (stats + 0x10#64) .X64).bind fun bs =>
          whileStepM constFoldStep (n.toNat + 1) (stats, vals, n, Arm64.word64OfBytesLE bs 0) := by
  rw [evalMonadicFuel_succ_blk (blk := cf_ir0) rfl]
  simp only [cf_ir0, evalMonadicOps_nil, MProg.ret_bind, evalCond, envGet, envGetList,
    Val.as64, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  cases hm : n.toNat with
  | zero =>
    have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by simp [hm])
    subst hn0
    simp only [beq_self_eq_true, ↓reduceIte, const_fold_blk3_eval]
  | succ r =>
    have hne0 : (n == 0#64) = false := by
      apply beq_false_of_ne; intro h0; subst h0; simp at hm
    simp only [hne0, Bool.false_eq_true, ↓reduceIte]
    rw [evalMonadicFuel_succ_blk (blk := cf_ir1) rfl]
    simp only [cf_ir1, evalMonadicOps_pure_step, evalMonadicOps_load_step, evalMonadicOps_nil,
      evalPureOp, envGet, envGetList, Val.as64, decodeLoadVal, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, MProg.load, MProg.readMem_bind, MProg.ret_bind]
    refine congrArg (MProg.readMem (stats + 0x10#64) .X64) (funext fun bs => ?_)
    exact const_fold_blk2_eq_whileStepM symAddr ab r stats vals n (Arm64.word64OfBytesLE bs 0) hm

private theorem constFold_whileStepM_ok {callees : CalleeEnv} {tailPost : List Val → SepProp}
    (stats0 vals0 n0 : BitVec 64) (s0 : PassStats) (dq : Dfrac) (valsBytes : List (BitVec 8))
    (hvalsLen : valsBytes.length = 8 * n0.toNat)
    (hstatsWrap : stats0.toNat + 32 < 2 ^ 64)
    (hvalsWrap : vals0.toNat + 8 * n0.toNat < 2 ^ 64)
    (hdisj : stats0.toNat + 32 ≤ vals0.toNat ∨ vals0.toNat + 8 * n0.toNat ≤ stats0.toNat) :
    let ro : List SepRegion := [(vals0, dq, valsBytes)]
    let rw0 : List RWRegion := [(stats0, PassStats.codec.encode s0)]
    MProgOk callees ro tailPost
      (whileStepM constFoldStep (n0.toNat + 1) (stats0, vals0, n0, s0.checksum))
      rw0 emp
      (fun rv rw' =>
        rwRegionsOwn rw' ∗ regionsOwn ro ∗
        ⌜rv = [] ∧
          rw' = [(stats0, PassStats.codec.encode { s0 with checksum := s0.checksum + sumU64Slice valsBytes 0 n0.toNat })] ∧
          readFieldRW PassStats.passTagLens (sepRegionsToMem ro) rw' stats0 = some s0.passTag⌝) := by
  intro ro rw0
  have htagInit : readFieldRW PassStats.passTagLens (sepRegionsToMem ro) rw0 stats0 = some s0.passTag := by
    dsimp only [rw0]
    rw [readFieldRW_head PassStats.passTagLens (sepRegionsToMem ro) stats0 _ []
      (by rw [PassStats.encode_length]; decide) (by decide),
      PassStats.readOptField_passTagLens]
  let Inv : (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) → List RWRegion → SepProp :=
    fun st rw =>
      ⌜constFoldSynthInv (sepRegionsToMem ro) rw0 stats0 vals0 n0 st.1 st.2.1 st.2.2.1 rw ∧
        rw = [(stats0, PassStats.codec.encode { s0 with checksum := st.2.2.2 })] ∧
        st.2.2.2 + sumU64Slice valsBytes (n0.toNat - st.2.2.1.toNat) st.2.2.1.toNat =
          s0.checksum + sumU64Slice valsBytes 0 n0.toNat⌝ ∗ emp
  let Post : List Val → List RWRegion → SepProp :=
    fun rv rw' =>
      ⌜rv = [] ∧
        rw' = [(stats0, PassStats.codec.encode { s0 with checksum := s0.checksum + sumU64Slice valsBytes 0 n0.toNat })] ∧
        readFieldRW PassStats.passTagLens (sepRegionsToMem ro) rw' stats0 = some s0.passTag⌝
  refine MProgOk.conseq ?_ (fun _ _ => bupd_intro _) (fun _ => Entails.rfl)
    (whileStepM_ok (callees := callees) (ro := ro) (tailPost := tailPost)
      constFoldStep Inv constFoldMeas Post ?_
      (fuel := n0.toNat + 1) (s := (stats0, vals0, n0, s0.checksum)) (rw := rw0)
      (by simp [constFoldMeas]))
  · rw [← emp_sepConj (P := emp)]
    refine sepConj_mono (pure_intro ⟨constFold_inv_init (sepRegionsToMem ro) rw0 stats0 vals0 n0,
      rfl, by simp⟩) Entails.rfl
  · rintro ⟨stats, vals, n, curSum⟩ rw
    apply MProgOk.pure_left
    rintro ⟨hinv, rfl, hsumAcc⟩
    dsimp only at hinv hsumAcc
    dsimp only [constFoldStep]
    by_cases hn0 : n = 0#64
    · subst hn0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hstats : stats = stats0 := hinv.1
      have htag : readFieldRW PassStats.passTagLens (sepRegionsToMem ro)
          [(stats0, PassStats.codec.encode { s0 with checksum := curSum })] stats0 =
          some s0.passTag := by
        have ht := hinv.2.2.2.1
        rw [hstats] at ht
        exact ht.trans htagInit
      have hcurEq : curSum = s0.checksum + sumU64Slice valsBytes 0 n0.toNat := by
        simpa [sumU64Slice] using hsumAcc
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
        (pure_intro ⟨rfl, by rw [hcurEq], htag⟩))
    · have hne0 : (n == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.store]
      have hstats : stats = stats0 := hinv.1
      subst hstats
      have ⟨_, _, hvalsEq⟩ := affine_ptr_nat hvalsWrap hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2
      have ⟨_, _, _, _, _, hsubNat⟩ :=
        affine_ptr_step hvalsWrap hinv.2.2.2.2.2.1 hinv.2.2.2.2.2.2.1 hinv.2.2.2.2.2.2.2 hn0
      let idx := n0.toNat - n.toNat
      have hnPos : 0 < n.toNat :=
        Nat.pos_of_ne_zero fun h0 => hn0 (BitVec.eq_of_toNat_eq (by simp [h0]))
      have hle_nN : n.toNat ≤ n0.toNat := BitVec.le_def.mp hinv.2.2.2.2.2.2.1
      have hi_vals : 8 * idx + 8 ≤ valsBytes.length := by omega
      have hobsLen : (PassStats.codec.encode { s0 with checksum := curSum }).length = 32 :=
        PassStats.encode_length _
      have hread : readStateMem (sepRegionsToMem ro)
          [(stats, PassStats.codec.encode { s0 with checksum := curSum })] vals .X64 =
          some (AtomSep.Pure.readSlice valsBytes (8 * idx) 8) := by
        rw [hvalsEq]
        exact readStateMem_ro_disjoint_rw vals0 stats dq valsBytes
          (PassStats.codec.encode { s0 with checksum := curSum }) idx hi_vals
          (by omega) (by omega) (by omega)
      refine MProgOk.readMem hread ?_
      let nextSum := curSum + u64At valsBytes idx
      have hwriteField : writeFieldRW PassStats.checksumLens
          [(stats, PassStats.codec.encode { s0 with checksum := curSum })] stats nextSum =
          some [(stats, PassStats.codec.encode { s0 with checksum := nextSum })] := by
        rw [writeFieldRW_head PassStats.checksumLens stats _ [] nextSum
          (by rw [hobsLen]; decide) (by decide),
          PassStats.writeOptField_checksumLens]
      have hwrite : writeRWRegions
          [(stats, PassStats.codec.encode { s0 with checksum := curSum })]
          (stats + 0x10#64) (Arm64.leBytes64 nextSum) =
          some [(stats, PassStats.codec.encode { s0 with checksum := nextSum })] := by
        simpa [writeFieldRW, PassStats.checksumLens, FieldLens.u64] using hwriteField
      refine MProgOk.writeMem hwrite ?_
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have ⟨hinv', hlt⟩ := constFold_inv_step (curSum := curSum) hvalsWrap
        (by rw [hobsLen]; exact Nat.le_refl _) hinv hn0 hwriteField
      have hsumAcc' :
          nextSum + sumU64Slice valsBytes (n0.toNat - (n - 1#64).toNat) (n - 1#64).toNat =
            s0.checksum + sumU64Slice valsBytes 0 n0.toNat := by
        have hstepSum : sumU64Slice valsBytes idx n.toNat =
            u64At valsBytes idx + sumU64Slice valsBytes (idx + 1) (n - 1#64).toNat :=
          congrArg (sumU64Slice valsBytes idx) (show n.toNat = (n - 1#64).toNat + 1 by omega)
        have hidxNext : n0.toNat - (n - 1#64).toNat = idx + 1 := by omega
        rw [hidxNext]
        dsimp only [nextSum]
        rw [BitVec.add_assoc, ← hstepSum]
        exact hsumAcc
      dsimp only [Inv]
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
      refine Entails.trans (pure_sepConj_intro_left hlt Entails.rfl) ?_
      refine sepConj_mono Entails.rfl ?_
      exact pure_sepConj_intro_left ⟨hinv', rfl, hsumAcc'⟩ Entails.rfl

/-- Separation-logic ABI specification for `const_fold_pass(stats, vals, n)` over `structOwn`. -/
@[expose] def constFoldPassAbiSpec (s0 : PassStats) (dq : Dfrac)
    (valsBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜valsBytes.length = 8 * rb.x2.toNat ∧
     rb.x0.toNat + 32 < 2 ^ 64 ∧
     rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
     (rb.x0.toNat + 32 ≤ rb.x1.toNat ∨
      rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗
    structOwn PassStats.codec rb.x0 s0 ∗
    ptsTo rb.x1 dq valsBytes
  post := fun rb _ =>
    structOwn PassStats.codec rb.x0
      { s0 with checksum := s0.checksum + sumU64Slice valsBytes 0 rb.x2.toNat } ∗
    ptsTo rb.x1 dq valsBytes

/-- End-to-end `AtomSep.AbiCallOk` for real Clang `-O2` `const_fold_passAtom` proved via the
    verbatim Houdini-synthesized invariant `constFoldSynthInv`,
    `readFieldRW_writeFieldRW_of_schema_ne`, and `VDec.Transfer.whileStepM_ok`. -/
theorem pass_loop_capstone_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (s0 : PassStats) (dq : Dfrac) (valsBytes : List (BitVec 8))
    (hctx : ctx ⊢ CodeAtomLoaded const_fold_passAtom pl) :
    AbiCallOk onExit (pl.atomAddr const_fold_passAtom.id) ctx
      (constFoldPassAbiSpec s0 dq valsBytes) := by
  refine liftFnAtom_monadic_sound const_fold_passAtom const_fold_passMachCFG
    const_fold_passHints const_fold_passIR (calleeEnvEmpty pl [])
    (constFoldPassAbiSpec s0 dq valsBytes) 3 0
    (fun rb => [(rb.x1, dq, valsBytes)])
    (fun rb => [(rb.x0, PassStats.codec.encode s0)])
    (fun rb =>
      ⌜valsBytes.length = 8 * rb.x2.toNat ∧
       rb.x0.toNat + 32 < 2 ^ 64 ∧
       rb.x1.toNat + 8 * rb.x2.toNat < 2 ^ 64 ∧
       (rb.x0.toNat + 32 ≤ rb.x1.toNat ∨
        rb.x1.toNat + 8 * rb.x2.toNat ≤ rb.x0.toNat)⌝ ∗ emp)
    (fun rb => rb.x2.toNat + 3)
    hctx const_fold_pass_decompiled const_fold_pass_all64 rfl rfl rfl rfl {}
    calleeAbiEnv_empty ?_ ?_
  · intro rb
    dsimp only [constFoldPassAbiSpec, structOwn, rwRegionsOwn, regionsOwn]
    refine Entails.trans ?_ (bupd_intro _)
    sep_frame
  · intro rb ab
    rw [show readCallArgVals rb 3 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] from rfl,
      show const_fold_passIR.entry = 0 from rfl,
      show const_fold_passIR.allocas = [] from rfl,
      const_fold_pass_eval_eq_whileStepM]
    simp only [allocasToRWRegions, List.nil_append]
    refine MProgOk.pure_left fun ⟨hvalsLen, hstatsWrap, hvalsWrap, hdisj⟩ => ?_
    have hrx0 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x0 = rb.x0 := rfl
    have hrx1 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x1 = rb.x1 := rfl
    have hrx2 : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2]).x2 = rb.x2 := rfl
    by_cases hn0 : rb.x2 = 0#64
    · simp only [hn0, beq_self_eq_true, ↓reduceIte]
      refine MProgOk.ret (Entails.trans ?_ (bupd_intro _))
      have hrx0z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x0 = rb.x0 := rfl
      have hrx1z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x1 = rb.x1 := rfl
      have hrx2z : (regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 0#64]).x2 = 0#64 := rfl
      simp only [abiCallPost, constFoldPassAbiSpec, allocasUninit, structOwn, rwRegionsOwn,
        regionsOwn, hrx0z, hrx1z, hrx2z, BitVec.toNat_ofNat, Nat.zero_mod, sumU64Slice,
        BitVec.add_zero, sepConj_emp]
      exact Entails.rfl
    · have hne0 : (rb.x2 == 0#64) = false := beq_false_of_ne hn0
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, MProg.load, MProg.readMem_bind, MProg.ret_bind]
      have hreadSum :
          ∃ bs, readStateMem (sepRegionsToMem [(rb.x1, dq, valsBytes)])
            [(rb.x0, PassStats.codec.encode s0)] (rb.x0 + 0x10#64) .X64 = some bs ∧
            Arm64.word64OfBytesLE bs 0 = s0.checksum := by
        have h := readElem64_to_readStateMem (sepRegionsToMem [(rb.x1, dq, valsBytes)])
          rb.x0 (PassStats.codec.encode s0) [] 2 s0.checksum
          (by rw [PassStats.encode_length]; decide) (by decide)
          (PassStats.readOptField_checksumLens s0)
        simpa using h
      obtain ⟨bs, hread, hbs⟩ := hreadSum
      refine MProgOk.readMem hread ?_
      rw [hbs]
      refine MProgOk.conseq Entails.rfl ?_ (fun _ => Entails.rfl)
        (constFold_whileStepM_ok rb.x0 rb.x1 rb.x2 s0 dq valsBytes
          hvalsLen hstatsWrap hvalsWrap hdisj)
      intro rv rw'
      apply Entails.trans (by sep_perm :
        rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, valsBytes)] ∗
          ⌜rv = [] ∧
            rw' = [(rb.x0, PassStats.codec.encode
              { s0 with checksum := s0.checksum + sumU64Slice valsBytes 0 rb.x2.toNat })] ∧
            readFieldRW PassStats.passTagLens
              (sepRegionsToMem [(rb.x1, dq, valsBytes)]) rw' rb.x0 = some s0.passTag⌝ ⊢
        ⌜rv = [] ∧
          rw' = [(rb.x0, PassStats.codec.encode
            { s0 with checksum := s0.checksum + sumU64Slice valsBytes 0 rb.x2.toNat })] ∧
          readFieldRW PassStats.passTagLens
            (sepRegionsToMem [(rb.x1, dq, valsBytes)]) rw' rb.x0 = some s0.passTag⌝ ∗
          (rwRegionsOwn rw' ∗ regionsOwn [(rb.x1, dq, valsBytes)]))
      refine pure_sepConj_elim_left fun ⟨hrv, hrw', _⟩ => ?_
      subst hrv; subst hrw'
      refine Entails.trans ?_ (bupd_intro _)
      simp only [abiCallPost, constFoldPassAbiSpec, allocasUninit, structOwn, rwRegionsOwn,
        regionsOwn, hrx0, hrx1, hrx2, sepConj_emp]
      exact Entails.rfl

/-! ## Pillar 6: Compositional Interprocedural Pipeline (`run_ir_core_stage`) -/

/-- Real Clang `-O2` interprocedural pipeline `run_ir_core_stage(op, a, b, counter)` (16 insns):
    calls `eval_opcode_switch(op, a, b)`, feeds the result into monomorphized clone
    `fold_lane_i64(ev, a)`, atomically bumps `*counter` via `bump_atomic_metric(counter, mixed)`,
    and returns `prev + mixed`. -/
@[expose] def run_ir_core_stageAtom : CodeAtom :=
  { id := run_ir_core_stageAtomId
    debugName := ".text.run_ir_core_stage"
    align := 4
    bytes := [
      0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8,
      0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x03#8, 0xaa#8,
      0xf4#8, 0x03#8, 0x01#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8,
      0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
      0x00#8, 0x00#8, 0x14#8, 0x8b#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8,
      0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
    ]
    relocs := [
      { offset := 0x14, kind := .call26, target := .sym "eval_opcode_switch" false, addend := 0 },
      { offset := 0x1c, kind := .call26, target := .sym "fold_lane_i64" false, addend := 0 },
      { offset := 0x2c, kind := .call26, target := .sym "bump_atomic_metric" false, addend := 0 }
    ] }

private def core_stage_blk0 : FnMachBlock :=
  { startOff := 0
    insts := [
      { inst := .stp .W64 (.gpr 29#5) (.gpr 30#5) (.PreIndex .sp 0xffffffffffffffe0#64) },
      { inst := .stp .W64 (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x10#64) },
      { inst := .addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false },
      { inst := .logicalShift .W64 .ORR (.gpr 19#5) .xzr (.gpr 3#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 1#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 1 (.sym "eval_opcode_switch" false) 3 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 2 (.sym "fold_lane_i64" false) 2 1 },
      { inst := .logicalShift .W64 .ORR (.gpr 20#5) .xzr (.gpr 0#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0 },
      { inst := .logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr 20#5) .LSL 0 },
      { inst := .bl 0x0#64, reloc := .call26 0 (.sym "bump_atomic_metric" false) 2 1 },
      { inst := .addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 20#5) .LSL 0 },
      { inst := .ldp .W64 false (.gpr 20#5) (.gpr 19#5) (.Offset .sp 0x10#64) },
      { inst := .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x20#64) }
    ]
    term := some { inst := .ret (.gpr 30#5) } }

private def run_ir_core_stageMachCFG : FnMachCFG :=
  { entry := 0
    symSigs := [
      (.sym "bump_atomic_metric" false, 2, 1),
      (.sym "eval_opcode_switch" false, 3, 1),
      (.sym "fold_lane_i64" false, 2, 1)]
    blocks := [core_stage_blk0] }

private def run_ir_core_stageHints : FnHints :=
  { layout := { frameSize := 32, maxCalleeStack := 0, regions := [.slot 0 0 8, .slot 1 8 8, .slot 2 16 8, .slot 3 24 8] }
    retRegs := [(.gpr 0#5, .i64)]
    blockIns := [mkBin [(.gpr 0#5, .i64), (.gpr 1#5, .i64), (.gpr 2#5, .i64), (.gpr 3#5, .i64)]] }

private def core_stage_ir0 : BasicBlock :=
  { params := [.i64, .i64, .i64, .i64]
    ops := [
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 5],
      .call 1 [7, 6, 5] 1,
      .pure (.const64 0x0#64) [], .pure .or64 [0, 2],
      .call 2 [2, 0] 1,
      .pure (.const64 0x0#64) [], .pure .or64 [0, 1],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 9],
      .pure (.const64 0x0#64) [], .pure .or64 [0, 3],
      .call 0 [2, 0] 1,
      .pure .add64 [0, 5]
    ]
    term := .ret [0] }

private def run_ir_core_stageIR : IRFn :=
  { name := "", entry := 0, params := [.i64, .i64, .i64, .i64], retTys := [.i64], allocas := []
    blocks := [core_stage_ir0] }

private theorem run_ir_core_stage_decompiled :
    checkFnDecompiled run_ir_core_stageAtom run_ir_core_stageMachCFG
      run_ir_core_stageHints run_ir_core_stageIR = true :=
  checkFnDecompiled_of_perBlock [([], run_ir_core_stageAtom.bytes)] [] [0]
    (by decide +kernel) (.cons (by decide +kernel) .nil) (.cons (by decide +kernel) .nil)

private theorem run_ir_core_stage_all64 : run_ir_core_stageHints.allBlockIn64 = true := by
  decide +kernel

/-- Top-level ABI specification for `run_ir_core_stage(op, a, b, counter)` composing all three
    verified callees (`eval_opcode_switch`, `fold_lane_i64`, `bump_atomic_metric`). -/
@[expose] def irPipelineCoreAbiSpec (v : BitVec 64) : AbiSpec where
  stackNeed := 32
  pre rb := ⌜MemWidth.X64.isAligned rb.x3 = true⌝ ∗ ptsTo rb.x3 .full (Arm64.leBytes64 v)
  post rb rb' :=
    let mixed := foldLaneSpec (evalOpcodeSpec rb.x0 rb.x1 rb.x2) rb.x1
    ⌜rb'.x0 = v + mixed⌝ ∗ ptsTo rb.x3 .full (Arm64.leBytes64 (v + mixed))

/-- Compositional 3-callee `CalleeEnv` binding `SymId 0 = bump_atomic_metric`,
    `SymId 1 = eval_opcode_switch`, and `SymId 2 = fold_lane_i64`. -/
private def irPipelineCallees (pl : LinkPlacement) : CalleeEnv :=
  calleeEnvOfList pl run_ir_core_stageMachCFG.symSigs [
    fun s => ∃ v : BitVec 64, s = abiCallSpec 2 1 (bumpAtomicMetricAbiSpec v),
    fun s => s = abiCallSpec 3 1 (pureRegAbiSpec 0 (fun _ => True)
      (fun rb => evalOpcodeSpec rb.x0 rb.x1 rb.x2)),
    fun s => s = abiCallSpec 2 1 (pureRegAbiSpec 0 (fun _ => True)
      (fun rb => foldLaneSpec rb.x0 rb.x1))
  ]

/-- End-to-end closed compositional `AtomSep.AbiCallOk` for `run_ir_core_stageAtom`, composing
    `eval_opcode_switch_abiCallOk` (10-arm jump table), `fold_lane_i64_transfer_abiCallOk`
    (`VDec-TV` monomorphized clone transfer), and `bump_atomic_metric_abiCallOk` (SC `ldaddal`)
    through `CalleeEnv` (`MProg.doCall`) and `calleeAbiEnv_3`. -/
theorem ir_pipeline_capstone_abiCallOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (v : BitVec 64)
    (hctxCore : ctx ⊢ CodeAtomLoaded run_ir_core_stageAtom pl)
    (hctxSwitch : ctx ⊢ CodeAtomLoaded eval_opcode_switchAtom pl)
    (hctxTable : ctx ⊢ RODataAtomLoaded eval_opcode_switchTableAtom pl)
    (hctxClone : ctx ⊢ CodeAtomLoaded fold_lane_i64Atom pl)
    (hctxAtomic : ctx ⊢ CodeAtomLoaded bump_atomic_metricAtom pl)
    (hSymSwitch : pl.symAddr "eval_opcode_switch" = pl.atomAddr eval_opcode_switchAtom.id)
    (hSymClone : pl.symAddr "fold_lane_i64" = pl.atomAddr fold_lane_i64Atom.id)
    (hSymAtomic : pl.symAddr "bump_atomic_metric" = pl.atomAddr bump_atomic_metricAtom.id)
    (hnoVenSwitch : pl.veneerAt run_ir_core_stageAtom.id 0x14 = none)
    (hnoVenClone : pl.veneerAt run_ir_core_stageAtom.id 0x1c = none)
    (hnoVenAtomic : pl.veneerAt run_ir_core_stageAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr run_ir_core_stageAtom.id) ctx (irPipelineCoreAbiSpec v) := by
  have hOkSwitch := eval_opcode_switch_abiCallOk (onExit := onExit) hctxSwitch hctxTable
  have hOkClone := fold_lane_i64_transfer_abiCallOk (onExit := onExit) hctxClone
  have hOkAtomic := fun w => bump_atomic_metric_abiCallOk (onExit := onExit) hctxAtomic w
  have hcallees : CalleeAbiEnv onExit run_ir_core_stageAtom pl ctx 0
      run_ir_core_stageMachCFG.symSigs (irPipelineCallees pl) := by
    refine calleeAbiEnv_3
      (calleeEntryOk_abi (symName := "bump_atomic_metric") (argCount := 2) (retCount := 1) rfl ?_ ?_)
      (calleeEntryOk_abi (symName := "eval_opcode_switch") (argCount := 3) (retCount := 1) rfl ?_ ?_)
      (calleeEntryOk_abi (symName := "fold_lane_i64") (argCount := 2) (retCount := 1) rfl ?_ ?_)
    · intro r hr hkind hsym
      simp only [run_ir_core_stageAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hsym
      · simp at hsym
      · exact hnoVenAtomic
    · rintro irSpec ⟨w, rfl⟩
      exact ⟨bumpAtomicMetricAbiSpec w, rfl, {}, Nat.le_refl 0, by rw [hSymAtomic]; exact hOkAtomic w⟩
    · intro r hr hkind hsym
      simp only [run_ir_core_stageAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · exact hnoVenSwitch
      · simp at hsym
      · simp at hsym
    · rintro irSpec rfl
      exact ⟨pureRegAbiSpec 0 (fun _ => True) (fun rb => evalOpcodeSpec rb.x0 rb.x1 rb.x2),
        rfl, {}, Nat.le_refl 0, by rw [hSymSwitch]; exact hOkSwitch⟩
    · intro r hr hkind hsym
      simp only [run_ir_core_stageAtom, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl
      · simp at hsym
      · exact hnoVenClone
      · simp at hsym
    · rintro irSpec rfl
      exact ⟨pureRegAbiSpec 0 (fun _ => True) (fun rb => foldLaneSpec rb.x0 rb.x1),
        rfl, {}, Nat.le_refl 0, by rw [hSymClone]; exact hOkClone⟩
  refine liftFnAtom_monadic_sound run_ir_core_stageAtom run_ir_core_stageMachCFG
    run_ir_core_stageHints run_ir_core_stageIR (irPipelineCallees pl)
    (irPipelineCoreAbiSpec v) 4 1
    (fun _ => []) (fun rb => [RWRegion.init rb.x3 (Arm64.leBytes64 v)])
    (fun rb => ⌜MemWidth.X64.isAligned rb.x3 = true⌝ ∗ emp) (fun _ => 1)
    hctxCore run_ir_core_stage_decompiled run_ir_core_stage_all64 rfl rfl rfl rfl {}
    hcallees ?_ ?_
  · intro rb; dsimp only [irPipelineCoreAbiSpec]
    refine pure_sepConj_elim_left fun hal => Entails.trans ?_ (bupd_intro _)
    simp only [rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
    exact Entails.trans (ptsTo_to_rwBytesOwn rb.x3 (Arm64.leBytes64 v))
      (Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm))
  · intro rb ab
    rw [show readCallArgVals rb 4 = [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] from rfl,
      show run_ir_core_stageIR.entry = 0 from rfl,
      show run_ir_core_stageIR.allocas = [] from rfl]
    simp only [allocasToRWRegions, List.nil_append]
    rw [evalMonadicFuel_succ_blk (blk := core_stage_ir0) rfl]
    simp only [core_stage_ir0, evalMonadicOps_pure_step, evalMonadicOps_call_step,
      evalPureOp, envGetList, envGet, Val.as64, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, BitVec.zero_or, MProg.call_bind]
    refine MProgOk.pure_left fun hal => ?_
    -- Call 1: `BL eval_opcode_switch(op, a, b)` -> `ev = evalOpcodeSpec op a b`
    let ev := evalOpcodeSpec rb.x0 rb.x1 rb.x2
    let spec1 := abiCallSpec 3 1 (pureRegAbiSpec 0 (fun _ => True) (fun r => evalOpcodeSpec r.x0 r.x1 r.x2))
    refine MProgOk.call (spec := spec1)
      (R := rwRegionsOwn [RWRegion.init rb.x3 (Arm64.leBytes64 v)])
      (rwOf := fun _ => [RWRegion.init rb.x3 (Arm64.leBytes64 v)])
      (pOf := fun rv => ⌜rv = [.i64 ev]⌝ ∗ emp)
      rfl ?_ ?_ ?_
    · simp only [spec1, abiCallSpec, abiCallPre, pureRegAbiSpec, regionsOwn, sepConj_emp]
      exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (bupd_intro _)
    · intro rv hlen hall
      rcases rv with _ | ⟨v0, rest⟩
      · simp at hlen
      rcases rest with _ | ⟨_, _⟩
      · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
        simp only [spec1, abiCallSpec, abiCallPost, pureRegAbiSpec, sepConj_emp, regionsOwn, ev]
        rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2] =
          { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2 } from rfl]
        refine pure_sepConj_elim_left fun hr0 => Entails.trans ?_ (bupd_intro _)
        have hEq : ([Val.i64 r0] : List Val) = [.i64 (evalOpcodeSpec rb.x0 rb.x1 rb.x2)] := by
          simp [hr0]
        exact Entails.trans (pure_sepConj_intro_left hEq Entails.rfl) (by sep_perm)
      · simp at hlen
    · intro rv hlen hall
      refine MProgOk.pure_left fun hrv => ?_
      subst hrv
      simp only [envGet,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      -- Call 2: `BL fold_lane_i64(ev, a)` -> `mixed = foldLaneSpec ev a`
      let mixed := foldLaneSpec ev rb.x1
      let spec2 := abiCallSpec 2 1 (pureRegAbiSpec 0 (fun _ => True) (fun r => foldLaneSpec r.x0 r.x1))
      refine MProgOk.call (spec := spec2)
        (R := rwRegionsOwn [RWRegion.init rb.x3 (Arm64.leBytes64 v)])
        (rwOf := fun _ => [RWRegion.init rb.x3 (Arm64.leBytes64 v)])
        (pOf := fun rv => ⌜rv = [.i64 mixed]⌝ ∗ emp)
        rfl ?_ ?_ ?_
      · simp only [spec2, abiCallSpec, abiCallPre, pureRegAbiSpec, regionsOwn, sepConj_emp]
        exact Entails.trans (pure_sepConj_intro_left trivial Entails.rfl) (bupd_intro _)
      · intro rv hlen hall
        rcases rv with _ | ⟨v0, rest⟩
        · simp at hlen
        rcases rest with _ | ⟨_, _⟩
        · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
          simp only [spec2, abiCallSpec, abiCallPost, pureRegAbiSpec, sepConj_emp,
            regionsOwn, mixed]
          rw [show regsOfArgs [.i64 ev, .i64 rb.x1] = { x0 := ev, x1 := rb.x1 } from rfl]
          refine pure_sepConj_elim_left fun hr0 => Entails.trans ?_ (bupd_intro _)
          have hEq : ([Val.i64 r0] : List Val) = [.i64 (foldLaneSpec ev rb.x1)] := by
            simp [hr0]
          exact Entails.trans (pure_sepConj_intro_left hEq Entails.rfl) (by sep_perm)
        · simp at hlen
      · intro rv hlen hall
        refine MProgOk.pure_left fun hrv => ?_
        subst hrv
        simp only [envGet,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        -- Call 3: `BL bump_atomic_metric(counter, mixed)` -> `prev = v`, `*counter = v + mixed`
        let spec3 := abiCallSpec 2 1 (bumpAtomicMetricAbiSpec v)
        refine MProgOk.call (spec := spec3) (R := emp)
          (rwOf := fun _ => [RWRegion.init rb.x3 (Arm64.leBytes64 (v + mixed))])
          (pOf := fun rv => ⌜rv = [.i64 v]⌝ ∗ emp)
          ⟨v, rfl⟩ ?_ ?_ ?_
        · simp only [spec3, abiCallSpec, abiCallPre, bumpAtomicMetricAbiSpec,
            rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
          rw [show packArgsAux {} 0 2 [.i64 rb.x3, .i64 mixed] = some { x0 := rb.x3, x1 := mixed } from rfl]
          dsimp only [Option.elim]
          exact Entails.trans (rwBytesOwn_to_ptsTo rb.x3 _)
            (Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (bupd_intro _))
        · intro rv hlen hall
          rcases rv with _ | ⟨v0, rest⟩
          · simp at hlen
          rcases rest with _ | ⟨_, _⟩
          · obtain ⟨r0, rfl⟩ := hall v0 (by simp)
            simp only [spec3, abiCallSpec, abiCallPost, bumpAtomicMetricAbiSpec,
              rwRegionsOwn, regionsOwn, RWRegion.init, sepConj_emp]
            rw [show regsOfArgs [.i64 rb.x3, .i64 mixed] = { x0 := rb.x3, x1 := mixed } from rfl]
            refine pure_sepConj_elim_left fun hr0 => Entails.trans ?_ (bupd_intro _)
            have hEq : ([Val.i64 r0] : List Val) = [.i64 v] := by simp [hr0]
            exact Entails.trans (ptsTo_to_rwBytesOwn rb.x3 _)
              (Entails.trans (pure_sepConj_intro_left hEq Entails.rfl) (by sep_perm))
          · simp at hlen
        · intro rv hlen hall
          refine MProgOk.pure_left fun hrv => ?_
          subst hrv
          simp only [evalMonadicOps_nil, envGet,
            List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            MProg.ret_bind]
          refine MProgOk.ret ?_
          simp only [abiCallPost, irPipelineCoreAbiSpec, allocasUninit, rwRegionsOwn,
            regionsOwn, RWRegion.init, sepConj_emp, ev, mixed]
          rw [show regsOfArgs [.i64 rb.x0, .i64 rb.x1, .i64 rb.x2, .i64 rb.x3] =
            { x0 := rb.x0, x1 := rb.x1, x2 := rb.x2, x3 := rb.x3 } from rfl]
          exact Entails.trans (rwBytesOwn_to_ptsTo rb.x3 _)
            (Entails.trans (pure_sepConj_intro_left rfl Entails.rfl) (bupd_intro _))

/-! ## Strict Axiom Audit Pins -/

/-- info: 'VDec.Testing.CompilerCapstone.eval_opcode_switch_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.eval_opcode_switch_abiCallOk

/-- info: 'VDec.Testing.CompilerCapstone.bump_atomic_metric_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.bump_atomic_metric_abiCallOk

/-- info: 'VDec.Testing.CompilerCapstone.fold_lane_u64_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.fold_lane_u64_abiCallOk

/--
info: 'VDec.Testing.CompilerCapstone.fold_lane_i64_transfer_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.fold_lane_i64_transfer_abiCallOk

/-- info: 'VDec.Testing.CompilerCapstone.pass_loop_capstone_abiCallOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.pass_loop_capstone_abiCallOk

/--
info: 'VDec.Testing.CompilerCapstone.ir_pipeline_capstone_abiCallOk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms VDec.Testing.CompilerCapstone.ir_pipeline_capstone_abiCallOk

end VDec.Testing.CompilerCapstone
