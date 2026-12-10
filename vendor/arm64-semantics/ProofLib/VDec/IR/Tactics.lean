/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.IR.WP
public import ProofLib.VDec.IR.Focus
public import ProofLib.VDec.IR.Loop
public import ProofLib.VDec.IR.SimdLib
public import ProofLib.VDec.IR.BV
public import ProofLib.BV.Solve
public import ProofLib.Sep.Tactics
public meta import Lean
public meta import ProofLib.Sep.Tactics
public meta import ProofLib.VDec.IR.WP
public meta import ProofLib.VDec.IR.Focus
meta import ProofLib.BV.Addr

/-!
# `IRProofLib` Core Tactics (`VDec.IR.Tactics`)

- **Layer / Role**: Untrusted proof tactics (`Role::Proof`, `0` TCB edits).
- **Exports**:
  - `ir_enter`: steps `IRReaches.step` / `IRReachesExit.step` on the current block, unfolds
    `blk.ops`/`blk.term`, and reduces all leading pure ops.
  - `ir_pure`: reduces leading pure ops, `envGet`, and `Val` projections in `wpOps` / `wpTerm`.
  - `ir_step_mem`: single-step meta tactic for `.pure` ops, scalar loads/stores/pair ops (including
    `.load .B8`, mixed initialized/uninitialized `.storePair64`, and arbitrary fractional `Dfrac`),
    64-bit `.loadD`/`.storeD`, 128-bit `.loadQ`/`.storeQ`/`.loadPairQ`/`.storePairQ`, and
    multi-vector `.loadVecN`/`.storeVecN`, automatically matching heap cells
    (`ptsToU{128,64,32,16,8}`, `ptsTo`, `ptsToUninit`) and pulling frames.
  - `ir_steps`: repeats `ir_step_mem` across straight-line pure + scalar/vector memory ops,
    stopping cleanly at `.call`, slice loads/stores, `.undef64`, or block terminators.
  - `ir_alloca_split` / `ir_alloca_reclaim`: split a `ptsToUninit base total` slot into flat
    `ptsToUninit` sub-slots and reclaim mixed initialized/uninitialized sub-slots back into
    `ptsToUninit base total` inside `wpOps` or `IRReaches`.
  - `ir_materialize_uninit`: materialize a `ptsToUninit addr len` atom anywhere in the precondition
    into `ptsTo addr .full bs` inside `wpOps` or `IRReaches`.
  - `ir_undef <x>`: introduces a universally quantified `BitVec 64` for `Op.undef64` and runs `ir_pure`.
  - `ir_load64` / `ir_load64_at` / `ir_load64_dq_at` / `ir_load32_at` / `ir_load32_dq_at` /
    `ir_load16_at` / `ir_load16_dq_at` / `ir_load8_at` / `ir_load8_dq_at` / `ir_loadPair32_at` /
    `ir_loadPair32_dq_at` / `ir_loadPair64` / `ir_store64` / `ir_store32_at` / `ir_store16_at` /
    `ir_store8_at` / `ir_store8_uninit_at` / `ir_storePair64` / `ir_storePair64_uninit`:
    one-line memory-op steps that automatically cancel the focused cell via `sep_frame` and
    instantiate the residual frame `?R` without manual `(R := ...)` annotations.
  - `ir_load8_u32_byte` / `ir_load8_u32_byte_dq` / `ir_load16_u32_slice` /
    `ir_load16_u32_slice_dq` / `ir_store8_byte` / `ir_store16_slice`: byte and halfword slice
    memory-op steps over `ptsTo base dq bs`.
  - `ir_branch <h>` / `ir_branch_bv <h>`: splits `condBr` into taken (`= true`) and not-taken
    (`= false`) arms (`ir_branch_bv` additionally fuses `ConditionHolds` on `subPState` /
    `addPState` / `logicalPState`, including 8-bit `zeroExtend 32` `.LE` comparisons, without
    unfolding `AddWithCarry`).
  - `ir_bv_solve`: normalizes `LowIR` width casts, bitmasks, and AArch64 flags across the goal
    and hypotheses, then discharges the remaining bitvector obligation via `bv_solve_fast`.
  - `ir_exists <x>` / `ir_pure_left <h>` / `ir_bupd` / `ir_conseq`: structural rules inside
    `wpOps` and `IRReaches` that automatically pull non-outermost `∃ₛ`/`⌜φ⌝`/`|==>` from anywhere
    in the separating conjunction tree.
  - `ir_frame` / `ir_ret`: close framing and `ret` terminator goals via `sep_frame`.
-/

public section

set_option autoImplicit false

namespace VDec.IR

open Arm64 AtomSep

/-- Introduce a pure proposition on the left of a `SepProp` conjunction. -/
theorem sepPure_intro {P Q : SepProp} {φ : Prop} (hφ : φ) (h : P ⊢ Q) : P ⊢ ⌜φ⌝ ∗ Q :=
  Entails.trans (Entails.of_eq (emp_sepConj P).symm) (sepConj_mono (pure_intro hφ) h)

/-- Eliminate a pure proposition on the left of a `SepProp` conjunction. -/
theorem sepPure_elim {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) : ⌜φ⌝ ∗ P ⊢ Q :=
  sepImp_elim (pure_elim fun hφ => sepImp_intro (Entails.trans (Entails.of_eq (emp_sepConj P)) (h hφ)))

theorem bitVec_ofInt_zero : BitVec.ofInt 64 0 = 0#64 := rfl
theorem bitVec_ofInt_ofNat (n : Nat) : BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n := rfl
theorem bitVec_ofInt_ofNat_lit (n : Nat) : BitVec.ofInt 64 (OfNat.ofNat n) = BitVec.ofNat 64 n := rfl

theorem bv64_canon_add_offset_eq {base target root1 root2 : BitVec 64} {offB offT rel : Nat}
    (hB : base = root1 + BitVec.ofNat 64 offB)
    (hT : target = root2 + BitVec.ofNat 64 offT)
    (hroot : root1 = root2)
    (hsum : BitVec.ofNat 64 offB + BitVec.ofNat 64 rel = BitVec.ofNat 64 offT) :
    base + BitVec.ofNat 64 rel = target := by
  rw [hB, hT, hroot, BitVec.add_assoc, hsum]

theorem bv64_canon_add_left (e root : BitVec 64) (k1 : Nat) (lhs : BitVec 64) (kOut : Nat)
    (h1 : e = root + BitVec.ofNat 64 k1)
    (hsum : lhs + BitVec.ofNat 64 k1 = BitVec.ofNat 64 kOut) :
    lhs + e = root + BitVec.ofNat 64 kOut := by
  rw [h1, BitVec.add_comm lhs, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k1) lhs, hsum]

theorem sepConj_pull_mid (A T R : SepProp) : (A ∗ (T ∗ R)) = (T ∗ (A ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm A T, sepConj_assoc]

theorem sepConj_pull_left (A T R B : SepProp) (h : A = (T ∗ R)) : (A ∗ B) = (T ∗ (R ∗ B)) := by
  rw [h, sepConj_assoc]

theorem sepConj_pull_right_mid (A B T R : SepProp) (h : B = (T ∗ R)) : (A ∗ B) = (T ∗ (A ∗ R)) := by
  rw [h, sepConj_pull_mid]

theorem bupd_sepConj_mono {A B C D : SepProp} (h1 : A ⊢ |==> C) (h2 : B ⊢ |==> D) :
    (A ∗ B) ⊢ |==> (C ∗ D) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj C D)

theorem bupd_entails_of_eq_intro {A B : SepProp} (h : A = B) : A ⊢ |==> B :=
  Entails.trans (Entails.of_eq h) (bupd_intro B)

theorem bupd_entails_eq_right {A B C : SepProp} (h : A ⊢ |==> B) (heq : B = C) : A ⊢ |==> C :=
  heq ▸ h

theorem mod64_1 : 1 % 64 = 1 := rfl
theorem mod64_2 : 2 % 64 = 2 := rfl
theorem mod64_3 : 3 % 64 = 3 := rfl
theorem mod64_4 : 4 % 64 = 4 := rfl
theorem mod64_8 : 8 % 64 = 8 := rfl
theorem mod64_16 : 16 % 64 = 16 := rfl
theorem mod64_24 : 24 % 64 = 24 := rfl
theorem mod64_32 : 32 % 64 = 32 := rfl
theorem mod64_48 : 48 % 64 = 48 := rfl
theorem mod64_56 : 56 % 64 = 56 := rfl
theorem mod64_57 : 57 % 64 = 57 := rfl
theorem mod32_1 : 1 % 32 = 1 := rfl
theorem mod32_2 : 2 % 32 = 2 := rfl
theorem mod32_5 : 5 % 32 = 5 := rfl
theorem mod32_7 : 7 % 32 = 7 := rfl
theorem mod32_8 : 8 % 32 = 8 := rfl
theorem mod32_16 : 16 % 32 = 16 := rfl
theorem mod32_24 : 24 % 32 = 24 := rfl

/-- Unfold folded `BasicBlock.ops` / `BasicBlock.term` projections on a `wpOps` goal without
    touching the spatial precondition `P` or environment `env`. -/
syntax (name := irUnfoldBlockProjTac) "ir_unfold_block_proj" : tactic

/-- Normalize leading `.pure` ops (with ANF `let`-sharing for SIMD / multi-use compound ops)
    and empty `wpOps []` terminators in `O(N)` without unfolding memory ops or invoking default
    simprocs. -/
syntax (name := irPureTac) "ir_pure" : tactic

/-- Enter the current `IRReaches` or `IRReachesExit` basic block (`step rfl`), unfold
    `blk.ops` / `blk.term` so memory-first or call-first blocks expose `op :: rest`, and reduce
    all leading pure ops. -/
macro "ir_enter" : tactic =>
  `(tactic| (
    first | refine IRReaches.step rfl ?_ | refine IRReachesExit.step rfl ?_
    try dsimp only [wpBlock, List.reverse, List.reverseAux, List.append]
    try ir_unfold_block_proj
    ir_pure))

/-- Step past an `Op.undef64` op, naming the arbitrary hardware `BitVec 64` value, then run `ir_pure`. -/
macro "ir_undef" x:ident : tactic =>
  `(tactic| (
    apply wpOps_undef64_intro
    intro $x:ident
    ir_pure))

/-- Apply consequence (`P ⊢ ?Q` or `P ⊢ Q`) on a `wpOps`, `IRReaches`, or `IRReachesExit` goal. -/
syntax "ir_conseq" (ppSpace colGt term)? : tactic

macro_rules
  | `(tactic| ir_conseq) =>
      `(tactic| first | apply wpOps.conseq | apply IRReaches.conseq | apply IRReachesExit.conseq)
  | `(tactic| ir_conseq $q:term) =>
      `(tactic| first | apply wpOps.conseq (Q := $q) | apply IRReaches.conseq (P' := $q) | apply IRReachesExit.conseq (P' := $q))

theorem option_bind_some {α β : Type _} (x : α) (f : α → Option β) :
    Option.bind (some x) f = f x := rfl

theorem bind_option_some {α β : Type _} (x : α) (f : α → Option β) :
    (some x >>= f) = f x := rfl

/-- Step the head `Option.bind` / `Bind.bind` on `some x` via targeted `rw` without expanding
    inner `let` bindings. Accepts an optional rewrite equation `h` and/or `at hyp`. -/
syntax "vdec_step_bind" (ppSpace colGt term)? (" at " ident)? : tactic

macro_rules
  | `(tactic| vdec_step_bind) =>
      `(tactic| (first | rw [bind_option_some] | rw [option_bind_some]))
  | `(tactic| vdec_step_bind $h:term) =>
      `(tactic| (rw [$h:term]; first | rw [bind_option_some] | rw [option_bind_some]))
  | `(tactic| vdec_step_bind at $hyp:ident) =>
      `(tactic| (first | rw [bind_option_some] at $hyp:ident | rw [option_bind_some] at $hyp:ident))
  | `(tactic| vdec_step_bind $h:term at $hyp:ident) =>
      `(tactic| (rw [$h:term] at $hyp:ident; first | rw [bind_option_some] at $hyp:ident | rw [option_bind_some] at $hyp:ident))

/-- Step past a 64-bit load (`Op.load .X64 false true`) by focusing a matching `ptsToU64` atom in
    the current precondition via `sep_frame`, then normalize following pure ops. -/
macro "ir_load64" : tactic =>
  `(tactic| (
    refine wpOps_load64 ?_ ?_
    · sep_frame; try exact Entails.rfl
    · ir_pure))

/-- Step past a 128-bit pair load (`Op.loadPair64`) by focusing two contiguous `ptsToU64` atoms
    via `sep_frame`, then normalize following pure ops. -/
macro "ir_loadPair64" : tactic =>
  `(tactic| (
    refine wpOps_loadPair64_u64 ?_ ?_
    · sep_frame; try exact Entails.rfl
    · ir_pure))

/-- Step past a 64-bit store over an initialized `ptsToU64` cell via `sep_frame`, then run `ir_pure`. -/
macro "ir_store64" : tactic =>
  `(tactic| (
    refine wpOps_store64 ?_ ?_
    · sep_frame; try exact Entails.rfl
    · ir_pure))

/-- Step past a 128-bit pair store over two initialized `ptsToU64` cells via `sep_frame`, then run `ir_pure`. -/
macro "ir_storePair64" : tactic =>
  `(tactic| (
    refine wpOps_storePair64_u64 ?_ ?_
    · sep_frame; try exact Entails.rfl
    · ir_pure))

/-- Step past a 128-bit pair store over `ptsToUninit addr 16` via `sep_frame`, then run `ir_pure`. -/
macro "ir_storePair64_uninit" : tactic =>
  `(tactic| (
    refine wpOps_storePair64_uninit ?_ ?_
    · sep_frame; try exact Entails.rfl
    · ir_pure))

/-- Discharge `P ⊢ target ∗ ?R` by pulling `target` out via `sep_perm` on equality (falling back to `sep_cancel` / `sep_frame`). -/
macro "ir_pull_frame" : tactic =>
  `(tactic| (
    try dsimp only [envGet, Val.as64]
    first
      | (apply Entails.of_eq; sep_perm)
      | (sep_cancel; exact Entails.rfl)
      | (sep_frame; try exact Entails.rfl)))

/-- Step past a 64-bit load at an rewritten address `haddr`, inferring the residual frame `?R`. -/
macro "ir_load64_at" v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load64_at (dq := .full) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past a 64-bit load with arbitrary fractional permission `dq` at `haddr`, inferring `?R`. -/
macro "ir_load64_dq_at" dq:term "," v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load64_dq_at (dq := $dq:term) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past a 32-bit unsigned load at `haddr` (`.full`), inferring `?R`. -/
macro "ir_load32_at" v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load32_u32_at (dq := .full) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 32-bit unsigned load with arbitrary `dq` at `haddr`, inferring `?R`. -/
macro "ir_load32_dq_at" dq:term "," v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load32_u32_at (dq := $dq:term) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 32-bit store over an initialized `ptsToU32` at `haddr`, inferring `?R`. -/
macro "ir_store32_at" oldV:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_store32_at (oldV := $oldV:term)
    · exact $haddr:term
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 16-bit unsigned load at `haddr` (`.full`), inferring `?R`. -/
macro "ir_load16_at" v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load16_u32_at (dq := .full) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 16-bit unsigned load with arbitrary `dq` at `haddr`, inferring `?R`. -/
macro "ir_load16_dq_at" dq:term "," v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load16_u32_at (dq := $dq:term) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 16-bit store over an initialized `ptsToU16` at `haddr`, inferring `?R`. -/
macro "ir_store16_at" oldV:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_store16_at (oldV := $oldV:term)
    · exact $haddr:term
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past an 8-bit unsigned load at `haddr` (`.full`), inferring `?R`. -/
macro "ir_load8_at" v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load8_u32_at (dq := .full) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past an 8-bit unsigned load with arbitrary `dq` at `haddr`, inferring `?R`. -/
macro "ir_load8_dq_at" dq:term "," v:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_load8_u32_at (dq := $dq:term) (v := $v:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past an 8-bit store over an initialized `ptsToU8` at `haddr`, inferring `?R`. -/
macro "ir_store8_at" oldV:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_store8_at (oldV := $oldV:term)
    · exact $haddr:term
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past an 8-bit store over `ptsToUninit addr 1` at `haddr`, inferring `?R`. -/
macro "ir_store8_uninit_at" haddr:term : tactic =>
  `(tactic| (
    apply wpOps_store8_uninit_at
    · exact $haddr:term
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a contiguous 32-bit pair load (`ldp w1, w2` lowered to `.load .X64 false true`)
    at `haddr` (`.full`), inferring `?R` and reducing both 32-bit halves via `ir_pure`. -/
macro "ir_loadPair32_at" v1:term "," v2:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_loadPair32_as64_at (dq := .full) (v1 := $v1:term) (v2 := $v2:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a contiguous 32-bit pair load with arbitrary `dq` at `haddr`, inferring `?R`. -/
macro "ir_loadPair32_dq_at" dq:term "," v1:term "," v2:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_loadPair32_as64_at (dq := $dq:term) (v1 := $v1:term) (v2 := $v2:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64, Val.as32]
    ir_pure))

/-- Step past a 64-bit store at an rewritten address `haddr`, inferring the residual frame `?R`. -/
macro "ir_store64_at" oldV:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_store64_at (oldV := $oldV:term)
    · exact $haddr:term
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past a 128-bit pair load at an rewritten address `haddr`, inferring `?R`. -/
macro "ir_loadPair64_at" v1:term "," v2:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_loadPair64_at (dq := .full) (v1 := $v1:term) (v2 := $v2:term)
    · exact $haddr:term
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past a 128-bit pair store over initialized cells at `haddr`, inferring `?R`. -/
macro "ir_storePair64_at" old1:term "," old2:term "," haddr:term : tactic =>
  `(tactic| (
    apply wpOps_storePair64_at (old1 := $old1:term) (old2 := $old2:term)
    · exact $haddr:term
    · rfl
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past a 128-bit pair store over `ptsToUninit addr 16` at `haddr`, inferring `?R`. -/
macro "ir_storePair64_uninit_at" haddr:term : tactic =>
  `(tactic| (
    apply wpOps_storePair64_uninit_at
    · exact $haddr:term
    · rfl
    · rfl
    · ir_pull_frame
    try dsimp only [envGet, Val.as64]
    ir_pure))

/-- Step past an 8-byte `loadD` slice at `base + off`, inferring the residual frame `?R`. -/
macro "ir_loadD_slice" base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_loadD_slice (base := $base:term) (dq := .full) (off := $off:term) (fullBs := $bs:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbound:term
    ir_pure))

/-- Step past a byte store at `base + off`, inferring the residual frame `?R`. -/
macro "ir_store8_byte" base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_store8_byte (base := $base:term) (off := $off:term) (fullBs := $bs:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbound:term
    ir_pure))

/-- Step past an unsigned byte load (`ldrb`) at `base + off` (`.full`), inferring `?R`. -/
macro "ir_load8_u32_byte" base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load8_u32_byte (base := $base:term) (dq := .full) (off := $off:term) (fullBs := $bs:term)
      (hoff := $hbound:term)
    case hent => ir_pull_frame
    case haddr => exact $haddr:term
    ir_pure))

/-- Step past an unsigned byte load (`ldrb`) with arbitrary `dq` at `base + off`, inferring `?R`. -/
macro "ir_load8_u32_byte_dq" dq:term "," base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load8_u32_byte_dq (base := $base:term) (dq := $dq:term) (off := $off:term) (fullBs := $bs:term)
      (hoff := $hbound:term)
    case hent => ir_pull_frame
    case haddr => exact $haddr:term
    ir_pure))

/-- Step past a signed byte load (`ldrsb w`) with arbitrary `dq` at `base + off`, inferring `?R`. -/
macro "ir_load8_s32_byte_dq" dq:term "," base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load8_s32_byte_dq (base := $base:term) (dq := $dq:term) (off := $off:term) (fullBs := $bs:term)
      (hoff := $hbound:term)
    case hent => ir_pull_frame
    case haddr => exact $haddr:term
    ir_pure))

/-- Step past an unsigned 16-bit halfword load (`ldrh`) at `base + 2 * idx` (`.full`), inferring `?R`. -/
macro "ir_load16_u32_slice" base:term "," idx:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load16_u32_slice (base := $base:term) (dq := .full) (idx := $idx:term) (fullBs := $bs:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbound:term
    ir_pure))

/-- Step past an unsigned 16-bit halfword load (`ldrh`) with arbitrary `dq` at `base + 2 * idx`, inferring `?R`. -/
macro "ir_load16_u32_slice_dq" dq:term "," base:term "," idx:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load16_u32_slice (base := $base:term) (dq := $dq:term) (idx := $idx:term) (fullBs := $bs:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbound:term
    ir_pure))

/-- Step past a 16-bit halfword store (`strh`) at `base + 2 * idx` into `ptsTo base .full bs`, inferring `?R`. -/
macro "ir_store16_slice" base:term "," idx:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_store16_slice (base := $base:term) (idx := $idx:term) (fullBs := $bs:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbound:term
    ir_pure))

/-- Step past a 32-bit load (`ldr w`) at `base + off` out of `ptsTo base dq bs`, inferring `?R`. -/
macro "ir_load32_u32_slice" base:term "," off:term "," v:term "," haddr:term "," hbnd:term "," hslice:term : tactic =>
  `(tactic| (
    apply wpOps_load32_u32_slice (base := $base:term) (off := $off:term) (v := $v:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbnd:term
    · exact $hslice:term
    ir_pure))

/-- Step past a 64-bit load (`ldr x`) at `base + off` out of `ptsTo base dq bs`, inferring `?R`. -/
macro "ir_load64_slice" base:term "," off:term "," v:term "," haddr:term "," hbnd:term "," hslice:term : tactic =>
  `(tactic| (
    apply wpOps_load64_slice (base := $base:term) (off := $off:term) (v := $v:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbnd:term
    · exact $hslice:term
    ir_pure))

/-- Step past a 128-bit pair load (`ldp x1, x2`) at `base + off` out of `ptsTo base dq bs`, inferring `?R`. -/
macro "ir_loadPair64_slice" base:term "," off:term "," v1:term "," v2:term "," haddr:term "," hbnd:term "," hslice:term : tactic =>
  `(tactic| (
    apply wpOps_loadPair64_slice (base := $base:term) (off := $off:term) (v1 := $v1:term) (v2 := $v2:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hbnd:term
    · exact $hslice:term
    ir_pure))

/-- Step past a 32-bit store (`str w`) at `base + off` into `ptsTo base .full bs`, inferring `?R`. -/
macro "ir_store32_slice" base:term "," off:term "," oldV:term "," haddr:term "," hval:term "," hbnd:term "," hslice:term "," hout:term : tactic =>
  `(tactic| (
    apply wpOps_store32_slice (base := $base:term) (off := $off:term) (oldV := $oldV:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hval:term
    · exact $hbnd:term
    · exact $hslice:term
    · exact $hout:term
    ir_pure))

/-- Step past a 64-bit store (`str x`) at `base + off` into `ptsTo base .full bs`, inferring `?R`. -/
macro "ir_store64_slice" base:term "," off:term "," oldV:term "," haddr:term "," hval:term "," hbnd:term "," hslice:term "," hout:term : tactic =>
  `(tactic| (
    apply wpOps_store64_slice (base := $base:term) (off := $off:term) (oldV := $oldV:term)
    · ir_pull_frame
    · exact $haddr:term
    · exact $hval:term
    · exact $hbnd:term
    · exact $hslice:term
    · exact $hout:term
    ir_pure))

/-- Step past a signed byte load (`ldrsb`) at `base + off`, inferring `?R`. -/
macro "ir_load8_s32_byte" base:term "," off:term "," bs:term "," haddr:term "," hbound:term : tactic =>
  `(tactic| (
    apply wpOps_load8_s32_byte (base := $base:term) (dq := .full) (off := $off:term) (fullBs := $bs:term)
      (hoff := $hbound:term)
    case hent => ir_pull_frame
    case haddr => exact $haddr:term
    ir_pure))

/-- Split a `condBr` goal into taken (`= true`) and not-taken (`= false`) arms, simplifying
    `ConditionHolds` on `subPState` / `logicalPState` without unfolding `AddWithCarry`. -/
macro "ir_branch" h:ident : tactic =>
  `(tactic| (
    constructor <;>
    (intro $h:ident
     try simp only [conditionHolds_EQ_subPState, conditionHolds_NE_subPState,
       ConditionHolds, subPState_z, logicalPState] at $h:ident)))

/-- Split a `condBr` goal with default hypothesis name `hbr`. -/
macro "ir_branch" : tactic => `(tactic| ir_branch hbr)

/-- Split a `condBr` goal into taken (`= true`) and not-taken (`= false`) arms, normalizing
    `ConditionHolds` on `subPState`, `addPState`, and `logicalPState` (including 8-bit
    `zeroExtend 32` `.LE` comparisons and `SXTW` bitfields via `ir_bv`) without unfolding
    `AddWithCarry`. -/
macro "ir_branch_bv" h:ident : tactic =>
  `(tactic| (
    constructor <;>
    (intro $h:ident
     try ir_bv at $h:ident
     try simp only [conditionHolds_EQ_subPState, conditionHolds_NE_subPState,
       conditionHolds_CC_subPState_toNat, conditionHolds_CS_subPState_toNat,
       conditionHolds_HI_subPState_toNat, conditionHolds_LS_subPState_toNat,
       conditionHolds_GE_subPState, conditionHolds_LT_subPState,
       conditionHolds_GT_subPState, conditionHolds_LE_subPState,
       conditionHolds_MI_subPState, conditionHolds_PL_subPState,
       conditionHolds_EQ_addPState, conditionHolds_NE_addPState,
       conditionHolds_CS_addPState, conditionHolds_CC_addPState,
       conditionHolds_MI_addPState, conditionHolds_PL_addPState,
       conditionHolds_EQ_logicalPState_decide, conditionHolds_NE_logicalPState_decide,
       conditionHolds_MI_logicalPState, conditionHolds_PL_logicalPState,
       conditionHolds_GE_logicalPState, conditionHolds_LT_logicalPState,
       conditionHolds_CS_logicalPState, conditionHolds_CC_logicalPState,
       conditionHolds_VS_logicalPState, conditionHolds_VC_logicalPState,
       conditionHolds_HI_logicalPState, conditionHolds_LS_logicalPState,
       conditionHolds_AL, conditionHolds_NV] at $h:ident
     try simp only [ConditionHolds, subPState_z, logicalPState] at $h:ident)))

/-- Split a `condBr` goal with `ir_branch_bv` using default hypothesis name `hbr`. -/
macro "ir_branch_bv" : tactic => `(tactic| ir_branch_bv hbr)

/-- Normalize `LowIR` width casts, bitmasks, and AArch64 flags across the goal and hypotheses,
    then discharge the remaining bitvector/arithmetic obligation via `bv_solve_fast` (Tiers 0–4,
    pure Lean, strictly standard kernel axioms). -/
macro "ir_bv_solve" : tactic =>
  `(tactic| (
    try intros
    try simp (discharger := first | assumption | decide) only [
      conditionHolds_LE_subPState_zeroExtend32_u8_u8,
      conditionHolds_LE_subPState_zeroExtend32_u8,
      conditionHolds_LE_subPState_u8_right,
      VDec.IR.evalBitfield_w64_sbfm_sxtw] at *
    try simp (discharger := first | assumption | decide) only [
      VDec.IR.truncate32_zeroExtend64, zeroExtend64_truncate32_of_lt, truncate32_ofNat64,
      zeroExtend64_ofNat32, zeroExtend32_ofNat8, truncate8_zeroExtend32,
      truncate16_zeroExtend32, and_mask_of_lt, toNat_zeroExtend_eq, toNat_truncate_of_lt,
      conditionHolds_AL, conditionHolds_NV,
      conditionHolds_EQ_subPState, conditionHolds_NE_subPState,
      conditionHolds_CC_subPState_toNat, conditionHolds_CS_subPState_toNat,
      conditionHolds_HI_subPState_toNat, conditionHolds_LS_subPState_toNat,
      conditionHolds_GE_subPState, conditionHolds_LT_subPState,
      conditionHolds_GT_subPState, conditionHolds_LE_subPState,
      conditionHolds_MI_subPState, conditionHolds_PL_subPState,
      conditionHolds_EQ_addPState, conditionHolds_NE_addPState,
      conditionHolds_CS_addPState, conditionHolds_CC_addPState,
      conditionHolds_MI_addPState, conditionHolds_PL_addPState,
      conditionHolds_EQ_logicalPState_decide, conditionHolds_NE_logicalPState_decide,
      conditionHolds_MI_logicalPState, conditionHolds_PL_logicalPState,
      conditionHolds_GE_logicalPState, conditionHolds_LT_logicalPState,
      conditionHolds_CS_logicalPState, conditionHolds_CC_logicalPState,
      conditionHolds_VS_logicalPState, conditionHolds_VC_logicalPState,
      conditionHolds_HI_logicalPState, conditionHolds_LS_logicalPState,
      subPState_n, subPState_z, subPState_c_eq_decide,
      addPState_n, addPState_z, addPState_c,
      logicalPState_n, logicalPState_z, logicalPState_c, logicalPState_v] at *
    all_goals (first
      | bv_solve_fast
      | (simp only [beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
          BitVec.toNat_eq, BitVec.lt_def, BitVec.le_def] at *
         bv_solve_fast)
      | fail "ir_bv_solve: all pure-Lean kernel tiers (0–4) failed to close the goal")))

/-- Cancel focused atoms via `sep_frame` and close any trailing `rest ⊢ ?R` frame MVar. -/
macro "ir_frame" : tactic =>
  `(tactic| (sep_frame; try exact Entails.rfl))

/-- Close a `ret` goal after `ir_pure` by `sep_frame`. -/
macro "ir_ret" : tactic => `(tactic| sep_frame)

/-- Pure-op step with an explicit normalized value `v`, allowing tactics to reduce only the single
    newly pushed value rather than rewriting across the spatial precondition `P`. -/
theorem wpOps_pure_intro_eq {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {op : PureOp} {args : List Nat} {rest : List Op} {env : List Val} {P : SepProp}
    {k : List Val → SepProp → Prop} {v : Val}
    (hv : evalPureOp callees.symAddr allocaBase op (envGetList env args) = v)
    (h : wpOps callees allocaBase rest (v :: env) P k) :
    wpOps callees allocaBase (.pure op args :: rest) env P k := by
  exact wpOps_pure_intro (hv ▸ h)

/-- Continuation-polymorphic 64-bit store over an initialized `ptsToU64`. -/
theorem wpOps_store64_k_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr oldV newV : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hval : (envGet env valIdx).as64 = newV)
    (hent : P ⊢ ptsToU64 addr .full oldV ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsToU64 addr .full newV ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  refine wpOps_store64 (oldV := oldV) (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr, hval]; exact hnext

/-- Continuation-polymorphic 64-bit store over `ptsToUninit addr 8`. -/
theorem wpOps_store64_uninit_k_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr newV : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hval : (envGet env valIdx).as64 = newV)
    (hent : P ⊢ ptsToUninit addr 8 ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsToU64 addr .full newV ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  refine wpOps_store64_uninit (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr, hval]; exact hnext

/-- Continuation-polymorphic 16-bit store over `ptsToUninit addr 2`. -/
theorem wpOps_store16_uninit_k_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {newV : BitVec 16} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hval : (envGet env valIdx).as32.truncate 16 = newV)
    (hent : P ⊢ ptsToUninit addr 2 ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsToU16 addr .full newV ∗ R) k) :
    wpOps callees allocaBase (.store .H16 addrIdx valIdx :: rest) env P k := by
  refine wpOps_step ⟨R, Or.inl (by rw [haddr]; exact hent), ?_⟩
  simpa [encodeStoreVal, ptsToU16, haddr, hval] using hnext

theorem trunc32_trunc8_of_64 (x : BitVec 64) : (x.truncate 32).truncate 8 = x.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

theorem trunc32_trunc16_of_64 (x : BitVec 64) : (x.truncate 32).truncate 16 = x.truncate 16 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]

/-- Continuation-polymorphic contiguous 32-bit pair load (`ldp w1, w2`) preserving `addr2`. -/
theorem wpOps_loadPair32_as64_pair {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 32} {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 4#64 = addr2)
    (hent : P ⊢ ptsToU32 addr1 dq v1 ∗ ptsToU32 addr2 dq v2 ∗ R)
    (hnext : wpOps callees allocaBase rest
      (.i64 (v1.zeroExtend 64 ||| (v2.zeroExtend 64 <<< 32)) :: env)
      (ptsToU32 addr1 dq v1 ∗ ptsToU32 addr2 dq v2 ∗ R) k) :
    wpOps callees allocaBase (.load .X64 false true addrIdx :: rest) env P k := by
  subst haddr2
  have hjoin : ptsTo addr1 dq (leBytes32 v1 ++ leBytes32 v2) =
      (ptsToU32 addr1 dq v1 ∗ ptsToU32 (addr1 + 4#64) dq v2) := by
    have hlen : (leBytes32 v1).length = 4 := by simp [leBytes32]
    simpa [ptsToU32, hlen] using ptsTo_append (addr := addr1) (dq := dq)
      (bs1 := leBytes32 v1) (bs2 := leBytes32 v2) (by simp [leBytes32])
  refine wpOps_step ⟨dq, leBytes32 v1 ++ leBytes32 v2, R, by simp [leBytes32], ?_, ?_⟩
  · rw [haddr1, hjoin]
    exact Entails.trans hent (Entails.of_eq (sepConj_assoc _ _ _).symm)
  · have hdec : decodeLoadVal .X64 false true (leBytes32 v1 ++ leBytes32 v2) =
        .i64 (v1.zeroExtend 64 ||| (v2.zeroExtend 64 <<< 32)) := by
      simp [decodeLoadVal, word64OfBytesLE_leBytes32_append]
    rw [hdec, haddr1, hjoin]
    exact wpOps.conseq (Entails.of_eq (sepConj_assoc _ _ _)) hnext

/-- Continuation-polymorphic contiguous 32-bit pair store (`stp w1, w2` lowered to `.store .X64`)
    over two adjacent initialized `ptsToU32` cells preserving `addr2`. -/
theorem wpOps_storePair32_as64_pair {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr1 addr2 : BitVec 64} {old1 old2 new1 new2 : BitVec 32} {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 4#64 = addr2)
    (hv1 : (envGet env valIdx).as64.truncate 32 = new1)
    (hv2 : ((envGet env valIdx).as64 >>> 32).truncate 32 = new2)
    (hent : P ⊢ ptsToU32 addr1 .full old1 ∗ ptsToU32 addr2 .full old2 ∗ R)
    (hnext : wpOps callees allocaBase rest env
      (ptsToU32 addr1 .full new1 ∗ ptsToU32 addr2 .full new2 ∗ R) k) :
    wpOps callees allocaBase (.store .X64 addrIdx valIdx :: rest) env P k := by
  subst haddr2
  have hjoinOld : ptsTo addr1 .full (leBytes32 old1 ++ leBytes32 old2) =
      (ptsToU32 addr1 .full old1 ∗ ptsToU32 (addr1 + 4#64) .full old2) := by
    have hlen : (leBytes32 old1).length = 4 := by simp [leBytes32]
    simpa [ptsToU32, hlen] using ptsTo_append (addr := addr1) (dq := .full)
      (bs1 := leBytes32 old1) (bs2 := leBytes32 old2) (by simp [leBytes32])
  have hjoinNew : ptsTo addr1 .full (leBytes32 new1 ++ leBytes32 new2) =
      (ptsToU32 addr1 .full new1 ∗ ptsToU32 (addr1 + 4#64) .full new2) := by
    have hlen : (leBytes32 new1).length = 4 := by simp [leBytes32]
    simpa [ptsToU32, hlen] using ptsTo_append (addr := addr1) (dq := .full)
      (bs1 := leBytes32 new1) (bs2 := leBytes32 new2) (by simp [leBytes32])
  refine wpOps_step ⟨R, Or.inr ⟨leBytes32 old1 ++ leBytes32 old2, by simp [leBytes32], ?_⟩, ?_⟩
  · rw [haddr1, hjoinOld]
    exact Entails.trans hent (Entails.of_eq (sepConj_assoc _ _ _).symm)
  · have henc : encodeStoreVal .X64 (envGet env valIdx) = leBytes32 new1 ++ leBytes32 new2 := by
      dsimp only [encodeStoreVal]
      rw [leBytes64_eq_leBytes32_append, hv1, hv2]
    rw [haddr1, henc, hjoinNew]
    exact wpOps.conseq (Entails.of_eq (sepConj_assoc _ _ _)) hnext

/-- Continuation-polymorphic 128-bit pair load (`ldp x1, x2`) preserving `addr2`. -/
theorem wpOps_loadPair64_pair {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr1 addr2 : BitVec 64} {dq : Dfrac} {v1 v2 : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 8#64 = addr2)
    (hent : P ⊢ ptsToU64 addr1 dq v1 ∗ ptsToU64 addr2 dq v2 ∗ R)
    (hnext : wpOps callees allocaBase rest (.i64 v2 :: .i64 v1 :: env)
      (ptsToU64 addr1 dq v1 ∗ ptsToU64 addr2 dq v2 ∗ R) k) :
    wpOps callees allocaBase (.loadPair64 addrIdx :: rest) env P k := by
  subst haddr2
  refine wpOps_loadPair64_u64 (dq := dq) (v1 := v1) (v2 := v2) (R := R) (by rw [haddr1]; exact hent) ?_
  rw [haddr1]; exact hnext

/-- Continuation-polymorphic 128-bit pair store (`stp x1, x2`) preserving `addr2`. -/
theorem wpOps_storePair64_pair {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr1 addr2 old1 old2 new1 new2 : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr1 : (envGet env addrIdx).as64 = addr1)
    (haddr2 : addr1 + 8#64 = addr2)
    (hv1 : (envGet env v1Idx).as64 = new1)
    (hv2 : (envGet env v2Idx).as64 = new2)
    (hent : P ⊢ ptsToU64 addr1 .full old1 ∗ ptsToU64 addr2 .full old2 ∗ R)
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr1 .full new1 ∗ ptsToU64 addr2 .full new2 ∗ R) k) :
    wpOps callees allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env P k := by
  subst haddr2
  refine wpOps_storePair64_u64 (old1 := old1) (old2 := old2) (R := R) (by rw [haddr1]; exact hent) ?_
  rw [haddr1, hv1, hv2]; exact hnext

/-- Continuation-polymorphic 128-bit pair store over `ptsToUninit addr 16`. -/
theorem wpOps_storePair64_uninit_k_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr new1 new2 : BitVec 64} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv1 : (envGet env v1Idx).as64 = new1)
    (hv2 : (envGet env v2Idx).as64 = new2)
    (hent : P ⊢ ptsToUninit addr 16 ∗ R)
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr .full new1 ∗ ptsToU64 (addr + 8#64) .full new2 ∗ R) k) :
    wpOps callees allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env P k := by
  refine wpOps_storePair64_uninit (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr, hv1, hv2]; exact hnext

/-- Eliminate a framed `Prop`-indexed existential inside `wpOps`. -/
theorem wpOps_exists_left_prop_frame {φ : Prop} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {ops : List Op} {env : List Val}
    {f : φ → SepProp} {R : SepProp} {k : List Val → SepProp → Prop}
    (h : ∀ hp : φ, wpOps callees allocaBase ops env (f hp ∗ R) k) :
    wpOps callees allocaBase ops env ((∃ₛ hp : φ, f hp) ∗ R) k :=
  wpOps.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left f R)) (wpOps_exists_left_prop h)

/-- Eliminate a framed existential inside `IRReaches` (universe-polymorphic over `Sort _`). -/
theorem IRReaches.exists_left_frame {α : Sort _} {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {f : α → SepProp} {R : SepProp}
    (h : ∀ x : α, IRReaches fn callees allocaBase post bid args (f x ∗ R) tailPost) :
    IRReaches fn callees allocaBase post bid args ((∃ₛ x, f x) ∗ R) tailPost :=
  IRReaches.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left f R)) (IRReaches.exists_left h)

/-- Eliminate a `Prop`-indexed existential inside `IRReaches`. -/
theorem IRReaches.exists_left_prop {φ : Prop} {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {f : φ → SepProp}
    (h : ∀ hp : φ, IRReaches fn callees allocaBase post bid args (f hp) tailPost) :
    IRReaches fn callees allocaBase post bid args (∃ₛ hp : φ, f hp) tailPost := by
  refine IRReaches.conseq (P' := ⌜φ⌝ ∗ (∃ₛ hp : φ, f hp)) ?_ (IRReaches.pure_left fun hp => ?_)
  · exact Entails.trans (sepAnd_intro (sepExists_elim fun hp => pure_intro hp) (Entails.refl _))
      (Entails.of_eq (pers_and_eq_sepConj ⌜φ⌝ (∃ₛ hp : φ, f hp)))
  · refine IRReaches.conseq (P' := f hp) ?_ (h hp)
    exact sepExists_elim fun hp' => Entails.of_eq (congrArg f (Subsingleton.elim hp' hp))

/-- Eliminate a framed `Prop`-indexed existential inside `IRReaches`. -/
theorem IRReaches.exists_left_prop_frame {φ : Prop} {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {f : φ → SepProp} {R : SepProp}
    (h : ∀ hp : φ, IRReaches fn callees allocaBase post bid args (f hp ∗ R) tailPost) :
    IRReaches fn callees allocaBase post bid args ((∃ₛ hp : φ, f hp) ∗ R) tailPost :=
  IRReaches.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left f R)) (IRReaches.exists_left_prop h)

/-- Eliminate a framed basic update inside `IRReaches`. -/
theorem IRReaches.bupd_frame_r {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {bid : BlockId} {args : List Val} {P R : SepProp}
    (h : IRReaches fn callees allocaBase post bid args (P ∗ R) tailPost) :
    IRReaches fn callees allocaBase post bid args ((|==> P) ∗ R) tailPost :=
  IRReaches.bupd (AtomSep.bupd_frame_r P R) h

/-- Eliminate an existential inside `IRReachesExit` (universe-polymorphic over `Sort _`). -/
theorem IRReachesExit.exists_left_sort {α : Sort _} {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {bid : BlockId} {args : List Val} {Φ : α → SepProp}
    (h : ∀ x, IRReachesExit fn callees allocaBase post tailPost exitHook bid args (Φ x)) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args (∃ₛ x, Φ x) := by
  have hent : (∃ₛ x : α, Φ x) ⊢ ∃ₛ (p : { P : SepProp // ∃ x : α, Φ x = P }), p.val :=
    sepExists_elim fun x =>
      sepExists_intro (fun p : { P : SepProp // ∃ y : α, Φ y = P } => p.val) ⟨Φ x, x, rfl⟩
  refine IRReachesExit.conseq hent (IRReachesExit.exists_left fun p => ?_)
  obtain ⟨P, x, rfl⟩ := p
  exact h x

/-- Eliminate a framed existential inside `IRReachesExit` (universe-polymorphic over `Sort _`). -/
theorem IRReachesExit.exists_left_frame {α : Sort _} {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {bid : BlockId} {args : List Val} {f : α → SepProp} {R : SepProp}
    (h : ∀ x : α, IRReachesExit fn callees allocaBase post tailPost exitHook bid args (f x ∗ R)) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args ((∃ₛ x, f x) ∗ R) :=
  IRReachesExit.conseq (Entails.of_eq (AtomSep.sepExists_sepConj_left f R))
    (IRReachesExit.exists_left_sort h)

/-- Eliminate a framed basic update inside `IRReachesExit`. -/
theorem IRReachesExit.bupd_frame_r {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {bid : BlockId} {args : List Val} {P R : SepProp}
    (h : IRReachesExit fn callees allocaBase post tailPost exitHook bid args (P ∗ R)) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args ((|==> P) ∗ R) :=
  IRReachesExit.bupd (AtomSep.bupd_frame_r P R) h

/-- Split a `ptsToUninit base total` alloca slot inside `IRReachesExit` into
    `allocaSlotsUninit base sizes`. -/
theorem IRReachesExit.alloca_split {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {bid : BlockId} {args : List Val} {P R : SepProp} {base : BitVec 64} {total : Nat}
    {sizes : List Nat}
    (htotal : total = sizes.sum) (hbound : total ≤ 2 ^ 64)
    (hent : P ⊢ ptsToUninit base total ∗ R)
    (hnext : IRReachesExit fn callees allocaBase post tailPost exitHook bid args
      (allocaSlotsUninit base sizes ∗ R)) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args P := by
  refine IRReachesExit.conseq (Entails.trans hent ?_) hnext
  rw [ptsToUninit_split_slots base total sizes htotal hbound]
  exact Entails.rfl

/-- Reclaim a view-shifted `allocaSlotsUninit base sizes` slot group inside `IRReachesExit` back
    into `ptsToUninit base total`. -/
theorem IRReachesExit.alloca_reclaim {fn : IRFn} {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64} {post tailPost : List Val → SepProp}
    {exitHook : BlockId → List Val → SepProp → Prop}
    {bid : BlockId} {args : List Val} {P R : SepProp} {base : BitVec 64} {total : Nat}
    {sizes : List Nat}
    (htotal : total = sizes.sum) (hbound : total ≤ 2 ^ 64)
    (hent : P ⊢ |==> (allocaSlotsUninit base sizes ∗ R))
    (hnext : IRReachesExit fn callees allocaBase post tailPost exitHook bid args
      (ptsToUninit base total ∗ R)) :
    IRReachesExit fn callees allocaBase post tailPost exitHook bid args P := by
  refine IRReachesExit.bupd (Entails.trans hent (bupd_mono ?_)) hnext
  exact sepConj_mono_left R (ptsToUninit_reclaim_slots base total sizes htotal hbound)

/-- Truncating a zero-extended 64-bit vector back to 64 bits recovers the original word. -/
theorem truncate64_zeroExtend128 (x : BitVec 64) : (x.zeroExtend 128).truncate 64 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate, BitVec.zeroExtend]

/-- Unsigned 8-bit load zero-extended to 64 bits over `ptsToU8`. -/
theorem wpOps_load8_u64_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsToU8 addr dq b ∗ R)
    (hnext : wpOps callees allocaBase rest (.i64 (b.zeroExtend 64) :: env)
      (ptsToU8 addr dq b ∗ R) k) :
    wpOps callees allocaBase (.load .B8 false true addrIdx :: rest) env P k := by
  refine wpOps_step ⟨dq, [b], R, rfl, by rw [haddr]; exact hent, ?_⟩
  rw [haddr]; exact hnext

/-- Unsigned 8-bit load zero-extended to 32 bits over `ptsTo addr dq [b]`. -/
theorem wpOps_load8_u32_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsTo addr dq [b] ∗ R)
    (hnext : wpOps callees allocaBase rest (.i32 (b.zeroExtend 32) :: env)
      (ptsTo addr dq [b] ∗ R) k) :
    wpOps callees allocaBase (.load .B8 false false addrIdx :: rest) env P k := by
  refine wpOps_load8_u32 (dq := dq) (b := b) (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr]; exact hnext

/-- Unsigned 8-bit load zero-extended to 64 bits over `ptsTo addr dq [b]`. -/
theorem wpOps_load8_u64_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsTo addr dq [b] ∗ R)
    (hnext : wpOps callees allocaBase rest (.i64 (b.zeroExtend 64) :: env)
      (ptsTo addr dq [b] ∗ R) k) :
    wpOps callees allocaBase (.load .B8 false true addrIdx :: rest) env P k := by
  refine wpOps_step ⟨dq, [b], R, rfl, by rw [haddr]; exact hent, ?_⟩
  rw [haddr]; exact hnext

/-- Signed 8-bit load sign-extended to 32 bits over `ptsTo addr dq [b]`. -/
theorem wpOps_load8_s32_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsTo addr dq [b] ∗ R)
    (hnext : wpOps callees allocaBase rest (.i32 (b.signExtend 32) :: env)
      (ptsTo addr dq [b] ∗ R) k) :
    wpOps callees allocaBase (.load .B8 true false addrIdx :: rest) env P k := by
  refine wpOps_load8_s32 (dq := dq) (b := b) (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr]; exact hnext

/-- Signed 8-bit load sign-extended to 64 bits over `ptsTo addr dq [b]`. -/
theorem wpOps_load8_s64_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {b : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hent : P ⊢ ptsTo addr dq [b] ∗ R)
    (hnext : wpOps callees allocaBase rest (.i64 (b.signExtend 64) :: env)
      (ptsTo addr dq [b] ∗ R) k) :
    wpOps callees allocaBase (.load .B8 true true addrIdx :: rest) env P k := by
  refine wpOps_load8_s64 (dq := dq) (b := b) (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr]; exact hnext

/-- 8-bit store over an initialized singleton `ptsTo addr .full [oldB]` cell. -/
theorem wpOps_store8_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx valIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {oldB newB : BitVec 8} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hval : (envGet env valIdx).as32.truncate 8 = newB)
    (hent : P ⊢ ptsTo addr .full [oldB] ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsTo addr .full [newB] ∗ R) k) :
    wpOps callees allocaBase (.store .B8 addrIdx valIdx :: rest) env P k := by
  refine wpOps_store8 (oldB := oldB) (R := R) (by rw [haddr]; exact hent) ?_
  rw [haddr, hval]; exact hnext

/-- Rewrite helper for `ir_call` pre-framing (`pre1 = pre2`). -/
theorem ir_bupd_pre_rw {P pre1 pre2 R : SepProp}
    (hEq : pre1 = pre2) (h : P ⊢ |==> (pre2 ∗ R)) :
    P ⊢ |==> (pre1 ∗ R) :=
  hEq ▸ h

/-- Plain entailment rewrite helper for `ir_call` (`pre1 = pre2`). -/
theorem ir_ent_pre_rw {P pre1 pre2 R : SepProp}
    (hEq : pre1 = pre2) (h : P ⊢ pre2 ∗ R) :
    P ⊢ pre1 ∗ R :=
  hEq ▸ h

/-- Rewrite helper for `ir_call` alloca tail-call pre-framing (`pre1 = pre2`). -/
theorem ir_bupd_pre_alloca_rw {P pre1 pre2 A R : SepProp}
    (hEq : pre1 = pre2) (h : P ⊢ |==> (pre2 ∗ A ∗ R)) :
    P ⊢ |==> (pre1 ∗ A ∗ R) :=
  hEq ▸ h

/-- Plain entailment rewrite helper for `ir_call` alloca tail-call pre-framing (`pre1 = pre2`). -/
theorem ir_ent_pre_alloca_rw {P pre1 pre2 A R : SepProp}
    (hEq : pre1 = pre2) (h : P ⊢ pre2 ∗ A ∗ R) :
    P ⊢ pre1 ∗ A ∗ R :=
  hEq ▸ h

/-- Rewrite helper for `ir_call` alloca tail-call pre-framing rewriting both `pre` and `A`. -/
theorem ir_bupd_pre_alloca_rw2 {P pre1 pre2 A1 A2 R : SepProp}
    (hPre : pre1 = pre2) (hA : A1 = A2) (h : P ⊢ |==> (pre2 ∗ A2 ∗ R)) :
    P ⊢ |==> (pre1 ∗ A1 ∗ R) :=
  hPre ▸ hA ▸ h

/-- Plain entailment rewrite helper for `ir_call` alloca tail-call rewriting both `pre` and `A`. -/
theorem ir_ent_pre_alloca_rw2 {P pre1 pre2 A1 A2 R : SepProp}
    (hPre : pre1 = pre2) (hA : A1 = A2) (h : P ⊢ pre2 ∗ A2 ∗ R) :
    P ⊢ pre1 ∗ A1 ∗ R :=
  hPre ▸ hA ▸ h

/-- Step an empty op list ending in `Term.unreachable` from `False`. -/
theorem wpOps_nil_unreachable_intro {callees : CalleeEnv}
    {allocaBase allocaBaseTerm : AllocaId → BitVec 64}
    {env : List Val} {P : SepProp}
    {onJ : BlockId → List Val → SepProp → Prop} {onR : List Val → SepProp → Prop}
    {allocas : List Nat} {onTR : List Val → SepProp → Prop}
    (h : False) :
    wpOps callees allocaBase [] env P
      (fun e Q => wpTerm callees onJ onR .unreachable e Q allocas allocaBaseTerm onTR) :=
  False.elim h

/-- Generic scalar load over an exact-width `ptsTo addr dq bs` cell. -/
theorem wpOps_load_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {w : MemWidth} {signed out64 : Bool} {addrIdx : Nat} {rest : List Op}
    {env : List Val} {P R : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {v : Val} {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hlen : bs.length = w.bytes)
    (hv : decodeLoadVal w signed out64 bs = v)
    (hent : P ⊢ ptsTo addr dq bs ∗ R)
    (hnext : wpOps callees allocaBase rest (v :: env) (ptsTo addr dq bs ∗ R) k) :
    wpOps callees allocaBase (.load w signed out64 addrIdx :: rest) env P k := by
  refine wpOps_step ⟨dq, bs, R, hlen, by rw [haddr]; exact hent, ?_⟩
  rw [haddr, hv]; exact hnext

/-- Generic scalar store over an exact-width `ptsTo addr .full oldBs` cell. -/
theorem wpOps_store_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {w : MemWidth} {addrIdx valIdx : Nat} {rest : List Op}
    {env : List Val} {P R : SepProp} {addr : BitVec 64} {oldBs newBs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hlen : oldBs.length = w.bytes)
    (hval : encodeStoreVal w (envGet env valIdx) = newBs)
    (hent : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsTo addr .full newBs ∗ R) k) :
    wpOps callees allocaBase (.store w addrIdx valIdx :: rest) env P k := by
  refine wpOps_step ⟨R, Or.inr ⟨oldBs, hlen, by rw [haddr]; exact hent⟩, ?_⟩
  rw [haddr, hval]; exact hnext

/-- 128-bit pair load (`ldp x1, x2`) over a single 16-byte `ptsTo addr dq bs` cell. -/
theorem wpOps_loadPair64_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hlen : bs.length = 16)
    (hent : P ⊢ ptsTo addr dq bs ∗ R)
    (hnext : wpOps callees allocaBase rest
      (.i64 (Arm64.word64OfBytesLE bs 8) :: .i64 (Arm64.word64OfBytesLE bs 0) :: env)
      (ptsTo addr dq bs ∗ R) k) :
    wpOps callees allocaBase (.loadPair64 addrIdx :: rest) env P k := by
  have h1 : (bs.take 8).length = 8 := by simp [hlen]
  have h2 : (bs.drop 8).length = 8 := by simp [hlen]
  have hsplit : ptsTo addr dq bs = (ptsTo addr dq (bs.take 8) ∗ ptsTo (addr + 8#64) dq (bs.drop 8)) := by
    have h := ptsTo_append (addr := addr) (dq := dq) (bs1 := bs.take 8) (bs2 := bs.drop 8) (by omega)
    simpa [List.take_append_drop, h1] using h
  have hw0 : Arm64.word64OfBytesLE (bs.take 8) 0 = Arm64.word64OfBytesLE bs 0 := by
    have hg : ∀ k < 8, (bs.take 8).getD k 0#8 = bs.getD k 0#8 := fun k hk => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
    unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
    simp only [Nat.zero_add, hg 0 (by omega), hg 1 (by omega), hg 2 (by omega), hg 3 (by omega),
      hg 4 (by omega), hg 5 (by omega), hg 6 (by omega), hg 7 (by omega)]
  have hw8 : Arm64.word64OfBytesLE (bs.drop 8) 0 = Arm64.word64OfBytesLE bs 8 := by
    have hg : ∀ k, (bs.drop 8).getD k 0#8 = bs.getD (8 + k) 0#8 := fun k => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
    simp only [Nat.zero_add, hg]
  refine wpOps_step ⟨dq, bs.take 8, bs.drop 8, R, h1, h2, ?_, ?_⟩
  · rw [haddr]
    exact hent.trans (Entails.of_eq (by rw [hsplit, sepConj_assoc]))
  · rw [haddr, hw0, hw8]
    exact wpOps.conseq (Entails.of_eq (by rw [← sepConj_assoc, ← hsplit])) hnext

/-- 128-bit pair store (`stp x1, x2`) over a single 16-byte `ptsTo addr .full oldBs` cell. -/
theorem wpOps_storePair64_ptsTo_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {oldBs : List (BitVec 8)} {new1 new2 : BitVec 64}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv1 : (envGet env v1Idx).as64 = new1)
    (hv2 : (envGet env v2Idx).as64 = new2)
    (hlen : oldBs.length = 16)
    (hent : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hnext : wpOps callees allocaBase rest env
      (ptsToU64 addr .full new1 ∗ ptsToU64 (addr + 8#64) .full new2 ∗ R) k) :
    wpOps callees allocaBase (.storePair64 addrIdx v1Idx v2Idx :: rest) env P k := by
  have hbupd : P ⊢ |==> (ptsToUninit addr 16 ∗ R) :=
    hent.trans ((sepConj_mono_left R (ptsTo_to_uninit_len hlen)).trans (bupd_frame_r _ _))
  exact wpOps_bupd hbupd (wpOps_storePair64_uninit_k_at haddr hv1 hv2 Entails.rfl hnext)

/-- 256-bit pair Q-register store copying a 32-byte `loadPairQ` result into a 32-byte `ptsTo`
    cell, delivering `ptsTo addr .full bs` directly. -/
theorem wpOps_storePairQ_32_copy_at {callees : CalleeEnv} {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {oldBs srcBs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv1 : (envGet env v1Idx).as128 = Arm64.word128OfBytesLE (srcBs.take 16) 0)
    (hv2 : (envGet env v2Idx).as128 = Arm64.word128OfBytesLE (srcBs.drop 16) 0)
    (hlenOld : oldBs.length = 32)
    (hlenSrc : srcBs.length = 32)
    (hent : P ⊢ ptsTo addr .full oldBs ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsTo addr .full srcBs ∗ R) k) :
    wpOps callees allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k := by
  refine wpOps_storePairQ_32_merged_at haddr hv1 hv2 hlenOld hent ?_
  rw [leBytes128_word128OfBytesLE_pair srcBs hlenSrc]
  exact hnext

/-- 256-bit pair Q-register store copying a 32-byte `loadPairQ` result into `ptsToUninit addr 32`,
    delivering `ptsTo addr .full srcBs` directly. -/
theorem wpOps_storePairQ_uninit_32_copy_at {callees : CalleeEnv}
    {allocaBase : AllocaId → BitVec 64}
    {addrIdx v1Idx v2Idx : Nat} {rest : List Op} {env : List Val} {P R : SepProp}
    {addr : BitVec 64} {srcBs : List (BitVec 8)}
    {k : List Val → SepProp → Prop}
    (haddr : (envGet env addrIdx).as64 = addr)
    (hv1 : (envGet env v1Idx).as128 = Arm64.word128OfBytesLE (srcBs.take 16) 0)
    (hv2 : (envGet env v2Idx).as128 = Arm64.word128OfBytesLE (srcBs.drop 16) 0)
    (hlenSrc : srcBs.length = 32)
    (hent : P ⊢ ptsToUninit addr 32 ∗ R)
    (hnext : wpOps callees allocaBase rest env (ptsTo addr .full srcBs ∗ R) k) :
    wpOps callees allocaBase (.storePairQ addrIdx v1Idx v2Idx :: rest) env P k := by
  refine wpOps_storePairQ_uninit_32_merged_at haddr hv1 hv2 hent ?_
  rw [leBytes128_word128OfBytesLE_pair srcBs hlenSrc]
  exact hnext

private theorem tac_ptsTo_len_le_va (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜bs.length ≤ USER_VA_LIMIT⌝ := by
  by_cases h : bs = []
  · subst h; exact pure_intro (by simp [USER_VA_LIMIT])
  · exact (ptsTo_va_bound h).trans (pure_elim fun hva => pure_intro (by omega))

private theorem tac_ptsToUninit_len_le_va (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ ⌜len ≤ USER_VA_LIMIT⌝ := by
  by_cases h : 0 < len
  · exact (ptsToUninit_va_bound h).trans (pure_elim fun hva => pure_intro (by omega))
  · exact pure_intro (by omega)

private theorem tac_sepConj_pure_pure_elim {φ₁ φ₂ : Prop} {P₁ P₂ Q : SepProp}
    (h₁ : P₁ ⊢ ⌜φ₁⌝) (h₂ : P₂ ⊢ ⌜φ₂⌝) (hk : φ₁ → φ₂ → (P₁ ∗ P₂ ⊢ Q)) :
    P₁ ∗ P₂ ⊢ Q := by
  refine Entails.trans (sepConj_mono (assert_pure_left h₁) (assert_pure_left h₂)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  rw [pure_sepConj_left_iff]; intro hp1
  refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
  rw [pure_sepConj_left_iff]; intro hp2
  exact (Entails.of_eq (sepConj_comm _ _)).trans (hk hp1 hp2)

/-- Merge two contiguous `ptsTo` atoms without an external `bs1.length + bs2.length ≤ 2 ^ 64` proof. -/
theorem ptsTo_merge_at {addr addr2 : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    {len1 : Nat}
    (hlen1 : bs1.length = len1)
    (haddr : addr + BitVec.ofNat 64 len1 = addr2) :
    (ptsTo addr dq bs1 ∗ ptsTo addr2 dq bs2) ⊢ ptsTo addr dq (bs1 ++ bs2) := by
  subst hlen1; subst haddr
  refine tac_sepConj_pure_pure_elim (tac_ptsTo_len_le_va addr dq bs1)
    (tac_ptsTo_len_le_va (addr + BitVec.ofNat 64 bs1.length) dq bs2) fun h1 h2 => ?_
  have h264 : bs1.length + bs2.length ≤ 2 ^ 64 := by
    simp only [USER_VA_LIMIT] at h1 h2; omega
  exact Entails.of_eq (ptsTo_append h264).symm

/-- Merge two contiguous `ptsToUninit` atoms without an external `k ≤ 2 ^ 64` proof. -/
theorem ptsToUninit_merge_at {addr addr2 : BitVec 64} {m n k : Nat}
    (hk : m + n = k) (haddr : addr + BitVec.ofNat 64 m = addr2) :
    (ptsToUninit addr m ∗ ptsToUninit addr2 n) ⊢ ptsToUninit addr k := by
  subst hk; subst haddr
  refine tac_sepConj_pure_pure_elim (tac_ptsToUninit_len_le_va addr m)
    (tac_ptsToUninit_len_le_va (addr + BitVec.ofNat 64 m) n) fun h1 h2 => ?_
  have h264 : m + n ≤ 2 ^ 64 := by
    simp only [USER_VA_LIMIT] at h1 h2; omega
  exact Entails.of_eq (ptsToUninit_add h264).symm

/-- Re-merge a prefix-carved `ptsTo` back into `ptsTo base dq bs`. -/
theorem ptsTo_remerge_prefix_at {base addrEnd : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {w : Nat}
    (hend : base + BitVec.ofNat 64 w = addrEnd)
    (hbnd : w ≤ bs.length) :
    (ptsTo base dq (bs.take w) ∗ ptsTo addrEnd dq (bs.drop w)) ⊢ ptsTo base dq bs := by
  have hlen : (bs.take w).length = w := by simp; omega
  refine (ptsTo_merge_at hlen hend).trans ?_
  rw [List.take_append_drop]
  exact Entails.rfl

/-- Re-merge a suffix-carved `ptsTo` back into `ptsTo base dq bs`. -/
theorem ptsTo_remerge_suffix_at {base addrMid : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat}
    (hmid : base + BitVec.ofNat 64 off = addrMid)
    (hbnd : off ≤ bs.length) :
    (ptsTo base dq (bs.take off) ∗ ptsTo addrMid dq (bs.drop off)) ⊢ ptsTo base dq bs :=
  ptsTo_remerge_prefix_at hmid hbnd

/-- Re-merge a 3-way carved `ptsTo` back into `ptsTo base dq bs`. -/
theorem ptsTo_remerge_at {base addrMid addrEnd : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off w : Nat}
    (hmid : base + BitVec.ofNat 64 off = addrMid)
    (hend : base + BitVec.ofNat 64 (off + w) = addrEnd)
    (hbnd : off + w ≤ bs.length) :
    (ptsTo base dq (bs.take off) ∗
      ptsTo addrMid dq ((bs.drop off).take w) ∗
      ptsTo addrEnd dq (bs.drop (off + w))) ⊢ ptsTo base dq bs := by
  have hlen1 : (bs.take off).length = off := by simp; omega
  have hlen12 : (bs.take off ++ (bs.drop off).take w).length = off + w := by simp; omega
  have h12 : (ptsTo base dq (bs.take off) ∗ ptsTo addrMid dq ((bs.drop off).take w)) ⊢
      ptsTo base dq (bs.take off ++ (bs.drop off).take w) :=
    ptsTo_merge_at hlen1 hmid
  refine (Entails.of_eq (sepConj_assoc _ _ _).symm).trans ?_
  refine (sepConj_mono_left _ h12).trans ?_
  refine (ptsTo_merge_at hlen12 hend).trans ?_
  have hsplit : bs = bs.take off ++ (bs.drop off).take w ++ bs.drop (off + w) :=
    AtomSep.Pure.split_slice_three hbnd
  rw [← hsplit]
  exact Entails.rfl

/-- Combine adjacent `bs.take k1` and `(bs.drop k1).take k2` into `bs.take (k1 + k2)`. -/
theorem list_take_append_drop_take {α : Type _} (bs : List α) (k1 k2 : Nat) :
    bs.take k1 ++ (bs.drop k1).take k2 = bs.take (k1 + k2) := by
  have h := List.take_append_drop k1 (bs.take (k1 + k2))
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right k1 k2), List.drop_take] at h
  simpa [Nat.add_sub_cancel_left] using h

end VDec.IR

end

public meta section

namespace VDec.IR

open Lean Meta Elab Tactic

private def bv128Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)
private def bv64Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private def bv32Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 32)
private def bv16Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 16)
private def bv8Ty : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private def valTy : Expr := mkConst ``VDec.IR.Val
private def sepPropTy : Expr := mkConst ``AtomSep.SepProp

private def mkBv64OfNat (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)

private def mkBv64Lit (n : Nat) : Expr :=
  mkApp3 (mkConst ``OfNat.ofNat [Level.zero]) bv64Ty (mkNatLit n)
    (mkApp2 (mkConst ``BitVec.instOfNat) (mkNatLit 64) (mkNatLit n))

private def mkSepConj (a b : Expr) : Expr :=
  mkApp2 (mkConst ``AtomSep.sepConj) a b

private def mkEqRefl (ty e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) ty e

private def mkEqTrans (ty a b c hab hbc : Expr) : Expr :=
  mkApp6 (mkConst ``Eq.trans [Level.one]) ty a b c hab hbc

private def mkEqSymm (ty a b hab : Expr) : Expr :=
  mkApp4 (mkConst ``Eq.symm [Level.one]) ty a b hab

private partial def getNatLit? (e : Expr) : Option Nat :=
  match e.cleanupAnnotations with
  | .lit (.natVal n) => some n
  | e =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``Nat.succ 1 then
      (getNatLit? e.appArg!).map (· + 1)
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      getNatLit? (e.getArg! 1)
    else none

/-- Replace literal `BitVec.ofNat 64 k` with canonical `OfNat.ofNat k` (`k#64`, defeq). -/
private def normBv64LitsToLit (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``BitVec.ofNat 2 then
      if getNatLit? (sub.getArg! 0) == some 64 then
        (getNatLit? (sub.getArg! 1)).map mkBv64Lit
      else none
    else none

/-- Replace literal `k#64` (`OfNat.ofNat (BitVec 64) k ...`) with `BitVec.ofNat 64 k` (defeq). -/
private def normBv64LitsToOfNat (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``OfNat.ofNat 3 then
      let ty := (sub.getArg! 0).cleanupAnnotations
      if ty.isAppOfArity ``BitVec 1 && getNatLit? (ty.getArg! 0) == some 64 then
        (getNatLit? (sub.getArg! 1)).map mkBv64OfNat
      else none
    else none

/-- Replace non-negative literal `BitVec.ofInt 64 k` (`OfNat.ofNat k` / `Int.ofNat k`) with
    `BitVec.ofNat 64 k` (definitionally equal by `rfl`; needed because `Meta.simp`'s `DiscrTree`
    indexes numeral literals separately from `OfNat.ofNat n`). -/
private def normBitVecOfInt (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``BitVec.ofInt 2 then
      if getNatLit? (sub.getArg! 0) == some 64 then
        let arg := (sub.getArg! 1).cleanupAnnotations
        if arg.isAppOfArity ``Int.ofNat 1 then
          (getNatLit? arg.appArg!).map mkBv64OfNat
        else if arg.isAppOfArity ``OfNat.ofNat 3 then
          (getNatLit? (arg.getArg! 1)).map mkBv64OfNat
        else none
      else none
    else none

private partial def getIntLitU64? (i : Expr) : Option UInt64 :=
  let i := i.cleanupAnnotations
  if i.isAppOfArity ``Int.ofNat 1 then
    (getNatLit? i.appArg!).map UInt64.ofNat
  else if i.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (i.getArg! 1)).map UInt64.ofNat
  else if i.isAppOfArity ``Int.negSucc 1 then
    (getNatLit? i.appArg!).map fun n => (0 : UInt64) - UInt64.ofNat (n + 1)
  else if i.isAppOfArity ``Neg.neg 3 then
    (getIntLitU64? (i.getArg! 2)).map fun k => (0 : UInt64) - k
  else none

private def getBv64Lit? (e : Expr) : Option UInt64 :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``BitVec.ofNat 2 then
    (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``OfNat.ofNat 3 then
    (getNatLit? (e.getArg! 1)).map UInt64.ofNat
  else if e.isAppOfArity ``BitVec.ofInt 2 then
    getIntLitU64? (e.getArg! 1)
  else none

private def asBv64Add? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HAdd.hAdd 6 then
    some (e.getArg! 4, e.getArg! 5)
  else none

private def asBv64Sub? (e : Expr) : Option (Expr × Expr) :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``HSub.hSub 6 then
    some (e.getArg! 4, e.getArg! 5)
  else none

private partial def leftmostBv64Base (e : Expr) : Expr :=
  let e := e.cleanupAnnotations
  if let some (lhs, rhs) := asBv64Add? e then
    if (getBv64Lit? lhs).isSome then leftmostBv64Base rhs
    else leftmostBv64Base lhs
  else if let some (lhs, _) := asBv64Sub? e then
    leftmostBv64Base lhs
  else
    e

private def fvarLetVal? (fid : FVarId) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  let some decl := lctx.find? fid | return none
  return decl.value?

/-- Canonicalize `e : BitVec 64` into `(root, off, isConstOnly, prf : e = root + BitVec.ofNat 64 off)`. -/
private partial def canonBv64 (e : Expr) (fuel : Nat := 16) : MetaM (Expr × UInt64 × Bool × Expr) := do
  let e := e.cleanupAnnotations
  if fuel == 0 then
    return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some (lhs, rhs) := asBv64Add? e then
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kSum := k0 + k
      let kSumLit := mkNatLit kSum.toNat
      let hsum := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kSum.toNat)
      let prf := mkApp7 (mkConst ``AtomSep.bv64_canon_add)
        lhs root (mkNatLit k0.toNat) rhs kSumLit h1 hsum
      return (root, kSum, isC, prf)
    else if let some k := getBv64Lit? lhs then
      let (root, k0, isC, h1) ← canonBv64 rhs (fuel - 1)
      let kSum := k + k0
      let kSumLit := mkNatLit kSum.toNat
      let hsum := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kSum.toNat)
      let prf := mkApp7 (mkConst ``VDec.IR.bv64_canon_add_left)
        rhs root (mkNatLit k0.toNat) lhs kSumLit h1 hsum
      return (root, kSum, isC, prf)
    else
      return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some (lhs, rhs) := asBv64Sub? e then
    if let some k := getBv64Lit? rhs then
      let (root, k0, isC, h1) ← canonBv64 lhs (fuel - 1)
      let kDiff := k0 - k
      let kDiffLit := mkNatLit kDiff.toNat
      let hdiff := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat kDiff.toNat)
      let prf := mkApp7 (mkConst ``AtomSep.bv64_canon_sub)
        lhs root (mkNatLit k0.toNat) rhs kDiffLit h1 hdiff
      return (root, kDiff, isC, prf)
    else
      return (e, 0, false, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)
  if let some fid := e.fvarId? then
    if let some val ← fvarLetVal? fid then
      let (root, k0, isC, hVal) ← canonBv64 val (fuel - 1)
      if k0 != 0 || !isC then
        return (root, k0, isC, hVal)
  return (e, 0, true, mkApp (mkConst ``AtomSep.bv64_canon_zero) e)

private partial def collectSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let acc := collectSepAtoms (e.getArg! 0) acc
    collectSepAtoms (e.getArg! 1) acc
  else if e.isConstOf ``AtomSep.emp then
    acc
  else
    acc.push e

private partial def getEnvElemM? (env : Expr) (idx : Nat) (unfoldEnv : Bool := true) :
    MetaM (Option Expr) := do
  let env := env.cleanupAnnotations
  let env ←
    if env.isAppOfArity ``List.cons 3 then pure env
    else if unfoldEnv then whnf env
    else pure env
  let env := env.cleanupAnnotations
  if env.isAppOfArity ``List.cons 3 then
    if idx == 0 then return some (env.getArg! 1)
    else getEnvElemM? (env.getArg! 2) (idx - 1) unfoldEnv
  else
    return none

private partial def getNatListM? (e : Expr) : MetaM (Option (List Nat)) := do
  let e := e.cleanupAnnotations
  let e ← if e.isAppOfArity ``List.nil 1 || e.isAppOfArity ``List.cons 3 then pure e else whnf e
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then
    return some []
  else if e.isAppOfArity ``List.cons 3 then
    let head := e.getArg! 1
    let n? := match getNatLit? head with
      | some n => some n
      | none => none
    let n? ← match n? with
      | some n => pure (some n)
      | none => pure (getNatLit? (← whnf head))
    match n?, (← getNatListM? (e.getArg! 2)) with
    | some n, some rest => return some (n :: rest)
    | _, _ => return none
  else
    return none

private def mkValListExpr (vals : List Expr) : Expr :=
  vals.foldr (fun v acc => mkApp3 (mkConst ``List.cons [Level.zero]) valTy v acc)
    (mkApp (mkConst ``List.nil [Level.zero]) valTy)

private structure CachedSimpThms where
  mainModule : Name := .anonymous
  numModules : Nat := 0
  numImported : Nat := 0
  presentCount : Nat := 0
  auxDeps : Array Name := #[]
  thms? : Option SimpTheorems := none
  deriving Nonempty

private def irDsimpCfg : Simp.Config := {
  dsimp := true, beta := true, iota := true, proj := true,
  zeta := false, zetaDelta := false, decide := false
}

private def irAbiSimpCfg : Simp.Config := {
  dsimp := true, beta := true, iota := true, proj := true,
  zeta := true, zetaDelta := false, decide := false
}

/-- Return a cached `SimpTheorems` table built from `unfolds` and `lemmas`, invalidated whenever
    the module, imported environment, present-declaration count (`checkContains`), or any
    non-imported declarations / equational / auxiliary `_simp_*` lemmas disappear from the current
    environment (safe across async branches and `saveState` rollback). -/
private def getOrBuildCachedSimpThms (ref : IO.Ref CachedSimpThms)
    (unfolds : Array Name) (lemmas : Array Name)
    (checkContains : Bool := false) : MetaM SimpTheorems := do
  let env0 ← getEnv
  let mainMod := env0.header.mainModule
  let numMods := env0.header.moduleNames.size
  let numImp := env0.constants.map₁.size
  let presentCount : Nat :=
    if checkContains then
      let uCnt := unfolds.foldl (fun acc nm => if env0.contains nm then acc + 1 else acc) 0
      lemmas.foldl (fun acc nm => if env0.contains nm then acc + 1 else acc) uCnt
    else 0
  let cur ← ref.get
  if cur.mainModule == mainMod && cur.numModules == numMods && cur.numImported == numImp &&
     cur.presentCount == presentCount && cur.auxDeps.all (fun nm => env0.contains nm) then
    if let some thms := cur.thms? then
      return thms
  let mut thms : SimpTheorems := {}
  let mut auxDeps : Array Name := #[]
  for decl in unfolds do
    if !checkContains || env0.contains decl then
      if !env0.constants.map₁.contains decl && !auxDeps.contains decl then
        auxDeps := auxDeps.push decl
      let entries ← Lean.Meta.mkSimpEntryOfDeclToUnfold decl
      for entry in entries do
        match entry with
        | .thm st =>
          for c in st.proof.getUsedConstants do
            if !env0.constants.map₁.contains c && !auxDeps.contains c then
              auxDeps := auxDeps.push c
        | .toUnfold nm =>
          if !env0.constants.map₁.contains nm && !auxDeps.contains nm then
            auxDeps := auxDeps.push nm
        | .toUnfoldThms nm eqns =>
          if !env0.constants.map₁.contains nm && !auxDeps.contains nm then
            auxDeps := auxDeps.push nm
          for eqn in eqns do
            if !env0.constants.map₁.contains eqn && !auxDeps.contains eqn then
              auxDeps := auxDeps.push eqn
        thms := thms.addSimpEntry entry
  for lem in lemmas do
    if !checkContains || env0.contains lem then
      if !env0.constants.map₁.contains lem && !auxDeps.contains lem then
        auxDeps := auxDeps.push lem
      let entries ← Lean.Meta.mkSimpTheoremFromConst lem (post := true) (inv := false)
        (prio := eval_prio default)
      for st in entries do
        for c in st.proof.getUsedConstants do
          if !env0.constants.map₁.contains c && !auxDeps.contains c then
            auxDeps := auxDeps.push c
        thms := thms.addSimpTheorem st
  let env1 ← getEnv
  for (nm, _) in env1.constants.map₂ do
    if !env0.contains nm && !auxDeps.contains nm then
      auxDeps := auxDeps.push nm
  ref.set {
    mainModule := mainMod
    numModules := numMods
    numImported := numImp
    presentCount := presentCount
    auxDeps := auxDeps
    thms? := some thms
  }
  return thms

private def mkIrSimpCtxFromThms (thms : SimpTheorems) (cfg : Simp.Config := irDsimpCfg) :
    MetaM Simp.Context := do
  Simp.mkContext cfg (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)

private initialize pureSimpThmsNoCondCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize pureSimpThmsWithCondCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize valProjSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize wpBlockSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize storeValSimpThmsNoCollapseCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize storeValSimpThmsCollapseCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize storeDValSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize storeVecNBytesSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize decodeLoadValSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize encodeStoreValSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize irAbiBaseSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize irHasCallBaseSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}
private initialize allocasUninitSimpThmsCache : IO.Ref CachedSimpThms ← IO.mkRef {}

private def pureSimpUnfoldsBase : Array Name := #[
  ``VDec.IR.evalPureOp, ``VDec.IR.envGet, ``VDec.IR.envGetList,
  ``VDec.IR.Val.as64, ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
  ``List.reverse, ``List.reverseAux, ``List.append
]

private def pureSimpUnfoldsWithCond : Array Name :=
  pureSimpUnfoldsBase.push ``VDec.IR.evalCond

private def pureSimpLemmas : Array Name := #[
  ``VDec.IR.bitVec_ofInt_zero, ``VDec.IR.bitVec_ofInt_ofNat_lit,
  ``VDec.IR.bitVec_ofInt_ofNat, ``BitVec.add_zero, ``BitVec.sub_zero,
  ``BitVec.zero_or, ``BitVec.or_zero, ``VDec.IR.packPair32_lo, ``VDec.IR.packPair32_hi,
  ``VDec.IR.evalBitfield_w64_sbfm_sxtw,
  ``VDec.IR.truncate64_zeroExtend128, ``VDec.IR.truncate64_fmovHiD, ``VDec.IR.truncate32_fmovHiD,
  ``VDec.IR.mod64_1, ``VDec.IR.mod64_2, ``VDec.IR.mod64_3, ``VDec.IR.mod64_4,
  ``VDec.IR.mod64_8, ``VDec.IR.mod64_16, ``VDec.IR.mod64_24, ``VDec.IR.mod64_32,
  ``VDec.IR.mod64_48, ``VDec.IR.mod64_56, ``VDec.IR.mod64_57,
  ``VDec.IR.mod32_1, ``VDec.IR.mod32_2, ``VDec.IR.mod32_5, ``VDec.IR.mod32_7,
  ``VDec.IR.mod32_8, ``VDec.IR.mod32_16, ``VDec.IR.mod32_24
]

private def mkPureSimpCtx (includeCond : Bool := false) : MetaM Simp.Context := do
  let thms ← if includeCond then
      getOrBuildCachedSimpThms pureSimpThmsWithCondCache pureSimpUnfoldsWithCond pureSimpLemmas
    else
      getOrBuildCachedSimpThms pureSimpThmsNoCondCache pureSimpUnfoldsBase pureSimpLemmas
  mkIrSimpCtxFromThms thms

private def mkValProjSimpCtx : MetaM Simp.Context := do
  let thms ← getOrBuildCachedSimpThms valProjSimpThmsCache
    #[``VDec.IR.envGet, ``VDec.IR.envGetList, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32,
      ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.getD, ``Option.getD,
      ``List.reverse, ``List.reverseAux, ``List.append]
    #[``List.getD_cons_zero, ``List.getD_cons_succ, ``List.getD_nil,
      ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``List.getElem?_nil,
      ``Option.getD_some, ``Option.getD_none]
  mkIrSimpCtxFromThms thms

private def reduceValProj (e : Expr) : MetaM Expr := do
  let ctx ← mkValProjSimpCtx
  let (e', _) ← Meta.dsimp e ctx
  return e'

private def mkBv64AddConst (a : Expr) (k : Nat) : MetaM Expr := do
  mkAppM ``HAdd.hAdd #[a, mkBv64OfNat k]

/-- Fast equality proof between two `BitVec 64` expressions using syntactic equality,
    reducible defeq, or `canonBv64` (`base + constOff` normalization across `k#64` / `OfNat`). -/
private def fastBv64Eq? (a b : Expr) : MetaM (Option Expr) := do
  let a := a.cleanupAnnotations
  let b := b.cleanupAnnotations
  if a == b then
    return some (mkEqRefl bv64Ty a)
  if ← withReducible (isDefEq a b) then
    return some (mkEqRefl bv64Ty a)
  let (rA, oA, _, hA) ← canonBv64 a
  let (rB, oB, _, hB) ← canonBv64 b
  if oA == oB then
    if ← withReducible (isDefEq rA rB) then
      let hr := mkEqRefl bv64Ty rA
      return some (mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
        a b rA rB (mkNatLit oA.toNat) hA hB hr)
  return none

/-- Fast address matcher (Tiers 1–3: reducible defeq, `canonBv64`, local context equality).
    Returns `some (some prf)` on match, `some none` when provably unequal (same base, different
    constant offsets), and `none` when eligible for Pass 2 (`bv_omega`). -/
private def matchAddrFast? (targetAddr cellAddr : Expr) : MetaM (Option (Option Expr)) := do
  let targetAddr := targetAddr.cleanupAnnotations
  let cellAddr := cellAddr.cleanupAnnotations
  -- Tier 1: syntactic or reducible definitional equality
  if targetAddr == cellAddr then
    return some (some (mkEqRefl bv64Ty targetAddr))
  if ← withReducible (isDefEq targetAddr cellAddr) then
    return some (some (mkEqRefl bv64Ty targetAddr))
  -- Tier 2: canonical `base + constOff` comparison
  let (rootT, offT, constT, hT) ← canonBv64 targetAddr
  let (rootC, offC, constC, hC) ← canonBv64 cellAddr
  if ← withReducible (isDefEq rootT rootC) then
    if offT == offC then
      let hr := mkEqRefl bv64Ty rootT
      let prf := mkApp8 (mkConst ``AtomSep.bv64_canon_eq)
        targetAddr cellAddr rootT rootC (mkNatLit offT.toNat) hT hC hr
      return some (some prf)
    else if constT && constC then
      return some none
  -- Tier 3: local context equality hypothesis `targetAddr = cellAddr` or `cellAddr = targetAddr`
  -- (matching endpoints up to reducible defeq or `canonBv64` literal normalization)
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if let some hL ← fastBv64Eq? targetAddr lhs then
        if let some hR ← fastBv64Eq? rhs cellAddr then
          let p1 := mkEqTrans bv64Ty targetAddr lhs rhs hL decl.toExpr
          return some (some (mkEqTrans bv64Ty targetAddr rhs cellAddr p1 hR))
      if let some hL ← fastBv64Eq? targetAddr rhs then
        if let some hR ← fastBv64Eq? lhs cellAddr then
          let hSymm := mkEqSymm bv64Ty lhs rhs decl.toExpr
          let p1 := mkEqTrans bv64Ty targetAddr rhs lhs hL hSymm
          return some (some (mkEqTrans bv64Ty targetAddr lhs cellAddr p1 hR))
  return none

/-- Run `bv_omega` on `mvarId` under a local heartbeat cap, rolling back on failure or cap hit. -/
private def tryBvOmegaCapped (mvarId : MVarId) (maxOptHB : Nat) : TacticM Bool := do
  let saved ← Tactic.saveState
  let msgs ← Core.getMessageLog
  let curr ← IO.getNumHeartbeats
  let ctx0 ← readThe Core.Context
  let outerMax := ctx0.toCold.maxHeartbeats
  let outerInit := ctx0.toCold.initHeartbeats
  if outerMax > 0 && curr - outerInit ≥ outerMax then
    return false
  let localLim := maxOptHB * 1000
  let rem := if outerMax == 0 then localLim else outerMax - (curr - outerInit)
  let cappedLocally := outerMax == 0 || localLim < rem
  let cap := Nat.min rem localLim
  if cap == 0 then
    return false
  let ok ← MonadRuntimeException.tryCatchRuntimeEx
    (withOptions (fun opts => maxHeartbeats.set opts (cap / 1000)) do
      withTheReader Core.Context
        (fun ctx => { ctx with toCold := { ctx.toCold with initHeartbeats := curr, maxHeartbeats := cap } }) do
        try
          let savedGoals ← getGoals
          setGoals [mvarId]
          evalTactic (← `(tactic| bv_omega))
          let remGoals ← getGoals
          setGoals savedGoals
          return remGoals.isEmpty
        catch _ => return false)
    (fun ex => do
      if ex.isInterrupt then throw ex
      if ex.isMaxHeartbeat && !cappedLocally then throw ex
      return false)
  if ok then
    return true
  saved.restore
  Core.setMessageLog msgs
  return false

/-- Fast Stage 0 reflective affine `BitVec 64` equality closer (`< 1 ms`, zero `lctx` inspection). -/
private def tryAffineBv64Eq? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let bL := leftmostBv64Base lhs
  let bR := leftmostBv64Base rhs
  if !(← withReducible (isDefEq bL bR)) then
    return none
  let eqTy ← mkEq lhs rhs
  let mvar ← mkFreshExprSyntheticOpaqueMVar eqTy
  let saved ← saveState
  try
    if ← AtomSep.BV.Addr.tryCloseBvAffineEq? mvar.mvarId! then
      let prf ← instantiateMVars mvar
      if !(← hasAssignableMVar prf) then
        return some prf
    restoreState saved
    return none
  catch _ =>
    restoreState saved
    return none

/-- Collect only `Prop` hypotheses in the directed definition-equality cone of `mvarId`'s target
    (`fvars(h) ⊆ active` after up to 4 hops of `v = rhs` / `lhs = v` expansion for `v ∈ active`),
    excluding unrelated sibling register equalities (`r_i = sp + off_i`). -/
private def pruneDirectedBvContext (mvarId : MVarId) : MetaM (MVarId × Bool) := do
  let (keep, didDropProp) ← mvarId.withContext do
    let lctx ← getLCtx
    let tgt ← instantiateMVars (← mvarId.getType)
    let goalFVars := (Lean.collectFVars {} tgt).fvarIds
    let mut active : FVarIdSet := {}
    for fv in goalFVars do
      active := active.insert fv
    let mut totalProps : Nat := 0
    let mut cands : Array (FVarId × Expr × Array FVarId) := #[]
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ← isProp ty then
        totalProps := totalProps + 1
        if !ty.hasExprMVar && !ty.isConstOf ``True &&
            AtomSep.SepTacImpl.exprSizeBounded ty 800 ≤ 800 then
          let fvs := (Lean.collectFVars {} ty).fvarIds
          cands := cands.push (decl.fvarId, ty, fvs)
    -- Directed definition-equality expansion (`v = rhs` or `lhs = v` where `v ∈ active`).
    for _ in [:4] do
      let mut added := false
      for (_, ty, _) in cands do
        let c := ty.cleanupAnnotations
        if c.isAppOfArity ``Eq 3 then
          let lhs := (c.getArg! 1).cleanupAnnotations
          let rhs := (c.getArg! 2).cleanupAnnotations
          let expandSide? : Option Expr :=
            if lhs.isFVar && active.contains lhs.fvarId! then some rhs
            else if rhs.isFVar && active.contains rhs.fvarId! && !lhs.isFVar then some lhs
            else none
          if let some side := expandSide? then
            for fv in (Lean.collectFVars {} side).fvarIds do
              if !active.contains fv then
                active := active.insert fv
                added := true
      if !added then break
    let mut keep : FVarIdSet := {}
    for (fv, _, fvs) in cands do
      if !fvs.isEmpty && fvs.all (active.contains ·) then
        keep := keep.insert fv
    return (keep, decide (keep.size < totalProps))
  let mvarPruned ← AtomSep.BV.Addr.pruneGoalContext mvarId keep
  return (mvarPruned, didDropProp)

/-- Tier 4: targeted `bv_omega` equality closer (only when `leftmostBv64Base` matches).
    Runs reflective affine check (`tryCloseBvAffineEq?`) and directed-cone pruned `bv_omega`
    (dropping unrelated `r_i = sp + off_i` register equalities) before falling back to
    `pruneRelevantBvContext` and full-context `bv_omega` when `allowFullFallback` is true. -/
private def tryBvOmegaEq (lhs rhs : Expr) (allowFullFallback : Bool := true) :
    TacticM (Option Expr) := do
  let bL := leftmostBv64Base lhs
  let bR := leftmostBv64Base rhs
  if !(← withReducible (isDefEq bL bR)) then
    return none
  let eqTy ← mkEq lhs rhs
  let mvar ← mkFreshExprSyntheticOpaqueMVar eqTy
  let saved ← Tactic.saveState
  let finish : TacticM (Option Expr) := do
    let prf ← instantiateMVars mvar
    if !(← hasAssignableMVar prf) then
      return some prf
    saved.restore
    return none
  try
    -- Stage 0: Reflective affine `BitVec 64` normalizer (`< 1 ms`, zero `lctx` inspection).
    if ← AtomSep.BV.Addr.tryCloseBvAffineEq? mvar.mvarId! then
      if let some prf ← finish then return some prf
      saved.restore
    -- Stage 1: Directed-cone pruned `bv_omega` (follows `alias = rhs` without pulling in
    -- unrelated sibling `r_i = base + off_i` register equalities).
    let s1 ← Tactic.saveState
    let (gDir, didDropDir) ← pruneDirectedBvContext mvar.mvarId!
    if ← tryBvOmegaCapped gDir 15000 then
      if let some prf ← finish then return some prf
    s1.restore
    if !allowFullFallback || !didDropDir then
      saved.restore
      return none
    -- Stage 2: Broader transitive goal-cone pruned `bv_omega` (`pruneRelevantBvContext`).
    let s2 ← Tactic.saveState
    let (gPruned, didDropProp) ← AtomSep.BV.Addr.pruneRelevantBvContext mvar.mvarId!
    if ← tryBvOmegaCapped gPruned 40000 then
      if let some prf ← finish then return some prf
    s2.restore
    -- Stage 3: Full-context `bv_omega` fallback only when pruning actually dropped hypotheses.
    if didDropProp then
      if ← tryBvOmegaCapped mvar.mvarId! 60000 then
        if let some prf ← finish then return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Match `targetAddr` against candidate cells `[(idx, cellAddr, payload)]` in staged passes:
    Pass 1 tries Tiers 1–3 (`matchAddrFast?`); Pass 1.5 tries O(1) reflective affine equality
    (`tryAffineBv64Eq?`); Pass 2a tries directed-cone pruned `bv_omega` across all unresolved
    candidates before Pass 2b falls back to broader/full-context `bv_omega`. -/
private def findMatchingCell {α : Type} (targetAddr : Expr)
    (cands : Array (Nat × Expr × α)) : TacticM (Option (Nat × Expr × α × Expr)) := do
  let mut pass2 : Array (Nat × Expr × α) := #[]
  for cand in cands do
    let (idx, cellAddr, payload) := cand
    match ← matchAddrFast? targetAddr cellAddr with
    | some (some prf) => return some (idx, cellAddr, payload, prf)
    | some none => pure ()
    | none => pass2 := pass2.push cand
  if pass2.isEmpty then
    return none
  for cand in pass2 do
    let (idx, cellAddr, payload) := cand
    if let some prf ← tryAffineBv64Eq? targetAddr cellAddr then
      return some (idx, cellAddr, payload, prf)
  if let #[(idx, cellAddr, payload)] := pass2 then
    if let some prf ← tryBvOmegaEq targetAddr cellAddr (allowFullFallback := true) then
      return some (idx, cellAddr, payload, prf)
    return none
  for cand in pass2 do
    let (idx, cellAddr, payload) := cand
    if let some prf ← tryBvOmegaEq targetAddr cellAddr (allowFullFallback := false) then
      return some (idx, cellAddr, payload, prf)
  for cand in pass2 do
    let (idx, cellAddr, payload) := cand
    if let some prf ← tryBvOmegaEq targetAddr cellAddr (allowFullFallback := true) then
      return some (idx, cellAddr, payload, prf)
  return none

/-- Walk a `∗`-tree `P` left-to-right and pull the first sub-atom matching `pred` to the front,
    returning `(matched, frame?, hEq)` where `hEq : P = matched` (when `frame? = none`) or
    `hEq : P = matched ∗ frame` (when `frame? = some frame`). -/
private partial def pullFirstMatching (P : Expr) (pred : Expr → Bool) :
    Option (Expr × Option Expr × Expr) :=
  let P0 := P.cleanupAnnotations
  if pred P0 then
    some (P, none, mkEqRefl sepPropTy P)
  else if P0.isAppOfArity ``AtomSep.sepConj 2 then
    let a := P0.getArg! 0
    let b := P0.getArg! 1
    match pullFirstMatching a pred with
    | some (t, none, _) =>
      some (t, some b, mkEqRefl sepPropTy P)
    | some (t, some rA, hA) =>
      let prf := mkApp5 (mkConst ``VDec.IR.sepConj_pull_left) a t rA b hA
      some (t, some (mkSepConj rA b), prf)
    | none =>
      match pullFirstMatching b pred with
      | some (t, none, _) =>
        let comm := mkApp2 (mkConst ``AtomSep.sepConj_comm) a t
        some (t, some a, comm)
      | some (t, some rB, hB) =>
        let prf := mkApp5 (mkConst ``VDec.IR.sepConj_pull_right_mid) a b t rB hB
        some (t, some (mkSepConj a rB), prf)
      | none => none
  else none

/-- Pull single atom `atom` to the front of `P`, returning `(R, eqProof : P = atom ∗ R)`. -/
private def pullSingleAtomEq (P atom : Expr) : MetaM (Expr × Expr) := do
  let atomClean := atom.cleanupAnnotations
  match pullFirstMatching P (fun e => e == atomClean) with
  | some (_, some frameR, eqProof) =>
    return (frameR, eqProof)
  | some (t, none, _) =>
    let emp := mkConst ``AtomSep.emp
    let eqProof := mkEqSymm sepPropTy (mkSepConj t emp) t (mkApp (mkConst ``AtomSep.sepConj_emp) t)
    return (emp, eqProof)
  | none =>
    let pullRes ← AtomSep.pullAtomsToFront P atom (dupPersistent := false)
    return (pullRes.frameExpr, pullRes.eqProof)

/-- Pull single atom `atom` to the front of `P`, returning `(R, hent : P ⊢ atom ∗ R)`. -/
private def pullSingleAtomEnt (P atom : Expr) : MetaM (Expr × Expr) := do
  let (frameR, eqProof) ← pullSingleAtomEq P atom
  let rhs := mkSepConj atom frameR
  let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs eqProof
  return (frameR, hent)

/-- Pull pair `atom1 ∗ atom2` to the front of `P`, returning `(R, hent : P ⊢ atom1 ∗ atom2 ∗ R)`. -/
private def pullPairAtomsEnt (P atom1 atom2 : Expr) : MetaM (Expr × Expr) := do
  let (r1, eq1) ← pullSingleAtomEq P atom1
  let (r2, eq2) ← pullSingleAtomEq r1 atom2
  let f := Expr.lam `x sepPropTy (mkSepConj atom1 (.bvar 0)) .default
  let eq12 := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
    sepPropTy sepPropTy r1 (mkSepConj atom2 r2) f eq2
  let rhs := mkSepConj atom1 (mkSepConj atom2 r2)
  let eqFull := mkEqTrans sepPropTy P (mkSepConj atom1 r1) rhs eq1 eq12
  let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P rhs eqFull
  return (r2, hent)

/-- Pull a right-associated list of atoms `[a0, a1, ...]` from `P`, returning
    `(matched, frameR, hEq : P = matched ∗ frameR)` where `matched` is right-associated without a
    trailing `emp` (`emp` for `[]`, `a0` for `[a0]`, `a0 ∗ (a1 ∗ ...)` for `≥ 2`). -/
private partial def pullAtomListEq (P : Expr) : List Expr → MetaM (Expr × Expr × Expr)
  | [] =>
    let emp := mkConst ``AtomSep.emp
    let eqPrf := mkEqSymm sepPropTy (mkSepConj emp P) P (mkApp (mkConst ``AtomSep.emp_sepConj) P)
    return (emp, P, eqPrf)
  | [a] => do
    let (frameR, eqPrf) ← pullSingleAtomEq P a
    return (a, frameR, eqPrf)
  | a :: rest => do
    let (r1, eq1) ← pullSingleAtomEq P a
    let (matchedRest, frameR, eqRest) ← pullAtomListEq r1 rest
    let f := Expr.lam `x sepPropTy (mkSepConj a (.bvar 0)) .default
    let eqStep := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
      sepPropTy sepPropTy r1 (mkSepConj matchedRest frameR) f eqRest
    let mid := mkSepConj a (mkSepConj matchedRest frameR)
    let assocSymm := mkEqSymm sepPropTy
      (mkSepConj (mkSepConj a matchedRest) frameR) mid
      (mkApp3 (mkConst ``AtomSep.sepConj_assoc) a matchedRest frameR)
    let matched := mkSepConj a matchedRest
    let eqFull := mkEqTrans sepPropTy P (mkSepConj a r1) (mkSepConj matched frameR)
      eq1 (mkEqTrans sepPropTy (mkSepConj a r1) mid (mkSepConj matched frameR) eqStep assocSymm)
    return (matched, frameR, eqFull)

private def isFullDfrac (dq : Expr) : MetaM Bool :=
  withReducible (isDefEq dq (mkConst ``AtomSep.Dfrac.full))

/-- Parsed form of a `wpOps`, `IRReaches`, or `IRReachesExit` goal. -/
private inductive IRGoalKind where
  | wpOps (callees ab ops env P k : Expr)
  | irReaches (fn callees ab post tailPost bid args P : Expr)
  | irReachesExit (fn callees ab post tailPost exitHook bid args P : Expr)

private def IRGoalKind.pre : IRGoalKind → Expr
  | .wpOps _ _ _ _ P _ => P
  | .irReaches _ _ _ _ _ _ _ P => P
  | .irReachesExit _ _ _ _ _ _ _ _ P => P

private def parseIRGoal? (tgt : Expr) : MetaM (Option IRGoalKind) := do
  let t := tgt.cleanupAnnotations
  if t.isAppOfArity ``VDec.IR.wpOps 6 then
    return some (.wpOps (t.getArg! 0) (t.getArg! 1) (t.getArg! 2)
      (t.getArg! 3) (t.getArg! 4) (t.getArg! 5))
  if t.isAppOfArity ``VDec.IR.IRReaches 8 then
    return some (.irReaches (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) (t.getArg! 3)
      (t.getArg! 7) (t.getArg! 4) (t.getArg! 5) (t.getArg! 6))
  if t.isAppOfArity ``VDec.IR.IRReachesCore 8 then
    return some (.irReaches (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) (t.getArg! 3)
      (t.getArg! 4) (t.getArg! 5) (t.getArg! 6) (t.getArg! 7))
  if t.isAppOfArity ``VDec.IR.IRReachesExit 9 then
    return some (.irReachesExit (t.getArg! 0) (t.getArg! 1) (t.getArg! 2) (t.getArg! 3)
      (t.getArg! 4) (t.getArg! 5) (t.getArg! 6) (t.getArg! 7) (t.getArg! 8))
  let t' := (← whnfR t).cleanupAnnotations
  if t'.isAppOfArity ``VDec.IR.wpOps 6 then
    return some (.wpOps (t'.getArg! 0) (t'.getArg! 1) (t'.getArg! 2)
      (t'.getArg! 3) (t'.getArg! 4) (t'.getArg! 5))
  if t'.isAppOfArity ``VDec.IR.IRReachesCore 8 then
    return some (.irReaches (t'.getArg! 0) (t'.getArg! 1) (t'.getArg! 2) (t'.getArg! 3)
      (t'.getArg! 4) (t'.getArg! 5) (t'.getArg! 6) (t'.getArg! 7))
  if t'.isAppOfArity ``VDec.IR.IRReachesExit 9 then
    return some (.irReachesExit (t'.getArg! 0) (t'.getArg! 1) (t'.getArg! 2) (t'.getArg! 3)
      (t'.getArg! 4) (t'.getArg! 5) (t'.getArg! 6) (t'.getArg! 7) (t'.getArg! 8))
  return none

private partial def getListLitLen? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then (getListLitLen? (e.getArg! 2)).map (· + 1)
  else none

/-- Best-effort inference of the byte length of a `List (BitVec 8)` expression from its structure
    and local context hypotheses (`bs.length = n`). -/
private partial def inferListByteLen? (bs : Expr) (fuel : Nat := 16) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let bs := bs.cleanupAnnotations
  if bs.isAppOf ``Arm64.leBytes128 then return some 16
  if bs.isAppOf ``Arm64.leBytes64 then return some 8
  if bs.isAppOf ``Arm64.leBytes32 then return some 4
  if bs.isAppOf ``Arm64.leBytes16 then return some 2
  if let some n := getListLitLen? bs then
    return some n
  if bs.isAppOfArity ``HAppend.hAppend 6 then
    match ← inferListByteLen? (bs.getArg! 4) (fuel - 1),
          ← inferListByteLen? (bs.getArg! 5) (fuel - 1) with
    | some n1, some n2 => return some (n1 + n2)
    | _, _ => pure ()
  if bs.isAppOfArity ``List.append 3 then
    match ← inferListByteLen? (bs.getArg! 1) (fuel - 1),
          ← inferListByteLen? (bs.getArg! 2) (fuel - 1) with
    | some n1, some n2 => return some (n1 + n2)
    | _, _ => pure ()
  if bs.isAppOfArity ``List.take 3 then
    if let some k := getNatLit? (bs.getArg! 1) then
      if let some n ← inferListByteLen? (bs.getArg! 2) (fuel - 1) then
        return some (Nat.min k n)
  if bs.isAppOfArity ``List.drop 3 then
    if let some k := getNatLit? (bs.getArg! 1) then
      if let some n ← inferListByteLen? (bs.getArg! 2) (fuel - 1) then
        return some (n - k)
  if bs.isAppOfArity ``List.replicate 3 then
    if let some k := getNatLit? (bs.getArg! 1) then
      return some k
  if bs.isAppOfArity ``List.set 4 then
    return ← inferListByteLen? (bs.getArg! 1) (fuel - 1)
  if bs.isAppOfArity ``AtomSep.Pure.writeSlice 3 then
    return ← inferListByteLen? (bs.getArg! 0) (fuel - 1)
  if bs.isAppOfArity ``AtomSep.Pure.readSlice 3 then
    if let some off := getNatLit? (bs.getArg! 1) then
      if let some len := getNatLit? (bs.getArg! 2) then
        if let some n ← inferListByteLen? (bs.getArg! 0) (fuel - 1) then
          return some (Nat.min len (n - off))
  if bs.isAppOfArity ``VDec.IR.encodeVecN 2 then
    let q := (bs.getArg! 0).cleanupAnnotations
    let stride? :=
      if q.isConstOf ``Bool.true then some 16
      else if q.isConstOf ``Bool.false then some 8
      else none
    if let some stride := stride? then
      if let some n := getListLitLen? (bs.getArg! 1) then
        return some (n * stride)
  let lenExpr ← mkAppM ``List.length #[bs]
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if ← withReducible (isDefEq lhs lenExpr) then
        if let some n := getNatLit? rhs then
          return some n
      if ← withReducible (isDefEq rhs lenExpr) then
        if let some n := getNatLit? lhs then
          return some n
  return none

/-- Prove `bs.length = wantLen` using fast syntactic checks, local hypotheses, or a small
    length-normalizing tactic. -/
private def proveListLenEq? (bs : Expr) (wantLen : Nat) : TacticM (Option Expr) := do
  let natTy := mkConst ``Nat
  let lenExpr ← mkAppM ``List.length #[bs]
  let wantExpr := mkNatLit wantLen
  -- Fast path 1: literal list of exact length
  if getListLitLen? bs == some wantLen then
    return some (mkEqRefl natTy wantExpr)
  -- Fast path 2: local hypothesis `bs.length = wantLen`
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := decl.type.cleanupAnnotations
    if ty.isAppOfArity ``Eq 3 then
      let lhs := ty.getArg! 1
      let rhs := ty.getArg! 2
      if ← withReducible (isDefEq lhs lenExpr) then
        if getNatLit? rhs == some wantLen || (← withReducible (isDefEq rhs wantExpr)) then
          return some decl.toExpr
      if ← withReducible (isDefEq rhs lenExpr) then
        if getNatLit? lhs == some wantLen || (← withReducible (isDefEq lhs wantExpr)) then
          return some (mkEqSymm natTy lhs rhs decl.toExpr)
  -- Fallback: small closed tactic
  let eqTy ← mkEq lenExpr wantExpr
  let mvar ← mkFreshExprSyntheticOpaqueMVar eqTy
  let saved ← Tactic.saveState
  try
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic|
      first
      | rfl
      | decide
      | (simp only [Arm64.leBytes128, Arm64.leBytes64, Arm64.leBytes32, Arm64.leBytes16,
          List.length_cons, List.length_nil, List.length_append,
          List.length_take, List.length_drop, List.length_set, List.length_replicate,
          AtomSep.Pure.writeSlice, AtomSep.Pure.readSlice, VDec.IR.encodeVecN]
         try omega)
      | omega))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      let prf ← instantiateMVars mvar
      if !(← hasAssignableMVar prf) then
        return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Prove a simple `Nat` equality or inequality (`total = sizes.sum`, `total ≤ 2 ^ 64`) via
    `rfl` / `decide` / `omega`. -/
private def proveNatProp? (propTy : Expr) : TacticM (Option Expr) := do
  let mvar ← mkFreshExprSyntheticOpaqueMVar propTy
  let saved ← Tactic.saveState
  try
    let savedGoals ← getGoals
    setGoals [mvar.mvarId!]
    evalTactic (← `(tactic| first | rfl | decide | (simp only [List.sum_cons, List.sum_nil]; try omega) | omega))
    let rem ← getGoals
    setGoals savedGoals
    if rem.isEmpty then
      let prf ← instantiateMVars mvar
      if !(← hasAssignableMVar prf) then
        return some prf
    saved.restore
    return none
  catch _ =>
    saved.restore
    return none

/-- Unfold folded `BasicBlock.ops` / `BasicBlock.term` projections on a `wpOps` goal. -/
private def unfoldBlockProjCore : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt0 ← instantiateMVars (← mvarId.getType)
  let tgt := tgt0.cleanupAnnotations
  let tgt ← if tgt.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt else whnfR tgt
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then return
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops0 := (tgt.getArg! 2).cleanupAnnotations
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k0 := tgt.getArg! 5
  let mut changed := !(tgt == tgt0)
  let ops ← if ops0.isAppOfArity ``List.cons 3 || ops0.isAppOfArity ``List.nil 1 then
      pure ops0
    else do
      let u := (← whnf ops0).cleanupAnnotations
      if !(u == ops0) then changed := true
      pure u
  let k ← match k0 with
    | .lam n1 ty1 (.lam n2 ty2 body bi2) bi1 =>
      let body0 := body.cleanupAnnotations
      if body0.isAppOfArity ``VDec.IR.wpTerm 9 then
        let term0 := (body0.getArg! 3).cleanupAnnotations
        let isTermCtor :=
          term0.isAppOf ``VDec.IR.Term.jump || term0.isAppOf ``VDec.IR.Term.condBr ||
          term0.isAppOf ``VDec.IR.Term.ret || term0.isAppOf ``VDec.IR.Term.tailCall ||
          term0.isAppOf ``VDec.IR.Term.callNoRet || term0.isAppOf ``VDec.IR.Term.tailCallIndirect ||
          term0.isAppOf ``VDec.IR.Term.switch || term0.isConstOf ``VDec.IR.Term.unreachable
        if isTermCtor then
          pure k0
        else
          let term' := (← whnf term0).cleanupAnnotations
          if !(term' == term0) then
            changed := true
            let args := body0.getAppArgs.set! 3 term'
            let body' := mkAppN body0.getAppFn args
            pure (.lam n1 ty1 (.lam n2 ty2 body' bi2) bi1)
          else
            pure k0
      else
        pure k0
    | _ => pure k0
  if changed then
    let newTgt := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env P k
    let mvarId' ← mvarId.replaceTargetDefEq newTgt
    replaceMainGoal [mvarId']

@[tactic irUnfoldBlockProjTac]
def evalIrUnfoldBlockProj : Tactic := fun _ =>
  withMainContext unfoldBlockProjCore

private def isSimdPureOp (pureOp : Expr) : Bool :=
  match pureOp.cleanupAnnotations.getAppFn.constName? with
  | some nm => nm.toString.startsWith "VDec.IR.PureOp.simd"
  | none => false

private def isSimpleAtomExpr (e : Expr) : Bool :=
  let e := e.cleanupAnnotations
  e.isFVar || e.isConst || e.isRawNatLit || (getBv64Lit? e).isSome ||
  e.isAppOfArity ``OfNat.ofNat 3 || e.isAppOfArity ``BitVec.ofNat 2 || e.isAppOfArity ``BitVec.ofInt 2

private partial def exprSizeBounded (e : Expr) (limit : Nat) (acc : Nat := 0) : Nat :=
  if acc > limit then acc
  else
    match e.cleanupAnnotations with
    | .app f a =>
      let acc1 := exprSizeBounded f limit (acc + 1)
      if acc1 > limit then acc1 else exprSizeBounded a limit acc1
    | .lam _ _ b _ => exprSizeBounded b limit (acc + 1)
    | .letE _ _ v b _ =>
      let acc1 := exprSizeBounded v limit (acc + 1)
      if acc1 > limit then acc1 else exprSizeBounded b limit acc1
    | _ => acc + 1

private def exprSizeExceeds (e : Expr) (limit : Nat) : Bool :=
  exprSizeBounded e limit > limit

private partial def countNatListMatchAux (xs : Expr) (target acc : Nat) : Nat :=
  let xs := xs.cleanupAnnotations
  if xs.isAppOfArity ``List.cons 3 then
    let acc' := if getNatLit? (xs.getArg! 1) == some target then acc + 1 else acc
    countNatListMatchAux (xs.getArg! 2) target acc'
  else acc

private def countNatListMatch (e : Expr) (target : Nat) : Nat :=
  countNatListMatchAux e target 0

private def countIdxMatch (e : Expr) (target : Nat) : Nat :=
  if getNatLit? e == some target then 1 else 0

private def countCondUses (c : Expr) (target : Nat) : Nat :=
  let c := c.cleanupAnnotations
  if c.isAppOfArity ``VDec.IR.Cond.flags 2 then countIdxMatch (c.getArg! 1) target
  else if c.isAppOfArity ``VDec.IR.Cond.eqZero64 1 ||
          c.isAppOfArity ``VDec.IR.Cond.neZero64 1 ||
          c.isAppOfArity ``VDec.IR.Cond.eqZero32 1 ||
          c.isAppOfArity ``VDec.IR.Cond.neZero32 1 then countIdxMatch (c.getArg! 0) target
  else if c.isAppOfArity ``VDec.IR.Cond.bitZero64 2 ||
          c.isAppOfArity ``VDec.IR.Cond.bitOne64 2 ||
          c.isAppOfArity ``VDec.IR.Cond.bitZero32 2 ||
          c.isAppOfArity ``VDec.IR.Cond.bitOne32 2 then countIdxMatch (c.getArg! 0) target
  else 0

private partial def countSwitchCasesUses (cs : Expr) (target acc : Nat) : Nat :=
  let cs := cs.cleanupAnnotations
  if cs.isAppOfArity ``List.cons 3 then
    let entry := (cs.getArg! 1).cleanupAnnotations
    let acc' :=
      if entry.isAppOfArity ``Prod.mk 4 then
        let snd := (entry.getArg! 3).cleanupAnnotations
        if snd.isAppOfArity ``Prod.mk 4 then acc + countNatListMatch (snd.getArg! 3) target
        else acc
      else acc
    countSwitchCasesUses (cs.getArg! 2) target acc'
  else acc

private def countTermUses (term : Expr) (target : Nat) : Nat :=
  let t := term.cleanupAnnotations
  if t.isAppOfArity ``VDec.IR.Term.jump 2 then countNatListMatch (t.getArg! 1) target
  else if t.isAppOfArity ``VDec.IR.Term.condBr 5 then
    countCondUses (t.getArg! 0) target +
      countNatListMatch (t.getArg! 2) target + countNatListMatch (t.getArg! 4) target
  else if t.isAppOfArity ``VDec.IR.Term.ret 1 then countNatListMatch (t.getArg! 0) target
  else if t.isAppOfArity ``VDec.IR.Term.tailCall 2 then countNatListMatch (t.getArg! 1) target
  else if t.isAppOfArity ``VDec.IR.Term.callNoRet 2 then countNatListMatch (t.getArg! 1) target
  else if t.isAppOfArity ``VDec.IR.Term.tailCallIndirect 4 then
    countIdxMatch (t.getArg! 0) target + countNatListMatch (t.getArg! 1) target
  else if t.isAppOfArity ``VDec.IR.Term.switch 2 then
    countSwitchCasesUses (t.getArg! 1) target (countIdxMatch (t.getArg! 0) target)
  else 0

private partial def countOpUsesAux (ops k : Expr) (depth count fuel : Nat) : Nat :=
  if count >= 2 || fuel == 0 then count
  else
    let ops := ops.cleanupAnnotations
    if ops.isAppOfArity ``List.cons 3 then
      let op := (ops.getArg! 1).cleanupAnnotations
      let tl := ops.getArg! 2
      let (uses, pushCnt) :=
        if op.isAppOfArity ``VDec.IR.Op.pure 2 then
          (countNatListMatch (op.getArg! 1) depth, 1)
        else if op.isConstOf ``VDec.IR.Op.undef64 then (0, 1)
        else if op.isAppOfArity ``VDec.IR.Op.load 4 then
          (countIdxMatch (op.getArg! 3) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 then
          (countIdxMatch (op.getArg! 0) depth, 2)
        else if op.isAppOfArity ``VDec.IR.Op.loadD 1 || op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
          (countIdxMatch (op.getArg! 0) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
          (countIdxMatch (op.getArg! 0) depth, 2)
        else if op.isAppOfArity ``VDec.IR.Op.loadVecN 3 then
          (countIdxMatch (op.getArg! 2) depth, (getNatLit? (op.getArg! 1)).getD 1)
        else if op.isAppOfArity ``VDec.IR.Op.store 3 then
          (countIdxMatch (op.getArg! 1) depth + countIdxMatch (op.getArg! 2) depth, 0)
        else if op.isAppOfArity ``VDec.IR.Op.storePair64 3 ||
                op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
          (countIdxMatch (op.getArg! 0) depth + countIdxMatch (op.getArg! 1) depth +
            countIdxMatch (op.getArg! 2) depth, 0)
        else if op.isAppOfArity ``VDec.IR.Op.storeD 2 || op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
          (countIdxMatch (op.getArg! 0) depth + countIdxMatch (op.getArg! 1) depth, 0)
        else if op.isAppOfArity ``VDec.IR.Op.storeVecN 3 then
          (countIdxMatch (op.getArg! 1) depth + countNatListMatch (op.getArg! 2) depth, 0)
        else if op.isAppOfArity ``VDec.IR.Op.loadAtomic 3 then
          (countIdxMatch (op.getArg! 2) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.storeAtomic 3 then
          (countIdxMatch (op.getArg! 1) depth + countIdxMatch (op.getArg! 2) depth, 0)
        else if op.isAppOfArity ``VDec.IR.Op.atomicRmw 5 then
          (countIdxMatch (op.getArg! 3) depth + countIdxMatch (op.getArg! 4) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.cas 5 then
          (countIdxMatch (op.getArg! 2) depth + countIdxMatch (op.getArg! 3) depth +
            countIdxMatch (op.getArg! 4) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.stxr 3 then
          (countIdxMatch (op.getArg! 1) depth + countIdxMatch (op.getArg! 2) depth, 1)
        else if op.isAppOfArity ``VDec.IR.Op.call 4 then
          (countNatListMatch (op.getArg! 1) depth,
            (getNatLit? (op.getArg! 2)).getD 0 + (getNatLit? (op.getArg! 3)).getD 0)
        else if op.isAppOfArity ``VDec.IR.Op.callIndirect 6 then
          (countIdxMatch (op.getArg! 0) depth + countNatListMatch (op.getArg! 1) depth,
            (getNatLit? (op.getArg! 2)).getD 0 + (getNatLit? (op.getArg! 5)).getD 0)
        else (0, 0)
      countOpUsesAux tl k (depth + pushCnt) (count + uses) (fuel - 1)
    else
      match k.cleanupAnnotations with
      | .lam _ _ (.lam _ _ body _) _ =>
        let body := body.cleanupAnnotations
        if body.isAppOfArity ``VDec.IR.wpTerm 9 then
          count + countTermUses (body.getArg! 3) depth
        else count
      | _ => count

/-- Count how many times De Bruijn index `0` (the value about to be pushed) is referenced in
    `rest` and the terminator inside `k` (short-circuiting once count reaches `2`). -/
private def countOpUsesInRest (rest k : Expr) : Nat :=
  countOpUsesAux rest k 0 0 128

/-- Detect the exact `preserveCalleeSavedDAux` post-call `d8..d15` reconstruction fingerprint:
    `.undef64 :: .pure .fmovDFrom64 [1] :: .pure .fmovHiDFrom64 [0, 1] :: _`. -/
private def isPreserveCalleeSavedDUndef (rest : Expr) : MetaM Bool := do
  let r1 := rest.cleanupAnnotations
  let r1 ← if r1.isAppOfArity ``List.cons 3 then pure r1 else whnf r1
  let r1 := r1.cleanupAnnotations
  if !r1.isAppOfArity ``List.cons 3 then return false
  let op1 := (r1.getArg! 1).cleanupAnnotations
  let op1 ← if op1.isAppOfArity ``VDec.IR.Op.pure 2 then pure op1 else whnf op1
  let op1 := op1.cleanupAnnotations
  if !op1.isAppOfArity ``VDec.IR.Op.pure 2 then return false
  let pop1 := (op1.getArg! 0).cleanupAnnotations
  let pop1 ← if pop1.isConstOf ``VDec.IR.PureOp.fmovDFrom64 then pure pop1 else whnf pop1
  if !pop1.isConstOf ``VDec.IR.PureOp.fmovDFrom64 then return false
  if (← getNatListM? (op1.getArg! 1)) != some [1] then return false
  let r2 := (r1.getArg! 2).cleanupAnnotations
  let r2 ← if r2.isAppOfArity ``List.cons 3 then pure r2 else whnf r2
  let r2 := r2.cleanupAnnotations
  if !r2.isAppOfArity ``List.cons 3 then return false
  let op2 := (r2.getArg! 1).cleanupAnnotations
  let op2 ← if op2.isAppOfArity ``VDec.IR.Op.pure 2 then pure op2 else whnf op2
  let op2 := op2.cleanupAnnotations
  if !op2.isAppOfArity ``VDec.IR.Op.pure 2 then return false
  let pop2 := (op2.getArg! 0).cleanupAnnotations
  let pop2 ← if pop2.isConstOf ``VDec.IR.PureOp.fmovHiDFrom64 then pure pop2 else whnf pop2
  if !pop2.isConstOf ``VDec.IR.PureOp.fmovHiDFrom64 then return false
  return (← getNatListM? (op2.getArg! 1)) == some [0, 1]

/-- Step all leading `.pure` ops (and `preserveCalleeSavedDAux` `.undef64` bursts) in `wpOps`
    using `wpOps_pure_intro_eq` with ANF `let`-sharing for SIMD / multi-use compound expressions.
    Returns `true` if at least one op stepped. -/
private def stepLeadingPureOps (unfoldEnvAppend : Bool := true) (normOfInt : Bool := false) :
    TacticM Bool := do
  let mut stepped := false
  let ctxRef ← IO.mkRef (none : Option Simp.Context)
  while true do
    let mvarId ← getMainGoal
    let cont ← mvarId.withContext do
      let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
      let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
      let tgt := tgt.cleanupAnnotations
      if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then return false
      let callees := tgt.getArg! 0
      let ab := tgt.getArg! 1
      let ops0 := (tgt.getArg! 2).cleanupAnnotations
      let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else whnf ops0
      let ops := ops.cleanupAnnotations
      let env := tgt.getArg! 3
      let P := tgt.getArg! 4
      let k := tgt.getArg! 5
      if !ops.isAppOfArity ``List.cons 3 then return false
      let op0 := (ops.getArg! 1).cleanupAnnotations
      let op ←
        if op0.isAppOfArity ``VDec.IR.Op.pure 2 || op0.isConstOf ``VDec.IR.Op.undef64 then pure op0
        else whnf op0
      let op := op.cleanupAnnotations
      let rest := ops.getArg! 2
      -- Auto-step `preserveCalleeSavedDAux` `.undef64` upper-64 clobber fingerprints only.
      if op.isConstOf ``VDec.IR.Op.undef64 then
        if ← isPreserveCalleeSavedDUndef rest then
          let dHiNm ← mkFreshUserName `dHi
          let nextTy ← withLocalDeclD dHiNm bv64Ty fun hiFv => do
            let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
              (mkApp (mkConst ``VDec.IR.Val.i64) hiFv) env
            mkForallFVars #[hiFv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv P k)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
          let prf := mkAppN (mkConst ``VDec.IR.wpOps_undef64_intro)
            #[callees, ab, rest, env, P, k, nextMVar]
          mvarId.assign prf
          let (_, gNext) ← nextMVar.mvarId!.intro dHiNm
          setGoals [gNext]
          return true
        return false
      if !op.isAppOfArity ``VDec.IR.Op.pure 2 then return false
      let pureOp := op.getArg! 0
      let argsExpr := op.getArg! 1
      let symAddr := mkApp (mkConst ``VDec.IR.CalleeEnv.symAddr) callees
      let argValsExpr ← match ← getNatListM? argsExpr with
        | some idxs =>
          let valsOpt ← idxs.mapM fun i => (getEnvElemM? env i unfoldEnvAppend : MetaM (Option Expr))
          match valsOpt.mapM id with
          | some vals => pure (mkValListExpr vals)
          | none => pure (mkApp2 (mkConst ``VDec.IR.envGetList) env argsExpr)
        | none => pure (mkApp2 (mkConst ``VDec.IR.envGetList) env argsExpr)
      let rawEval := mkApp4 (mkConst ``VDec.IR.evalPureOp) symAddr ab pureOp argValsExpr
      let ctx ← match ← ctxRef.get with
        | some c => pure c
        | none =>
          let c ← mkPureSimpCtx
          ctxRef.set (some c)
          pure c
      let (res, _) ← Meta.simp rawEval ctx #[]
      let vExpr0 := if normOfInt then normBitVecOfInt res.expr else res.expr
      let hvPrf := res.proof?.getD (mkEqRefl valTy vExpr0)
      -- ANF `let`-sharing for SIMD `.v128` ops to avoid duplicating long `evalSimd*` chains.
      -- Keep scalar `.i32`/`.i64` ops unshared so downstream `rw`/`simp` patterns remain visible.
      let vClean := vExpr0.cleanupAnnotations
      let shareInfo? : Option (Name × Name × Expr × Expr) :=
        if vClean.isAppOfArity ``VDec.IR.Val.v128 1 then
          let payload := vClean.getArg! 0
          if !isSimpleAtomExpr payload && isSimdPureOp pureOp then
            some (`simd, ``VDec.IR.Val.v128, bv128Ty, payload)
          else none
        else none
      match shareInfo? with
      | some (baseNm, valCtor, payloadTy, payload) =>
        let letNm ← mkFreshUserName baseNm
        let mvarDef ← mvarId.define letNm payloadTy payload
        let (fvarId, mvarWork) ← mvarDef.intro1P
        mvarWork.withContext do
          let vExpr := mkApp (mkConst valCtor) (mkFVar fvarId)
          let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy vExpr env
          let nextGoalTy := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv P k
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
          let prf := mkAppN (mkConst ``VDec.IR.wpOps_pure_intro_eq)
            #[callees, ab, pureOp, argsExpr, rest, env, P, k, vExpr, hvPrf, nextMVar]
          mvarWork.assign prf
          setGoals [nextMVar.mvarId!]
      | none =>
        let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy vExpr0 env
        let nextGoalTy := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv P k
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextGoalTy
        let prf := mkAppN (mkConst ``VDec.IR.wpOps_pure_intro_eq)
          #[callees, ab, pureOp, argsExpr, rest, env, P, k, vExpr0, hvPrf, nextMVar]
        mvarId.assign prf
        setGoals [nextMVar.mvarId!]
      return true
    if !cont then break
    stepped := true
  return stepped

/-- True if `e` contains a `LowIR` terminator/environment reducer or beta-redex that
    `reduceNilWpOpsCore` should simplify. -/
private def hasIrTerminatorSimpTrigger (e : Expr) : Bool :=
  (e.find? fun sub =>
    match sub with
    | .app (.lam ..) _ => true
    | .const nm _ =>
      nm == ``VDec.IR.evalPureOp || nm == ``VDec.IR.evalCond ||
      nm == ``VDec.IR.envGet || nm == ``VDec.IR.envGetList ||
      nm == ``VDec.IR.Val.as64 || nm == ``VDec.IR.Val.as32 ||
      nm == ``VDec.IR.Val.as128 || nm == ``VDec.IR.Val.asFlags ||
      nm == ``List.reverse || nm == ``List.reverseAux || nm == ``List.append
    | _ => false).isSome

/-- True if `e`'s head is a spatial `SepProp` combinator or IR metadata structure that
    `reduceNilWpOpsCore` should skip whenever no terminator reducer occurs inside it. -/
private def isIrOpaqueSpatialOrMetaHead (e : Expr) : Bool :=
  match e.cleanupAnnotations.getAppFn.constName? with
  | some ``AtomSep.sepConj | some ``AtomSep.ptsTo | some ``AtomSep.ptsToU8
  | some ``AtomSep.ptsToU16 | some ``AtomSep.ptsToU32 | some ``AtomSep.ptsToU64
  | some ``AtomSep.ptsToU128 | some ``AtomSep.ptsToUninit | some ``AtomSep.emp
  | some ``AtomSep.pure | some ``AtomSep.sepExists | some ``AtomSep.sepOr
  | some ``AtomSep.bupd | some `AtomSep.ObjLink.CodeAtomLoaded
  | some ``VDec.IR.IRFn | some ``VDec.IR.IRFn.mk
  | some ``VDec.IR.CalleeEnv | some ``VDec.IR.CalleeEnv.mk => true
  | _ => false

/-- Reduce a `wpOps ... [] env P k` goal to its terminator obligation and normalize `envGet`/`evalCond`.
    Returns `true` if `wpOps []` was reduced. -/
private def reduceNilWpOpsCore : TacticM Bool := do
  let mvarId ← getMainGoal
  let firedInfo? ← mvarId.withContext do
    let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
    let tgt := tgt.cleanupAnnotations
    if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then return none
    let ops0 := (tgt.getArg! 2).cleanupAnnotations
    let ops ← if ops0.isAppOfArity ``List.nil 1 || ops0.isAppOfArity ``List.cons 3 then pure ops0
      else whnf ops0
    if !ops.cleanupAnnotations.isAppOfArity ``List.nil 1 then return none
    let origCallees := (tgt.getArg! 0).cleanupAnnotations
    let origP := (tgt.getArg! 4).cleanupAnnotations
    let savedGoals ← getGoals
    let restGoals := savedGoals.tailD []
    setGoals [mvarId]
    evalTactic (← `(tactic|
      first
      | apply VDec.IR.wpOps_nil_jump_intro
      | apply VDec.IR.wpOps_nil_condBr_intro
      | apply VDec.IR.wpOps_nil_ret_intro
      | apply VDec.IR.wpOps_nil_switch_intro
      | apply VDec.IR.wpOps_nil_unreachable_intro
      | apply VDec.IR.wpOps.nil))
    let newGoals ← getGoals
    setGoals (newGoals ++ restGoals)
    return some (origCallees, origP)
  if let some (origCallees, origP) := firedInfo? then
    let g ← getMainGoal
    g.withContext do
      let tgt ← instantiateMVars (← g.getType)
      if tgt.cleanupAnnotations.isConstOf ``False then
        return
      let skipOrigP := !hasIrTerminatorSimpTrigger origP
      let ctx ← mkPureSimpCtx (includeCond := true)
      let simpSingleArg (e : Expr) (argIdx : Nat) : SimpM Simp.Step := do
        let fn := e.getAppFn
        let args := e.getAppArgs
        let oldArg := args[argIdx]!
        if !hasIrTerminatorSimpTrigger oldArg then
          return .done { expr := e }
        let rArg ← Simp.simp oldArg
        if rArg.expr == oldArg then
          return .done { expr := e }
        let newArgs := args.set! argIdx rArg.expr
        let newE := mkAppN fn newArgs
        match rArg.proof? with
        | none =>
          return .done { expr := newE, proof? := none }
        | some hArg =>
          let mut h ← mkCongrArg (mkAppN fn (args.extract 0 argIdx)) hArg
          for j in [argIdx + 1 : args.size] do
            h ← mkCongrFun h args[j]!
          return .done { expr := newE, proof? := some h }
      -- Scope simplification to terminator `envGetList`/`evalCond` expressions without walking
      -- spatial `SepProp` heaps, `IRFn`, or `CalleeEnv`, and without collapsing `x = x` to `True`.
      let methods : Simp.Methods := {
        Simp.mkDefaultMethodsCore #[] with
        pre := fun e => do
          let ec := e.cleanupAnnotations
          if skipOrigP && ec == origP then
            return .done { expr := e }
          if ec == origCallees then
            return .done { expr := e }
          if skipOrigP && e.isAppOfArity ``VDec.IR.IRReaches 8 &&
              ((e.getArg! 6).cleanupAnnotations == origP || !hasIrTerminatorSimpTrigger (e.getArg! 6)) then
            return ← simpSingleArg e 5
          if skipOrigP && e.isAppOfArity ``VDec.IR.IRReachesCore 8 &&
              ((e.getArg! 7).cleanupAnnotations == origP || !hasIrTerminatorSimpTrigger (e.getArg! 7)) then
            return ← simpSingleArg e 6
          if skipOrigP && e.isAppOfArity ``VDec.IR.IRReachesExit 9 &&
              ((e.getArg! 8).cleanupAnnotations == origP || !hasIrTerminatorSimpTrigger (e.getArg! 8)) then
            return ← simpSingleArg e 7
          if e.isAppOfArity ``VDec.IR.wpSwitch 5 then
            return ← simpSingleArg e 2
          if e.isAppOfArity ``VDec.IR.wpTerm 9 then
            return ← simpSingleArg e 4
          if e.isAppOfArity ``AtomSep.Entails 2 then
            let lhs := e.getArg! 0
            let rhs := e.getArg! 1
            let rL : Simp.Result ←
              if (skipOrigP && lhs.cleanupAnnotations == origP) || !hasIrTerminatorSimpTrigger lhs then
                pure { expr := lhs }
              else
                Simp.simp lhs
            let rR : Simp.Result ←
              if !hasIrTerminatorSimpTrigger rhs then
                pure { expr := rhs }
              else
                Simp.simp rhs
            if rL.expr == lhs && rR.expr == rhs then
              return .done { expr := e }
            let newE := mkApp2 e.getAppFn rL.expr rR.expr
            if rL.proof?.isNone && rR.proof?.isNone then
              return .done { expr := newE, proof? := none }
            let hL ← rL.getProof
            let hR ← rR.getProof
            let h1 ← mkCongrArg e.getAppFn hL
            let hEq ← mkCongr h1 hR
            return .done { expr := newE, proof? := some hEq }
          if isIrOpaqueSpatialOrMetaHead e && !hasIrTerminatorSimpTrigger e then
            return .done { expr := e }
          if e.isAppOfArity ``Eq 3 then
            let α := e.getArg! 0
            let lhs := e.getArg! 1
            let rhs := e.getArg! 2
            let rL : Simp.Result ←
              if !hasIrTerminatorSimpTrigger lhs then pure { expr := lhs } else Simp.simp lhs
            let rR : Simp.Result ←
              if !hasIrTerminatorSimpTrigger rhs then pure { expr := rhs } else Simp.simp rhs
            if rL.expr == lhs && rR.expr == rhs then
              return .done { expr := e }
            let newE := mkApp3 e.getAppFn α rL.expr rR.expr
            if rL.proof?.isNone && rR.proof?.isNone then
              return .done { expr := newE, proof? := none }
            let hL ← rL.getProof
            let hR ← rR.getProof
            let h1 ← mkCongrArg (mkApp e.getAppFn α) hL
            let hEq ← mkCongr h1 hR
            return .done { expr := newE, proof? := some hEq }
          return .continue
      }
      let (res, _) ← Simp.main tgt ctx (methods := methods)
      if !(res.expr == tgt) then
        let g' ← match res.proof? with
          | some hEq =>
            let newMVar ← mkFreshExprSyntheticOpaqueMVar res.expr
            g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt res.expr hEq newMVar)
            pure newMVar.mvarId!
          | none => g.replaceTargetDefEq res.expr
        replaceMainGoal [g']
    return true
  return false

@[tactic irPureTac]
def evalIrPure : Tactic := fun _ => do
  let g0 ← getMainGoal
  let wasWpOps ← g0.withContext do
    let tgt0 ← instantiateMVars (← g0.getType)
    let tgtClean := tgt0.cleanupAnnotations
    if tgtClean.isAppOf ``VDec.IR.wpBlock then
      let thms ← getOrBuildCachedSimpThms wpBlockSimpThmsCache
        #[``VDec.IR.wpBlock, ``List.reverse, ``List.reverseAux, ``List.append] #[]
      let ctx ← mkIrSimpCtxFromThms thms
      let (tgt', _) ← Meta.dsimp tgt0 ctx
      if !(tgt' == tgt0) then
        let g1 ← g0.replaceTargetDefEq tgt'
        replaceMainGoal [g1]
      return true
    let tgtR ← if tgtClean.isAppOfArity ``VDec.IR.wpOps 6 then pure tgtClean else whnfR tgtClean
    return tgtR.cleanupAnnotations.isAppOfArity ``VDec.IR.wpOps 6
  if wasWpOps then
    withMainContext unfoldBlockProjCore
    let _ ← stepLeadingPureOps (unfoldEnvAppend := false) (normOfInt := true)
    let _ ← reduceNilWpOpsCore
  else
    let g ← getMainGoal
    g.withContext do
      let ctx ← mkPureSimpCtx (includeCond := true)
      let tgt ← instantiateMVars (← g.getType)
      let (res, _) ← Meta.simp tgt ctx #[]
      if !(res.expr == tgt) then
        let g' ← match res.proof? with
          | some hEq =>
            let newMVar ← mkFreshExprSyntheticOpaqueMVar res.expr
            g.assign (mkApp4 (mkConst ``Eq.mpr [Level.zero]) tgt res.expr hEq newMVar)
            pure newMVar.mvarId!
          | none => g.replaceTargetDefEq res.expr
        replaceMainGoal [g']

/-- Step past any leading `Op.undef64` ops anonymously (introducing hygienic names), then run `ir_pure`. -/
syntax (name := irUndefsTac) "ir_undefs" : tactic

@[tactic irUndefsTac]
def evalIrUndefs : Tactic := fun _ => do
  withMainContext unfoldBlockProjCore
  while true do
    let _ ← stepLeadingPureOps
    let mvarId ← getMainGoal
    let steppedUndef ← mvarId.withContext do
      let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
      let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
      let tgt := tgt.cleanupAnnotations
      if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then return false
      let callees := tgt.getArg! 0
      let ab := tgt.getArg! 1
      let ops0 := (tgt.getArg! 2).cleanupAnnotations
      let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else whnf ops0
      let ops := ops.cleanupAnnotations
      let env := tgt.getArg! 3
      let P := tgt.getArg! 4
      let k := tgt.getArg! 5
      if !ops.isAppOfArity ``List.cons 3 then return false
      let op0 := (ops.getArg! 1).cleanupAnnotations
      let op ← if op0.isConstOf ``VDec.IR.Op.undef64 then pure op0 else whnf op0
      if !op.cleanupAnnotations.isConstOf ``VDec.IR.Op.undef64 then return false
      let rest := ops.getArg! 2
      let uNm ← mkFreshUserName `u
      let nextTy ← withLocalDeclD uNm bv64Ty fun uFv => do
        let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
          (mkApp (mkConst ``VDec.IR.Val.i64) uFv) env
        mkForallFVars #[uFv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv P k)
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
      let prf := mkAppN (mkConst ``VDec.IR.wpOps_undef64_intro)
        #[callees, ab, rest, env, P, k, nextMVar]
      mvarId.assign prf
      let (_, gNext) ← nextMVar.mvarId!.intro uNm
      setGoals [gNext]
      return true
    if !steppedUndef then break
  let _ ← reduceNilWpOpsCore

/-- Extract all cells with head `ptsToName` (3 args: `addr dq v`) from `atoms`. -/
private def collectScalarCells (atoms : Array Expr) (ptsToName : Name)
    (requireFull : Bool := false) : MetaM (Array (Nat × Expr × (Expr × Expr × Expr))) := do
  let mut out : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ptsToName 3 then
      let addr := a.getArg! 0
      let dq := a.getArg! 1
      let val := a.getArg! 2
      if !requireFull || (← isFullDfrac dq) then
        out := out.push (i, addr, (a, dq, val))
  return out

/-- Extract all singleton `ptsTo addr dq [b]` cells from `atoms`. -/
private def collectPtsToSingletonCells (atoms : Array Expr)
    (requireFull : Bool := false) : MetaM (Array (Nat × Expr × (Expr × Expr × Expr))) := do
  let mut out : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsTo 3 then
      let addr := a.getArg! 0
      let dq := a.getArg! 1
      let bs := (a.getArg! 2).cleanupAnnotations
      if bs.isAppOfArity ``List.cons 3 && (bs.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
        if !requireFull || (← isFullDfrac dq) then
          out := out.push (i, addr, (a, dq, bs.getArg! 1))
  return out

/-- Extract all `ptsTo addr dq bs` cells from `atoms`. -/
private def collectPtsToCells (atoms : Array Expr)
    (requireFull : Bool := false) : MetaM (Array (Nat × Expr × (Expr × Expr × Expr))) := do
  let mut out : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsTo 3 then
      let addr := a.getArg! 0
      let dq := a.getArg! 1
      let bs := a.getArg! 2
      if !requireFull || (← isFullDfrac dq) then
        out := out.push (i, addr, (a, dq, bs))
  return out

/-- Extract all `ptsToUninit addr len` cells matching exact byte length `wantLen` from `atoms`. -/
private def collectUninitCells (atoms : Array Expr) (wantLen : Nat) :
    Array (Nat × Expr × Expr) := Id.run do
  let mut out : Array (Nat × Expr × Expr) := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      if getNatLit? (a.getArg! 1) == some wantLen then
        out := out.push (i, a.getArg! 0, a)
  return out

private def extractEnvVal (env valIdxExpr : Expr) (projName : Name) : MetaM Expr := do
  let raw ← match getNatLit? valIdxExpr with
    | some idx =>
      match ← getEnvElemM? env idx with
      | some v => pure v
      | none => pure (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
    | none => pure (mkApp2 (mkConst ``VDec.IR.envGet) env valIdxExpr)
  reduceValProj (mkApp (mkConst projName) raw)

private def extractEnvAddr (env addrIdxExpr : Expr) : MetaM Expr :=
  extractEnvVal env addrIdxExpr ``VDec.IR.Val.as64

private def mkTrunc32To (w : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit w) x

private def extractStoreVal (env valIdxExpr : Expr) (projName : Name) (valTyE : Expr)
    (truncTo? : Option Nat := none) (collapseTrunc : Bool := false) : MetaM (Expr × Expr) := do
  let rawProj ← extractEnvVal env valIdxExpr projName
  let rawVal := match truncTo? with
    | some w => mkTrunc32To w rawProj
    | none => rawProj
  let unfolds : Array Name := #[``VDec.IR.envGet, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32,
    ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
    ``List.reverse, ``List.reverseAux, ``List.append]
  let thms ← if collapseTrunc then
      getOrBuildCachedSimpThms storeValSimpThmsCollapseCache unfolds
        #[``VDec.IR.trunc32_trunc8_of_64, ``VDec.IR.trunc32_trunc16_of_64]
    else
      getOrBuildCachedSimpThms storeValSimpThmsNoCollapseCache unfolds #[]
  let ctx ← mkIrSimpCtxFromThms thms
  let (res, _) ← Meta.simp rawVal ctx #[]
  return (res.expr, res.proof?.getD (mkEqRefl valTyE res.expr))

private def mkZextTo (fromW toW : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit fromW) (mkNatLit toW) x

private def mkSextTo (fromW toW : Nat) (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.signExtend) (mkNatLit fromW) (mkNatLit toW) x

private def mkTrunc64To32 (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 32) x

private def mkTrunc128To64 (x : Expr) : Expr :=
  mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 128) (mkNatLit 64) x

private def extractStoreDVal (env valIdxExpr : Expr) : MetaM (Expr × Expr) := do
  let rawProj ← extractEnvVal env valIdxExpr ``VDec.IR.Val.as128
  let rawVal := mkTrunc128To64 rawProj
  let thms ← getOrBuildCachedSimpThms storeDValSimpThmsCache
    #[``VDec.IR.envGet, ``VDec.IR.Val.as64, ``VDec.IR.Val.as32,
      ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
      ``List.reverse, ``List.reverseAux, ``List.append]
    #[``VDec.IR.truncate64_zeroExtend128, ``VDec.IR.truncate64_fmovHiD,
      ``VDec.IR.truncate32_fmovHiD]
  let ctx ← mkIrSimpCtxFromThms thms
  let (res, _) ← Meta.simp rawVal ctx #[]
  return (res.expr, res.proof?.getD (mkEqRefl bv64Ty res.expr))

private def getBoolLitM? (e : Expr) : MetaM (Option Bool) := do
  let e := e.cleanupAnnotations
  if e.isConstOf ``Bool.true then return some true
  if e.isConstOf ``Bool.false then return some false
  let e' := (← whnf e).cleanupAnnotations
  if e'.isConstOf ``Bool.true then return some true
  if e'.isConstOf ``Bool.false then return some false
  return none

private def extractStoreVecNBytes (q env valsExpr : Expr) : MetaM (Expr × Expr) := do
  let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let raw := mkApp2 (mkConst ``VDec.IR.encodeVecN) q
    (mkApp2 (mkConst ``VDec.IR.envGetList) env valsExpr)
  let thms ← getOrBuildCachedSimpThms storeVecNBytesSimpThmsCache
    #[``VDec.IR.encodeVecN, ``VDec.IR.envGetList, ``VDec.IR.envGet,
      ``VDec.IR.Val.as128, ``List.reverse, ``List.reverseAux]
    #[``List.append_nil, ``List.nil_append, ``ite_true, ``ite_false,
      ``VDec.IR.truncate64_zeroExtend128, ``VDec.IR.truncate64_fmovHiD,
      ``VDec.IR.truncate32_fmovHiD]
  let ctx ← mkIrSimpCtxFromThms thms
  let (res, _) ← Meta.simp raw ctx #[]
  return (res.expr, res.proof?.getD (mkEqRefl listBv8Ty res.expr))

private def commitWpStep (mvarId : MVarId) (callees ab rest newEnv newP k : Expr)
    (mkPrf : Expr → Expr) : TacticM Unit := do
  let nextMVar ← mkFreshExprSyntheticOpaqueMVar
    (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv newP k)
  mvarId.assign (mkPrf nextMVar)
  setGoals [nextMVar.mvarId!]
  let _ ← stepLeadingPureOps

private def mkEnvCons (v env : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env

private def memWidthBytes? (w : Expr) : Option Nat :=
  let w := w.cleanupAnnotations
  if w.isConstOf ``Arm64.MemWidth.B8 then some 1
  else if w.isConstOf ``Arm64.MemWidth.H16 then some 2
  else if w.isConstOf ``Arm64.MemWidth.W32 then some 4
  else if w.isConstOf ``Arm64.MemWidth.X64 then some 8
  else none

/-- View any initialized cell (`ptsTo` or `ptsToU{8,16,32,64,128}`) as `(base, dq, bs, len)` where
    the atom is definitionally `ptsTo base dq bs`. -/
private def asPtsToSpan? (a : Expr) (requireFull : Bool) : MetaM (Option (Expr × Expr × Expr × Nat)) := do
  let a := a.cleanupAnnotations
  if a.isAppOfArity ``AtomSep.ptsTo 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      let bs := a.getArg! 2
      if let some len ← inferListByteLen? bs then
        return some (a.getArg! 0, dq, bs, len)
    return none
  if a.isAppOfArity ``AtomSep.ptsToU128 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      return some (a.getArg! 0, dq, mkApp (mkConst ``Arm64.leBytes128) (a.getArg! 2), 16)
    return none
  if a.isAppOfArity ``AtomSep.ptsToU64 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      return some (a.getArg! 0, dq, mkApp (mkConst ``Arm64.leBytes64) (a.getArg! 2), 8)
    return none
  if a.isAppOfArity ``AtomSep.ptsToU32 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      return some (a.getArg! 0, dq, mkApp (mkConst ``Arm64.leBytes32) (a.getArg! 2), 4)
    return none
  if a.isAppOfArity ``AtomSep.ptsToU16 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      return some (a.getArg! 0, dq, mkApp (mkConst ``Arm64.leBytes16) (a.getArg! 2), 2)
    return none
  if a.isAppOfArity ``AtomSep.ptsToU8 3 then
    let dq := a.getArg! 1
    if !requireFull || (← isFullDfrac dq) then
      let bs := mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty (a.getArg! 2)
        (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty)
      return some (a.getArg! 0, dq, bs, 1)
    return none
  return none

/-- Build a flat canonical address `root` (when `off = 0`) or `root + off#64` together with
    `hCanon : addr = root + BitVec.ofNat 64 off`. -/
private def mkFlatAddrFromCanon (root : Expr) (off : UInt64) : MetaM (Expr × Expr) := do
  if off == 0 then
    return (root, mkApp (mkConst ``AtomSep.bv64_canon_zero) root)
  let addr ← mkBv64AddConst root off.toNat
  return (addr, mkEqRefl bv64Ty addr)

/-- Prove `base + BitVec.ofNat 64 rel = target` in `O(1)` from `canonBv64` decompositions. -/
private def mkCanonOffsetEq (base target rootB rootT : Expr) (offB offT : UInt64) (rel : Nat)
    (hB hT : Expr) : Expr :=
  let hroot := mkEqRefl bv64Ty rootB
  let hsum := mkApp (mkConst ``AtomSep.bv64_rfl) (mkBv64OfNat offT.toNat)
  mkAppN (mkConst ``VDec.IR.bv64_canon_add_offset_eq)
    #[base, target, rootB, rootT, mkNatLit offB.toNat, mkNatLit offT.toNat, mkNatLit rel,
      hB, hT, hroot, hsum]

/-- Prove `lhs ≤ bs.length` using `proveListLenEq?` or `proveNatProp?`. -/
private def proveListLenGe? (bs : Expr) (minLen : Nat) (knownCap? : Option Nat := none) :
    TacticM (Option Expr) := do
  let lenExpr ← mkAppM ``List.length #[bs]
  let leTy ← mkAppM ``LE.le #[mkNatLit minLen, lenExpr]
  if let some prf ← proveNatProp? leTy then
    return some prf
  if let some cap := knownCap? then
    if minLen ≤ cap then
      if let some hEq ← proveListLenEq? bs cap then
        let eqTy ← mkEq lenExpr (mkNatLit cap)
        let mvar ← mkFreshExprSyntheticOpaqueMVar leTy
        let saved ← Tactic.saveState
        try
          let savedGoals ← getGoals
          setGoals [mvar.mvarId!]
          let hNm ← mkFreshUserName `hlen
          let mvar2 ← mvar.mvarId!.assert hNm eqTy hEq
          let (_, mvar3) ← mvar2.intro1P
          setGoals [mvar3]
          evalTactic (← `(tactic| omega))
          let rem ← getGoals
          setGoals savedGoals
          if rem.isEmpty then
            let prf ← instantiateMVars mvar
            if !(← hasAssignableMVar prf) then
              return some prf
          saved.restore
        catch _ =>
          saved.restore
  return none

/-- Find a strictly larger `ptsToUninit base total` containing `[targetAddr, targetAddr + width)`. -/
private def findContainingUninit? (atoms : Array Expr) (targetAddr : Expr) (wantWidth : Nat) :
    MetaM (Option (Nat × Expr × Expr × Nat × Nat × Expr × UInt64 × Expr × Expr × UInt64 × Expr)) := do
  let (rootT, offT, _, hT) ← canonBv64 targetAddr
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      if let some total := getNatLit? (a.getArg! 1) then
        if wantWidth < total then
          let base := a.getArg! 0
          let (rootB, offB, _, hB) ← canonBv64 base
          if ← withReducible (isDefEq rootB rootT) then
            let relOff := (offT - offB).toNat
            if relOff + wantWidth ≤ total then
              return some (i, a, base, total, relOff, rootB, offB, hB, rootT, offT, hT)
  return none

/-- Find a strictly larger initialized `ptsTo` / `ptsToU*` atom containing `[targetAddr, targetAddr + width)`. -/
private def findContainingPtsTo? (atoms : Array Expr) (targetAddr : Expr) (wantWidth : Nat)
    (requireFull : Bool) :
    MetaM (Option (Nat × Expr × Expr × Expr × Expr × Nat × Nat × Expr × UInt64 × Expr × Expr × UInt64 × Expr)) := do
  let (rootT, offT, _, hT) ← canonBv64 targetAddr
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if let some (base, dq, bs, cap) ← asPtsToSpan? a requireFull then
      if wantWidth < cap then
        let (rootB, offB, _, hB) ← canonBv64 base
        if ← withReducible (isDefEq rootB rootT) then
          let relOff := (offT - offB).toNat
          if relOff + wantWidth ≤ cap then
            return some (i, a, base, dq, bs, cap, relOff, rootB, offB, hB, rootT, offT, hT)
  return none

private inductive WritableSpanKind where
  | uninit (len : Nat)
  | init (bs : Expr) (len : Nat)

private def WritableSpanKind.len : WritableSpanKind → Nat
  | .uninit n => n
  | .init _ n => n

private structure WritableSpan where
  idx : Nat
  atom : Expr
  base : Expr
  kind : WritableSpanKind
  root : Expr
  off : UInt64
  hCanon : Expr

/-- Find two adjacent writable atoms whose combined range `[base1, base1 + len1 + len2)` straddles
    `[targetAddr, targetAddr + wantWidth)`. -/
private def findStraddlingPair? (atoms : Array Expr) (targetAddr : Expr) (wantWidth : Nat) :
    MetaM (Option (WritableSpan × WritableSpan × Nat × Expr × UInt64 × Expr)) := do
  let (rootT, offT, _, hT) ← canonBv64 targetAddr
  let mut spans : Array WritableSpan := #[]
  for i in [0 : atoms.size] do
    let a := atoms[i]!.cleanupAnnotations
    if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
      if let some n := getNatLit? (a.getArg! 1) then
        if n > 0 then
          let base := a.getArg! 0
          let (root, off, _, hC) ← canonBv64 base
          if ← withReducible (isDefEq root rootT) then
            spans := spans.push { idx := i, atom := a, base, kind := .uninit n, root, off, hCanon := hC }
    else if let some (base, _, bs, n) ← asPtsToSpan? a true then
      if n > 0 then
        let (root, off, _, hC) ← canonBv64 base
        if ← withReducible (isDefEq root rootT) then
          spans := spans.push { idx := i, atom := a, base, kind := .init bs n, root, off, hCanon := hC }
  for s1 in spans do
    let len1 := s1.kind.len
    let relOff := (offT - s1.off).toNat
    if relOff < len1 && len1 < relOff + wantWidth then
      let wantOff2 := s1.off + UInt64.ofNat len1
      for s2 in spans do
        if s2.idx != s1.idx && s2.off == wantOff2 then
          if relOff + wantWidth ≤ len1 + s2.kind.len then
            return some (s1, s2, relOff, rootT, offT, hT)
  return none

/-- Carve `[targetAddr, targetAddr + wantWidth)` in-place in `P` for a store op (from a larger
    `ptsToUninit`, a larger `ptsTo .full` / `ptsToU*`, or an adjacent straddling pair).
    Returns `true` if `P` was carved (updating the main goal so exact-width store can run). -/
private partial def tryCarveForStore (targetAddr : Expr) (wantWidth : Nat) : TacticM Bool := do
  let mvarId ← getMainGoal
  let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then return false
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops := tgt.getArg! 2
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  let atoms := collectSepAtoms P
  let fullConst := mkConst ``AtomSep.Dfrac.full
  let applyConseqCarve (newP hFull : Expr) : TacticM Bool := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
    mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps.conseq)
      #[callees, ab, ops, env, P, newP, k, hFull, nextMVar])
    setGoals [nextMVar.mvarId!]
    return true
  let applyBupdCarve (newP hFull : Expr) : TacticM Bool := do
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
    mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps_bupd)
      #[callees, ab, ops, env, P, newP, k, hFull, nextMVar])
    setGoals [nextMVar.mvarId!]
    return true
  -- 1. Larger `ptsToUninit base total`
  if let some (_, atom, base, total, relOff, rootB, offB, hB, rootT, offT, hT) ←
      findContainingUninit? atoms targetAddr wantWidth then
    let (frameR, hent) ← pullSingleAtomEnt P atom
    let (carved, hCarve) ←
      if relOff == 0 then
        let rem := total - wantWidth
        let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat wantWidth)
        let hend := mkCanonOffsetEq base addrEnd rootB rootB offB (offB + UInt64.ofNat wantWidth)
          wantWidth hB hEndC
        let htot := mkEqRefl (mkConst ``Nat) (mkNatLit total)
        let h := mkAppN (mkConst ``VDec.IR.ptsToUninit_carve_prefix_at)
          #[base, addrEnd, mkNatLit total, mkNatLit wantWidth, mkNatLit rem, hend, htot]
        let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) base (mkNatLit wantWidth))
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrEnd (mkNatLit rem))
        pure (carved, h)
      else if relOff + wantWidth == total then
        let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
        let htot := mkEqRefl (mkConst ``Nat) (mkNatLit total)
        let h := mkAppN (mkConst ``VDec.IR.ptsToUninit_carve_suffix_at)
          #[base, targetAddr, mkNatLit total, mkNatLit relOff, mkNatLit wantWidth, hmid, htot]
        let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) base (mkNatLit relOff))
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
        pure (carved, h)
      else
        let rem := total - relOff - wantWidth
        let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
        let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat (relOff + wantWidth))
        let hend := mkCanonOffsetEq base addrEnd rootB rootB offB
          (offB + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) hB hEndC
        let htot := mkEqRefl (mkConst ``Nat) (mkNatLit total)
        let h := mkAppN (mkConst ``VDec.IR.ptsToUninit_carve_at)
          #[base, targetAddr, addrEnd, mkNatLit total, mkNatLit relOff, mkNatLit wantWidth,
            mkNatLit rem, hmid, hend, htot]
        let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) base (mkNatLit relOff))
          (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
            (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrEnd (mkNatLit rem)))
        pure (carved, h)
    let newP := mkSepConj carved frameR
    let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) atom carved frameR hCarve
    let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj atom frameR) newP hent hMono
    return ← applyConseqCarve newP hFull
  -- 2. Larger `ptsTo base .full bs` (or `ptsToU*`)
  if let some (_, atom, base, dq, bs, cap, relOff, rootB, offB, hB, rootT, offT, hT) ←
      findContainingPtsTo? atoms targetAddr wantWidth true then
    if let some hbnd ← proveListLenGe? bs (relOff + wantWidth) (some cap) then
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let (carved, hCarve) ←
        if relOff == 0 then
          let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat wantWidth)
          let hend := mkCanonOffsetEq base addrEnd rootB rootB offB (offB + UInt64.ofNat wantWidth)
            wantWidth hB hEndC
          let h := mkAppN (mkConst ``VDec.IR.ptsTo_carve_prefix_at)
            #[base, addrEnd, dq, bs, mkNatLit wantWidth, hend, hbnd]
          let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit wantWidth, bs]))
            (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit wantWidth, bs]))
          pure (carved, h)
        else if relOff + wantWidth == cap then
          if let some hoff ← proveListLenGe? bs relOff (some cap) then
            let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
            let h := mkAppN (mkConst ``VDec.IR.ptsTo_carve_suffix_at)
              #[base, targetAddr, dq, bs, mkNatLit relOff, hmid, hoff]
            let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs]))
              (mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq (← mkAppM ``List.drop #[mkNatLit relOff, bs]))
            pure (carved, h)
          else
            let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat (relOff + wantWidth))
            let hend := mkCanonOffsetEq base addrEnd rootB rootB offB
              (offB + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) hB hEndC
            let h := mkAppN (mkConst ``VDec.IR.ptsTo_carve_at)
              #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
            let midBs ← mkAppM ``List.take #[mkNatLit wantWidth, ← mkAppM ``List.drop #[mkNatLit relOff, bs]]
            let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs]))
              (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq midBs)
                (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit (relOff + wantWidth), bs])))
            pure (carved, h)
        else
          let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
          let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat (relOff + wantWidth))
          let hend := mkCanonOffsetEq base addrEnd rootB rootB offB
            (offB + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) hB hEndC
          let h := mkAppN (mkConst ``VDec.IR.ptsTo_carve_at)
            #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
          let midBs ← mkAppM ``List.take #[mkNatLit wantWidth, ← mkAppM ``List.drop #[mkNatLit relOff, bs]]
          let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs]))
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq midBs)
              (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit (relOff + wantWidth), bs])))
          pure (carved, h)
      let newP := mkSepConj carved frameR
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) atom carved frameR hCarve
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj atom frameR) newP hent hMono
      return ← applyConseqCarve newP hFull
  -- 3. Overlapping store straddling two adjacent writable atoms
  if let some (s1, s2, relOff, rootT, offT, hT) ← findStraddlingPair? atoms targetAddr wantWidth then
    let (frameR, hentPair) ← pullPairAtomsEnt P s1.atom s2.atom
    let pairExpr := mkSepConj s1.atom s2.atom
    let hentGrouped := mkApp5 (mkConst ``AtomSep.Entails.trans) P
      (mkSepConj s1.atom (mkSepConj s2.atom frameR)) (mkSepConj pairExpr frameR) hentPair
      (mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj s1.atom (mkSepConj s2.atom frameR))
        (mkSepConj pairExpr frameR)
        (mkEqSymm sepPropTy (mkSepConj pairExpr frameR)
          (mkSepConj s1.atom (mkSepConj s2.atom frameR))
          (mkApp3 (mkConst ``AtomSep.sepConj_assoc) s1.atom s2.atom frameR)))
    let len1 := s1.kind.len
    let len2 := s2.kind.len
    let total := len1 + len2
    let htail0 := mkCanonOffsetEq s1.base s2.base s1.root s2.root s1.off s2.off len1 s1.hCanon s2.hCanon
    let mkTailEqForBs (bs : Expr) (hLen : Expr) : MetaM Expr := do
      let f := Expr.lam `k (mkConst ``Nat)
        (← mkAppM ``HAdd.hAdd #[s1.base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (.bvar 0)]) .default
      let hCongr := mkApp6 (mkConst ``congrArg [Level.one, Level.one]) (mkConst ``Nat) bv64Ty
        (← mkAppM ``List.length #[bs]) (mkNatLit len1) f hLen
      let lhsAddr ← mkAppM ``HAdd.hAdd #[s1.base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (← mkAppM ``List.length #[bs])]
      let midAddr ← mkAppM ``HAdd.hAdd #[s1.base, mkBv64OfNat len1]
      return mkEqTrans bv64Ty lhsAddr midAddr s2.base hCongr htail0
    let mkNatProofWithLens (propTy : Expr) (lenPrfs : List (Expr × Expr)) : TacticM (Option Expr) := do
      if let some p ← proveNatProp? propTy then return some p
      let mvar ← mkFreshExprSyntheticOpaqueMVar propTy
      let saved ← Tactic.saveState
      try
        let savedGoals ← getGoals
        let mut g := mvar.mvarId!
        for (ty, lp) in lenPrfs do
          let nm ← mkFreshUserName `hl
          let g1 ← g.assert nm ty lp
          let (_, g2) ← g1.intro1P
          g := g2
        setGoals [g]
        evalTactic (← `(tactic| omega))
        let rem ← getGoals
        setGoals savedGoals
        if rem.isEmpty then
          let prf ← instantiateMVars mvar
          if !(← hasAssignableMVar prf) then
            return some prf
        saved.restore
        return none
      catch _ =>
        saved.restore
        return none
    match s1.kind, s2.kind with
    | .uninit _, .uninit _ =>
      let hk := mkEqRefl (mkConst ``Nat) (mkNatLit total)
      let hMerge := mkAppN (mkConst ``VDec.IR.ptsToUninit_merge_at)
        #[s1.base, s2.base, mkNatLit len1, mkNatLit len2, mkNatLit total, hk, htail0]
      let mergedAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit total)
      let newP := mkSepConj mergedAtom frameR
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) pairExpr mergedAtom frameR hMerge
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj pairExpr frameR) newP
        hentGrouped hMono
      let _ ← applyConseqCarve newP hFull
      if relOff == 0 && wantWidth == total then
        return true
      return ← tryCarveForStore targetAddr wantWidth
    | .init bs1 _, .uninit rem =>
      if let some hLen1 ← proveListLenEq? bs1 len1 then
        let l1Pair := (← mkEq (← mkAppM ``List.length #[bs1]) (mkNatLit len1), hLen1)
        let htail ← mkTailEqForBs bs1 hLen1
        let (carved?, hBupd?) ←
          if relOff == 0 && wantWidth == total then
            let htotTy ← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem]) (mkNatLit wantWidth)
            match ← mkNatProofWithLens htotTy [l1Pair] with
            | some htot =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_uninit_carve_exact_at)
                #[s1.base, s2.base, bs1, mkNatLit rem, mkNatLit wantWidth, htail, htot]
              pure (some (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth)), some h)
            | none => pure (none, none)
          else if relOff == 0 then
            let tailRem := total - wantWidth
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat wantWidth)
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat wantWidth) wantWidth s1.hCanon hEndC
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], mkNatLit wantWidth]
            let hbTy ← mkAppM ``LE.le #[mkNatLit wantWidth, ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem]]
            let hrTy ← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem], mkNatLit wantWidth]) (mkNatLit tailRem)
            match ← mkNatProofWithLens hsTy [l1Pair], ← mkNatProofWithLens hbTy [l1Pair], ← mkNatProofWithLens hrTy [l1Pair] with
            | some hs, some hb, some hr =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_uninit_carve_prefix_at)
                #[s1.base, s2.base, addrEnd, bs1, mkNatLit rem, mkNatLit wantWidth, mkNatLit tailRem,
                  htail, hend, hs, hb, hr]
              let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth))
                (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrEnd (mkNatLit tailRem))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else if relOff + wantWidth == total then
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, ← mkAppM ``List.length #[bs1]]
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let htTy ← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth])
              (← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem])
            match ← mkNatProofWithLens hoTy [l1Pair], ← mkNatProofWithLens hsTy [l1Pair], ← mkNatProofWithLens htTy [l1Pair] with
            | some ho, some hs, some ht =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_uninit_carve_suffix_at)
                #[s1.base, s2.base, targetAddr, bs1, mkNatLit rem, mkNatLit relOff, mkNatLit wantWidth,
                  htail, hmid, ho, hs, ht]
              let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) s1.base fullConst (← mkAppM ``List.take #[mkNatLit relOff, bs1]))
                (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else
            let tailRem := total - relOff - wantWidth
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat (relOff + wantWidth))
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) s1.hCanon hEndC
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, ← mkAppM ``List.length #[bs1]]
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let hbTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth],
              ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem]]
            let hrTy ← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], mkNatLit rem], mkNatLit relOff], mkNatLit wantWidth])
              (mkNatLit tailRem)
            match ← mkNatProofWithLens hoTy [l1Pair], ← mkNatProofWithLens hsTy [l1Pair],
                  ← mkNatProofWithLens hbTy [l1Pair], ← mkNatProofWithLens hrTy [l1Pair] with
            | some ho, some hs, some hb, some hr =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_uninit_carve_at)
                #[s1.base, s2.base, targetAddr, addrEnd, bs1, mkNatLit rem, mkNatLit relOff,
                  mkNatLit wantWidth, mkNatLit tailRem, htail, hmid, hend, ho, hs, hb, hr]
              let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) s1.base fullConst (← mkAppM ``List.take #[mkNatLit relOff, bs1]))
                (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
                  (mkApp2 (mkConst ``AtomSep.ptsToUninit) addrEnd (mkNatLit tailRem)))
              pure (some carved, some h)
            | _, _, _, _ => pure (none, none)
        if let (some carved, some hBupd) := (carved?, hBupd?) then
          let newP := mkSepConj carved frameR
          let bupdCarved := mkApp (mkConst ``AtomSep.bupd) carved
          let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) pairExpr bupdCarved frameR hBupd
          let hFrame := mkApp2 (mkConst ``AtomSep.bupd_frame_r) carved frameR
          let hStep := mkApp5 (mkConst ``AtomSep.Entails.trans) (mkSepConj pairExpr frameR)
            (mkSepConj bupdCarved frameR) (mkApp (mkConst ``AtomSep.bupd) newP) hMono hFrame
          let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj pairExpr frameR)
            (mkApp (mkConst ``AtomSep.bupd) newP) hentGrouped hStep
          return ← applyBupdCarve newP hFull
    | .init bs1 _, .init bs2 _ =>
      if let (some hLen1, some hLen2) := (← proveListLenEq? bs1 len1, ← proveListLenEq? bs2 len2) then
        let l1Pair := (← mkEq (← mkAppM ``List.length #[bs1]) (mkNatLit len1), hLen1)
        let l2Pair := (← mkEq (← mkAppM ``List.length #[bs2]) (mkNatLit len2), hLen2)
        let htail ← mkTailEqForBs bs1 hLen1
        let k2 := relOff + wantWidth - len1
        let (carved?, hBupd?) ←
          if relOff == 0 && wantWidth == total then
            let htotTy ← mkEq (← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], ← mkAppM ``List.length #[bs2]]) (mkNatLit wantWidth)
            match ← mkNatProofWithLens htotTy [l1Pair, l2Pair] with
            | some htot =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_ptsTo_carve_exact_at)
                #[s1.base, s2.base, bs1, bs2, mkNatLit wantWidth, htail, htot]
              pure (some (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth)), some h)
            | none => pure (none, none)
          else if relOff == 0 then
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat wantWidth)
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat wantWidth) wantWidth s1.hCanon hEndC
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], mkNatLit wantWidth]
            let hbTy ← mkAppM ``LE.le #[mkNatLit wantWidth, ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], ← mkAppM ``List.length #[bs2]]]
            let hk2Ty ← mkEq (← mkAppM ``HSub.hSub #[mkNatLit wantWidth, ← mkAppM ``List.length #[bs1]]) (mkNatLit k2)
            match ← mkNatProofWithLens hsTy [l1Pair], ← mkNatProofWithLens hbTy [l1Pair, l2Pair], ← mkNatProofWithLens hk2Ty [l1Pair] with
            | some hs, some hb, some hk2 =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_ptsTo_carve_prefix_at)
                #[s1.base, s2.base, addrEnd, bs1, bs2, mkNatLit wantWidth, mkNatLit k2,
                  htail, hend, hs, hb, hk2]
              let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth))
                (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd fullConst (← mkAppM ``List.drop #[mkNatLit k2, bs2]))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else if relOff + wantWidth == total then
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, ← mkAppM ``List.length #[bs1]]
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let htTy ← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth])
              (← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], ← mkAppM ``List.length #[bs2]])
            match ← mkNatProofWithLens hoTy [l1Pair], ← mkNatProofWithLens hsTy [l1Pair], ← mkNatProofWithLens htTy [l1Pair, l2Pair] with
            | some ho, some hs, some ht =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_ptsTo_carve_suffix_at)
                #[s1.base, s2.base, targetAddr, bs1, bs2, mkNatLit relOff, mkNatLit wantWidth,
                  htail, hmid, ho, hs, ht]
              let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) s1.base fullConst (← mkAppM ``List.take #[mkNatLit relOff, bs1]))
                (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat (relOff + wantWidth))
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) s1.hCanon hEndC
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, ← mkAppM ``List.length #[bs1]]
            let hsTy ← mkAppM ``LE.le #[← mkAppM ``List.length #[bs1], ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let hbTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth],
              ← mkAppM ``HAdd.hAdd #[← mkAppM ``List.length #[bs1], ← mkAppM ``List.length #[bs2]]]
            let hk2Ty ← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth], ← mkAppM ``List.length #[bs1]])
              (mkNatLit k2)
            match ← mkNatProofWithLens hoTy [l1Pair], ← mkNatProofWithLens hsTy [l1Pair],
                  ← mkNatProofWithLens hbTy [l1Pair, l2Pair], ← mkNatProofWithLens hk2Ty [l1Pair] with
            | some ho, some hs, some hb, some hk2 =>
              let h := mkAppN (mkConst ``VDec.IR.ptsTo_overlap_ptsTo_carve_at)
                #[s1.base, s2.base, targetAddr, addrEnd, bs1, bs2, mkNatLit relOff,
                  mkNatLit wantWidth, mkNatLit k2, htail, hmid, hend, ho, hs, hb, hk2]
              let carved := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) s1.base fullConst (← mkAppM ``List.take #[mkNatLit relOff, bs1]))
                (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
                  (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd fullConst (← mkAppM ``List.drop #[mkNatLit k2, bs2])))
              pure (some carved, some h)
            | _, _, _, _ => pure (none, none)
        if let (some carved, some hBupd) := (carved?, hBupd?) then
          let newP := mkSepConj carved frameR
          let bupdCarved := mkApp (mkConst ``AtomSep.bupd) carved
          let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) pairExpr bupdCarved frameR hBupd
          let hFrame := mkApp2 (mkConst ``AtomSep.bupd_frame_r) carved frameR
          let hStep := mkApp5 (mkConst ``AtomSep.Entails.trans) (mkSepConj pairExpr frameR)
            (mkSepConj bupdCarved frameR) (mkApp (mkConst ``AtomSep.bupd) newP) hMono hFrame
          let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj pairExpr frameR)
            (mkApp (mkConst ``AtomSep.bupd) newP) hentGrouped hStep
          return ← applyBupdCarve newP hFull
    | .uninit m, .init bs2 _ =>
      if let some hLen2 ← proveListLenEq? bs2 len2 then
        let l2Pair := (← mkEq (← mkAppM ``List.length #[bs2]) (mkNatLit len2), hLen2)
        let k2 := relOff + wantWidth - m
        let (carved?, hBupd?) ←
          if relOff == 0 && wantWidth == total then
            let htotTy ← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit m, ← mkAppM ``List.length #[bs2]]) (mkNatLit wantWidth)
            match ← mkNatProofWithLens htotTy [l2Pair] with
            | some htot =>
              let h := mkAppN (mkConst ``VDec.IR.uninit_overlap_ptsTo_carve_exact_at)
                #[s1.base, s2.base, mkNatLit m, mkNatLit wantWidth, bs2, htail0, htot]
              pure (some (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth)), some h)
            | none => pure (none, none)
          else if relOff == 0 then
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat wantWidth)
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat wantWidth) wantWidth s1.hCanon hEndC
            let hsTy ← mkAppM ``LE.le #[mkNatLit m, mkNatLit wantWidth]
            let hbTy ← mkAppM ``LE.le #[mkNatLit wantWidth, ← mkAppM ``HAdd.hAdd #[mkNatLit m, ← mkAppM ``List.length #[bs2]]]
            let hk2Ty ← mkEq (← mkAppM ``HSub.hSub #[mkNatLit wantWidth, mkNatLit m]) (mkNatLit k2)
            match ← mkNatProofWithLens hsTy [], ← mkNatProofWithLens hbTy [l2Pair], ← mkNatProofWithLens hk2Ty [] with
            | some hs, some hb, some hk2 =>
              let h := mkAppN (mkConst ``VDec.IR.uninit_overlap_ptsTo_carve_prefix_at)
                #[s1.base, s2.base, addrEnd, mkNatLit m, mkNatLit wantWidth, mkNatLit k2, bs2,
                  htail0, hend, hs, hb, hk2]
              let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit wantWidth))
                (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd fullConst (← mkAppM ``List.drop #[mkNatLit k2, bs2]))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else if relOff + wantWidth == total then
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, mkNatLit m]
            let hsTy ← mkAppM ``LE.le #[mkNatLit m, ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let htTy ← mkEq (← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth])
              (← mkAppM ``HAdd.hAdd #[mkNatLit m, ← mkAppM ``List.length #[bs2]])
            match ← mkNatProofWithLens hoTy [], ← mkNatProofWithLens hsTy [], ← mkNatProofWithLens htTy [l2Pair] with
            | some ho, some hs, some ht =>
              let h := mkAppN (mkConst ``VDec.IR.uninit_overlap_ptsTo_carve_suffix_at)
                #[s1.base, s2.base, targetAddr, mkNatLit m, mkNatLit relOff, mkNatLit wantWidth, bs2,
                  htail0, hmid, ho, hs, ht]
              let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit relOff))
                (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
              pure (some carved, some h)
            | _, _, _ => pure (none, none)
          else
            let hmid := mkCanonOffsetEq s1.base targetAddr s1.root rootT s1.off offT relOff s1.hCanon hT
            let (addrEnd, hEndC) ← mkFlatAddrFromCanon s1.root (s1.off + UInt64.ofNat (relOff + wantWidth))
            let hend := mkCanonOffsetEq s1.base addrEnd s1.root s1.root s1.off
              (s1.off + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) s1.hCanon hEndC
            let hoTy ← mkAppM ``LE.le #[mkNatLit relOff, mkNatLit m]
            let hsTy ← mkAppM ``LE.le #[mkNatLit m, ← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth]]
            let hbTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth],
              ← mkAppM ``HAdd.hAdd #[mkNatLit m, ← mkAppM ``List.length #[bs2]]]
            let hk2Ty ← mkEq (← mkAppM ``HSub.hSub #[← mkAppM ``HAdd.hAdd #[mkNatLit relOff, mkNatLit wantWidth], mkNatLit m])
              (mkNatLit k2)
            match ← mkNatProofWithLens hoTy [], ← mkNatProofWithLens hsTy [],
                  ← mkNatProofWithLens hbTy [l2Pair], ← mkNatProofWithLens hk2Ty [] with
            | some ho, some hs, some hb, some hk2 =>
              let h := mkAppN (mkConst ``VDec.IR.uninit_overlap_ptsTo_carve_at)
                #[s1.base, s2.base, targetAddr, addrEnd, mkNatLit m, mkNatLit relOff,
                  mkNatLit wantWidth, mkNatLit k2, bs2, htail0, hmid, hend, ho, hs, hb, hk2]
              let carved := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) s1.base (mkNatLit relOff))
                (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) targetAddr (mkNatLit wantWidth))
                  (mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd fullConst (← mkAppM ``List.drop #[mkNatLit k2, bs2])))
              pure (some carved, some h)
            | _, _, _, _ => pure (none, none)
        if let (some carved, some hBupd) := (carved?, hBupd?) then
          let newP := mkSepConj carved frameR
          let bupdCarved := mkApp (mkConst ``AtomSep.bupd) carved
          let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) pairExpr bupdCarved frameR hBupd
          let hFrame := mkApp2 (mkConst ``AtomSep.bupd_frame_r) carved frameR
          let hStep := mkApp5 (mkConst ``AtomSep.Entails.trans) (mkSepConj pairExpr frameR)
            (mkSepConj bupdCarved frameR) (mkApp (mkConst ``AtomSep.bupd) newP) hMono hFrame
          let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj pairExpr frameR)
            (mkApp (mkConst ``AtomSep.bupd) newP) hentGrouped hStep
          return ← applyBupdCarve newP hFull
  return false

/-- Match `(word128OfBytesLE (bs.take 16) 0, word128OfBytesLE (bs.drop 16) 0)` for 32B `loadPairQ`
    → `storePairQ` copy recognition. -/
private def matchPairQCopySource? (v1 v2 : Expr) : MetaM (Option Expr) := do
  let v1 := v1.cleanupAnnotations
  let v2 := v2.cleanupAnnotations
  if !v1.isAppOfArity ``Arm64.word128OfBytesLE 2 || !v2.isAppOfArity ``Arm64.word128OfBytesLE 2 then
    return none
  if getNatLit? (v1.getArg! 1) != some 0 || getNatLit? (v2.getArg! 1) != some 0 then
    return none
  let a1 := (v1.getArg! 0).cleanupAnnotations
  let a2 := (v2.getArg! 0).cleanupAnnotations
  if !a1.isAppOfArity ``List.take 3 || !a2.isAppOfArity ``List.drop 3 then
    return none
  if getNatLit? (a1.getArg! 1) != some 16 || getNatLit? (a2.getArg! 1) != some 16 then
    return none
  let bs1 := a1.getArg! 2
  let bs2 := a2.getArg! 2
  if ← withReducible (isDefEq bs1 bs2) then
    return some bs1
  return none

/-- Core single-step engine for `ir_step_mem`: steps leading `.pure` ops, or steps one scalar
    load / store / pair-load / pair-store / 128-bit Q load / Q store by automatically scanning `P`,
    proving `haddr`, pulling the matched cell(s), carving larger/straddling ranges when needed,
    and reducing following `.pure` ops. -/
private partial def stepMemCore (allowCarve : Bool := true) : TacticM Unit := do
  if ← stepLeadingPureOps then
    return
  let mvarId ← getMainGoal
  let tgt0 := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
  let tgt ← if tgt0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgt0 else whnfR tgt0
  let tgt := tgt.cleanupAnnotations
  if !tgt.isAppOfArity ``VDec.IR.wpOps 6 then
    throwError "ir_step_mem: goal is not a `wpOps` judgment"
  let callees := tgt.getArg! 0
  let ab := tgt.getArg! 1
  let ops0 := (tgt.getArg! 2).cleanupAnnotations
  let ops ← if ops0.isAppOfArity ``List.cons 3 then pure ops0 else whnf ops0
  let ops := ops.cleanupAnnotations
  let env := tgt.getArg! 3
  let P := tgt.getArg! 4
  let k := tgt.getArg! 5
  if !ops.isAppOfArity ``List.cons 3 then
    throwError "ir_step_mem: empty operation list"
  let op0 := (ops.getArg! 1).cleanupAnnotations
  let isKnownOp (e : Expr) : Bool :=
    e.isAppOf ``VDec.IR.Op.load || e.isAppOf ``VDec.IR.Op.loadPair64 ||
    e.isAppOf ``VDec.IR.Op.store || e.isAppOf ``VDec.IR.Op.storePair64 ||
    e.isAppOf ``VDec.IR.Op.loadD || e.isAppOf ``VDec.IR.Op.storeD ||
    e.isAppOf ``VDec.IR.Op.loadQ || e.isAppOf ``VDec.IR.Op.storeQ ||
    e.isAppOf ``VDec.IR.Op.loadPairQ || e.isAppOf ``VDec.IR.Op.storePairQ ||
    e.isAppOf ``VDec.IR.Op.loadVecN || e.isAppOf ``VDec.IR.Op.storeVecN ||
    e.isAppOf ``VDec.IR.Op.pure
  let op ← if isKnownOp op0 then pure op0 else whnf op0
  let op := op.cleanupAnnotations
  let rest := ops.getArg! 2
  let atoms := collectSepAtoms P
  let fullConst := mkConst ``AtomSep.Dfrac.full
  let tryLoadCarve (targetAddr : Expr) (wantWidth : Nat) : TacticM Bool := do
    if !allowCarve then return false
    let some (_, origAtom, base, dq, bs, cap, relOff, rootB, offB, hB, rootT, offT, hT) ←
        findContainingPtsTo? atoms targetAddr wantWidth false | return false
    let some hbnd ← proveListLenGe? bs (relOff + wantWidth) (some cap) | return false
    let (frameR, hent) ← pullSingleAtomEnt P origAtom
    let (carved, pieces, hCarve, hRemerge) ←
      if relOff == 0 then
        let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat wantWidth)
        let hend := mkCanonOffsetEq base addrEnd rootB rootB offB (offB + UInt64.ofNat wantWidth)
          wantWidth hB hEndC
        let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit wantWidth, bs])
        let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit wantWidth, bs])
        let hc := mkAppN (mkConst ``VDec.IR.ptsTo_carve_prefix_at)
          #[base, addrEnd, dq, bs, mkNatLit wantWidth, hend, hbnd]
        let hr := mkAppN (mkConst ``VDec.IR.ptsTo_remerge_prefix_at)
          #[base, addrEnd, dq, bs, mkNatLit wantWidth, hend, hbnd]
        pure (mkSepConj p1 p2, [p1, p2], hc, hr)
      else if relOff + wantWidth == cap then
        if let some hoff ← proveListLenGe? bs relOff (some cap) then
          let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
          let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs])
          let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq (← mkAppM ``List.drop #[mkNatLit relOff, bs])
          let hc := mkAppN (mkConst ``VDec.IR.ptsTo_carve_suffix_at)
            #[base, targetAddr, dq, bs, mkNatLit relOff, hmid, hoff]
          let hr := mkAppN (mkConst ``VDec.IR.ptsTo_remerge_suffix_at)
            #[base, targetAddr, dq, bs, mkNatLit relOff, hmid, hoff]
          pure (mkSepConj p1 p2, [p1, p2], hc, hr)
        else
          let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
          let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat (relOff + wantWidth))
          let hend := mkCanonOffsetEq base addrEnd rootB rootB offB
            (offB + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) hB hEndC
          let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs])
          let midBs ← mkAppM ``List.take #[mkNatLit wantWidth, ← mkAppM ``List.drop #[mkNatLit relOff, bs]]
          let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq midBs
          let p3 := mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit (relOff + wantWidth), bs])
          let hc := mkAppN (mkConst ``VDec.IR.ptsTo_carve_at)
            #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
          let hr := mkAppN (mkConst ``VDec.IR.ptsTo_remerge_at)
            #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
          pure (mkSepConj p1 (mkSepConj p2 p3), [p1, p2, p3], hc, hr)
      else
        let hmid := mkCanonOffsetEq base targetAddr rootB rootT offB offT relOff hB hT
        let (addrEnd, hEndC) ← mkFlatAddrFromCanon rootB (offB + UInt64.ofNat (relOff + wantWidth))
        let hend := mkCanonOffsetEq base addrEnd rootB rootB offB
          (offB + UInt64.ofNat (relOff + wantWidth)) (relOff + wantWidth) hB hEndC
        let p1 := mkApp3 (mkConst ``AtomSep.ptsTo) base dq (← mkAppM ``List.take #[mkNatLit relOff, bs])
        let midBs ← mkAppM ``List.take #[mkNatLit wantWidth, ← mkAppM ``List.drop #[mkNatLit relOff, bs]]
        let p2 := mkApp3 (mkConst ``AtomSep.ptsTo) targetAddr dq midBs
        let p3 := mkApp3 (mkConst ``AtomSep.ptsTo) addrEnd dq (← mkAppM ``List.drop #[mkNatLit (relOff + wantWidth), bs])
        let hc := mkAppN (mkConst ``VDec.IR.ptsTo_carve_at)
          #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
        let hr := mkAppN (mkConst ``VDec.IR.ptsTo_remerge_at)
          #[base, targetAddr, addrEnd, dq, bs, mkNatLit relOff, mkNatLit wantWidth, hmid, hend, hbnd]
        pure (mkSepConj p1 (mkSepConj p2 p3), [p1, p2, p3], hc, hr)
    let saved ← Tactic.saveState
    try
      let carvedP := mkSepConj carved frameR
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) origAtom carved frameR hCarve
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj origAtom frameR) carvedP hent hMono
      let carvedMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env carvedP k)
      mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps.conseq)
        #[callees, ab, ops, env, P, carvedP, k, hFull, carvedMVar])
      setGoals [carvedMVar.mvarId!]
      stepMemCore false
      -- Re-merge carved pieces back into `origAtom` so read-only loads leave `P` unfragmented.
      let gAfter ← getMainGoal
      gAfter.withContext do
        let tgtA0 := (← instantiateMVars (← gAfter.getType)).cleanupAnnotations
        let tgtA ← if tgtA0.isAppOfArity ``VDec.IR.wpOps 6 then pure tgtA0 else whnfR tgtA0
        let tgtA := tgtA.cleanupAnnotations
        if tgtA.isAppOfArity ``VDec.IR.wpOps 6 then
          let calleesA := tgtA.getArg! 0
          let abA := tgtA.getArg! 1
          let opsA := tgtA.getArg! 2
          let envA := tgtA.getArg! 3
          let PA := tgtA.getArg! 4
          let kA := tgtA.getArg! 5
          let (matchedPieces, frameRA, hPullEq) ← pullAtomListEq PA pieces
          let mergedP := mkSepConj origAtom frameRA
          let hPullEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) PA (mkSepConj matchedPieces frameRA) hPullEq
          let hMonoR := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) matchedPieces origAtom frameRA hRemerge
          let hFullR := mkApp5 (mkConst ``AtomSep.Entails.trans) PA (mkSepConj matchedPieces frameRA)
            mergedP hPullEnt hMonoR
          let mergedMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp6 (mkConst ``VDec.IR.wpOps) calleesA abA opsA envA mergedP kA)
          gAfter.assign (mkAppN (mkConst ``VDec.IR.wpOps.conseq)
            #[calleesA, abA, opsA, envA, PA, mergedP, kA, hFullR, mergedMVar])
          setGoals [mergedMVar.mvarId!]
      return true
    catch _ =>
      saved.restore
      return false
  let tryStoreCarve (targetAddr : Expr) (wantWidth : Nat) : TacticM Bool := do
    if !allowCarve then return false
    let saved ← Tactic.saveState
    try
      if ← tryCarveForStore targetAddr wantWidth then
        stepMemCore false
        return true
      saved.restore
      return false
    catch _ =>
      saved.restore
      return false
  -- 1. Scalar loads: `.load w signed out64 addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.load 4 then
    let w := (op.getArg! 0).cleanupAnnotations
    let signed := (op.getArg! 1).cleanupAnnotations
    let out64 := (op.getArg! 2).cleanupAnnotations
    let addrIdx := op.getArg! 3
    let targetAddr ← extractEnvAddr env addrIdx
    let stepSingleLoad (ptsToName thmName : Name) (mkPushVal : Expr → Expr) : TacticM Bool := do
      let cands ← collectScalarCells atoms ptsToName false
      let some (_, cellAddr, (atom, dq, v), haddr) ← findMatchingCell targetAddr cands
        | return false
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ptsToName) cellAddr dq v) frameR
      commitWpStep mvarId callees ab rest (mkEnvCons (mkPushVal v) env) newP k fun nextMVar =>
        mkAppN (mkConst thmName)
          #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, v, k, haddr, hent, nextMVar]
      return true
    let stepPtsToByteLoad (thmName : Name) (mkPushVal : Expr → Expr) : TacticM Bool := do
      let cands ← collectPtsToSingletonCells atoms false
      let some (_, cellAddr, (atom, dq, b), haddr) ← findMatchingCell targetAddr cands
        | return false
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let bList := mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty b
        (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty)
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bList) frameR
      commitWpStep mvarId callees ab rest (mkEnvCons (mkPushVal b) env) newP k fun nextMVar =>
        mkAppN (mkConst thmName)
          #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, b, k, haddr, hent, nextMVar]
      return true
    -- 1a. `.load .X64 false true`: `ptsToU64` (arbitrary `dq`) OR adjacent `ptsToU32` pair
    if w.isConstOf ``Arm64.MemWidth.X64 && signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.true then
      if ← stepSingleLoad ``AtomSep.ptsToU64 ``VDec.IR.wpOps_load64_dq_at
          (mkApp (mkConst ``VDec.IR.Val.i64)) then
        return
      let u32Cands ← collectScalarCells atoms ``AtomSep.ptsToU32 false
      if let some (idx1, cellAddr1, (atom1, dq1, v1), haddr1) ← findMatchingCell targetAddr u32Cands then
        let target2 ← mkBv64AddConst cellAddr1 4
        let mut cands2 : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
        for c in u32Cands do
          if c.1 != idx1 && (← withReducible (isDefEq dq1 c.2.2.2.1)) then
            cands2 := cands2.push c
        if let some (_, cellAddr2, (atom2, _, v2), haddr2) ← findMatchingCell target2 cands2 then
          let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
          let packed ← mkAppM ``HOr.hOr #[mkZextTo 32 64 v1,
            ← mkAppM ``HShiftLeft.hShiftLeft #[mkZextTo 32 64 v2, mkNatLit 32]]
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU32) cellAddr1 dq1 v1)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU32) cellAddr2 dq1 v2) frameR)
          commitWpStep mvarId callees ab rest
            (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.i64) packed) env) newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_loadPair32_as64_pair)
              #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, cellAddr2, dq1, v1, v2, k,
                haddr1, haddr2, hent, nextMVar]
          return
    -- 1b–1d. `.load {.W32, .H16, .B8} false false`
    if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.false then
      if w.isConstOf ``Arm64.MemWidth.W32 then
        if ← stepSingleLoad ``AtomSep.ptsToU32 ``VDec.IR.wpOps_load32_u32_at
            (mkApp (mkConst ``VDec.IR.Val.i32)) then return
      else if w.isConstOf ``Arm64.MemWidth.H16 then
        if ← stepSingleLoad ``AtomSep.ptsToU16 ``VDec.IR.wpOps_load16_u32_at
            (fun v => mkApp (mkConst ``VDec.IR.Val.i32) (mkZextTo 16 32 v)) then return
      else if w.isConstOf ``Arm64.MemWidth.B8 then
        if ← stepSingleLoad ``AtomSep.ptsToU8 ``VDec.IR.wpOps_load8_u32_at
            (fun v => mkApp (mkConst ``VDec.IR.Val.i32) (mkZextTo 8 32 v)) then return
        if ← stepPtsToByteLoad ``VDec.IR.wpOps_load8_u32_ptsTo_at
            (fun b => mkApp (mkConst ``VDec.IR.Val.i32) (mkZextTo 8 32 b)) then return
    -- 1d'. `.load .B8 false true` (unsigned byte zero-extended to 64 bits)
    if signed.isConstOf ``Bool.false && out64.isConstOf ``Bool.true &&
        w.isConstOf ``Arm64.MemWidth.B8 then
      if ← stepSingleLoad ``AtomSep.ptsToU8 ``VDec.IR.wpOps_load8_u64_at
          (fun v => mkApp (mkConst ``VDec.IR.Val.i64) (mkZextTo 8 64 v)) then return
      if ← stepPtsToByteLoad ``VDec.IR.wpOps_load8_u64_ptsTo_at
          (fun b => mkApp (mkConst ``VDec.IR.Val.i64) (mkZextTo 8 64 b)) then return
    -- 1e–1i. Signed scalar loads `.load {.W32, .H16, .B8} true {true, false}`
    if signed.isConstOf ``Bool.true then
      if out64.isConstOf ``Bool.true then
        if w.isConstOf ``Arm64.MemWidth.W32 then
          if ← stepSingleLoad ``AtomSep.ptsToU32 ``VDec.IR.wpOps_load32_s64_at
              (fun v => mkApp (mkConst ``VDec.IR.Val.i64) (mkSextTo 32 64 v)) then return
        else if w.isConstOf ``Arm64.MemWidth.H16 then
          if ← stepSingleLoad ``AtomSep.ptsToU16 ``VDec.IR.wpOps_load16_s64_at
              (fun v => mkApp (mkConst ``VDec.IR.Val.i64) (mkSextTo 16 64 v)) then return
        else if w.isConstOf ``Arm64.MemWidth.B8 then
          if ← stepSingleLoad ``AtomSep.ptsToU8 ``VDec.IR.wpOps_load8_s64_at
              (fun v => mkApp (mkConst ``VDec.IR.Val.i64) (mkSextTo 8 64 v)) then return
          if ← stepPtsToByteLoad ``VDec.IR.wpOps_load8_s64_ptsTo_at
              (fun b => mkApp (mkConst ``VDec.IR.Val.i64) (mkSextTo 8 64 b)) then return
      else if out64.isConstOf ``Bool.false then
        if w.isConstOf ``Arm64.MemWidth.H16 then
          if ← stepSingleLoad ``AtomSep.ptsToU16 ``VDec.IR.wpOps_load16_s32_at
              (fun v => mkApp (mkConst ``VDec.IR.Val.i32) (mkSextTo 16 32 v)) then return
        else if w.isConstOf ``Arm64.MemWidth.B8 then
          if ← stepSingleLoad ``AtomSep.ptsToU8 ``VDec.IR.wpOps_load8_s32_at
              (fun v => mkApp (mkConst ``VDec.IR.Val.i32) (mkSextTo 8 32 v)) then return
          if ← stepPtsToByteLoad ``VDec.IR.wpOps_load8_s32_ptsTo_at
              (fun b => mkApp (mkConst ``VDec.IR.Val.i32) (mkSextTo 8 32 b)) then return
    -- 1j. Exact-width `ptsTo addr dq bs` fallback for any scalar `.load`
    if let some bw := memWidthBytes? w then
      let ptsToCands ← collectPtsToCells atoms false
      if let some (_, cellAddr, (atom, dq, bs), haddr) ← findMatchingCell targetAddr ptsToCands then
        if let some hlen ← proveListLenEq? bs bw then
          let (frameR, hent) ← pullSingleAtomEnt P atom
          let rawDec := mkApp4 (mkConst ``VDec.IR.decodeLoadVal) w signed out64 bs
          let thms ← getOrBuildCachedSimpThms decodeLoadValSimpThmsCache #[``VDec.IR.decodeLoadVal] #[]
          let ctx ← mkIrSimpCtxFromThms thms
          let (decRes, _) ← Meta.simp rawDec ctx #[]
          let vExpr := decRes.expr
          let hvPrf := decRes.proof?.getD (mkEqRefl valTy vExpr)
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bs) frameR
          commitWpStep mvarId callees ab rest (mkEnvCons vExpr env) newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_load_ptsTo_at)
              #[callees, ab, w, signed, out64, addrIdx, rest, env, P, frameR, cellAddr, dq, bs,
                vExpr, k, haddr, hlen, hvPrf, hent, nextMVar]
          return
      if ← tryLoadCarve targetAddr bw then return
    throwError "ir_step_mem: no matching scalar load cell at {targetAddr}"
  -- 2. 128-bit pair load: `.loadPair64 addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadPair64 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvAddr env addrIdx
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 false
    if let some (idx1, cellAddr1, (atom1, dq1, v1), haddr1) ← findMatchingCell targetAddr u64Cands then
      let target2 ← mkBv64AddConst cellAddr1 8
      let mut cands2 : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
      for c in u64Cands do
        if c.1 != idx1 && (← withReducible (isDefEq dq1 c.2.2.2.1)) then
          cands2 := cands2.push c
      if let some (_, cellAddr2, (atom2, _, v2), haddr2) ← findMatchingCell target2 cands2 then
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.i64) v2)
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.i64) v1) env)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 dq1 v1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 dq1 v2) frameR)
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadPair64_pair)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, cellAddr2, dq1, v1, v2, k,
              haddr1, haddr2, hent, nextMVar]
        return
    let ptsToCands ← collectPtsToCells atoms false
    if let some (_, cellAddr, (atom, dq, bs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? bs 16 then
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let w1 := mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 0)
        let w2 := mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 8)
        let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.i64) w2)
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.i64) w1) env)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bs) frameR
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadPair64_ptsTo_at)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, bs, k,
              haddr, hlen, hent, nextMVar]
        return
    if ← tryLoadCarve targetAddr 16 then return
    throwError "ir_step_mem: no matching `ptsToU64` pair at {targetAddr}"
  -- 3. Scalar stores: `.store w addrIdx valIdx`
  if op.isAppOfArity ``VDec.IR.Op.store 3 then
    let w := (op.getArg! 0).cleanupAnnotations
    let addrIdx := op.getArg! 1
    let valIdx := op.getArg! 2
    let targetAddr ← extractEnvAddr env addrIdx
    let stepSingleStore (ptsToName thmName : Name) (valTyE : Expr) (projName : Name)
        (truncTo? : Option Nat := none) : TacticM Bool := do
      let cands ← collectScalarCells atoms ptsToName true
      let some (_, cellAddr, (atom, _, oldV), haddr) ← findMatchingCell targetAddr cands
        | return false
      let (newV, hval) ← extractStoreVal env valIdx projName valTyE truncTo?
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ptsToName) cellAddr fullConst newV) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst thmName)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldV, newV, k,
            haddr, hval, hent, nextMVar]
      return true
    let stepSingleUninitStore (wantLen : Nat) (ptsToName thmName : Name) (valTyE : Expr)
        (projName : Name) (truncTo? : Option Nat := none) : TacticM Bool := do
      let uninitCands := collectUninitCells atoms wantLen
      let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninitCands
        | return false
      let (newV, hval) ← extractStoreVal env valIdx projName valTyE truncTo? (collapseTrunc := true)
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ptsToName) cellAddr fullConst newV) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst thmName)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, newV, k,
            haddr, hval, hent, nextMVar]
      return true
    if w.isConstOf ``Arm64.MemWidth.X64 then
      if ← stepSingleStore ``AtomSep.ptsToU64 ``VDec.IR.wpOps_store64_k_at bv64Ty ``VDec.IR.Val.as64 then
        return
      let u32Cands ← collectScalarCells atoms ``AtomSep.ptsToU32 true
      if let some (idx1, cellAddr1, (atom1, _, old1), haddr1) ← findMatchingCell targetAddr u32Cands then
        let target2 ← mkBv64AddConst cellAddr1 4
        let cands2 := u32Cands.filter (fun c => c.1 != idx1)
        if let some (_, cellAddr2, (atom2, _, old2), haddr2) ← findMatchingCell target2 cands2 then
          let rawVal ← extractEnvVal env valIdx ``VDec.IR.Val.as64
          let simpCtx ← mkPureSimpCtx
          let rawLo := mkTrunc64To32 rawVal
          let rawHi := mkTrunc64To32 (← mkAppM ``HShiftRight.hShiftRight #[rawVal, mkNatLit 32])
          let (resLo, _) ← Meta.simp rawLo simpCtx #[]
          let (resHi, _) ← Meta.simp rawHi simpCtx #[]
          let new1 := resLo.expr
          let new2 := resHi.expr
          let hv1 := resLo.proof?.getD (mkEqRefl bv32Ty new1)
          let hv2 := resHi.proof?.getD (mkEqRefl bv32Ty new2)
          let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU32) cellAddr1 fullConst new1)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU32) cellAddr2 fullConst new2) frameR)
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_storePair32_as64_pair)
              #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr1, cellAddr2,
                old1, old2, new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
          return
      if ← stepSingleUninitStore 8 ``AtomSep.ptsToU64 ``VDec.IR.wpOps_store64_uninit_k_at
          bv64Ty ``VDec.IR.Val.as64 then return
    else if w.isConstOf ``Arm64.MemWidth.W32 then
      if ← stepSingleStore ``AtomSep.ptsToU32 ``VDec.IR.wpOps_store32_at bv32Ty ``VDec.IR.Val.as32 then
        return
      if ← stepSingleUninitStore 4 ``AtomSep.ptsToU32 ``VDec.IR.wpOps_store32_uninit_at
          bv32Ty ``VDec.IR.Val.as32 then return
    else if w.isConstOf ``Arm64.MemWidth.H16 then
      if ← stepSingleStore ``AtomSep.ptsToU16 ``VDec.IR.wpOps_store16_at bv16Ty ``VDec.IR.Val.as32 (some 16) then
        return
      if ← stepSingleUninitStore 2 ``AtomSep.ptsToU16 ``VDec.IR.wpOps_store16_uninit_k_at
          bv16Ty ``VDec.IR.Val.as32 (some 16) then return
    else if w.isConstOf ``Arm64.MemWidth.B8 then
      if ← stepSingleStore ``AtomSep.ptsToU8 ``VDec.IR.wpOps_store8_at bv8Ty ``VDec.IR.Val.as32 (some 8) then
        return
      let byteCands ← collectPtsToSingletonCells atoms true
      if let some (_, cellAddr, (atom, _, oldB), haddr) ← findMatchingCell targetAddr byteCands then
        let (newB, hval) ← extractStoreVal env valIdx ``VDec.IR.Val.as32 bv8Ty (some 8)
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let newList := mkApp3 (mkConst ``List.cons [Level.zero]) bv8Ty newB
          (mkApp (mkConst ``List.nil [Level.zero]) bv8Ty)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newList) frameR
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_store8_ptsTo_at)
            #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldB, newB, k,
              haddr, hval, hent, nextMVar]
        return
      if ← stepSingleUninitStore 1 ``AtomSep.ptsToU8 ``VDec.IR.wpOps_store8_uninit_at
          bv8Ty ``VDec.IR.Val.as32 (some 8) then return
    -- Exact-width `ptsTo addr .full oldBs` fallback for any scalar `.store`
    if let some bw := memWidthBytes? w then
      let ptsToCands ← collectPtsToCells atoms true
      if let some (_, cellAddr, (atom, _, oldBs), haddr) ← findMatchingCell targetAddr ptsToCands then
        if let some hlen ← proveListLenEq? oldBs bw then
          let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
          let rawEnc := mkApp2 (mkConst ``VDec.IR.encodeStoreVal) w
            (mkApp2 (mkConst ``VDec.IR.envGet) env valIdx)
          let thms ← getOrBuildCachedSimpThms encodeStoreValSimpThmsCache
            #[``VDec.IR.encodeStoreVal, ``VDec.IR.envGet, ``VDec.IR.Val.as64,
              ``VDec.IR.Val.as32, ``VDec.IR.Val.as128, ``VDec.IR.Val.asFlags,
              ``List.reverse, ``List.reverseAux, ``List.append]
            #[``VDec.IR.trunc32_trunc8_of_64, ``VDec.IR.trunc32_trunc16_of_64]
          let ctx ← mkIrSimpCtxFromThms thms
          let (encRes, _) ← Meta.simp rawEnc ctx #[]
          let newBs := encRes.expr
          let hval := encRes.proof?.getD (mkEqRefl listBv8Ty newBs)
          let (frameR, hent) ← pullSingleAtomEnt P atom
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_store_ptsTo_at)
              #[callees, ab, w, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldBs, newBs, k,
                haddr, hlen, hval, hent, nextMVar]
          return
      if ← tryStoreCarve targetAddr bw then return
    throwError "ir_step_mem: no matching scalar store cell at {targetAddr}"
  -- 4. 128-bit pair store: `.storePair64 addrIdx v1Idx v2Idx`
  if op.isAppOfArity ``VDec.IR.Op.storePair64 3 then
    let addrIdx := op.getArg! 0
    let v1Idx := op.getArg! 1
    let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvAddr env addrIdx
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 true
    let uninit8Cands := collectUninitCells atoms 8
    -- 4a. `ptsToU64` + (`ptsToU64` or `ptsToUninit _ 8`)
    if let some (idx1, cellAddr1, (atom1, _, old1), haddr1) ← findMatchingCell targetAddr u64Cands then
      let target2 ← mkBv64AddConst cellAddr1 8
      let cands2 := u64Cands.filter (fun c => c.1 != idx1)
      if let some (_, cellAddr2, (atom2, _, old2), haddr2) ← findMatchingCell target2 cands2 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePair64_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              old1, old2, new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
      if let some (_, cellAddr2, atom2, haddr2) ← findMatchingCell target2 uninit8Cands then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePair64_init_uninit_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              old1, new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
    -- 4b. `ptsToUninit _ 8` + (`ptsToU64` or `ptsToUninit _ 8`)
    if let some (idx1, cellAddr1, atom1, haddr1) ← findMatchingCell targetAddr uninit8Cands then
      let target2 ← mkBv64AddConst cellAddr1 8
      if let some (_, cellAddr2, (atom2, _, old2), haddr2) ← findMatchingCell target2 u64Cands then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePair64_uninit_init_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              old2, new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
      let uninit2 := uninit8Cands.filter (fun c => c.1 != idx1)
      if let some (_, cellAddr2, atom2, haddr2) ← findMatchingCell target2 uninit2 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePair64_uninit8_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
    -- 4c. `ptsToUninit _ 16`
    let uninit16Cands := collectUninitCells atoms 16
    if let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninit16Cands then
      let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
      let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let cellAddr2 ← mkBv64AddConst cellAddr 8
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr fullConst new1)
        (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storePair64_uninit_k_at)
          #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr, new1, new2, k,
            haddr, hv1, hv2, hent, nextMVar]
      return
    -- 4d. 16-byte initialized `ptsTo`
    let ptsToCands ← collectPtsToCells atoms true
    if let some (_, cellAddr, (atom, _, oldBs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? oldBs 16 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as64 bv64Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as64 bv64Ty
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let cellAddr2 ← mkBv64AddConst cellAddr 8
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePair64_ptsTo_at)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr, oldBs, new1, new2, k,
              haddr, hv1, hv2, hlen, hent, nextMVar]
        return
    if ← tryStoreCarve targetAddr 16 then return
    throwError "ir_step_mem: no matching `ptsToU64 _ .full` / `ptsToUninit _ 8` pair or `ptsToUninit _ 16` at {targetAddr}"
  -- 5. 128-bit Q-register load: `.loadQ addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvAddr env addrIdx
    let u128Cands ← collectScalarCells atoms ``AtomSep.ptsToU128 false
    if let some (_, cellAddr, (atom, dq, v), haddr) ← findMatchingCell targetAddr u128Cands then
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr dq v) frameR
      commitWpStep mvarId callees ab rest
        (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v) env) newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_loadQ_u128_at)
          #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, v, k, haddr, hent, nextMVar]
      return
    let ptsToCands ← collectPtsToCells atoms false
    if let some (_, cellAddr, (atom, dq, bs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? bs 16 then
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let w128 := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs (mkNatLit 0)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bs) frameR
        commitWpStep mvarId callees ab rest
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) w128) env) newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadQ_at)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, bs, k,
              haddr, hlen, hent, nextMVar]
        return
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 false
    if let some (idx1, cellAddr1, (atom1, dq1, v1), haddr1) ← findMatchingCell targetAddr u64Cands then
      let target2 ← mkBv64AddConst cellAddr1 8
      let mut cands2 : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
      for c in u64Cands do
        if c.1 != idx1 && (← withReducible (isDefEq dq1 c.2.2.2.1)) then
          cands2 := cands2.push c
      if let some (_, cellAddr2, (atom2, _, v2), haddr2) ← findMatchingCell target2 cands2 then
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let v128 ← mkAppM ``HAppend.hAppend #[v2, v1]
        let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v128) env
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 dq1 v1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 dq1 v2) frameR)
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadQ_u64_pair)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, cellAddr2, dq1, v1, v2, k,
              haddr1, haddr2, hent, nextMVar]
        return
    if ← tryLoadCarve targetAddr 16 then return
    throwError "ir_step_mem: no matching `ptsToU128`, 16-byte `ptsTo`, or `ptsToU64` pair at {targetAddr}"
  -- 6. 128-bit Q-register store: `.storeQ addrIdx valIdx`
  if op.isAppOfArity ``VDec.IR.Op.storeQ 2 then
    let addrIdx := op.getArg! 0
    let valIdx := op.getArg! 1
    let targetAddr ← extractEnvAddr env addrIdx
    let u128Cands ← collectScalarCells atoms ``AtomSep.ptsToU128 true
    if let some (_, cellAddr, (atom, _, oldV), haddr) ← findMatchingCell targetAddr u128Cands then
      let (newV, hval) ← extractStoreVal env valIdx ``VDec.IR.Val.as128 bv128Ty
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr fullConst newV) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storeQ_u128_at)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldV, newV, k,
            haddr, hval, hent, nextMVar]
      return
    let ptsToCands ← collectPtsToCells atoms true
    if let some (_, cellAddr, (atom, _, oldBs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? oldBs 16 then
        let (newV, hval) ← extractStoreVal env valIdx ``VDec.IR.Val.as128 bv128Ty
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let newBs := mkApp (mkConst ``Arm64.leBytes128) newV
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storeQ_at)
            #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldBs, newV, k,
              haddr, hval, hlen, hent, nextMVar]
        return
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 true
    if let some (idx1, cellAddr1, (atom1, _, old1), haddr1) ← findMatchingCell targetAddr u64Cands then
      let target2 ← mkBv64AddConst cellAddr1 8
      let cands2 := u64Cands.filter (fun c => c.1 != idx1)
      if let some (_, cellAddr2, (atom2, _, old2), haddr2) ← findMatchingCell target2 cands2 then
        let (newV0, hval) ← extractStoreVal env valIdx ``VDec.IR.Val.as128 bv128Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        if !isSimpleAtomExpr newV0 && exprSizeExceeds newV0 6 then
          let qNm ← mkFreshUserName `simd_q
          let mvarDef ← mvarId.define qNm bv128Ty newV0
          let (qFv, mvarWork) ← mvarDef.intro1P
          mvarWork.withContext do
            let newV := mkFVar qFv
            let lo64 ← mkAppM ``BitVec.extractLsb' #[mkNatLit 0, mkNatLit 64, newV]
            let hi64 ← mkAppM ``BitVec.extractLsb' #[mkNatLit 64, mkNatLit 64, newV]
            let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst lo64)
              (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst hi64) frameR)
            commitWpStep mvarWork callees ab rest env newP k fun nextMVar =>
              mkAppN (mkConst ``VDec.IR.wpOps_storeQ_u64_pair)
                #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr1, cellAddr2,
                  old1, old2, newV, k, haddr1, haddr2, hval, hent, nextMVar]
        else
          let lo64 ← mkAppM ``BitVec.extractLsb' #[mkNatLit 0, mkNatLit 64, newV0]
          let hi64 ← mkAppM ``BitVec.extractLsb' #[mkNatLit 64, mkNatLit 64, newV0]
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr1 fullConst lo64)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr2 fullConst hi64) frameR)
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_storeQ_u64_pair)
              #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr1, cellAddr2,
                old1, old2, newV0, k, haddr1, haddr2, hval, hent, nextMVar]
        return
    let uninit16Cands := collectUninitCells atoms 16
    if let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninit16Cands then
      let (newV, hval) ← extractStoreVal env valIdx ``VDec.IR.Val.as128 bv128Ty
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newBs := mkApp (mkConst ``Arm64.leBytes128) newV
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storeQ_uninit_at)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, newV, k,
            haddr, hval, hent, nextMVar]
      return
    if ← tryStoreCarve targetAddr 16 then return
    throwError "ir_step_mem: no matching `ptsToU128 _ .full`, 16-byte `ptsTo _ .full`, `ptsToU64 _ .full` pair, or `ptsToUninit _ 16` at {targetAddr}"
  -- 7. 256-bit pair Q-register load: `.loadPairQ addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadPairQ 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvAddr env addrIdx
    let u128Cands ← collectScalarCells atoms ``AtomSep.ptsToU128 false
    if let some (idx1, cellAddr1, (atom1, dq1, v1), haddr1) ← findMatchingCell targetAddr u128Cands then
      let target2 ← mkBv64AddConst cellAddr1 16
      let mut cands2 : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
      for c in u128Cands do
        if c.1 != idx1 && (← withReducible (isDefEq dq1 c.2.2.2.1)) then
          cands2 := cands2.push c
      if let some (_, cellAddr2, (atom2, _, v2), haddr2) ← findMatchingCell target2 cands2 then
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v2)
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) v1) env)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr1 dq1 v1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr2 dq1 v2) frameR)
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadPairQ_u128_pair)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, cellAddr2, dq1, v1, v2, k,
              haddr1, haddr2, hent, nextMVar]
        return
    let ptsToCands ← collectPtsToCells atoms false
    if let some (idx1, cellAddr1, (atom1, dq1, bs1), haddr1) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen1 ← proveListLenEq? bs1 16 then
        let target2 ← mkBv64AddConst cellAddr1 16
        let mut cands2 : Array (Nat × Expr × (Expr × Expr × Expr)) := #[]
        for c in ptsToCands do
          if c.1 != idx1 && (← withReducible (isDefEq dq1 c.2.2.2.1)) then
            cands2 := cands2.push c
        if let some (_, cellAddr2, (atom2, _, bs2), haddr2) ← findMatchingCell target2 cands2 then
          if let some hlen2 ← proveListLenEq? bs2 16 then
            let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
            let w1 := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs1 (mkNatLit 0)
            let w2 := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs2 (mkNatLit 0)
            let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) w2)
              (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) w1) env)
            let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 dq1 bs1)
              (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 dq1 bs2) frameR)
            commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
              mkAppN (mkConst ``VDec.IR.wpOps_loadPairQ_pair)
                #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, cellAddr2, dq1, bs1, bs2, k,
                  haddr1, haddr2, hlen1, hlen2, hent, nextMVar]
            return
      if let some hlen32 ← proveListLenEq? bs1 32 then
        let (frameR, hent) ← pullSingleAtomEnt P atom1
        let bsTake ← mkAppM ``List.take #[mkNatLit 16, bs1]
        let bsDrop ← mkAppM ``List.drop #[mkNatLit 16, bs1]
        let w1 := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bsTake (mkNatLit 0)
        let w2 := mkApp2 (mkConst ``Arm64.word128OfBytesLE) bsDrop (mkNatLit 0)
        let newEnv := mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) w2)
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) w1) env)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 dq1 bs1) frameR
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadPairQ_32_at)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr1, dq1, bs1, k,
              haddr1, hlen32, hent, nextMVar]
        return
    if ← tryLoadCarve targetAddr 32 then return
    throwError "ir_step_mem: no matching `ptsToU128` pair, 16-byte `ptsTo` pair, or 32-byte `ptsTo` at {targetAddr}"
  -- 8. 256-bit pair Q-register store: `.storePairQ addrIdx v1Idx v2Idx`
  if op.isAppOfArity ``VDec.IR.Op.storePairQ 3 then
    let addrIdx := op.getArg! 0
    let v1Idx := op.getArg! 1
    let v2Idx := op.getArg! 2
    let targetAddr ← extractEnvAddr env addrIdx
    let u128Cands ← collectScalarCells atoms ``AtomSep.ptsToU128 true
    if let some (idx1, cellAddr1, (atom1, _, old1), haddr1) ← findMatchingCell targetAddr u128Cands then
      let target2 ← mkBv64AddConst cellAddr1 16
      let cands2 := u128Cands.filter (fun c => c.1 != idx1)
      if let some (_, cellAddr2, (atom2, _, old2), haddr2) ← findMatchingCell target2 cands2 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr1 fullConst new1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU128) cellAddr2 fullConst new2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_u128_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              old1, old2, new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
    let ptsToCands ← collectPtsToCells atoms true
    let uninit16Cands := collectUninitCells atoms 16
    if let some (idx1, cellAddr1, (atom1, _, oldBs1), haddr1) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen1 ← proveListLenEq? oldBs1 16 then
        let target2 ← mkBv64AddConst cellAddr1 16
        let cands2 := ptsToCands.filter (fun c => c.1 != idx1)
        if let some (_, cellAddr2, (atom2, _, oldBs2), haddr2) ← findMatchingCell target2 cands2 then
          if let some hlen2 ← proveListLenEq? oldBs2 16 then
            let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
            let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
            let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
            let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
            let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
            let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst newBs1)
              (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
            commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
              mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_pair)
                #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
                  oldBs1, oldBs2, new1, new2, k, haddr1, haddr2, hv1, hv2, hlen1, hlen2,
                  hent, nextMVar]
            return
        if let some (_, cellAddr2, atom2, haddr2) ← findMatchingCell target2 uninit16Cands then
          let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
          let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
          let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
          let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
          let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst newBs1)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_init_uninit_pair)
              #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
                oldBs1, new1, new2, k, haddr1, haddr2, hv1, hv2, hlen1, hent, nextMVar]
          return
      if let some hlen32 ← proveListLenEq? oldBs1 32 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
        let (frameR, hent) ← pullSingleAtomEnt P atom1
        if let some srcBs ← matchPairQCopySource? new1 new2 then
          if let some hlenSrc ← proveListLenEq? srcBs 32 then
            let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst srcBs) frameR
            commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
              mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_32_copy_at)
                #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, oldBs1,
                  srcBs, k, haddr1, hv1, hv2, hlen32, hlenSrc, hent, nextMVar]
            return
        let cellAddr2 ← mkBv64AddConst cellAddr1 16
        let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
        let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst newBs1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_32_at)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, oldBs1,
              new1, new2, k, haddr1, hv1, hv2, hlen32, hent, nextMVar]
        return
    if let some (idx1, cellAddr1, atom1, haddr1) ← findMatchingCell targetAddr uninit16Cands then
      let target2 ← mkBv64AddConst cellAddr1 16
      if let some (_, cellAddr2, (atom2, _, oldBs2), haddr2) ← findMatchingCell target2 ptsToCands then
        if let some hlen2 ← proveListLenEq? oldBs2 16 then
          let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
          let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
          let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
          let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
          let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst newBs1)
            (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_uninit_init_pair)
              #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
                oldBs2, new1, new2, k, haddr1, haddr2, hv1, hv2, hlen2, hent, nextMVar]
          return
      let uninit2 := uninit16Cands.filter (fun c => c.1 != idx1)
      if let some (_, cellAddr2, atom2, haddr2) ← findMatchingCell target2 uninit2 then
        let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
        let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
        let (frameR, hent) ← pullPairAtomsEnt P atom1 atom2
        let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
        let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr1 fullConst newBs1)
          (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_uninit16_pair)
            #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr1, cellAddr2,
              new1, new2, k, haddr1, haddr2, hv1, hv2, hent, nextMVar]
        return
    let uninit32Cands := collectUninitCells atoms 32
    if let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninit32Cands then
      let (new1, hv1) ← extractStoreVal env v1Idx ``VDec.IR.Val.as128 bv128Ty
      let (new2, hv2) ← extractStoreVal env v2Idx ``VDec.IR.Val.as128 bv128Ty
      let (frameR, hent) ← pullSingleAtomEnt P atom
      if let some srcBs ← matchPairQCopySource? new1 new2 then
        if let some hlenSrc ← proveListLenEq? srcBs 32 then
          let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst srcBs) frameR
          commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
            mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_uninit_32_copy_at)
              #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr,
                srcBs, k, haddr, hv1, hv2, hlenSrc, hent, nextMVar]
          return
      let cellAddr2 ← mkBv64AddConst cellAddr 16
      let newBs1 := mkApp (mkConst ``Arm64.leBytes128) new1
      let newBs2 := mkApp (mkConst ``Arm64.leBytes128) new2
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs1)
        (mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr2 fullConst newBs2) frameR)
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storePairQ_uninit_at)
          #[callees, ab, addrIdx, v1Idx, v2Idx, rest, env, P, frameR, cellAddr, new1, new2, k,
            haddr, hv1, hv2, hent, nextMVar]
      return
    if ← tryStoreCarve targetAddr 32 then return
    throwError "ir_step_mem: no matching `ptsToU128 _ .full` pair, 16-byte `ptsTo _ .full` / `ptsToUninit _ 16` pair, 32-byte `ptsTo _ .full`, or `ptsToUninit _ 32` at {targetAddr}"
  -- 9. 64-bit D-register load: `.loadD addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadD 1 then
    let addrIdx := op.getArg! 0
    let targetAddr ← extractEnvAddr env addrIdx
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 false
    if let some (_, cellAddr, (atom, dq, v), haddr) ← findMatchingCell targetAddr u64Cands then
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr dq v) frameR
      commitWpStep mvarId callees ab rest
        (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) (mkZextTo 64 128 v)) env) newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_loadD_u64_at)
          #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, v, k, haddr, hent, nextMVar]
      return
    let ptsToCands ← collectPtsToCells atoms false
    if let some (_, cellAddr, (atom, dq, bs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? bs 8 then
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let w64 := mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs (mkNatLit 0)
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bs) frameR
        commitWpStep mvarId callees ab rest
          (mkEnvCons (mkApp (mkConst ``VDec.IR.Val.v128) (mkZextTo 64 128 w64)) env) newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadD_at)
            #[callees, ab, addrIdx, rest, env, P, frameR, cellAddr, dq, bs, k,
              haddr, hlen, hent, nextMVar]
        return
    if ← tryLoadCarve targetAddr 8 then return
    throwError "ir_step_mem: no matching `ptsToU64` or 8-byte `ptsTo` at {targetAddr}"
  -- 10. 64-bit D-register store: `.storeD addrIdx valIdx`
  if op.isAppOfArity ``VDec.IR.Op.storeD 2 then
    let addrIdx := op.getArg! 0
    let valIdx := op.getArg! 1
    let targetAddr ← extractEnvAddr env addrIdx
    let u64Cands ← collectScalarCells atoms ``AtomSep.ptsToU64 true
    if let some (_, cellAddr, (atom, _, oldV), haddr) ← findMatchingCell targetAddr u64Cands then
      let (newV, hval) ← extractStoreDVal env valIdx
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsToU64) cellAddr fullConst newV) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storeD_u64_at)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldV, newV, k,
            haddr, hval, hent, nextMVar]
      return
    let ptsToCands ← collectPtsToCells atoms true
    if let some (_, cellAddr, (atom, _, oldBs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? oldBs 8 then
        let (newV, hval) ← extractStoreDVal env valIdx
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let newBs := mkApp (mkConst ``Arm64.leBytes64) newV
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storeD_at)
            #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, oldBs, newV, k,
              haddr, hval, hlen, hent, nextMVar]
        return
    let uninit8Cands := collectUninitCells atoms 8
    if let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninit8Cands then
      let (newV, hval) ← extractStoreDVal env valIdx
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newBs := mkApp (mkConst ``Arm64.leBytes64) newV
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storeD_uninit_at)
          #[callees, ab, addrIdx, valIdx, rest, env, P, frameR, cellAddr, newV, k,
            haddr, hval, hent, nextMVar]
      return
    if ← tryStoreCarve targetAddr 8 then return
    throwError "ir_step_mem: no matching `ptsToU64 _ .full`, 8-byte `ptsTo _ .full`, or `ptsToUninit _ 8` at {targetAddr}"
  -- 11. Contiguous multi-vector load: `.loadVecN q n addrIdx`
  if op.isAppOfArity ``VDec.IR.Op.loadVecN 3 then
    let q := (op.getArg! 0).cleanupAnnotations
    let n := (op.getArg! 1).cleanupAnnotations
    let addrIdx := op.getArg! 2
    let targetAddr ← extractEnvAddr env addrIdx
    let some qBool ← getBoolLitM? q
      | throwError "ir_step_mem: non-literal `q` flag `{q}` in `.loadVecN`"
    let nNat? ← match getNatLit? n with
      | some k => pure (some k)
      | none => pure (getNatLit? (← whnf n))
    let some nNat := nNat?
      | throwError "ir_step_mem: non-literal vector count `{n}` in `.loadVecN`"
    let stride := if qBool then 16 else 8
    let wantLen := nNat * stride
    let ptsToCands ← collectPtsToCells atoms false
    if let some (_, cellAddr, (atom, dq, bs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? bs wantLen then
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let mut newEnv := env
        for i in [0 : nNat] do
          let offLit := mkNatLit (i * stride)
          let vExpr :=
            if qBool then
              mkApp (mkConst ``VDec.IR.Val.v128) (mkApp2 (mkConst ``Arm64.word128OfBytesLE) bs offLit)
            else
              mkApp (mkConst ``VDec.IR.Val.v128)
                (mkZextTo 64 128 (mkApp2 (mkConst ``Arm64.word64OfBytesLE) bs offLit))
          newEnv := mkEnvCons vExpr newEnv
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr dq bs) frameR
        commitWpStep mvarId callees ab rest newEnv newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_loadVecN_at)
            #[callees, ab, q, n, addrIdx, rest, env, P, frameR, cellAddr, dq, bs, k,
              haddr, hlen, hent, nextMVar]
        return
    if ← tryLoadCarve targetAddr wantLen then return
    throwError "ir_step_mem: no matching {wantLen}-byte `ptsTo` for `.loadVecN` at {targetAddr}"
  -- 12. Contiguous multi-vector store: `.storeVecN q addrIdx vals`
  if op.isAppOfArity ``VDec.IR.Op.storeVecN 3 then
    let q := (op.getArg! 0).cleanupAnnotations
    let addrIdx := op.getArg! 1
    let vals := (op.getArg! 2).cleanupAnnotations
    let targetAddr ← extractEnvAddr env addrIdx
    let some qBool ← getBoolLitM? q
      | throwError "ir_step_mem: non-literal `q` flag `{q}` in `.storeVecN`"
    let valsLen? ← match getListLitLen? vals with
      | some k => pure (some k)
      | none => pure ((← getNatListM? vals).map List.length)
    let some valsLen := valsLen?
      | throwError "ir_step_mem: non-literal value list `{vals}` in `.storeVecN`"
    let wantLen := valsLen * (if qBool then 16 else 8)
    let ptsToCands ← collectPtsToCells atoms true
    if let some (_, cellAddr, (atom, _, oldBs), haddr) ← findMatchingCell targetAddr ptsToCands then
      if let some hlen ← proveListLenEq? oldBs wantLen then
        let (newBs, hbytes) ← extractStoreVecNBytes q env vals
        let (frameR, hent) ← pullSingleAtomEnt P atom
        let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
        commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
          mkAppN (mkConst ``VDec.IR.wpOps_storeVecN_init_at)
            #[callees, ab, q, addrIdx, vals, rest, env, P, frameR, cellAddr, oldBs, newBs, k,
              haddr, hbytes, hlen, hent, nextMVar]
        return
    let uninitCands := collectUninitCells atoms wantLen
    if let some (_, cellAddr, atom, haddr) ← findMatchingCell targetAddr uninitCands then
      let (newBs, hbytes) ← extractStoreVecNBytes q env vals
      let (frameR, hent) ← pullSingleAtomEnt P atom
      let newP := mkSepConj (mkApp3 (mkConst ``AtomSep.ptsTo) cellAddr fullConst newBs) frameR
      commitWpStep mvarId callees ab rest env newP k fun nextMVar =>
        mkAppN (mkConst ``VDec.IR.wpOps_storeVecN_uninit_at)
          #[callees, ab, q, addrIdx, vals, rest, env, P, frameR, cellAddr, newBs, k,
            haddr, hbytes, hent, nextMVar]
      return
    if ← tryStoreCarve targetAddr wantLen then return
    throwError "ir_step_mem: no matching {wantLen}-byte `ptsTo _ .full` or `ptsToUninit _ {wantLen}` for `.storeVecN` at {targetAddr}"
  throwError "ir_step_mem: stopping at non-scalar op {op}"

/-- Step a single `.pure` burst or scalar/vector memory op (`load`, `loadPair64`, `loadD`, `loadQ`,
    `loadPairQ`, `loadVecN`, `store`, `storePair64`, `storeD`, `storeQ`, `storePairQ`, `storeVecN`)
    in `wpOps` by automatically discovering the matching heap atom(s) and pulling the frame. -/
syntax (name := irStepMemTac) "ir_step_mem" : tactic

@[tactic irStepMemTac]
def evalIrStepMem : Tactic := fun _ =>
  withMainContext stepMemCore

/-- Replace the spatial precondition `P` of a `wpOps`, `IRReaches`, or `IRReachesExit` goal with
    `newP` using `hEq : P = newP`. -/
private def rewriteIRPreEq (mvarId : MVarId) (goalKind : IRGoalKind) (newP hEq : Expr) :
    TacticM MVarId := do
  match goalKind with
  | .wpOps callees ab ops env P k =>
    if P == newP then return mvarId
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P newP hEq
    let nextTy := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
    let prf := mkAppN (mkConst ``VDec.IR.wpOps.conseq)
      #[callees, ab, ops, env, P, newP, k, hent, nextMVar]
    mvarId.assign prf
    replaceMainGoal [nextMVar.mvarId!]
    return nextMVar.mvarId!
  | .irReaches fn callees ab post tailPost bid args P =>
    if P == newP then return mvarId
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P newP hEq
    let nextTy := mkAppN (mkConst ``VDec.IR.IRReaches)
      #[fn, callees, ab, post, bid, args, newP, tailPost]
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
    let prf := mkAppN (mkConst ``VDec.IR.IRReaches.conseq)
      #[fn, callees, ab, post, tailPost, bid, args, P, newP, hent, nextMVar]
    mvarId.assign prf
    replaceMainGoal [nextMVar.mvarId!]
    return nextMVar.mvarId!
  | .irReachesExit fn callees ab post tailPost exitHook bid args P =>
    if P == newP then return mvarId
    let hent := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P newP hEq
    let nextTy := mkAppN (mkConst ``VDec.IR.IRReachesExit)
      #[fn, callees, ab, post, tailPost, exitHook, bid, args, newP]
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
    let prf := mkAppN (mkConst ``VDec.IR.IRReachesExit.conseq)
      #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, newP, hent, nextMVar]
    mvarId.assign prf
    replaceMainGoal [nextMVar.mvarId!]
    return nextMVar.mvarId!

/-- Eliminate the first `∃ₛ` anywhere inside the separating-conjunction precondition of a `wpOps`,
    `IRReaches`, or `IRReachesExit` goal, pulling it to the outermost left automatically and
    destructuring via `rcasesPat` (`x`, `_`, `⟨a, b⟩`, ...). -/
syntax (name := irExistsTac) "ir_exists" ppSpace rcasesPat : tactic

@[tactic irExistsTac]
def evalIrExists : Tactic := fun stx => withMainContext do
  let pat : TSyntax `rcasesPat := ⟨stx[1]⟩
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_exists: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let some (exAtom, frame?, hEq) :=
      pullFirstMatching P (fun e => e.isAppOfArity ``AtomSep.sepExists 2)
    | throwError "ir_exists: no `∃ₛ` existential found in precondition"
  let exClean := exAtom.cleanupAnnotations
  let exLvl := exClean.getAppFn.constLevels![0]!
  let α := exClean.getArg! 0
  let f := exClean.getArg! 1
  let (curMVar, curGk) ← match frame? with
    | none => pure (mvarId, gk)
    | some R =>
      let newP := mkSepConj exAtom R
      let m' ← rewriteIRPreEq mvarId gk newP hEq
      let gk' := match gk with
        | .wpOps c ab o e _ k => .wpOps c ab o e newP k
        | .irReaches fn c ab p tp b a _ => .irReaches fn c ab p tp b a newP
        | .irReachesExit fn c ab p tp eh b a _ => .irReachesExit fn c ab p tp eh b a newP
      pure (m', gk')
  let fApp := f.beta #[.bvar 0]
  let nextGoalTy ← match curGk, frame? with
    | .wpOps callees ab ops env _ k, none =>
      let body := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env fApp k
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps_exists_left [exLvl])
        #[α, callees, ab, ops, env, f, k, nextMVar])
      pure nextMVar.mvarId!
    | .wpOps callees ab ops env _ k, some R =>
      let body := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env (mkSepConj fApp R) k
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps_exists_left_frame [exLvl])
        #[α, callees, ab, ops, env, f, R, k, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _, none =>
      let body := mkAppN (mkConst ``VDec.IR.IRReaches)
        #[fn, callees, ab, post, bid, args, fApp, tailPost]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.exists_left [exLvl])
        #[α, fn, callees, ab, post, tailPost, bid, args, f, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _, some R =>
      let body := mkAppN (mkConst ``VDec.IR.IRReaches)
        #[fn, callees, ab, post, bid, args, mkSepConj fApp R, tailPost]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.exists_left_frame [exLvl])
        #[α, fn, callees, ab, post, tailPost, bid, args, f, R, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _, none =>
      let body := mkAppN (mkConst ``VDec.IR.IRReachesExit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, fApp]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.exists_left_sort [exLvl])
        #[α, fn, callees, ab, post, tailPost, exitHook, bid, args, f, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _, some R =>
      let body := mkAppN (mkConst ``VDec.IR.IRReachesExit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, mkSepConj fApp R]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `x α body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.exists_left_frame [exLvl])
        #[α, fn, callees, ab, post, tailPost, exitHook, bid, args, f, R, nextMVar])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalTy]
  evalTactic (← `(tactic| rintro $pat:rcasesPat))

/-- Eliminate the first `⌜φ⌝` anywhere inside the separating-conjunction precondition of a `wpOps`,
    `IRReaches`, or `IRReachesExit` goal, pulling it to the outermost left automatically and
    destructuring via `rcasesPat` (`h`, `_`, `⟨a, b⟩`, `rfl`, ...). -/
syntax (name := irPureLeftTac) "ir_pure_left" ppSpace rcasesPat : tactic

@[tactic irPureLeftTac]
def evalIrPureLeft : Tactic := fun stx => withMainContext do
  let pat : TSyntax `rcasesPat := ⟨stx[1]⟩
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_pure_left: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let some (pureAtom, frame?, hEq0) :=
      pullFirstMatching P (fun e => e.isAppOfArity ``AtomSep.pure 1)
    | throwError "ir_pure_left: no `⌜φ⌝` pure proposition found in precondition"
  let φ := pureAtom.cleanupAnnotations.getArg! 0
  let (R, hEq) := match frame? with
    | some R => (R, hEq0)
    | none =>
      let emp := mkConst ``AtomSep.emp
      (emp, mkEqSymm sepPropTy (mkSepConj pureAtom emp) pureAtom
        (mkApp (mkConst ``AtomSep.sepConj_emp) pureAtom))
  let newP := mkSepConj pureAtom R
  let curMVar ← rewriteIRPreEq mvarId gk newP hEq
  let nextGoalId ← match gk with
    | .wpOps callees ab ops env _ k =>
      let body := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env R k
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `h φ body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps_pure_left)
        #[callees, ab, ops, env, φ, R, k, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _ =>
      let body := mkAppN (mkConst ``VDec.IR.IRReaches)
        #[fn, callees, ab, post, bid, args, R, tailPost]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `h φ body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.pure_left)
        #[fn, callees, ab, post, tailPost, bid, args, φ, R, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
      let body := mkAppN (mkConst ``VDec.IR.IRReachesExit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, R]
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar (Expr.forallE `h φ body .default)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.pure_left)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, φ, R, nextMVar])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalId]
  evalTactic (← `(tactic| rintro $pat:rcasesPat))

/-- Eliminate the first basic update (`|==> Q`) anywhere inside the separating-conjunction
    precondition of a `wpOps`, `IRReaches`, or `IRReachesExit` goal. -/
syntax (name := irBupdTac) "ir_bupd" : tactic

@[tactic irBupdTac]
def evalIrBupd : Tactic := fun _ => withMainContext do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_bupd: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let some (bupdAtom, frame?, hEq) :=
      pullFirstMatching P (fun e => e.isAppOfArity ``AtomSep.bupd 1)
    | throwError "ir_bupd: no `|==>` basic update found in precondition"
  let inner := bupdAtom.cleanupAnnotations.getArg! 0
  let curMVar ← match frame? with
    | none => pure mvarId
    | some R => rewriteIRPreEq mvarId gk (mkSepConj bupdAtom R) hEq
  let nextGoalId ← match gk, frame? with
    | .wpOps callees ab ops env _ k, none =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env inner k)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps.bupd)
        #[callees, ab, ops, env, inner, k, nextMVar])
      pure nextMVar.mvarId!
    | .wpOps callees ab ops env _ k, some R =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env (mkSepConj inner R) k)
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps_bupd_frame_r)
        #[callees, ab, ops, env, inner, R, k, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _, none =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, inner, tailPost])
      let hupd := mkApp (mkConst ``AtomSep.Entails.refl) bupdAtom
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.bupd)
        #[fn, callees, ab, post, tailPost, bid, args, bupdAtom, inner, hupd, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _, some R =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReaches)
          #[fn, callees, ab, post, bid, args, mkSepConj inner R, tailPost])
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.bupd_frame_r)
        #[fn, callees, ab, post, tailPost, bid, args, inner, R, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _, none =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReachesExit)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, inner])
      let hupd := mkApp (mkConst ``AtomSep.Entails.refl) bupdAtom
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.bupd)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, bupdAtom, inner, hupd, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _, some R =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReachesExit)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, mkSepConj inner R])
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.bupd_frame_r)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, inner, R, nextMVar])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalId]

/-- Materialize a `ptsToUninit addr len` atom anywhere inside the precondition of a `wpOps`,
    `IRReaches`, or `IRReachesExit` goal into `ptsTo addr .full bs` with `hbs : bs.length = len`. -/
private def irMaterializeUninitCore (addrStx? : Option Syntax) (bsId hbsId : Ident) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_materialize_uninit: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let (uninitAtom, R, hEq) ← match addrStx? with
    | none =>
      let some (atom, frame?, hEq0) :=
          pullFirstMatching P (fun e => e.isAppOfArity ``AtomSep.ptsToUninit 2)
        | throwError "ir_materialize_uninit: no `ptsToUninit` atom found in precondition"
      match frame? with
      | some R => pure (atom, R, hEq0)
      | none =>
        let emp := mkConst ``AtomSep.emp
        pure (atom, emp, mkEqSymm sepPropTy (mkSepConj atom emp) atom
          (mkApp (mkConst ``AtomSep.sepConj_emp) atom))
    | some addrStx =>
      let targetAddr ← elabTerm addrStx (some bv64Ty)
      let atoms := collectSepAtoms P
      let mut cands : Array (Nat × Expr × Expr) := #[]
      for i in [0 : atoms.size] do
        let a := atoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
          cands := cands.push (i, a.getArg! 0, a)
      let some (_, _, atom, _) ← findMatchingCell targetAddr cands
        | throwError "ir_materialize_uninit: no matching `ptsToUninit` at {targetAddr}"
      let (frameR, eqPrf) ← pullSingleAtomEq P atom
      pure (atom, frameR, eqPrf)
  let uClean := uninitAtom.cleanupAnnotations
  let addr := uClean.getArg! 0
  let len := uClean.getArg! 1
  let curMVar ← rewriteIRPreEq mvarId gk (mkSepConj uninitAtom R) hEq
  let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let fullConst := mkConst ``AtomSep.Dfrac.full
  let lenBVar := mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty (.bvar 0)
  let lenEqTy := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) lenBVar len
  let ptsToBs := mkApp3 (mkConst ``AtomSep.ptsTo) addr fullConst (.bvar 1)
  let nextGoalId ← match gk with
    | .wpOps callees ab ops env _ k =>
      let body := mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env (mkSepConj ptsToBs R) k
      let nextTy := Expr.forallE `bs listBv8Ty (Expr.forallE `hbs lenEqTy body .default) .default
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
      curMVar.assign (mkAppN (mkConst ``VDec.IR.wpOps_materialize_uninit)
        #[callees, ab, ops, env, R, k, addr, len, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _ =>
      let body := mkAppN (mkConst ``VDec.IR.IRReaches)
        #[fn, callees, ab, post, bid, args, mkSepConj ptsToBs R, tailPost]
      let nextTy := Expr.forallE `bs listBv8Ty (Expr.forallE `hbs lenEqTy body .default) .default
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReaches.materialize_uninit)
        #[fn, callees, ab, post, tailPost, bid, args, R, addr, len, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
      let body := mkAppN (mkConst ``VDec.IR.IRReachesExit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, mkSepConj ptsToBs R]
      let nextTy := Expr.forallE `bs listBv8Ty (Expr.forallE `hbs lenEqTy body .default) .default
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
      curMVar.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.materialize_uninit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, R, addr, len, nextMVar])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalId]
  evalTactic (← `(tactic| intro $bsId:ident $hbsId:ident))

/-- Materialize a `ptsToUninit addr len` atom anywhere inside the precondition of a `wpOps` or
    `IRReaches` goal into `ptsTo addr .full bs` with `hbs : bs.length = len`. -/
syntax (name := irMaterializeUninitTac)
  "ir_materialize_uninit" ppSpace colGt ident ppSpace colGt ident : tactic
syntax (name := irMaterializeUninitAtTac)
  "ir_materialize_uninit" ppSpace colGt term:max ppSpace colGt ident ppSpace colGt ident : tactic
syntax (name := irMaterializeUninitCommaTac)
  "ir_materialize_uninit" ppSpace colGt term "," ppSpace colGt ident "," ppSpace colGt ident : tactic

@[tactic irMaterializeUninitTac]
def evalIrMaterializeUninit : Tactic := fun stx => withMainContext do
  irMaterializeUninitCore none ⟨stx[1]⟩ ⟨stx[2]⟩

@[tactic irMaterializeUninitAtTac]
def evalIrMaterializeUninitAt : Tactic := fun stx => withMainContext do
  irMaterializeUninitCore (some stx[1]) ⟨stx[2]⟩ ⟨stx[3]⟩

@[tactic irMaterializeUninitCommaTac]
def evalIrMaterializeUninitComma : Tactic := fun stx => withMainContext do
  irMaterializeUninitCore (some stx[1]) ⟨stx[3]⟩ ⟨stx[5]⟩

/-- Build the concrete `ptsToUninit` atom for slot `i` at byte offset `off` with size `sz`. -/
private def mkAllocaSlotAtom (base : Expr) (i off sz : Nat) : MetaM Expr := do
  let addr ← if i == 0 then pure base else mkBv64AddConst base off
  return mkApp2 (mkConst ``AtomSep.ptsToUninit) addr (mkNatLit sz)

/-- Right-associate a non-empty list of `SepProp`s without a trailing `emp`. -/
private def foldRightSepConj : List Expr → Expr
  | [] => mkConst ``AtomSep.emp
  | [a] => a
  | a :: rest => mkSepConj a (foldRightSepConj rest)

/-- Flatten `(foldRightSepConj slots) ∗ frameR` into `s0 ∗ (s1 ∗ ... ∗ frameR)`, returning
    `(flatExpr, hEq : (foldRightSepConj slots) ∗ frameR = flatExpr)`. -/
private partial def flattenSlotsWithFrame (slots : List Expr) (frameR : Expr) : Expr × Expr :=
  match slots with
  | [] =>
    (frameR, mkApp (mkConst ``AtomSep.emp_sepConj) frameR)
  | [a] =>
    let e := mkSepConj a frameR
    (e, mkEqRefl sepPropTy e)
  | a :: rest =>
    let rhsRight := foldRightSepConj rest
    let (flatRest, hRest) := flattenSlotsWithFrame rest frameR
    let lhs := mkSepConj (mkSepConj a rhsRight) frameR
    let mid := mkSepConj a (mkSepConj rhsRight frameR)
    let out := mkSepConj a flatRest
    let hAssoc := mkApp3 (mkConst ``AtomSep.sepConj_assoc) a rhsRight frameR
    let f := Expr.lam `x sepPropTy (mkSepConj a (.bvar 0)) .default
    let hCongr := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
      sepPropTy sepPropTy (mkSepConj rhsRight frameR) flatRest f hRest
    (out, mkEqTrans sepPropTy lhs mid out hAssoc hCongr)

private def mkNatListExpr (ns : List Nat) : Expr :=
  let natTy := mkConst ``Nat
  ns.foldr (fun n acc => mkApp3 (mkConst ``List.cons [Level.zero]) natTy (mkNatLit n) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) natTy)

/-- Split a `ptsToUninit base total` atom anywhere in the precondition of a `wpOps` or `IRReaches`
    goal into flat right-associated `ptsToUninit` sub-slots with simplified constant offsets. -/
private def irAllocaSplitCore (baseStx? : Option Syntax) (sizesStx : Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_alloca_split: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let natListTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  let sizesExpr ← elabTerm sizesStx (some natListTy)
  let some sizes ← getNatListM? sizesExpr
    | throwError "ir_alloca_split: expected concrete list of `Nat` slot sizes, got {sizesExpr}"
  let wantTotal := sizes.sum
  let atoms := collectSepAtoms P
  let uninitCands := collectUninitCells atoms wantTotal
  let (baseExpr, cellBase, atom, hBaseEq?) ← match baseStx? with
    | some baseStx =>
      let b ← elabTerm baseStx (some bv64Ty)
      let some (_, cellBase, atom, haddr) ← findMatchingCell b uninitCands
        | throwError "ir_alloca_split: no matching `ptsToUninit _ {wantTotal}` at {b}"
      pure (b, cellBase, atom, some haddr)
    | none =>
      if h : 0 < uninitCands.size then
        let (_, cellBase, atom) := uninitCands[0]
        pure (cellBase, cellBase, atom, none)
      else
        throwError "ir_alloca_split: no `ptsToUninit _ {wantTotal}` found in precondition"
  let totalExpr := atom.cleanupAnnotations.getArg! 1
  let (frameR, hent0) ← pullSingleAtomEnt P atom
  let hent ← match hBaseEq? with
    | none => pure hent0
    | some haddr =>
      if baseExpr == cellBase then pure hent0
      else
        -- haddr : baseExpr = cellBase; convert `ptsToUninit cellBase total` -> `ptsToUninit baseExpr total`
        let f := Expr.lam `a bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) totalExpr) .default
        let hAtomEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
          bv64Ty sepPropTy cellBase baseExpr f (mkEqSymm bv64Ty baseExpr cellBase haddr)
        let hAtomEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq)
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) cellBase totalExpr)
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr) hAtomEq
        let hMono := mkApp5 (mkConst ``AtomSep.sepConj_mono)
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) cellBase totalExpr)
          (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr)
          frameR frameR hAtomEnt
        let hStep := mkApp hMono (mkApp (mkConst ``AtomSep.Entails.refl) frameR)
        pure (mkApp5 (mkConst ``AtomSep.Entails.trans) P
          (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) cellBase totalExpr) frameR)
          (mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr) frameR)
          hent0 hStep)
  let sumExpr ← mkAppM ``List.sum #[sizesExpr]
  let some htotal ← proveNatProp? (← mkEq totalExpr sumExpr)
    | throwError "ir_alloca_split: could not prove `{totalExpr} = {sizesExpr}.sum`"
  let boundTy ← mkAppM ``LE.le #[totalExpr, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let some hbound ← proveNatProp? boundTy
    | throwError "ir_alloca_split: could not prove `{totalExpr} ≤ 2 ^ 64`"
  -- Build flat target expression `ptsToUninit base s0 ∗ ptsToUninit (base + s0#64) s1 ∗ ... ∗ frameR`
  let mut slotAtoms : List Expr := []
  let mut off : Nat := 0
  let mut idx : Nat := 0
  for sz in sizes do
    slotAtoms := slotAtoms ++ [← mkAllocaSlotAtom baseExpr idx off sz]
    off := off + sz
    idx := idx + 1
  let (flatP, hFlat) := flattenSlotsWithFrame slotAtoms frameR
  let slotsPacked := mkApp2 (mkConst ``VDec.IR.allocaSlotsUninit) baseExpr sizesExpr
  let hFlatEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj slotsPacked frameR) flatP hFlat
  let nextGoalId ← match gk with
    | .wpOps callees ab ops env _ k =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env flatP k)
      let afterSplit := mkAppN (mkConst ``VDec.IR.wpOps.conseq)
        #[callees, ab, ops, env, mkSepConj slotsPacked frameR, flatP, k, hFlatEnt, nextMVar]
      mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps_alloca_split)
        #[callees, ab, ops, env, P, frameR, baseExpr, totalExpr, sizesExpr, k,
          htotal, hbound, hent, afterSplit])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _ =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, flatP, tailPost])
      let afterSplit := mkAppN (mkConst ``VDec.IR.IRReaches.conseq)
        #[fn, callees, ab, post, tailPost, bid, args, mkSepConj slotsPacked frameR, flatP,
          hFlatEnt, nextMVar]
      mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.alloca_split)
        #[fn, callees, ab, post, tailPost, bid, args, P, frameR, baseExpr, totalExpr, sizesExpr,
          htotal, hbound, hent, afterSplit])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReachesExit)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, flatP])
      let afterSplit := mkAppN (mkConst ``VDec.IR.IRReachesExit.conseq)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, mkSepConj slotsPacked frameR, flatP,
          hFlatEnt, nextMVar]
      mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.alloca_split)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, frameR, baseExpr, totalExpr,
          sizesExpr, htotal, hbound, hent, afterSplit])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalId]

/-- Split a `ptsToUninit base total` alloca slot inside `wpOps` or `IRReaches` into flat
    `ptsToUninit` sub-slots with simplified constant offsets (`base`, `base + s0#64`, ...). -/
syntax (name := irAllocaSplitTac)
  "ir_alloca_split" ppSpace colGt term:max (ppSpace colGt term:max)? : tactic
syntax (name := irAllocaSplitCommaTac)
  "ir_alloca_split" ppSpace colGt term "," ppSpace term : tactic

@[tactic irAllocaSplitTac]
def evalIrAllocaSplit : Tactic := fun stx => withMainContext do
  if stx[2].isNone then
    irAllocaSplitCore none stx[1]
  else
    irAllocaSplitCore (some stx[1]) stx[2][0]

@[tactic irAllocaSplitCommaTac]
def evalIrAllocaSplitComma : Tactic := fun stx => withMainContext do
  irAllocaSplitCore (some stx[1]) stx[3]

/-- Match an atom `a` against a slot at `slotAddr` of size `wantSz`, returning a view-shift proof
    `a ⊢ |==> ptsToUninit slotAddr wantSz` when matched. -/
private def matchSlotToUninit? (a slotAddr : Expr) (wantSz : Nat) : TacticM (Option Expr) := do
  let a := a.cleanupAnnotations
  let targetUninit := mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit wantSz)
  let mkRewritten (cellAddr : Expr) (hBase : Expr) (haddr : Expr) : Expr :=
    -- hBase : a ⊢ |==> ptsToUninit cellAddr wantSz, haddr : cellAddr = slotAddr
    if cellAddr == slotAddr then hBase
    else
      let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) (mkNatLit wantSz)) .default
      let hUninitEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
        bv64Ty sepPropTy cellAddr slotAddr f haddr
      mkApp5 (mkConst ``VDec.IR.bupd_entails_eq_right) a
        (mkApp2 (mkConst ``AtomSep.ptsToUninit) cellAddr (mkNatLit wantSz))
        targetUninit hBase hUninitEq
  let matchAddr (cellAddr : Expr) : TacticM (Option Expr) := do
    match ← matchAddrFast? cellAddr slotAddr with
    | some (some prf) => return some prf
    | some none => return none
    | none => tryBvOmegaEq cellAddr slotAddr
  -- 1. `ptsToUninit cellAddr len`
  if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
    if getNatLit? (a.getArg! 1) == some wantSz then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        if cellAddr == slotAddr then
          return some (mkApp (mkConst ``AtomSep.bupd_intro) targetUninit)
        let f := Expr.lam `x bv64Ty (mkApp2 (mkConst ``AtomSep.ptsToUninit) (.bvar 0) (mkNatLit wantSz)) .default
        let hEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
          bv64Ty sepPropTy cellAddr slotAddr f haddr
        return some (mkApp3 (mkConst ``VDec.IR.bupd_entails_of_eq_intro) a targetUninit hEq)
    return none
  -- 2. `ptsToU128 cellAddr .full v` (16B)
  if wantSz == 16 && a.isAppOfArity ``AtomSep.ptsToU128 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        return some (mkRewritten cellAddr
          (mkApp2 (mkConst ``VDec.IR.ptsToU128_to_uninit) cellAddr (a.getArg! 2)) haddr)
    return none
  -- 3. `ptsToU64 cellAddr .full v` (8B)
  if wantSz == 8 && a.isAppOfArity ``AtomSep.ptsToU64 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        return some (mkRewritten cellAddr
          (mkApp2 (mkConst ``VDec.IR.ptsToU64_to_uninit) cellAddr (a.getArg! 2)) haddr)
    return none
  -- 4. `ptsToU32 cellAddr .full v` (4B)
  if wantSz == 4 && a.isAppOfArity ``AtomSep.ptsToU32 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        return some (mkRewritten cellAddr
          (mkApp2 (mkConst ``VDec.IR.ptsToU32_to_uninit) cellAddr (a.getArg! 2)) haddr)
    return none
  -- 5. `ptsToU16 cellAddr .full v` (2B)
  if wantSz == 2 && a.isAppOfArity ``AtomSep.ptsToU16 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        return some (mkRewritten cellAddr
          (mkApp2 (mkConst ``VDec.IR.ptsToU16_to_uninit) cellAddr (a.getArg! 2)) haddr)
    return none
  -- 6. `ptsToU8 cellAddr .full b` (1B)
  if wantSz == 1 && a.isAppOfArity ``AtomSep.ptsToU8 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      if let some haddr ← matchAddr cellAddr then
        return some (mkRewritten cellAddr
          (mkApp2 (mkConst ``VDec.IR.ptsToU8_to_uninit) cellAddr (a.getArg! 2)) haddr)
    return none
  -- 7. `ptsTo cellAddr .full bs` with `bs.length = wantSz`
  if a.isAppOfArity ``AtomSep.ptsTo 3 then
    if ← isFullDfrac (a.getArg! 1) then
      let cellAddr := a.getArg! 0
      let bs := a.getArg! 2
      if let some haddr ← matchAddr cellAddr then
        if let some hlen ← proveListLenEq? bs wantSz then
          let hBase := mkApp4 (mkConst ``VDec.IR.ptsTo_to_uninit_len)
            cellAddr bs (mkNatLit wantSz) hlen
          return some (mkRewritten cellAddr hBase haddr)
    return none
  return none

/-- Infer the natural byte size of an exclusive/uninit atom `a` for `ir_alloca_reclaim`. -/
private def inferAtomByteSize? (a : Expr) : MetaM (Option (Expr × Nat)) := do
  let a := a.cleanupAnnotations
  if a.isAppOfArity ``AtomSep.ptsToUninit 2 then
    return (getNatLit? (a.getArg! 1)).map fun n => (a.getArg! 0, n)
  if let some (base, _, _, n) ← asPtsToSpan? a true then
    return some (base, n)
  return none

/-- Combine per-slot `atom_i ⊢ |==> target_i` proofs into
    `foldRightSepConj atoms ⊢ |==> foldRightSepConj targets`. -/
private def combineSlotBupds : List (Expr × Expr × Expr) → Expr
  | [] => mkApp (mkConst ``AtomSep.bupd_intro) (mkConst ``AtomSep.emp)
  | [(_, _, h)] => h
  | (a, t, h) :: rest =>
    let restA := foldRightSepConj (rest.map (·.1))
    let restT := foldRightSepConj (rest.map (·.2.1))
    let hRest := combineSlotBupds rest
    mkApp6 (mkConst ``VDec.IR.bupd_sepConj_mono) a restA t restT h hRest

/-- Reclaim a contiguous group of initialized/uninitialized sub-slots at `base` back into
    `ptsToUninit base total` inside `wpOps` or `IRReaches`. -/
private def irAllocaReclaimCore (baseStx : Syntax) (totalStx? : Option Syntax)
    (sizesStx? : Option Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_alloca_reclaim: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  let baseExpr ← elabTerm baseStx (some bv64Ty)
  let totalExprOpt? ← match totalStx? with
    | some tStx => pure (some (← elabTerm tStx (some (mkConst ``Nat))))
    | none => pure none
  let totalLimit? : Option Nat ← match totalExprOpt? with
    | some te =>
      match getNatLit? te with
      | some n => pure (some n)
      | none => pure (getNatLit? (← whnf te))
    | none => pure none
  let atoms := collectSepAtoms P
  let mut used := Array.replicate atoms.size false
  let mut matchedTriples : List (Expr × Expr × Expr) := []
  let mut sizes : List Nat := []
  let sizesExpr ← match sizesStx? with
    | some sizesStx =>
      let natListTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
      let se ← elabTerm sizesStx (some natListTy)
      let some szs ← getNatListM? se
        | throwError "ir_alloca_reclaim: expected concrete list of `Nat` slot sizes, got {se}"
      sizes := szs
      let mut off : Nat := 0
      let mut idx : Nat := 0
      for sz in szs do
        let slotAddr ← if idx == 0 then pure baseExpr else mkBv64AddConst baseExpr off
        let mut found : Option (Nat × Expr × Expr) := none
        for i in [0 : atoms.size] do
          if used[i]! then continue
          if let some hBupd ← matchSlotToUninit? atoms[i]! slotAddr sz then
            found := some (i, atoms[i]!, hBupd)
            break
        let some (i, atom, hBupd) := found
          | throwError "ir_alloca_reclaim: no matching {sz}-byte exclusive/uninit cell at {slotAddr}"
        used := used.set! i true
        let targetAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit sz)
        matchedTriples := matchedTriples ++ [(atom, targetAtom, hBupd)]
        off := off + sz
        idx := idx + 1
      pure se
    | none =>
      -- Auto-discover contiguous slots starting at `baseExpr` (stopping at `totalLimit?` if given)
      let mut off : Nat := 0
      let mut idx : Nat := 0
      while true do
        if let some lim := totalLimit? then
          if off >= lim then break
        let slotAddr ← if idx == 0 then pure baseExpr else mkBv64AddConst baseExpr off
        let mut found : Option (Nat × Nat × Expr × Expr) := none
        for i in [0 : atoms.size] do
          if used[i]! then continue
          if let some (_, sz) ← inferAtomByteSize? atoms[i]! then
            if sz > 0 then
              let fits : Bool := match totalLimit? with
                | some lim => off + sz <= lim
                | none => true
              if fits then
                if let some hBupd ← matchSlotToUninit? atoms[i]! slotAddr sz then
                  found := some (i, sz, atoms[i]!, hBupd)
                  break
        match found with
        | none => break
        | some (i, sz, atom, hBupd) =>
          used := used.set! i true
          sizes := sizes ++ [sz]
          let targetAtom := mkApp2 (mkConst ``AtomSep.ptsToUninit) slotAddr (mkNatLit sz)
          matchedTriples := matchedTriples ++ [(atom, targetAtom, hBupd)]
          off := off + sz
          idx := idx + 1
      if sizes.isEmpty then
        throwError "ir_alloca_reclaim: no contiguous exclusive/uninit slots found starting at {baseExpr}"
      pure (mkNatListExpr sizes)
  let totalExpr := match totalExprOpt? with
    | some te => te
    | none => mkNatLit sizes.sum
  let sumExpr ← mkAppM ``List.sum #[sizesExpr]
  let some htotal ← proveNatProp? (← mkEq totalExpr sumExpr)
    | throwError "ir_alloca_reclaim: could not prove `{totalExpr} = {sizesExpr}.sum`"
  let boundTy ← mkAppM ``LE.le #[totalExpr, ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]]
  let some hbound ← proveNatProp? boundTy
    | throwError "ir_alloca_reclaim: could not prove `{totalExpr} ≤ 2 ^ 64`"
  let (matchedExpr, frameR, hPullEq) ← pullAtomListEq P (matchedTriples.map (·.1))
  let hSlots := combineSlotBupds matchedTriples
  let slotsPacked := mkApp2 (mkConst ``VDec.IR.allocaSlotsUninit) baseExpr sizesExpr
  let hFramed := mkApp6 (mkConst ``VDec.IR.bupd_sepConj_mono)
    matchedExpr frameR slotsPacked frameR hSlots (mkApp (mkConst ``AtomSep.bupd_intro) frameR)
  let hent := mkApp5 (mkConst ``AtomSep.Entails.trans)
    P (mkSepConj matchedExpr frameR)
    (mkApp (mkConst ``AtomSep.bupd) (mkSepConj slotsPacked frameR))
    (mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj matchedExpr frameR) hPullEq)
    hFramed
  let outP := mkSepConj (mkApp2 (mkConst ``AtomSep.ptsToUninit) baseExpr totalExpr) frameR
  let nextGoalId ← match gk with
    | .wpOps callees ab ops env _ k =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env outP k)
      mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps_alloca_reclaim)
        #[callees, ab, ops, env, P, frameR, baseExpr, totalExpr, sizesExpr, k,
          htotal, hbound, hent, nextMVar])
      pure nextMVar.mvarId!
    | .irReaches fn callees ab post tailPost bid args _ =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, outP, tailPost])
      mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.alloca_reclaim)
        #[fn, callees, ab, post, tailPost, bid, args, P, frameR, baseExpr, totalExpr, sizesExpr,
          htotal, hbound, hent, nextMVar])
      pure nextMVar.mvarId!
    | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
      let nextMVar ← mkFreshExprSyntheticOpaqueMVar
        (mkAppN (mkConst ``VDec.IR.IRReachesExit)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, outP])
      mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.alloca_reclaim)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, frameR, baseExpr, totalExpr,
          sizesExpr, htotal, hbound, hent, nextMVar])
      pure nextMVar.mvarId!
  replaceMainGoal [nextGoalId]

/-- Reclaim a contiguous group of initialized/uninitialized sub-slots at `base` back into
    `ptsToUninit base total` inside `wpOps` or `IRReaches`. Supports 1-arg auto-discovery
    (`ir_alloca_reclaim base`), 2-arg (`ir_alloca_reclaim base [s0, s1, ...]`), and 3-arg
    (`ir_alloca_reclaim base total [s0, s1, ...]`), plus comma-separated forms for unparenthesized
    base expressions. -/
syntax (name := irAllocaReclaimTac)
  "ir_alloca_reclaim" ppSpace colGt term:max (ppSpace colGt term:max)? (ppSpace colGt term:max)? : tactic
syntax (name := irAllocaReclaimComma2Tac)
  "ir_alloca_reclaim" ppSpace colGt term "," ppSpace term : tactic
syntax (name := irAllocaReclaimComma3Tac)
  "ir_alloca_reclaim" ppSpace colGt term "," ppSpace term "," ppSpace term : tactic

/-- Check whether syntax `stx` elaborates as a `Nat` (as opposed to `List Nat`) for 2-arg
    `ir_alloca_reclaim base total` vs `ir_alloca_reclaim base [s0, ...]`. -/
private def isNatArgStx (stx : Syntax) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    let e ← elabTerm stx none
    let ty ← instantiateMVars (← inferType e)
    let isNat ← withReducible (isDefEq ty (mkConst ``Nat))
    saved.restore
    return isNat
  catch _ =>
    saved.restore
    return false

@[tactic irAllocaReclaimTac]
def evalIrAllocaReclaim : Tactic := fun stx => withMainContext do
  let baseStx := stx[1]
  if stx[2].isNone then
    irAllocaReclaimCore baseStx none none
  else if stx[3].isNone then
    if ← isNatArgStx stx[2][0] then
      irAllocaReclaimCore baseStx (some stx[2][0]) none
    else
      irAllocaReclaimCore baseStx none (some stx[2][0])
  else
    irAllocaReclaimCore baseStx (some stx[2][0]) (some stx[3][0])

@[tactic irAllocaReclaimComma2Tac]
def evalIrAllocaReclaimComma2 : Tactic := fun stx => withMainContext do
  if ← isNatArgStx stx[3] then
    irAllocaReclaimCore stx[1] (some stx[3]) none
  else
    irAllocaReclaimCore stx[1] none (some stx[3])

@[tactic irAllocaReclaimComma3Tac]
def evalIrAllocaReclaimComma3 : Tactic := fun stx => withMainContext do
  irAllocaReclaimCore stx[1] (some stx[3]) (some stx[5])

private inductive ConseqGoalKind where
  | ir (gk : IRGoalKind)
  | entails (P Q : Expr)

private def ConseqGoalKind.pre : ConseqGoalKind → Expr
  | .ir gk => gk.pre
  | .entails P _ => P

private def parseConseqGoal? (tgt : Expr) : MetaM (Option ConseqGoalKind) := do
  if let some gk ← parseIRGoal? tgt then
    return some (.ir gk)
  let t0 := tgt.cleanupAnnotations
  let t ← if t0.isAppOfArity ``AtomSep.Entails 2 then pure t0 else whnfR t0
  let t := t.cleanupAnnotations
  if t.isAppOfArity ``AtomSep.Entails 2 then
    return some (.entails (t.getArg! 0) (t.getArg! 1))
  return none

/-- Apply consequence `P ⊢ newP` on a `wpOps`, `IRReaches`, `IRReachesExit`, or `P ⊢ Q` goal. -/
private def applyIRConseq (mvarId : MVarId) (gk : ConseqGoalKind) (newP hEnt : Expr) : TacticM MVarId := do
  match gk with
  | .ir (.wpOps callees ab ops env P k) =>
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
    mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps.conseq)
      #[callees, ab, ops, env, P, newP, k, hEnt, nextMVar])
    return nextMVar.mvarId!
  | .ir (.irReaches fn callees ab post tailPost bid args P) =>
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, newP, tailPost])
    mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.conseq)
      #[fn, callees, ab, post, tailPost, bid, args, P, newP, hEnt, nextMVar])
    return nextMVar.mvarId!
  | .ir (.irReachesExit fn callees ab post tailPost exitHook bid args P) =>
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkAppN (mkConst ``VDec.IR.IRReachesExit)
        #[fn, callees, ab, post, tailPost, exitHook, bid, args, newP])
    mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.conseq)
      #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, newP, hEnt, nextMVar])
    return nextMVar.mvarId!
  | .entails P Q =>
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar
      (mkApp2 (mkConst ``AtomSep.Entails) newP Q)
    mvarId.assign (mkApp5 (mkConst ``AtomSep.Entails.trans) P newP Q hEnt nextMVar)
    return nextMVar.mvarId!

/-- Simplify common merged byte-list patterns (`leBytes128 (word128OfBytesLE (bs.take 16) 0) ++ ...`,
    `bs.take k ++ bs.drop k`, `bs.take k1 ++ (bs.drop k1).take k2`), returning `(bs', hEq : bs1 ++ bs2 = bs')`. -/
private def simplifyMergedBytes? (bs1 bs2 : Expr) : TacticM (Option (Expr × Expr)) := do
  let listBv8Ty := mkApp (mkConst ``List [Level.zero]) bv8Ty
  let b1 := bs1.cleanupAnnotations
  let b2 := bs2.cleanupAnnotations
  -- Pattern 1: `leBytes128 (word128OfBytesLE (bs.take 16) 0) ++ leBytes128 (word128OfBytesLE (bs.drop 16) 0) = bs`
  if b1.isAppOfArity ``Arm64.leBytes128 1 && b2.isAppOfArity ``Arm64.leBytes128 1 then
    if let some srcBs ← matchPairQCopySource? (b1.getArg! 0) (b2.getArg! 0) then
      if let some hlen ← proveListLenEq? srcBs 32 then
        let hEq := mkApp2 (mkConst ``VDec.IR.leBytes128_word128OfBytesLE_pair) srcBs hlen
        return some (srcBs, hEq)
  -- Pattern 2: `bs.take k ++ bs.drop k = bs`
  if b1.isAppOfArity ``List.take 3 && b2.isAppOfArity ``List.drop 3 then
    if ← withReducible (isDefEq (b1.getArg! 1) (b2.getArg! 1)) then
      if ← withReducible (isDefEq (b1.getArg! 2) (b2.getArg! 2)) then
        let bs := b1.getArg! 2
        let k := b1.getArg! 1
        let hEq := mkApp3 (mkConst ``List.take_append_drop [Level.zero]) bv8Ty k bs
        return some (bs, hEq)
  -- Pattern 3: `bs.take k1 ++ (bs.drop k1).take k2 = bs.take (k1 + k2)`
  if b1.isAppOfArity ``List.take 3 && b2.isAppOfArity ``List.take 3 then
    let inner2 := (b2.getArg! 2).cleanupAnnotations
    if inner2.isAppOfArity ``List.drop 3 then
      if ← withReducible (isDefEq (b1.getArg! 1) (inner2.getArg! 1)) then
        if ← withReducible (isDefEq (b1.getArg! 2) (inner2.getArg! 2)) then
          let bs := b1.getArg! 2
          let k1 := b1.getArg! 1
          let k2 := b2.getArg! 1
          let sumK ← match getNatLit? k1, getNatLit? k2 with
            | some n1, some n2 => pure (mkNatLit (n1 + n2))
            | _, _ => mkAppM ``HAdd.hAdd #[k1, k2]
          let res := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty sumK bs
          let hEq := mkApp4 (mkConst ``VDec.IR.list_take_append_drop_take [Level.zero]) bv8Ty bs k1 k2
          let _ := listBv8Ty
          return some (res, hEq)
  return none

/-- Merge two adjacent 16-byte `ptsTo` cells from a `.storePairQ` (`leBytes128 ...`, or `bs.take 16` +
    `bs.drop 16`) into a single 32-byte `ptsTo` cell across the precondition `P`. -/
private def mergePairQ32Core : TacticM Unit := do
  let mut mergedAny := false
  while true do
    let mvarId ← getMainGoal
    let stepOk ← mvarId.withContext do
      let tgt ← instantiateMVars (← mvarId.getType)
      let some gk ← parseConseqGoal? tgt | return false
      let P := gk.pre
      let atoms := collectSepAtoms P
      let mut pts : Array (Nat × Expr × Expr × Expr × Expr) := #[]
      for i in [0 : atoms.size] do
        let a := atoms[i]!.cleanupAnnotations
        if a.isAppOfArity ``AtomSep.ptsTo 3 then
          pts := pts.push (i, a, a.getArg! 0, a.getArg! 1, a.getArg! 2)
        else if a.isAppOfArity ``AtomSep.ptsToU128 3 then
          pts := pts.push (i, a, a.getArg! 0, a.getArg! 1, mkApp (mkConst ``Arm64.leBytes128) (a.getArg! 2))
      let mut found : Option (Expr × Expr × Expr × Expr) := none
      for (i1, a1, addr1, dq1, bs1) in pts do
        if found.isSome then break
        let wantAddr2 ← mkBv64AddConst addr1 16
        for (i2, a2, addr2, dq2, bs2) in pts do
          if i1 == i2 then continue
          if !(← withReducible (isDefEq dq1 dq2)) then continue
          let haddr? ← match ← matchAddrFast? wantAddr2 addr2 with
            | some (some p) => pure (some p)
            | some none => pure none
            | none => tryBvOmegaEq wantAddr2 addr2
          let some haddr := haddr? | continue
          let b1 := bs1.cleanupAnnotations
          let b2 := bs2.cleanupAnnotations
          -- Case 1: `leBytes128 (word128OfBytesLE (bs.take 16) 0)` + `leBytes128 (word128OfBytesLE (bs.drop 16) 0)`
          if b1.isAppOfArity ``Arm64.leBytes128 1 && b2.isAppOfArity ``Arm64.leBytes128 1 then
            if let some srcBs ← matchPairQCopySource? (b1.getArg! 0) (b2.getArg! 0) then
              if let some hlen ← proveListLenEq? srcBs 32 then
                let outAtom := mkApp3 (mkConst ``AtomSep.ptsTo) addr1 dq1 srcBs
                let hEq := mkAppN (mkConst ``VDec.IR.ptsTo_merge_pairQ_32_at)
                  #[addr1, addr2, dq1, srcBs, haddr, hlen]
                let hEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj a1 a2) outAtom hEq
                found := some (a1, a2, outAtom, hEnt)
                break
          -- Case 2: `bs.take 16` + `bs.drop 16`
          if b1.isAppOfArity ``List.take 3 && b2.isAppOfArity ``List.drop 3 then
            if getNatLit? (b1.getArg! 1) == some 16 && getNatLit? (b2.getArg! 1) == some 16 then
              if ← withReducible (isDefEq (b1.getArg! 2) (b2.getArg! 2)) then
                let srcBs := b1.getArg! 2
                if let some hbnd ← proveListLenGe? srcBs 16 none then
                  let outAtom := mkApp3 (mkConst ``AtomSep.ptsTo) addr1 dq1 srcBs
                  let hEnt := mkAppN (mkConst ``VDec.IR.ptsTo_remerge_prefix_at)
                    #[addr1, addr2, dq1, srcBs, mkNatLit 16, haddr, hbnd]
                  found := some (a1, a2, outAtom, hEnt)
                  break
          -- Case 3: general `leBytes128 v1` + `leBytes128 v2`
          if b1.isAppOfArity ``Arm64.leBytes128 1 && b2.isAppOfArity ``Arm64.leBytes128 1 then
            let v1 := b1.getArg! 0
            let v2 := b2.getArg! 0
            let mergedBs ← mkAppM ``HAppend.hAppend #[b1, b2]
            let outAtom := mkApp3 (mkConst ``AtomSep.ptsTo) addr1 dq1 mergedBs
            let hEq := mkAppN (mkConst ``VDec.IR.ptsTo_merge_pairQ_leBytes_at)
              #[addr1, addr2, dq1, v1, v2, haddr]
            let hEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj a1 a2) outAtom hEq
            found := some (a1, a2, outAtom, hEnt)
            break
      let some (a1, a2, outAtom, hMerge) := found | return false
      let (matchedPair, frameR, hPullEq) ← pullAtomListEq P [a1, a2]
      let hPullEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj matchedPair frameR) hPullEq
      let newP := mkSepConj outAtom frameR
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) matchedPair outAtom frameR hMerge
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj matchedPair frameR) newP
        hPullEnt hMono
      let nextId ← applyIRConseq mvarId gk newP hFull
      replaceMainGoal [nextId]
      return true
    if !stepOk then break
    mergedAny := true
  if !mergedAny then
    throwError "merge_pairQ_32: no adjacent 16-byte `ptsTo` pair found in precondition"

/-- Merge adjacent 16-byte `.storePairQ` `ptsTo` cells into a single 32-byte `ptsTo` cell. -/
syntax (name := mergePairQ32Tac) "merge_pairQ_32" : tactic
syntax (name := irMergePairQ32Tac) "ir_merge_pairQ_32" : tactic

@[tactic mergePairQ32Tac]
def evalMergePairQ32 : Tactic := fun _ => withMainContext mergePairQ32Core

@[tactic irMergePairQ32Tac]
def evalIrMergePairQ32 : Tactic := fun _ => withMainContext mergePairQ32Core

/-- Greedily merge contiguous initialized `ptsTo` / `ptsToU*` cells starting at `base` (up to
    optional `total` bytes) into a single `ptsTo base dq (...)` cell, simplifying `take`/`drop`
    and `leBytes128 (word128OfBytesLE ...)` roundtrips. -/
private def irPtsToMergeCore (baseStx : Syntax) (totalStx? : Option Syntax) : TacticM Unit := do
  let mvarId ← getMainGoal
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseConseqGoal? tgt
    | throwError "ir_ptsTo_merge: goal is not a `wpOps`, `IRReaches`, `IRReachesExit`, or `⊢` judgment"
  let P := gk.pre
  let baseExpr ← elabTerm baseStx (some bv64Ty)
  let totalLimit? : Option Nat ← match totalStx? with
    | some tStx =>
      let te ← elabTerm tStx (some (mkConst ``Nat))
      match getNatLit? te with
      | some n => pure (some n)
      | none => pure (getNatLit? (← whnf te))
    | none => pure none
  let atoms := collectSepAtoms P
  let mut used := Array.replicate atoms.size false
  -- Discover contiguous `ptsTo` / `ptsToU*` atoms with the same `dq` starting at `baseExpr`.
  let mut chain : Array (Expr × Expr × Expr × Nat × Expr) := #[]
  let mut dqRef? : Option Expr := none
  let mut off : Nat := 0
  while true do
    if let some lim := totalLimit? then
      if off >= lim then break
    let wantAddr ← if off == 0 then pure baseExpr else mkBv64AddConst baseExpr off
    let mut found : Option (Nat × Expr × Expr × Expr × Nat × Expr) := none
    for i in [0 : atoms.size] do
      if used[i]! then continue
      if let some (cellAddr, dq, bs, sz) ← asPtsToSpan? atoms[i]! false then
        if sz == 0 then continue
        let fits : Bool := match totalLimit? with
          | some lim => off + sz <= lim
          | none => true
        if !fits then continue
        let dqOk ← match dqRef? with
          | none => pure true
          | some dq0 => withReducible (isDefEq dq0 dq)
        if !dqOk then continue
        let haddr? ← match ← matchAddrFast? wantAddr cellAddr with
          | some (some p) => pure (some p)
          | some none => pure none
          | none => tryBvOmegaEq wantAddr cellAddr
        if let some haddr := haddr? then
          found := some (i, atoms[i]!, cellAddr, bs, sz, haddr)
          if dqRef?.isNone then dqRef? := some dq
          break
    match found with
    | none => break
    | some (i, atom, cellAddr, bs, sz, haddr) =>
      used := used.set! i true
      chain := chain.push (atom, cellAddr, bs, sz, haddr)
      off := off + sz
  if chain.size < 2 then
    throwError "ir_ptsTo_merge: need at least 2 contiguous `ptsTo` / `ptsToU*` cells starting at {baseExpr}"
  let some dq := dqRef? | throwError "ir_ptsTo_merge: internal error"
  -- Perform pairwise merges left-to-right on the goal so every intermediate proof is linear and local.
  let (firstAtom, firstAddr, firstBs, firstSz, hFirstAddr) := chain[0]!
  let mut curGoal := mvarId
  let mut curAtom := firstAtom
  let mut curAddr := firstAddr
  let mut curBs := firstBs
  let mut curLen := firstSz
  -- Align first atom's address to `baseExpr` if needed so subsequent merges align with discovery.
  if !(firstAddr == baseExpr) then
    let alignedAtom := mkApp3 (mkConst ``AtomSep.ptsTo) baseExpr dq firstBs
    let rawFirst := mkApp3 (mkConst ``AtomSep.ptsTo) firstAddr dq firstBs
    let (frameR, hent0) ← pullSingleAtomEnt P firstAtom
    let f := Expr.lam `a bv64Ty (mkApp3 (mkConst ``AtomSep.ptsTo) (.bvar 0) dq firstBs) .default
    let hAddrSymm := mkEqSymm bv64Ty baseExpr firstAddr hFirstAddr
    let hAtomEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
      bv64Ty sepPropTy firstAddr baseExpr f hAddrSymm
    let hAtomEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) rawFirst alignedAtom hAtomEq
    let newP0 := mkSepConj alignedAtom frameR
    let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) rawFirst alignedAtom frameR hAtomEnt
    let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj rawFirst frameR) newP0
      hent0 hMono
    curGoal ← applyIRConseq mvarId gk newP0 hFull
    curAtom := alignedAtom
    curAddr := baseExpr
  for k in [1 : chain.size] do
    let (nextAtom, nextAddr, nextBs, nextSz, _) := chain[k]!
    let (nextG, newAtom, newBs, newLen) ← curGoal.withContext do
      let tgtK ← instantiateMVars (← curGoal.getType)
      let some gkK ← parseConseqGoal? tgtK | throwError "ir_ptsTo_merge: lost goal"
      let PK := gkK.pre
      let some hLen1 ← proveListLenEq? curBs curLen
        | throwError "ir_ptsTo_merge: could not prove length `{curBs}.length = {curLen}`"
      let wantNext ← mkBv64AddConst curAddr curLen
      let hAddr? ← match ← matchAddrFast? wantNext nextAddr with
        | some (some p) => pure (some p)
        | some none => pure none
        | none => tryBvOmegaEq wantNext nextAddr
      let some hAddr := hAddr?
        | throwError "ir_ptsTo_merge: could not prove `{wantNext} = {nextAddr}`"
      let rawMergedBs ← mkAppM ``HAppend.hAppend #[curBs, nextBs]
      let hMerge0 := mkAppN (mkConst ``VDec.IR.ptsTo_merge_at)
        #[curAddr, nextAddr, dq, curBs, nextBs, mkNatLit curLen, hLen1, hAddr]
      let rawOutAtom := mkApp3 (mkConst ``AtomSep.ptsTo) curAddr dq rawMergedBs
      let (finalBs, finalAtom, hMerge) ← match ← simplifyMergedBytes? curBs nextBs with
        | some (simpBs, hBsEq) =>
          let simpAtom := mkApp3 (mkConst ``AtomSep.ptsTo) curAddr dq simpBs
          let f := Expr.lam `xs (mkApp (mkConst ``List [Level.zero]) bv8Ty)
            (mkApp3 (mkConst ``AtomSep.ptsTo) curAddr dq (.bvar 0)) .default
          let hAtomEq := mkApp6 (mkConst ``congrArg [Level.one, Level.one])
            (mkApp (mkConst ``List [Level.zero]) bv8Ty) sepPropTy rawMergedBs simpBs f hBsEq
          let hFullM := mkApp5 (mkConst ``AtomSep.Entails.trans) (mkSepConj curAtom nextAtom)
            rawOutAtom simpAtom hMerge0
            (mkApp3 (mkConst ``AtomSep.Entails.of_eq) rawOutAtom simpAtom hAtomEq)
          pure (simpBs, simpAtom, hFullM)
        | none => pure (rawMergedBs, rawOutAtom, hMerge0)
      let (matchedPair, frameR, hPullEq) ← pullAtomListEq PK [curAtom, nextAtom]
      let hPullEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) PK (mkSepConj matchedPair frameR) hPullEq
      let newP := mkSepConj finalAtom frameR
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) matchedPair finalAtom frameR hMerge
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) PK (mkSepConj matchedPair frameR) newP
        hPullEnt hMono
      let nextG ← applyIRConseq curGoal gkK newP hFull
      return (nextG, finalAtom, finalBs, curLen + nextSz)
    curGoal := nextG
    curAtom := newAtom
    curBs := newBs
    curLen := newLen
  replaceMainGoal [curGoal]

/-- Greedily merge contiguous initialized `ptsTo` / `ptsToU*` cells starting at `base` (up to
    optional `total` bytes) into a single `ptsTo` cell. -/
syntax (name := irPtsToMergeTac)
  "ir_ptsTo_merge" ppSpace colGt term:max (ppSpace colGt term:max)? : tactic
syntax (name := irPtsToMergeCommaTac)
  "ir_ptsTo_merge" ppSpace colGt term "," ppSpace term : tactic

@[tactic irPtsToMergeTac]
def evalIrPtsToMerge : Tactic := fun stx => withMainContext do
  let totalStx? := if stx[2].isNone then none else some stx[2][0]
  irPtsToMergeCore stx[1] totalStx?

@[tactic irPtsToMergeCommaTac]
def evalIrPtsToMergeComma : Tactic := fun stx => withMainContext do
  irPtsToMergeCore stx[1] (some stx[3])

/-- Repeatedly step `.pure` ops and scalar/Q memory ops (`ir_step_mem`), reducing an empty trailing
    `wpOps []` to its block terminator, and stopping cleanly at any `.call`, slice load/store,
    `.undef64`, or terminator. -/
macro "ir_steps" : tactic =>
  `(tactic| (
    try dsimp only [wpBlock, List.reverse, List.reverseAux, List.append]
    try ir_unfold_block_proj
    repeat ir_step_mem
    try (
      (first
        | apply wpOps_nil_jump_intro
        | apply wpOps_nil_condBr_intro
        | apply wpOps_nil_ret_intro
        | apply wpOps_nil_switch_intro
        | apply wpOps_nil_unreachable_intro
        | apply wpOps.nil)
      try dsimp only [evalPureOp, evalCond, envGet, envGetList,
        Val.as64, Val.as32, Val.as128, Val.asFlags,
        List.reverse, List.reverseAux, List.append])))

/-! ## `ir_sep_rw`, `ir_sep_apply`, `ir_open_inv`, and `ir_call` Tactics -/

private def tryCloseIrPropGoal (g : MVarId) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    let tgt ← g.withContext do instantiateMVars (← g.getType)
    if tgt.hasExprMVar then
      -- Only exact `assumption` / `rfl` can safely solve a goal containing unassigned metavariables.
      let ok ← try
          g.assumption
          pure true
        catch _ =>
          try
            g.refl
            pure true
          catch _ => pure false
      if ok then return true
      saved.restore
      return false
    -- 1. Fast Meta-level `True` / `False` / `assumption` / `rfl` / struct-field / small-`And` closer.
    if ← AtomSep.SepTacImpl.tryClosePureBasic g then
      return true
    -- 2. Closed-goal `decide` (skipping open goals avoids wasted `Decidable` typeclass synthesis).
    if !tgt.hasFVar && AtomSep.SepTacImpl.exprSizeBounded tgt 400 ≤ 400 then
      let sDec ← Tactic.saveState
      try
        let savedGoals ← getGoals
        setGoals [g]
        evalTactic (← `(tactic| decide))
        let rem ← getGoals
        setGoals savedGoals
        if rem.isEmpty then return true
        sDec.restore
      catch _ =>
        sDec.restore
    -- 3. Arithmetic-only FVar-pruned `omega` (skips non-arithmetic goals and mixed `And` bundles).
    let env ← getEnv
    if AtomSep.SepTacImpl.isOmegaRelevantProp env tgt then
      if ← AtomSep.SepTacImpl.tryOmegaMeta g then
        return true
    saved.restore
    return false
  catch _ =>
    saved.restore
    return false

private partial def collectIrSepAtoms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``AtomSep.sepConj 2 then
    let acc := collectIrSepAtoms (e.getArg! 0) acc
    collectIrSepAtoms (e.getArg! 1) acc
  else if e.isConstOf ``AtomSep.emp then
    acc
  else
    acc.push e

private def foldIrSepAtoms (atoms : Array Expr) : Expr :=
  if atoms.isEmpty then mkConst ``AtomSep.emp
  else
    let rec go : Nat → Expr → Expr
      | 0, acc => acc
      | k + 1, acc => go k (mkSepConj atoms[k]! acc)
    go (atoms.size - 1) atoms[atoms.size - 1]!

/-- Apply a single `SepProp` rule (`A = B`, `A ⊢ B`, or `A ⊢ |==> B`) to the spatial precondition
    `P` of a `wpOps` or `IRReaches` goal, automatically framing the remainder via
    `AtomSep.pullAtomsToFront` and returning `(newMainGoal, remainingSideGoals)`. -/
private def irSepRwStepCore (mvarId : MVarId) (prf0 : Expr) (symm : Bool) :
    TacticM (MVarId × List MVarId) := mvarId.withContext do
  let tgt ← instantiateMVars (← mvarId.getType)
  let some gk ← parseIRGoal? tgt
    | throwError "ir_sep_rw: goal is not a `wpOps`, `IRReaches`, or `IRReachesExit` judgment"
  let P := gk.pre
  -- Specialize leading forall binders of `prf0`.
  let prf0Ty ← instantiateMVars (← inferType prf0)
  let (mvars, binderInfos, bodyTy) ← forallMetaTelescopeReducing prf0Ty
  let prf := mkAppN prf0 mvars
  let concl ← instantiateMVars bodyTy
  let conclClean := concl.cleanupAnnotations
  -- Classify conclusion: Eq, Entails (with or without bupd).
  let (lhs, rhs, isBupd, mkRuleEnt) ← do
    if conclClean.isAppOfArity ``Eq 3 then
      let eqTy ← instantiateMVars (conclClean.getArg! 0)
      if !(← isDefEq eqTy sepPropTy) then
        throwError "ir_sep_rw: expected `SepProp` equality, got `{conclClean}`"
      let a := conclClean.getArg! 1
      let b := conclClean.getArg! 2
      if symm then
        pure (b, a, false, fun p =>
          mkApp3 (mkConst ``AtomSep.Entails.of_eq) b a (mkEqSymm sepPropTy a b p))
      else
        pure (a, b, false, fun p =>
          mkApp3 (mkConst ``AtomSep.Entails.of_eq) a b p)
    else if conclClean.isAppOfArity ``AtomSep.Entails 2 then
      if symm then
        throwError "ir_sep_rw: cannot reverse (`←`) a one-way entailment `{conclClean}`"
      let a := conclClean.getArg! 0
      let bRaw := (conclClean.getArg! 1).cleanupAnnotations
      if bRaw.isAppOfArity ``AtomSep.bupd 1 then
        pure (a, bRaw.getArg! 0, true, fun p => p)
      else
        pure (a, bRaw, false, fun p => p)
    else
      throwError "ir_sep_rw: rule conclusion `{conclClean}` is neither `A = B`, `A ⊢ B`, nor `A ⊢ |==> B`"
  let pullRes ←
    try
      AtomSep.pullAtomsToFront P lhs (dupPersistent := true)
    catch e =>
      -- Retry with defeq `BitVec.ofNat 64 k ↔ k#64` normalization so `ptsToUninit_add` / `ptsTo_append`
      -- match seamlessly regardless of literal offset spelling.
      let pOfNat := normBv64LitsToOfNat P
      let pLit := normBv64LitsToLit P
      let tryAlt (pAlt : Expr) : MetaM (Option AtomSep.PullFrontResult) :=
        if pAlt == P then pure none
        else
          try
            let r ← AtomSep.pullAtomsToFront pAlt lhs (dupPersistent := true)
            return some r
          catch _ => return none
      match ← tryAlt pOfNat with
      | some r => pure r
      | none =>
        match ← tryAlt pLit with
        | some r => pure r
        | none =>
          throwError "ir_sep_rw: could not find `{← instantiateMVars lhs}` in precondition `{P}`:\n{e.toMessageData}"
  let lhs' ← instantiateMVars lhs
  let rhs' ← instantiateMVars rhs
  let prf' ← instantiateMVars prf
  let R := pullRes.frameExpr
  let hPull : Expr := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj lhs' R) pullRes.eqProof
  let ruleEnt := mkRuleEnt prf'
  let newP := normBv64LitsToLit (mkSepConj rhs' R)
  let nextGoalId ←
    if isBupd then
      let bupdRhs := mkApp (mkConst ``AtomSep.bupd) rhs'
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) lhs' bupdRhs R ruleEnt
      let hFrame := mkApp2 (mkConst ``AtomSep.bupd_frame_r) rhs' R
      let hStep := mkApp5 (mkConst ``AtomSep.Entails.trans) (mkSepConj lhs' R)
        (mkSepConj bupdRhs R) (mkApp (mkConst ``AtomSep.bupd) newP) hMono hFrame
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj lhs' R)
        (mkApp (mkConst ``AtomSep.bupd) newP) hPull hStep
      match gk with
      | .wpOps callees ab ops env _ k =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
        mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps_bupd)
          #[callees, ab, ops, env, P, newP, k, hFull, nextMVar])
        pure nextMVar.mvarId!
      | .irReaches fn callees ab post tailPost bid args _ =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, newP, tailPost])
        mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.bupd)
          #[fn, callees, ab, post, tailPost, bid, args, P, newP, hFull, nextMVar])
        pure nextMVar.mvarId!
      | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``VDec.IR.IRReachesExit)
            #[fn, callees, ab, post, tailPost, exitHook, bid, args, newP])
        mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.bupd)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, newP, hFull, nextMVar])
        pure nextMVar.mvarId!
    else
      let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) lhs' rhs' R ruleEnt
      let hFull := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj lhs' R) newP hPull hMono
      match gk with
      | .wpOps callees ab ops env _ k =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab ops env newP k)
        mvarId.assign (mkAppN (mkConst ``VDec.IR.wpOps.conseq)
          #[callees, ab, ops, env, P, newP, k, hFull, nextMVar])
        pure nextMVar.mvarId!
      | .irReaches fn callees ab post tailPost bid args _ =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``VDec.IR.IRReaches) #[fn, callees, ab, post, bid, args, newP, tailPost])
        mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReaches.conseq)
          #[fn, callees, ab, post, tailPost, bid, args, P, newP, hFull, nextMVar])
        pure nextMVar.mvarId!
      | .irReachesExit fn callees ab post tailPost exitHook bid args _ =>
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkAppN (mkConst ``VDec.IR.IRReachesExit)
            #[fn, callees, ab, post, tailPost, exitHook, bid, args, newP])
        mvarId.assign (mkAppN (mkConst ``VDec.IR.IRReachesExit.conseq)
          #[fn, callees, ab, post, tailPost, exitHook, bid, args, P, newP, hFull, nextMVar])
        pure nextMVar.mvarId!
  -- Discharge or surface unresolved side-obligation metavariables.
  let mut sideGoals : List MVarId := []
  for i in [0 : mvars.size] do
    let mv := mvars[i]!.mvarId!
    if !(← mv.isAssigned) then
      if binderInfos[i]!.isInstImplicit then
        try
          let inst ← synthInstance (← mv.getType)
          mv.assign inst
        catch _ =>
          sideGoals := sideGoals ++ [mv]
      else if ← isProp (← mv.getType) then
        if !(← tryCloseIrPropGoal mv) then
          sideGoals := sideGoals ++ [mv]
      else
        sideGoals := sideGoals ++ [mv]
  return (nextGoalId, sideGoals)

/-- Rewrite the spatial precondition of a `wpOps` or `IRReaches` goal using one or more `SepProp`
    equalities (`A = B`, `←`), entailments (`A ⊢ B`), or inline view-shifts (`A ⊢ |==> B`),
    automatically framing the remaining heap atoms via `AtomSep.pullAtomsToFront`.
    Falls back to `sep_rw` on plain `Entails` / `bupd` / `Reaches` goals. -/
syntax (name := irSepRwTac) "ir_sep_rw " Lean.Parser.Tactic.rwRuleSeq : tactic

@[tactic irSepRwTac]
def evalIrSepRw : Tactic := fun stx => do
  let g0 ← getMainGoal
  let tgt0 ← g0.withContext do instantiateMVars (← g0.getType)
  if (← g0.withContext do parseIRGoal? tgt0).isNone then
    let rwSeq : TSyntax ``Lean.Parser.Tactic.rwRuleSeq := ⟨stx[1]⟩
    evalTactic (← `(tactic| sep_rw $rwSeq))
    return
  let rulesStx := stx[1][1].getSepArgs
  let mut curGoal := g0
  let mut extraGoals : List MVarId := []
  for rule in rulesStx do
    let symm := !rule[0].isNone
    let termStx := rule[1]
    setGoals [curGoal]
    let (prf, holes) ← withMainContext do
      elabTermWithHoles termStx none `ir_sep_rw (allowNaturalHoles := true)
    let (mainNext, sideNext) ← irSepRwStepCore curGoal prf symm
    curGoal := mainNext
    extraGoals := extraGoals ++ sideNext
    for h in holes do
      if !(← h.isAssigned) then
        if !(← tryCloseIrPropGoal h) then
          extraGoals := extraGoals ++ [h]
  setGoals (curGoal :: extraGoals)

/-- Specialize and apply a single `SepProp` equality (`A = B`), entailment (`A ⊢ B`), or view-shift
    (`A ⊢ |==> B`) directly against the spatial precondition of a `wpOps` or `IRReaches` goal,
    automatically framing the remainder. Falls back to `sep_apply` on plain `Entails` / `Reaches`. -/
syntax (name := irSepApplyTac) "ir_sep_apply " term : tactic

@[tactic irSepApplyTac]
def evalIrSepApply : Tactic := fun stx => do
  let termStx : TSyntax `term := ⟨stx[1]⟩
  let g0 ← getMainGoal
  let tgt0 ← g0.withContext do instantiateMVars (← g0.getType)
  if (← g0.withContext do parseIRGoal? tgt0).isNone then
    evalTactic (← `(tactic| sep_apply $termStx))
    return
  let (prf, holes) ← withMainContext do
    elabTermWithHoles termStx none `ir_sep_apply (allowNaturalHoles := true)
  let (mainNext, sideNext) ← irSepRwStepCore g0 prf false
  let mut extraGoals := sideNext
  for h in holes do
    if !(← h.isAssigned) then
      if !(← tryCloseIrPropGoal h) then
        extraGoals := extraGoals ++ [h]
  setGoals (mainNext :: extraGoals)

/-- Repeatedly unpack `|==>`, `∃ₛ`, and `⌜φ⌝` atoms from the leftmost opened region of a `wpOps` or
    `IRReaches` goal, returning `(finalGoal, introducedFVarIds)` in declaration order. -/
private partial def unpackOpenedIrPrefix (mvarId : MVarId) (fvars : Array FVarId := #[]) :
    TacticM (MVarId × Array FVarId) := do
  let tgt ← mvarId.withContext do instantiateMVars (← mvarId.getType)
  let some gk ← mvarId.withContext do parseIRGoal? tgt
    | return (mvarId, fvars)
  let P := gk.pre
  -- Unpack only leading `|==>`, `∃ₛ`, `⌜φ⌝` on the left spine (the newly opened invariant body),
  -- preserving untouched frame atoms on the right.
  let rec hasOpenableLeft (e : Expr) : Option Nat :=
    let c := e.cleanupAnnotations
    if c.isAppOfArity ``AtomSep.bupd 1 then some 0
    else if c.isAppOfArity ``AtomSep.sepExists 2 then some 1
    else if c.isAppOfArity ``AtomSep.pure 1 then some 2
    else if c.isAppOfArity ``AtomSep.sepConj 2 then
      hasOpenableLeft (c.getArg! 0)
    else none
  match hasOpenableLeft P with
  | none => return (mvarId, fvars)
  | some 0 =>
      setGoals [mvarId]
      evalTactic (← `(tactic| ir_bupd))
      unpackOpenedIrPrefix (← getMainGoal) fvars
  | some 1 =>
      setGoals [mvarId]
      let gBefore ← getMainGoal
      let lctxBefore ← gBefore.withContext getLCtx
      let prevFVars := lctxBefore.fvarIdToDecl.toList.map (·.1)
      let freshNm ← gBefore.withContext do mkFreshUserName `x
      let idStx := mkIdent freshNm
      evalTactic (← `(tactic| ir_exists $idStx:ident))
      let gAfter ← getMainGoal
      let newFVar? ← gAfter.withContext do
        let lctxAfter ← getLCtx
        for decl in lctxAfter do
          if !decl.isImplementationDetail && !prevFVars.contains decl.fvarId then
            return some decl.fvarId
        return none
      let fvars' := match newFVar? with | some fv => fvars.push fv | none => fvars
      unpackOpenedIrPrefix gAfter fvars'
  | some _ =>
      setGoals [mvarId]
      let gBefore ← getMainGoal
      let lctxBefore ← gBefore.withContext getLCtx
      let prevFVars := lctxBefore.fvarIdToDecl.toList.map (·.1)
      let freshNm ← gBefore.withContext do mkFreshUserName `h
      let idStx := mkIdent freshNm
      evalTactic (← `(tactic| ir_pure_left $idStx:ident))
      let gAfter ← getMainGoal
      let newFVar? ← gAfter.withContext do
        let lctxAfter ← getLCtx
        for decl in lctxAfter do
          if !decl.isImplementationDetail && !prevFVars.contains decl.fvarId then
            return some decl.fvarId
        return none
      let fvars' := match newFVar? with | some fv => fvars.push fv | none => fvars
      unpackOpenedIrPrefix gAfter fvars'

/-- Flat-split conjunction pure hypotheses among `fvars` to match `sym_open_inv`'s `as [x, h1, h2]`
    semantics. -/
private partial def flattenPureAndFVars (mvarId : MVarId) (fvars : Array FVarId) :
    TacticM (MVarId × Array FVarId) := do
  let mut curGoal := mvarId
  let mut out : Array FVarId := #[]
  for fv in fvars do
    let isAnd ← curGoal.withContext do
      match (← getLCtx).find? fv with
      | some decl => pure (decl.type.cleanupAnnotations.isAppOfArity ``And 2)
      | none => pure false
    if isAnd then
      let (g', subFvs) ← splitAndFVar curGoal fv
      curGoal := g'
      out := out ++ subFvs
    else
      out := out.push fv
  return (curGoal, out)
where
  splitAndFVar (g : MVarId) (fv : FVarId) : TacticM (MVarId × Array FVarId) := do
    let isAnd ← g.withContext do
      match (← getLCtx).find? fv with
      | some decl => pure (decl.type.cleanupAnnotations.isAppOfArity ``And 2)
      | none => pure false
    if !isAnd then return (g, #[fv])
    let sub ← g.cases fv
    if h : sub.size = 1 then
      let s0 := sub[0]
      let mut curG := s0.mvarId
      let mut acc : Array FVarId := #[]
      for f in s0.fields do
        if f.isFVar then
          let (g', subAcc) ← splitAndFVar curG f.fvarId!
          curG := g'
          acc := acc ++ subAcc
      return (curG, acc)
    else
      return (g, #[fv])

/-- Open an invariant lemma (`Inv = ...`, `Inv ⊢ ...`, or `Inv ⊢ |==> ...`) inside a `wpOps` or
    `IRReaches` goal, automatically framing the remainder and unpacking newly exposed `|==>`, `∃ₛ`,
    and `⌜φ⌝` atoms into the local context (mirroring `AtomSep`'s `sym_open_inv`).

    Forms:
    - `ir_open_inv myInv_open`
    - `ir_open_inv myInv_open as [a, b, h1, h2]` (flat `∧`-splitting binder list; `_` discards)
    - `ir_open_inv myInv_open as ⟨a, b, h⟩` (`rcasesPat` destructuring) -/
syntax (name := irOpenInvTac) "ir_open_inv " term (" as " "[" binderIdent,* "]")? : tactic
syntax (name := irOpenInvPatTac) "ir_open_inv " term " as " rcasesPat : tactic

@[tactic irOpenInvTac]
def evalIrOpenInv : Tactic := fun stx => do
  let termStx : TSyntax `term := ⟨stx[1]⟩
  let g0 ← getMainGoal
  let (prf, holes) ← withMainContext do
    elabTermWithHoles termStx none `ir_open_inv (allowNaturalHoles := true)
  let (mainNext, sideNext) ← irSepRwStepCore g0 prf false
  let mut extraGoals := sideNext
  for h in holes do
    if !(← h.isAssigned) then
      if !(← tryCloseIrPropGoal h) then
        extraGoals := extraGoals ++ [h]
  let (unpackedGoal, rawFVars) ← unpackOpenedIrPrefix mainNext
  let finalGoal ←
    if stx[2].isNone then
      pure unpackedGoal
    else
      let bIds := stx[2][2].getSepArgs
      let (flatGoal, flatFVars) ← flattenPureAndFVars unpackedGoal rawFVars
      let mut g := flatGoal
      for k in [0 : flatFVars.size] do
        if k < bIds.size then
          let bId := bIds[k]!
          if bId.isOfKind ``Lean.binderIdent then
            let inner := bId[0]
            if inner.isIdent then
              let nm := inner.getId
              if !nm.isAnonymous && nm != `_ then
                g ← g.rename flatFVars[k]! nm
                g.withContext do
                  Term.addLocalVarInfo inner (mkFVar flatFVars[k]!)
      pure g
  setGoals (finalGoal :: extraGoals)

private def rcasesIrNameOnGoals (goals : List MVarId) (tmpName : Name)
    (patLo : TSyntax `Lean.Parser.Tactic.rcasesPatLo) : TacticM (List MVarId) := do
  -- Fast path: plain identifier `x` (not `_` or `rfl`) just renames the FVar cleanly without
  -- invoking `rcases` (preserving all downstream FVarIds and working on any type).
  let simpleIdent? : Option (TSyntax `ident) := match patLo with
    | `(Lean.Parser.Tactic.rcasesPatLo| $id:ident) =>
        let nm := id.getId
        if !nm.isAnonymous && nm != `_ && nm != `rfl then some id else none
    | _ => none
  let isWildcard : Bool := match patLo with
    | `(Lean.Parser.Tactic.rcasesPatLo| _) => true
    | `(Lean.Parser.Tactic.rcasesPatLo| $id:ident) => id.getId == `_
    | _ => false
  let mut out : List MVarId := []
  for g in goals do
    let fv? ← g.withContext do
      let mut found : Option FVarId := none
      for d in ← getLCtx do
        if !d.isImplementationDetail && d.userName == tmpName then
          found := some d.fvarId
      return found
    let some fv := fv?
      | throwError "ir_open_inv: unpacked hypothesis `{tmpName}` no longer in local context"
    if let some idStx := simpleIdent? then
      let g' ← g.rename fv idStx.getId
      g'.withContext do Term.addLocalVarInfo idStx (mkFVar fv)
      out := out ++ [g']
    else if isWildcard then
      out := out ++ [g]
    else
      let tmpId := mkIdent tmpName
      setGoals [g]
      evalTactic (← `(tactic| rcases $tmpId:ident with $patLo:rcasesPatLo))
      out := out ++ (← getGoals)
  return out

@[tactic irOpenInvPatTac]
def evalIrOpenInvPat : Tactic := fun stx => do
  let termStx : TSyntax `term := ⟨stx[1]⟩
  let pat : TSyntax `rcasesPat := ⟨stx[3]⟩
  let g0 ← getMainGoal
  let (prf, holes) ← withMainContext do
    elabTermWithHoles termStx none `ir_open_inv (allowNaturalHoles := true)
  let (mainNext, sideNext) ← irSepRwStepCore g0 prf false
  let mut extraGoals := sideNext
  for h in holes do
    if !(← h.isAssigned) then
      if !(← tryCloseIrPropGoal h) then
        extraGoals := extraGoals ++ [h]
  let (unpackedGoal, rawFVars) ← unpackOpenedIrPrefix mainNext
  if rawFVars.isEmpty then
    throwErrorAt pat "ir_open_inv: opened invariant produced no existential or pure hypotheses to bind"
  -- Assign unique accessible temporary names up front so `rcases` on an earlier binder can
  -- locate later binders by name even if `rcases` re-creates downstream FVarIds.
  let mut gNamed := unpackedGoal
  let mut tmpNames : Array Name := #[]
  for i in [0 : rawFVars.size] do
    let nm := Name.mkSimple s!"__ir_open_inv_tmp_{i}"
    gNamed ← gNamed.rename rawFVars[i]! nm
    tmpNames := tmpNames.push nm
  let finalGoals ←
    if rawFVars.size == 1 then
      let patLo : TSyntax `Lean.Parser.Tactic.rcasesPatLo ← `(Lean.Parser.Tactic.rcasesPatLo| $pat:rcasesPat)
      rcasesIrNameOnGoals [gNamed] tmpNames[0]! patLo
    else
      -- Unwrap optional outer parentheses `(⟨...⟩)` and match tuple `⟨p₁, ..., pₖ⟩`.
      let patUnwrapped : TSyntax `rcasesPat := match pat with
        | `(rcasesPat| ( $pLo:rcasesPatLo )) =>
            match pLo with
            | `(Lean.Parser.Tactic.rcasesPatLo| $p:rcasesPat) => p
            | _ => pat
        | _ => pat
      match patUnwrapped with
      | `(rcasesPat| ⟨ $[$ps:rcasesPatLo],* ⟩) =>
          if ps.size < rawFVars.size then
            throwErrorAt pat
              "ir_open_inv: pattern has {ps.size} component(s), expected at least {rawFVars.size} for the unpacked existential/pure binders"
          let mut curGoals : List MVarId := [gNamed]
          let n := rawFVars.size
          for i in [0 : n - 1] do
            curGoals ← rcasesIrNameOnGoals curGoals tmpNames[i]! ps[i]!
          -- Last unpacked binder absorbs either the final pattern or a tuple of trailing patterns
          -- (e.g. `⌜h1 ∧ h2⌝` matched by `..., h1, h2`).
          let lastPat : TSyntax `Lean.Parser.Tactic.rcasesPatLo ←
            if ps.size == n then
              pure ps[n - 1]!
            else
              let tailPs := ps.extract (n - 1) ps.size
              `(Lean.Parser.Tactic.rcasesPatLo| ⟨ $[$tailPs:rcasesPatLo],* ⟩)
          rcasesIrNameOnGoals curGoals tmpNames[n - 1]! lastPat
      | _ =>
          throwErrorAt pat
            "ir_open_inv: opened invariant produced {rawFVars.size} binders; expected a tuple pattern `⟨p₁, ..., pₖ⟩` (or bracket list `as [...]`)"
  setGoals (finalGoals ++ extraGoals)

/-! ### `ir_call` Tactic (1-Line `Op.call` / `Op.callIndirect` / `Term.tailCall` Stepping) -/

private def irAbiUnfoldDecls : Array Name := #[
  ``VDec.IR.IRCallSpec.pre, ``VDec.IR.IRCallSpec.post,
  ``VDec.IR.envGet, ``VDec.IR.envGetList,
  ``VDec.IR.Val.as64, ``VDec.IR.Val.as32,
  `VDec.Lift.abiCallSpec, `VDec.Lift.abiCallSpecSret,
  `VDec.Lift.abiCallSpecAddr, `VDec.Lift.abiCallSpecAddrSret, `VDec.Lift.abiCallSpecLocs
]

private def irAbiSimpLemmas : Array Name := #[
  `VDec.Lift.abiCallPre_0, `VDec.Lift.abiCallPre_1, `VDec.Lift.abiCallPre_2,
  `VDec.Lift.abiCallPre_3, `VDec.Lift.abiCallPre_4, `VDec.Lift.abiCallPre_5,
  `VDec.Lift.abiCallPre_6, `VDec.Lift.abiCallPre_7, `VDec.Lift.abiCallPre_8,
  `VDec.Lift.abiCallPreSret_0, `VDec.Lift.abiCallPreSret_1, `VDec.Lift.abiCallPreSret_2,
  `VDec.Lift.abiCallPreSret_3, `VDec.Lift.abiCallPreSret_4, `VDec.Lift.abiCallPreSret_5,
  `VDec.Lift.abiCallPreSret_6, `VDec.Lift.abiCallPreSret_7, `VDec.Lift.abiCallPreSret_8,
  `VDec.Lift.abiCallPost_0, `VDec.Lift.abiCallPost_1, `VDec.Lift.abiCallPost_2,
  `VDec.Lift.abiCallPostSret_0, `VDec.Lift.abiCallPostSret_1, `VDec.Lift.abiCallPostSret_2,
  `VDec.Lift.abiCallPostLocs_0, `VDec.Lift.abiCallPostLocs_1, `VDec.Lift.abiCallPostLocs_2,
  `VDec.Lift.abiCallPostAddr_0_0, `VDec.Lift.abiCallPostAddr_0_1, `VDec.Lift.abiCallPostAddr_0_2,
  `VDec.Lift.abiCallPostAddr_1_0, `VDec.Lift.abiCallPostAddr_1_1, `VDec.Lift.abiCallPostAddr_1_2,
  `VDec.Lift.abiCallPostAddr_2_0, `VDec.Lift.abiCallPostAddr_2_1, `VDec.Lift.abiCallPostAddr_2_2,
  `VDec.Lift.abiCallPostAddr_3_0, `VDec.Lift.abiCallPostAddr_3_1, `VDec.Lift.abiCallPostAddr_3_2,
  `VDec.Lift.abiCallPostAddr_4_0, `VDec.Lift.abiCallPostAddr_4_1, `VDec.Lift.abiCallPostAddr_4_2,
  `VDec.Lift.abiCallPostAddr_5_0, `VDec.Lift.abiCallPostAddr_5_1, `VDec.Lift.abiCallPostAddr_5_2,
  `VDec.Lift.abiCallPostAddr_6_0, `VDec.Lift.abiCallPostAddr_6_1, `VDec.Lift.abiCallPostAddr_6_2,
  `VDec.Lift.abiCallPostAddr_7_0, `VDec.Lift.abiCallPostAddr_7_1, `VDec.Lift.abiCallPostAddr_7_2,
  `VDec.Lift.abiCallPostAddr_8_0, `VDec.Lift.abiCallPostAddr_8_1, `VDec.Lift.abiCallPostAddr_8_2,
  `VDec.Lift.abiCallPostAddrSret_0_0, `VDec.Lift.abiCallPostAddrSret_0_1, `VDec.Lift.abiCallPostAddrSret_0_2,
  `VDec.Lift.abiCallPostAddrSret_1_0, `VDec.Lift.abiCallPostAddrSret_1_1, `VDec.Lift.abiCallPostAddrSret_1_2,
  `VDec.Lift.abiCallPostAddrSret_2_0, `VDec.Lift.abiCallPostAddrSret_2_1, `VDec.Lift.abiCallPostAddrSret_2_2,
  `VDec.Lift.abiCallPostAddrSret_3_0, `VDec.Lift.abiCallPostAddrSret_3_1, `VDec.Lift.abiCallPostAddrSret_3_2,
  `VDec.Lift.abiCallPostAddrSret_4_0, `VDec.Lift.abiCallPostAddrSret_4_1, `VDec.Lift.abiCallPostAddrSret_4_2,
  `VDec.Lift.abiCallPostAddrSret_5_0, `VDec.Lift.abiCallPostAddrSret_5_1, `VDec.Lift.abiCallPostAddrSret_5_2,
  `VDec.Lift.abiCallPostAddrSret_6_0, `VDec.Lift.abiCallPostAddrSret_6_1, `VDec.Lift.abiCallPostAddrSret_6_2,
  `VDec.Lift.abiCallPostAddrSret_7_0, `VDec.Lift.abiCallPostAddrSret_7_1, `VDec.Lift.abiCallPostAddrSret_7_2,
  `VDec.Lift.abiCallPostAddrSret_8_0, `VDec.Lift.abiCallPostAddrSret_8_1, `VDec.Lift.abiCallPostAddrSret_8_2,
  `VDec.Lift.regsOfArgs_0, `VDec.Lift.regsOfArgs_1, `VDec.Lift.regsOfArgs_2,
  `VDec.Lift.regsOfArgs_3, `VDec.Lift.regsOfArgs_4, `VDec.Lift.regsOfArgs_5,
  `VDec.Lift.regsOfArgs_6, `VDec.Lift.regsOfArgs_7, `VDec.Lift.regsOfArgs_8,
  `VDec.Lift.regsOfArgsSret_0, `VDec.Lift.regsOfArgsSret_1, `VDec.Lift.regsOfArgsSret_2,
  `VDec.Lift.regsOfArgsSret_3, `VDec.Lift.regsOfArgsSret_4, `VDec.Lift.regsOfArgsSret_5,
  `VDec.Lift.regsOfArgsSret_6, `VDec.Lift.regsOfArgsSret_7, `VDec.Lift.regsOfArgsSret_8,
  ``ite_true, ``ite_false, ``dite_true, ``dite_false,
  ``Bool.true_eq_false, ``Bool.false_eq_true, ``decide_true, ``decide_false,
  ``not_true_eq_false, ``not_false_eq_true
]

private def mkIrAbiSimpCtx (extraUnfold? : Option Name := none) : MetaM Simp.Context := do
  let baseThms ← getOrBuildCachedSimpThms irAbiBaseSimpThmsCache irAbiUnfoldDecls irAbiSimpLemmas
    (checkContains := true)
  let thms ← match extraUnfold? with
    | some c =>
      let env ← getEnv
      if let some (.defnInfo _) := env.find? c then
        baseThms.addDeclToUnfold c
      else
        pure baseThms
    | none => pure baseThms
  mkIrSimpCtxFromThms thms irAbiSimpCfg

private def irAbiSpecHeadConst? (spec : Expr) : Option Name :=
  let s := spec.cleanupAnnotations
  let abiE? :=
    if s.isAppOfArity `VDec.Lift.abiCallSpec 3 then some (s.getArg! 2)
    else if s.isAppOfArity `VDec.Lift.abiCallSpecSret 3 then some (s.getArg! 2)
    else if s.isAppOfArity `VDec.Lift.abiCallSpecAddr 3 then some (s.getArg! 2)
    else if s.isAppOfArity `VDec.Lift.abiCallSpecAddrSret 3 then some (s.getArg! 2)
    else if s.isAppOfArity `VDec.Lift.abiCallSpecLocs 3 then some (s.getArg! 2)
    else none
  match abiE? with
  | some abiE =>
      match abiE.cleanupAnnotations.getAppFn.constName? with
      | some c => if c == `AtomSep.AbiSpec.mk then none else some c
      | none => none
  | none => none

private def reduceIrAbiExpr (e : Expr) (extraUnfold? : Option Name := none) :
    MetaM (Expr × Expr) := do
  let ctx ← mkIrAbiSimpCtx extraUnfold?
  let (res, _) ← Meta.simp e ctx #[]
  let eqPrf := res.proof?.getD (mkEqRefl sepPropTy res.expr)
  return (res.expr, eqPrf)

private partial def decomposeIrHasCall (g : MVarId) (eqs : Array MVarId)
    (others : Array MVarId) (witnesses : Array MVarId) :
    MetaM (Array MVarId × Array MVarId × Array MVarId) := do
  let ty := (← instantiateMVars (← g.getType)).headBeta
  if ty.isAppOfArity ``Exists 2 then
    let u := ty.getAppFn.constLevels![0]!
    let α := ty.getArg! 0
    let p := ty.getArg! 1
    let w ← mkFreshExprMVar (some α)
    let bodyTy := (p.beta #[w]).headBeta
    let body ← mkFreshExprSyntheticOpaqueMVar bodyTy
    g.assign (mkApp4 (mkConst ``Exists.intro [u]) α p w body)
    if ← isProp α then
      decomposeIrHasCall body.mvarId! eqs (others.push w.mvarId!) witnesses
    else
      decomposeIrHasCall body.mvarId! eqs others (witnesses.push w.mvarId!)
  else if ty.isAppOfArity ``And 2 then
    let p1 := ty.getArg! 0
    let p2 := ty.getArg! 1
    let g1 ← mkFreshExprSyntheticOpaqueMVar p1
    let g2 ← mkFreshExprSyntheticOpaqueMVar p2
    g.assign (mkApp4 (mkConst ``And.intro) p1 p2 g1 g2)
    let (e1, o1, w1) ← decomposeIrHasCall g1.mvarId! eqs others witnesses
    decomposeIrHasCall g2.mvarId! e1 o1 w1
  else if ty.isAppOfArity ``Eq 3 then
    return (eqs.push g, others, witnesses)
  else
    return (eqs, others.push g, witnesses)

private def tryProveIrHasCallCore (predConst callees key spec : Expr) :
    TacticM (Option (Expr × List MVarId)) := do
  let hasCallTy := mkApp3 predConst callees key spec
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if ← isDefEq decl.type hasCallTy then
      return some (decl.toExpr, [])
  let saved ← Tactic.saveState
  try
    let mvar ← mkFreshExprSyntheticOpaqueMVar hasCallTy
    let baseThms ← getOrBuildCachedSimpThms irHasCallBaseSimpThmsCache
      #[``VDec.IR.CalleeEnv.hasCall, ``VDec.IR.CalleeEnv.hasCallAddr,
        ``VDec.IR.envGet, ``VDec.IR.Val.as64,
        `VDec.Lift.calleeEnvOfList, `VDec.Lift.calleeEnvOfListWithAddr, `VDec.Lift.calleePredAt]
      #[] (checkContains := true)
    let env ← getEnv
    let thms ← match callees.cleanupAnnotations.getAppFn.constName? with
      | some c =>
        if c != ``VDec.IR.CalleeEnv.mk then
          if let some (.defnInfo _) := env.find? c then
            baseThms.addDeclToUnfold c
          else
            pure baseThms
        else
          pure baseThms
      | none => pure baseThms
    let simpCtx ← mkIrSimpCtxFromThms thms
    let (res, _) ← Meta.simp hasCallTy simpCtx #[]
    let redTy := res.expr
    let redMVar ← mkFreshExprSyntheticOpaqueMVar redTy
    let (eqGoals, otherGoals, witnessMVars) ← decomposeIrHasCall redMVar.mvarId! #[] #[] #[]
    for eg in eqGoals do
      let egTy ← instantiateMVars (← eg.getType)
      if egTy.isAppOfArity ``Eq 3 then
        let lhs := egTy.getArg! 1
        let rhs := egTy.getArg! 2
        if ← isDefEq lhs rhs then
          eg.assign (← Meta.mkEqRefl lhs)
        else
          saved.restore
          return none
      else
        saved.restore
        return none
    let mut remOthers : List MVarId := []
    for og in otherGoals do
      if !(← tryCloseIrPropGoal og) then
        remOthers := remOthers ++ [og]
    -- Ensure every existential witness metavariable is assigned so no dangling placeholders leak.
    for wm in witnessMVars do
      if !(← wm.isAssigned) then
        let wmTy ← instantiateMVars (← wm.getType)
        let resolved ← do
          if ← isProp wmTy then
            tryCloseIrPropGoal wm
          else if (← isClass? wmTy).isSome then
            try
              let inst ← synthInstance wmTy
              wm.assign inst
              pure true
            catch _ => pure false
          else
            pure false
        if !resolved then
          saved.restore
          return none
    let redPrf ← instantiateMVars redMVar
    let fullPrf := match res.proof? with
      | some hEq => mkApp4 (mkConst ``Eq.mpr [Level.zero]) hasCallTy redTy hEq redPrf
      | none => redPrf
    mvar.mvarId!.assign fullPrf
    return some (← instantiateMVars mvar, remOthers)
  catch _ =>
    saved.restore
    return none

private partial def irListLen? (e : Expr) : Option Nat :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity ``List.nil 1 then some 0
  else if e.isAppOfArity ``List.cons 3 then
    (irListLen? (e.getArg! 2)).map (· + 1)
  else none

private def filterUnassignedMVars (ms : List MVarId) : MetaM (List MVarId) :=
  ms.filterM fun m => return !(← m.isAssigned)

private def proveSpecIsSret (spec isSretExpr : Expr) : TacticM (Expr × List MVarId) := do
  let lhs := mkApp (mkConst ``VDec.IR.IRCallSpec.isSret) spec
  let eqTy ← mkEq lhs isSretExpr
  if ← isDefEq lhs isSretExpr then
    return (← Lean.Meta.mkEqRefl isSretExpr, [])
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if ← isDefEq decl.type eqTy then
      return (decl.toExpr, [])
  let mv ← mkFreshExprSyntheticOpaqueMVar eqTy
  return (mv, [mv.mvarId!])

private def resolveIrSpecAndHasCall (isIndirect : Bool) (isSret : Bool) (callees key argIdxs : Expr)
    (rc? : Option Nat) (specArg? : Option (TSyntax `term)) :
    TacticM (Expr × Expr × List MVarId) := do
  let predName := if isIndirect then ``VDec.IR.CalleeEnv.hasCallAddr else ``VDec.IR.CalleeEnv.hasCall
  let predConst := mkConst predName
  match specArg? with
  | none =>
      let lctx ← getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty := decl.type.cleanupAnnotations
        if ty.isAppOfArity predName 3 then
          if (← isDefEq (ty.getArg! 0) callees) && (← isDefEq (ty.getArg! 1) key) then
            return (← instantiateMVars (ty.getArg! 2), decl.toExpr, [])
      let specMVar ← mkFreshExprMVar (some (mkConst ``VDec.IR.IRCallSpec))
      if let some (hcall, side) ← tryProveIrHasCallCore predConst callees key specMVar then
        let specVal ← instantiateMVars specMVar
        if !(← hasAssignableMVar specVal) then
          return (specVal, hcall, side)
      throwError "ir_call: could not auto-infer callee spec; pass `ir_call <spec>` or `ir_call <hcall>`"
  | some stx =>
      let (e, rawHoles) ← elabTermWithHoles stx none `ir_call (allowNaturalHoles := true)
      let eTy ← instantiateMVars (← inferType e)
      -- Case 1: explicit `hcall : callees.hasCall sym spec` (or `hasCallAddr`).
      if eTy.cleanupAnnotations.isAppOfArity predName 3 then
        let specMVar ← mkFreshExprMVar (some (mkConst ``VDec.IR.IRCallSpec))
        let wantTy := mkApp3 predConst callees key specMVar
        if ← isDefEq eTy wantTy then
          let holes ← filterUnassignedMVars rawHoles
          return (← instantiateMVars specMVar, e, holes)
        throwError "ir_call: proof `{stx}` has type `{eTy}`, expected `{wantTy}`"
      -- Case 2: explicit `IRCallSpec`.
      if ← isDefEq eTy (mkConst ``VDec.IR.IRCallSpec) then
        if let some (hcall, side) ← tryProveIrHasCallCore predConst callees key e then
          let holes ← filterUnassignedMVars rawHoles
          return (e, hcall, holes ++ side)
        let hcallMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp3 predConst callees key e)
        let holes ← filterUnassignedMVars rawHoles
        return (e, hcallMVar, holes ++ [hcallMVar.mvarId!])
      -- Case 3: explicit `AtomSep.AbiSpec` (when `VDec.Lift.AbiBridge` is loaded).
      let env ← getEnv
      if env.contains `AtomSep.AbiSpec && (← isDefEq eTy (mkConst `AtomSep.AbiSpec)) then
        let some nArgs := irListLen? argIdxs
          | throwError "ir_call: cannot infer arg count from `{argIdxs}`; pass an explicit `IRCallSpec`"
        let rcs : List Nat := match rc? with | some rc => [rc] | none => [0, 1, 2]
        let mut cands : Array Expr := #[]
        for rc in rcs do
          if isIndirect then
            if isSret && nArgs ≥ 1 && env.contains `VDec.Lift.abiCallSpecAddrSret then
              cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpecAddrSret) (mkNatLit (nArgs - 1)) (mkNatLit rc) e)
            if env.contains `VDec.Lift.abiCallSpecAddr then
              cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpecAddr) (mkNatLit nArgs) (mkNatLit rc) e)
            if !isSret && nArgs ≥ 1 && env.contains `VDec.Lift.abiCallSpecAddrSret then
              cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpecAddrSret) (mkNatLit (nArgs - 1)) (mkNatLit rc) e)
          if env.contains `VDec.Lift.abiCallSpec then
            cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpec) (mkNatLit nArgs) (mkNatLit rc) e)
          if nArgs ≥ 1 && env.contains `VDec.Lift.abiCallSpecSret then
            cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpecSret) (mkNatLit (nArgs - 1)) (mkNatLit rc) e)
          if !isIndirect && env.contains `VDec.Lift.abiCallSpecAddr then
            cands := cands.push (mkApp3 (mkConst `VDec.Lift.abiCallSpecAddr) (mkNatLit nArgs) (mkNatLit rc) e)
        if cands.isEmpty then
          throwError "ir_call: `AbiSpec` argument requires importing `ProofLib.VDec.Lift.AbiBridge`"
        let mut best? : Option (Expr × Expr × List MVarId) := none
        for cand in cands do
          if let some (hcall, side) ← tryProveIrHasCallCore predConst callees key cand then
            let holes ← filterUnassignedMVars rawHoles
            if side.isEmpty then
              return (cand, hcall, holes)
            if best?.isNone then
              best? := some (cand, hcall, holes ++ side)
        if let some res := best? then
          return res
        let fallback := cands[0]!
        let hcallMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp3 predConst callees key fallback)
        let holes ← filterUnassignedMVars rawHoles
        return (fallback, hcallMVar, holes ++ [hcallMVar.mvarId!])
      throwError "ir_call: argument `{stx}` has type `{eTy}`; expected `IRCallSpec`, `AbiSpec`, or `hasCall`"

private def buildIrPureAugmentedPreEnt (spatial target : Expr) (pures : Array Expr) :
    TacticM (Expr × List MVarId) := do
  let entTy := mkApp2 (mkConst ``AtomSep.Entails) spatial target
  let mvar ← mkFreshExprSyntheticOpaqueMVar entTy
  let mut sideGoals : List MVarId := []
  let mut aug := spatial
  let mut prf : Expr := mkApp (mkConst ``AtomSep.Entails.refl) spatial
  for p in pures.reverse do
    let phi := p.getArg! 0
    let hPhiMVar ← mkFreshExprSyntheticOpaqueMVar phi
    if !(← tryCloseIrPropGoal hPhiMVar.mvarId!) then
      sideGoals := hPhiMVar.mvarId! :: sideGoals
    let hPhi ← instantiateMVars hPhiMVar
    prf := mkApp5 (mkConst ``AtomSep.pure_sepConj_intro_left) phi spatial aug hPhi prf
    aug := mkSepConj p aug
  let permTy ← mkEq aug target
  let permMVar ← mkFreshExprSyntheticOpaqueMVar permTy
  let savedGoals ← getGoals
  setGoals [permMVar.mvarId!]
  evalTactic (← `(tactic| sep_perm))
  let rem ← getGoals
  setGoals savedGoals
  if !rem.isEmpty then
    throwError "ir_call: internal permutation mismatch between `{aug}` and `{target}`"
  let hPerm ← instantiateMVars permMVar
  let fullPrf := mkApp5 (mkConst ``AtomSep.Entails.trans) spatial aug target prf
    (mkApp3 (mkConst ``AtomSep.Entails.of_eq) aug target hPerm)
  mvar.mvarId!.assign fullPrf
  return (← instantiateMVars mvar, sideGoals)

/-- Recursively peel `ite`/`dite` branches in a `SepProp` expression whose condition (or its
    negation) can be discharged by `tryCloseIrPropGoal`. -/
private partial def peelSepIte (e : Expr) : TacticM (Expr × Expr) := do
  let ec := e.cleanupAnnotations
  if ec.isAppOfArity ``ite 5 then
    let α := ec.getArg! 0
    let c := ec.getArg! 1
    let inst := ec.getArg! 2
    let t := ec.getArg! 3
    let f := ec.getArg! 4
    let hcMVar ← mkFreshExprSyntheticOpaqueMVar c
    if ← tryCloseIrPropGoal hcMVar.mvarId! then
      let hc ← instantiateMVars hcMVar
      let hPos := mkAppN (mkConst ``if_pos [Level.one]) #[c, inst, hc, α, t, f]
      let (t', hRec) ← peelSepIte t
      return (t', mkEqTrans sepPropTy e t t' hPos hRec)
    let notC := mkApp (mkConst ``Not) c
    let hncMVar ← mkFreshExprSyntheticOpaqueMVar notC
    if ← tryCloseIrPropGoal hncMVar.mvarId! then
      let hnc ← instantiateMVars hncMVar
      let hNeg := mkAppN (mkConst ``if_neg [Level.one]) #[c, inst, hnc, α, t, f]
      let (f', hRec) ← peelSepIte f
      return (f', mkEqTrans sepPropTy e f f' hNeg hRec)
    return (e, mkEqRefl sepPropTy e)
  if ec.isAppOfArity ``dite 5 then
    let α := ec.getArg! 0
    let c := ec.getArg! 1
    let inst := ec.getArg! 2
    let t := ec.getArg! 3
    let f := ec.getArg! 4
    let hcMVar ← mkFreshExprSyntheticOpaqueMVar c
    if ← tryCloseIrPropGoal hcMVar.mvarId! then
      let hc ← instantiateMVars hcMVar
      let hPos := mkAppN (mkConst ``dif_pos [Level.one]) #[c, inst, hc, α, t, f]
      let branch := (t.beta #[hc]).headBeta
      let (b', hRec) ← peelSepIte branch
      return (b', mkEqTrans sepPropTy e branch b' hPos hRec)
    let notC := mkApp (mkConst ``Not) c
    let hncMVar ← mkFreshExprSyntheticOpaqueMVar notC
    if ← tryCloseIrPropGoal hncMVar.mvarId! then
      let hnc ← instantiateMVars hncMVar
      let hNeg := mkAppN (mkConst ``dif_neg [Level.one]) #[c, inst, hnc, α, t, f]
      let branch := (f.beta #[hnc]).headBeta
      let (b', hRec) ← peelSepIte branch
      return (b', mkEqTrans sepPropTy e branch b' hNeg hRec)
    return (e, mkEqRefl sepPropTy e)
  if ec.isAppOfArity ``AtomSep.sepConj 2 then
    let a := ec.getArg! 0
    let b := ec.getArg! 1
    let (a', ha) ← peelSepIte a
    let (b', hb) ← peelSepIte b
    if a' == a && b' == b then
      return (e, mkEqRefl sepPropTy e)
    let hBoth := mkAppN (mkConst ``congr [Level.one, Level.one])
      #[sepPropTy, sepPropTy, mkApp (mkConst ``AtomSep.sepConj) a, mkApp (mkConst ``AtomSep.sepConj) a',
        b, b',
        mkApp6 (mkConst ``congrArg [Level.one, Level.one]) sepPropTy
          (Expr.forallE `x sepPropTy sepPropTy .default) a a' (mkConst ``AtomSep.sepConj) ha, hb]
    return (mkSepConj a' b', hBoth)
  return (e, mkEqRefl sepPropTy e)

/-- Unfold `allocasUninit ab (sz :: rest) 0` into explicit `ptsToUninit` atoms. -/
private def reduceAllocasUninit (e : Expr) : MetaM (Expr × Expr) := do
  let thms ← getOrBuildCachedSimpThms allocasUninitSimpThmsCache
    #[``VDec.IR.allocasUninit]
    #[``AtomSep.sepConj_emp, ``AtomSep.emp_sepConj, ``Nat.zero_add, ``Nat.add_zero,
      ``BitVec.add_zero, ``VDec.IR.bitVec_ofInt_zero, ``VDec.IR.bitVec_ofInt_ofNat_lit,
      ``VDec.IR.bitVec_ofInt_ofNat]
  let ctx ← mkIrSimpCtxFromThms thms
  let (res, _) ← Meta.simp e ctx #[]
  let out := normBv64LitsToLit res.expr
  let eqPrf := res.proof?.getD (mkEqRefl sepPropTy out)
  return (out, eqPrf)

/-- Reduce a callee postcondition expression via `reduceIrAbiExpr` and peel any provable `ite`/`dite`. -/
private def reduceIrAbiPost (e : Expr) (extraUnfold? : Option Name := none) :
    TacticM (Expr × Expr) := do
  let (e1, h1) ← reduceIrAbiExpr e extraUnfold?
  let (e2, h2) ← peelSepIte e1
  return (e2, mkEqTrans sepPropTy e e1 e2 h1 h2)

/-- Auto-frame `P` against `rawPre` (plus optional `extraReq?` such as `allocasUninit`),
    returning `(R, hpre : P ⊢ |==> (rawPre ∗ [extraReq ∗] R), sideGoals)` (or plain `⊢` when
    `wantBupd = false`). -/
private def frameIrPreGoal (P rawPre : Expr) (abiSpecHead? : Option Name)
    (extraReq? : Option Expr := none) (wantBupd : Bool := true) :
    TacticM (Expr × Expr × List MVarId) := do
  let (pre1a, hEq1a) ← reduceIrAbiExpr rawPre none
  let (pre1, hP1) ← peelSepIte pre1a
  let hEq1 := mkEqTrans sepPropTy rawPre pre1a pre1 hEq1a hP1
  let extraCands : List (Option (Expr × Expr)) ← match extraReq? with
    | none => pure [none]
    | some A =>
      let (aRed, hAEq) ← reduceAllocasUninit A
      if aRed == A then
        pure [some (A, mkEqRefl sepPropTy A)]
      else
        pure [some (A, mkEqRefl sepPropTy A), some (aRed, hAEq)]
  let wrapPre (targetPre hTargetEq R : Expr) (extraUsed? : Option (Expr × Expr))
      (hEnt : Expr) (alreadyBupd : Bool) : MetaM Expr := do
    match extraReq?, extraUsed? with
    | none, _ =>
      if wantBupd then
        let rhsTarget := mkSepConj targetPre R
        let hBupdTarget :=
          if alreadyBupd then hEnt
          else mkApp5 (mkConst ``AtomSep.Entails.trans) P rhsTarget
            (mkApp (mkConst ``AtomSep.bupd) rhsTarget) hEnt (mkApp (mkConst ``AtomSep.bupd_intro) rhsTarget)
        return mkApp6 (mkConst ``VDec.IR.ir_bupd_pre_rw) P rawPre targetPre R hTargetEq hBupdTarget
      else
        return mkApp6 (mkConst ``VDec.IR.ir_ent_pre_rw) P rawPre targetPre R hTargetEq hEnt
    | some A, some (A2, hAEq) =>
      if wantBupd then
        let rhsTarget := mkSepConj targetPre (mkSepConj A2 R)
        let hBupdTarget :=
          if alreadyBupd then hEnt
          else mkApp5 (mkConst ``AtomSep.Entails.trans) P rhsTarget
            (mkApp (mkConst ``AtomSep.bupd) rhsTarget) hEnt (mkApp (mkConst ``AtomSep.bupd_intro) rhsTarget)
        if A == A2 then
          return mkAppN (mkConst ``VDec.IR.ir_bupd_pre_alloca_rw) #[P, rawPre, targetPre, A, R, hTargetEq, hBupdTarget]
        else
          return mkAppN (mkConst ``VDec.IR.ir_bupd_pre_alloca_rw2) #[P, rawPre, targetPre, A, A2, R, hTargetEq, hAEq, hBupdTarget]
      else
        if A == A2 then
          return mkAppN (mkConst ``VDec.IR.ir_ent_pre_alloca_rw) #[P, rawPre, targetPre, A, R, hTargetEq, hEnt]
        else
          return mkAppN (mkConst ``VDec.IR.ir_ent_pre_alloca_rw2) #[P, rawPre, targetPre, A, A2, R, hTargetEq, hAEq, hEnt]
    | some A, none =>
      if wantBupd then
        let rhsTarget := mkSepConj targetPre (mkSepConj A R)
        let hBupdTarget :=
          if alreadyBupd then hEnt
          else mkApp5 (mkConst ``AtomSep.Entails.trans) P rhsTarget
            (mkApp (mkConst ``AtomSep.bupd) rhsTarget) hEnt (mkApp (mkConst ``AtomSep.bupd_intro) rhsTarget)
        return mkAppN (mkConst ``VDec.IR.ir_bupd_pre_alloca_rw) #[P, rawPre, targetPre, A, R, hTargetEq, hBupdTarget]
      else
        return mkAppN (mkConst ``VDec.IR.ir_ent_pre_alloca_rw) #[P, rawPre, targetPre, A, R, hTargetEq, hEnt]
  let tryEmpFastPath (targetPre hTargetEq : Expr) : TacticM (Option (Expr × Expr × List MVarId)) := do
    if !targetPre.cleanupAnnotations.isConstOf ``AtomSep.emp then
      return none
    let empC := mkConst ``AtomSep.emp
    match extraReq? with
    | none =>
      let empEq := mkApp (mkConst ``AtomSep.emp_sepConj) P
      let hEnt := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj empC P)
        (mkEqSymm sepPropTy (mkSepConj empC P) P empEq)
      let hpre ← wrapPre targetPre hTargetEq P none hEnt false
      return some (P, hpre, [])
    | some _ =>
      for ec in extraCands do
        if let some (A2, hAEq) := ec then
          try
            let pullRes ← AtomSep.pullAtomsToFront P A2 (dupPersistent := true)
            let R := pullRes.frameExpr
            let ar := mkSepConj A2 R
            let hEntA := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P ar pullRes.eqProof
            let empEq := mkApp (mkConst ``AtomSep.emp_sepConj) ar
            let hEnt := mkApp5 (mkConst ``AtomSep.Entails.trans) P ar (mkSepConj empC ar) hEntA
              (mkApp3 (mkConst ``AtomSep.Entails.of_eq) ar (mkSepConj empC ar)
                (mkEqSymm sepPropTy (mkSepConj empC ar) ar empEq))
            let hpre ← wrapPre targetPre hTargetEq R (some (A2, hAEq)) hEnt false
            return some (R, hpre, [])
          catch _ => pure ()
      return none
  let tryTargetWithExtra (targetPre hTargetEq : Expr) (extraUsed? : Option (Expr × Expr)) :
      TacticM (Option (Expr × Expr × List MVarId)) := do
    let fullTarget := match extraUsed? with | none => targetPre | some (A2, _) => mkSepConj targetPre A2
    let empC := mkConst ``AtomSep.emp
    -- 1. Empty precondition (`emp`) fast-path.
    if targetPre.cleanupAnnotations.isConstOf ``AtomSep.emp then
      if let some res ← tryEmpFastPath targetPre hTargetEq then
        return some res
    -- 2. Local hypothesis `h : P ⊢ fullTarget` or `h : P ⊢ |==> fullTarget`.
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let dty := decl.type.cleanupAnnotations
      if !dty.isAppOfArity ``AtomSep.Entails 2 then continue
      if ← isDefEq dty (mkApp2 (mkConst ``AtomSep.Entails) P fullTarget) then
        let rhsEmp := match extraUsed? with
          | none => mkSepConj targetPre empC
          | some (A2, _) => mkSepConj targetPre (mkSepConj A2 empC)
        let permTy ← mkEq fullTarget rhsEmp
        let permMVar ← mkFreshExprSyntheticOpaqueMVar permTy
        let savedGoals ← getGoals
        setGoals [permMVar.mvarId!]
        evalTactic (← `(tactic| sep_perm))
        let rem ← getGoals
        setGoals savedGoals
        if rem.isEmpty then
          let hToEmp := mkApp3 (mkConst ``AtomSep.Entails.of_eq) fullTarget rhsEmp (← instantiateMVars permMVar)
          let hEnt := mkApp5 (mkConst ``AtomSep.Entails.trans) P fullTarget rhsEmp decl.toExpr hToEmp
          let hpre ← wrapPre targetPre hTargetEq empC extraUsed? hEnt false
          return some (empC, hpre, [])
      if wantBupd && (dty.getArg! 1).cleanupAnnotations.isAppOfArity ``AtomSep.bupd 1 then
        if ← isDefEq dty (mkApp2 (mkConst ``AtomSep.Entails) P (mkApp (mkConst ``AtomSep.bupd) fullTarget)) then
          let rhsEmp := match extraUsed? with
            | none => mkSepConj targetPre empC
            | some (A2, _) => mkSepConj targetPre (mkSepConj A2 empC)
          let permTy ← mkEq fullTarget rhsEmp
          let permMVar ← mkFreshExprSyntheticOpaqueMVar permTy
          let savedGoals ← getGoals
          setGoals [permMVar.mvarId!]
          evalTactic (← `(tactic| sep_perm))
          let rem ← getGoals
          setGoals savedGoals
          if rem.isEmpty then
            let hToEmp := mkApp3 (mkConst ``AtomSep.Entails.of_eq) fullTarget rhsEmp (← instantiateMVars permMVar)
            let hBupdEmp := mkApp5 (mkConst ``AtomSep.Entails.trans) P
              (mkApp (mkConst ``AtomSep.bupd) fullTarget)
              (mkApp (mkConst ``AtomSep.bupd) rhsEmp)
              decl.toExpr (mkApp3 (mkConst ``AtomSep.bupd_mono) fullTarget rhsEmp hToEmp)
            let hpre ← wrapPre targetPre hTargetEq empC extraUsed? hBupdEmp true
            return some (empC, hpre, [])
    -- 3. Direct spatial framing via `AtomSep.pullAtomsToFront`.
    try
      let pullRes ← AtomSep.pullAtomsToFront P fullTarget (dupPersistent := true)
      let R := pullRes.frameExpr
      let hEnt0 := mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj fullTarget R) pullRes.eqProof
      let hEnt ← match extraUsed? with
        | none => pure hEnt0
        | some (A2, _) =>
            let assocEq := mkApp3 (mkConst ``AtomSep.sepConj_assoc) targetPre A2 R
            pure (mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj fullTarget R)
              (mkSepConj targetPre (mkSepConj A2 R)) hEnt0
              (mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj fullTarget R)
                (mkSepConj targetPre (mkSepConj A2 R)) assocEq))
      let hpre ← wrapPre targetPre hTargetEq R extraUsed? hEnt false
      return some (R, hpre, [])
    catch _ => pure ()
    -- 4. Pure-conjunct split: pull spatial atoms from `P`, prove pure side-conditions.
    let atoms := collectIrSepAtoms fullTarget
    let mut pures : Array Expr := #[]
    let mut spatials : Array Expr := #[]
    for a in atoms do
      if a.cleanupAnnotations.isAppOfArity ``AtomSep.pure 1 then
        pures := pures.push a.cleanupAnnotations
      else
        spatials := spatials.push a
    if pures.size > 0 then
      let spatialPre := foldIrSepAtoms spatials
      try
        let (R, hPull) ←
          if spatials.isEmpty then
            let empEq := mkApp (mkConst ``AtomSep.emp_sepConj) P
            pure (P, mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj empC P)
              (mkEqSymm sepPropTy (mkSepConj empC P) P empEq))
          else
            let pullRes ← AtomSep.pullAtomsToFront P spatialPre (dupPersistent := true)
            pure (pullRes.frameExpr,
              mkApp3 (mkConst ``AtomSep.Entails.of_eq) P (mkSepConj spatialPre pullRes.frameExpr) pullRes.eqProof)
        let (hAug, sideGoals) ← buildIrPureAugmentedPreEnt spatialPre fullTarget pures
        let hMono := mkApp4 (mkConst ``AtomSep.sepConj_mono_left) spatialPre fullTarget R hAug
        let hEnt0 := mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj spatialPre R)
          (mkSepConj fullTarget R) hPull hMono
        let hEnt ← match extraUsed? with
          | none => pure hEnt0
          | some (A2, _) =>
              let assocEq := mkApp3 (mkConst ``AtomSep.sepConj_assoc) targetPre A2 R
              pure (mkApp5 (mkConst ``AtomSep.Entails.trans) P (mkSepConj fullTarget R)
                (mkSepConj targetPre (mkSepConj A2 R)) hEnt0
                (mkApp3 (mkConst ``AtomSep.Entails.of_eq) (mkSepConj fullTarget R)
                  (mkSepConj targetPre (mkSepConj A2 R)) assocEq))
        let hpre ← wrapPre targetPre hTargetEq R extraUsed? hEnt false
        return some (R, hpre, sideGoals)
      catch _ => pure ()
    return none
  let tryTarget (targetPre hTargetEq : Expr) : TacticM (Option (Expr × Expr × List MVarId)) := do
    for ec in extraCands do
      if let some res ← tryTargetWithExtra targetPre hTargetEq ec then
        return some res
    return none
  -- Fast path: check `AtomSep.emp` and direct framing on `pre1` before lazily unfolding `abiSpecHead?`.
  if let some res ← tryEmpFastPath pre1 hEq1 then
    return res
  if let some res ← tryTarget pre1 hEq1 then
    return res
  if let some c := abiSpecHead? then
    let (pre2a, hEq12a) ← reduceIrAbiExpr pre1a (some c)
    let (pre2, hP2) ← peelSepIte pre2a
    let hEq2 := mkEqTrans sepPropTy rawPre pre2a pre2
      (mkEqTrans sepPropTy rawPre pre1a pre2a hEq1a hEq12a) hP2
    if let some res ← tryEmpFastPath pre2 hEq2 then
      return res
    if !(pre2 == pre1) then
      if let some res ← tryTarget pre2 hEq2 then
        return res
    throwError "ir_call: failed to frame precondition\n  P = {P}\nagainst callee precondition\n  spec.pre = {pre2}"
  throwError "ir_call: failed to frame precondition\n  P = {P}\nagainst callee precondition\n  spec.pre = {pre1}"

/-- One-line stepping of `Op.call`, `Op.callIndirect`, `Term.tailCall`, or `Term.tailCallIndirect`
    inside `wpOps` / `wpTerm` (analogous to `AtomSep`'s `sym_call` and `MProgOk`'s `mprog_call`).

    Auto-resolves `callees.hasCall` / `hasCallAddr`, reduces `abiCallPre*`/`abiCallPost*`/
    `abiCallPostSret*`/`abiCallPostAddr*`, frames the spatial precondition via
    `AtomSep.pullAtomsToFront` (splitting any `⌜φ⌝` pure conjuncts), and binds return values with
    `with r0` / `with r0 r1`. -/
syntax (name := irCallTac) "ir_call" (ppSpace colGt term)? (" with" (ppSpace colGt ident)+)? : tactic

@[tactic irCallTac]
def evalIrCall : Tactic := fun stx =>
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let specArg? : Option (TSyntax `term) :=
    if stx[1].isNone then none else some ⟨stx[1][0]⟩
  let retIdents : Array Ident :=
    if stx[2].isNone then #[]
    else stx[2][1].getArgs.map fun s => ⟨s⟩
  withMainContext do
    let mvarId ← getMainGoal
    let tgt ← instantiateMVars (← mvarId.getType)
    let tgtClean := tgt.cleanupAnnotations
    -- Case A: `wpOps callees ab ops env P k`
    if tgtClean.isAppOfArity ``VDec.IR.wpOps 6 then
      let callees := tgtClean.getArg! 0
      let ab := tgtClean.getArg! 1
      let opsRaw := tgtClean.getArg! 2
      let env := tgtClean.getArg! 3
      let P := tgtClean.getArg! 4
      let k := tgtClean.getArg! 5
      let ops ← whnf opsRaw
      -- Subcase A1: non-empty ops starting with `.call` or `.callIndirect`.
      if ops.isAppOfArity ``List.cons 3 then
        let op ← whnf (ops.getArg! 1)
        let rest := ops.getArg! 2
        let (isIndirect, isSretExpr, isSretFlag, key, argIdxs, rcExpr) ←
          if op.isAppOfArity ``VDec.IR.Op.call 4 then
            let vrc := (getNatLit? (← whnf (op.getArg! 3))).getD 1
            if vrc != 0 then
              throwError "ir_call: SIMD return count `{vrc}` > 0 is not supported by V1 `ir_call`"
            pure (false, mkConst ``Bool.false, false, op.getArg! 0, op.getArg! 1, op.getArg! 2)
          else if op.isAppOfArity ``VDec.IR.Op.callIndirect 6 then
            let vac := (getNatLit? (← whnf (op.getArg! 4))).getD 1
            let vrc := (getNatLit? (← whnf (op.getArg! 5))).getD 1
            if vac != 0 || vrc != 0 then
              throwError "ir_call: SIMD indirect call counts `({vac}, {vrc})` are not supported by V1 `ir_call`"
            let tgtIdx := op.getArg! 0
            let tgtAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx)
            let sretE := op.getArg! 3
            let sretW ← whnf sretE
            let sretFlag := sretW.isConstOf ``Bool.true
            pure (true, sretE, sretFlag, tgtAddr, op.getArg! 1, op.getArg! 2)
          else
            throwError "ir_call: head op is `{op}`, expected `Op.call` or `Op.callIndirect`"
        let some rc := getNatLit? (← whnf rcExpr)
          | throwError "ir_call: non-literal return count `{rcExpr}`"
        let (spec, hcall, specSideGoals) ←
          resolveIrSpecAndHasCall isIndirect isSretFlag callees key argIdxs (some rc) specArg?
        let (hSretPrf, sretSideGoals) ←
          if isIndirect then proveSpecIsSret spec isSretExpr else pure (mkConst ``Bool.false, [])
        let specSideGoals := specSideGoals ++ sretSideGoals
        let abiHead? := irAbiSpecHeadConst? spec
        let argValsExpr := mkApp2 (mkConst ``VDec.IR.envGetList) env argIdxs
        let rawPre := mkApp2 (mkConst ``VDec.IR.IRCallSpec.pre) spec argValsExpr
        let (R, hpre, preSideGoals) ← frameIrPreGoal P rawPre abiHead? none true
        let rawPostFn := mkApp2 (mkConst ``VDec.IR.IRCallSpec.post) spec argValsExpr
        if rc == 0 then
          let nilVal := mkApp (mkConst ``List.nil [Level.zero]) valTy
          let (postP, hPostEq) ← reduceIrAbiPost (mkApp rawPostFn nilVal) abiHead?
          let nextP := mkSepConj postP R
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar
            (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest env nextP k)
          let prf :=
            if isIndirect then
              mkAppN (mkConst ``VDec.IR.wpOps_callIndirect0_post_rw)
                #[callees, ab, op.getArg! 0, argIdxs, isSretExpr, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar, hSretPrf]
            else
              mkAppN (mkConst ``VDec.IR.wpOps_call0_post_rw)
                #[callees, ab, key, argIdxs, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar]
          mvarId.assign prf
          setGoals (nextMVar.mvarId! :: (specSideGoals ++ preSideGoals))
          return
        else if rc == 1 then
          let r0Nm := if h : 0 < retIdents.size then retIdents[0].getId else `r0
          let (postP, hPostEq) ← withLocalDeclD r0Nm bv64Ty fun r0Fv => do
            let rvList := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
              (mkApp (mkConst ``VDec.IR.Val.i64) r0Fv)
              (mkApp (mkConst ``List.nil [Level.zero]) valTy)
            let (body, eqBody) ← reduceIrAbiPost (mkApp rawPostFn rvList) abiHead?
            return (← mkLambdaFVars #[r0Fv] body, ← mkLambdaFVars #[r0Fv] eqBody)
          let nextTy ← withLocalDeclD r0Nm bv64Ty fun r0Fv => do
            let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
              (mkApp (mkConst ``VDec.IR.Val.i64) r0Fv) env
            let nextP := mkSepConj (postP.beta #[r0Fv]) R
            mkForallFVars #[r0Fv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv nextP k)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
          let prf :=
            if isIndirect then
              mkAppN (mkConst ``VDec.IR.wpOps_callIndirect1_post_rw)
                #[callees, ab, op.getArg! 0, argIdxs, isSretExpr, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar, hSretPrf]
            else
              mkAppN (mkConst ``VDec.IR.wpOps_call1_post_rw)
                #[callees, ab, key, argIdxs, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar]
          mvarId.assign prf
          let (_, gNext) ← nextMVar.mvarId!.intro r0Nm
          setGoals (gNext :: (specSideGoals ++ preSideGoals))
          return
        else if rc == 2 then
          let r0Nm := if h : 0 < retIdents.size then retIdents[0].getId else `r0
          let r1Nm := if h : 1 < retIdents.size then retIdents[1].getId else `r1
          let (postP, hPostEq) ← withLocalDeclD r0Nm bv64Ty fun r0Fv =>
            withLocalDeclD r1Nm bv64Ty fun r1Fv => do
              let rvList := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
                (mkApp (mkConst ``VDec.IR.Val.i64) r0Fv)
                (mkApp3 (mkConst ``List.cons [Level.zero]) valTy
                  (mkApp (mkConst ``VDec.IR.Val.i64) r1Fv)
                  (mkApp (mkConst ``List.nil [Level.zero]) valTy))
              let (body, eqBody) ← reduceIrAbiPost (mkApp rawPostFn rvList) abiHead?
              return (← mkLambdaFVars #[r0Fv, r1Fv] body, ← mkLambdaFVars #[r0Fv, r1Fv] eqBody)
          let nextTy ← withLocalDeclD r0Nm bv64Ty fun r0Fv =>
            withLocalDeclD r1Nm bv64Ty fun r1Fv => do
              let newEnv := mkApp3 (mkConst ``List.cons [Level.zero]) valTy
                (mkApp (mkConst ``VDec.IR.Val.i64) r1Fv)
                (mkApp3 (mkConst ``List.cons [Level.zero]) valTy
                  (mkApp (mkConst ``VDec.IR.Val.i64) r0Fv) env)
              let nextP := mkSepConj (postP.beta #[r0Fv, r1Fv]) R
              mkForallFVars #[r0Fv, r1Fv] (mkApp6 (mkConst ``VDec.IR.wpOps) callees ab rest newEnv nextP k)
          let nextMVar ← mkFreshExprSyntheticOpaqueMVar nextTy
          let prf :=
            if isIndirect then
              mkAppN (mkConst ``VDec.IR.wpOps_callIndirect2_post_rw)
                #[callees, ab, op.getArg! 0, argIdxs, isSretExpr, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar, hSretPrf]
            else
              mkAppN (mkConst ``VDec.IR.wpOps_call2_post_rw)
                #[callees, ab, key, argIdxs, rest, env, P, R, postP, spec, k,
                  hcall, hpre, hPostEq, nextMVar]
          mvarId.assign prf
          let (_, gNext1) ← nextMVar.mvarId!.intro r0Nm
          let (_, gNext2) ← gNext1.intro r1Nm
          setGoals (gNext2 :: (specSideGoals ++ preSideGoals))
          return
        else
          throwError "ir_call: return count {rc} > 2 is not yet specialized; use `wpOps_call` directly"
      -- Subcase A2: empty `ops = []` with `k = fun env' P' => wpTerm ... (.tailCall / .tailCallIndirect ...) ...`.
      if ops.isAppOfArity ``List.nil 1 then
        let kBody := k.beta #[env, P]
        let kClean := kBody.cleanupAnnotations
        if kClean.isAppOfArity ``VDec.IR.wpTerm 9 then
          let onJump := kClean.getArg! 1
          let onRet := kClean.getArg! 2
          let termExpr ← whnf (kClean.getArg! 3)
          let allocasExpr ← whnf (kClean.getArg! 6)
          let onTailRet := kClean.getArg! 8
          let tailInfo? : Option (Bool × Expr × Expr × Expr) :=
            if termExpr.isAppOfArity ``VDec.IR.Term.tailCall 2 then
              some (false, termExpr.getArg! 0, termExpr.getArg! 0, termExpr.getArg! 1)
            else if termExpr.isAppOfArity ``VDec.IR.Term.tailCallIndirect 4 then
              let tgtIdx := termExpr.getArg! 0
              let tgtAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx)
              some (true, tgtIdx, tgtAddr, termExpr.getArg! 1)
            else none
          if let some (isIndirect, rawTarget, key, argIdxs) := tailInfo? then
            let (spec, hcall, specSideGoals) ←
              resolveIrSpecAndHasCall isIndirect false callees key argIdxs none specArg?
            let (hSretPrf, sretSideGoals) ←
              if isIndirect then proveSpecIsSret spec (mkConst ``Bool.false) else pure (mkConst ``Bool.false, [])
            let specSideGoals := specSideGoals ++ sretSideGoals
            let abiHead? := irAbiSpecHeadConst? spec
            let argValsExpr := mkApp2 (mkConst ``VDec.IR.envGetList) env argIdxs
            let rawPre := mkApp2 (mkConst ``VDec.IR.IRCallSpec.pre) spec argValsExpr
            let rawPostFn := mkApp2 (mkConst ``VDec.IR.IRCallSpec.post) spec argValsExpr
            let listValTy := mkApp (mkConst ``List [Level.zero]) valTy
            let (postP, hPostEq) ← withLocalDeclD `rv listValTy fun rvFv => do
              let (body, eqBody) ← reduceIrAbiPost (mkApp rawPostFn rvFv) abiHead?
              return (← mkLambdaFVars #[rvFv] body, ← mkLambdaFVars #[rvFv] eqBody)
            if allocasExpr.isAppOfArity ``List.nil 1 then
              let (R, hpre, preSideGoals) ← frameIrPreGoal P rawPre abiHead? none true
              let hretTy ← withLocalDeclD `rv listValTy fun rvFv =>
                mkForallFVars #[rvFv] (onRet.beta #[rvFv, mkSepConj (postP.beta #[rvFv]) R])
              let hretMVar ← mkFreshExprSyntheticOpaqueMVar hretTy
              let prf :=
                if isIndirect then
                  mkAppN (mkConst ``VDec.IR.wpOps_tailCallIndirect_nil_post_rw)
                    #[callees, ab, rawTarget, argIdxs, env, P, R, postP, spec, onJump, onRet, onTailRet,
                      hcall, hpre, hPostEq, hretMVar, hSretPrf]
                else
                  mkAppN (mkConst ``VDec.IR.wpOps_tailCall_nil_post_rw)
                    #[callees, ab, rawTarget, argIdxs, env, P, R, postP, spec, onJump, onRet, onTailRet,
                      hcall, hpre, hPostEq, hretMVar]
              mvarId.assign prf
              setGoals (hretMVar.mvarId! :: (specSideGoals ++ preSideGoals))
              return
            else if allocasExpr.isAppOfArity ``List.cons 3 then
              let sz := allocasExpr.getArg! 1
              let restAllocas := allocasExpr.getArg! 2
              let allocasUninitExpr := mkApp3 (mkConst ``VDec.IR.allocasUninit) ab allocasExpr (mkNatLit 0)
              let (R, hpre, preSideGoals) ← frameIrPreGoal P rawPre abiHead? (some allocasUninitExpr) true
              let hretTy ← withLocalDeclD `rv listValTy fun rvFv =>
                mkForallFVars #[rvFv] (onTailRet.beta #[rvFv, mkSepConj (postP.beta #[rvFv]) R])
              let hretMVar ← mkFreshExprSyntheticOpaqueMVar hretTy
              let prf :=
                if isIndirect then
                  mkAppN (mkConst ``VDec.IR.wpOps_tailCallIndirect_alloca_post_rw)
                    #[callees, ab, rawTarget, argIdxs, env, P, R, sz, restAllocas, postP, spec,
                      onJump, onRet, onTailRet, hcall, hpre, hPostEq, hretMVar, hSretPrf]
                else
                  mkAppN (mkConst ``VDec.IR.wpOps_tailCall_alloca_post_rw)
                    #[callees, ab, rawTarget, argIdxs, env, P, R, sz, restAllocas, postP, spec,
                      onJump, onRet, onTailRet, hcall, hpre, hPostEq, hretMVar]
              mvarId.assign prf
              setGoals (hretMVar.mvarId! :: (specSideGoals ++ preSideGoals))
              return
    -- Case B: direct `wpTerm callees onJump onRet (.tailCall / .tailCallIndirect ...) env P allocas ab onTailRet`
    if tgtClean.isAppOfArity ``VDec.IR.wpTerm 9 then
      let callees := tgtClean.getArg! 0
      let onJump := tgtClean.getArg! 1
      let onRet := tgtClean.getArg! 2
      let termExpr ← whnf (tgtClean.getArg! 3)
      let env := tgtClean.getArg! 4
      let P := tgtClean.getArg! 5
      let allocasExpr ← whnf (tgtClean.getArg! 6)
      let ab := tgtClean.getArg! 7
      let onTailRet := tgtClean.getArg! 8
      let tailInfo? : Option (Bool × Expr × Expr × Expr) :=
        if termExpr.isAppOfArity ``VDec.IR.Term.tailCall 2 then
          some (false, termExpr.getArg! 0, termExpr.getArg! 0, termExpr.getArg! 1)
        else if termExpr.isAppOfArity ``VDec.IR.Term.tailCallIndirect 4 then
          let tgtIdx := termExpr.getArg! 0
          let tgtAddr := mkApp (mkConst ``VDec.IR.Val.as64) (mkApp2 (mkConst ``VDec.IR.envGet) env tgtIdx)
          some (true, tgtIdx, tgtAddr, termExpr.getArg! 1)
        else none
      if let some (isIndirect, rawTarget, key, argIdxs) := tailInfo? then
        let (spec, hcall, specSideGoals) ←
          resolveIrSpecAndHasCall isIndirect false callees key argIdxs none specArg?
        let (hSretPrf, sretSideGoals) ←
          if isIndirect then proveSpecIsSret spec (mkConst ``Bool.false) else pure (mkConst ``Bool.false, [])
        let specSideGoals := specSideGoals ++ sretSideGoals
        let abiHead? := irAbiSpecHeadConst? spec
        let argValsExpr := mkApp2 (mkConst ``VDec.IR.envGetList) env argIdxs
        let rawPre := mkApp2 (mkConst ``VDec.IR.IRCallSpec.pre) spec argValsExpr
        let rawPostFn := mkApp2 (mkConst ``VDec.IR.IRCallSpec.post) spec argValsExpr
        let listValTy := mkApp (mkConst ``List [Level.zero]) valTy
        let (postP, hPostEq) ← withLocalDeclD `rv listValTy fun rvFv => do
          let (body, eqBody) ← reduceIrAbiPost (mkApp rawPostFn rvFv) abiHead?
          return (← mkLambdaFVars #[rvFv] body, ← mkLambdaFVars #[rvFv] eqBody)
        if allocasExpr.isAppOfArity ``List.nil 1 then
          let (R, hpre, preSideGoals) ← frameIrPreGoal P rawPre abiHead? none false
          let hretTy ← withLocalDeclD `rv listValTy fun rvFv =>
            mkForallFVars #[rvFv] (onRet.beta #[rvFv, mkSepConj (postP.beta #[rvFv]) R])
          let hretMVar ← mkFreshExprSyntheticOpaqueMVar hretTy
          let prf :=
            if isIndirect then
              mkAppN (mkConst ``VDec.IR.wpTerm_tailCallIndirect_nil_post_rw)
                #[callees, ab, rawTarget, argIdxs, env, P, R, postP, spec, onJump, onRet, onTailRet,
                  hcall, hpre, hPostEq, hretMVar, hSretPrf]
            else
              mkAppN (mkConst ``VDec.IR.wpTerm_tailCall_nil_post_rw)
                #[callees, ab, rawTarget, argIdxs, env, P, R, postP, spec, onJump, onRet, onTailRet,
                  hcall, hpre, hPostEq, hretMVar]
          mvarId.assign prf
          setGoals (hretMVar.mvarId! :: (specSideGoals ++ preSideGoals))
          return
        else if allocasExpr.isAppOfArity ``List.cons 3 then
          let sz := allocasExpr.getArg! 1
          let restAllocas := allocasExpr.getArg! 2
          let allocasUninitExpr := mkApp3 (mkConst ``VDec.IR.allocasUninit) ab allocasExpr (mkNatLit 0)
          let (R, hpre, preSideGoals) ← frameIrPreGoal P rawPre abiHead? (some allocasUninitExpr) false
          let hretTy ← withLocalDeclD `rv listValTy fun rvFv =>
            mkForallFVars #[rvFv] (onTailRet.beta #[rvFv, mkSepConj (postP.beta #[rvFv]) R])
          let hretMVar ← mkFreshExprSyntheticOpaqueMVar hretTy
          let prf :=
            if isIndirect then
              mkAppN (mkConst ``VDec.IR.wpTerm_tailCallIndirect_alloca_post_rw)
                #[callees, ab, rawTarget, argIdxs, env, P, R, sz, restAllocas, postP, spec,
                  onJump, onRet, onTailRet, hcall, hpre, hPostEq, hretMVar, hSretPrf]
            else
              mkAppN (mkConst ``VDec.IR.wpTerm_tailCall_alloca_post_rw)
                #[callees, ab, rawTarget, argIdxs, env, P, R, sz, restAllocas, postP, spec,
                  onJump, onRet, onTailRet, hcall, hpre, hPostEq, hretMVar]
          mvarId.assign prf
          setGoals (hretMVar.mvarId! :: (specSideGoals ++ preSideGoals))
          return
    throwError "ir_call: goal is not a `wpOps` call/tailCall or `wpTerm (.tailCall ...)` judgment:\n  {tgtClean}"

end VDec.IR

end

