/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Testing.Effects.Specs
import ProofLib.Testing.Effects.Soundness
import ProofLib.Testing.Effects.ProofKit
import ProofLib.BV.Flags

/-!
# C-vs-Rust `cat` Syscall-Trace Equivalence Proof (`ProofLib.Testing.Effects.CatEquivProof`)

Proves **logical syscall-trace equivalence (`CatCRustSyscallEquivStmt`)** between two distinct
compiled AArch64 ELF64 binaries implementing streaming `cat` (alternating 64-byte `read` and
`write` syscalls until EOF):
- `cat_c.elf` (compiled from C, using a 64-byte **stack** buffer at `[sp - 64, sp)`), and
- `cat_rs.elf` (compiled from Rust, using a 64-byte **static `.bss`** buffer at `0x10021e8`).

Both binaries run through `ProofLib.Effects` in `syscOnlyCtx` mode (`syscallTraceOwn` frames
unchanged across every non-syscall instruction) to prove they emit the exact same interleaved
logical `syscallTrace` (`catExpectedSyscalls inputs.stdin`) and produce identical observable
outcomes for all valid inputs of arbitrary `stdin` length.

Also derives:
- `catC_readDiffData_equiv : CatCReadDiffDataEquivStmt` (equal `read` syscall traces across
  differing `stdin` byte contents of equal length), and
- `cat_multiChunk_alternating_witness` (concrete 100-byte multi-chunk witness exhibiting the
  interleaved `read -> write -> read -> write -> read -> exit` syscall trace).
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.Effects

/-! ## 1. Shared Logical Syscall-Trace Model for Alternating 64-Byte `cat` -/

/-- Logical syscall trace emitted by a 64-byte alternating `read`/`write` `cat` loop on `stdin`:
    for each non-empty 64-byte chunk `c`, emits `read(0, 64) = |c|` followed immediately by
    `write(1, c) = |c|`, concluding with EOF `read(0, 64) = 0` and `exit(0)`. -/
def catExpectedSyscalls (stdin : List (BitVec 8)) : List SyscallEvent :=
  match stdin with
  | [] => [ .read 0#32 64 0#64, .exit 0#64 ]
  | b :: bs =>
    let chunk := (b :: bs).take 64
    [ .read 0#32 64 (BitVec.ofNat 64 chunk.length),
      .write 1#32 (some chunk) (BitVec.ofNat 64 chunk.length) ] ++
    catExpectedSyscalls ((b :: bs).drop 64)
termination_by stdin.length
decreasing_by simp [List.length_drop]; omega

/-- Tail of `catExpectedSyscalls` after the first `read` has already returned `chunk` (non-empty)
    with remaining unread input `rem`. -/
private def catPostReadSyscalls (chunk rem : List (BitVec 8)) : List SyscallEvent :=
  [ .write 1#32 (some chunk) (BitVec.ofNat 64 chunk.length) ] ++ catExpectedSyscalls rem

/-- Tail of `catExpectedSyscalls` at the loop check point right after a `read` returned `chunk`. -/
private def catLoopTailSyscalls (chunk rem : List (BitVec 8)) : List SyscallEvent :=
  match chunk with
  | [] => [.exit 0#64]
  | _ :: _ => catPostReadSyscalls chunk rem

/-- Observable process outcome shared by both `cat_c.elf` and `cat_rs.elf`. -/
private def catOutPost (inputs : ProcessInputs) (out : ProcessOutcome) : Prop :=
  out.exitCode = 0#64 ∧
  out.signal = none ∧
  out.stdout = inputs.stdin ∧
  out.stderr = [] ∧
  out.fs.entries = (initFsState inputs).entries

private theorem catExpectedSyscalls_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    catExpectedSyscalls (b :: bs) =
      [ .read 0#32 64 (BitVec.ofNat 64 ((b :: bs).take 64).length) ] ++
      catPostReadSyscalls ((b :: bs).take 64) ((b :: bs).drop 64) := by
  rw [catExpectedSyscalls]
  rfl

/-- Filtering `catExpectedSyscalls stdin` to `.read` events depends only on `stdin.length`. -/
private theorem filterRead_catExpectedSyscalls_eq (in1 in2 : List (BitVec 8))
    (hlen : in1.length = in2.length) :
    (catExpectedSyscalls in1).filter (fun | .read _ _ _ => true | _ => false) =
    (catExpectedSyscalls in2).filter (fun | .read _ _ _ => true | _ => false) := by
  suffices h : ∀ n (a b : List (BitVec 8)), a.length = n → a.length = b.length →
      (catExpectedSyscalls a).filter (fun | .read _ _ _ => true | _ => false) =
      (catExpectedSyscalls b).filter (fun | .read _ _ _ => true | _ => false) from
    h in1.length in1 in2 rfl hlen
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b ha hab
    cases a with
    | nil =>
      cases b with
      | nil => rfl
      | cons _ _ => simp at hab
    | cons x xs =>
      cases b with
      | nil => simp at hab
      | cons y ys =>
        have htake : ((x :: xs).take 64).length = ((y :: ys).take 64).length := by
          simp only [List.length_take, hab]
        have hdrop : ((x :: xs).drop 64).length = ((y :: ys).drop 64).length := by
          simp only [List.length_drop, hab]
        have hlt : ((x :: xs).drop 64).length < n := by
          rw [← ha]; simp only [List.length_drop, List.length_cons]; omega
        have hrec := ih _ hlt ((x :: xs).drop 64) ((y :: ys).drop 64) rfl hdrop
        rw [catExpectedSyscalls_cons x xs, catExpectedSyscalls_cons y ys]
        simp only [catPostReadSyscalls, List.filter_append, List.filter_cons, List.filter_nil,
          htake, hrec, Bool.false_eq_true, ite_false, ite_true]

/-! ## 2. Shared Flag, Buffer, & Continuation-Style `syscOnlyCtx` Steppers -/

private theorem cmp64_zero_le_false (k : Nat) (hpos : 0 < k) (hle : k ≤ 64) :
    ConditionHolds .LE (subPState (BitVec.ofNat 64 k) 0#64) = false := by
  rw [conditionHolds_LE_subPState]
  have h : ∀ n : Fin 65, 0 < n.val → BitVec.sle (BitVec.ofNat 64 n.val) 0#64 = false := by decide
  exact h ⟨k, by omega⟩ hpos

private theorem cmp64_one_lt_iff (k : Nat) (hle : k ≤ 64) :
    ConditionHolds .LT (subPState (BitVec.ofNat 64 k) 1#64) = decide (k = 0) := by
  rw [conditionHolds_LT_subPState]
  have h : ∀ n : Fin 65, BitVec.slt (BitVec.ofNat 64 n.val) 1#64 = decide (n.val = 0) := by decide
  exact h ⟨k, by omega⟩

private theorem cmp64_one_ge_iff (k : Nat) (hle : k ≤ 64) :
    ConditionHolds .GE (subPState (BitVec.ofNat 64 k) 1#64) = !decide (k = 0) := by
  rw [conditionHolds_GE_subPState]
  have h : ∀ n : Fin 65, BitVec.sle 1#64 (BitVec.ofNat 64 n.val) = !decide (n.val = 0) := by decide
  exact h ⟨k, by omega⟩

private theorem cmp64_self_lt_false (x : BitVec 64) :
    ConditionHolds .LT (subPState x x) = false := by
  rw [conditionHolds_LT_subPState]
  simp [BitVec.slt]

private theorem reuninit_buf64 (buf : BitVec 64) (chunk : List (BitVec 8)) (hle : chunk.length ≤ 64) :
    (ptsTo buf .full chunk ∗ ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length)) ⊢
      |==> ptsToUninit buf 64 := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full buf chunk)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hadd := ptsToUninit_add (addr := buf) (m := chunk.length) (n := 64 - chunk.length) (by omega)
  have h64 : chunk.length + (64 - chunk.length) = 64 := by omega
  rw [h64] at hadd
  rw [← hadd]
  exact Entails.rfl

/-- Metadata bundle for a fixed `.text` slice so `exec_*` steppers discharge offset, alignment,
    instruction-word slice, and decode side-conditions automatically. -/
private structure CodeSection where
  base : BitVec 64
  bs : List (BitVec 8)
  len : Nat
  hlen : bs.length = len
  hlen_le : bs.length ≤ 2 ^ 64

/-- Continuation-style pure/branch step in `syscOnlyCtx` mode: `syscallTraceOwn` and all other
    state resources sit inside `F` and frame untouched with zero `sep_perm` at call sites. -/
private theorem exec_pure (cs : CodeSection) (off : Nat) (w : BitVec 32) (inst : Instr)
    (nextPc : BitVec 64) (rb' : MachineRegs)
    {onExit : ProcessOutcome → List Effect → Prop} {rb : MachineRegs} {F : SepProp}
    (heval : evalPureInstr? (cs.base + BitVec.ofNat 64 off) inst rb = some (nextPc, rb'))
    (hcont : (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb' ∗ F) ⊢ ExecAtEff onExit nextPc)
    (hoff : off + 4 ≤ cs.len := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 w := by decide +kernel)
    (hdec : Arm64.decode w = some inst := by decide)
    (hzero : isZeroMemNoSvc inst = true := by decide)
    (hdit_pres : ∀ s : State, (execInstPure inst s).dit = s.dit := by
      exact execInstPure_dit_of_isPureAluBranch (by decide)) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ F) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) :=
  ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm)
      (ReachesEffAt.frame F
        (step_pure_sysc_ctx cs.hlen_le (cs.hlen ▸ hoff) rfl halign hslice hdec heval hzero hdit_pres))
      (by sep_perm))
    hcont

local macro "step_pure" cs:ident off:num w:term:arg inst:term:arg nextPc:term:arg rb':term:arg : tactic =>
  `(tactic| (refine exec_pure $cs $off $w $inst $nextPc $rb' ?_ ?_; · eff_eval; rfl))

/-- Continuation-style 64-byte `SYS_read` over `ptsToUninit` in `syscOnlyCtx` mode. -/
private theorem exec_read64_uninit (cs : CodeSection) (off : Nat) (nextPc : BitVec 64)
    {onExit : ProcessOutcome → List Effect → Prop} {buf : BitVec 64}
    (rb : MachineRegs) {st : List SyscallEvent} {rem : List (BitVec 8)} {F : SepProp}
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hx1 : rb.x1 = buf) (hx2 : rb.x2 = 64#64)
    (hcont :
      let chunk := rem.take 64
      (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        syscallTraceOwn (st ++ [.read 0#32 64 (BitVec.ofNat 64 chunk.length)]) ∗
        ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length) ∗
        stdinStream (rem.drop 64) ∗ F) ⊢ ExecAtEff onExit nextPc)
    (hoff : off + 4 ≤ cs.len := by decide)
    (hnext : (cs.base + BitVec.ofNat 64 off) + 4#64 = nextPc := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 svc0InstrWord := by decide +kernel) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsToUninit buf 64 ∗ stdinStream rem ∗ F) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) := by
  cases hx1
  have hx2n : rb.x2.toNat = 64 := by rw [hx2]; rfl
  have hstep := step_sys_read_stdin_sysc_ctx (onExit := onExit) (rem := rem) (st0 := st)
    cs.hlen_le (cs.hlen ▸ hoff) rfl halign hslice hnr hfd
    (by rw [hx2n]; decide) (fun h => by rw [hx2] at h; cases h)
  rw [hnext, hx2n] at hstep
  exact ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame F hstep) (by sep_perm))
    hcont

/-- Continuation-style 64-byte `SYS_read` over initialized `ptsTo` (used for `cat_rs.elf`'s
    initial `.bss` read) in `syscOnlyCtx` mode. -/
private theorem exec_read64_ptsTo (cs : CodeSection) (off : Nat) (nextPc : BitVec 64)
    {onExit : ProcessOutcome → List Effect → Prop} {buf : BitVec 64}
    (rb : MachineRegs) {st : List SyscallEvent} {oldBs rem : List (BitVec 8)} {F : SepProp}
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hx1 : rb.x1 = buf) (hx2 : rb.x2 = 64#64)
    (hlen : oldBs.length = 64)
    (hcont :
      let chunk := rem.take 64
      (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        syscallTraceOwn (st ++ [.read 0#32 64 (BitVec.ofNat 64 chunk.length)]) ∗
        ptsTo buf .full chunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length) ∗
        stdinStream (rem.drop 64) ∗ F) ⊢ ExecAtEff onExit nextPc)
    (hoff : off + 4 ≤ cs.len := by decide)
    (hnext : (cs.base + BitVec.ofNat 64 off) + 4#64 = nextPc := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 svc0InstrWord := by decide +kernel) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsTo buf .full oldBs ∗ stdinStream rem ∗ F) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) := by
  cases hx1
  have hx2n : rb.x2.toNat = 64 := by rw [hx2]; rfl
  have hstep := step_sys_read_stdin_ptsTo_sysc_ctx (onExit := onExit) (oldBs := oldBs)
    (rem := rem) (st0 := st) cs.hlen_le (cs.hlen ▸ hoff) rfl halign hslice hnr hfd (by omega)
    (by rw [hx2n]; decide) (fun h => by rw [hx2] at h; cases h)
  rw [hnext, hx2n] at hstep
  exact ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame F hstep) (by sep_perm))
    hcont

/-- Continuation-style 64-byte `SYS_read` that first re-uninitializes the split 64-byte buffer
    `ptsTo buf .full chunk ∗ ptsToUninit (buf + |chunk|) (64 - |chunk|)`. -/
private theorem exec_read64_reuninit (cs : CodeSection) (off : Nat) (nextPc : BitVec 64)
    {onExit : ProcessOutcome → List Effect → Prop} {buf : BitVec 64}
    (rb : MachineRegs) {st : List SyscallEvent} {chunk rem : List (BitVec 8)} {F : SepProp}
    (hchunk_le : chunk.length ≤ 64)
    (hnr : rb.x8 = SYS_READ) (hfd : rb.x0.truncate 32 = 0#32)
    (hx1 : rb.x1 = buf) (hx2 : rb.x2 = 64#64)
    (hcont :
      let nextChunk := rem.take 64
      (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 nextChunk.length } ∗
        syscallTraceOwn (st ++ [.read 0#32 64 (BitVec.ofNat 64 nextChunk.length)]) ∗
        ptsTo buf .full nextChunk ∗
        ptsToUninit (buf + BitVec.ofNat 64 nextChunk.length) (64 - nextChunk.length) ∗
        stdinStream (rem.drop 64) ∗ F) ⊢ ExecAtEff onExit nextPc)
    (hoff : off + 4 ≤ cs.len := by decide)
    (hnext : (cs.base + BitVec.ofNat 64 off) + 4#64 = nextPc := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 svc0InstrWord := by decide +kernel) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length) ∗
      stdinStream rem ∗ F) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) := by
  refine ExecAtEff.bupd_left ?_
    (exec_read64_uninit cs off nextPc rb hnr hfd hx1 hx2 hcont hoff hnext halign hslice)
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length)) ∗
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      stdinStream rem ∗ F)) ?_
  refine Entails.trans (sepConj_mono_left _ (reuninit_buf64 buf chunk hchunk_le)) ?_
  exact Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))

/-- Continuation-style `SYS_write` on `stdout` in `syscOnlyCtx` mode. -/
private theorem exec_write_stdout (cs : CodeSection) (off : Nat) (nextPc : BitVec 64)
    {onExit : ProcessOutcome → List Effect → Prop} {buf : BitVec 64}
    (rb : MachineRegs) {st : List SyscallEvent} {chunk outBytes : List (BitVec 8)}
    {F1 F2 F3 : SepProp}
    (hpos : 0 < chunk.length) (hle : chunk.length ≤ 64)
    (hnr : rb.x8 = SYS_WRITE) (hfd : rb.x0.truncate 32 = 1#32)
    (hx1 : rb.x1 = buf) (hx2 : rb.x2 = BitVec.ofNat 64 chunk.length)
    (hcont :
      (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        syscallTraceOwn (st ++ [.write 1#32 (some chunk) (BitVec.ofNat 64 chunk.length)]) ∗
        ptsTo buf .full chunk ∗ F1 ∗ F2 ∗ stdoutStream (outBytes ++ chunk) ∗ F3) ⊢
        ExecAtEff onExit nextPc)
    (hoff : off + 4 ≤ cs.len := by decide)
    (hnext : (cs.base + BitVec.ofNat 64 off) + 4#64 = nextPc := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 svc0InstrWord := by decide +kernel) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsTo buf .full chunk ∗ F1 ∗ F2 ∗ stdoutStream outBytes ∗ F3) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) := by
  cases hx1
  have hx2n : rb.x2.toNat = chunk.length := by
    rw [hx2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hmax : chunk.length ≤ MAX_RW_COUNT := by
    have : 64 ≤ MAX_RW_COUNT := by decide
    omega
  have hstep := step_sys_write_stdout_sysc_ctx (onExit := onExit) (dq := .full)
    (bs := chunk) (outBytes := outBytes) (st0 := st)
    cs.hlen_le (cs.hlen ▸ hoff) rfl halign hslice hnr hfd hx2n hmax
    (fun h => by rw [h] at hpos; simp at hpos)
  rw [hnext] at hstep
  exact ReachesEffAt.to_exec
    (ReachesEffAt.conseq (by sep_perm) (ReachesEffAt.frame (F1 ∗ F2 ∗ F3) hstep) (by sep_perm))
    hcont

/-- Terminal `SYS_exit_group(0)` step via `step_sys_exit_obs_ctx` and `EffExitObs.sysc st`. -/
private theorem exec_exit0 (cs : CodeSection) (off : Nat)
    {onExit : ProcessOutcome → List Effect → Prop}
    (rb : MachineRegs) {st : List SyscallEvent}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry} {F : SepProp}
    (hnr : rb.x8 = SYS_EXIT_GROUP) (hx0 : rb.x0 = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      ∀ tr : List Effect, syscallTrace tr = st ++ [.exit 0#64] →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs } tr)
    (hoff : off + 4 ≤ cs.len := by decide)
    (halign : (cs.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by decide)
    (hslice : (cs.bs.drop off).take 4 = leBytes32 svc0InstrWord := by decide +kernel) :
    (codeAt cs.base cs.bs ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .full entries ∗ F) ⊢
      ExecAtEff onExit (cs.base + BitVec.ofNat 64 off) := by
  refine Entails.trans (by sep_perm : _ ⊢
    (codeAt cs.base cs.bs ∗ syscallTraceOwn st ∗ regsOwn rb ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .full entries) ∗
    (syscOnlyCtx ∗ F)) ?_
  refine ExecAtEff.frame_drop _ ?_
  refine step_sys_exit_obs_ctx cs.hlen_le (cs.hlen ▸ hoff) rfl halign hslice
    (Or.inr hnr) (EffExitObs.sysc st) ?_
  intro eff fs hsy hfs
  rw [hx0]
  refine hexit fs hfs _ ?_
  rw [syscallTrace_append, hsy]
  rfl

/-! ## 3. C `cat_c.elf` (Stack Buffer) Proof -/

private def catCTextVaddr : BitVec 64 := 0x1001120#64
private def catCTextFileOff : Nat := 0x120
private def catCTextLen : Nat := 0x90
private def catCEPhnum : Nat := 4
private def catCHdrBytes : List (BitVec 8) := catCBytes.take (64 + 56 * catCEPhnum)
private def catCTextBytes : List (BitVec 8) := (catCBytes.drop catCTextFileOff).take catCTextLen

private theorem catCTextBytes_len : catCTextBytes.length = catCTextLen := by decide +kernel
private theorem catCTextBytes_len_le : catCTextBytes.length ≤ 2 ^ 64 := by
  rw [catCTextBytes_len]; decide

private def catC : CodeSection :=
  ⟨catCTextVaddr, catCTextBytes, catCTextLen, catCTextBytes_len, catCTextBytes_len_le⟩

private theorem catC_phdr_rx :
    phdrMapsFileSlice catCHdrBytes catCEPhnum catCTextFileOff catCTextVaddr catCTextLen 5 2 = true := by
  decide +kernel

private theorem catC_parse_props :
    ∃ img,
      ElfImage.parse catCBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = catCTextVaddr ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN := by
  have h :
      (match ElfImage.parse catCBytes with
       | .ok img => img.WellFormed && (img.entry == catCTextVaddr) && decide (img.brkStart.toNat ≤ STACK_BASE_MIN)
       | .error _ => false) = true := by
    decide +kernel
  generalize hp : ElfImage.parse catCBytes = res at h
  cases res with
  | error _ => simp at h
  | ok img =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨img, rfl, h.1.1, h.1.2, h.2⟩

/-- Exit epilogue for `cat_c.elf` (`0x1001194..0x10011a0`) when `rb.x9 = 0#64`. -/
private theorem catC_exit_ok {onExit : ProcessOutcome → List Effect → Prop}
    (rb : MachineRegs) (st : List SyscallEvent)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) {F : SepProp}
    (hx9 : rb.x9 = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      ∀ tr : List Effect, syscallTrace tr = st ++ [.exit 0#64] →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs } tr) :
    (codeAt catCTextVaddr catCTextBytes ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .full entries ∗ F) ⊢
      ExecAtEff onExit 0x1001194#64 := by
  let flags1 := subPState 0#64 0#64
  refine exec_pure catC 0x74 0xf100013f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 9#5) 0#12 false)
    0x1001198#64 { rb with pstate := flags1 } ?_ ?_
  · eff_eval; change some (_, { rb with pstate := subPState rb.x9 0#64 }) = _; rw [hx9]; rfl
  step_pure catC 0x78 0x52800bc8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x5e#16 0)
    0x100119c#64 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP }
  refine exec_pure catC 0x7c 0x1a9f07e0#32 (.condSelect .W32 .CSINC (.gpr 0#5) Reg.xzr Reg.xzr .EQ)
    0x10011a0#64 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP, x0 := 0#64 } ?_ ?_
  · have hcond : ConditionHolds .EQ flags1 = true := by decide
    eff_eval; rw [hcond]; rfl
  exact exec_exit0 catC 0x80 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP, x0 := 0#64 }
    rfl rfl hexit

/-- Main alternating `write`/`read` chunk loop for `cat_c.elf` starting at `0x1001148`. -/
private theorem catC_loop_ok {onExit : ProcessOutcome → List Effect → Prop}
    (buf : BitVec 64) (chunk nextRem outBytes errBytes : List (BitVec 8))
    (entries : FsPath → Option FsEntry)
    (hchunk_pos : 0 < chunk.length) (hchunk_le : chunk.length ≤ 64)
    (rb : MachineRegs) (st : List SyscallEvent)
    (hsp : rb.sp = buf) (hx9 : rb.x9 = BitVec.ofNat 64 chunk.length) (hx10 : rb.x10 = buf)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      ∀ tr : List Effect, syscallTrace tr = st ++ catPostReadSyscalls chunk nextRem →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes ++ chunk ++ nextRem,
               stderr := errBytes, fs := fs } tr) :
    (codeAt catCTextVaddr catCTextBytes ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsTo buf .full chunk ∗
      ptsToUninit (buf + BitVec.ofNat 64 chunk.length) (64 - chunk.length) ∗
      stdinStream nextRem ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
      fsEntries .full entries) ⊢
      ExecAtEff onExit 0x1001148#64 := by
  generalize hn : nextRem.length = len
  induction len using Nat.strongRecOn generalizing chunk nextRem outBytes rb st with
  | ind len ih =>
    let k := chunk.length
    -- Write setup: 0x1001148..0x1001158
    let rbW1 : MachineRegs := { rb with x11 := 0#64 }
    let rbW2 : MachineRegs := { rbW1 with x0 := 1#64 }
    let rbW3 : MachineRegs := { rbW2 with x2 := BitVec.ofNat 64 k }
    let rbW4 : MachineRegs := { rbW3 with x1 := buf }
    let rbW5 : MachineRegs := { rbW4 with x8 := SYS_WRITE }
    step_pure catC 0x28 0xaa1f03eb#32 (.logicalShift .W64 .ORR (.gpr 11#5) Reg.xzr Reg.xzr .LSL 0) 0x100114c#64 rbW1
    step_pure catC 0x2c 0x52800020#32 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0) 0x1001150#64 rbW2
    refine exec_pure catC 0x30 0xcb0b0122#32
      (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 9#5) (.gpr 11#5) .LSL 0) 0x1001154#64 rbW3 ?_ ?_
    · eff_eval; change some (_, { rbW2 with x2 := rb.x9 - 0#64 }) = _
      have : rb.x9 - 0#64 = BitVec.ofNat 64 k := by rw [hx9, BitVec.sub_zero]
      rw [this]; rfl
    refine exec_pure catC 0x34 0x8b0b0141#32
      (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 10#5) (.gpr 11#5) .LSL 0) 0x1001158#64 rbW4 ?_ ?_
    · eff_eval; change some (_, { rbW3 with x1 := rb.x10 + 0#64 }) = _
      have : rb.x10 + 0#64 = buf := by rw [hx10, BitVec.add_zero]
      rw [this]; rfl
    step_pure catC 0x38 0x52800808#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0) 0x100115c#64 rbW5
    -- 0x100115c: svc #0 (write)
    refine exec_write_stdout catC 0x3c 0x1001160#64 rbW5 hchunk_pos hchunk_le rfl rfl rfl rfl ?_
    -- Post-write check + next-read setup: 0x1001160..0x1001180
    let rbW6 : MachineRegs := { rbW5 with x0 := BitVec.ofNat 64 k }
    let flagsW7 := subPState (BitVec.ofNat 64 k) 0#64
    let rbW7 : MachineRegs := { rbW6 with pstate := flagsW7 }
    let rbW8 : MachineRegs := { rbW7 with x11 := BitVec.ofNat 64 k }
    let flagsW9 := subPState (BitVec.ofNat 64 k) (BitVec.ofNat 64 k)
    let rbW9 : MachineRegs := { rbW8 with pstate := flagsW9 }
    let rbR1 : MachineRegs := { rbW9 with x0 := 0#64 }
    let rbR2 : MachineRegs := { rbR1 with x1 := buf }
    let rbR3 : MachineRegs := { rbR2 with x2 := 64#64 }
    let rbR4 : MachineRegs := { rbR3 with x8 := SYS_READ }
    step_pure catC 0x40 0xf100001f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0#12 false) 0x1001164#64 rbW7
    refine exec_pure catC 0x44 0x5400020d#32 (.bCond .LE 64#64) 0x1001168#64 rbW7 ?_ ?_
    · have hle_f := cmp64_zero_le_false k hchunk_pos hchunk_le
      dsimp only [evalPureInstr?, rbW7]; rw [hle_f]; rfl
    refine exec_pure catC 0x48 0x8b0b000b#32
      (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 11#5) .LSL 0) 0x100116c#64 rbW8 ?_ ?_
    · eff_eval; change some (_, { rbW7 with x11 := BitVec.ofNat 64 k + 0#64 }) = _; rw [BitVec.add_zero]; rfl
    refine exec_pure catC 0x4c 0xeb09017f#32
      (.addSubShift .W64 .SUBS Reg.xzr (.gpr 11#5) (.gpr 9#5) .LSL 0) 0x1001170#64 rbW9 ?_ ?_
    · eff_eval
      change some (_, { rbW8 with pstate := subPState (BitVec.ofNat 64 k) rb.x9 }) = _
      have : subPState (BitVec.ofNat 64 k) rb.x9 = flagsW9 := by rw [hx9]
      rw [this]; rfl
    refine exec_pure catC 0x50 0x54fffeeb#32 (.bCond .LT (-36#64)) 0x1001174#64 rbW9 ?_ ?_
    · have hlt_f := cmp64_self_lt_false (BitVec.ofNat 64 k)
      dsimp only [evalPureInstr?, rbW9]; rw [hlt_f]; rfl
    step_pure catC 0x54 0xaa1f03e0#32 (.logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) 0x1001178#64 rbR1
    refine exec_pure catC 0x58 0x910003e1#32
      (.addSubImm .W64 .ADD (.gpr 1#5) Reg.sp 0#12 false) 0x100117c#64 rbR2 ?_ ?_
    · eff_eval; change some (_, { rbR1 with x1 := rb.sp + 0#64 }) = _
      have : rb.sp + 0#64 = buf := by rw [hsp, BitVec.add_zero]
      rw [this]; rfl
    step_pure catC 0x5c 0x52800802#32 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) 0x1001180#64 rbR3
    step_pure catC 0x60 0x528007e8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) 0x1001184#64 rbR4
    -- 0x1001184: svc #0 (next read)
    refine exec_read64_reuninit catC 0x64 0x1001188#64 rbR4 hchunk_le rfl rfl rfl rfl ?_
    dsimp only
    let nextChunk := nextRem.take 64
    have hnext_le : nextChunk.length ≤ 64 := by rw [List.length_take]; exact Nat.min_le_left ..
    let rbR5 : MachineRegs := { rbR4 with x0 := BitVec.ofNat 64 nextChunk.length }
    let rbR6 : MachineRegs := { rbR5 with x9 := BitVec.ofNat 64 nextChunk.length }
    let flagsR7 := subPState (BitVec.ofNat 64 nextChunk.length) 1#64
    let rbR7 : MachineRegs := { rbR6 with pstate := flagsR7 }
    let stR := st ++ [.write 1#32 (some chunk) (BitVec.ofNat 64 k)] ++
      [.read 0#32 64 (BitVec.ofNat 64 nextChunk.length)]
    refine exec_pure catC 0x68 0xaa0003e9#32
      (.logicalShift .W64 .ORR (.gpr 9#5) Reg.xzr (.gpr 0#5) .LSL 0) 0x100118c#64 rbR6 ?_ ?_
    · eff_eval; simp only [BitVec.zero_or]; rfl
    step_pure catC 0x6c 0xf100041f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0x1#12 false) 0x1001190#64 rbR7
    have hge_iff := cmp64_one_ge_iff nextChunk.length hnext_le
    cases nextRem with
    | nil =>
      have hge_f : ConditionHolds .GE flagsR7 = false := by
        dsimp only [flagsR7]; rw [hge_iff]; simp [nextChunk]
      refine exec_pure catC 0x70 0x54fffdca#32 (.bCond .GE (-72#64)) 0x1001194#64 rbR7 ?_ ?_
      · dsimp only [evalPureInstr?, rbR7]; rw [hge_f]; rfl
      refine Entails.trans (by sep_perm)
        (catC_exit_ok rbR7 stR (outBytes ++ chunk) errBytes entries
          (F := ptsTo buf .full nextChunk ∗
            ptsToUninit (buf + BitVec.ofNat 64 nextChunk.length) (64 - nextChunk.length) ∗
            stdinStream ([].drop 64))
          (by simp [rbR7, rbR6, nextChunk]) (fun fs hfs tr htr => ?_))
      have hhex := hexit fs hfs tr
      simp only [List.append_nil, catPostReadSyscalls, catExpectedSyscalls] at hhex
      apply hhex
      rw [htr]
      simp [stR, nextChunk, k]
    | cons b2 bs2 =>
      have hge_t : ConditionHolds .GE flagsR7 = true := by
        dsimp only [flagsR7]; rw [hge_iff]; simp [nextChunk]
      refine exec_pure catC 0x70 0x54fffdca#32 (.bCond .GE (-72#64)) 0x1001148#64 rbR7 ?_ ?_
      · dsimp only [evalPureInstr?, rbR7]; rw [hge_t]; rfl
      have hnr_lt : ((b2 :: bs2).drop 64).length < len := by
        rw [← hn]; simp only [List.length_drop, List.length_cons]; omega
      refine ih ((b2 :: bs2).drop 64).length hnr_lt nextChunk ((b2 :: bs2).drop 64)
        (outBytes ++ chunk) (by simp [nextChunk]) hnext_le rbR7 stR
        hsp rfl hx10 (fun fs hfs tr htr => ?_) rfl
      have htd : nextChunk ++ (b2 :: bs2).drop 64 = b2 :: bs2 := List.take_append_drop 64 (b2 :: bs2)
      have hout_eq : (outBytes ++ chunk) ++ nextChunk ++ (b2 :: bs2).drop 64 =
          outBytes ++ chunk ++ b2 :: bs2 := by
        rw [List.append_assoc (outBytes ++ chunk), htd]
      rw [hout_eq]
      apply hexit fs hfs tr
      rw [htr]
      simp only [stR, catPostReadSyscalls, catExpectedSyscalls_cons, nextChunk, k,
        List.append_assoc, List.cons_append, List.nil_append]

/-- Whole-binary `syscOnlyCtx` `ExecAtEff` derivation for C `cat_c.elf`. -/
private theorem catC_exec_exact {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse catCBytes = .ok img)
    (hentry : img.entry = catCTextVaddr)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => catOutPost inputs out ∧ syscallTrace tr = catExpectedSyscalls inputs.stdin)
        img.entry := by
  rw [hentry]
  refine ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_left _
      (elf_world_init_stack64 hparse hvalid hbrk hload rfl rfl catC_phdr_rx (by decide)))
      (bupd_frame_r _ _)) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    codeAt catCTextVaddr catCTextBytes ∗ syscOnlyCtx ∗
      regsOwn (initMachineRegs s0.sp) ∗ syscallTraceOwn [] ∗
      ptsToUninit (s0.sp - 64#64) 64 ∗ stdinStream inputs.stdin ∗
      stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries) ?_
  let buf := s0.sp - 64#64
  let rb0 := initMachineRegs s0.sp
  let rb1 : MachineRegs := { rb0 with sp := buf }
  let rb2 : MachineRegs := { rb1 with x0 := 0#64 }
  let rb3 : MachineRegs := { rb2 with x1 := buf }
  let rb4 : MachineRegs := { rb3 with x2 := 64#64 }
  let rb5 : MachineRegs := { rb4 with x8 := SYS_READ }
  step_pure catC 0x0 0xd10103ff#32 (.addSubImm .W64 .SUB Reg.sp Reg.sp 0x40#12 false) 0x1001124#64 rb1
  step_pure catC 0x4 0xaa1f03e0#32 (.logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) 0x1001128#64 rb2
  refine exec_pure catC 0x8 0x910003e1#32
    (.addSubImm .W64 .ADD (.gpr 1#5) Reg.sp 0#12 false) 0x100112c#64 rb3 ?_ ?_
  · eff_eval; change some (_, { rb2 with x1 := buf + 0#64 }) = _; rw [BitVec.add_zero]; rfl
  step_pure catC 0xc 0x52800802#32 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) 0x1001130#64 rb4
  step_pure catC 0x10 0x528007e8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) 0x1001134#64 rb5
  refine exec_read64_uninit catC 0x14 0x1001138#64 rb5 rfl rfl rfl rfl ?_
  dsimp only
  let fc := inputs.stdin.take 64
  have hfc_le : fc.length ≤ 64 := by rw [List.length_take]; exact Nat.min_le_left ..
  let rb6 : MachineRegs := { rb5 with x0 := BitVec.ofNat 64 fc.length }
  let rb7 : MachineRegs := { rb6 with x9 := BitVec.ofNat 64 fc.length }
  let flags8 := subPState (BitVec.ofNat 64 fc.length) 1#64
  let rb8 : MachineRegs := { rb7 with pstate := flags8 }
  let rb9 : MachineRegs := { rb8 with x10 := buf }
  refine exec_pure catC 0x18 0xaa0003e9#32
    (.logicalShift .W64 .ORR (.gpr 9#5) Reg.xzr (.gpr 0#5) .LSL 0) 0x100113c#64 rb7 ?_ ?_
  · eff_eval; simp only [BitVec.zero_or]; rfl
  step_pure catC 0x1c 0xf100041f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0x1#12 false) 0x1001140#64 rb8
  refine exec_pure catC 0x20 0x910003ea#32
    (.addSubImm .W64 .ADD (.gpr 10#5) Reg.sp 0#12 false) 0x1001144#64 rb9 ?_ ?_
  · eff_eval; change some (_, { rb8 with x10 := buf + 0#64 }) = _; rw [BitVec.add_zero]; rfl
  have hlt_iff := cmp64_one_lt_iff fc.length hfc_le
  cases hstdin : inputs.stdin with
  | nil =>
    have hlt_t : ConditionHolds .LT flags8 = true := by
      have : fc.length = 0 := by simp [fc, hstdin]
      simp [flags8, this]
    refine exec_pure catC 0x24 0x5400028b#32 (.bCond .LT 80#64) 0x1001194#64 rb9 ?_ ?_
    · dsimp only [evalPureInstr?, rb9, rb8]; rw [hlt_t]; rfl
    simp only [List.nil_append, List.take_nil, List.drop_nil, List.length_nil]
    refine Entails.trans (by dsimp only [catC]; sep_perm)
      (catC_exit_ok rb9 [.read 0#32 64 0#64] [] []
        (initFsState inputs).entries
        (F := ptsTo (s0.sp - 64#64) .full [] ∗
          ptsToUninit ((s0.sp - 64#64) + 0#64) (64 - 0) ∗
          stdinStream [])
        (by simp [rb9, rb8, rb7, fc, hstdin]) (fun fs hfs tr htr => ?_))
    refine ⟨⟨rfl, rfl, by simp [hstdin], rfl, hfs⟩, ?_⟩
    rw [htr]
    simp [catExpectedSyscalls]
  | cons b bs =>
    have hlt_f : ConditionHolds .LT flags8 = false := by
      have : fc.length ≠ 0 := by simp [fc, hstdin]
      simpa [flags8, this] using hlt_iff
    refine exec_pure catC 0x24 0x5400028b#32 (.bCond .LT 80#64) 0x1001148#64 rb9 ?_ ?_
    · dsimp only [evalPureInstr?, rb9, rb8]; rw [hlt_f]; rfl
    rw [List.nil_append]
    refine catC_loop_ok buf ((b :: bs).take 64) ((b :: bs).drop 64) [] []
      (initFsState inputs).entries
      (by simp) (by rw [List.length_take]; exact Nat.min_le_left ..) rb9
      [.read 0#32 64 (BitVec.ofNat 64 ((b :: bs).take 64).length)]
      rfl (by simp [rb9, rb8, rb7, fc, hstdin]) rfl (fun fs hfs tr htr => ?_)
    have htd : (b :: bs).take 64 ++ (b :: bs).drop 64 = inputs.stdin := by
      rw [List.take_append_drop, hstdin]
    refine ⟨⟨rfl, rfl, by rw [List.nil_append, htd], rfl, hfs⟩, ?_⟩
    rw [htr]
    simp only [catExpectedSyscalls_cons]

/-! ## 4. Rust `cat_rs.elf` (Static `.bss` Buffer) Proof -/

private def catRsTextVaddr : BitVec 64 := 0x1001158#64
private def catRsTextFileOff : Nat := 0x158
private def catRsTextLen : Nat := 0x90
private def catRsEPhnum : Nat := 5
private def catRsBssVaddr : BitVec 64 := 0x10021e8#64
private def catRsHdrBytes : List (BitVec 8) := catRsBytes.take (64 + 56 * catRsEPhnum)
private def catRsTextBytes : List (BitVec 8) := (catRsBytes.drop catRsTextFileOff).take catRsTextLen

private def catRsBssAtom : ObjDataAtom :=
  { id := ⟨"cat_rs", 0⟩, kind := .bss, align := 1, size := 64 }

private def catRsPl : LinkPlacement :=
  { atomAddr := fun _ => catRsBssVaddr }

private theorem catRsTextBytes_len : catRsTextBytes.length = catRsTextLen := by decide +kernel
private theorem catRsTextBytes_len_le : catRsTextBytes.length ≤ 2 ^ 64 := by
  rw [catRsTextBytes_len]; decide

private def catRs : CodeSection :=
  ⟨catRsTextVaddr, catRsTextBytes, catRsTextLen, catRsTextBytes_len, catRsTextBytes_len_le⟩

private theorem catRs_phdr_rx :
    phdrMapsFileSlice catRsHdrBytes catRsEPhnum catRsTextFileOff catRsTextVaddr catRsTextLen 5 2 = true := by
  decide +kernel

private theorem catRs_phdr_bss :
    checkPhdrBssDataAtom catRsHdrBytes catRsBssAtom catRsPl = true := by
  decide +kernel

private theorem catRs_parse_props :
    ∃ img,
      ElfImage.parse catRsBytes = .ok img ∧
      img.WellFormed = true ∧
      img.entry = catRsTextVaddr ∧
      img.brkStart.toNat ≤ STACK_BASE_MIN := by
  have h :
      (match ElfImage.parse catRsBytes with
       | .ok img => img.WellFormed && (img.entry == catRsTextVaddr) && decide (img.brkStart.toNat ≤ STACK_BASE_MIN)
       | .error _ => false) = true := by
    decide +kernel
  generalize hp : ElfImage.parse catRsBytes = res at h
  cases res with
  | error _ => simp at h
  | ok img =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    exact ⟨img, rfl, h.1.1, h.1.2, h.2⟩

/-- Exit epilogue for `cat_rs.elf` (`0x10011d4..0x10011e0`) when `rb.x10 = 0#64`. -/
private theorem catRs_exit_ok {onExit : ProcessOutcome → List Effect → Prop}
    (rb : MachineRegs) (st : List SyscallEvent)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) {F : SepProp}
    (hx10 : rb.x10 = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      ∀ tr : List Effect, syscallTrace tr = st ++ [.exit 0#64] →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs } tr) :
    (codeAt catRsTextVaddr catRsTextBytes ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries .full entries ∗ F) ⊢
      ExecAtEff onExit 0x10011d4#64 := by
  let flags1 := subPState 0#64 0#64
  refine exec_pure catRs 0x7c 0xf100015f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 10#5) 0#12 false)
    0x10011d8#64 { rb with pstate := flags1 } ?_ ?_
  · eff_eval; change some (_, { rb with pstate := subPState rb.x10 0#64 }) = _; rw [hx10]; rfl
  step_pure catRs 0x80 0x52800bc8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x5e#16 0)
    0x10011dc#64 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP }
  refine exec_pure catRs 0x84 0x1a9f07e0#32 (.condSelect .W32 .CSINC (.gpr 0#5) Reg.xzr Reg.xzr .EQ)
    0x10011e0#64 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP, x0 := 0#64 } ?_ ?_
  · have hcond : ConditionHolds .EQ flags1 = true := by decide
    eff_eval; rw [hcond]; rfl
  exact exec_exit0 catRs 0x88 { rb with pstate := flags1, x8 := SYS_EXIT_GROUP, x0 := 0#64 }
    rfl rfl hexit

/-- Main post-read loop for Rust `cat_rs.elf` starting at `0x1001174` (handles both EOF exit
    when `chunk = []` and alternating `write` + next `read` + loop back to `0x1001174`). -/
private theorem catRs_loop_ok {onExit : ProcessOutcome → List Effect → Prop}
    (chunk nextRem outBytes errBytes : List (BitVec 8))
    (entries : FsPath → Option FsEntry)
    (hchunk_le : chunk.length ≤ 64)
    (hnil_rem : chunk = [] → nextRem = [])
    (rb : MachineRegs) (st : List SyscallEvent)
    (hx0 : rb.x0 = BitVec.ofNat 64 chunk.length) (hx9 : rb.x9 = catRsBssVaddr)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      ∀ tr : List Effect,
        syscallTrace tr = st ++ catLoopTailSyscalls chunk nextRem →
      onExit { exitCode := 0#64, signal := none, stdout := outBytes ++ chunk ++ nextRem,
               stderr := errBytes, fs := fs } tr) :
    (codeAt catRsTextVaddr catRsTextBytes ∗ syscOnlyCtx ∗ regsOwn rb ∗ syscallTraceOwn st ∗
      ptsTo catRsBssVaddr .full chunk ∗
      ptsToUninit (catRsBssVaddr + BitVec.ofNat 64 chunk.length) (64 - chunk.length) ∗
      stdinStream nextRem ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗
      fsEntries .full entries) ⊢
      ExecAtEff onExit 0x1001174#64 := by
  generalize hn : chunk.length + nextRem.length = len
  induction len using Nat.strongRecOn generalizing chunk nextRem outBytes rb st with
  | ind len ih =>
    let k := chunk.length
    let rb1 : MachineRegs := { rb with x10 := BitVec.ofNat 64 k }
    let flags2 := subPState (BitVec.ofNat 64 k) 1#64
    let rb2 : MachineRegs := { rb1 with pstate := flags2 }
    refine exec_pure catRs 0x1c 0xaa0003ea#32
      (.logicalShift .W64 .ORR (.gpr 10#5) Reg.xzr (.gpr 0#5) .LSL 0) 0x1001178#64 rb1 ?_ ?_
    · eff_eval; simp only [BitVec.zero_or]
      change some (_, { rb with x10 := rb.x0 }) = _
      dsimp only [rb1]; rw [hx0]; rfl
    refine exec_pure catRs 0x20 0xf100041f#32
      (.addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0x1#12 false) 0x100117c#64 rb2 ?_ ?_
    · eff_eval; change some (_, { rb1 with pstate := subPState rb.x0 1#64 }) = _
      have : subPState rb.x0 1#64 = flags2 := by rw [hx0]
      rw [this]; rfl
    have hlt_iff := cmp64_one_lt_iff k hchunk_le
    cases chunk with
    | nil =>
      have hrem_nil : nextRem = [] := hnil_rem rfl
      subst hrem_nil
      have hlt_t : ConditionHolds .LT flags2 = true := by simp [flags2, k]
      refine exec_pure catRs 0x24 0x540002cb#32 (.bCond .LT 88#64) 0x10011d4#64 rb2 ?_ ?_
      · dsimp only [evalPureInstr?, rb2]; rw [hlt_t]; rfl
      refine Entails.trans (by sep_perm)
        (catRs_exit_ok rb2 st outBytes errBytes entries
          (F := ptsTo catRsBssVaddr .full [] ∗
            ptsToUninit (catRsBssVaddr + BitVec.ofNat 64 k) (64 - k) ∗ stdinStream [])
          (by simp [rb2, rb1, k]) (fun fs hfs tr htr => ?_))
      have hhex := hexit fs hfs tr
      simp only [List.append_nil] at hhex
      apply hhex
      rw [htr]
      simp only [catLoopTailSyscalls]
    | cons b bs =>
      have hk_pos : 0 < k := by simp [k]
      have hlt_f : ConditionHolds .LT flags2 = false := by
        have hne : k ≠ 0 := by omega
        simpa [flags2, hne] using hlt_iff
      refine exec_pure catRs 0x24 0x540002cb#32 (.bCond .LT 88#64) 0x1001180#64 rb2 ?_ ?_
      · dsimp only [evalPureInstr?, rb2]; rw [hlt_f]; rfl
      -- Write setup: 0x1001180..0x1001190
      let rbW1 : MachineRegs := { rb2 with x11 := 0#64 }
      let rbW2 : MachineRegs := { rbW1 with x0 := 1#64 }
      let rbW3 : MachineRegs := { rbW2 with x1 := catRsBssVaddr }
      let rbW4 : MachineRegs := { rbW3 with x2 := BitVec.ofNat 64 k }
      let rbW5 : MachineRegs := { rbW4 with x8 := SYS_WRITE }
      step_pure catRs 0x28 0xaa1f03eb#32 (.logicalShift .W64 .ORR (.gpr 11#5) Reg.xzr Reg.xzr .LSL 0) 0x1001184#64 rbW1
      step_pure catRs 0x2c 0x52800020#32 (.moveWide .W32 .MOVZ (.gpr 0#5) 0x1#16 0) 0x1001188#64 rbW2
      refine exec_pure catRs 0x30 0x8b0b0121#32
        (.addSubShift .W64 .ADD (.gpr 1#5) (.gpr 9#5) (.gpr 11#5) .LSL 0) 0x100118c#64 rbW3 ?_ ?_
      · eff_eval; change some (_, { rbW2 with x1 := rb.x9 + 0#64 }) = _
        have : rb.x9 + 0#64 = catRsBssVaddr := by rw [hx9, BitVec.add_zero]
        rw [this]; rfl
      refine exec_pure catRs 0x34 0xcb0b0142#32
        (.addSubShift .W64 .SUB (.gpr 2#5) (.gpr 10#5) (.gpr 11#5) .LSL 0) 0x1001190#64 rbW4 ?_ ?_
      · eff_eval; change some (_, { rbW3 with x2 := BitVec.ofNat 64 k - 0#64 }) = _; rw [BitVec.sub_zero]; rfl
      step_pure catRs 0x38 0x52800808#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x40#16 0) 0x1001194#64 rbW5
      -- 0x1001194: svc #0 (write)
      refine exec_write_stdout catRs 0x3c 0x1001198#64 rbW5 hk_pos hchunk_le rfl rfl rfl rfl ?_
      -- Post-write check + next-read setup: 0x1001198..0x10011b8
      let rbW6 : MachineRegs := { rbW5 with x0 := BitVec.ofNat 64 k }
      let flagsW7 := subPState (BitVec.ofNat 64 k) 0#64
      let rbW7 : MachineRegs := { rbW6 with pstate := flagsW7 }
      let rbW8 : MachineRegs := { rbW7 with x11 := BitVec.ofNat 64 k }
      let flagsW9 := subPState (BitVec.ofNat 64 k) (BitVec.ofNat 64 k)
      let rbW9 : MachineRegs := { rbW8 with pstate := flagsW9 }
      let rbR1 : MachineRegs := { rbW9 with x0 := 0#64 }
      let rbR2 : MachineRegs := { rbR1 with x8 := SYS_READ }
      let rbR3 : MachineRegs := { rbR2 with x1 := catRsBssVaddr }
      let rbR4 : MachineRegs := { rbR3 with x2 := 64#64 }
      step_pure catRs 0x40 0xf100001f#32 (.addSubImm .W64 .SUBS Reg.xzr (.gpr 0#5) 0#12 false) 0x100119c#64 rbW7
      refine exec_pure catRs 0x44 0x5400014d#32 (.bCond .LE 40#64) 0x10011a0#64 rbW7 ?_ ?_
      · have hle_f := cmp64_zero_le_false k hk_pos hchunk_le
        dsimp only [evalPureInstr?, rbW7]; rw [hle_f]; rfl
      refine exec_pure catRs 0x48 0x8b0b000b#32
        (.addSubShift .W64 .ADD (.gpr 11#5) (.gpr 0#5) (.gpr 11#5) .LSL 0) 0x10011a4#64 rbW8 ?_ ?_
      · eff_eval; change some (_, { rbW7 with x11 := BitVec.ofNat 64 k + 0#64 }) = _; rw [BitVec.add_zero]; rfl
      refine exec_pure catRs 0x4c 0xeb0a017f#32
        (.addSubShift .W64 .SUBS Reg.xzr (.gpr 11#5) (.gpr 10#5) .LSL 0) 0x10011a8#64 rbW9 ?_ ?_
      · eff_eval; rfl
      refine exec_pure catRs 0x50 0x54fffeeb#32 (.bCond .LT (-36#64)) 0x10011ac#64 rbW9 ?_ ?_
      · have hlt_f := cmp64_self_lt_false (BitVec.ofNat 64 k)
        dsimp only [evalPureInstr?, rbW9]; rw [hlt_f]; rfl
      step_pure catRs 0x54 0xaa1f03e0#32 (.logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) 0x10011b0#64 rbR1
      step_pure catRs 0x58 0x528007e8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) 0x10011b4#64 rbR2
      refine exec_pure catRs 0x5c 0xaa0903e1#32
        (.logicalShift .W64 .ORR (.gpr 1#5) Reg.xzr (.gpr 9#5) .LSL 0) 0x10011b8#64 rbR3 ?_ ?_
      · eff_eval; simp only [BitVec.zero_or]
        change some (_, { rbR2 with x1 := rb.x9 }) = _
        dsimp only [rbR3]; rw [hx9]; rfl
      step_pure catRs 0x60 0x52800802#32 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) 0x10011bc#64 rbR4
      -- 0x10011bc: svc #0 (next read)
      refine exec_read64_reuninit catRs 0x64 0x10011c0#64 rbR4 hchunk_le rfl rfl rfl rfl ?_
      dsimp only
      let nextChunk := nextRem.take 64
      have hnext_le : nextChunk.length ≤ 64 := by rw [List.length_take]; exact Nat.min_le_left ..
      let rbR5 : MachineRegs := { rbR4 with x0 := BitVec.ofNat 64 nextChunk.length }
      let stR := st ++ [.write 1#32 (some (b :: bs)) (BitVec.ofNat 64 k)] ++
        [.read 0#32 64 (BitVec.ofNat 64 nextChunk.length)]
      -- 0x10011c0: b 0x1001174
      refine exec_pure catRs 0x68 0x17ffffed#32 (.b (-76#64)) 0x1001174#64 rbR5 ?_ ?_
      · dsimp only [evalPureInstr?]; rfl
      have hlt_len : nextChunk.length + (nextRem.drop 64).length < len := by
        have htd : nextChunk.length + (nextRem.drop 64).length = nextRem.length := by
          simp only [nextChunk, List.length_take, List.length_drop]; omega
        rw [htd, ← hn]; simp only [List.length_cons]; omega
      have hnil_next : nextChunk = [] → nextRem.drop 64 = [] := by
        intro hnc
        cases nextRem with
        | nil => rfl
        | cons _ _ => simp [nextChunk] at hnc
      refine ih (nextChunk.length + (nextRem.drop 64).length) hlt_len nextChunk (nextRem.drop 64)
        (outBytes ++ b :: bs) hnext_le hnil_next rbR5 stR rfl hx9 (fun fs hfs tr htr => ?_) rfl
      have htd : nextChunk ++ nextRem.drop 64 = nextRem := List.take_append_drop 64 nextRem
      have hout_eq : (outBytes ++ b :: bs) ++ nextChunk ++ nextRem.drop 64 =
          outBytes ++ (b :: bs) ++ nextRem := by
        rw [List.append_assoc (outBytes ++ b :: bs), htd]
      rw [hout_eq]
      apply hexit fs hfs tr
      rw [htr]
      cases nextRem with
      | nil =>
        simp only [stR, nextChunk, List.take_nil, List.length_nil, catLoopTailSyscalls,
          catPostReadSyscalls, catExpectedSyscalls, k, List.append_assoc, List.cons_append,
          List.nil_append]
      | cons b2 bs2 =>
        have hnc_cons : nextChunk = b2 :: bs2.take 63 := rfl
        rw [hnc_cons]
        simp only [stR, catLoopTailSyscalls, catPostReadSyscalls, catExpectedSyscalls_cons, k,
          List.append_assoc, List.cons_append, List.nil_append]
        rfl

/-- Whole-binary `syscOnlyCtx` `ExecAtEff` derivation for Rust `cat_rs.elf`. -/
private theorem catRs_exec_exact {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hparse : ElfImage.parse catRsBytes = .ok img)
    (hentry : img.entry = catRsTextVaddr)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : inputs.Valid)
    (hload : img.loadState inputs = .ok s0) :
    (fullStateWorld s0 ∗ (syscOnlyCtx ∗ syscallTraceOwn [])) ⊢
      ExecAtEff (fun out tr => catOutPost inputs out ∧ syscallTrace tr = catExpectedSyscalls inputs.stdin)
        img.entry := by
  rw [hentry]
  refine Entails.trans (sepConj_mono_left _
    (elf_world_init_bss64 (bssAtom := catRsBssAtom) (pl := catRsPl)
      hparse hvalid hbrk hload rfl rfl catRs_phdr_rx rfl rfl catRs_phdr_bss (by decide) (by decide))) ?_
  refine Entails.trans (by sep_perm : _ ⊢
    codeAt catRsTextVaddr catRsTextBytes ∗ syscOnlyCtx ∗
      regsOwn (initMachineRegs s0.sp) ∗ syscallTraceOwn [] ∗
      ptsTo catRsBssVaddr .full (List.replicate 64 0#8) ∗ stdinStream inputs.stdin ∗
      stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries) ?_
  let rb0 := initMachineRegs s0.sp
  let rb1 : MachineRegs := { rb0 with x9 := catRsBssVaddr }
  let rb2 : MachineRegs := { rb1 with x0 := 0#64 }
  let rb3 : MachineRegs := { rb2 with x8 := SYS_READ }
  let rb4 : MachineRegs := { rb3 with x1 := catRsBssVaddr }
  let rb5 : MachineRegs := { rb4 with x2 := 64#64 }
  step_pure catRs 0x0 0xd503201f#32 .nop 0x100115c#64 rb0
  step_pure catRs 0x4 0x10008469#32 (.adr false (.gpr 9#5) 0x108c#64) 0x1001160#64 rb1
  step_pure catRs 0x8 0xaa1f03e0#32 (.logicalShift .W64 .ORR (.gpr 0#5) Reg.xzr Reg.xzr .LSL 0) 0x1001164#64 rb2
  step_pure catRs 0xc 0x528007e8#32 (.moveWide .W32 .MOVZ (.gpr 8#5) 0x3f#16 0) 0x1001168#64 rb3
  refine exec_pure catRs 0x10 0xaa0903e1#32
    (.logicalShift .W64 .ORR (.gpr 1#5) Reg.xzr (.gpr 9#5) .LSL 0) 0x100116c#64 rb4 ?_ ?_
  · eff_eval; simp only [BitVec.zero_or]; rfl
  step_pure catRs 0x14 0x52800802#32 (.moveWide .W32 .MOVZ (.gpr 2#5) 0x40#16 0) 0x1001170#64 rb5
  -- 0x1001170: svc #0 (first read directly over initialized `.bss` `ptsTo`)
  refine exec_read64_ptsTo catRs 0x18 0x1001174#64 rb5 rfl rfl rfl rfl List.length_replicate ?_
  dsimp only
  let fc := inputs.stdin.take 64
  have hfc_le : fc.length ≤ 64 := by rw [List.length_take]; exact Nat.min_le_left ..
  have hnil_fc : fc = [] → inputs.stdin.drop 64 = [] := by
    intro hfc
    cases h : inputs.stdin with
    | nil => rfl
    | cons _ _ => simp [fc, h] at hfc
  refine catRs_loop_ok fc (inputs.stdin.drop 64) [] [] (initFsState inputs).entries
    hfc_le hnil_fc { rb5 with x0 := BitVec.ofNat 64 fc.length }
    ([] ++ [.read 0#32 64 (BitVec.ofNat 64 fc.length)]) rfl rfl (fun fs hfs tr htr => ?_)
  have htd : fc ++ inputs.stdin.drop 64 = inputs.stdin := List.take_append_drop 64 inputs.stdin
  refine ⟨⟨rfl, rfl, by rw [List.nil_append, htd], rfl, hfs⟩, ?_⟩
  rw [htr]
  cases hstdin : inputs.stdin with
  | nil => simp [fc, hstdin, catLoopTailSyscalls, catExpectedSyscalls]
  | cons b bs =>
    have hfc_cons : fc = b :: bs.take 63 := by simp [fc, hstdin]
    simp only [hfc_cons, catLoopTailSyscalls, catPostReadSyscalls, catExpectedSyscalls_cons,
      List.nil_append]
    rfl

/-! ## 5. Demo 2 (`CatCRustSyscallEquivStmt`), Demo 2b (`CatCReadDiffDataEquivStmt`), & Multi-Chunk Witness -/

private theorem stackTop_le_userVaLimit {inputs : ProcessInputs} (hvalid : inputs.Valid) :
    inputs.init.stackTop.toNat ≤ USER_VA_LIMIT := by
  have hb := execve_nat_bounds hvalid
  have htask : TASK_SIZE ≤ USER_VA_LIMIT := by decide
  omega

/-- **Demo 2 (Logical Syscall-Trace Equivalence)**: Compiled C `cat_c.elf` (64-byte stack buffer)
    and compiled Rust `cat_rs.elf` (64-byte static `.bss` buffer) emit identical interleaved
    `read`/`write`/`exit` logical `syscallTrace`s and identical observable outcomes for all valid
    inputs of arbitrary `stdin` length. -/
theorem catCRust_syscallEquiv : CatCRustSyscallEquivStmt := by
  obtain ⟨imgC, hparseC, hwfC, hentryC, hbrkC⟩ := catC_parse_props
  obtain ⟨imgRs, hparseRs, hwfRs, hentryRs, hbrkRs⟩ := catRs_parse_props
  refine elfSyscallEquiv_of_exec hparseC hparseRs
    (fun _ hv => stackTop_le_userVaLimit hv)
    (fun _ hv => loadState_ok_of_valid hwfC hbrkC hv)
    (fun _ hv => loadState_ok_of_valid hwfRs hbrkRs hv)
    (fun _ _ hv hload => catC_exec_exact hparseC hentryC hbrkC hv hload)
    (fun _ _ hv hload => catRs_exec_exact hparseRs hentryRs hbrkRs hv hload) ?_
  intro _ out1 out2 _ h1 h2
  exact ⟨by rw [h1.1, h2.1], by rw [h1.2.1, h2.2.1], by rw [h1.2.2.1, h2.2.2.1],
    by rw [h1.2.2.2.1, h2.2.2.2.1], by rw [h1.2.2.2.2, h2.2.2.2.2]⟩

/-- **Demo 2b (Data-Independent `read` Syscalls)**: On `cat_c.elf`, two runs with the same
    process environment and equal `stdin.length` produce identical `read` syscall traces even
    when their `stdin` byte contents differ. -/
theorem catC_readDiffData_equiv : CatCReadDiffDataEquivStmt := by
  obtain ⟨imgC, hparseC, _, hentryC, hbrkC⟩ := catC_parse_props
  refine ⟨imgC, hparseC, ?_⟩
  intro i1 i2 s01 s02 out1 out2 tr1 tr2 hv1 hv2 hpub hload1 hex1 hload2 hex2
  have hrun1 := elf_adequacy_sysc (oom := fun _ => False) (stackTop_le_userVaLimit hv1) hload1
    (catC_exec_exact hparseC hentryC hbrkC hv1 hload1)
  have hrun2 := elf_adequacy_sysc (oom := fun _ => False) (stackTop_le_userVaLimit hv2) hload2
    (catC_exec_exact hparseC hentryC hbrkC hv2 hload2)
  have hlen : i1.stdin.length = i2.stdin.length := congrArg (fun t => t.2.2.2.2.2.2) hpub
  have ht1 : syscallTrace tr1 = catExpectedSyscalls i1.stdin :=
    (processRunsTo_exitsWithTrace_spec hrun1 hex1).2
  have ht2 : syscallTrace tr2 = catExpectedSyscalls i2.stdin :=
    (processRunsTo_exitsWithTrace_spec hrun2 hex2).2
  unfold readSyscalls
  rw [ht1, ht2]
  exact filterRead_catExpectedSyscalls_eq i1.stdin i2.stdin hlen

/-- Explicit multi-chunk alternating witness: on any 100-byte input `c0 ++ c1` (`|c0| = 64`,
    `|c1| = 36`), both `cat_c.elf` and `cat_rs.elf` emit the exact interleaved trace
    `[read(0, 64)=64, write(1, c0)=64, read(0, 64)=36, write(1, c1)=36, read(0, 64)=0, exit(0)]`. -/
theorem cat_multiChunk_alternating_witness (c0 c1 : List (BitVec 8))
    (h0 : c0.length = 64) (h1 : c1.length = 36) :
    catExpectedSyscalls (c0 ++ c1) =
      [ .read 0#32 64 64#64, .write 1#32 (some c0) 64#64,
        .read 0#32 64 36#64, .write 1#32 (some c1) 36#64,
        .read 0#32 64 0#64,  .exit 0#64 ] := by
  cases c0 with
  | nil => simp at h0
  | cons a0 t0 =>
    cases c1 with
    | nil => simp at h1
    | cons a1 t1 =>
      have htake0 : ((a0 :: t0) ++ (a1 :: t1)).take 64 = a0 :: t0 := by
        rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
      have hdrop0 : ((a0 :: t0) ++ (a1 :: t1)).drop 64 = a1 :: t1 := by
        rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
          List.nil_append]
      have htake1 : (a1 :: t1).take 64 = a1 :: t1 := List.take_of_length_le (by omega)
      have hdrop1 : (a1 :: t1).drop 64 = [] := List.drop_eq_nil_of_le (by omega)
      rw [List.cons_append, catExpectedSyscalls_cons]
      have hre : a0 :: (t0 ++ a1 :: t1) = (a0 :: t0) ++ (a1 :: t1) := rfl
      rw [hre, htake0, hdrop0]
      simp only [catPostReadSyscalls, catExpectedSyscalls_cons, htake1, hdrop1, h0, h1,
        catExpectedSyscalls]
      rfl

end ProofLib.Testing.Effects

end
