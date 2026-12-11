/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.FrcCli.Generated.FrcCliAtoms
public import VerifiedLibraries.FrcCli.Proofs.CmdPure
public import VerifiedLibraries.FrcCli.Proofs.CmdBuf
public import VerifiedLibraries.FrcCli.Proofs.CmdArgs
public import VerifiedLibraries.FrcCli.Proofs.Iface
public import VerifiedLibraries.Mallocng.Proofs.Iface

/-!
# Command-Script Dispatcher Proof (`VerifiedLibraries.FrcCli.Proofs.CmdDispatch`)

Verifies `frc_cmd_dispatchAtom` (`Implementation/frc_cmd_helpers.c`, 82 instructions, 4224-byte
stack frame) against a reusable, caller-parameterized relational handler specification:

```c
int frc_cmd_dispatch(const unsigned char *in, size_t in_len, size_t max_out,
                     const struct frc_cmd_op *ops, size_t n_ops, void *ctx,
                     unsigned char **out, size_t *out_len);
```

- Parses the `[n_cmds : u32le]` header and runs `n_cmds` iterations of `frc_cmd_parse_next`,
  opcode table lookup (`findCmdOp`), arity bounds check (`min_args ≤ nargs ≤ max_args`),
  non-null handler check, and indirect `BLR` call `entry->handler(ctx, &cmd, &buf, max_out)`.
- On success (`w0 = 0#32` and zero trailing bytes): produces `FrcCodecSuccessPost` witnessing
  `CmdPure.parseCountedScript inBytes = some cmds` and `FrcDispatchTrace StepOk st0 [] cmds st' outBs`,
  together with `StateInv ctxPtr st'`.
- On rejection (`w0 = 1#32`): frees `buf.data` (if allocated), preserves `ptsToUninit outSlot 8`
  and `ptsToUninit outLenSlot 8`, returns `StateInv ctxPtr st'` for caller cleanup, and proves
  `FrcDispatchReject ops StepOk StepReject st0 inBytes`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open Specs.Codec.CmdCli
open VerifiedLibraries.Mallocng

/-! ## 1. Pure Opcode Table, Trace, & Rejection Model -/

/-- Pure row of `struct frc_cmd_op` (`op:u8, min_args:u8, max_args:u8, [5B pad], handler:fn*`). -/
public structure FrcCmdOpEntry where
  op : BitVec 8
  minArgs : BitVec 8
  maxArgs : BitVec 8
  handler : BitVec 64
  deriving DecidableEq

/-- Linear opcode lookup matching `for (size_t j = 0; j < n_ops; j++)`. -/
@[expose] public def findCmdOp : List FrcCmdOpEntry → BitVec 8 → Option FrcCmdOpEntry
  | [], _ => none
  | e :: rest, op => if e.op == op then some e else findCmdOp rest op

/-- Multi-step relational execution trace over a list of parsed commands. -/
public inductive FrcDispatchTrace {σ : Type}
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop) :
    σ → List (BitVec 8) → List Cmd → σ → List (BitVec 8) → Prop
  | nil (st : σ) (out : List (BitVec 8)) :
      FrcDispatchTrace StepOk st out [] st out
  | cons {st st1 st2 : σ} {out out1 out2 : List (BitVec 8)}
      {cmd : Cmd} {rest : List Cmd} :
      StepOk st cmd out st1 out1 →
      FrcDispatchTrace StepOk st1 out1 rest st2 out2 →
      FrcDispatchTrace StepOk st out (cmd :: rest) st2 out2

public theorem FrcDispatchTrace.snoc {σ : Type}
    {StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop}
    {st0 st1 st2 : σ} {out0 out1 out2 : List (BitVec 8)} {cmds : List Cmd} {cmd : Cmd}
    (hpref : FrcDispatchTrace StepOk st0 out0 cmds st1 out1)
    (hstep : StepOk st1 cmd out1 st2 out2) :
    FrcDispatchTrace StepOk st0 out0 (cmds ++ [cmd]) st2 out2 := by
  induction hpref with
  | nil st out => exact FrcDispatchTrace.cons hstep (FrcDispatchTrace.nil st2 out2)
  | cons h1 _ ih => exact FrcDispatchTrace.cons h1 (ih hstep)

/-- Single-command rejection condition against opcode table `ops` and handler rejection predicate
    `StepReject`: unknown opcode, arity outside `[minArgs, maxArgs]`, null handler, or handler
    rejection. -/
@[expose] public def FrcCmdRejectAt {σ : Type}
    (ops : List FrcCmdOpEntry)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (st : σ) (cmd : Cmd) (out : List (BitVec 8)) : Prop :=
  (findCmdOp ops cmd.op).elim True fun e =>
    cmd.args.length < e.minArgs.toNat ∨
    cmd.args.length > e.maxArgs.toNat ∨
    e.handler = 0#64 ∨
    StepReject st cmd out

/-- Whole-script rejection predicate for `frc_cmd_dispatch`:
    either `CmdPure.parseCountedScript inBytes = none` (short header, truncated command, or
    trailing bytes), or `CmdPure.parseCountedScript inBytes = some (pref ++ cmd :: suf)` where
    `pref` succeeds reaching `(st, out)` and `cmd` satisfies `FrcCmdRejectAt`. -/
@[expose] public def FrcDispatchReject {σ : Type}
    (ops : List FrcCmdOpEntry)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (st0 : σ) (inBytes : List (BitVec 8)) : Prop :=
  CmdPure.parseCountedScript inBytes = none ∨
  ∃ pref cmd suf st out,
    CmdPure.parseCountedScript inBytes = some (pref ++ cmd :: suf) ∧
    FrcDispatchTrace StepOk st0 [] pref st out ∧
    FrcCmdRejectAt ops StepReject st cmd out

private theorem parseCmdCount_add (k m : Nat) (bs : List (BitVec 8)) :
    CmdPure.parseCmdCount (k + m) bs =
      (do
        let (xs, mid) ← CmdPure.parseCmdCount k bs
        let (ys, rem) ← CmdPure.parseCmdCount m mid
        Pure.pure (xs ++ ys, rem)) := by
  induction k generalizing bs with
  | zero =>
    simp only [Nat.zero_add, CmdPure.parseCmdCount, bind, Option.bind, Pure.pure]
    cases CmdPure.parseCmdCount m bs with
    | none => rfl
    | some p => simp
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [CmdPure.parseCmdCount, bind, Option.bind, Pure.pure]
    cases CmdPure.parseCmdOne bs with
    | none => rfl
    | some p =>
      rcases p with ⟨c, rest⟩
      dsimp only []
      rw [ih rest]
      cases CmdPure.parseCmdCount k rest with
      | none => rfl
      | some p1 =>
        rcases p1 with ⟨xs, mid⟩
        dsimp only []
        cases h2 : CmdPure.parseCmdCount m mid with
        | none => simp [bind, Option.bind, Pure.pure, h2]
        | some p2 =>
          rcases p2 with ⟨ys, rem⟩
          simp [bind, Option.bind, Pure.pure, h2]

private theorem parseCmdCount_snoc {k : Nat} {bs mid mid' : List (BitVec 8)}
    {done : List Cmd} {cmd : Cmd}
    (hk : CmdPure.parseCmdCount k bs = some (done, mid))
    (h1 : CmdPure.parseCmdOne mid = some (cmd, mid')) :
    CmdPure.parseCmdCount (k + 1) bs = some (done ++ [cmd], mid') := by
  rw [parseCmdCount_add k 1 bs, hk]
  simp [CmdPure.parseCmdCount, h1]

private theorem parseCountedScript_none_of_short {inBytes : List (BitVec 8)}
    (hlt : inBytes.length < 4) :
    CmdPure.parseCountedScript inBytes = none := by
  cases inBytes with
  | nil => rfl
  | cons b0 t0 =>
    cases t0 with
    | nil => rfl
    | cons b1 t1 =>
      cases t1 with
      | nil => rfl
      | cons b2 t2 =>
        cases t2 with
        | nil => rfl
        | cons b3 t3 => simp at hlt; omega

private theorem parseCountedScript_of_count_nil {b0 b1 b2 b3 : BitVec 8}
    {rest : List (BitVec 8)} {cmds : List Cmd}
    (h : CmdPure.parseCmdCount (CmdPure.decodeU32le b0 b1 b2 b3).toNat rest = some (cmds, [])) :
    CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds := by
  simp [CmdPure.parseCountedScript, h]

private theorem parseCountedScript_none_of_trailing {b0 b1 b2 b3 : BitVec 8}
    {rest rem : List (BitVec 8)} {cmds : List Cmd}
    (h : CmdPure.parseCmdCount (CmdPure.decodeU32le b0 b1 b2 b3).toNat rest = some (cmds, rem))
    (hne : rem ≠ []) :
    CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = none := by
  simp only [CmdPure.parseCountedScript, h]
  cases rem with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl

private theorem parseCountedScript_none_of_step_none {b0 b1 b2 b3 : BitVec 8}
    {rest mid : List (BitVec 8)} {k : Nat} {done : List Cmd}
    (hlt : k < (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hk : CmdPure.parseCmdCount k rest = some (done, mid))
    (hnone : CmdPure.parseCmdOne mid = none) :
    CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = none := by
  let n := (CmdPure.decodeU32le b0 b1 b2 b3).toNat
  have hsplit : n = k + ((n - k - 1) + 1) := by omega
  have hcount : CmdPure.parseCmdCount n rest = none := by
    rw [hsplit, parseCmdCount_add k _ rest, hk]
    simp [CmdPure.parseCmdCount, hnone]
  simp [CmdPure.parseCountedScript, n, hcount]

private theorem dispatchReject_of_cmd_fail {σ : Type}
    {ops : List FrcCmdOpEntry}
    {StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop}
    {StepReject : σ → Cmd → List (BitVec 8) → Prop}
    {st0 st : σ} {b0 b1 b2 b3 : BitVec 8} {rest mid mid' out : List (BitVec 8)}
    {k : Nat} {done : List Cmd} {cmd : Cmd}
    (hlt : k < (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hk : CmdPure.parseCmdCount k rest = some (done, mid))
    (h1 : CmdPure.parseCmdOne mid = some (cmd, mid'))
    (htrace : FrcDispatchTrace StepOk st0 [] done st out)
    (hrej : FrcCmdRejectAt ops StepReject st cmd out) :
    FrcDispatchReject ops StepOk StepReject st0 (b0 :: b1 :: b2 :: b3 :: rest) := by
  cases hscr : CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) with
  | none => exact Or.inl hscr
  | some allCmds =>
    refine Or.inr ?_
    let n := (CmdPure.decodeU32le b0 b1 b2 b3).toNat
    have hsplit : n = (k + 1) + (n - k - 1) := by omega
    have hk1 : CmdPure.parseCmdCount (k + 1) rest = some (done ++ [cmd], mid') :=
      parseCmdCount_snoc hk h1
    have hscr' := hscr
    simp only [CmdPure.parseCountedScript] at hscr'
    have hcount_eq : CmdPure.parseCmdCount n rest = some (allCmds, []) := by
      cases hc : CmdPure.parseCmdCount n rest with
      | none => simp [n, hc] at hscr'
      | some p =>
        rcases p with ⟨cs, rem⟩
        cases rem with
        | nil =>
          simp only [n, hc, Option.some.injEq] at hscr'
          rw [hscr']
        | cons _ _ => simp [n, hc] at hscr'
    rw [hsplit, parseCmdCount_add (k + 1) (n - k - 1) rest, hk1] at hcount_eq
    simp only [bind, Option.bind, Pure.pure] at hcount_eq
    cases hsuf : CmdPure.parseCmdCount (n - k - 1) mid' with
    | none => simp [hsuf] at hcount_eq
    | some p =>
      rcases p with ⟨suf, rem⟩
      simp only [hsuf, Option.some.injEq, Prod.mk.injEq] at hcount_eq
      refine ⟨done, cmd, suf, st, out, ?_, htrace, hrej⟩
      rw [hscr, ← hcount_eq.1, List.append_assoc, List.singleton_append]

/-! ## 2. Spatial Ownership for `struct frc_cmd_op` Tables -/

/-- Persistent spatial ownership of one 16-byte `struct frc_cmd_op` row at `ptr` (`op`, `min_args`,
    `max_args` at `+0..+2`, and `handler` at `+8..+15`). Padding bytes `+3..+7` are never read
    by `frc_cmd_dispatch` and are omitted so any compiler padding works. -/
@[expose] public def FrcCmdOpEntryOwn (ptr : BitVec 64) (e : FrcCmdOpEntry) : SepProp :=
  ptsTo ptr .discarded [e.op, e.minArgs, e.maxArgs] ∗
  ptsToU64 (ptr + 8#64) .discarded e.handler

public instance instSepPersistentFrcCmdOpEntryOwn (ptr : BitVec 64) (e : FrcCmdOpEntry) :
    SepPersistent (FrcCmdOpEntryOwn ptr e) := by
  unfold FrcCmdOpEntryOwn
  infer_instance

/-- Persistent spatial ownership of a `struct frc_cmd_op[n_ops]` table at `opsPtr` (stride `16`). -/
@[expose] public def FrcCmdOpTableOwn (opsPtr : BitVec 64) : List FrcCmdOpEntry → SepProp
  | [] => emp
  | e :: rest => FrcCmdOpEntryOwn opsPtr e ∗ FrcCmdOpTableOwn (opsPtr + 16#64) rest

public instance instSepPersistentFrcCmdOpTableOwn (opsPtr : BitVec 64)
    (ops : List FrcCmdOpEntry) :
    SepPersistent (FrcCmdOpTableOwn opsPtr ops) := by
  induction ops generalizing opsPtr with
  | nil => unfold FrcCmdOpTableOwn; infer_instance
  | cons e rest ih =>
    unfold FrcCmdOpTableOwn
    have := ih (opsPtr + 16#64)
    infer_instance

private theorem frcCmdOpEntryOwn_bytes (ptr : BitVec 64) (e : FrcCmdOpEntry) :
    FrcCmdOpEntryOwn ptr e =
      (ptsTo ptr .discarded [e.op] ∗
       ptsTo (ptr + 1#64) .discarded [e.minArgs] ∗
       ptsTo (ptr + 2#64) .discarded [e.maxArgs] ∗
       ptsToU64 (ptr + 8#64) .discarded e.handler) := by
  unfold FrcCmdOpEntryOwn
  have h1 : ptsTo ptr .discarded [e.op, e.minArgs, e.maxArgs] =
      (ptsTo ptr .discarded [e.op] ∗ ptsTo (ptr + 1#64) .discarded [e.minArgs, e.maxArgs]) := by
    have := @ptsTo_append ptr .discarded [e.op] [e.minArgs, e.maxArgs] (by simp)
    simpa using this
  have h2 : ptsTo (ptr + 1#64) .discarded [e.minArgs, e.maxArgs] =
      (ptsTo (ptr + 1#64) .discarded [e.minArgs] ∗ ptsTo (ptr + 2#64) .discarded [e.maxArgs]) := by
    have := @ptsTo_append (ptr + 1#64) .discarded [e.minArgs] [e.maxArgs] (by simp)
    have haddr : (ptr + 1#64) + BitVec.ofNat 64 ([e.minArgs].length) = ptr + 2#64 := by bv_solve
    simpa [haddr] using this
  rw [h1, h2]
  sep_perm

/-! ## 3. Placement, Context, Stack Need, & AAPCS64 Contracts -/

/-- Placement obligations for `frc_cmd_dispatch` (symbol bindings and veneer-free `BL` sites).
    Every field defaults to `by decide`. -/
public structure FrcCmdDispatchPlacement (pl : LinkPlacement) : Prop where
  sym_dispatch : pl.symAddr "frc_cmd_dispatch" = pl.atomAddr frc_cmd_dispatchAtom.id := by decide
  sym_parse_next :
      pl.symAddr "frc_cmd_parse_next" = pl.atomAddr frc_cmd_parse_nextAtom.id := by decide
  ven_parse_next : pl.veneerAt frc_cmd_dispatchAtom.id 0x6c = none := by decide
  ven_free : pl.veneerAt frc_cmd_dispatchAtom.id 0x108 = none := by decide

/-- Persistent code context required by `frc_cmd_dispatch` (excluding `m.Ctx` and handler code). -/
@[expose] public def FrcCmdDispatchCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_cmd_dispatchAtom pl ∗
  CodeAtomLoaded frc_cmd_parse_nextAtom pl

public instance instSepPersistentFrcCmdDispatchCtx (pl : LinkPlacement) :
    SepPersistent (FrcCmdDispatchCtx pl) := by
  unfold FrcCmdDispatchCtx
  infer_instance

/-- Worst-case stack bytes required by `frc_cmd_dispatch` (`4224`-byte frame plus the maximum
    of `handlerStackNeed` and `m.freeStackNeed`). -/
@[expose] public def frcCmdDispatchStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (handlerStackNeed : Nat) : Nat :=
  4224 + Nat.max handlerStackNeed m.freeStackNeed

/-- AAPCS64 contract for one command handler callback:
    `int handler(void *ctx, const struct frc_cmd *cmd, struct frc_buf *out, size_t max_out)`.
    Parameterizes over abstract caller state `σ`, state invariant `StateInv`, relational step
    predicates `StepOk`/`StepReject`, and heap-budget invariant
    `BudgetInv st outBytes outCap remBytes phys slots`. -/
@[expose] public def frcCmdHandlerSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8)) (off : Nat)
    (ctxPtr : BitVec 64) (st : σ) (cmd : Cmd)
    (outBytes : List (BitVec 8)) (outCap maxOut phys slots : Nat) : AbiSpec where
  stackNeed := handlerStackNeed
  pre := fun rb =>
    let argPtrs := cmdArgPtrs inBase off cmd.args
    let remBytes := inBytes.length - off
    ⌜rb.x0 = ctxPtr ∧
      rb.x3 = BitVec.ofNat 64 maxOut ∧
      off ≤ inBytes.length ∧
      inBytes.length < 2 ^ 64 ∧
      inBase.toNat + inBytes.length ≤ 2 ^ 64 ∧
      (∃ rem, CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem)) ∧
      outBytes.length ≤ maxOut ∧
      maxOut < 2 ^ 63 ∧
      BudgetInv st outBytes outCap remBytes phys slots⌝ ∗
    StateInv ctxPtr st ∗
    FrcCmdOwn rb.x1 .full cmd.op argPtrs cmd.args ∗
    ptsTo inBase dq inBytes ∗
    FrcBufOwn m rb.x2 outBytes outCap ∗
    m.Heap phys slots
  post := fun rb rb' =>
    let argPtrs := cmdArgPtrs inBase off cmd.args
    let remBytes' := inBytes.length - (off + 2 + cmdArgsWireLen cmd.args)
    ∃ₛ (st' : σ) (outBytes' : List (BitVec 8)) (outCap' phys' slots' : Nat),
      StateInv ctxPtr st' ∗
      FrcCmdOwn rb.x1 .full cmd.op argPtrs cmd.args ∗
      ptsTo inBase dq inBytes ∗
      FrcBufOwn m rb.x2 outBytes' outCap' ∗
      m.Heap phys' slots' ∗
      ((⌜rb'.x0.truncate 32 = 0#32 ∧
          outBytes'.length ≤ maxOut ∧
          StepOk st cmd outBytes st' outBytes' ∧
          BudgetInv st' outBytes' outCap' remBytes' phys' slots'⌝) ∨ₛ
       (⌜rb'.x0.truncate 32 ≠ 0#32 ∧
          StepReject st cmd outBytes⌝))

#derive_abi_frames frcCmdHandlerSpec

/-- AAPCS64 contract for `frc_cmd_dispatch(in, in_len, max_out, ops, n_ops, ctx, out, out_len)`. -/
@[expose] public def frcCmdDispatchSpec
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ) (phys0 slots0 : Nat) : AbiSpec where
  stackNeed := frcCmdDispatchStackNeed m handlerStackNeed
  pre := fun rb =>
    ⌜rb.x0 = inBase ∧
      rb.x1 = BitVec.ofNat 64 inBytes.length ∧
      rb.x2 = BitVec.ofNat 64 maxOut ∧
      rb.x3 = opsPtr ∧
      rb.x4 = BitVec.ofNat 64 ops.length ∧
      rb.x5 = ctxPtr ∧
      inBytes.length < 2 ^ 64 ∧
      inBase.toNat + inBytes.length ≤ 2 ^ 64 ∧
      maxOut < 2 ^ 63 ∧
      ops.length < 2 ^ 64 ∧
      (4 ≤ inBytes.length → BudgetInv st0 [] 0 (inBytes.length - 4) phys0 slots0)⌝ ∗
    ptsTo inBase dq inBytes ∗
    FrcCmdOpTableOwn opsPtr ops ∗
    StateInv ctxPtr st0 ∗
    ptsToUninit rb.x6 8 ∗
    ptsToUninit rb.x7 8 ∗
    m.Heap phys0 slots0
  post := fun rb rb' =>
    ∃ₛ (st' : σ) (endPhys endSlots : Nat),
      ptsTo inBase dq inBytes ∗
      FrcCmdOpTableOwn opsPtr ops ∗
      StateInv ctxPtr st' ∗
      m.Heap endPhys endSlots ∗
      ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          FrcCodecSuccessPost m maxOut rb.x6 rb.x7
            (fun outBs =>
              ∃ cmds,
                CmdPure.parseCountedScript inBytes = some cmds ∧
                FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
        (⌜rb'.x0.truncate 32 = 1#32 ∧
            FrcDispatchReject ops StepOk StepReject st0 inBytes⌝ ∗
          ptsToUninit rb.x6 8 ∗
          ptsToUninit rb.x7 8))

#derive_abi_frames frcCmdDispatchSpec

/-! ## 4. Symbolic Execution Proof of `frc_cmd_dispatch` -/

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ r : MachineRegs, r = rb → Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

private theorem reaches_bupd_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left hupd h

private theorem ptsToU64_to_uninit_local (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have h := ptsTo_uninit_of_full addr (Arm64.leBytes64 v)
  simpa [ptsToU64, length_leBytes64] using h

private theorem bupd_sep_combine {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  Entails.trans (Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2))
    (bupd_bind (Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2)))

private theorem bupd_lift_right (L : SepProp) {P Q : SepProp} (h : P ⊢ |==> Q) :
    (L ∗ P) ⊢ |==> (L ∗ Q) :=
  Entails.trans (sepConj_mono_right L h) (bupd_frame_l L Q)

private theorem ptsToU32_eq_bytes4 (addr : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 : BitVec 8) :
    ptsTo addr dq [b0, b1, b2, b3] = ptsToU32 addr dq (CmdPure.decodeU32le b0 b1 b2 b3) := by
  have hle : Arm64.leBytes32 (CmdPure.decodeU32le b0 b1 b2 b3) = [b0, b1, b2, b3] := by
    have hnat := CmdPure.decodeU32le_toNat b0 b1 b2 b3
    have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
    unfold Arm64.leBytes32
    simp only [List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      apply BitVec.eq_of_toNat_eq <;>
      simp [hnat] <;>
      omega
  rw [ptsToU32, hle]

/-- Callee-saved registers not spilled by `frc_cmd_dispatch` (`x27` and low 64 bits of `v8..v15`). -/
private structure DispatchSavedUnchanged (rb0 rb : MachineRegs) : Prop where
  x27_eq : rb.x27 = rb0.x27
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem dispatchSavedUnchanged_of_cs {rb0 rb rb' : MachineRegs}
    (hu : DispatchSavedUnchanged rb0 rb) (hcs : CalleeSavedPreserved rb rb') :
    DispatchSavedUnchanged rb0 rb' :=
  ⟨hcs.x27_eq.trans hu.x27_eq,
   hcs.d8_eq.trans hu.d8_eq, hcs.d9_eq.trans hu.d9_eq,
   hcs.d10_eq.trans hu.d10_eq, hcs.d11_eq.trans hu.d11_eq,
   hcs.d12_eq.trans hu.d12_eq, hcs.d13_eq.trans hu.d13_eq,
   hcs.d14_eq.trans hu.d14_eq, hcs.d15_eq.trans hu.d15_eq⟩

private theorem DispatchSavedUnchanged.of_same {rb0 rb1 rb2 : MachineRegs}
    (h : DispatchSavedUnchanged rb0 rb1)
    (hx27 : rb2.x27 = rb1.x27 := by rfl)
    (hsimd : rb2.simd = rb1.simd := by rfl) :
    DispatchSavedUnchanged rb0 rb2 := by
  refine ⟨hx27.trans h.x27_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [hsimd, h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq]

private theorem ptsToU64_pair_to_uninit (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) ⊢ |==> ptsToUninit addr 16 := by
  have h := ptsTo_uninit_of_full addr (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2)
  simpa [List.length_append, length_leBytes64] using h

private theorem reaches_pure_after_1 {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ P) post) :
    Reaches onExit pc (A ∗ ⌜φ⌝ ∗ P) post := by
  have heq : (A ∗ ⌜φ⌝ ∗ P) = (⌜φ⌝ ∗ A ∗ P) := by sep_perm
  rw [heq]
  exact Reaches.pure_left h

private theorem reaches_pure_after_3 {φ : Prop} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → Reaches onExit pc (A ∗ B ∗ C ∗ P) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ P) post := by
  have heq : (A ∗ B ∗ C ∗ ⌜φ⌝ ∗ P) = (⌜φ⌝ ∗ A ∗ B ∗ C ∗ P) := by sep_perm
  rw [heq]
  exact Reaches.pure_left h

private theorem ptsToU64_pair_eq (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  have h := @ptsTo_append addr .full (Arm64.leBytes64 v1) (Arm64.leBytes64 v2) (by simp)
  simpa [ptsToU64, length_leBytes64] using h

/-- Callee-saved register spill frame at `[rb0.sp - 0x60, rb0.sp)` (matching the `stp`/`ldp`
    pairs and `str`/`ldr x28`). -/
private def DispatchSavedFrame (sp0 : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (sp0 - 0x60#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
  ptsToU64 ((sp0 - 0x60#64) + 0x10#64) .full rb0.x28 ∗
  ptsToUninit ((sp0 - 0x60#64) + 0x18#64) 8 ∗
  ptsTo ((sp0 - 0x60#64) + 0x20#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
  ptsTo ((sp0 - 0x60#64) + 0x30#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
  ptsTo ((sp0 - 0x60#64) + 0x40#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
  ptsTo ((sp0 - 0x60#64) + 0x50#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)

private theorem split_96_uninit (fp : BitVec 64) :
    ptsToUninit fp 96 =
      (ptsToUninit fp 16 ∗
       ptsToUninit (fp + 0x10#64) 8 ∗
       ptsToUninit (fp + 0x18#64) 8 ∗
       ptsToUninit (fp + 0x20#64) 16 ∗
       ptsToUninit (fp + 0x30#64) 16 ∗
       ptsToUninit (fp + 0x40#64) 16 ∗
       ptsToUninit (fp + 0x50#64) 16) := by
  have h0 : ptsToUninit fp 96 = (ptsToUninit fp 16 ∗ ptsToUninit (fp + 0x10#64) 80) :=
    ptsToUninit_add (addr := fp) (m := 16) (n := 80) (by decide)
  have h1 : ptsToUninit (fp + 0x10#64) 80 =
      (ptsToUninit (fp + 0x10#64) 8 ∗ ptsToUninit (fp + 0x18#64) 72) := by
    have h := ptsToUninit_add (addr := fp + 0x10#64) (m := 8) (n := 72) (by decide)
    have ha : (fp + 0x10#64) + 8#64 = fp + 0x18#64 := by bv_solve
    simpa [ha] using h
  have h2 : ptsToUninit (fp + 0x18#64) 72 =
      (ptsToUninit (fp + 0x18#64) 8 ∗ ptsToUninit (fp + 0x20#64) 64) := by
    have h := ptsToUninit_add (addr := fp + 0x18#64) (m := 8) (n := 64) (by decide)
    have ha : (fp + 0x18#64) + 8#64 = fp + 0x20#64 := by bv_solve
    simpa [ha] using h
  have h3 : ptsToUninit (fp + 0x20#64) 64 =
      (ptsToUninit (fp + 0x20#64) 16 ∗ ptsToUninit (fp + 0x30#64) 48) := by
    have h := ptsToUninit_add (addr := fp + 0x20#64) (m := 16) (n := 48) (by decide)
    have ha : (fp + 0x20#64) + 16#64 = fp + 0x30#64 := by bv_solve
    simpa [ha] using h
  have h4 : ptsToUninit (fp + 0x30#64) 48 =
      (ptsToUninit (fp + 0x30#64) 16 ∗ ptsToUninit (fp + 0x40#64) 32) := by
    have h := ptsToUninit_add (addr := fp + 0x30#64) (m := 16) (n := 32) (by decide)
    have ha : (fp + 0x30#64) + 16#64 = fp + 0x40#64 := by bv_solve
    simpa [ha] using h
  have h5 : ptsToUninit (fp + 0x40#64) 32 =
      (ptsToUninit (fp + 0x40#64) 16 ∗ ptsToUninit (fp + 0x50#64) 16) := by
    have h := ptsToUninit_add (addr := fp + 0x40#64) (m := 16) (n := 16) (by decide)
    have ha : (fp + 0x40#64) + 16#64 = fp + 0x50#64 := by bv_solve
    simpa [ha] using h
  rw [h0, h1, h2, h3, h4, h5]

private theorem dispatchSavedFrame_to_uninit (sp0 : BitVec 64) (rb0 : MachineRegs) :
    DispatchSavedFrame sp0 rb0 ⊢ |==> ptsToUninit (sp0 - 0x60#64) 96 := by
  unfold DispatchSavedFrame
  let fp := sp0 - 0x60#64
  have hcomb :
      (ptsTo fp .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsToU64 (fp + 0x10#64) .full rb0.x28 ∗
       ptsToUninit (fp + 0x18#64) 8 ∗
       ptsTo (fp + 0x20#64) .full (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
       ptsTo (fp + 0x30#64) .full (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
       ptsTo (fp + 0x40#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
       ptsTo (fp + 0x50#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)) ⊢ |==>
      (ptsToUninit fp 16 ∗
       ptsToUninit (fp + 0x10#64) 8 ∗
       ptsToUninit (fp + 0x18#64) 8 ∗
       ptsToUninit (fp + 0x20#64) 16 ∗
       ptsToUninit (fp + 0x30#64) 16 ∗
       ptsToUninit (fp + 0x40#64) 16 ∗
       ptsToUninit (fp + 0x50#64) 16) := by
    refine bupd_sep_combine (ptsToU64_pair_to_uninit _ _ _) ?_
    refine bupd_sep_combine (ptsToU64_to_uninit_local _ _) ?_
    refine bupd_lift_right _ ?_
    refine bupd_sep_combine (ptsToU64_pair_to_uninit _ _ _) ?_
    refine bupd_sep_combine (ptsToU64_pair_to_uninit _ _ _) ?_
    refine bupd_sep_combine (ptsToU64_pair_to_uninit _ _ _) ?_
    exact ptsToU64_pair_to_uninit _ _ _
  refine Entails.trans hcomb (bupd_mono ?_)
  rw [split_96_uninit fp]
  exact Entails.rfl

private theorem local_slots_to_uninit_4128 (sp0 : BitVec 64) :
    (ptsToUninit (sp0 - 0x1080#64) 4088 ∗
     ptsToUninit ((sp0 - 0x60#64) - 0x28#64) 24 ∗
     ptsToUninit ((sp0 - 0x60#64) - 0x10#64) 16) =
    ptsToUninit (sp0 - 0x1080#64) 4128 := by
  have h1 : ptsToUninit (sp0 - 0x1080#64) 4128 =
      (ptsToUninit (sp0 - 0x1080#64) 4088 ∗
       ptsToUninit ((sp0 - 0x1080#64) + BitVec.ofNat 64 4088) 40) :=
    ptsToUninit_add (addr := sp0 - 0x1080#64) (m := 4088) (n := 40) (by decide)
  have h2 : ptsToUninit ((sp0 - 0x60#64) - 0x28#64) 40 =
      (ptsToUninit ((sp0 - 0x60#64) - 0x28#64) 24 ∗
       ptsToUninit (((sp0 - 0x60#64) - 0x28#64) + BitVec.ofNat 64 24) 16) :=
    ptsToUninit_add (addr := (sp0 - 0x60#64) - 0x28#64) (m := 24) (n := 16) (by decide)
  have ha1 : (sp0 - 0x1080#64) + BitVec.ofNat 64 4088 = (sp0 - 0x60#64) - 0x28#64 := by bv_solve
  have ha2 : ((sp0 - 0x60#64) - 0x28#64) + BitVec.ofNat 64 24 = (sp0 - 0x60#64) - 0x10#64 := by
    bv_solve
  rw [ha1] at h1
  rw [ha2] at h2
  rw [h1, h2]

private theorem buf_slots_to_uninit_24 (bPtr v0 v1 v2 : BitVec 64) :
    (ptsToU64 bPtr .full v0 ∗
     ptsToU64 (bPtr + 8#64) .full v1 ∗
     ptsToU64 (bPtr + 16#64) .full v2) ⊢ |==> ptsToUninit bPtr 24 := by
  have h1 := bupd_sep_combine (ptsToU64_to_uninit_local bPtr v0)
    (bupd_sep_combine (ptsToU64_to_uninit_local (bPtr + 8#64) v1)
      (ptsToU64_to_uninit_local (bPtr + 16#64) v2))
  refine Entails.trans h1 (bupd_mono ?_)
  have hs1 : ptsToUninit bPtr 24 = (ptsToUninit bPtr 8 ∗ ptsToUninit (bPtr + 8#64) 16) :=
    ptsToUninit_add (addr := bPtr) (m := 8) (n := 16) (by decide)
  have hs2 : ptsToUninit (bPtr + 8#64) 16 =
      (ptsToUninit (bPtr + 8#64) 8 ∗ ptsToUninit ((bPtr + 8#64) + 8#64) 8) :=
    ptsToUninit_add (addr := bPtr + 8#64) (m := 8) (n := 8) (by decide)
  have ha : (bPtr + 8#64) + 8#64 = bPtr + 16#64 := by bv_solve
  rw [ha] at hs2
  rw [hs1, hs2]
  exact Entails.rfl

/-- Shared epilogue at `+0x110 .. +0x130`: restores `sp`, callee-saved registers, `x29`, `x30`,
    rejoins `StackBelow rb0.sp (4224 + subCap)`, and returns to `rb0.x30`. -/
private theorem dispatch_epilogue_at_0x110
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx_disp : ctx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl)
    (subCap : Nat) (rb0 rb : MachineRegs)
    (postRes : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 0x1080#64)
    (hu : DispatchSavedUnchanged rb0 rb)
    (hpost : R ⊢ postRes rb.x0) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x110#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x1080#64) subCap ∗
        ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗
        DispatchSavedFrame rb0.sp rb0 ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + subCap) ∗ postRes rb'.x0) := by
  unfold DispatchSavedFrame
  have hfp_eq : rb.sp + 0x1020#64 = rb0.sp - 0x60#64 := by rw [hsp_cur]; bv_solve
  have hsp_fp_al : (rb0.sp - 0x60#64).toNat % 16 = 0 := by bv_solve
  have hsp_back : (rb0.sp - 0x60#64) + 0x60#64 = rb0.sp := by bv_solve
  sym_steps to 0x118
  rw [hfp_eq]
  sym_steps to 0x130
  have hframe :
      (ptsTo (rb0.sp - 0x60#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
       ptsToU64 ((rb0.sp - 0x60#64) + 0x10#64) .full rb0.x28 ∗
       ptsToUninit ((rb0.sp - 0x60#64) + 0x18#64) 8 ∗
       ptsTo ((rb0.sp - 0x60#64) + 0x20#64) .full
         (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
       ptsTo ((rb0.sp - 0x60#64) + 0x30#64) .full
         (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
       ptsTo ((rb0.sp - 0x60#64) + 0x40#64) .full
         (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
       ptsTo ((rb0.sp - 0x60#64) + 0x50#64) .full
         (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)) ⊢ |==>
      ptsToUninit (rb0.sp - 0x60#64) 96 :=
    dispatchSavedFrame_to_uninit rb0.sp rb0
  sym_bupd hframe
  have h4224 : (ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗ ptsToUninit (rb0.sp - 0x60#64) 96) =
      ptsToUninit (rb0.sp - 0x1080#64) 4224 := by
    have hs : ptsToUninit (rb0.sp - 0x1080#64) 4224 =
        (ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗
         ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 4128) 96) :=
      ptsToUninit_add (addr := rb0.sp - 0x1080#64) (m := 4128) (n := 96) (by decide)
    have ha : (rb0.sp - 0x1080#64) + BitVec.ofNat 64 4128 = rb0.sp - 0x60#64 := by bv_solve
    rw [ha] at hs
    exact hs.symm
  have hstk : (StackBelow (rb0.sp - 0x1080#64) subCap ∗ ptsToUninit (rb0.sp - 0x1080#64) 4224) =
      StackBelow rb0.sp (4224 + subCap) := by
    have hjoin := stackBelow_free_uninit (sp := rb0.sp) (rem := subCap) (frame := 4224) hsp_bnd
    simpa [Nat.add_comm] using hjoin
  refine Reaches.mono_pre (by sep_rw [h4224, hstk]; exact Entails.rfl) ?_
  have hcs : CalleeSavedPreserved rb0
      { rb with
        x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22
        x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26
        x28 := rb0.x28, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hu.x27_eq, rfl, rfl, rfl,
     hu.d8_eq, hu.d9_eq, hu.d10_eq, hu.d11_eq, hu.d12_eq, hu.d13_eq, hu.d14_eq, hu.d15_eq⟩
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  exact Entails.trans (sepConj_elim_right _ _) hpost

/-- Shared free-and-reject path at `+0x108 .. +0x130`: frees `buf.data` (`rb.x0 = dataPtr`), sets
    `w0 = 1#32`, and returns via `dispatch_epilogue_at_0x110`. -/
private theorem dispatch_free_at_0x108
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    {ctx : SepProp} [SepPersistent ctx]
    (hctx_disp : ctx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl)
    (hctx_m : ctx ⊢ m.Ctx)
    (hven_free : pl.veneerAt frc_cmd_dispatchAtom.id 0x108 = none)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 st : σ)
    (dataPtr : BitVec 64) (outBytes : List (BitVec 8)) (outCap phys slots : Nat)
    (subCap : Nat) (hsub_free : m.freeStackNeed ≤ subCap)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 0x1080#64)
    (hu : DispatchSavedUnchanged rb0 rb)
    (hx0 : rb.x0 = dataPtr)
    (hle_cap : outBytes.length ≤ outCap)
    (hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x1080#64) subCap ∗
        ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗
        DispatchSavedFrame rb0.sp rb0 ∗
        ptsTo inBase dq inBytes ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗
        ptsToUninit rb0.x6 8 ∗
        ptsToUninit rb0.x7 8 ∗
        FrcBufBacking m dataPtr outBytes outCap ∗
        m.Heap phys slots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + subCap) ∗
          (∃ₛ (st' : σ) (endPhys endSlots : Nat),
            ptsTo inBase dq inBytes ∗
            FrcCmdOpTableOwn opsPtr ops ∗
            StateInv ctxPtr st' ∗
            m.Heap endPhys endSlots ∗
            ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                  (fun outBs =>
                    ∃ cmds,
                      CmdPure.parseCountedScript inBytes = some cmds ∧
                      FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
              (⌜rb'.x0.truncate 32 = 1#32 ∧
                  FrcDispatchReject ops StepOk StepReject st0 inBytes⌝ ∗
                ptsToUninit rb0.x6 8 ∗
                ptsToUninit rb0.x7 8)))) := by
  subst dataPtr
  sym_bupd (frcBufBacking_to_free_pre m hle_cap)
  have hctx_disp2 : (ctx ∗ FrcCmdOpTableOwn opsPtr ops) ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hctx_disp
  have hctx_m2 : (ctx ∗ FrcCmdOpTableOwn opsPtr ops) ⊢ m.Ctx :=
    Entails.trans (sepConj_elim_left _ _) hctx_m
  have hfree := m.free_ok_in_ctx hctx_m2 (Mallocng.Pure.freePhysRefund outCap) phys slots
  have hsp1_al : (rb0.sp - 0x1080#64).toNat % 16 = 0 := by bv_solve
  sym_call hfree
  sym_steps to 0x110
  have hu1 := dispatchSavedUnchanged_of_cs hu hcs
  refine with_cur_regs fun rb_e hrb_e => ?_
  have hsp_e : rb_e.sp = rb0.sp - 0x1080#64 := by rw [hrb_e]; exact hsp_cur
  have hu_e : DispatchSavedUnchanged rb0 rb_e := by
    rw [hrb_e]
    exact ⟨hu.x27_eq, hu1.d8_eq, hu1.d9_eq, hu1.d10_eq, hu1.d11_eq,
      hu1.d12_eq, hu1.d13_eq, hu1.d14_eq, hu1.d15_eq⟩
  let postRes : BitVec 64 → SepProp := fun x0 =>
    ∃ₛ (st' : σ) (endPhys endSlots : Nat),
      ptsTo inBase dq inBytes ∗
      FrcCmdOpTableOwn opsPtr ops ∗
      StateInv ctxPtr st' ∗
      m.Heap endPhys endSlots ∗
      ((⌜x0.truncate 32 = 0#32⌝ ∗
          FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
            (fun outBs =>
              ∃ cmds,
                CmdPure.parseCountedScript inBytes = some cmds ∧
                FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
        (⌜x0.truncate 32 = 1#32 ∧
            FrcDispatchReject ops StepOk StepReject st0 inBytes⌝ ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8))
  refine Reaches.mono_pre ?_
    (dispatch_epilogue_at_0x110 (R := ptsTo inBase dq inBytes ∗ FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗ m.Heap (phys + Mallocng.Pure.freePhysRefund outCap) slots ∗
        ptsToUninit rb0.x6 8 ∗ ptsToUninit rb0.x7 8)
      hctx_disp subCap rb0 rb_e postRes hsp0 hsp_bnd hsp_e hu_e ?_)
  · rw [hsp_cur]; sep_perm
  · dsimp only [postRes]
    refine Entails.trans ?_ (sepExists_intro _ st)
    refine Entails.trans ?_ (sepExists_intro _ (phys + Mallocng.Pure.freePhysRefund outCap))
    refine Entails.trans ?_ (sepExists_intro _ slots)
    have hret1 : rb_e.x0.truncate 32 = 1#32 := by rw [hrb_e]; dsimp only []; decide
    sep_frame
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    exact pure_sepConj_intro_left ⟨hret1, hrej⟩ (by sep_frame)

/-- Shared failure entry at `+0x104`: loads `buf.data` into `x0`, reclaims the 24-byte `buf`
    stack slot into `ptsToUninit (rb0.sp - 0x1080#64) 4128`, and calls `dispatch_free_at_0x108`. -/
private theorem dispatch_fail_at_0x104
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    {ctx : SepProp} [SepPersistent ctx]
    (hctx_disp : ctx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl)
    (hctx_m : ctx ⊢ m.Ctx)
    (hven_free : pl.veneerAt frc_cmd_dispatchAtom.id 0x108 = none)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 st : σ)
    (outBytes : List (BitVec 8)) (outCap phys slots : Nat)
    (subCap : Nat) (hsub_free : m.freeStackNeed ≤ subCap)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 0x1080#64)
    (hx29_cur : rb.x29 = rb0.sp - 0x60#64)
    (hu : DispatchSavedUnchanged rb0 rb)
    (hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x104#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x1080#64) subCap ∗
        ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
        FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
        ptsToUninit ((rb0.sp - 0x60#64) - 0x10#64) 16 ∗
        DispatchSavedFrame rb0.sp rb0 ∗
        ptsTo inBase dq inBytes ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗
        ptsToUninit rb0.x6 8 ∗
        ptsToUninit rb0.x7 8 ∗
        m.Heap phys slots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + subCap) ∗
          (∃ₛ (st' : σ) (endPhys endSlots : Nat),
            ptsTo inBase dq inBytes ∗
            FrcCmdOpTableOwn opsPtr ops ∗
            StateInv ctxPtr st' ∗
            m.Heap endPhys endSlots ∗
            ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                  (fun outBs =>
                    ∃ cmds,
                      CmdPure.parseCountedScript inBytes = some cmds ∧
                      FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
              (⌜rb'.x0.truncate 32 = 1#32 ∧
                  FrcDispatchReject ops StepOk StepReject st0 inBytes⌝ ∗
                ptsToUninit rb0.x6 8 ∗
                ptsToUninit rb0.x7 8)))) := by
  refine Reaches.mono_pre (by
    sep_apply (frcBufOwn_elim m)
    rw [sepExists_sepConj_left]
    exact Entails.rfl) ?_
  refine Reaches.exists_left fun dataPtr => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, _, hle_cap, _⟩ => ?_
  sym_steps to 0x108
  sym_bupd (buf_slots_to_uninit_24 ((rb0.sp - 0x60#64) - 0x28#64) dataPtr
    (BitVec.ofNat 64 outBytes.length) (BitVec.ofNat 64 outCap))
  rw [← sepConj_assoc]
  refine with_cur_regs fun rb_f hrb_f => ?_
  refine Reaches.mono_pre ?_
    (dispatch_free_at_0x108 m StateInv StepOk StepReject hctx_disp hctx_m hven_free
      dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st dataPtr outBytes outCap phys slots
      subCap hsub_free rb0 rb_f hsp0 hsp_bnd (by rw [hrb_f]; exact hsp_cur)
      (by rw [hrb_f]; exact hu.of_same) (by rw [hrb_f]) hle_cap hrej)
  sep_rw [local_slots_to_uninit_4128 rb0.sp]
  sep_perm

/-- Post-loop join point at `+0xf4`: checks `x9 == 0` (no trailing bytes) to either store
    `(*out, *out_len)` and return `0`, or free `buf.data` and return `1`. -/
private theorem dispatch_postloop_at_0xf4
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    {ctx : SepProp} [SepPersistent ctx]
    (hctx_disp : ctx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl)
    (hctx_m : ctx ⊢ m.Ctx)
    (hven_free : pl.veneerAt frc_cmd_dispatchAtom.id 0x108 = none)
    (dq : Dfrac) (inBase : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 st : σ)
    (off : Nat) (doneCmds : List Cmd) (outBytes : List (BitVec 8)) (outCap phys slots : Nat)
    (subCap : Nat) (hsub_free : m.freeStackNeed ≤ subCap)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hsp_cur : rb.sp = rb0.sp - 0x1080#64)
    (hx29_cur : rb.x29 = rb0.sp - 0x60#64)
    (hx6_cur : rb.x6 = rb0.x6)
    (hx7_cur : rb.x7 = rb0.x7)
    (hx9_cur : rb.x9 = BitVec.ofNat 64 ((b0 :: b1 :: b2 :: b3 :: rest).length - off))
    (hu : DispatchSavedUnchanged rb0 rb)
    (hin_lt : (b0 :: b1 :: b2 :: b3 :: rest).length < 2 ^ 64)
    (hoff_le : off ≤ (b0 :: b1 :: b2 :: b3 :: rest).length)
    (hmax63 : maxOut < 2 ^ 63)
    (hout_le : outBytes.length ≤ maxOut)
    (hcount : CmdPure.parseCmdCount (CmdPure.decodeU32le b0 b1 b2 b3).toNat rest =
      some (doneCmds, (b0 :: b1 :: b2 :: b3 :: rest).drop off))
    (htrace : FrcDispatchTrace StepOk st0 [] doneCmds st outBytes) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0xf4#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x1080#64) subCap ∗
        ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
        FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
        FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
          (b0 :: b1 :: b2 :: b3 :: rest).length off ∗
        DispatchSavedFrame rb0.sp rb0 ∗
        ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗
        ptsToUninit rb0.x6 8 ∗
        ptsToUninit rb0.x7 8 ∗
        m.Heap phys slots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + subCap) ∗
          (∃ₛ (st' : σ) (endPhys endSlots : Nat),
            ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
            FrcCmdOpTableOwn opsPtr ops ∗
            StateInv ctxPtr st' ∗
            m.Heap endPhys endSlots ∗
            ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                  (fun outBs =>
                    ∃ cmds,
                      CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                      FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
              (⌜rb'.x0.truncate 32 = 1#32 ∧
                  FrcDispatchReject ops StepOk StepReject st0
                    (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                ptsToUninit rb0.x6 8 ∗
                ptsToUninit rb0.x7 8)))) := by
  let inBytes := b0 :: b1 :: b2 :: b3 :: rest
  sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64) inBase inBytes.length off)
  refine Reaches.mono_pre (by
    sep_apply (frcBufOwn_elim m)
    rw [sepExists_sepConj_left]
    exact Entails.rfl) ?_
  refine Reaches.exists_left fun dataPtr => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, _, hle_cap, _⟩ => ?_
  sym_steps to 0xf8
  sym_branch hbr
  · -- Taken: `x9 == 0#64`, i.e., zero trailing bytes (`off = inBytes.length`) -> `+0x134`
    have hrem0 : inBytes.length - off = 0 := by
      have hbv : BitVec.ofNat 64 (inBytes.length - off) = 0#64 := by
        simpa [hx9_cur, inBytes] using beq_iff_eq.mp hbr
      have := congrArg BitVec.toNat hbv
      simp only [BitVec.toNat_ofNat] at this
      have hlt : inBytes.length - off < 2 ^ 64 := by dsimp only [inBytes]; omega
      rw [Nat.mod_eq_of_lt hlt] at this
      exact this
    have hdrop_nil : inBytes.drop off = [] :=
      List.drop_eq_nil_iff.mpr (by dsimp only [inBytes] at hrem0 ⊢; omega)
    have hscr : CmdPure.parseCountedScript inBytes = some doneCmds := by
      apply parseCountedScript_of_count_nil
      simpa [inBytes, hdrop_nil] using hcount
    sym_steps to 0x144
    sym_step
    sym_bupd (buf_slots_to_uninit_24 ((rb0.sp - 0x60#64) - 0x28#64) dataPtr
      (BitVec.ofNat 64 outBytes.length) (BitVec.ofNat 64 outCap))
    rw [← sepConj_assoc]
    refine with_cur_regs fun rb_e hrb_e => ?_
    let postRes : BitVec 64 → SepProp := fun x0 =>
      ∃ₛ (st' : σ) (endPhys endSlots : Nat),
        ptsTo inBase dq inBytes ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st' ∗
        m.Heap endPhys endSlots ∗
        ((⌜x0.truncate 32 = 0#32⌝ ∗
            FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
              (fun outBs =>
                ∃ cmds,
                  CmdPure.parseCountedScript inBytes = some cmds ∧
                  FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
          (⌜x0.truncate 32 = 1#32 ∧
              FrcDispatchReject ops StepOk StepReject st0 inBytes⌝ ∗
            ptsToUninit rb0.x6 8 ∗
            ptsToUninit rb0.x7 8))
    refine Reaches.mono_pre ?_
      (dispatch_epilogue_at_0x110
        (R := ptsTo inBase dq inBytes ∗ FrcCmdOpTableOwn opsPtr ops ∗ StateInv ctxPtr st ∗
          m.Heap phys slots ∗ ptsToU64 rb0.x6 .full dataPtr ∗
          ptsToU64 rb0.x7 .full (BitVec.ofNat 64 outBytes.length) ∗
          FrcBufBacking m dataPtr outBytes outCap)
        hctx_disp subCap rb0 rb_e postRes hsp0 hsp_bnd
        (by rw [hrb_e]; exact hsp_cur) (by rw [hrb_e]; exact hu.of_same) ?_)
    · sep_rw [local_slots_to_uninit_4128 rb0.sp]
      sep_perm
    · dsimp only [postRes]
      refine Entails.trans ?_ (sepExists_intro _ st)
      refine Entails.trans ?_ (sepExists_intro _ phys)
      refine Entails.trans ?_ (sepExists_intro _ slots)
      have hacc : ∃ cmds, CmdPure.parseCountedScript inBytes = some cmds ∧
          FrcDispatchTrace StepOk st0 [] cmds st outBytes :=
        ⟨doneCmds, hscr, htrace⟩
      have hsuc := frcBufBacking_to_successPost m
        (dataPtr := dataPtr) (outSlot := rb0.x6) (outLenSlot := rb0.x7)
        (acceptPred := fun outBs =>
          ∃ cmds, CmdPure.parseCountedScript inBytes = some cmds ∧
            FrcDispatchTrace StepOk st0 [] cmds st outBs)
        hle_cap hout_le hmax63 hacc
      have hret0 : rb_e.x0.truncate 32 = 0#32 := by rw [hrb_e]; dsimp only []; decide
      sep_frame
      refine Entails.trans ?_ (sepOr_intro_left _ _)
      refine pure_sepConj_intro_left hret0 ?_
      exact Entails.trans (by sep_perm) hsuc
  · -- Fallthrough: `x9 ≠ 0#64`, i.e., trailing bytes (`off < inBytes.length`) -> `+0xfc`
    have hrem_ne : inBytes.length - off ≠ 0 := by
      intro h0
      have hbv : (BitVec.ofNat 64 (inBytes.length - off) == 0#64) = true := by simp [h0]
      rw [hx9_cur] at hbr
      exact Bool.false_ne_true (hbr.symm.trans hbv)
    have hdrop_ne : inBytes.drop off ≠ [] := by
      intro hnil
      have := List.drop_eq_nil_iff.mp hnil
      dsimp only [inBytes] at this hrem_ne
      omega
    have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
      Or.inl (parseCountedScript_none_of_trailing hcount hdrop_ne)
    sym_steps to 0x100
    sym_step
    sym_bupd (buf_slots_to_uninit_24 ((rb0.sp - 0x60#64) - 0x28#64) dataPtr
      (BitVec.ofNat 64 outBytes.length) (BitVec.ofNat 64 outCap))
    rw [← sepConj_assoc]
    refine with_cur_regs fun rb_f hrb_f => ?_
    refine Reaches.mono_pre ?_
      (dispatch_free_at_0x108 m StateInv StepOk StepReject hctx_disp hctx_m hven_free
        dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st dataPtr outBytes outCap phys slots
        subCap hsub_free rb0 rb_f hsp0 hsp_bnd (by rw [hrb_f]; exact hsp_cur)
        (by rw [hrb_f]; exact hu.of_same) (by rw [hrb_f]) hle_cap hrej)
    sep_rw [local_slots_to_uninit_4128 rb0.sp]
    sep_perm

/-- Linear op-table scan loop at `+0x84 .. +0x9c`.
    Either finds the first entry `e` with `e.op = targetOp` and reaches `+0xa0` with `rb.x8 = ptr`
    and `FrcCmdOpEntryOwn ptr e`, or exhausts the table and reaches `+0x104` with
    `findCmdOp remOps targetOp = none`. -/
private theorem dispatch_opscan_loop_at_0x84
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx R : SepProp} [SepPersistent ctx]
    (hctx_disp : ctx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl)
    (post : BitVec 64 → SepProp)
    (targetOp : BitVec 8) :
    ∀ (remOps : List FrcCmdOpEntry) (curPtr : BitVec 64) (rb : MachineRegs),
      remOps ≠ [] →
      remOps.length < 2 ^ 64 →
      rb.x8 = curPtr →
      rb.x9 = targetOp.zeroExtend 64 →
      rb.x10 = BitVec.ofNat 64 remOps.length →
      (∀ (e : FrcCmdOpEntry) (ePtr : BitVec 64) (rb_hit : MachineRegs),
        findCmdOp remOps targetOp = some e →
        CalleeSavedPreserved rb rb_hit →
        rb_hit.x8 = ePtr →
        Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0xa0#64)
          (ctx ∗ regsOwn rb_hit ∗ FrcCmdOpEntryOwn ePtr e ∗ R) post) →
      (∀ (rb_miss : MachineRegs),
        findCmdOp remOps targetOp = none →
        CalleeSavedPreserved rb rb_miss →
        Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x104#64)
          (ctx ∗ regsOwn rb_miss ∗ R) post) →
      Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x84#64)
        (ctx ∗ regsOwn rb ∗ FrcCmdOpTableOwn curPtr remOps ∗ R) post := by
  intro remOps
  induction remOps with
  | nil => intro _ _ hne; exact absurd rfl hne
  | cons e tail ih =>
    intro curPtr rb _ hlen hx8 hx9 hx10 hhit hmiss
    dsimp only [FrcCmdOpTableOwn]
    have hsplit_e : FrcCmdOpEntryOwn curPtr e ⊢
        (FrcCmdOpEntryOwn curPtr e ∗ FrcCmdOpEntryOwn curPtr e) :=
      Entails.of_eq (pers_dup _)
    refine Reaches.mono_pre (by sep_apply hsplit_e; exact Entails.rfl) ?_
    refine Reaches.mono_pre (by sep_rw [frcCmdOpEntryOwn_bytes curPtr e]; exact Entails.rfl) ?_
    sym_steps to 0x8c
    sym_branch hbr
    · -- Taken (`b.eq 0xa0`): `w9 == w11` iff `e.op == targetOp`
      have heq : e.op = targetOp := by
        have hbv : (targetOp.zeroExtend 32 == e.op.zeroExtend 32) = true := by
          simpa [hx9] using hbr
        have h32 := beq_iff_eq.mp hbv
        bv_solve
      have hfind : findCmdOp (e :: tail) targetOp = some e := by
        simp [findCmdOp, heq]
      refine with_cur_regs fun rb_cur hrb_cur => ?_
      refine Reaches.mono_pre ?_
        (hhit e curPtr rb_cur hfind (by rw [hrb_cur]; constructor <;> rfl)
          (by rw [hrb_cur]; exact hx8))
      sep_frame
    · -- Fallthrough: `e.op ≠ targetOp`
      have hne : (e.op == targetOp) = false := by
        cases hb : (e.op == targetOp) with
        | false => rfl
        | true =>
          have heq : e.op = targetOp := beq_iff_eq.mp hb
          have htrue : (targetOp.zeroExtend 32 == e.op.zeroExtend 32) = true := by simp [heq]
          have hfalse : (targetOp.zeroExtend 32 == e.op.zeroExtend 32) = false := by
            simpa [hx9] using hbr
          exact absurd (hfalse.symm.trans htrue) Bool.false_ne_true
      have hfind_step : findCmdOp (e :: tail) targetOp = findCmdOp tail targetOp := by
        simp [findCmdOp, hne]
      sym_steps to 0x98
      sym_branch hbr_loop
      · -- Taken (`b.ne 0x84`): `tail.length ≠ 0`
        have htail_ne : tail ≠ [] := by
          intro hnil
          subst hnil
          simp [hx10] at hbr_loop
        have hx10' : BitVec.ofNat 64 (e :: tail).length - 1#64 = BitVec.ofNat 64 tail.length := by
          simp only [List.length_cons]
          bv_solve
        refine with_cur_regs fun rb_cur hrb_cur => ?_
        have hcs_step : CalleeSavedPreserved rb rb_cur := by
          rw [hrb_cur]; constructor <;> rfl
        refine Reaches.mono_pre ?_
          (ih (curPtr + 16#64) rb_cur htail_ne (by simp at hlen; omega)
            (by rw [hrb_cur]; simp [hx8]) (by rw [hrb_cur]; exact hx9)
            (by rw [hrb_cur]; simpa [hx10, hx10'])
            (fun e' ePtr rb_hit hf hcs_rec hx8_hit => by
              rw [← hfind_step] at hf
              exact hhit e' ePtr rb_hit hf (hcs_step.trans hcs_rec) hx8_hit)
            (fun rb_miss hf hcs_rec => by
              rw [← hfind_step] at hf
              exact hmiss rb_miss hf (hcs_step.trans hcs_rec)))
        sep_frame
      · -- Fallthrough (`b 0x104`): `tail.length = 0`, so `tail = []`
        have htail_nil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons e2 t2 =>
            simp only [List.length_cons] at hlen hx10
            have h1 : BitVec.ofNat 64 (t2.length + 1 + 1) = 1#64 := by
              simpa [hx10] using hbr_loop
            have : t2.length + 1 = 0 := by bv_solve
            omega
        have hfind_none : findCmdOp (e :: tail) targetOp = none := by
          rw [hfind_step, htail_nil]; rfl
        sym_step
        refine with_cur_regs fun rb_cur hrb_cur => ?_
        refine Reaches.mono_pre ?_
          (hmiss rb_cur hfind_none (by rw [hrb_cur]; constructor <;> rfl))
        sep_frame

/-- Post-lookup command execution at `+0xa0 .. +0xf4`: checks arity bounds and non-null handler,
    invokes `entry->handler` via `blr x8`, and either loops back to `+0x64`, falls through to
    `dispatch_postloop_at_0xf4`, or branches to `dispatch_fail_at_0x104`. -/
private theorem dispatch_cmd_hit_at_0xa0
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx : SepProp} [SepPersistent handlerCtx]
    (hpl : FrcCmdDispatchPlacement pl)
    (dq : Dfrac) (inBase : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase (b0 :: b1 :: b2 :: b3 :: rest) off ctxPtr st cmd outBytes outCap maxOut
          phys slots))
    (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hin_lt : (b0 :: b1 :: b2 :: b3 :: rest).length < 2 ^ 64)
    (hin_bnd : inBase.toNat + (b0 :: b1 :: b2 :: b3 :: rest).length ≤ 2 ^ 64)
    (hmax63 : maxOut < 2 ^ 63)
    (rem : Nat) (doneCmds : List Cmd) (off : Nat) (st : σ)
    (outBytes : List (BitVec 8)) (outCap phys slots : Nat)
    (hsum : doneCmds.length + (rem + 1) = (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hoff_le : off ≤ (b0 :: b1 :: b2 :: b3 :: rest).length)
    (hout_le : outBytes.length ≤ maxOut)
    (hbud : BudgetInv st outBytes outCap ((b0 :: b1 :: b2 :: b3 :: rest).length - off) phys slots)
    (hcount : CmdPure.parseCmdCount doneCmds.length rest =
      some (doneCmds, (b0 :: b1 :: b2 :: b3 :: rest).drop off))
    (htrace : FrcDispatchTrace StepOk st0 [] doneCmds st outBytes)
    (cmd : Cmd) (remBytes : List (BitVec 8))
    (hparse : CmdPure.parseCmdOne ((b0 :: b1 :: b2 :: b3 :: rest).drop off) = some (cmd, remBytes))
    (hoff'_le : off + 2 + cmdArgsWireLen cmd.args ≤ (b0 :: b1 :: b2 :: b3 :: rest).length)
    (hdrop' : remBytes = (b0 :: b1 :: b2 :: b3 :: rest).drop (off + 2 + cmdArgsWireLen cmd.args))
    (hwf : FrcCmdWf (rb0.sp - 0x1080#64) (cmdArgPtrs inBase off cmd.args) cmd.args)
    (e : FrcCmdOpEntry) (ePtr : BitVec 64) (rb_hit : MachineRegs)
    (hfind : findCmdOp ops cmd.op = some e)
    (hx8_h : rb_hit.x8 = ePtr)
    (hsp_h' : rb_hit.sp = rb0.sp - 0x1080#64)
    (hx29_h' : rb_hit.x29 = rb0.sp - 0x60#64)
    (hx19_h : rb_hit.x19 = ctxPtr)
    (hx20_h : rb_hit.x20 = BitVec.ofNat 64 ops.length)
    (hx21_h : rb_hit.x21 = opsPtr)
    (hx22_h : rb_hit.x22 = BitVec.ofNat 64 maxOut)
    (hx23_h : rb_hit.x23 = BitVec.ofNat 64 (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hx24_h : rb_hit.x24 = rb0.x6)
    (hx25_h : rb_hit.x25 = rb0.x7)
    (hx26_h : rb_hit.x26 = BitVec.ofNat 64 doneCmds.length)
    (hu_h : DispatchSavedUnchanged rb0 rb_hit)
    (hcont_next : ∀ (cmd : Cmd) (off' : Nat) (st1 : σ)
        (outBytes1 : List (BitVec 8)) (outCap1 phys1 slots1 : Nat) (rb_next : MachineRegs),
      0 < rem →
      off' ≤ (b0 :: b1 :: b2 :: b3 :: rest).length →
      outBytes1.length ≤ maxOut →
      BudgetInv st1 outBytes1 outCap1 ((b0 :: b1 :: b2 :: b3 :: rest).length - off') phys1 slots1 →
      CmdPure.parseCmdCount (doneCmds ++ [cmd]).length rest =
        some (doneCmds ++ [cmd], (b0 :: b1 :: b2 :: b3 :: rest).drop off') →
      FrcDispatchTrace StepOk st0 [] (doneCmds ++ [cmd]) st1 outBytes1 →
      rb_next.sp = rb0.sp - 0x1080#64 →
      rb_next.x29 = rb0.sp - 0x60#64 →
      rb_next.x19 = ctxPtr →
      rb_next.x20 = BitVec.ofNat 64 ops.length →
      rb_next.x21 = opsPtr →
      rb_next.x22 = BitVec.ofNat 64 maxOut →
      rb_next.x23 = BitVec.ofNat 64 (CmdPure.decodeU32le b0 b1 b2 b3).toNat →
      rb_next.x24 = rb0.x6 →
      rb_next.x25 = rb0.x7 →
      rb_next.x26 = BitVec.ofNat 64 (doneCmds ++ [cmd]).length →
      DispatchSavedUnchanged rb0 rb_next →
      Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x64#64)
        ((FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx) ∗ regsOwn rb_next ∗
          StackBelow (rb0.sp - 0x1080#64) (Nat.max handlerStackNeed m.freeStackNeed) ∗
          ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
          FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes1 outCap1 ∗
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
            (b0 :: b1 :: b2 :: b3 :: rest).length off' ∗
          DispatchSavedFrame rb0.sp rb0 ∗
          ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
          FrcCmdOpTableOwn opsPtr ops ∗
          StateInv ctxPtr st1 ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8 ∗
          m.Heap phys1 slots1)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (4224 + Nat.max handlerStackNeed m.freeStackNeed) ∗
            (∃ₛ (st' : σ) (endPhys endSlots : Nat),
              ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
              FrcCmdOpTableOwn opsPtr ops ∗
              StateInv ctxPtr st' ∗
              m.Heap endPhys endSlots ∗
              ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                  FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                    (fun outBs =>
                      ∃ cmds,
                        CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                        FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
                (⌜rb'.x0.truncate 32 = 1#32 ∧
                    FrcDispatchReject ops StepOk StepReject st0
                      (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                  ptsToUninit rb0.x6 8 ∗
                  ptsToUninit rb0.x7 8))))) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0xa0#64)
      ((FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx) ∗ regsOwn rb_hit ∗
        FrcCmdOpEntryOwn ePtr e ∗
        StackBelow (rb0.sp - 0x1080#64) (Nat.max handlerStackNeed m.freeStackNeed) ∗
        FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
          (b0 :: b1 :: b2 :: b3 :: rest).length (off + 2 + cmdArgsWireLen cmd.args) ∗
        ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
        ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
        PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full (cmdArgPtrs inBase off cmd.args) ∗
        PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
          (cmd.args.map fun bs => BitVec.ofNat 64 bs.length) ∗
        ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
          (8 * (255 - cmd.args.length)) ∗
        ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
          (8 * (255 - cmd.args.length)) ∗
        FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
        DispatchSavedFrame rb0.sp rb0 ∗
        ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗
        ptsToUninit rb0.x6 8 ∗
        ptsToUninit rb0.x7 8 ∗
        m.Heap phys slots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + Nat.max handlerStackNeed m.freeStackNeed) ∗
          (∃ₛ (st' : σ) (endPhys endSlots : Nat),
            ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
            FrcCmdOpTableOwn opsPtr ops ∗
            StateInv ctxPtr st' ∗
            m.Heap endPhys endSlots ∗
            ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                  (fun outBs =>
                    ∃ cmds,
                      CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                      FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
              (⌜rb'.x0.truncate 32 = 1#32 ∧
                  FrcDispatchReject ops StepOk StepReject st0
                    (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                ptsToUninit rb0.x6 8 ∗
                ptsToUninit rb0.x7 8)))) := by
  let fullCtx := FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx
  let subCap := Nat.max handlerStackNeed m.freeStackNeed
  let inBytes := b0 :: b1 :: b2 :: b3 :: rest
  let nCmds := (CmdPure.decodeU32le b0 b1 b2 b3).toNat
  let off' := off + 2 + cmdArgsWireLen cmd.args
  let argPtrs := cmdArgPtrs inBase off cmd.args
  have hctx_disp : fullCtx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hctx_m : fullCtx ⊢ m.Ctx :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hctx_h : fullCtx ⊢ handlerCtx :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hsub_free : m.freeStackNeed ≤ subCap := Nat.le_max_right _ _
  have hsub_h : handlerStackNeed ≤ subCap := Nat.le_max_left _ _
  have hsp1_al : (rb0.sp - 0x1080#64).toNat % 16 = 0 := by bv_solve
  have hsp_hit_al : rb_hit.sp.toNat % 16 = 0 := by rw [hsp_h']; exact hsp1_al
  have hcmd_lt256 : cmd.args.length < 256 := hwf.2.2.2.1
  have hrepack_full :
      (ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
       ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
       PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full argPtrs ∗
       PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
         (cmd.args.map fun bs => BitVec.ofNat 64 bs.length) ∗
       ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
         (8 * (255 - cmd.args.length)) ∗
       ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
         (8 * (255 - cmd.args.length))) ⊢
      FrcCmdFullOwn (rb0.sp - 0x1080#64) cmd.op argPtrs cmd.args := by
    unfold FrcCmdFullOwn FrcCmdOwn
    sep_frame
  have hreclaim_full :
      (ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
       ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
       PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full argPtrs ∗
       PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
         (cmd.args.map fun bs => BitVec.ofNat 64 bs.length) ∗
       ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
         (8 * (255 - cmd.args.length)) ∗
       ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
         (8 * (255 - cmd.args.length))) ⊢ |==>
      ptsToUninit (rb0.sp - 0x1080#64) 4088 :=
    Entails.trans hrepack_full
      (frcCmdFullOwn_to_uninit (rb0.sp - 0x1080#64) cmd.op argPtrs cmd.args)
  refine Reaches.mono_pre
    (by sep_rw [frcCmdOpEntryOwn_bytes ePtr e]; exact Entails.rfl) ?_
  sym_steps to 0xac
  sym_branch hbr_lo
  · -- `cmd.args.length < e.minArgs.toNat` -> `+0x104`
    have hlt_min : cmd.args.length < e.minArgs.toNat := by bv_solve
    have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
      simp [FrcCmdRejectAt, hfind, hlt_min]
    have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
      dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
    refine with_cur_regs fun rb_f hrb_f => ?_
    sym_bupd hreclaim_full
    sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
      inBase inBytes.length off')
    refine Reaches.mono_pre ?_
      (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
        dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
        subCap hsub_free rb0 rb_f hsp0 hsp_bnd (by rw [hrb_f]; exact hsp_h')
        (by rw [hrb_f]; exact hx29_h') (by rw [hrb_f]; exact hu_h.of_same) hrej)
    dsimp only [fullCtx, subCap, inBytes]
    sep_frame
  · -- `e.minArgs.toNat ≤ cmd.args.length`
    have hge_min : e.minArgs.toNat ≤ cmd.args.length := by bv_solve
    sym_steps to 0xb8
    sym_branch hbr_hi
    · -- `cmd.args.length > e.maxArgs.toNat` -> `+0x104`
      have hgt_max : cmd.args.length > e.maxArgs.toNat := by bv_solve
      have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
        simp [FrcCmdRejectAt, hfind, hgt_max]
      have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
        dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
      refine with_cur_regs fun rb_f hrb_f => ?_
      sym_bupd hreclaim_full
      sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
        inBase inBytes.length off')
      refine Reaches.mono_pre ?_
        (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
          dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
          subCap hsub_free rb0 rb_f hsp0 hsp_bnd (by rw [hrb_f]; exact hsp_h')
          (by rw [hrb_f]; exact hx29_h') (by rw [hrb_f]; exact hu_h.of_same) hrej)
      dsimp only [fullCtx, subCap, inBytes]
      sep_frame
    · -- `cmd.args.length ≤ e.maxArgs.toNat`
      have hle_max : cmd.args.length ≤ e.maxArgs.toNat := by bv_solve
      sym_steps to 0xc0
      sym_branch hbr_null
      · -- `e.handler = 0#64` -> `+0x104`
        have hnull : e.handler = 0#64 := beq_iff_eq.mp hbr_null
        have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
          simp [FrcCmdRejectAt, hfind, hnull]
        have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
          dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
        refine with_cur_regs fun rb_f hrb_f => ?_
        sym_bupd hreclaim_full
        sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
          inBase inBytes.length off')
        refine Reaches.mono_pre ?_
          (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
            dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
            subCap hsub_free rb0 rb_f hsp0 hsp_bnd (by rw [hrb_f]; exact hsp_h')
            (by rw [hrb_f]; exact hx29_h') (by rw [hrb_f]; exact hu_h.of_same) hrej)
        dsimp only [fullCtx, subCap, inBytes]
        sep_frame
      · -- `e.handler ≠ 0#64`: indirect call `blr x8` at `+0xd4`!
        have hnz : e.handler ≠ 0#64 := beq_eq_false_iff_ne.mp hbr_null
        sym_steps to 0xd4
        have hspec_ok : AbiCallOk onExit e.handler fullCtx
            (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
              dq inBase inBytes off ctxPtr st cmd outBytes outCap maxOut phys slots) :=
          AbiCallOk.mono_ctx hctx_h
            (hhandlers e cmd off st outBytes outCap phys slots hfind hge_min hle_max hnz)
        have hcmd_pack :
            (ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
             ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
             PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full argPtrs ∗
             PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
               (cmd.args.map fun bs => BitVec.ofNat 64 bs.length)) ⊢
            FrcCmdOwn (rb0.sp - 0x1080#64) .full cmd.op argPtrs cmd.args := by
          unfold FrcCmdOwn
          exact pure_sepConj_intro_left hwf Entails.rfl
        refine with_cur_regs fun rb_call hrb_call => ?_
        refine Reaches.mono_pre (by sep_apply hcmd_pack; exact Entails.rfl) ?_
        let R_call :=
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase inBytes.length off' ∗
          ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
            (8 * (255 - cmd.args.length)) ∗
          ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
            (8 * (255 - cmd.args.length)) ∗
          DispatchSavedFrame rb0.sp rb0 ∗
          FrcCmdOpTableOwn opsPtr ops ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8
        refine Reaches.mono_pre ?_
          (step_atom_blr_frameX30 (R := R_call)
            (frcCmdHandlerSpec_frameX30 m StateInv StepOk StepReject BudgetInv
              handlerStackNeed dq inBase inBytes off ctxPtr st cmd outBytes outCap maxOut
              phys slots)
            hctx_disp (off := 0xd4) (rn := .x8) (entry := e.handler) (rb := rb_call)
            (hoff_align := by decide)
            (hoff_bound := by decide +kernel)
            (hnone := by decide +kernel)
            (halign_atom := by decide)
            (hdec := by decide +kernel)
            (htarget := by rw [hrb_call]; rfl)
            (hsp := by rw [hrb_call]; simpa [hsp_h'] using hsp1_al)
            (hcap := hsub_h) (hok := hspec_ok) (hcont := ?_))
        · unfold frcCmdHandlerSpec
          dsimp only [R_call]
          have hx0_c : rb_call.x0 = ctxPtr := by
            rw [hrb_call]; exact hx19_h
          have hx1_c : rb_call.x1 = rb0.sp - 0x1080#64 := by
            rw [hrb_call]; exact hsp_h'
          have hx2_c : rb_call.x2 = (rb0.sp - 0x60#64) - 0x28#64 := by
            rw [hrb_call]; simp [hx29_h']
          have hx3_c : rb_call.x3 = BitVec.ofNat 64 maxOut := by
            rw [hrb_call]; exact hx22_h
          have hsp_c : rb_call.sp = rb0.sp - 0x1080#64 := by
            rw [hrb_call]; exact hsp_h'
          rw [hx1_c, hx2_c, hsp_c]
          have hpure_h :
              rb_call.x0 = ctxPtr ∧
              rb_call.x3 = BitVec.ofNat 64 maxOut ∧
              off ≤ inBytes.length ∧
              inBytes.length < 2 ^ 64 ∧
              inBase.toNat + inBytes.length ≤ 2 ^ 64 ∧
              (∃ remBytes, CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, remBytes)) ∧
              outBytes.length ≤ maxOut ∧
              maxOut < 2 ^ 63 ∧
              BudgetInv st outBytes outCap (inBytes.length - off) phys slots :=
            ⟨hx0_c, hx3_c, hoff_le, hin_lt, hin_bnd,
             ⟨remBytes, hparse⟩, hout_le, hmax63, hbud⟩
          dsimp only [fullCtx, subCap, inBytes]
          sep_frame
        · intro rb2 hcs2
          have hpc_eq : (pl.atomAddr frc_cmd_dispatchAtom.id + BitVec.ofNat 64 0xd4) + 4#64 =
              pl.atomAddr frc_cmd_dispatchAtom.id + 0xd8#64 := by bv_solve
          rw [hpc_eq]
          unfold frcCmdHandlerSpec
          dsimp only [R_call]
          have hx1_c : rb_call.x1 = rb0.sp - 0x1080#64 := by
            rw [hrb_call]; exact hsp_h'
          have hx2_c : rb_call.x2 = (rb0.sp - 0x60#64) - 0x28#64 := by
            rw [hrb_call]; simp [hx29_h']
          have hsp_c : rb_call.sp = rb0.sp - 0x1080#64 := by
            rw [hrb_call]; exact hsp_h'
          rw [hx1_c, hx2_c, hsp_c]
          rw [← sepConj_assoc, ← sepConj_assoc]
          refine Reaches.exists_in_ctx fun st1 =>
            Reaches.exists_in_ctx fun outBytes1 =>
            Reaches.exists_in_ctx fun outCap1 =>
            Reaches.exists_in_ctx fun phys1 =>
            Reaches.exists_in_ctx fun slots1 => ?_
          simp only [sepConj_assoc]
          have hcs_hc : CalleeSavedPreserved rb_hit rb_call := by
            rw [hrb_call]; constructor <;> rfl
          have hcs_h2 : CalleeSavedPreserved rb_hit rb2 := hcs_hc.trans hcs2
          have hu2 := dispatchSavedUnchanged_of_cs hu_h hcs_h2
          have hsp2 : rb2.sp = rb0.sp - 0x1080#64 := hcs_h2.sp_eq.trans hsp_h'
          have hx29_2 : rb2.x29 = rb0.sp - 0x60#64 := hcs_h2.x29_eq.trans hx29_h'
          have hx19_2 : rb2.x19 = ctxPtr := hcs_h2.x19_eq.trans hx19_h
          have hx20_2 : rb2.x20 = BitVec.ofNat 64 ops.length := hcs_h2.x20_eq.trans hx20_h
          have hx21_2 : rb2.x21 = opsPtr := hcs_h2.x21_eq.trans hx21_h
          have hx22_2 : rb2.x22 = BitVec.ofNat 64 maxOut := hcs_h2.x22_eq.trans hx22_h
          have hx23_2 : rb2.x23 = BitVec.ofNat 64 nCmds := hcs_h2.x23_eq.trans hx23_h
          have hx24_2 : rb2.x24 = rb0.x6 := hcs_h2.x24_eq.trans hx24_h
          have hx25_2 : rb2.x25 = rb0.x7 := hcs_h2.x25_eq.trans hx25_h
          have hx26_2 : rb2.x26 = BitVec.ofNat 64 doneCmds.length :=
            hcs_h2.x26_eq.trans hx26_h
          have hreclaim_cmd :
              (FrcCmdOwn (rb0.sp - 0x1080#64) .full cmd.op argPtrs cmd.args ∗
               ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
                 (8 * (255 - cmd.args.length)) ∗
               ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
                 (8 * (255 - cmd.args.length))) ⊢ |==>
              ptsToUninit (rb0.sp - 0x1080#64) 4088 := by
            have h1 := frcCmdFullOwn_to_uninit (rb0.sp - 0x1080#64) cmd.op argPtrs cmd.args
            simpa [FrcCmdFullOwn] using h1
          sym_bupd hreclaim_cmd
          sym_split_or
          · -- Handler succeeded (`w0 = 0#32`)
            refine Reaches.pure_left fun ⟨hw0_0, hout1_le, hstep_ok, hbud1⟩ => ?_
            sym_steps to 0xd8
            sym_branch hbr_rc
            · exfalso
              have hne : rb2.x0.truncate 32 ≠ 0#32 := by
                simpa [bne_iff_ne] using hbr_rc
              exact hne hw0_0
            · sym_steps to 0xe4
              have hcount' : CmdPure.parseCmdCount (doneCmds ++ [cmd]).length rest =
                  some (doneCmds ++ [cmd], inBytes.drop off') := by
                rw [List.length_append, List.length_singleton]
                have hc := parseCmdCount_snoc hcount hparse
                simpa [off', hdrop'] using hc
              have htrace' : FrcDispatchTrace StepOk st0 [] (doneCmds ++ [cmd]) st1 outBytes1 :=
                htrace.snoc hstep_ok
              sym_branch hbr_loop
              · -- Taken (`b.ne 0x64`): `doneCmds.length + 1 ≠ nCmds`, so `0 < rem`!
                have hrem_pos : 0 < rem := by
                  cases rem with
                  | zero =>
                    have heq : doneCmds.length + 1 = nCmds := by omega
                    rw [hx26_2, hx23_2] at hbr_loop
                    exfalso; bv_solve
                  | succ _ => exact Nat.succ_pos _
                refine with_cur_regs fun rb_n hrb_n => ?_
                refine Reaches.mono_pre ?_
                  (hcont_next cmd off' st1 outBytes1 outCap1 phys1 slots1 rb_n
                    hrem_pos hoff'_le hout1_le hbud1 hcount' htrace'
                    (by rw [hrb_n]; exact hsp2) (by rw [hrb_n]; exact hx29_2)
                    (by rw [hrb_n]; exact hx19_2) (by rw [hrb_n]; exact hx20_2)
                    (by rw [hrb_n]; exact hx21_2) (by rw [hrb_n]; exact hx22_2)
                    (by rw [hrb_n]; exact hx23_2) (by rw [hrb_n]; exact hx24_2)
                    (by rw [hrb_n]; exact hx25_2)
                    (by rw [hrb_n, List.length_append, List.length_singleton, hx26_2]; bv_solve)
                    (by rw [hrb_n]; exact hu2.of_same))
                dsimp only [fullCtx, subCap, inBytes]
                sep_perm
              · -- Fallthrough: `doneCmds.length + 1 = nCmds` -> `+0xe8 .. +0xf4`
                have hdone_eq : doneCmds.length + 1 = nCmds := by
                  rw [hx26_2, hx23_2] at hbr_loop
                  bv_solve
                have hcount_end : CmdPure.parseCmdCount nCmds rest =
                    some (doneCmds ++ [cmd], inBytes.drop off') := by
                  simpa [List.length_append, List.length_singleton, hdone_eq] using hcount'
                have hrd_unfold :
                    FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
                      inBytes.length off' ⊢
                    (ptsToU64 ((rb0.sp - 0x60#64) - 0x10#64) .full
                       (inBase + BitVec.ofNat 64 off') ∗
                     ptsToU64 (((rb0.sp - 0x60#64) - 0x10#64) + 8#64) .full
                       (BitVec.ofNat 64 (inBytes.length - off'))) := by
                  unfold FrcCmdReaderOwn
                  exact sepConj_elim_right _ _
                refine Reaches.mono_pre (by sep_apply hrd_unfold; exact Entails.rfl) ?_
                rw [hx29_2]
                sym_steps to 0xf4
                have hrd_repack :
                    (ptsToU64 ((rb0.sp - 0x60#64) - 0x10#64) .full
                       (inBase + BitVec.ofNat 64 off') ∗
                     ptsToU64 (((rb0.sp - 0x60#64) - 0x10#64) + 8#64) .full
                       (BitVec.ofNat 64 (inBytes.length - off'))) ⊢
                    FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
                      inBytes.length off' := by
                  unfold FrcCmdReaderOwn
                  exact pure_sepConj_intro_left
                    ⟨by bv_solve, by bv_solve, hoff'_le, hin_lt, hin_bnd⟩
                    Entails.rfl
                refine with_cur_regs fun rb_p hrb_p => ?_
                refine Reaches.mono_pre ?_
                  (dispatch_postloop_at_0xf4 m StateInv StepOk StepReject hctx_disp
                    hctx_m hpl.ven_free dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops
                    ctxPtr st0 st1 off' (doneCmds ++ [cmd]) outBytes1 outCap1 phys1
                    slots1 subCap hsub_free rb0 rb_p hsp0 hsp_bnd
                    (by rw [hrb_p]; exact hsp2) (by rw [hrb_p])
                    (by rw [hrb_p]; exact hx24_2) (by rw [hrb_p]; exact hx25_2)
                    (by rw [hrb_p]) (by rw [hrb_p]; exact hu2.of_same)
                    hin_lt hoff'_le hmax63 hout1_le hcount_end htrace')
                sep_apply hrd_repack
                dsimp only [fullCtx, subCap, inBytes]
                sep_perm
          · -- Handler rejected (`w0 ≠ 0#32`)
            refine Reaches.pure_left fun ⟨hw0_ne, hstep_rej⟩ => ?_
            sym_steps to 0xd8
            sym_branch hbr_rc
            · have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
                simp [FrcCmdRejectAt, hfind, hstep_rej]
              have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
                dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
              refine with_cur_regs fun rb_f hrb_f => ?_
              sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
                inBase inBytes.length off')
              refine Reaches.mono_pre ?_
                (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m
                  hpl.ven_free dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st1
                  outBytes1 outCap1 phys1 slots1 subCap hsub_free rb0 rb_f hsp0 hsp_bnd
                  (by rw [hrb_f]; exact hsp2) (by rw [hrb_f]; exact hx29_2)
                  (by rw [hrb_f]; exact hu2.of_same) hrej)
              dsimp only [fullCtx, subCap, inBytes]
              sep_perm
            · exfalso
              have heq : rb2.x0.truncate 32 = 0#32 := by
                simpa [bne_eq_false_iff_eq] using hbr_rc
              exact hw0_ne heq

/-- Single iteration of the command dispatch loop at `+0x64 .. +0xe4`, factored out from the
    induction in `dispatch_cmd_loop_at_0x64` to avoid duplicating the loop body. -/
private theorem dispatch_cmd_step_at_0x64
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx : SepProp} [SepPersistent handlerCtx]
    (hpl : FrcCmdDispatchPlacement pl)
    (dq : Dfrac) (inBase : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase (b0 :: b1 :: b2 :: b3 :: rest) off ctxPtr st cmd outBytes outCap maxOut
          phys slots))
    (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hin_lt : (b0 :: b1 :: b2 :: b3 :: rest).length < 2 ^ 64)
    (hin_bnd : inBase.toNat + (b0 :: b1 :: b2 :: b3 :: rest).length ≤ 2 ^ 64)
    (hmax63 : maxOut < 2 ^ 63)
    (hops_lt : ops.length < 2 ^ 64)
    (rem : Nat) (doneCmds : List Cmd) (off : Nat) (st : σ)
    (outBytes : List (BitVec 8)) (outCap phys slots : Nat) (rb : MachineRegs)
    (hsum : doneCmds.length + (rem + 1) = (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hoff_le : off ≤ (b0 :: b1 :: b2 :: b3 :: rest).length)
    (hout_le : outBytes.length ≤ maxOut)
    (hbud : BudgetInv st outBytes outCap ((b0 :: b1 :: b2 :: b3 :: rest).length - off) phys slots)
    (hcount : CmdPure.parseCmdCount doneCmds.length rest =
      some (doneCmds, (b0 :: b1 :: b2 :: b3 :: rest).drop off))
    (htrace : FrcDispatchTrace StepOk st0 [] doneCmds st outBytes)
    (hsp_cur : rb.sp = rb0.sp - 0x1080#64)
    (hx29_cur : rb.x29 = rb0.sp - 0x60#64)
    (hx19 : rb.x19 = ctxPtr)
    (hx20 : rb.x20 = BitVec.ofNat 64 ops.length)
    (hx21 : rb.x21 = opsPtr)
    (hx22 : rb.x22 = BitVec.ofNat 64 maxOut)
    (hx23 : rb.x23 = BitVec.ofNat 64 (CmdPure.decodeU32le b0 b1 b2 b3).toNat)
    (hx24 : rb.x24 = rb0.x6)
    (hx25 : rb.x25 = rb0.x7)
    (hx26 : rb.x26 = BitVec.ofNat 64 doneCmds.length)
    (hu : DispatchSavedUnchanged rb0 rb)
    (hcont_next : ∀ (cmd : Cmd) (off' : Nat) (st1 : σ)
        (outBytes1 : List (BitVec 8)) (outCap1 phys1 slots1 : Nat) (rb_next : MachineRegs),
      0 < rem →
      off' ≤ (b0 :: b1 :: b2 :: b3 :: rest).length →
      outBytes1.length ≤ maxOut →
      BudgetInv st1 outBytes1 outCap1 ((b0 :: b1 :: b2 :: b3 :: rest).length - off') phys1 slots1 →
      CmdPure.parseCmdCount (doneCmds ++ [cmd]).length rest =
        some (doneCmds ++ [cmd], (b0 :: b1 :: b2 :: b3 :: rest).drop off') →
      FrcDispatchTrace StepOk st0 [] (doneCmds ++ [cmd]) st1 outBytes1 →
      rb_next.sp = rb0.sp - 0x1080#64 →
      rb_next.x29 = rb0.sp - 0x60#64 →
      rb_next.x19 = ctxPtr →
      rb_next.x20 = BitVec.ofNat 64 ops.length →
      rb_next.x21 = opsPtr →
      rb_next.x22 = BitVec.ofNat 64 maxOut →
      rb_next.x23 = BitVec.ofNat 64 (CmdPure.decodeU32le b0 b1 b2 b3).toNat →
      rb_next.x24 = rb0.x6 →
      rb_next.x25 = rb0.x7 →
      rb_next.x26 = BitVec.ofNat 64 (doneCmds ++ [cmd]).length →
      DispatchSavedUnchanged rb0 rb_next →
      Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x64#64)
        ((FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx) ∗ regsOwn rb_next ∗
          StackBelow (rb0.sp - 0x1080#64) (Nat.max handlerStackNeed m.freeStackNeed) ∗
          ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
          FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes1 outCap1 ∗
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
            (b0 :: b1 :: b2 :: b3 :: rest).length off' ∗
          DispatchSavedFrame rb0.sp rb0 ∗
          ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
          FrcCmdOpTableOwn opsPtr ops ∗
          StateInv ctxPtr st1 ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8 ∗
          m.Heap phys1 slots1)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (4224 + Nat.max handlerStackNeed m.freeStackNeed) ∗
            (∃ₛ (st' : σ) (endPhys endSlots : Nat),
              ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
              FrcCmdOpTableOwn opsPtr ops ∗
              StateInv ctxPtr st' ∗
              m.Heap endPhys endSlots ∗
              ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                  FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                    (fun outBs =>
                      ∃ cmds,
                        CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                        FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
                (⌜rb'.x0.truncate 32 = 1#32 ∧
                    FrcDispatchReject ops StepOk StepReject st0
                      (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                  ptsToUninit rb0.x6 8 ∗
                  ptsToUninit rb0.x7 8))))) :
    Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x64#64)
      ((FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx) ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 0x1080#64) (Nat.max handlerStackNeed m.freeStackNeed) ∗
        ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
        FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
        FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
          (b0 :: b1 :: b2 :: b3 :: rest).length off ∗
        DispatchSavedFrame rb0.sp rb0 ∗
        ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
        FrcCmdOpTableOwn opsPtr ops ∗
        StateInv ctxPtr st ∗
        ptsToUninit rb0.x6 8 ∗
        ptsToUninit rb0.x7 8 ∗
        m.Heap phys slots)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (4224 + Nat.max handlerStackNeed m.freeStackNeed) ∗
          (∃ₛ (st' : σ) (endPhys endSlots : Nat),
            ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
            FrcCmdOpTableOwn opsPtr ops ∗
            StateInv ctxPtr st' ∗
            m.Heap endPhys endSlots ∗
            ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                  (fun outBs =>
                    ∃ cmds,
                      CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                      FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
              (⌜rb'.x0.truncate 32 = 1#32 ∧
                  FrcDispatchReject ops StepOk StepReject st0
                    (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                ptsToUninit rb0.x6 8 ∗
                ptsToUninit rb0.x7 8)))) := by
  let fullCtx := FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx
  let subCap := Nat.max handlerStackNeed m.freeStackNeed
  let inBytes := b0 :: b1 :: b2 :: b3 :: rest
  let nCmds := (CmdPure.decodeU32le b0 b1 b2 b3).toNat
  have hctx_disp : fullCtx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hctx_parse : fullCtx ⊢ CodeAtomLoaded frc_cmd_parse_nextAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _)
  have hctx_m : fullCtx ⊢ m.Ctx :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hctx_h : fullCtx ⊢ handlerCtx :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)
  have hsub_free : m.freeStackNeed ≤ subCap := Nat.le_max_right _ _
  have hsub_h : handlerStackNeed ≤ subCap := Nat.le_max_left _ _
  have hsp1_al : (rb0.sp - 0x1080#64).toNat % 16 = 0 := by bv_solve
  have hcmd_al : (rb0.sp - 0x1080#64).toNat % 8 = 0 := by omega
  have hcmd_bnd : (rb0.sp - 0x1080#64).toNat + 4088 ≤ 2 ^ 64 := by bv_solve
  have hn_lt32 : nCmds < 2 ^ 32 := (CmdPure.decodeU32le b0 b1 b2 b3).isLt
  sym_steps to 0x6c
  rw [hx29_cur, hsp_cur]
  have hctx_disp2 : (FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx ∗ FrcCmdOpTableOwn opsPtr ops) ⊢
      CodeAtomLoaded frc_cmd_dispatchAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hparse_ok : AbiCallOk onExit (pl.symAddr "frc_cmd_parse_next")
      (FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx ∗ FrcCmdOpTableOwn opsPtr ops)
      (frcCmdParseNextSpec inBase dq inBytes off) :=
    AbiCallOk.mono_ctx (Entails.trans (sepConj_elim_left _ _) (sepConj_elim_right _ _))
      (frc_cmd_parse_next_sym_ok inBase dq inBytes off hpl.sym_parse_next)
  have hven_p := hpl.ven_parse_next
  sym_call hparse_ok
  have hu1_raw := dispatchSavedUnchanged_of_cs hu.of_same hcs
  rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine with_cur_regs fun rb1 hrb1 => ?_
  have hu1 : DispatchSavedUnchanged rb0 rb1 := by
    rw [hrb1]
    exact ⟨hu.x27_eq, hu1_raw.d8_eq, hu1_raw.d9_eq, hu1_raw.d10_eq, hu1_raw.d11_eq,
      hu1_raw.d12_eq, hu1_raw.d13_eq, hu1_raw.d14_eq, hu1_raw.d15_eq⟩
  have hsp1 : rb1.sp = rb0.sp - 0x1080#64 := by rw [hrb1]
  have hx29_1 : rb1.x29 = rb0.sp - 0x60#64 := by rw [hrb1]
  have hx19_1 : rb1.x19 = ctxPtr := by rw [hrb1]; exact hx19
  have hx20_1 : rb1.x20 = BitVec.ofNat 64 ops.length := by rw [hrb1]; exact hx20
  have hx21_1 : rb1.x21 = opsPtr := by rw [hrb1]; exact hx21
  have hx22_1 : rb1.x22 = BitVec.ofNat 64 maxOut := by rw [hrb1]; exact hx22
  have hx23_1 : rb1.x23 = BitVec.ofNat 64 nCmds := by rw [hrb1]; exact hx23
  have hx24_1 : rb1.x24 = rb0.x6 := by rw [hrb1]; exact hx24
  have hx25_1 : rb1.x25 = rb0.x7 := by rw [hrb1]; exact hx25
  have hx26_1 : rb1.x26 = BitVec.ofNat 64 doneCmds.length := by rw [hrb1]; exact hx26
  have hx0_1_eq : rb1.x0 = rb_ret.x0 := by rw [hrb1]
  cases hparse : CmdPure.parseCmdOne (inBytes.drop off) with
    | none =>
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
      refine Reaches.pure_in_ctx fun hx0_1 => ?_
      simp only [sepConj_assoc]
      sym_steps to 0x70
      sym_branch hbr_p
      · -- Taken (`w0 ≠ 0`): `parseCmdOne = none` -> `+0x104`
        have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
          Or.inl (parseCountedScript_none_of_step_none (by omega) hcount hparse)
        refine Reaches.mono_pre ?_
          (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
            dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
            subCap hsub_free rb0 rb1 hsp0 hsp_bnd hsp1 hx29_1 hu1 hrej)
        dsimp only [fullCtx, subCap, inBytes]
        sep_perm
      · exfalso
        have h0 : rb1.x0.truncate 32 = 0#32 := by bv_solve
        rw [hx0_1_eq, hx0_1] at h0
        exact absurd h0 (by decide)
    | some p =>
      rcases p with ⟨cmd, remBytes⟩
      rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
      refine Reaches.pure_in_ctx fun ⟨hx0_0, hoff'_le, hdrop'⟩ => ?_
      simp only [sepConj_assoc]
      let off' := off + 2 + cmdArgsWireLen cmd.args
      let argPtrs := cmdArgPtrs inBase off cmd.args
      have hrb1_x0 : rb1.x0 = 0#64 := hx0_1_eq.trans hx0_0
      sym_steps to 0x70
      sym_branch hbr_p
      · exfalso
        have hne : rb1.x0.truncate 32 ≠ 0#32 := by bv_solve
        rw [hrb1_x0] at hne
        exact hne rfl
      sym_steps to 0x74
      sym_branch hbr_ops
      · -- Taken (`x20 == 0`): `ops = []` -> `+0x104`
        have hops_nil : ops = [] := by
          have hbv : BitVec.ofNat 64 ops.length = 0#64 := by
            simpa [hx20_1] using beq_iff_eq.mp hbr_ops
          have h0 : ops.length = 0 := by bv_solve
          exact List.eq_nil_of_length_eq_zero h0
        have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
          simp [FrcCmdRejectAt, hops_nil, findCmdOp]
        have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
          dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
        sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
          inBase inBytes.length off')
        sym_bupd (frcCmdFullOwn_to_uninit (rb0.sp - 0x1080#64) cmd.op argPtrs cmd.args)
        refine Reaches.mono_pre ?_
          (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
            dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
            subCap hsub_free rb0 rb1 hsp0 hsp_bnd hsp1 hx29_1 hu1 hrej)
        dsimp only [fullCtx, subCap, inBytes]
        sep_perm
      · -- Fallthrough (`x20 ≠ 0`): `ops ≠ []`
        have hops_ne : ops ≠ [] := by
          intro hnil; subst hnil
          have : (BitVec.ofNat 64 0 == 0#64) = true := by decide
          rw [hx20_1] at hbr_ops
          exact Bool.false_ne_true (hbr_ops.symm.trans this)
        dsimp only [FrcCmdFullOwn, FrcCmdOwn]
        simp only [sepConj_assoc]
        rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc,
          ← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
        refine reaches_pure_after_1 fun hwf => ?_
        simp only [sepConj_assoc]
        rw [hsp1]
        sym_steps to 0x84
        refine with_cur_regs fun rb_scan hrb_scan => ?_
        have hdup_ops : FrcCmdOpTableOwn opsPtr ops ⊢
            (FrcCmdOpTableOwn opsPtr ops ∗ FrcCmdOpTableOwn opsPtr ops) :=
          Entails.of_eq (pers_dup _)
        refine Reaches.mono_pre (by sep_apply hdup_ops; exact Entails.rfl) ?_
        let R_scan :=
          StackBelow (rb0.sp - 0x1080#64) subCap ∗
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase inBytes.length off' ∗
          ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
          ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
          PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full argPtrs ∗
          PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
            (cmd.args.map fun bs => BitVec.ofNat 64 bs.length) ∗
          ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
            (8 * (255 - cmd.args.length)) ∗
          ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
            (8 * (255 - cmd.args.length)) ∗
          FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
          DispatchSavedFrame rb0.sp rb0 ∗
          ptsTo inBase dq inBytes ∗
          FrcCmdOpTableOwn opsPtr ops ∗
          StateInv ctxPtr st ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8 ∗
          m.Heap phys slots
        refine Reaches.mono_pre ?_
          (dispatch_opscan_loop_at_0x84 (R := R_scan) hctx_disp _ cmd.op ops opsPtr rb_scan
            hops_ne hops_lt
            (by rw [hrb_scan]; exact hx21_1)
            (by rw [hrb_scan])
            (by rw [hrb_scan]; exact hx20_1) ?_ ?_)
        · dsimp only [R_scan, fullCtx, subCap, inBytes]; sep_perm
        · -- Op found: `findCmdOp ops cmd.op = some e`, at `+0xa0`
          intro e ePtr rb_hit hfind hcs_hit hx8_h
          dsimp only [R_scan]
          have hcs_scan : CalleeSavedPreserved rb1 rb_scan := by
            rw [hrb_scan]; constructor <;> first | rfl | exact hsp1.symm
          have hcs_1h : CalleeSavedPreserved rb1 rb_hit := hcs_scan.trans hcs_hit
          have hu_h := dispatchSavedUnchanged_of_cs hu1 hcs_1h
          refine Reaches.mono_pre ?_
            (dispatch_cmd_hit_at_0xa0 m StateInv StepOk StepReject BudgetInv handlerStackNeed
              hpl dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops ctxPtr st0 hhandlers
              rb0 hsp0 hsp_bnd hin_lt hin_bnd hmax63 rem doneCmds off st outBytes outCap phys slots
              hsum hoff_le hout_le hbud hcount htrace cmd remBytes hparse hoff'_le hdrop'.symm hwf
              e ePtr rb_hit hfind hx8_h
              (hcs_1h.sp_eq.trans hsp1)
              (hcs_1h.x29_eq.trans hx29_1)
              (hcs_1h.x19_eq.trans hx19_1)
              (hcs_1h.x20_eq.trans hx20_1)
              (hcs_1h.x21_eq.trans hx21_1)
              (hcs_1h.x22_eq.trans hx22_1)
              (hcs_1h.x23_eq.trans hx23_1)
              (hcs_1h.x24_eq.trans hx24_1)
              (hcs_1h.x25_eq.trans hx25_1)
              (hcs_1h.x26_eq.trans hx26_1)
              hu_h hcont_next)
          dsimp only [fullCtx, subCap, inBytes, off', argPtrs]
          sep_perm
        · -- Op not found: `findCmdOp ops cmd.op = none`, at `+0x104`
          intro rb_miss hfind_none hcs_miss
          dsimp only [R_scan]
          have hcs_scan : CalleeSavedPreserved rb1 rb_scan := by
            rw [hrb_scan]; constructor <;> first | rfl | exact hsp1.symm
          have hcs_1m : CalleeSavedPreserved rb1 rb_miss := hcs_scan.trans hcs_miss
          have hu_m := dispatchSavedUnchanged_of_cs hu1 hcs_1m
          have hrej_at : FrcCmdRejectAt ops StepReject st cmd outBytes := by
            simp [FrcCmdRejectAt, hfind_none]
          have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
            dispatchReject_of_cmd_fail (by omega) hcount hparse htrace hrej_at
          have hrepack_full :
              (ptsToU32 (rb0.sp - 0x1080#64) .full (cmd.op.zeroExtend 32) ∗
               ptsToU32 ((rb0.sp - 0x1080#64) + 4#64) .full (BitVec.ofNat 32 cmd.args.length) ∗
               PtsToU64Array ((rb0.sp - 0x1080#64) + 8#64) .full argPtrs ∗
               PtsToU64Array ((rb0.sp - 0x1080#64) + 0x800#64) .full
                 (cmd.args.map fun bs => BitVec.ofNat 64 bs.length) ∗
               ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (8 + 8 * cmd.args.length))
                 (8 * (255 - cmd.args.length)) ∗
               ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 (2048 + 8 * cmd.args.length))
                 (8 * (255 - cmd.args.length))) ⊢ |==>
              ptsToUninit (rb0.sp - 0x1080#64) 4088 := by
            refine Entails.trans ?_
              (frcCmdFullOwn_to_uninit (rb0.sp - 0x1080#64) cmd.op argPtrs cmd.args)
            unfold FrcCmdFullOwn FrcCmdOwn
            sep_frame
          sym_bupd hrepack_full
          sym_bupd (frcCmdReaderOwn_to_uninit ((rb0.sp - 0x60#64) - 0x10#64)
            inBase inBytes.length off')
          refine Reaches.mono_pre ?_
            (dispatch_fail_at_0x104 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
              dq inBase inBytes maxOut opsPtr ops ctxPtr st0 st outBytes outCap phys slots
              subCap hsub_free rb0 rb_miss hsp0 hsp_bnd (hcs_1m.sp_eq.trans hsp1)
              (hcs_1m.x29_eq.trans hx29_1) hu_m hrej)
          dsimp only [fullCtx, subCap, inBytes]
          sep_perm

/-- Main command execution loop at `+0x64 .. +0xe4`, by induction on remaining count `rem`. -/
private theorem dispatch_cmd_loop_at_0x64
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx : SepProp} [SepPersistent handlerCtx]
    (hpl : FrcCmdDispatchPlacement pl)
    (dq : Dfrac) (inBase : BitVec 64) (b0 b1 b2 b3 : BitVec 8) (rest : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase (b0 :: b1 :: b2 :: b3 :: rest) off ctxPtr st cmd outBytes outCap maxOut
          phys slots))
    (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bnd : 4224 ≤ rb0.sp.toNat)
    (hin_lt : (b0 :: b1 :: b2 :: b3 :: rest).length < 2 ^ 64)
    (hin_bnd : inBase.toNat + (b0 :: b1 :: b2 :: b3 :: rest).length ≤ 2 ^ 64)
    (hmax63 : maxOut < 2 ^ 63)
    (hops_lt : ops.length < 2 ^ 64) :
    ∀ (rem : Nat) (doneCmds : List Cmd) (off : Nat) (st : σ)
      (outBytes : List (BitVec 8)) (outCap phys slots : Nat) (rb : MachineRegs),
      doneCmds.length + (rem + 1) = (CmdPure.decodeU32le b0 b1 b2 b3).toNat →
      off ≤ (b0 :: b1 :: b2 :: b3 :: rest).length →
      outBytes.length ≤ maxOut →
      BudgetInv st outBytes outCap ((b0 :: b1 :: b2 :: b3 :: rest).length - off) phys slots →
      CmdPure.parseCmdCount doneCmds.length rest =
        some (doneCmds, (b0 :: b1 :: b2 :: b3 :: rest).drop off) →
      FrcDispatchTrace StepOk st0 [] doneCmds st outBytes →
      rb.sp = rb0.sp - 0x1080#64 →
      rb.x29 = rb0.sp - 0x60#64 →
      rb.x19 = ctxPtr →
      rb.x20 = BitVec.ofNat 64 ops.length →
      rb.x21 = opsPtr →
      rb.x22 = BitVec.ofNat 64 maxOut →
      rb.x23 = BitVec.ofNat 64 (CmdPure.decodeU32le b0 b1 b2 b3).toNat →
      rb.x24 = rb0.x6 →
      rb.x25 = rb0.x7 →
      rb.x26 = BitVec.ofNat 64 doneCmds.length →
      DispatchSavedUnchanged rb0 rb →
      Reaches onExit (pl.atomAddr frc_cmd_dispatchAtom.id + 0x64#64)
        ((FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx) ∗ regsOwn rb ∗
          StackBelow (rb0.sp - 0x1080#64) (Nat.max handlerStackNeed m.freeStackNeed) ∗
          ptsToUninit (rb0.sp - 0x1080#64) 4088 ∗
          FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) outBytes outCap ∗
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
            (b0 :: b1 :: b2 :: b3 :: rest).length off ∗
          DispatchSavedFrame rb0.sp rb0 ∗
          ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
          FrcCmdOpTableOwn opsPtr ops ∗
          StateInv ctxPtr st ∗
          ptsToUninit rb0.x6 8 ∗
          ptsToUninit rb0.x7 8 ∗
          m.Heap phys slots)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (4224 + Nat.max handlerStackNeed m.freeStackNeed) ∗
            (∃ₛ (st' : σ) (endPhys endSlots : Nat),
              ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) ∗
              FrcCmdOpTableOwn opsPtr ops ∗
              StateInv ctxPtr st' ∗
              m.Heap endPhys endSlots ∗
              ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
                  FrcCodecSuccessPost m maxOut rb0.x6 rb0.x7
                    (fun outBs =>
                      ∃ cmds,
                        CmdPure.parseCountedScript (b0 :: b1 :: b2 :: b3 :: rest) = some cmds ∧
                        FrcDispatchTrace StepOk st0 [] cmds st' outBs)) ∨ₛ
                (⌜rb'.x0.truncate 32 = 1#32 ∧
                    FrcDispatchReject ops StepOk StepReject st0
                      (b0 :: b1 :: b2 :: b3 :: rest)⌝ ∗
                  ptsToUninit rb0.x6 8 ∗
                  ptsToUninit rb0.x7 8)))) := by
  intro rem
  induction rem with
  | zero =>
    intro doneCmds off st outBytes outCap phys slots rb
      hsum hoff_le hout_le hbud hcount htrace
      hsp_cur hx29_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hu
    exact dispatch_cmd_step_at_0x64 m StateInv StepOk StepReject BudgetInv handlerStackNeed
      hpl dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops ctxPtr st0 hhandlers rb0
      hsp0 hsp_bnd hin_lt hin_bnd hmax63 hops_lt
      0 doneCmds off st outBytes outCap phys slots rb
      hsum hoff_le hout_le hbud hcount htrace
      hsp_cur hx29_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hu
      (fun _ _ _ _ _ _ _ _ hpos => absurd hpos (Nat.lt_irrefl 0))
  | succ rem' ih =>
    intro doneCmds off st outBytes outCap phys slots rb
      hsum hoff_le hout_le hbud hcount htrace
      hsp_cur hx29_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hu
    exact dispatch_cmd_step_at_0x64 m StateInv StepOk StepReject BudgetInv handlerStackNeed
      hpl dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops ctxPtr st0 hhandlers rb0
      hsp0 hsp_bnd hin_lt hin_bnd hmax63 hops_lt
      (rem' + 1) doneCmds off st outBytes outCap phys slots rb
      hsum hoff_le hout_le hbud hcount htrace
      hsp_cur hx29_cur hx19 hx20 hx21 hx22 hx23 hx24 hx25 hx26 hu
      (fun cmd off' st1 outBytes1 outCap1 phys1 slots1 rb_next _
          hoff'_le hout1_le hbud1 hcount' htrace'
          hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hu2 =>
        ih (doneCmds ++ [cmd]) off' st1 outBytes1 outCap1 phys1 slots1 rb_next
          (by simp; omega) hoff'_le hout1_le hbud1 hcount' htrace'
          hsp2 hx29_2 hx19_2 hx20_2 hx21_2 hx22_2 hx23_2 hx24_2 hx25_2 hx26_2 hu2)

/-- Atom-level soundness theorem for `frc_cmd_dispatchAtom`. -/
public theorem frc_cmd_dispatch_atom_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx : SepProp} [SepPersistent handlerCtx]
    (hpl : FrcCmdDispatchPlacement pl)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ) (phys0 slots0 : Nat)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase inBytes off ctxPtr st cmd outBytes outCap maxOut phys slots)) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_dispatchAtom.id)
      (FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx)
      (frcCmdDispatchSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
        dq inBase inBytes maxOut opsPtr ops ctxPtr st0 phys0 slots0) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdDispatchSpec, frcCmdDispatchStackNeed]
  refine reaches_pure_after_3 fun ⟨hx0, hx1, hx2, hx3, hx4, hx5,
      hin_lt, hin_bnd, hmax63, hops_lt, hbud0⟩ => ?_
  let fullCtx := FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx
  let subCap := Nat.max handlerStackNeed m.freeStackNeed
  have hctx_disp : fullCtx ⊢ CodeAtomLoaded frc_cmd_dispatchAtom pl :=
    Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hctx_m : fullCtx ⊢ m.Ctx :=
    Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)
  have hsub_free : m.freeStackNeed ≤ subCap := Nat.le_max_right _ _
  sym_steps to 0x04
  sym_branch hbr_len
  · -- Taken (`b.hs 0x10`): `4 ≤ inBytes.length`
    have hge4 : 4 ≤ inBytes.length := by rw [hx1] at hbr_len; bv_solve
    have hbud_init := hbud0 hge4
    match hin_eq : inBytes with
    | b0 :: b1 :: b2 :: b3 :: rest =>
      subst hin_eq
      refine Reaches.mono_pre (by
        have halloc := stackBelow_alloc (sp := rb0.sp) (cap := 4224 + subCap) (frame := 4224)
          (Nat.le_add_right 4224 subCap)
        simp only [Nat.add_sub_cancel_left] at halloc
        sep_apply halloc
        exact Entails.rfl) ?_
      refine Reaches.pure_left fun hsp_bnd => ?_
      have hsplit_top : ptsToUninit (rb0.sp - 0x1080#64) 4224 =
          (ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗ ptsToUninit (rb0.sp - 0x60#64) 96) := by
        have hs : ptsToUninit (rb0.sp - 0x1080#64) 4224 =
            (ptsToUninit (rb0.sp - 0x1080#64) 4128 ∗
             ptsToUninit ((rb0.sp - 0x1080#64) + BitVec.ofNat 64 4128) 96) :=
          ptsToUninit_add (addr := rb0.sp - 0x1080#64) (m := 4128) (n := 96) (by decide)
        have ha : (rb0.sp - 0x1080#64) + BitVec.ofNat 64 4128 = rb0.sp - 0x60#64 := by bv_solve
        rw [ha] at hs
        exact hs
      have hsplit_24 : ptsToUninit ((rb0.sp - 0x60#64) - 0x28#64) 24 =
          (ptsToUninit ((rb0.sp - 0x60#64) - 0x28#64) 16 ∗
           ptsToUninit (((rb0.sp - 0x60#64) - 0x28#64) + 16#64) 8) :=
        ptsToUninit_add (addr := (rb0.sp - 0x60#64) - 0x28#64) (m := 16) (n := 8) (by decide)
      have hin_split : ptsTo inBase dq (b0 :: b1 :: b2 :: b3 :: rest) =
          (ptsToU32 inBase dq (CmdPure.decodeU32le b0 b1 b2 b3) ∗
           ptsTo (inBase + 4#64) dq rest) := by
        have ha := @ptsTo_append inBase dq [b0, b1, b2, b3] rest (by simp at hin_lt ⊢; omega)
        rw [ptsToU32_eq_bytes4] at ha
        simpa using ha
      refine Reaches.mono_pre (by
        sep_rw [hsplit_top, ← local_slots_to_uninit_4128 rb0.sp,
          split_96_uninit (rb0.sp - 0x60#64), hsplit_24, hin_split]
        exact Entails.rfl) ?_
      sym_steps to 0x44
      have hbuf_al : ((rb0.sp - 0x60#64) - 0x28#64).toNat % 8 = 0 := by bv_solve
      have hbuf_bnd : ((rb0.sp - 0x60#64) - 0x28#64).toNat + 24 ≤ 2 ^ 64 := by bv_solve
      have hrd_al : ((rb0.sp - 0x60#64) - 0x10#64).toNat % 8 = 0 := by bv_solve
      have hrd_bnd : ((rb0.sp - 0x60#64) - 0x10#64).toNat + 16 ≤ 2 ^ 64 := by bv_solve
      have hsp1_eq : ((rb0.sp - 0x60#64) - 0x1000#64) - 0x20#64 = rb0.sp - 0x1080#64 := by bv_solve
      have hu0 : DispatchSavedUnchanged rb0 rb0 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hlen_sub4 : BitVec.ofNat 64 (b0 :: b1 :: b2 :: b3 :: rest).length - 4#64 =
          BitVec.ofNat 64 ((b0 :: b1 :: b2 :: b3 :: rest).length - 4) := by
        simp only [List.length_cons]
        bv_solve
      have hrd_init :
          ptsTo ((rb0.sp - 0x60#64) - 0x10#64) .full
            (Arm64.leBytes64 (inBase + 4#64) ++
             Arm64.leBytes64 (BitVec.ofNat 64 ((b0 :: b1 :: b2 :: b3 :: rest).length - 4))) ⊢
          FrcCmdReaderOwn ((rb0.sp - 0x60#64) - 0x10#64) inBase
            (b0 :: b1 :: b2 :: b3 :: rest).length 4 := by
        rw [ptsToU64_pair_eq]
        unfold FrcCmdReaderOwn
        exact pure_sepConj_intro_left ⟨hrd_al, hrd_bnd, hge4, hin_lt, hin_bnd⟩ Entails.rfl
      have hbuf_init :
          (ptsTo ((rb0.sp - 0x60#64) - 0x28#64) .full
             (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
           ptsToU64 (((rb0.sp - 0x60#64) - 0x28#64) + 16#64) .full 0#64) ⊢
          FrcBufOwn m ((rb0.sp - 0x60#64) - 0x28#64) [] 0 := by
        rw [ptsToU64_pair_eq]
        exact Entails.trans (by sep_perm) (frcBufOwn_init m hbuf_al hbuf_bnd)
      have hframe_pack :
          (ptsTo (rb0.sp - 0x60#64) .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
           ptsToU64 ((rb0.sp - 0x60#64) + 0x10#64) .full rb0.x28 ∗
           ptsToUninit ((rb0.sp - 0x60#64) + 0x18#64) 8 ∗
           ptsTo ((rb0.sp - 0x60#64) + 0x20#64) .full
             (Arm64.leBytes64 rb0.x26 ++ Arm64.leBytes64 rb0.x25) ∗
           ptsTo ((rb0.sp - 0x60#64) + 0x30#64) .full
             (Arm64.leBytes64 rb0.x24 ++ Arm64.leBytes64 rb0.x23) ∗
           ptsTo ((rb0.sp - 0x60#64) + 0x40#64) .full
             (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
           ptsTo ((rb0.sp - 0x60#64) + 0x50#64) .full
             (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19)) =
          DispatchSavedFrame rb0.sp rb0 := rfl
      sym_branch hbr_ncmds
      · -- Taken (`cbz w23, 0xf4`): `n_cmds = 0`!
        have hn0 : (CmdPure.decodeU32le b0 b1 b2 b3).toNat = 0 := by bv_solve
        have hcount0 : CmdPure.parseCmdCount (CmdPure.decodeU32le b0 b1 b2 b3).toNat rest =
            some ([], (b0 :: b1 :: b2 :: b3 :: rest).drop 4) := by
          simp [hn0, CmdPure.parseCmdCount]
        refine with_cur_regs fun rb_p hrb_p => ?_
        refine Reaches.mono_pre ?_
          (dispatch_postloop_at_0xf4 m StateInv StepOk StepReject hctx_disp hctx_m hpl.ven_free
            dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops ctxPtr st0 st0 4 [] [] 0 phys0 slots0
            subCap hsub_free rb0 rb_p hsp0 hsp_bnd (by rw [hrb_p]; exact hsp1_eq)
            (by rw [hrb_p]) (by rw [hrb_p]) (by rw [hrb_p])
            (by rw [hrb_p, hx1]; exact hlen_sub4)
            (by rw [hrb_p]; exact hu0.of_same) hin_lt hge4 hmax63 (Nat.zero_le _)
            hcount0 (FrcDispatchTrace.nil st0 []))
        rw [hx0, hx1, hlen_sub4]
        dsimp only [fullCtx]
        sep_rw [← hin_split, hframe_pack]
        sep_apply hbuf_init
        sep_apply hrd_init
        sep_perm
      · -- Fallthrough: `n_cmds > 0` -> setup loop regs `+0x48 .. +0x60` and enter `+0x64`
        have hn_pos : 0 < (CmdPure.decodeU32le b0 b1 b2 b3).toNat := by bv_solve
        sym_steps to 0x64
        let nCmds := (CmdPure.decodeU32le b0 b1 b2 b3).toNat
        have hcount_init : CmdPure.parseCmdCount 0 rest =
            some ([], (b0 :: b1 :: b2 :: b3 :: rest).drop 4) := by
          simp [CmdPure.parseCmdCount]
        refine with_cur_regs fun rb_l hrb_l => ?_
        refine Reaches.mono_pre ?_
          (dispatch_cmd_loop_at_0x64 m StateInv StepOk StepReject BudgetInv handlerStackNeed
            hpl dq inBase b0 b1 b2 b3 rest maxOut opsPtr ops ctxPtr st0 hhandlers rb0
            hsp0 hsp_bnd hin_lt hin_bnd hmax63 hops_lt
            (nCmds - 1) [] 4 st0 [] 0 phys0 slots0 rb_l
            (by simp; omega) hge4 (Nat.zero_le _) hbud_init
            hcount_init (FrcDispatchTrace.nil st0 [])
            (by rw [hrb_l]; exact hsp1_eq) (by rw [hrb_l])
            (by rw [hrb_l]; exact hx5) (by rw [hrb_l]; exact hx4)
            (by rw [hrb_l]; exact hx3) (by rw [hrb_l]; exact hx2)
            (by rw [hrb_l]; bv_solve) (by rw [hrb_l]) (by rw [hrb_l])
            (by rw [hrb_l]; dsimp only []; decide)
            (by rw [hrb_l]; exact hu0.of_same))
        rw [hx0, hx1, hlen_sub4]
        sep_rw [← hin_split, hframe_pack]
        sep_apply hbuf_init
        sep_apply hrd_init
        sep_perm
    | [] | [_] | [_, _] | [_, _, _] => simp at hge4
  · -- Fallthrough (`inBytes.length < 4`): immediate `mov w0, #1; ret`!
    have hlt4 : inBytes.length < 4 := by rw [hx1] at hbr_len; bv_solve
    have hrej : FrcDispatchReject ops StepOk StepReject st0 inBytes :=
      Or.inl (parseCountedScript_none_of_short hlt4)
    sym_steps to 0x0c
    sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_ (sepExists_intro _ st0)
    refine Entails.trans ?_ (sepExists_intro _ phys0)
    refine Entails.trans ?_ (sepExists_intro _ slots0)
    have hret1 : ((1#64 : BitVec 64).truncate 32) = 1#32 := by decide
    sep_frame
    refine Entails.trans ?_ (sepOr_intro_right _ _)
    exact pure_sepConj_intro_left ⟨hret1, hrej⟩ (by sep_frame)

/-- Symbol-addressed `@[fn_spec "frc_cmd_dispatch"]` soundness theorem for `frc_cmd_dispatch`. -/
@[fn_spec "frc_cmd_dispatch"]
public theorem frc_cmd_dispatch_sym_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx : SepProp} [SepPersistent handlerCtx]
    (hpl : FrcCmdDispatchPlacement pl)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ) (phys0 slots0 : Nat)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase inBytes off ctxPtr st cmd outBytes outCap maxOut phys slots)) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_dispatch")
      (FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx)
      (frcCmdDispatchSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
        dq inBase inBytes maxOut opsPtr ops ctxPtr st0 phys0 slots0) := by
  rw [hpl.sym_dispatch]
  exact frc_cmd_dispatch_atom_ok m StateInv StepOk StepReject BudgetInv handlerStackNeed
    hpl dq inBase inBytes maxOut opsPtr ops ctxPtr st0 phys0 slots0 hhandlers

/-- Context-weakening convenience wrapper for `frc_cmd_dispatch_sym_ok`. -/
public theorem frc_cmd_dispatch_in_ctx
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {σ : Type}
    (m : MallocngIface onExit pl)
    (StateInv : BitVec 64 → σ → SepProp)
    (StepOk : σ → Cmd → List (BitVec 8) → σ → List (BitVec 8) → Prop)
    (StepReject : σ → Cmd → List (BitVec 8) → Prop)
    (BudgetInv : σ → List (BitVec 8) → Nat → Nat → Nat → Nat → Prop)
    (handlerStackNeed : Nat)
    {handlerCtx ctx : SepProp} [SepPersistent handlerCtx] [SepPersistent ctx]
    (hpl : FrcCmdDispatchPlacement pl)
    (hctx : ctx ⊢ FrcCmdDispatchCtx pl ∗ m.Ctx ∗ handlerCtx)
    (dq : Dfrac) (inBase : BitVec 64) (inBytes : List (BitVec 8))
    (maxOut : Nat) (opsPtr : BitVec 64) (ops : List FrcCmdOpEntry)
    (ctxPtr : BitVec 64) (st0 : σ) (phys0 slots0 : Nat)
    (hhandlers : ∀ (e : FrcCmdOpEntry) (cmd : Cmd) (off : Nat) (st : σ)
        (outBytes : List (BitVec 8)) (outCap phys slots : Nat),
      findCmdOp ops cmd.op = some e →
      e.minArgs.toNat ≤ cmd.args.length →
      cmd.args.length ≤ e.maxArgs.toNat →
      e.handler ≠ 0#64 →
      AbiCallOk onExit e.handler handlerCtx
        (frcCmdHandlerSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
          dq inBase inBytes off ctxPtr st cmd outBytes outCap maxOut phys slots)) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_dispatch") ctx
      (frcCmdDispatchSpec m StateInv StepOk StepReject BudgetInv handlerStackNeed
        dq inBase inBytes maxOut opsPtr ops ctxPtr st0 phys0 slots0) :=
  AbiCallOk.mono_ctx hctx
    (frc_cmd_dispatch_sym_ok m StateInv StepOk StepReject BudgetInv handlerStackNeed
      hpl dq inBase inBytes maxOut opsPtr ops ctxPtr st0 phys0 slots0 hhandlers)

end VerifiedLibraries.FrcCli
