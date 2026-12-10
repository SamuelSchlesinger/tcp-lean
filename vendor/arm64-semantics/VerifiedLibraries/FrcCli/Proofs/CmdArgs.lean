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
public import VerifiedLibraries.Mallocng.Proofs.Iface
import VerifiedLibraries.FrcCli.Proofs.RuntimeDeps
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy

/-!
# Command-Parser & Typed-Argument Extractor Proofs (`VerifiedLibraries.FrcCli.Proofs.CmdArgs`)

Verifies the four command-parsing and typed-argument extraction routines from
`Implementation/frc_cmd_helpers.c`:
1. `frc_cmd_parse_nextAtom` (`@[fn_spec "frc_cmd_parse_next"]`, `stackNeed = 0`): parses one
   `op:u8, nargs:u8, nargs x (len:u32le, bytes)` record from `struct frc_cmd_reader` into
   `struct frc_cmd`, matching `CmdPure.parseCmdOne`.
2. `frc_cmd_arg_i32leAtom` (`@[fn_spec "frc_cmd_arg_i32le"]`, `stackNeed = 0`): extracts a
   4-byte little-endian `int32_t` argument matching `CmdPure.decodeArgI32le`.
3. `frc_cmd_arg_opt_u32leAtom` (`@[fn_spec "frc_cmd_arg_opt_u32le"]`, `stackNeed = 0`): extracts
   a tagged optional `u32le` argument matching `CmdPure.decodeArgOptU32le`.
4. `frc_cmd_arg_cstrAtom` (`@[fn_spec "frc_cmd_arg_cstr"]`, `stackNeed = 64 + m.mallocStackNeed`):
   validates a NUL-free argument and copies it into a newly `malloc`ed NUL-terminated C string
   matching `CmdPure.decodeArgCstr`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open Specs.Codec.CmdCli
open VerifiedLibraries.Mallocng

/-! ## 1. Pure Wire-Offset & Argument-Slice Helpers -/

/-- Total wire byte length of `args` encoded as `len:u32le || bytes` frames. -/
@[expose] public def cmdArgsWireLen : List (List (BitVec 8)) → Nat
  | [] => 0
  | a :: rest => 4 + a.length + cmdArgsWireLen rest

/-- Byte offsets within the input buffer of each argument payload starting from `startOff`
    (the byte immediately after `[op, nargs]`). -/
@[expose] public def cmdArgOffsets (startOff : Nat) : List (List (BitVec 8)) → List Nat
  | [] => []
  | a :: rest => (startOff + 4) :: cmdArgOffsets (startOff + 4 + a.length) rest

/-- Pointer array `c->arg[0..nargs)` produced by `frc_cmd_parse_next` when parsing a command
    starting at `inBase + off`. -/
@[expose] public def cmdArgPtrs (inBase : BitVec 64) (off : Nat)
    (args : List (List (BitVec 8))) : List (BitVec 64) :=
  (cmdArgOffsets (off + 2) args).map fun o => inBase + BitVec.ofNat 64 o

@[simp] public theorem cmdArgsWireLen_nil : cmdArgsWireLen [] = 0 := rfl
@[simp] public theorem cmdArgsWireLen_cons (a : List (BitVec 8)) (rest : List (List (BitVec 8))) :
    cmdArgsWireLen (a :: rest) = 4 + a.length + cmdArgsWireLen rest := rfl

public theorem cmdArgsWireLen_append (xs ys : List (List (BitVec 8))) :
    cmdArgsWireLen (xs ++ ys) = cmdArgsWireLen xs + cmdArgsWireLen ys := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [ih]; omega

@[simp] public theorem cmdArgOffsets_length (startOff : Nat) (args : List (List (BitVec 8))) :
    (cmdArgOffsets startOff args).length = args.length := by
  induction args generalizing startOff with
  | nil => rfl
  | cons a rest ih => simp [cmdArgOffsets, ih]

@[simp] public theorem cmdArgPtrs_length (inBase : BitVec 64) (off : Nat)
    (args : List (List (BitVec 8))) :
    (cmdArgPtrs inBase off args).length = args.length := by
  simp [cmdArgPtrs]

public theorem cmdArgOffsets_append (startOff : Nat) (xs ys : List (List (BitVec 8))) :
    cmdArgOffsets startOff (xs ++ ys) =
      cmdArgOffsets startOff xs ++ cmdArgOffsets (startOff + cmdArgsWireLen xs) ys := by
  induction xs generalizing startOff with
  | nil => simp [cmdArgOffsets]
  | cons a rest ih =>
    simp only [List.cons_append, cmdArgOffsets, cmdArgsWireLen_cons]
    rw [ih (startOff + 4 + a.length)]
    simp only [Nat.add_assoc]

public theorem cmdArgPtrs_append (inBase : BitVec 64) (off : Nat)
    (xs ys : List (List (BitVec 8))) :
    cmdArgPtrs inBase off (xs ++ ys) =
      cmdArgPtrs inBase off xs ++
        (cmdArgOffsets (off + 2 + cmdArgsWireLen xs) ys).map (fun o => inBase + BitVec.ofNat 64 o) := by
  simp [cmdArgPtrs, cmdArgOffsets_append]

public theorem readArgs_length {k : Nat} {bs : List (BitVec 8)}
    {args : List (List (BitVec 8))} {rem : List (BitVec 8)}
    (h : readArgs k bs = some (args, rem)) :
    args.length = k := by
  induction k generalizing bs args rem with
  | zero =>
    simp [readArgs] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  | succ k ih =>
    simp only [readArgs, bind, Option.bind] at h
    cases hf : readFrame bs with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨a, bs1⟩
      simp only [hf] at h
      cases hr : readArgs k bs1 with
      | none => simp [hr] at h
      | some q =>
        rcases q with ⟨args', bs2⟩
        simp only [hr, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [ih hr]

public theorem readArgs_offsets {k : Nat} {inBytes : List (BitVec 8)} {startOff : Nat}
    {args : List (List (BitVec 8))} {rem : List (BitVec 8)}
    (hstart : startOff ≤ inBytes.length)
    (h : readArgs k (inBytes.drop startOff) = some (args, rem)) :
    startOff + cmdArgsWireLen args ≤ inBytes.length ∧
    inBytes.drop (startOff + cmdArgsWireLen args) = rem ∧
    (∀ i (hi : i < args.length),
      let o := (cmdArgOffsets startOff args)[i]'(by simp [hi])
      o + (args[i]'hi).length ≤ startOff + cmdArgsWireLen args ∧
      (inBytes.drop o).take (args[i]'hi).length = args[i]'hi) ∧
    (∀ a ∈ args, a.length < 2 ^ 32) := by
  induction k generalizing startOff args rem with
  | zero =>
    simp only [readArgs, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨by simp [hstart], by simp, ?_, ?_⟩
    · intro i hi; cases hi
    · intro a ha; cases ha
  | succ k ih =>
    simp only [readArgs, bind, Option.bind] at h
    cases hf : readFrame (inBytes.drop startOff) with
    | none => simp [hf] at h
    | some p =>
      rcases p with ⟨a, bs1⟩
      simp only [hf] at h
      cases hr : readArgs k bs1 with
      | none => simp [hr] at h
      | some q =>
        rcases q with ⟨args', bs2⟩
        simp only [hr, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        cases hd : inBytes.drop startOff with
        | nil => simp [hd, readFrame] at hf
        | cons b0 r0 =>
          cases r0 with
          | nil => simp [hd, readFrame] at hf
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [hd, readFrame] at hf
            | cons b2 r2 =>
              cases r2 with
              | nil => simp [hd, readFrame] at hf
              | cons b3 rest =>
                simp only [hd, readFrame] at hf
                split at hf
                · rename_i hle
                  simp only [Option.some.injEq, Prod.mk.injEq] at hf
                  rcases hf with ⟨rfl, rfl⟩
                  have hdlen : (inBytes.drop startOff).length = rest.length + 4 := by
                    rw [hd]; simp
                  have hrest_eq : rest = inBytes.drop (startOff + 4) := by
                    have hdrop4 : inBytes.drop (startOff + 4) = (inBytes.drop startOff).drop 4 := by
                      rw [List.drop_drop, Nat.add_comm]
                    rw [hdrop4, hd]; rfl
                  have hn_lt : b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat < 2 ^ 32 := by
                    have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega
                  generalize hn_def :
                    b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat = n
                    at hle hr hn_lt ⊢
                  have ha_len : (rest.take n).length = n := List.length_take_of_le hle
                  have hnext_le : startOff + 4 + n ≤ inBytes.length := by
                    simp only [List.length_drop] at hdlen; omega
                  have hbs1_eq : rest.drop n = inBytes.drop (startOff + 4 + n) := by
                    rw [hrest_eq, List.drop_drop, Nat.add_comm]
                  rw [hbs1_eq] at hr
                  obtain ⟨hbnd_as, hrem_as, hoffs_as, hlt_as⟩ := ih hnext_le hr
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · simp only [cmdArgsWireLen_cons, ha_len]; omega
                  · simp only [cmdArgsWireLen_cons, ha_len, ← Nat.add_assoc]; exact hrem_as
                  · intro i hi
                    cases i with
                    | zero =>
                      simp only [cmdArgOffsets, List.getElem_cons_zero, cmdArgsWireLen_cons, ha_len]
                      refine ⟨by omega, ?_⟩
                      rw [← hrest_eq]
                    | succ j =>
                      have hj : j < args'.length := Nat.lt_of_succ_lt_succ hi
                      simp only [cmdArgOffsets, List.getElem_cons_succ, cmdArgsWireLen_cons, ha_len]
                      obtain ⟨ho_le, ho_eq⟩ := hoffs_as j hj
                      refine ⟨by omega, ?_⟩
                      simpa [Nat.add_assoc] using ho_eq
                  · intro x hx
                    rcases List.mem_cons.mp hx with rfl | hx'
                    · rw [ha_len]; exact hn_lt
                    · exact hlt_as x hx'
                · simp at hf

public theorem parseCmdOne_offsets {inBytes : List (BitVec 8)} {off : Nat}
    {cmd : Cmd} {rem : List (BitVec 8)}
    (hoff : off ≤ inBytes.length)
    (h : CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem)) :
    cmd.args.length < 256 ∧
    off + 2 + cmdArgsWireLen cmd.args ≤ inBytes.length ∧
    inBytes.drop (off + 2 + cmdArgsWireLen cmd.args) = rem ∧
    (∀ i (hi : i < cmd.args.length),
      let o := (cmdArgOffsets (off + 2) cmd.args)[i]'(by simp [hi])
      o + (cmd.args[i]'hi).length ≤ off + 2 + cmdArgsWireLen cmd.args ∧
      (inBytes.drop o).take (cmd.args[i]'hi).length = cmd.args[i]'hi) ∧
    (∀ a ∈ cmd.args, a.length < 2 ^ 32) := by
  cases hd : inBytes.drop off with
  | nil => simp [hd, CmdPure.parseCmdOne] at h
  | cons op r0 =>
    cases r0 with
    | nil => simp [hd, CmdPure.parseCmdOne] at h
    | cons nargs rest =>
      simp only [hd, CmdPure.parseCmdOne, bind, Option.bind] at h
      cases hr : readArgs nargs.toNat rest with
      | none => simp [hr] at h
      | some p =>
        rcases p with ⟨args, rem'⟩
        simp only [hr, Pure.pure, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hlen_drop : (inBytes.drop off).length = rest.length + 2 := by rw [hd]; simp
        have hoff2 : off + 2 ≤ inBytes.length := by simp only [List.length_drop] at hlen_drop; omega
        have hrest_eq : rest = inBytes.drop (off + 2) := by
          have : inBytes.drop (off + 2) = (inBytes.drop off).drop 2 := by
            rw [List.drop_drop, Nat.add_comm]
          rw [this, hd]; rfl
        rw [hrest_eq] at hr
        have hlen := readArgs_length hr
        obtain ⟨hbnd, hrem, hoffs, hlt⟩ := readArgs_offsets hoff2 hr
        exact ⟨by rw [hlen]; exact nargs.isLt, hbnd, hrem, hoffs, hlt⟩

/-! ## 2. Spatial Ownership Predicates (`FrcCmdReaderOwn`, `FrcCmdOwn`, `FrcCmdFullOwn`) -/

/-- Ownership of the 16-byte `struct frc_cmd_reader { p, n }` at `rdPtr` pointing at offset
    `off ≤ inLen` inside an input buffer starting at `inBase`. -/
@[expose] public def FrcCmdReaderOwn (rdPtr inBase : BitVec 64) (inLen off : Nat) : SepProp :=
  ⌜rdPtr.toNat % 8 = 0 ∧ rdPtr.toNat + 16 ≤ 2 ^ 64 ∧
    off ≤ inLen ∧ inLen < 2 ^ 64 ∧ inBase.toNat + inLen ≤ 2 ^ 64⌝ ∗
  ptsToU64 rdPtr .full (inBase + BitVec.ofNat 64 off) ∗
  ptsToU64 (rdPtr + 8#64) .full (BitVec.ofNat 64 (inLen - off))

/-- Pure well-formedness invariant for `struct frc_cmd` at `cmdPtr`. -/
@[expose] public def FrcCmdWf (cmdPtr : BitVec 64)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) : Prop :=
  cmdPtr.toNat % 8 = 0 ∧
  cmdPtr.toNat + 4088 ≤ 2 ^ 64 ∧
  argPtrs.length = args.length ∧
  args.length < 256 ∧
  ∀ k (hk : k < args.length),
    (argPtrs.getD k 0#64).toNat + (args[k]'hk).length ≤ 2 ^ 64 ∧
    (args[k]'hk).length < 2 ^ 64

/-- Read/write ownership of the initialized fields of `struct frc_cmd` at `cmdPtr` (`op`,
    `nargs = args.length < 256`, `arg[0..nargs)`, and `len[0..nargs)`). Parameterized by `dq`
    so read-only command handlers and `frc_cmd_arg_*` can share `cmdPtr` at any fraction. -/
@[expose] public def FrcCmdOwn (cmdPtr : BitVec 64) (dq : Dfrac)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) : SepProp :=
  ⌜FrcCmdWf cmdPtr argPtrs args⌝ ∗
  ptsToU32 cmdPtr dq (op.zeroExtend 32) ∗
  ptsToU32 (cmdPtr + 4#64) dq (BitVec.ofNat 32 args.length) ∗
  PtsToU64Array (cmdPtr + 8#64) dq argPtrs ∗
  PtsToU64Array (cmdPtr + 0x800#64) dq (args.map fun bs => BitVec.ofNat 64 bs.length)

public instance instSepPersistentFrcCmdOwn (cmdPtr : BitVec 64) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    SepPersistent (FrcCmdOwn cmdPtr .discarded op argPtrs args) := by
  unfold FrcCmdOwn
  infer_instance

/-- Full 4088-byte ownership of `struct frc_cmd` at `cmdPtr`: `FrcCmdOwn cmdPtr .full ...` plus
    the uninitialized tails `arg[nargs..255)` and `len[nargs..255)`. Reclaims cleanly back to
    `ptsToUninit cmdPtr 4088` via `frcCmdFullOwn_to_uninit` for stack-slot reuse across iterations
    of `frc_cmd_dispatch`. -/
@[expose] public def FrcCmdFullOwn (cmdPtr : BitVec 64)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) : SepProp :=
  FrcCmdOwn cmdPtr .full op argPtrs args ∗
  ptsToUninit (cmdPtr + BitVec.ofNat 64 (8 + 8 * args.length)) (8 * (255 - args.length)) ∗
  ptsToUninit (cmdPtr + BitVec.ofNat 64 (2048 + 8 * args.length)) (8 * (255 - args.length))

/-- Optional slice ownership for argument `i` of a command (`ptsTo argPtrs[i] dq args[i]` when
    `i < args.length`, `emp` otherwise). -/
@[expose] public def FrcCmdArgSliceOpt (dq : Dfrac) (argPtrs : List (BitVec 64))
    (args : List (List (BitVec 8))) (i : Nat) : SepProp :=
  if hi : i < args.length then
    ptsTo (argPtrs.getD i 0#64) dq (args[i]'hi)
  else
    emp

/-- Separating conjunction of all argument byte slices `ptsTo argPtrs[k] dq args[k]`. -/
@[expose] public def FrcCmdArgBytes (dq : Dfrac) :
    List (BitVec 64) → List (List (BitVec 8)) → SepProp
  | p :: ps, bs :: bss => ptsTo p dq bs ∗ FrcCmdArgBytes dq ps bss
  | _, _ => emp

public instance instSepPersistentFrcCmdArgBytes (argPtrs : List (BitVec 64))
    (args : List (List (BitVec 8))) :
    SepPersistent (FrcCmdArgBytes .discarded argPtrs args) := by
  induction argPtrs generalizing args with
  | nil => unfold FrcCmdArgBytes; infer_instance
  | cons p ps ih =>
    cases args with
    | nil => unfold FrcCmdArgBytes; infer_instance
    | cons bs bss =>
      unfold FrcCmdArgBytes
      have _ := ih bss
      infer_instance

/-- Optional 8-byte uninitialized output slot (`emp` when `ptr = 0#64`, `ptsToUninit ptr 8`
    otherwise), used for nullable `size_t *out_len` in `frc_cmd_arg_cstr`. -/
@[expose] public def FrcOptOutU64Uninit (ptr : BitVec 64) : SepProp :=
  if ptr = 0#64 then emp else ptsToUninit ptr 8

/-- Optional 8-byte initialized output slot (`emp` when `ptr = 0#64`, `ptsToU64 ptr .full v`
    otherwise), used for nullable `size_t *out_len` in `frc_cmd_arg_cstr`. -/
@[expose] public def FrcOptOutU64 (ptr : BitVec 64) (v : BitVec 64) : SepProp :=
  if ptr = 0#64 then emp else ptsToU64 ptr .full v

/-! ### Reclamation & Focusing Lemmas -/

private theorem ptsToU64_pair_eq (addr : BitVec 64) (dq : Dfrac) (v1 v2 : BitVec 64) :
    (ptsToU64 addr dq v1 ∗ ptsToU64 (addr + 8#64) dq v2) =
      ptsTo addr dq (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) := by
  unfold ptsToU64
  have h16 : (Arm64.leBytes64 v1).length + (Arm64.leBytes64 v2).length ≤ 2 ^ 64 := by
    simp [Arm64.leBytes64]
  rw [ptsTo_append (addr := addr) (dq := dq) (bs1 := Arm64.leBytes64 v1) (bs2 := Arm64.leBytes64 v2) h16]
  rfl

private theorem ptsToU64_to_uninit_local (addr : BitVec 64) (v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  unfold ptsToU64
  exact ptsTo_uninit_of_full addr (Arm64.leBytes64 v)

private theorem ptsToU32_to_uninit_local (addr : BitVec 64) (v : BitVec 32) :
    ptsToU32 addr .full v ⊢ |==> ptsToUninit addr 4 := by
  unfold ptsToU32
  exact ptsTo_uninit_of_full addr (Arm64.leBytes32 v)

private theorem bupd_sep_combine {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  have s1 : (P1 ∗ P2) ⊢ |==> (Q1 ∗ P2) :=
    Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2)
  have s2 : (Q1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
    Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2)
  exact Entails.trans s1 (bupd_bind s2)

private theorem bupd_lift_right (L : SepProp) {P Q : SepProp} (h : P ⊢ |==> Q) :
    (L ∗ P) ⊢ |==> (L ∗ Q) :=
  Entails.trans (sepConj_mono_right L h) (bupd_frame_l L Q)

private theorem ptsToU64ArrayAt_to_uninit (base : BitVec 64) (startIdx : Nat)
    (xs : List (BitVec 64)) (hbound : 8 * xs.length ≤ 2 ^ 64) :
    PtsToArrayAt (fun i => base + BitVec.ofNat 64 (8 * i)) .full Arm64.leBytes64 startIdx xs ⊢
      |==> ptsToUninit (base + BitVec.ofNat 64 (8 * startIdx)) (8 * xs.length) := by
  induction xs generalizing startIdx with
  | nil =>
    simp only [PtsToArrayAt, List.length_nil, Nat.mul_zero, ptsToUninit_zero]
    exact bupd_intro emp
  | cons x rest ih =>
    simp only [PtsToArrayAt, List.length_cons]
    have hrest_bnd : 8 * rest.length ≤ 2 ^ 64 := by simp only [List.length_cons] at hbound; omega
    have h1 : ptsTo (base + BitVec.ofNat 64 (8 * startIdx)) .full (Arm64.leBytes64 x) ⊢
        |==> ptsToUninit (base + BitVec.ofNat 64 (8 * startIdx)) 8 :=
      ptsTo_uninit_of_full _ (Arm64.leBytes64 x)
    have h2 := ih (startIdx + 1) hrest_bnd
    refine Entails.trans (bupd_sep_combine h1 h2) (bupd_mono ?_)
    have hadj : base + BitVec.ofNat 64 (8 * startIdx) + BitVec.ofNat 64 8 =
        base + BitVec.ofNat 64 (8 * (startIdx + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hlen : 8 + 8 * rest.length = 8 * (rest.length + 1) := by omega
    rw [← hlen]
    exact ptsToUninit_coalesce_entails hadj

private theorem ptsToU64Array_to_uninit (base : BitVec 64) (xs : List (BitVec 64))
    (hbound : 8 * xs.length ≤ 2 ^ 64) :
    PtsToU64Array base .full xs ⊢ |==> ptsToUninit base (8 * xs.length) := by
  have h := ptsToU64ArrayAt_to_uninit base 0 xs hbound
  simpa only [PtsToU64Array, PtsToArray, Nat.mul_zero, array_bv64_ofNat_zero, BitVec.add_zero] using h

private theorem ptsToU64ArrayAt_snoc (base : BitVec 64) (dq : Dfrac) (startIdx : Nat)
    (xs : List (BitVec 64)) (x : BitVec 64) :
    (PtsToArrayAt (fun i => base + BitVec.ofNat 64 (8 * i)) dq Arm64.leBytes64 startIdx xs ∗
      ptsToU64 (base + BitVec.ofNat 64 (8 * (startIdx + xs.length))) dq x) =
      PtsToArrayAt (fun i => base + BitVec.ofNat 64 (8 * i)) dq Arm64.leBytes64 startIdx (xs ++ [x]) := by
  induction xs generalizing startIdx with
  | nil =>
    simp only [PtsToArrayAt, List.nil_append, List.length_nil, Nat.add_zero, emp_sepConj,
      sepConj_emp, ptsToU64]
  | cons a rest ih =>
    simp only [PtsToArrayAt, List.cons_append, List.length_cons]
    have hidx : startIdx + (rest.length + 1) = (startIdx + 1) + rest.length := by omega
    rw [hidx, sepConj_assoc, ih (startIdx + 1)]

private theorem ptsToU64Array_snoc (base : BitVec 64) (dq : Dfrac)
    (xs : List (BitVec 64)) (x : BitVec 64) :
    (PtsToU64Array base dq xs ∗ ptsToU64 (base + BitVec.ofNat 64 (8 * xs.length)) dq x) =
      PtsToU64Array base dq (xs ++ [x]) := by
  have h := ptsToU64ArrayAt_snoc base dq 0 xs x
  simpa only [PtsToU64Array, PtsToArray, Nat.zero_add] using h

/-- Reclaim `FrcCmdReaderOwn` back to `ptsToUninit rdPtr 16` via `|==>`. -/
public theorem frcCmdReaderOwn_to_uninit (rdPtr inBase : BitVec 64) (inLen off : Nat) :
    FrcCmdReaderOwn rdPtr inBase inLen off ⊢ |==> ptsToUninit rdPtr 16 := by
  unfold FrcCmdReaderOwn
  apply pure_sepConj_elim_left
  intro _
  refine Entails.trans (bupd_sep_combine (ptsToU64_to_uninit_local rdPtr _)
    (ptsToU64_to_uninit_local (rdPtr + 8#64) _)) (bupd_mono ?_)
  exact ptsToUninit_coalesce_entails (by rfl : rdPtr + BitVec.ofNat 64 8 = rdPtr + 8#64)

private theorem cmdPartial_to_uninit (cmdPtr : BitVec 64) (op : BitVec 8) (nargs : Nat)
    (donePtrs doneLens : List (BitVec 64))
    (hlenP : donePtrs.length ≤ 255) (hlenL : doneLens.length = donePtrs.length) :
    (ptsToU32 cmdPtr .full (op.zeroExtend 32) ∗
      ptsToU32 (cmdPtr + 4#64) .full (BitVec.ofNat 32 nargs) ∗
      PtsToU64Array (cmdPtr + 8#64) .full donePtrs ∗
      ptsToUninit (cmdPtr + BitVec.ofNat 64 (8 + 8 * donePtrs.length)) (8 * (255 - donePtrs.length)) ∗
      PtsToU64Array (cmdPtr + 0x800#64) .full doneLens ∗
      ptsToUninit (cmdPtr + BitVec.ofNat 64 (2048 + 8 * donePtrs.length)) (8 * (255 - donePtrs.length))) ⊢
      |==> ptsToUninit cmdPtr 4088 := by
  have h1 : (ptsToU32 cmdPtr .full (op.zeroExtend 32) ∗
      ptsToU32 (cmdPtr + 4#64) .full (BitVec.ofNat 32 nargs)) ⊢ |==> ptsToUninit cmdPtr 8 := by
    refine Entails.trans (bupd_sep_combine (ptsToU32_to_uninit_local _ _)
      (ptsToU32_to_uninit_local _ _)) (bupd_mono ?_)
    exact ptsToUninit_coalesce_entails (by rfl : cmdPtr + BitVec.ofNat 64 4 = cmdPtr + 4#64)
  have h2 : (PtsToU64Array (cmdPtr + 8#64) .full donePtrs ∗
      ptsToUninit (cmdPtr + BitVec.ofNat 64 (8 + 8 * donePtrs.length)) (8 * (255 - donePtrs.length))) ⊢
      |==> ptsToUninit (cmdPtr + 8#64) 2040 := by
    refine Entails.trans
      (bupd_sep_combine (ptsToU64Array_to_uninit (cmdPtr + 8#64) donePtrs (by omega)) (bupd_intro _))
      (bupd_mono ?_)
    have hadj : cmdPtr + 8#64 + BitVec.ofNat 64 (8 * donePtrs.length) =
        cmdPtr + BitVec.ofNat 64 (8 + 8 * donePtrs.length) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsum : 8 * donePtrs.length + 8 * (255 - donePtrs.length) = 2040 := by omega
    rw [← hsum]
    exact ptsToUninit_coalesce_entails hadj
  have h3 : (PtsToU64Array (cmdPtr + 0x800#64) .full doneLens ∗
      ptsToUninit (cmdPtr + BitVec.ofNat 64 (2048 + 8 * donePtrs.length)) (8 * (255 - donePtrs.length))) ⊢
      |==> ptsToUninit (cmdPtr + 0x800#64) 2040 := by
    refine Entails.trans
      (bupd_sep_combine (ptsToU64Array_to_uninit (cmdPtr + 0x800#64) doneLens (by omega)) (bupd_intro _))
      (bupd_mono ?_)
    have hadj : cmdPtr + 0x800#64 + BitVec.ofNat 64 (8 * doneLens.length) =
        cmdPtr + BitVec.ofNat 64 (2048 + 8 * donePtrs.length) := by
      rw [hlenL, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsum : 8 * doneLens.length + 8 * (255 - donePtrs.length) = 2040 := by omega
    rw [← hsum]
    exact ptsToUninit_coalesce_entails hadj
  have h12 : ((ptsToU32 cmdPtr .full (op.zeroExtend 32) ∗
      ptsToU32 (cmdPtr + 4#64) .full (BitVec.ofNat 32 nargs)) ∗
      (PtsToU64Array (cmdPtr + 8#64) .full donePtrs ∗
        ptsToUninit (cmdPtr + BitVec.ofNat 64 (8 + 8 * donePtrs.length)) (8 * (255 - donePtrs.length)))) ⊢
      |==> ptsToUninit cmdPtr 2048 := by
    refine Entails.trans (bupd_sep_combine h1 h2) (bupd_mono ?_)
    exact ptsToUninit_coalesce_entails (by rfl : cmdPtr + BitVec.ofNat 64 8 = cmdPtr + 8#64)
  have h123 := bupd_sep_combine h12 h3
  refine Entails.trans (by sep_perm) (Entails.trans h123 (bupd_mono ?_))
  exact ptsToUninit_coalesce_entails (by rfl : cmdPtr + BitVec.ofNat 64 2048 = cmdPtr + 0x800#64)

/-- Reclaim full 4088-byte `FrcCmdFullOwn` back to `ptsToUninit cmdPtr 4088` via `|==>` so
    `frc_cmd_dispatch` can reuse the same stack-allocated `struct frc_cmd` across iterations. -/
public theorem frcCmdFullOwn_to_uninit (cmdPtr : BitVec 64)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    FrcCmdFullOwn cmdPtr op argPtrs args ⊢ |==> ptsToUninit cmdPtr 4088 := by
  unfold FrcCmdFullOwn FrcCmdOwn
  rw [sepConj_assoc]
  apply pure_sepConj_elim_left
  intro hwf
  obtain ⟨_, _, hlen_p, hlt256, _⟩ := hwf
  refine Entails.trans ?_
    (cmdPartial_to_uninit cmdPtr op args.length argPtrs
      (args.map fun bs => BitVec.ofNat 64 bs.length) (by omega) (by simp [hlen_p]))
  rw [hlen_p]
  sep_perm

/-- Extract argument `i`'s byte slice from `ptsTo inBase dq inBytes` (arbitrary `dq : Dfrac`)
    when `parseCmdOne (inBytes.drop off) = some (cmd, rem)`. -/
public theorem ptsTo_focus_cmdArg {inBase : BitVec 64} {dq : Dfrac}
    {inBytes : List (BitVec 8)} {off : Nat} {cmd : Cmd} {rem : List (BitVec 8)}
    (hoff : off ≤ inBytes.length) (hlen64 : inBytes.length ≤ 2 ^ 64)
    (hparse : CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem))
    {i : Nat} (hi : i < cmd.args.length) :
    let o := (cmdArgOffsets (off + 2) cmd.args)[i]'(by simp [hi])
    let argPtr := (cmdArgPtrs inBase off cmd.args)[i]'(by simp [hi])
    ptsTo inBase dq inBytes =
      (ptsTo inBase dq (inBytes.take o) ∗
        ptsTo argPtr dq (cmd.args[i]'hi) ∗
        ptsTo (inBase + BitVec.ofNat 64 (o + (cmd.args[i]'hi).length)) dq
          (inBytes.drop (o + (cmd.args[i]'hi).length))) := by
  obtain ⟨_, hwire, _, hoffs, _⟩ := parseCmdOne_offsets hoff hparse
  obtain ⟨ho_le, ho_eq⟩ := hoffs i hi
  intro o argPtr
  have hargPtr : argPtr = inBase + BitVec.ofNat 64 o := by
    simp only [argPtr, cmdArgPtrs, List.getElem_map, o]
  have hsplit := ptsTo_split_three_eq (base := inBase) (dq := dq) (bs := inBytes) (off := o)
    (len := (cmd.args[i]'hi).length) (by omega) hlen64
  rw [hargPtr]
  rwa [ho_eq] at hsplit

/-- Persistent `.discarded` corollary: derive `FrcCmdArgSliceOpt .discarded ... i` directly from
    `ptsTo inBase .discarded inBytes` without splitting. -/
public theorem ptsTo_discarded_cmdArgSliceOpt {inBase : BitVec 64}
    {inBytes : List (BitVec 8)} {off : Nat} {cmd : Cmd} {rem : List (BitVec 8)}
    (hoff : off ≤ inBytes.length) (hlen64 : inBytes.length ≤ 2 ^ 64)
    (hparse : CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem)) (i : Nat) :
    ptsTo inBase .discarded inBytes ⊢
      FrcCmdArgSliceOpt .discarded (cmdArgPtrs inBase off cmd.args) cmd.args i := by
  unfold FrcCmdArgSliceOpt
  by_cases hi : i < cmd.args.length
  · rw [dite_eq_left hi]
    obtain ⟨_, hwire, _, hoffs, _⟩ := parseCmdOne_offsets hoff hparse
    obtain ⟨ho_le, ho_eq⟩ := hoffs i hi
    have hgetD : (cmdArgPtrs inBase off cmd.args).getD i 0#64 =
        inBase + BitVec.ofNat 64 ((cmdArgOffsets (off + 2) cmd.args)[i]'(by simp [hi])) := by
      simp [List.getD_eq_getElem?_getD, hi, cmdArgPtrs]
    rw [hgetD, ← ho_eq]
    exact ptsTo_discarded_subslice (base := inBase) (bs := inBytes) (by omega) hlen64
  · rw [dite_eq_right hi]
    exact Entails.trans (Entails.of_eq (sepConj_emp (ptsTo inBase .discarded inBytes)).symm)
      (sepConj_elim_right (ptsTo inBase .discarded inBytes) emp)

/-- Persistent `.discarded` corollary: derive all argument byte slices `FrcCmdArgBytes .discarded`
    directly from `ptsTo inBase .discarded inBytes`. -/
public theorem ptsTo_discarded_cmdArgBytes {inBase : BitVec 64}
    {inBytes : List (BitVec 8)} {off : Nat} {cmd : Cmd} {rem : List (BitVec 8)}
    (hoff : off ≤ inBytes.length) (hlen64 : inBytes.length ≤ 2 ^ 64)
    (hparse : CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem)) :
    ptsTo inBase .discarded inBytes ⊢
      FrcCmdArgBytes .discarded (cmdArgPtrs inBase off cmd.args) cmd.args := by
  obtain ⟨_, hwire, _, hoffs, _⟩ := parseCmdOne_offsets hoff hparse
  have haux : ∀ (ps : List (BitVec 64)) (argsList : List (List (BitVec 8))),
      (∀ k (hk : k < argsList.length), ∃ (hp : k < ps.length),
        ptsTo inBase .discarded inBytes ⊢ ptsTo (ps[k]'hp) .discarded (argsList[k]'hk)) →
      ptsTo inBase .discarded inBytes ⊢ FrcCmdArgBytes .discarded ps argsList := by
    intro ps argsList
    induction argsList generalizing ps with
    | nil =>
      intro _
      cases ps <;> simp only [FrcCmdArgBytes] <;>
        exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_elim_right _ emp)
    | cons a rest ih =>
      intro hall
      obtain ⟨hp0, h0⟩ := hall 0 (Nat.zero_lt_succ _)
      cases ps with
      | nil => cases hp0
      | cons p ps' =>
        simp only [FrcCmdArgBytes]
        have htail : ptsTo inBase .discarded inBytes ⊢ FrcCmdArgBytes .discarded ps' rest := by
          apply ih
          intro k hk
          obtain ⟨hpk, hk_ent⟩ := hall (k + 1) (Nat.succ_lt_succ hk)
          exact ⟨Nat.lt_of_succ_lt_succ hpk, hk_ent⟩
        exact Entails.trans (Entails.of_eq (pers_dup (ptsTo inBase .discarded inBytes)))
          (sepConj_mono h0 htail)
  apply haux
  intro k hk
  obtain ⟨ho_le, ho_eq⟩ := hoffs k hk
  refine ⟨by simp [hk], ?_⟩
  have hptr : (cmdArgPtrs inBase off cmd.args)[k]'(by simp [hk]) =
      inBase + BitVec.ofNat 64 ((cmdArgOffsets (off + 2) cmd.args)[k]'(by simp [hk])) := by
    simp [cmdArgPtrs]
  rw [hptr, ← ho_eq]
  exact ptsTo_discarded_subslice (base := inBase) (bs := inBytes) (by omega) hlen64

/-! ## 3. Placement & Context Bundle (`FrcCmdArgsPlacement`, `FrcCmdArgsCtx`) -/

/-- Symbol-resolution and veneer-absence side conditions for the 4 command-parsing & argument
    extractor routines (plus `memcpy` for `frc_cmd_arg_cstr`). Every field defaults to
    `by decide` so concrete linked placements discharge `{}` in one line. -/
public structure FrcCmdArgsPlacement (pl : LinkPlacement) : Prop where
  sym_parse_next : pl.symAddr "frc_cmd_parse_next" = pl.atomAddr frc_cmd_parse_nextAtom.id := by decide
  sym_arg_i32le : pl.symAddr "frc_cmd_arg_i32le" = pl.atomAddr frc_cmd_arg_i32leAtom.id := by decide
  sym_arg_opt_u32le :
    pl.symAddr "frc_cmd_arg_opt_u32le" = pl.atomAddr frc_cmd_arg_opt_u32leAtom.id := by decide
  sym_arg_cstr : pl.symAddr "frc_cmd_arg_cstr" = pl.atomAddr frc_cmd_arg_cstrAtom.id := by decide
  sym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id := by decide
  ven_cstr_malloc_nonempty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x5c = none := by decide
  ven_cstr_memcpy : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x70 = none := by decide
  ven_cstr_malloc_empty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0xa8 = none := by decide

/-- Persistent loaded-code context for `frc_cmd_parse_next`, `frc_cmd_arg_i32le`,
    `frc_cmd_arg_opt_u32le`, `frc_cmd_arg_cstr`, and `memcpy`. -/
@[expose] public def FrcCmdArgsCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗
  CodeAtomLoaded frc_cmd_arg_i32leAtom pl ∗
  CodeAtomLoaded frc_cmd_arg_opt_u32leAtom pl ∗
  CodeAtomLoaded frc_cmd_arg_cstrAtom pl ∗
  CodeAtomLoaded memcpyAtom pl

public instance instSepPersistentFrcCmdArgsCtx (pl : LinkPlacement) :
    SepPersistent (FrcCmdArgsCtx pl) := by
  unfold FrcCmdArgsCtx
  infer_instance

/-! ## 4. AAPCS64 Contracts (`AbiSpec`) -/

/-- AAPCS64 contract for `frc_cmd_parse_next(rd, c)` (`stackNeed = 0`). -/
@[expose] public def frcCmdParseNextSpec (inBase : BitVec 64) (dq : Dfrac)
    (inBytes : List (BitVec 8)) (off : Nat) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    FrcCmdReaderOwn rb.x0 inBase inBytes.length off ∗
    ptsTo inBase dq inBytes ∗
    ⌜rb.x1.toNat % 8 = 0 ∧ rb.x1.toNat + 4088 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x1 4088
  post := fun rb rb' =>
    ptsTo inBase dq inBytes ∗
    match CmdPure.parseCmdOne (inBytes.drop off) with
    | some (cmd, rem) =>
      let off' := off + 2 + cmdArgsWireLen cmd.args
      ⌜rb'.x0 = 0#64 ∧ off' ≤ inBytes.length ∧ inBytes.drop off' = rem⌝ ∗
      FrcCmdReaderOwn rb.x0 inBase inBytes.length off' ∗
      FrcCmdFullOwn rb.x1 cmd.op (cmdArgPtrs inBase off cmd.args) cmd.args
    | none =>
      ⌜rb'.x0 = 1#64⌝ ∗
      ptsToUninit rb.x0 16 ∗
      ptsToUninit rb.x1 4088

#derive_abi_frames frcCmdParseNextSpec

/-- AAPCS64 contract for `frc_cmd_arg_i32le(c, i, out)` (`stackNeed = 0`). -/
@[expose] public def frcCmdArgI32leSpec (dqCmd dqArg : Dfrac)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    let i := (rb.x1.truncate 32).toNat
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    ptsToUninit rb.x2 4
  post := fun rb rb' =>
    let i := (rb.x1.truncate 32).toNat
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    match (if hi : i < args.length then CmdPure.decodeArgI32le (args[i]'hi) else none) with
    | some v => ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 rb.x2 .full v
    | none => ⌜rb'.x0 = 1#64⌝ ∗ ptsToUninit rb.x2 4

#derive_abi_frames frcCmdArgI32leSpec

/-- AAPCS64 contract for `frc_cmd_arg_opt_u32le(c, i, is_some, out)` (`stackNeed = 0`). -/
@[expose] public def frcCmdArgOptU32leSpec (dqCmd dqArg : Dfrac)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    let i := (rb.x1.truncate 32).toNat
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    ptsToUninit rb.x2 4 ∗
    ptsToUninit rb.x3 4
  post := fun rb rb' =>
    let i := (rb.x1.truncate 32).toNat
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    match (if hi : i < args.length then CmdPure.decodeArgOptU32le (args[i]'hi) else none) with
    | some none =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 rb.x2 .full 0#32 ∗ ptsToU32 rb.x3 .full 0#32
    | some (some v) =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsToU32 rb.x2 .full 1#32 ∗ ptsToU32 rb.x3 .full v
    | none =>
      ⌜rb'.x0 = 1#64⌝ ∗ ptsToUninit rb.x2 4 ∗ ptsToUninit rb.x3 4

#derive_abi_frames frcCmdArgOptU32leSpec

/-- Stack headroom (`64 + m.mallocStackNeed`; `memcpy` uses `0` stack) for `frc_cmd_arg_cstr`. -/
@[expose] public def frcCmdArgCstrStackNeed {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : Nat :=
  64 + m.mallocStackNeed

/-- Non-OOM AAPCS64 contract for `frc_cmd_arg_cstr(c, i, out, out_len)`. -/
@[expose] public def frcCmdArgCstrSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac)
    (op : BitVec 8) (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := frcCmdArgCstrStackNeed m
  pre := fun rb =>
    let i := (rb.x1.truncate 32).toNat
    ⌜∀ (hi : i < args.length),
      CmdPure.decodeArgCstr (args[i]'hi) = some (args[i]'hi) →
        (args[i]'hi).length + 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
        Mallocng.Pure.mallocPhysCost ((args[i]'hi).length + 1) ≤ physAvail ∧
        Mallocng.Pure.mallocSlotsCost ((args[i]'hi).length + 1) ≤ slotsAvail⌝ ∗
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    ptsToUninit rb.x2 8 ∗
    FrcOptOutU64Uninit rb.x3 ∗
    m.Heap physAvail slotsAvail
  post := fun rb rb' =>
    let i := (rb.x1.truncate 32).toNat
    FrcCmdOwn rb.x0 dqCmd op argPtrs args ∗
    FrcCmdArgSliceOpt dqArg argPtrs args i ∗
    match (if hi : i < args.length then CmdPure.decodeArgCstr (args[i]'hi) else none) with
    | some bs =>
      ∃ₛ (sPtr : BitVec 64),
        ⌜rb'.x0 = 0#64 ∧
          sPtr ≠ 0#64 ∧
          sPtr.toNat % 16 = 0 ∧
          sPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
          sPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
        ptsToU64 rb.x2 .full sPtr ∗
        FrcOptOutU64 rb.x3 (BitVec.ofNat 64 bs.length) ∗
        ptsTo sPtr .full (bs ++ [0#8]) ∗
        m.Block sPtr (bs.length + 1) ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (bs.length + 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (bs.length + 1))
    | none =>
      ⌜rb'.x0 = 1#64⌝ ∗
      ptsToUninit rb.x2 8 ∗
      FrcOptOutU64Uninit rb.x3 ∗
      m.Heap physAvail slotsAvail

#derive_abi_frames frcCmdArgCstrSpec

/-! ## 5. Shared Bit-Vector & Focusing Helpers -/

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx : SepProp} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  h

private theorem leBytes32_of_decodeU32le (b0 b1 b2 b3 : BitVec 8) :
    Arm64.leBytes32 (CmdPure.decodeU32le b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  have hnat := CmdPure.decodeU32le_toNat b0 b1 b2 b3
  unfold Arm64.leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, hnat] <;>
    omega

private theorem word32OfBytesLE_eq_decodeU32le (b0 b1 b2 b3 : BitVec 8) :
    Arm64.word32OfBytesLE [b0, b1, b2, b3] 0 = CmdPure.decodeU32le b0 b1 b2 b3 := by
  rw [← leBytes32_of_decodeU32le b0 b1 b2 b3, word32OfBytesLE_leBytes32]

private theorem ptsToU32_eq_bytes4 (addr : BitVec 64) (dq : Dfrac) (b0 b1 b2 b3 : BitVec 8) :
    ptsTo addr dq [b0, b1, b2, b3] = ptsToU32 addr dq (CmdPure.decodeU32le b0 b1 b2 b3) := by
  unfold ptsToU32
  rw [leBytes32_of_decodeU32le]

private theorem add_uxtw3_eq (base : BitVec 64) (x1 : BitVec 64) :
    base + (BitVec.zeroExtend 64 (x1.truncate 32) <<< 3) =
      base + BitVec.ofNat 64 (8 * (x1.truncate 32).toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hi : (x1.truncate 32).toNat < 2 ^ 32 := (x1.truncate 32).isLt
  simp only [BitVec.toNat_shiftLeft, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  omega

private theorem sp_sub64_aligned16 {sp : BitVec 64}
    (hal : sp.toNat % 16 = 0) (hle : 64 ≤ sp.toNat) :
    (sp - 0x40#64).toNat % 16 = 0 := by
  have h64 : (0x40#64 : BitVec 64).toNat = 64 := by decide
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h64]; exact hle)), h64]
  omega

private theorem reaches_bupd_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> P') (h : Reaches onExit pc P' post) :
    Reaches onExit pc P post :=
  Reaches.bupd_left hupd h

private theorem ofNat64_eq_ofNat64_iff {x c : Nat} (hx : x < 2 ^ 64) (hc : c < 2 ^ 64) :
    BitVec.ofNat 64 x = BitVec.ofNat 64 c ↔ x = c := by
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at hnat
    exact hnat
  · rintro rfl; rfl

private theorem zext_byte_eq_ofNat {w : Nat} (hw : 8 ≤ w) (b : BitVec 8) (c : Nat) (hc : c < 256)
    (h : b.zeroExtend w = BitVec.ofNat w c) : b = BitVec.ofNat 8 c := by
  apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat h
  have hpow : 256 ≤ 2 ^ w := by
    have : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  have hb := b.isLt
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ w),
    Nat.mod_eq_of_lt (by omega : c < 2 ^ w),
    Nat.mod_eq_of_lt hc] at hnat ⊢
  exact hnat

private theorem le_ofNat32_iff {n : Nat} (hn : n < 2 ^ 32) (x : BitVec 32) :
    (BitVec.ofNat 32 n ≤ x) ↔ n ≤ x.toNat := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem focus_cmd_len {cmdPtr : BitVec 64} {dq : Dfrac}
    {args : List (List (BitVec 8))} {i : Nat} (hi : i < args.length) :
    PtsToU64Array (cmdPtr + 0x800#64) dq (args.map fun bs => BitVec.ofNat 64 bs.length) =
      (ptsToU64 ((cmdPtr + BitVec.ofNat 64 (8 * i)) + 0x800#64) dq
          (BitVec.ofNat 64 (args[i]'hi).length) ∗
        PtsToArrayHole (fun k => (cmdPtr + 0x800#64) + BitVec.ofNat 64 (8 * k)) dq
          Arm64.leBytes64 0 (args.map fun bs => BitVec.ofNat 64 bs.length) i) := by
  have hi' : i < (args.map fun bs => BitVec.ofNat 64 bs.length).length := by simp [hi]
  have hf := PtsToArrayAt_focus_eq
    (addrOf := fun k => (cmdPtr + 0x800#64) + BitVec.ofNat 64 (8 * k))
    (dq := dq) (encode := Arm64.leBytes64) (startIdx := 0)
    (xs := args.map fun bs => BitVec.ofNat 64 bs.length) hi'
  simp only [PtsToU64Array, PtsToArray, Nat.zero_add, List.getElem_map] at hf ⊢
  have haddr : (cmdPtr + 0x800#64) + BitVec.ofNat 64 (8 * i) =
      (cmdPtr + BitVec.ofNat 64 (8 * i)) + 0x800#64 := by
    rw [BitVec.add_assoc, BitVec.add_comm 0x800#64, ← BitVec.add_assoc]
  rw [haddr] at hf
  exact hf

private theorem focus_cmd_arg {cmdPtr : BitVec 64} {dq : Dfrac}
    {argPtrs : List (BitVec 64)} {i : Nat} (hi : i < argPtrs.length) :
    PtsToU64Array (cmdPtr + 8#64) dq argPtrs =
      (ptsToU64 ((cmdPtr + BitVec.ofNat 64 (8 * i)) + 8#64) dq (argPtrs[i]'hi) ∗
        PtsToArrayHole (fun k => (cmdPtr + 8#64) + BitVec.ofNat 64 (8 * k)) dq
          Arm64.leBytes64 0 argPtrs i) := by
  have hf := PtsToArrayAt_focus_eq
    (addrOf := fun k => (cmdPtr + 8#64) + BitVec.ofNat 64 (8 * k))
    (dq := dq) (encode := Arm64.leBytes64) (startIdx := 0) (xs := argPtrs) hi
  simp only [PtsToU64Array, PtsToArray, Nat.zero_add] at hf ⊢
  have haddr : (cmdPtr + 8#64) + BitVec.ofNat 64 (8 * i) =
      (cmdPtr + BitVec.ofNat 64 (8 * i)) + 8#64 := by
    rw [BitVec.add_assoc, BitVec.add_comm 8#64, ← BitVec.add_assoc]
  rw [haddr] at hf
  exact hf

private theorem lsl3_uxtw_eq (base : BitVec 64) (x1 : BitVec 64) :
    base + (BitVec.zeroExtend 64 (BitVec.truncate 32 x1) <<< 3) =
      base + BitVec.ofNat 64 (8 * (x1.truncate 32).toNat) :=
  add_uxtw3_eq base x1

private theorem add_orr_wzr_lsl3_eq (base x1 : BitVec 64) :
    base + BitVec.zeroExtend 64
        (BitVec.truncate 32
          (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
            BitVec.zeroExtend 64 (BitVec.truncate 32 x1))) <<< 3 =
      base + BitVec.ofNat 64 (8 * (x1.truncate 32).toNat) := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 (0#64 : BitVec 64)) = 0#64 := rfl
  have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x1)) = x1.truncate 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth]
    omega
  rw [h0, BitVec.zero_or, h1]
  exact add_uxtw3_eq base x1

private theorem decodeArgI32le_none_of_len_ne_4 {bs : List (BitVec 8)} (hne : bs.length ≠ 4) :
    CmdPure.decodeArgI32le bs = none := by
  cases bs with
  | nil => rfl
  | cons b0 r0 =>
    cases r0 with
    | nil => rfl
    | cons b1 r1 =>
      cases r1 with
      | nil => rfl
      | cons b2 r2 =>
        cases r2 with
        | nil => rfl
        | cons b3 r3 =>
          cases r3 with
          | nil => simp at hne
          | cons b4 r4 => rfl

private theorem decodeArgOptU32le_none_of_len_ne {bs : List (BitVec 8)}
    (h1 : bs.length ≠ 1) (h5 : bs.length ≠ 5) :
    CmdPure.decodeArgOptU32le bs = none := by
  unfold CmdPure.decodeArgOptU32le
  split
  · simp at h1
  · simp at h5
  · rfl

/-! ## 6. Proof of `frc_cmd_arg_i32le` (`17` insns, `stackNeed = 0`) -/

/-- `frc_cmd_arg_i32leAtom` satisfies `frcCmdArgI32leSpec` (`stackNeed = 0`). -/
public theorem frc_cmd_arg_i32le_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_arg_i32leAtom.id)
      (CodeAtomLoaded frc_cmd_arg_i32leAtom pl)
      (frcCmdArgI32leSpec dqCmd dqArg op argPtrs args) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdArgI32leSpec]
  apply Reaches.assert_pure (φ := FrcCmdWf rb0.x0 argPtrs args)
    (by unfold FrcCmdOwn; sep_cancel)
  intro hpure_cmd
  have ⟨hcmd_al, hcmd_bnd, hlen_p, hlt256, harg_bnds⟩ := hpure_cmd
  refine Reaches.mono_pre (by dsimp only [FrcCmdOwn]; exact Entails.rfl) ?_
  sym_steps 2
  sym_branch hhs
  · -- Out of bounds: `i ≥ args.length` -> return 1
    have hnot : ¬ (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mp
        (of_decide_eq_true hhs)
      omega
    sym_step
    sym_ret
    rw [dite_eq_right hnot]
    dsimp only [FrcCmdOwn]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_
      (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
        (pure_sepConj_intro_left ?_ Entails.rfl))
    · sep_cancel
    · decide
  · -- In bounds: `hi : i < args.length`
    have hi : (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := mt (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mpr
        (of_decide_eq_false hhs)
      omega
    have hlen_i_lt64 : (args[(rb0.x1.truncate 32).toNat]'hi).length < 2 ^ 64 :=
      (harg_bnds _ hi).2
    have hflen := focus_cmd_len (cmdPtr := rb0.x0) (dq := dqCmd) hi
    refine Reaches.mono_pre (by rw [hflen]; exact Entails.rfl) ?_
    sym_step
    have huxtw := add_uxtw3_eq rb0.x0 rb0.x1
    sym_steps 2
    sym_branch hne
    · -- `len[i] ≠ 4` -> return 1
      have hlen_ne4 : (args[(rb0.x1.truncate 32).toNat]'hi).length ≠ 4 := by
        intro heq
        have h4 : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = 4#64 := by
          rw [heq]
        exact (bne_iff_ne.mp hne) h4
      have hdec_none : CmdPure.decodeArgI32le (args[(rb0.x1.truncate 32).toNat]'hi) = none :=
        decodeArgI32le_none_of_len_ne_4 hlen_ne4
      sym_step
      sym_ret
      rw [dite_eq_left hi, hdec_none]
      dsimp only [FrcCmdOwn]
      rw [hflen]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_
        (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
          (pure_sepConj_intro_left ?_ Entails.rfl))
      · sep_cancel
      · decide
    · -- `len[i] = 4` -> load 4 bytes from `arg[i]`, store to `*out`, return 0
      have hlen_eq4 : (args[(rb0.x1.truncate 32).toNat]'hi).length = 4 := by
        have h4 : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = BitVec.ofNat 64 4 := by
          simpa using hne
        exact (ofNat64_eq_ofNat64_iff hlen_i_lt64 (by decide)).mp h4
      have hi_p : (rb0.x1.truncate 32).toNat < argPtrs.length := by omega
      have hfarg := focus_cmd_arg (cmdPtr := rb0.x0) (dq := dqCmd) hi_p
      have hslice_eq : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
          ptsTo (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg
            (args[(rb0.x1.truncate 32).toNat]'hi) := by
        unfold FrcCmdArgSliceOpt
        simp only [hi, dite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p,
          Option.getD_some]
      generalize harg_eq : args[(rb0.x1.truncate 32).toNat]'hi = argBs at hlen_eq4
      rcases argBs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hlen_eq4 <;> try omega
      have hslice_u32 : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
          ptsToU32 (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg
            (CmdPure.decodeU32le b0 b1 b2 b3) := by
        rw [hslice_eq, harg_eq, ptsToU32_eq_bytes4]
      refine Reaches.mono_pre (by rw [hfarg, hslice_u32]; exact Entails.rfl) ?_
      have hmov_uxtw := add_orr_wzr_lsl3_eq rb0.x0 rb0.x1
      sym_steps 7
      sym_ret
      dsimp only [FrcCmdOwn]
      rw [hflen, hfarg, hslice_u32, dite_eq_left hi, harg_eq]
      dsimp only [CmdPure.decodeArgI32le]
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans ?_
        (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
          (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))
      · sep_cancel
      · decide

/-- Symbol-addressed `@[fn_spec]` contract for `frc_cmd_arg_i32le`. -/
@[fn_spec "frc_cmd_arg_i32le"]
public theorem frc_cmd_arg_i32le_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (hsym : pl.symAddr "frc_cmd_arg_i32le" = pl.atomAddr frc_cmd_arg_i32leAtom.id) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_i32le")
      (CodeAtomLoaded frc_cmd_arg_i32leAtom pl)
      (frcCmdArgI32leSpec dqCmd dqArg op argPtrs args) := by
  rw [hsym]
  exact frc_cmd_arg_i32le_atom_ok onExit pl dqCmd dqArg op argPtrs args

/-! ## 7. Proof of `frc_cmd_arg_opt_u32le` (`25` insns, `stackNeed = 0`) -/

/-- `frc_cmd_arg_opt_u32leAtom` satisfies `frcCmdArgOptU32leSpec` (`stackNeed = 0`). -/
public theorem frc_cmd_arg_opt_u32le_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_arg_opt_u32leAtom.id)
      (CodeAtomLoaded frc_cmd_arg_opt_u32leAtom pl)
      (frcCmdArgOptU32leSpec dqCmd dqArg op argPtrs args) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdArgOptU32leSpec]
  apply Reaches.assert_pure (φ := FrcCmdWf rb0.x0 argPtrs args)
    (by unfold FrcCmdOwn; sep_cancel)
  intro hpure_cmd
  have ⟨hcmd_al, hcmd_bnd, hlen_p, hlt256, harg_bnds⟩ := hpure_cmd
  refine Reaches.mono_pre (by dsimp only [FrcCmdOwn]; exact Entails.rfl) ?_
  sym_steps 2
  sym_branch hhs
  · -- Out of bounds: `i ≥ args.length` -> return 1
    have hnot : ¬ (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mp
        (of_decide_eq_true hhs)
      omega
    sym_step
    sym_ret
    rw [dite_eq_right hnot]
    dsimp only [FrcCmdOwn]
    refine Entails.trans ?_ (bupd_intro _)
    refine Entails.trans ?_
      (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
        (pure_sepConj_intro_left ?_ Entails.rfl))
    · sep_cancel
    · decide
  · -- In bounds: `hi : i < args.length`
    have hi : (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := mt (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mpr
        (of_decide_eq_false hhs)
      omega
    have hlen_i_lt64 : (args[(rb0.x1.truncate 32).toNat]'hi).length < 2 ^ 64 :=
      (harg_bnds _ hi).2
    have hi_p : (rb0.x1.truncate 32).toNat < argPtrs.length := by omega
    have hflen := focus_cmd_len (cmdPtr := rb0.x0) (dq := dqCmd) hi
    have hfarg := focus_cmd_arg (cmdPtr := rb0.x0) (dq := dqCmd) hi_p
    refine Reaches.mono_pre (by rw [hflen, hfarg]; exact Entails.rfl) ?_
    sym_step
    have huxtw := add_uxtw3_eq rb0.x0 rb0.x1
    sym_steps 3
    sym_branch h5
    · -- `len = 5`
      have hlen_eq5 : (args[(rb0.x1.truncate 32).toNat]'hi).length = 5 := by
        have h5' : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = BitVec.ofNat 64 5 :=
          beq_iff_eq.mp h5
        exact (ofNat64_eq_ofNat64_iff hlen_i_lt64 (by decide)).mp h5'
      have hslice_eq : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
          ptsTo (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg
            (args[(rb0.x1.truncate 32).toNat]'hi) := by
        unfold FrcCmdArgSliceOpt
        simp only [hi, dite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p,
          Option.getD_some]
      generalize harg_eq : args[(rb0.x1.truncate 32).toNat]'hi = argBs at hlen_eq5
      rcases argBs with _ | ⟨tag, _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, r⟩⟩⟩⟩⟩⟩ <;>
        simp only [List.length_nil, List.length_cons] at hlen_eq5 <;> try omega
      have hsplit5 : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
          (ptsTo (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg [tag] ∗
            ptsToU32 (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p + 1#64) dqArg
              (CmdPure.decodeU32le b0 b1 b2 b3)) := by
        rw [hslice_eq, harg_eq]
        have h := ptsTo_append (addr := argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) (dq := dqArg)
          (bs1 := [tag]) (bs2 := [b0, b1, b2, b3]) (by simp)
        rw [ptsToU32_eq_bytes4] at h
        simpa using h
      refine Reaches.mono_pre (by rw [hsplit5]; exact Entails.rfl) ?_
      sym_steps 3
      sym_branch htag
      · -- `tag ≠ 1` -> ret at `+0x60` with `w0 = 1`
        have htag_ne1 : tag ≠ 1#8 := by
          intro h; subst h; simp at htag
        have hdec : CmdPure.decodeArgOptU32le [tag, b0, b1, b2, b3] = none := by
          unfold CmdPure.decodeArgOptU32le
          split
          · rename_i heq; simp at heq
          · rename_i _ _ _ _ heq
            simp only [List.cons.injEq] at heq
            exact absurd heq.1 htag_ne1
          · rfl
        sym_ret
        dsimp only [FrcCmdOwn]
        rw [hflen, hfarg, hsplit5, dite_eq_left hi, harg_eq, hdec]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_
          (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
            (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))
        · sep_cancel
        · decide
      · -- `tag = 1` -> store `is_some = 1`, load `u32le`, store `out`, return `0`
        have htag_eq1 : tag = 1#8 :=
          zext_byte_eq_ofNat (w := 32) (by decide) tag 1 (by decide) (by simpa using htag)
        subst htag_eq1
        sym_steps 5
        sym_ret
        dsimp only [FrcCmdOwn]
        rw [hflen, hfarg, hsplit5, dite_eq_left hi, harg_eq]
        dsimp only [CmdPure.decodeArgOptU32le]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_
          (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
            (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))
        · sep_cancel
        · decide
    · -- `len ≠ 5`
      have hlen_ne5 : (args[(rb0.x1.truncate 32).toNat]'hi).length ≠ 5 := by
        intro heq
        have h5' : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = 5#64 := by
          rw [heq]
        rw [beq_eq_false_iff_ne] at h5
        exact h5 h5'
      sym_step
      sym_branch h1
      · -- `len ≠ 1` -> return 1
        have hlen_ne1 : (args[(rb0.x1.truncate 32).toNat]'hi).length ≠ 1 := by
          intro heq
          have h1' : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = 1#64 := by
            rw [heq]
          exact (bne_iff_ne.mp h1) h1'
        have hdec : CmdPure.decodeArgOptU32le (args[(rb0.x1.truncate 32).toNat]'hi) = none :=
          decodeArgOptU32le_none_of_len_ne hlen_ne1 hlen_ne5
        sym_step
        sym_ret
        rw [dite_eq_left hi, hdec]
        dsimp only [FrcCmdOwn]
        rw [hflen, hfarg]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_
          (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
            (pure_sepConj_intro_left ?_ Entails.rfl))
        · sep_cancel
        · decide
      · -- `len = 1`
        have hlen_eq1 : (args[(rb0.x1.truncate 32).toNat]'hi).length = 1 := by
          have h1' : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = BitVec.ofNat 64 1 := by
            simpa using h1
          exact (ofNat64_eq_ofNat64_iff hlen_i_lt64 (by decide)).mp h1'
        have hslice_eq : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
            ptsTo (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg
              (args[(rb0.x1.truncate 32).toNat]'hi) := by
          unfold FrcCmdArgSliceOpt
          simp only [hi, dite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p,
            Option.getD_some]
        generalize harg_eq : args[(rb0.x1.truncate 32).toNat]'hi = argBs at hlen_eq1
        rcases argBs with _ | ⟨tag, _ | ⟨b1, r⟩⟩ <;>
          simp only [List.length_nil, List.length_cons] at hlen_eq1 <;> try omega
        have hslice1 : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
            ptsTo (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p) dqArg [tag] := by
          rw [hslice_eq, harg_eq]
        refine Reaches.mono_pre (by rw [hslice1]; exact Entails.rfl) ?_
        sym_step
        sym_branch htag0
        · -- `tag = 0` -> store `is_some = 0`, `out = 0`, return `0`
          have htag_eq0 : tag = 0#8 :=
            zext_byte_eq_ofNat (w := 64) (by decide) tag 0 (by decide) (by simpa using htag0)
          subst htag_eq0
          sym_steps 3
          sym_ret
          dsimp only [FrcCmdOwn]
          rw [hflen, hfarg, hslice1, dite_eq_left hi, harg_eq]
          dsimp only [CmdPure.decodeArgOptU32le]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_
            (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
              (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))
          · sep_cancel
          · decide
        · -- `tag ≠ 0` -> return `1`
          have htag_ne0 : tag ≠ 0#8 := by
            intro h; subst h; simp at htag0
          have hdec : CmdPure.decodeArgOptU32le [tag] = none := by
            unfold CmdPure.decodeArgOptU32le
            split
            · rename_i heq
              simp only [List.cons.injEq, and_true] at heq
              exact absurd heq htag_ne0
            · rename_i heq
              simp at heq
            · rfl
          sym_step
          sym_ret
          dsimp only [FrcCmdOwn]
          rw [hflen, hfarg, hslice1, dite_eq_left hi, harg_eq, hdec]
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_
            (sepConj_mono (pure_sepConj_intro_left hpure_cmd Entails.rfl)
              (sepConj_mono_right _ (pure_sepConj_intro_left ?_ Entails.rfl)))
          · sep_cancel
          · decide

/-- Symbol-addressed `@[fn_spec]` contract for `frc_cmd_arg_opt_u32le`. -/
@[fn_spec "frc_cmd_arg_opt_u32le"]
public theorem frc_cmd_arg_opt_u32le_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (hsym : pl.symAddr "frc_cmd_arg_opt_u32le" = pl.atomAddr frc_cmd_arg_opt_u32leAtom.id) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_opt_u32le")
      (CodeAtomLoaded frc_cmd_arg_opt_u32leAtom pl)
      (frcCmdArgOptU32leSpec dqCmd dqArg op argPtrs args) := by
  rw [hsym]
  exact frc_cmd_arg_opt_u32le_atom_ok onExit pl dqCmd dqArg op argPtrs args

/-! ## 8. Proof of `frc_cmd_parse_next` (`29` insns, `stackNeed = 0`) -/

private theorem cs_refl (rb : MachineRegs) : CalleeSavedPreserved rb rb :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem parse_next_fail_at_0x0c (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inBase : BitVec 64) (dq : Dfrac) (inBytes : List (BitVec 8)) (off : Nat)
    (rb0 rb : MachineRegs)
    (_hsp0 : rb0.sp.toNat % 16 = 0)
    (hcs : CalleeSavedPreserved rb0 rb)
    (hx30 : rb.x30 = rb0.x30)
    (hnone : CmdPure.parseCmdOne (inBytes.drop off) = none) :
    Reaches onExit (pl.atomAddr frc_cmd_parse_nextAtom.id + 0xc#64)
      (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗
        regsOwn rb ∗
        StackBelow rb0.sp 0 ∗
        ptsTo inBase dq inBytes ∗
        ptsToUninit rb0.x0 16 ∗
        ptsToUninit rb0.x1 4088)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
        (frcCmdParseNextSpec inBase dq inBytes off).post rb0 rb') := by
  dsimp only [frcCmdParseNextSpec]
  rw [hnone]
  sym_step
  sym_ret

private theorem ptsToUninit_peel8 {base : BitVec 64} {n : Nat} (hn : 1 ≤ n) (hbound : 8 * n ≤ 2 ^ 64) :
    ptsToUninit base (8 * n) =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) (8 * (n - 1))) := by
  have heq : 8 + 8 * (n - 1) = 8 * n := by omega
  have h := ptsToUninit_add (addr := base) (m := 8) (n := 8 * (n - 1)) (by omega)
  rw [heq] at h
  exact h

private theorem bv64_add_ofNat (a : BitVec 64) (m n : Nat) :
    (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub_ofNat {m n : Nat} (hle : n ≤ m) (hm : m < 2 ^ 64) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 n = BitVec.ofNat 64 (m - n) := by
  apply BitVec.eq_of_toNat_eq
  have hle_bv : BitVec.ofNat 64 n ≤ BitVec.ofNat 64 m := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hm]
    exact hle
  rw [BitVec.toNat_sub_of_le hle_bv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem readSlice16_pair (v1 v2 : BitVec 64) :
    AtomSep.Pure.readSlice (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0 16 =
      Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2 := by
  unfold AtomSep.Pure.readSlice
  simp [Arm64.leBytes64]

private theorem word64_of_leBytes64_pair_0 (v1 v2 : BitVec 64) :
    Arm64.word64OfBytesLE
      (AtomSep.Pure.readSlice (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0 16) 0 = v1 := by
  rw [readSlice16_pair]
  simp

private theorem word64_of_leBytes64_pair_8 (v1 v2 : BitVec 64) :
    Arm64.word64OfBytesLE
      (AtomSep.Pure.readSlice (Arm64.leBytes64 v1 ++ Arm64.leBytes64 v2) 0 16) 8 = v2 := by
  rw [readSlice16_pair]
  simp

private theorem cmdArgPtrs_wf {inBase : BitVec 64} {inBytes : List (BitVec 8)}
    {off : Nat} {cmd : Cmd} {rem : List (BitVec 8)}
    (hoff : off ≤ inBytes.length)
    (hin_bnd : inBase.toNat + inBytes.length ≤ 2 ^ 64)
    (hin_lt : inBytes.length < 2 ^ 64)
    (hparse : CmdPure.parseCmdOne (inBytes.drop off) = some (cmd, rem))
    {cmdPtr : BitVec 64} (hcmd_al : cmdPtr.toNat % 8 = 0) (hcmd_bnd : cmdPtr.toNat + 4088 ≤ 2 ^ 64) :
    FrcCmdWf cmdPtr (cmdArgPtrs inBase off cmd.args) cmd.args := by
  obtain ⟨hlt256, hwire, _, hoffs, _⟩ := parseCmdOne_offsets hoff hparse
  refine ⟨hcmd_al, hcmd_bnd, by simp [cmdArgPtrs], hlt256, ?_⟩
  intro k hk
  obtain ⟨ho_le, _⟩ := hoffs k hk
  let o := (cmdArgOffsets (off + 2) cmd.args)[k]'(by simp [hk])
  have hgetD : (cmdArgPtrs inBase off cmd.args).getD k 0#64 = inBase + BitVec.ofNat 64 o := by
    simp [List.getD_eq_getElem?_getD, hk, cmdArgPtrs, o]
  rw [hgetD]
  have ho_lt : o < 2 ^ 64 := by omega
  by_cases hsum : inBase.toNat + o < 2 ^ 64
  · have hadd_toNat : (inBase + BitVec.ofNat 64 o).toNat = inBase.toNat + o := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt, Nat.mod_eq_of_lt hsum]
    rw [hadd_toNat]
    omega
  · have hlen0 : (cmd.args[k]'hk).length = 0 := by omega
    have hadd0 : (inBase + BitVec.ofNat 64 o).toNat = 0 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho_lt]
      have heq : inBase.toNat + o = 2 ^ 64 := by omega
      rw [heq]
    rw [hadd0, hlen0]
    exact ⟨Nat.zero_le _, by decide⟩

private theorem parse_next_loop_at_0x34 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inBase : BitVec 64) (dq : Dfrac) (inBytes : List (BitVec 8)) (off : Nat)
    (op nargs : BitVec 8) (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hrd_al : rb0.x0.toNat % 8 = 0) (hrd_bnd : rb0.x0.toNat + 16 ≤ 2 ^ 64)
    (hoff : off ≤ inBytes.length) (hin_lt : inBytes.length < 2 ^ 64)
    (hin_bnd : inBase.toNat + inBytes.length ≤ 2 ^ 64)
    (hcmd_al : rb0.x1.toNat % 8 = 0) (hcmd_bnd : rb0.x1.toNat + 4088 ≤ 2 ^ 64) :
    ∀ (rem' : Nat) (doneArgs : List (List (BitVec 8))) (rb : MachineRegs),
      doneArgs.length + (rem' + 1) = nargs.toNat →
      let curOff := off + 2 + cmdArgsWireLen doneArgs
      curOff ≤ inBytes.length →
      (∀ tailArgs rem, readArgs (rem' + 1) (inBytes.drop curOff) = some (tailArgs, rem) →
        CmdPure.parseCmdOne (inBytes.drop off) = some (⟨op, doneArgs ++ tailArgs⟩, rem)) →
      (readArgs (rem' + 1) (inBytes.drop curOff) = none →
        CmdPure.parseCmdOne (inBytes.drop off) = none) →
      CalleeSavedPreserved rb0 rb →
      rb.x30 = rb0.x30 →
      rb.x0 = rb0.x0 →
      rb.x1 = rb0.x1 + BitVec.ofNat 64 (8 * doneArgs.length) →
      rb.x8 = BitVec.ofNat 64 (rem' + 1) →
      rb.x9 = inBase + BitVec.ofNat 64 curOff →
      rb.x10 = BitVec.ofNat 64 (inBytes.length - curOff) →
      Reaches onExit (pl.atomAddr frc_cmd_parse_nextAtom.id + 0x34#64)
        (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗
          regsOwn rb ∗
          StackBelow rb0.sp 0 ∗
          ptsTo rb0.x0 .full
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff))) ∗
          ptsTo inBase dq inBytes ∗
          ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
          ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
          PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
          ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
            (8 * (255 - doneArgs.length)) ∗
          PtsToU64Array (rb0.x1 + 0x800#64) .full
            (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
          ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
            (8 * (255 - doneArgs.length)))
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 0 ∗
          (frcCmdParseNextSpec inBase dq inBytes off).post rb0 rb') := by
  have h4_toNat : (4#64 : BitVec 64).toNat = 4 := rfl
  intro rem'
  induction rem' with
  | zero =>
    intro doneArgs rb htot curOff hcur hsome hnone hcs hx30 hx0 hx1 hx8 hx9 hx10
    have hdone_lt : doneArgs.length < 255 := by have := nargs.isLt; omega
    have hnargs_ofNat : nargs.zeroExtend 32 = BitVec.ofNat 32 nargs.toNat := by
      apply BitVec.eq_of_toNat_eq
      have := nargs.isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nargs.toNat < 2 ^ 32)]
    sym_step
    sym_branch hlo
    · -- `inBytes.length - curOff < 4`: truncated length header -> fail at `+0xc`
      have hlt4 : inBytes.length - curOff < 4 := by
        have hlt := of_decide_eq_true hlo
        rw [hx10, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4_toNat] at hlt
        exact hlt
      have hr_none : readArgs 1 (inBytes.drop curOff) = none := by
        have hdrop_len : (inBytes.drop curOff).length < 4 := by simp; omega
        cases hd : inBytes.drop curOff with
        | nil => simp [readArgs, readFrame]
        | cons b0 r0 =>
          cases r0 with
          | nil => simp [readArgs, readFrame]
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [readArgs, readFrame]
            | cons b2 r2 =>
              cases r2 with
              | nil => simp [readArgs, readFrame]
              | cons b3 r3 => rw [hd] at hdrop_len; simp at hdrop_len; omega
      have hp_none := hnone hr_none
      apply with_cur_regs; intro rb_cur
      have hreclaim :
          (ptsTo rb0.x0 .full
              (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
               Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff))) ∗
            ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
            ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
            PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)) ∗
            PtsToU64Array (rb0.x1 + 0x800#64) .full
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length))) ⊢
          |==> (ptsToUninit rb0.x0 16 ∗ ptsToUninit rb0.x1 4088) := by
        have hrd_u : ptsTo rb0.x0 .full
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff))) ⊢
            |==> ptsToUninit rb0.x0 16 := by
          simpa [Arm64.leBytes64] using ptsTo_uninit_of_full rb0.x0
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff)))
        have hcmd_u := cmdPartial_to_uninit rb0.x1 op nargs.toNat (cmdArgPtrs inBase off doneArgs)
          (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) (by simp; omega) (by simp)
        rw [hnargs_ofNat]
        refine bupd_sep_combine hrd_u ?_
        simpa [cmdArgPtrs_length] using hcmd_u
      refine reaches_bupd_pre
        (Entails.trans (by sep_perm) (bupd_lift_right
          (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb0.sp 0 ∗
            ptsTo inBase dq inBytes) hreclaim))
        (Reaches.mono_pre (by sep_perm)
          (parse_next_fail_at_0x0c onExit pl inBase dq inBytes off rb0 rb_cur hsp0
            ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
              hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
              hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq,
              hcs.d15_eq⟩
            hx30 hp_none))
    · -- `4 ≤ inBytes.length - curOff`: read 4-byte length `l`
      have hge4 : 4 ≤ inBytes.length - curOff := by
        have hlt := of_decide_eq_false hlo
        rw [hx10, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4_toNat] at hlt
        omega
      have hdrop_ge4 : 4 ≤ (inBytes.drop curOff).length := by simp; omega
      rcases hd : inBytes.drop curOff with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · have hrest_len : rest.length = inBytes.length - (curOff + 4) := by
          have := congrArg List.length hd; simp at this; omega
        have hslice4 : (inBytes.drop curOff).take 4 = [b0, b1, b2, b3] := by rw [hd]; rfl
        have hsplit_in := ptsTo_split_three_eq (base := inBase) (dq := dq) (bs := inBytes)
          (off := curOff) (len := 4) (by omega) (by omega)
        rw [hslice4, ptsToU32_eq_bytes4] at hsplit_in
        refine Reaches.mono_pre (by rw [hsplit_in]; exact Entails.rfl) ?_
        have hrb_x9 : rb.x9 = inBase + BitVec.ofNat 64 curOff := hx9
        sym_steps 3
        apply with_cur_regs; intro rb_48
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_48 ∗ StackBelow rb0.sp 0 ∗
            ptsTo rb0.x0 .full (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) ∗
            ptsTo inBase dq inBytes ∗
            ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
            ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
            PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)) ∗
            PtsToU64Array (rb0.x1 + 0x800#64) .full
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)))
          (by rw [hsplit_in]; sep_perm) ?_
        have hsub4 : BitVec.ofNat 64 (inBytes.length - curOff) - 4#64 =
            BitVec.ofNat 64 (inBytes.length - (curOff + 4)) := by
          have h := bv64_sub_ofNat (m := inBytes.length - curOff) (n := 4) hge4 (by omega)
          have hnat : inBytes.length - curOff - 4 = inBytes.length - (curOff + 4) := by omega
          simpa [hnat] using h
        have hlen_zext : (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
            BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hnat := CmdPure.decodeU32le_toNat b0 b1 b2 b3
          have hlt32 : (CmdPure.decodeU32le b0 b1 b2 b3).toNat < 2 ^ 32 :=
            (CmdPure.decodeU32le b0 b1 b2 b3).isLt
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnat,
            Nat.mod_eq_of_lt (by omega :
              b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat < 2 ^ 64)]
        dsimp only [rb_48]
        sym_branch hhi
        · -- `l > inBytes.length - (curOff + 4)` -> fail at `+0xc`
          have hgt : rest.length < b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
            have hlt := of_decide_eq_true hhi
            rw [hx10, hsub4, hlen_zext, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega)] at hlt
            omega
          have hr_none : readArgs 1 (inBytes.drop curOff) = none := by
            rw [hd]; simp [readArgs, readFrame, show ¬ (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat ≤ rest.length) by omega]
          have hp_none := hnone hr_none
          apply with_cur_regs; intro rb_cur
          have hreclaim :
              (ptsTo rb0.x0 .full
                  (Arm64.leBytes64 (rb.x9 + 4#64) ++
                   Arm64.leBytes64 (rb.x10 - 4#64)) ∗
                ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
                ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
                PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
                ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
                  (8 * (255 - doneArgs.length)) ∗
                PtsToU64Array (rb0.x1 + 0x800#64) .full
                  (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
                ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
                  (8 * (255 - doneArgs.length))) ⊢
              |==> (ptsToUninit rb0.x0 16 ∗ ptsToUninit rb0.x1 4088) := by
            have hrd_u : ptsTo rb0.x0 .full
                (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) ⊢
                |==> ptsToUninit rb0.x0 16 := by
              simpa [Arm64.leBytes64] using ptsTo_uninit_of_full rb0.x0
                (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64))
            have hcmd_u := cmdPartial_to_uninit rb0.x1 op nargs.toNat (cmdArgPtrs inBase off doneArgs)
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) (by simp; omega) (by simp)
            rw [hnargs_ofNat]
            refine bupd_sep_combine hrd_u ?_
            simpa [cmdArgPtrs_length] using hcmd_u
          refine reaches_bupd_pre
            (Entails.trans (by sep_perm) (bupd_lift_right
              (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb0.sp 0 ∗
                ptsTo inBase dq inBytes) hreclaim))
            (Reaches.mono_pre (by sep_perm)
              (parse_next_fail_at_0x0c onExit pl inBase dq inBytes off rb0 rb_cur hsp0
                ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
                  hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
                  hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq,
                  hcs.d15_eq⟩
                hx30 hp_none))
        · -- `l ≤ rest.length`: final argument! Store `arg[done]`, `len[done]`, update `rd`, return 0!
          let argLen := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat
          have hle_rest : argLen ≤ rest.length := by
            have hlt := of_decide_eq_false hhi
            rw [hx10, hsub4, hlen_zext, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega)] at hlt
            omega
          let argBs := rest.take argLen
          have hargBs_len : argBs.length = argLen := List.length_take_of_le hle_rest
          have hr_some : readArgs 1 (inBytes.drop curOff) = some ([argBs], rest.drop argLen) := by
            rw [hd]
            simp only [readArgs, readFrame, bind, Option.bind, Pure.pure, argBs]
            rw [ite_eq_left hle_rest]
          have hp_some := hsome [argBs] (rest.drop argLen) hr_some
          have hpeel_arg := ptsToUninit_peel8
            (base := rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
            (n := 255 - doneArgs.length) (by omega) (by omega)
          have hpeel_len := ptsToUninit_peel8
            (base := rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
            (n := 255 - doneArgs.length) (by omega) (by omega)
          have haddr_arg : rb.x1 + 8#64 = rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length) := by
            rw [hx1, BitVec.add_assoc]
            apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have haddr_len : (rb.x1 + 8#64) + 0x7f8#64 =
              rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length) := by
            rw [haddr_arg, BitVec.add_assoc]
            apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine Reaches.mono_pre
            (by rw [hpeel_arg, hpeel_len, ← haddr_arg, ← haddr_len]; exact Entails.rfl) ?_
          sym_steps 7
          sym_branch hne_z
          · -- `1 - 1 != 0`: impossible!
            rw [hx8] at hne_z; simp at hne_z
          · sym_step
            sym_ret
            rw [hp_some]
            have hoff'_eq : off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]) = curOff + 4 + argLen := by
              simp only [cmdArgsWireLen_append, cmdArgsWireLen_cons, cmdArgsWireLen_nil, hargBs_len,
                curOff]
              omega
            have hrem_eq : inBytes.drop (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs])) =
                rest.drop argLen := by
              rw [hoff'_eq]
              have hdrop_cur4 : inBytes.drop (curOff + 4) = rest := by
                have h1 : inBytes.drop (curOff + 4) = (inBytes.drop curOff).drop 4 := by
                  rw [List.drop_drop, Nat.add_comm]
                rw [h1, hd]; rfl
              rw [← hdrop_cur4, List.drop_drop, Nat.add_comm]
            have hwf_cmd := cmdArgPtrs_wf hoff hin_bnd hin_lt hp_some hcmd_al hcmd_bnd
            have hrd_ptr_eq :
                Arm64.word64OfBytesLE
                  (AtomSep.Pure.readSlice (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) 0 16) 0 +
                  (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
                inBase + BitVec.ofNat 64 (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs])) := by
              rw [word64_of_leBytes64_pair_0, hx9, hlen_zext, hoff'_eq, BitVec.add_assoc, BitVec.add_assoc]
              apply congrArg (inBase + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hrd_rem_eq :
                Arm64.word64OfBytesLE
                  (AtomSep.Pure.readSlice (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) 0 16) 8 -
                  (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
                BitVec.ofNat 64 (inBytes.length - (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]))) := by
              rw [word64_of_leBytes64_pair_8, hx10, hsub4, hlen_zext, hoff'_eq]
              have h := bv64_sub_ofNat (m := inBytes.length - (curOff + 4)) (n := argLen)
                (by omega) (by omega)
              have hnat : inBytes.length - (curOff + 4) - argLen =
                  inBytes.length - (curOff + 4 + argLen) := by omega
              simpa [hnat] using h
            have hsnoc_arg : (PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
                ptsTo (rb.x1 + 8#64) .full (Arm64.leBytes64 (rb.x9 + 4#64))) =
                PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off (doneArgs ++ [argBs])) := by
              have hsn := ptsToU64Array_snoc (rb0.x1 + 8#64) .full
                (cmdArgPtrs inBase off doneArgs) (rb.x9 + 4#64)
              have ha1 : (rb0.x1 + 8#64) + BitVec.ofNat 64 (8 * (cmdArgPtrs inBase off doneArgs).length) =
                  rb.x1 + 8#64 := by
                rw [cmdArgPtrs_length, bv64_add_ofNat, ← haddr_arg]
              have ha2 : cmdArgPtrs inBase off doneArgs ++ [rb.x9 + 4#64] =
                  cmdArgPtrs inBase off (doneArgs ++ [argBs]) := by
                rw [cmdArgPtrs_append]
                simp [cmdArgOffsets, hx9, curOff]
              rw [ha1, ha2] at hsn
              exact hsn
            have hsnoc_len : (PtsToU64Array (rb0.x1 + 0x800#64) .full
                  (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
                ptsTo ((rb.x1 + 8#64) + 0x7f8#64) .full
                  (Arm64.leBytes64 ((CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64))) =
                PtsToU64Array (rb0.x1 + 0x800#64) .full
                  ((doneArgs ++ [argBs]).map fun bs => BitVec.ofNat 64 bs.length) := by
              have hsn := ptsToU64Array_snoc (rb0.x1 + 0x800#64) .full
                (doneArgs.map fun bs => BitVec.ofNat 64 bs.length)
                (BitVec.ofNat 64 argBs.length)
              have hl1 : (rb0.x1 + 0x800#64) +
                  BitVec.ofNat 64 (8 * (doneArgs.map fun bs => BitVec.ofNat 64 bs.length).length) =
                  (rb.x1 + 8#64) + 0x7f8#64 := by
                simp only [List.length_map]
                rw [bv64_add_ofNat rb0.x1 2048 (8 * doneArgs.length), ← haddr_len]
              rw [hl1] at hsn
              rw [List.map_append, List.map_singleton, hlen_zext,
                show b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat =
                  argBs.length from hargBs_len.symm]
              exact hsn
            have htail_arg_addr : (rb.x1 + 8#64) + 8#64 =
                rb0.x1 + BitVec.ofNat 64 (8 + 8 * (doneArgs ++ [argBs]).length) := by
              rw [haddr_arg, BitVec.add_assoc]; simp only [List.length_append, List.length_singleton]
              apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have htail_len_addr : ((rb.x1 + 8#64) + 0x7f8#64) + 8#64 =
                rb0.x1 + BitVec.ofNat 64 (2048 + 8 * (doneArgs ++ [argBs]).length) := by
              rw [haddr_len, BitVec.add_assoc]; simp only [List.length_append, List.length_singleton]
              apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have htail_cnt : 8 * (255 - doneArgs.length - 1) =
                8 * (255 - (doneArgs ++ [argBs]).length) := by
              simp only [List.length_append, List.length_singleton]; omega
            have hnargs_eq : nargs.zeroExtend 32 =
                BitVec.ofNat 32 (doneArgs ++ [argBs]).length := by
              rw [hnargs_ofNat]; simp only [List.length_append, List.length_singleton]; rw [htot]
            dsimp only [FrcCmdReaderOwn, FrcCmdFullOwn, FrcCmdOwn]
            rw [ptsToU64_pair_eq rb0.x0 .full, ← hrd_ptr_eq, ← hrd_rem_eq, ← hsnoc_arg,
              ← hsnoc_len, ← htail_arg_addr, ← htail_len_addr, ← htail_cnt, ← hnargs_eq]
            refine Entails.trans ?_ (bupd_intro _)
            refine Entails.trans ?_
              (pure_sepConj_intro_left ⟨by decide, by omega, hrem_eq⟩
                (sepConj_mono
                  (pure_sepConj_intro_left ⟨hrd_al, hrd_bnd, by omega, hin_lt, hin_bnd⟩ Entails.rfl)
                  (sepConj_mono_left _ (pure_sepConj_intro_left hwf_cmd Entails.rfl))))
            sep_cancel
  | succ rem'' ih =>
    intro doneArgs rb htot curOff hcur hsome hnone hcs hx30 hx0 hx1 hx8 hx9 hx10
    have hdone_lt : doneArgs.length < 255 := by have := nargs.isLt; omega
    have hnargs_ofNat : nargs.zeroExtend 32 = BitVec.ofNat 32 nargs.toNat := by
      apply BitVec.eq_of_toNat_eq
      have := nargs.isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : nargs.toNat < 2 ^ 32)]
    sym_step
    sym_branch hlo
    · -- Truncated length header -> fail at `+0xc`
      have hlt4 : inBytes.length - curOff < 4 := by
        have hlt := of_decide_eq_true hlo
        rw [hx10, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4_toNat] at hlt
        exact hlt
      have hr_none : readArgs (rem'' + 2) (inBytes.drop curOff) = none := by
        have hdrop_len : (inBytes.drop curOff).length < 4 := by simp; omega
        cases hd : inBytes.drop curOff with
        | nil => simp [readArgs, readFrame]
        | cons b0 r0 =>
          cases r0 with
          | nil => simp [readArgs, readFrame]
          | cons b1 r1 =>
            cases r1 with
            | nil => simp [readArgs, readFrame]
            | cons b2 r2 =>
              cases r2 with
              | nil => simp [readArgs, readFrame]
              | cons b3 r3 => rw [hd] at hdrop_len; simp at hdrop_len; omega
      have hp_none := hnone hr_none
      apply with_cur_regs; intro rb_cur
      have hreclaim :
          (ptsTo rb0.x0 .full
              (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
               Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff))) ∗
            ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
            ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
            PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)) ∗
            PtsToU64Array (rb0.x1 + 0x800#64) .full
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length))) ⊢
          |==> (ptsToUninit rb0.x0 16 ∗ ptsToUninit rb0.x1 4088) := by
        have hrd_u : ptsTo rb0.x0 .full
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff))) ⊢
            |==> ptsToUninit rb0.x0 16 := by
          simpa [Arm64.leBytes64] using ptsTo_uninit_of_full rb0.x0
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 curOff) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - curOff)))
        have hcmd_u := cmdPartial_to_uninit rb0.x1 op nargs.toNat (cmdArgPtrs inBase off doneArgs)
          (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) (by simp; omega) (by simp)
        rw [hnargs_ofNat]
        refine bupd_sep_combine hrd_u ?_
        simpa [cmdArgPtrs_length] using hcmd_u
      refine reaches_bupd_pre
        (Entails.trans (by sep_perm) (bupd_lift_right
          (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb0.sp 0 ∗
            ptsTo inBase dq inBytes) hreclaim))
        (Reaches.mono_pre (by sep_perm)
          (parse_next_fail_at_0x0c onExit pl inBase dq inBytes off rb0 rb_cur hsp0
            ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
              hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
              hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq,
              hcs.d15_eq⟩
            hx30 hp_none))
    · -- `4 ≤ inBytes.length - curOff`
      have hge4 : 4 ≤ inBytes.length - curOff := by
        have hlt := of_decide_eq_false hlo
        rw [hx10, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h4_toNat] at hlt
        omega
      have hdrop_ge4 : 4 ≤ (inBytes.drop curOff).length := by simp; omega
      rcases hd : inBytes.drop curOff with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · rw [hd] at hdrop_ge4; simp at hdrop_ge4
      · have hrest_len : rest.length = inBytes.length - (curOff + 4) := by
          have := congrArg List.length hd; simp at this; omega
        have hslice4 : (inBytes.drop curOff).take 4 = [b0, b1, b2, b3] := by rw [hd]; rfl
        have hsplit_in := ptsTo_split_three_eq (base := inBase) (dq := dq) (bs := inBytes)
          (off := curOff) (len := 4) (by omega) (by omega)
        rw [hslice4, ptsToU32_eq_bytes4] at hsplit_in
        refine Reaches.mono_pre (by rw [hsplit_in]; exact Entails.rfl) ?_
        have hrb_x9 : rb.x9 = inBase + BitVec.ofNat 64 curOff := hx9
        sym_steps 3
        apply with_cur_regs; intro rb_48
        refine Reaches.mono_pre
          (P' := CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_48 ∗ StackBelow rb0.sp 0 ∗
            ptsTo rb0.x0 .full (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) ∗
            ptsTo inBase dq inBytes ∗
            ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
            ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
            PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)) ∗
            PtsToU64Array (rb0.x1 + 0x800#64) .full
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
            ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
              (8 * (255 - doneArgs.length)))
          (by rw [hsplit_in]; sep_perm) ?_
        have hsub4 : BitVec.ofNat 64 (inBytes.length - curOff) - 4#64 =
            BitVec.ofNat 64 (inBytes.length - (curOff + 4)) := by
          have h := bv64_sub_ofNat (m := inBytes.length - curOff) (n := 4) hge4 (by omega)
          have hnat : inBytes.length - curOff - 4 = inBytes.length - (curOff + 4) := by omega
          simpa [hnat] using h
        have hlen_zext : (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
            BitVec.ofNat 64 (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat) := by
          apply BitVec.eq_of_toNat_eq
          have hnat := CmdPure.decodeU32le_toNat b0 b1 b2 b3
          have hlt32 : (CmdPure.decodeU32le b0 b1 b2 b3).toNat < 2 ^ 32 :=
            (CmdPure.decodeU32le b0 b1 b2 b3).isLt
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hnat,
            Nat.mod_eq_of_lt (by omega :
              b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat < 2 ^ 64)]
        dsimp only [rb_48]
        sym_branch hhi
        · -- `l > rest.length`: truncated payload -> fail at `+0xc`
          have hgt : rest.length < b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
            have hlt := of_decide_eq_true hhi
            rw [hx10, hsub4, hlen_zext, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega)] at hlt
            omega
          have hr_none : readArgs (rem'' + 2) (inBytes.drop curOff) = none := by
            rw [hd]; simp [readArgs, readFrame, show ¬ (b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat ≤ rest.length) by omega]
          have hp_none := hnone hr_none
          apply with_cur_regs; intro rb_cur
          have hreclaim :
              (ptsTo rb0.x0 .full
                  (Arm64.leBytes64 (rb.x9 + 4#64) ++
                   Arm64.leBytes64 (rb.x10 - 4#64)) ∗
                ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
                ptsToU32 (rb0.x1 + 4#64) .full (nargs.zeroExtend 32) ∗
                PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
                ptsToUninit (rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
                  (8 * (255 - doneArgs.length)) ∗
                PtsToU64Array (rb0.x1 + 0x800#64) .full
                  (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
                ptsToUninit (rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
                  (8 * (255 - doneArgs.length))) ⊢
              |==> (ptsToUninit rb0.x0 16 ∗ ptsToUninit rb0.x1 4088) := by
            have hrd_u : ptsTo rb0.x0 .full
                (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) ⊢
                |==> ptsToUninit rb0.x0 16 := by
              simpa [Arm64.leBytes64] using ptsTo_uninit_of_full rb0.x0
                (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64))
            have hcmd_u := cmdPartial_to_uninit rb0.x1 op nargs.toNat (cmdArgPtrs inBase off doneArgs)
              (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) (by simp; omega) (by simp)
            rw [hnargs_ofNat]
            refine bupd_sep_combine hrd_u ?_
            simpa [cmdArgPtrs_length] using hcmd_u
          refine reaches_bupd_pre
            (Entails.trans (by sep_perm) (bupd_lift_right
              (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb0.sp 0 ∗
                ptsTo inBase dq inBytes) hreclaim))
            (Reaches.mono_pre (by sep_perm)
              (parse_next_fail_at_0x0c onExit pl inBase dq inBytes off rb0 rb_cur hsp0
                ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
                  hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
                  hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq,
                  hcs.d15_eq⟩
                hx30 hp_none))
        · -- `l ≤ rest.length`: store `arg[done]`, `len[done]`, loop back to `+0x34`!
          let argLen := b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat
          have hle_rest : argLen ≤ rest.length := by
            have hlt := of_decide_eq_false hhi
            rw [hx10, hsub4, hlen_zext, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt; omega)] at hlt
            omega
          let argBs := rest.take argLen
          have hargBs_len : argBs.length = argLen := List.length_take_of_le hle_rest
          have hpeel_arg := ptsToUninit_peel8
            (base := rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length))
            (n := 255 - doneArgs.length) (by omega) (by omega)
          have hpeel_len := ptsToUninit_peel8
            (base := rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length))
            (n := 255 - doneArgs.length) (by omega) (by omega)
          have haddr_arg : rb.x1 + 8#64 = rb0.x1 + BitVec.ofNat 64 (8 + 8 * doneArgs.length) := by
            rw [hx1, BitVec.add_assoc]
            apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          have haddr_len : (rb.x1 + 8#64) + 0x7f8#64 =
              rb0.x1 + BitVec.ofNat 64 (2048 + 8 * doneArgs.length) := by
            rw [haddr_arg, BitVec.add_assoc]
            apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
          refine Reaches.mono_pre
            (by rw [hpeel_arg, hpeel_len, ← haddr_arg, ← haddr_len]; exact Entails.rfl) ?_
          sym_steps 7
          sym_branch hne_z
          · -- Loop back to `+0x34` with `rem''` and `doneArgs ++ [argBs]`!
            apply with_cur_regs; intro rb_next
            have hcur'_eq : off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]) = curOff + 4 + argLen := by
              simp only [cmdArgsWireLen_append, cmdArgsWireLen_cons, cmdArgsWireLen_nil, hargBs_len,
                curOff]
              omega
            have hdrop_next : inBytes.drop (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs])) =
                rest.drop argLen := by
              rw [hcur'_eq]
              have hdrop_cur4 : inBytes.drop (curOff + 4) = rest := by
                have h1 : inBytes.drop (curOff + 4) = (inBytes.drop curOff).drop 4 := by
                  rw [List.drop_drop, Nat.add_comm]
                rw [h1, hd]; rfl
              rw [← hdrop_cur4, List.drop_drop, Nat.add_comm]
            have hsome' : ∀ tailArgs rem,
                readArgs (rem'' + 1) (inBytes.drop (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]))) =
                  some (tailArgs, rem) →
                CmdPure.parseCmdOne (inBytes.drop off) =
                  some (⟨op, (doneArgs ++ [argBs]) ++ tailArgs⟩, rem) := by
              intro tailArgs rem hr'
              rw [hdrop_next] at hr'
              have hr_all : readArgs (rem'' + 2) (inBytes.drop curOff) =
                  some (argBs :: tailArgs, rem) := by
                rw [hd]
                simp only [readArgs, readFrame, bind, Option.bind, Pure.pure, argBs]
                rw [ite_eq_left hle_rest]
                exact (by rw [hr'] : (readArgs (rem'' + 1) (rest.drop argLen)).bind _ = _)
              simpa [List.append_assoc] using hsome (argBs :: tailArgs) rem hr_all
            have hnone' : readArgs (rem'' + 1)
                (inBytes.drop (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]))) = none →
                CmdPure.parseCmdOne (inBytes.drop off) = none := by
              intro hr'
              rw [hdrop_next] at hr'
              apply hnone
              rw [hd]
              simp only [readArgs, readFrame, bind, Option.bind, Pure.pure]
              rw [ite_eq_left hle_rest]
              exact (by rw [hr'] : (readArgs (rem'' + 1) (rest.drop argLen)).bind _ = _)
            have hsnoc_arg : (PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off doneArgs) ∗
                ptsTo (rb.x1 + 8#64) .full (Arm64.leBytes64 (rb.x9 + 4#64))) =
                PtsToU64Array (rb0.x1 + 8#64) .full (cmdArgPtrs inBase off (doneArgs ++ [argBs])) := by
              have hsn := ptsToU64Array_snoc (rb0.x1 + 8#64) .full
                (cmdArgPtrs inBase off doneArgs) (rb.x9 + 4#64)
              have ha1 : (rb0.x1 + 8#64) + BitVec.ofNat 64 (8 * (cmdArgPtrs inBase off doneArgs).length) =
                  rb.x1 + 8#64 := by
                rw [cmdArgPtrs_length, bv64_add_ofNat, ← haddr_arg]
              have ha2 : cmdArgPtrs inBase off doneArgs ++ [rb.x9 + 4#64] =
                  cmdArgPtrs inBase off (doneArgs ++ [argBs]) := by
                rw [cmdArgPtrs_append]
                simp [cmdArgOffsets, hx9, curOff]
              rw [ha1, ha2] at hsn
              exact hsn
            have hsnoc_len : (PtsToU64Array (rb0.x1 + 0x800#64) .full
                  (doneArgs.map fun bs => BitVec.ofNat 64 bs.length) ∗
                ptsTo ((rb.x1 + 8#64) + 0x7f8#64) .full
                  (Arm64.leBytes64 ((CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64))) =
                PtsToU64Array (rb0.x1 + 0x800#64) .full
                  ((doneArgs ++ [argBs]).map fun bs => BitVec.ofNat 64 bs.length) := by
              have hsn := ptsToU64Array_snoc (rb0.x1 + 0x800#64) .full
                (doneArgs.map fun bs => BitVec.ofNat 64 bs.length)
                (BitVec.ofNat 64 argBs.length)
              have hl1 : (rb0.x1 + 0x800#64) +
                  BitVec.ofNat 64 (8 * (doneArgs.map fun bs => BitVec.ofNat 64 bs.length).length) =
                  (rb.x1 + 8#64) + 0x7f8#64 := by
                simp only [List.length_map]
                rw [bv64_add_ofNat rb0.x1 2048 (8 * doneArgs.length), ← haddr_len]
              rw [hl1] at hsn
              rw [List.map_append, List.map_singleton, hlen_zext,
                show b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat =
                  argBs.length from hargBs_len.symm]
              exact hsn
            have htail_arg_addr : (rb.x1 + 8#64) + 8#64 =
                rb0.x1 + BitVec.ofNat 64 (8 + 8 * (doneArgs ++ [argBs]).length) := by
              rw [haddr_arg, BitVec.add_assoc]; simp only [List.length_append, List.length_singleton]
              apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have htail_len_addr : ((rb.x1 + 8#64) + 0x7f8#64) + 8#64 =
                rb0.x1 + BitVec.ofNat 64 (2048 + 8 * (doneArgs ++ [argBs]).length) := by
              rw [haddr_len, BitVec.add_assoc]; simp only [List.length_append, List.length_singleton]
              apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have htail_cnt : 8 * (255 - doneArgs.length - 1) =
                8 * (255 - (doneArgs ++ [argBs]).length) := by
              simp only [List.length_append, List.length_singleton]; omega
            have hrd_ptr_eq :
                Arm64.word64OfBytesLE
                  (AtomSep.Pure.readSlice (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) 0 16) 0 +
                  (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
                inBase + BitVec.ofNat 64 (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs])) := by
              rw [word64_of_leBytes64_pair_0, hx9, hlen_zext, hcur'_eq, BitVec.add_assoc, BitVec.add_assoc]
              apply congrArg (inBase + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hrd_rem_eq :
                Arm64.word64OfBytesLE
                  (AtomSep.Pure.readSlice (Arm64.leBytes64 (rb.x9 + 4#64) ++ Arm64.leBytes64 (rb.x10 - 4#64)) 0 16) 8 -
                  (CmdPure.decodeU32le b0 b1 b2 b3).zeroExtend 64 =
                BitVec.ofNat 64 (inBytes.length - (off + 2 + cmdArgsWireLen (doneArgs ++ [argBs]))) := by
              rw [word64_of_leBytes64_pair_8, hx10, hsub4, hlen_zext, hcur'_eq]
              have h := bv64_sub_ofNat (m := inBytes.length - (curOff + 4)) (n := argLen)
                (by omega) (by omega)
              have hnat : inBytes.length - (curOff + 4) - argLen =
                  inBytes.length - (curOff + 4 + argLen) := by omega
              simpa [hnat] using h
            have hx1_next : rb_next.x1 = rb0.x1 + BitVec.ofNat 64 (8 * (doneArgs ++ [argBs]).length) := by
              dsimp only [rb_next]
              rw [hx1, BitVec.add_assoc]
              simp only [List.length_append, List.length_singleton]
              apply congrArg (rb0.x1 + ·); apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
            have hx8_next : rb_next.x8 = BitVec.ofNat 64 (rem'' + 1) := by
              dsimp only [rb_next]
              rw [hx8]
              have h := bv64_sub_ofNat (m := rem'' + 2) (n := 1) (by omega)
                (by have := nargs.isLt; omega)
              simpa using h
            refine Reaches.mono_pre ?_
              (ih (doneArgs ++ [argBs]) rb_next
                (by simp only [List.length_append, List.length_singleton]; omega)
                (by omega) hsome' hnone'
                ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq,
                  hcs.x25_eq, hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
                  hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq,
                  hcs.d15_eq⟩
                hx30 hx0 hx1_next hx8_next hrd_ptr_eq hrd_rem_eq)
            rw [← hrd_ptr_eq, ← hrd_rem_eq, ← hsnoc_arg, ← hsnoc_len, ← htail_arg_addr,
              ← htail_len_addr, ← htail_cnt]
            sep_cancel
          · -- `(rem'' + 2) - 1 == 0`: impossible!
            rw [hx8] at hne_z
            have h1 := bne_eq_false_iff_eq.mp hne_z
            have hnat := (ofNat64_eq_ofNat64_iff (by have := nargs.isLt; omega) (by decide)).mp h1
            omega

/-- `frc_cmd_parse_nextAtom` satisfies `frcCmdParseNextSpec` (`stackNeed = 0`). -/
public theorem frc_cmd_parse_next_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inBase : BitVec 64) (dq : Dfrac) (inBytes : List (BitVec 8)) (off : Nat) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_parse_nextAtom.id)
      (CodeAtomLoaded frc_cmd_parse_nextAtom pl)
      (frcCmdParseNextSpec inBase dq inBytes off) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdParseNextSpec, FrcCmdReaderOwn]
  apply Reaches.assert_pure
    (φ := (rb0.x0.toNat % 8 = 0 ∧ rb0.x0.toNat + 16 ≤ 2 ^ 64 ∧
        off ≤ inBytes.length ∧ inBytes.length < 2 ^ 64 ∧
        inBase.toNat + inBytes.length ≤ 2 ^ 64) ∧
      (rb0.x1.toNat % 8 = 0 ∧ rb0.x1.toNat + 4088 ≤ 2 ^ 64))
    (by sep_cancel)
  rintro ⟨⟨hrd_al, hrd_bnd, hoff, hin_lt, hin_bnd⟩, ⟨hcmd_al, hcmd_bnd⟩⟩
  sym_steps 2
  sym_branch hhs
  · -- `2 ≤ inBytes.length - off`
    have hge2 : 2 ≤ inBytes.length - off := by
      have hle := of_decide_eq_true hhs
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle
      omega
    have hdrop_ge2 : 2 ≤ (inBytes.drop off).length := by simp; omega
    rcases hd : inBytes.drop off with _ | ⟨op, _ | ⟨nargs, rest⟩⟩
    · rw [hd] at hdrop_ge2; simp at hdrop_ge2
    · rw [hd] at hdrop_ge2; simp at hdrop_ge2
    · have hrest_eq : rest = inBytes.drop (off + 2) := by
        have h1 : inBytes.drop (off + 2) = (inBytes.drop off).drop 2 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [h1, hd]; rfl
      have hslice2 : (inBytes.drop off).take 2 = [op, nargs] := by rw [hd]; rfl
      have hsplit_in := ptsTo_split_three_eq (base := inBase) (dq := dq) (bs := inBytes)
        (off := off) (len := 2) (by omega) (by omega)
      rw [hslice2] at hsplit_in
      have hsplit2 : ptsTo (inBase + BitVec.ofNat 64 off) dq [op, nargs] =
          (ptsTo (inBase + BitVec.ofNat 64 off) dq [op] ∗
            ptsTo (inBase + BitVec.ofNat 64 (off + 1)) dq [nargs]) := by
        have h := ptsTo_append (addr := inBase + BitVec.ofNat 64 off) (dq := dq)
          (bs1 := [op]) (bs2 := [nargs]) (by simp)
        have ha1 : inBase + BitVec.ofNat 64 off + BitVec.ofNat 64 1 =
            inBase + BitVec.ofNat 64 (off + 1) := bv64_add_ofNat inBase off 1
        simpa [ha1] using h
      have hcmd_u_split : ptsToUninit rb0.x1 4088 =
          (ptsToUninit rb0.x1 4 ∗ ptsToUninit (rb0.x1 + 4#64) 4 ∗
            ptsToUninit (rb0.x1 + 8#64) 2040 ∗ ptsToUninit (rb0.x1 + 0x800#64) 2040) := by
        have h1 : ptsToUninit rb0.x1 4088 =
            (ptsToUninit rb0.x1 4 ∗ ptsToUninit (rb0.x1 + 4#64) 4084) :=
          ptsToUninit_add (addr := rb0.x1) (m := 4) (n := 4084) (by decide)
        have h2 : ptsToUninit (rb0.x1 + 4#64) 4084 =
            (ptsToUninit (rb0.x1 + 4#64) 4 ∗ ptsToUninit (rb0.x1 + 8#64) 4080) := by
          have h := ptsToUninit_add (addr := rb0.x1 + 4#64) (m := 4) (n := 4080) (by decide)
          have ha : rb0.x1 + 4#64 + 4#64 = rb0.x1 + 8#64 := by rw [BitVec.add_assoc]; rfl
          rwa [ha] at h
        have h3 : ptsToUninit (rb0.x1 + 8#64) 4080 =
            (ptsToUninit (rb0.x1 + 8#64) 2040 ∗ ptsToUninit (rb0.x1 + 0x800#64) 2040) := by
          have h := ptsToUninit_add (addr := rb0.x1 + 8#64) (m := 2040) (n := 2040) (by decide)
          have ha : rb0.x1 + 8#64 + 2040#64 = rb0.x1 + 0x800#64 := by rw [BitVec.add_assoc]; rfl
          rwa [ha] at h
        rw [h1, h2, h3]
      refine Reaches.mono_pre (by rw [hsplit_in, hsplit2, hcmd_u_split]; exact Entails.rfl) ?_
      sym_steps 5
      apply with_cur_regs; intro rb_28
      refine Reaches.mono_pre
        (P' := CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_28 ∗ StackBelow rb0.sp 0 ∗
          ptsTo rb0.x0 .full
            (Arm64.leBytes64 (inBase + BitVec.ofNat 64 off) ++
             Arm64.leBytes64 (BitVec.ofNat 64 (inBytes.length - off))) ∗
          ptsTo inBase dq inBytes ∗
          ptsToU32 rb0.x1 .full (op.zeroExtend 32) ∗
          ptsToUninit (rb0.x1 + 4#64) 4 ∗
          ptsToUninit (rb0.x1 + 8#64) 2040 ∗
          ptsToUninit (rb0.x1 + 0x800#64) 2040)
        (by rw [← ptsToU64_pair_eq rb0.x0 .full, hsplit_in, hsplit2]; unfold ptsToU32; sep_cancel) ?_
      dsimp only [rb_28]
      sym_steps 2
      have hsub2 : BitVec.ofNat 64 (inBytes.length - off) - 2#64 =
          BitVec.ofNat 64 (inBytes.length - (off + 2)) := by
        have h := bv64_sub_ofNat (m := inBytes.length - off) (n := 2) hge2 (by omega)
        have hnat : inBytes.length - off - 2 = inBytes.length - (off + 2) := by omega
        simpa [hnat] using h
      sym_branch hzero
      · -- `nargs == 0`: zero arguments, jump to `+0x6c` (`mov w0, wzr; ret`)!
        have hnargs0 : nargs = 0#8 :=
          zext_byte_eq_ofNat (w := 64) (by decide) nargs 0 (by decide) (by simpa using hzero)
        subst hnargs0
        have hp_some : CmdPure.parseCmdOne (inBytes.drop off) = some (⟨op, []⟩, rest) := by
          rw [hd]; rfl
        sym_step
        sym_ret
        rw [← hd, hp_some]
        have hwf0 : FrcCmdWf rb0.x1 (cmdArgPtrs inBase off []) [] :=
          cmdArgPtrs_wf hoff hin_bnd hin_lt hp_some hcmd_al hcmd_bnd
        have hadd2 : inBase + BitVec.ofNat 64 off + 2#64 = inBase + BitVec.ofNat 64 (off + 2) :=
          bv64_add_ofNat inBase off 2
        dsimp only [FrcCmdReaderOwn, FrcCmdFullOwn, FrcCmdOwn, cmdArgsWireLen, cmdArgPtrs,
          cmdArgOffsets, List.length_nil, Nat.add_zero, Nat.mul_zero, Nat.sub_zero,
          PtsToU64Array, PtsToArray]
        simp only [List.map_nil, PtsToArrayAt]
        rw [ptsToU64_pair_eq rb0.x0 .full, ← hadd2, ← hsub2]
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_
          (pure_sepConj_intro_left ⟨?_, by omega, hrest_eq.symm⟩
            (sepConj_mono
              (pure_sepConj_intro_left ⟨hrd_al, by omega, by omega, hin_lt, by omega⟩ Entails.rfl)
              (sepConj_mono_left _ (pure_sepConj_intro_left hwf0 Entails.rfl))))
        · sep_cancel
        · decide
      · -- `nargs ≠ 0`: enter loop at `+0x34` with `rem' = nargs.toNat - 1`, `doneArgs = []`!
        have hnargs_pos : 0 < nargs.toNat := by
          rcases Nat.eq_zero_or_pos nargs.toNat with h0 | hpos
          · have h0' : nargs = 0#8 := BitVec.eq_of_toNat_eq h0
            subst h0'; simp at hzero
          · exact hpos
        apply with_cur_regs; intro rb_34
        have hadd2 : inBase + BitVec.ofNat 64 off + 2#64 = inBase + BitVec.ofNat 64 (off + 2) :=
          bv64_add_ofNat inBase off 2
        have hx9_34 : rb_34.x9 = inBase + BitVec.ofNat 64 (off + 2 + cmdArgsWireLen []) := rfl
        have hx8_34 : rb_34.x8 = BitVec.ofNat 64 (nargs.toNat - 1 + 1) := by
          dsimp only [rb_34]
          apply BitVec.eq_of_toNat_eq
          have := nargs.isLt
          simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : nargs.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : nargs.toNat - 1 + 1 < 2 ^ 64)]
          omega
        have hx1_34 : rb_34.x1 = rb0.x1 + BitVec.ofNat 64 (8 * ([] : List (List (BitVec 8))).length) := by
          dsimp only [rb_34]; simp
        have hsome0 : ∀ tailArgs rem,
            readArgs (nargs.toNat - 1 + 1) (inBytes.drop (off + 2 + cmdArgsWireLen [])) =
              some (tailArgs, rem) →
            CmdPure.parseCmdOne (inBytes.drop off) = some (⟨op, [] ++ tailArgs⟩, rem) := by
          intro tailArgs rem hr
          have hsub : nargs.toNat - 1 + 1 = nargs.toNat := by omega
          rw [hsub, cmdArgsWireLen_nil, Nat.add_zero, ← hrest_eq] at hr
          rw [hd]; simp [CmdPure.parseCmdOne, hr]
        have hnone0 :
            readArgs (nargs.toNat - 1 + 1) (inBytes.drop (off + 2 + cmdArgsWireLen [])) = none →
            CmdPure.parseCmdOne (inBytes.drop off) = none := by
          intro hr
          have hsub : nargs.toNat - 1 + 1 = nargs.toNat := by omega
          rw [hsub, cmdArgsWireLen_nil, Nat.add_zero, ← hrest_eq] at hr
          rw [hd]; simp [CmdPure.parseCmdOne, hr]
        rw [← hd]
        refine Reaches.mono_pre ?_
          (parse_next_loop_at_0x34 onExit pl inBase dq inBytes off op nargs rb0
            hsp0 hrd_al hrd_bnd hoff hin_lt hin_bnd hcmd_al hcmd_bnd
            (nargs.toNat - 1) [] rb_34 (by simp; omega) (by simp [cmdArgsWireLen]; omega)
            hsome0 hnone0
            (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
            rfl rfl hx1_34 hx8_34 hx9_34 hsub2)
        dsimp only [cmdArgsWireLen, cmdArgPtrs, cmdArgOffsets, List.length_nil,
          Nat.add_zero, Nat.mul_zero, Nat.sub_zero, PtsToU64Array, PtsToArray]
        simp only [List.map_nil, PtsToArrayAt]
        rw [← hadd2, ← hsub2]
        sep_cancel
  · -- `inBytes.length - off < 2`: fail at `+0xc`!
    have hlt2 : inBytes.length - off < 2 := by
      have hle := of_decide_eq_false hhs
      rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hle
      omega
    have hp_none : CmdPure.parseCmdOne (inBytes.drop off) = none := by
      have hdrop_lt : (inBytes.drop off).length < 2 := by simp; omega
      cases hd : inBytes.drop off with
      | nil => rfl
      | cons b0 r0 =>
        cases r0 with
        | nil => rfl
        | cons b1 r1 => rw [hd] at hdrop_lt; simp at hdrop_lt; omega
    apply with_cur_regs; intro rb_cur
    have hrd_u : (ptsToU64 rb0.x0 .full (inBase + BitVec.ofNat 64 off) ∗
        ptsToU64 (rb0.x0 + 8#64) .full (BitVec.ofNat 64 (inBytes.length - off))) ⊢
        |==> ptsToUninit rb0.x0 16 := by
      refine Entails.trans (bupd_sep_combine (ptsToU64_to_uninit_local _ _)
        (ptsToU64_to_uninit_local _ _)) (bupd_mono ?_)
      exact ptsToUninit_coalesce_entails (by rfl : rb0.x0 + BitVec.ofNat 64 8 = rb0.x0 + 8#64)
    refine reaches_bupd_pre
      (Entails.trans (by sep_cancel) (bupd_lift_right
        (CodeAtomLoaded frc_cmd_parse_nextAtom pl ∗ regsOwn rb_cur ∗ StackBelow rb0.sp 0 ∗
          ptsTo inBase dq inBytes ∗ ptsToUninit rb0.x1 4088) hrd_u))
      (Reaches.mono_pre (by sep_cancel)
        (parse_next_fail_at_0x0c onExit pl inBase dq inBytes off rb0 rb_cur hsp0
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
            rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl hp_none))

/-- Symbol-addressed `@[fn_spec]` contract for `frc_cmd_parse_next`. -/
@[fn_spec "frc_cmd_parse_next"]
public theorem frc_cmd_parse_next_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (inBase : BitVec 64) (dq : Dfrac) (inBytes : List (BitVec 8)) (off : Nat)
    (hsym : pl.symAddr "frc_cmd_parse_next" = pl.atomAddr frc_cmd_parse_nextAtom.id) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_parse_next")
      (CodeAtomLoaded frc_cmd_parse_nextAtom pl)
      (frcCmdParseNextSpec inBase dq inBytes off) := by
  rw [hsym]
  exact frc_cmd_parse_next_atom_ok onExit pl inBase dq inBytes off

/-! ## 9. Proof of `frc_cmd_arg_cstr` (`50` insns, `stackNeed = 64 + m.mallocStackNeed`) -/

private def cstrCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SepProp :=
  CodeAtomLoaded frc_cmd_arg_cstrAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ m.Ctx

private instance instSepPersistentCstrCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : SepPersistent (cstrCtx m) := by
  unfold cstrCtx; infer_instance

private structure CstrFramePreserved (rb0 rb : MachineRegs) : Prop where
  x24_eq : rb.x24 = rb0.x24
  x25_eq : rb.x25 = rb0.x25
  x26_eq : rb.x26 = rb0.x26
  x27_eq : rb.x27 = rb0.x27
  x28_eq : rb.x28 = rb0.x28
  sp_eq : rb.sp = rb0.sp - 0x40#64
  d8_eq : rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64
  d9_eq : rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64
  d10_eq : rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64
  d11_eq : rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64
  d12_eq : rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64
  d13_eq : rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64
  d14_eq : rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64
  d15_eq : rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem orr_wzr_w_eq (x : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 x))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  have h0 : BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 := rfl
  rw [h0, BitVec.zero_or]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  omega

private theorem cstr_epilogue_at_0x80 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (R : SepProp) (postRes : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hf : CstrFramePreserved rb0 rb)
    (hpost : R ⊢ postRes (BitVec.zeroExtend 64 (rb.x20.truncate 32))) :
    let sp' := rb0.sp - 0x40#64
    Reaches onExit (pl.atomAddr frc_cmd_arg_cstrAtom.id + 0x80#64)
      (cstrCtx m ∗
        regsOwn rb ∗
        StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcCmdArgCstrStackNeed m) ∗ postRes rb'.x0) := by
  intro sp'
  have hcode : cstrCtx m ⊢ CodeAtomLoaded frc_cmd_arg_cstrAtom pl := sepConj_elim_left _ _
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have hsp_restore : rb.sp + 0x40#64 = rb0.sp := by
    rw [hsp_eq]; dsimp only [sp']; rw [BitVec.sub_add_cancel]
  have hsp_al : sp'.toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bnd
  have hrb_sp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_eq]; exact hsp_al
  refine Reaches.mono_pre (by rw [← hsp_eq]; exact Entails.rfl) ?_
  sym_steps 5
  have hrecl_10 : (ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
      ptsToUninit (sp' + 0x18#64) 8) ⊢ |==> ptsToUninit (sp' + 0x10#64) 16 := by
    have h1 : ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ⊢
        |==> ptsToUninit (sp' + 0x10#64) 8 :=
      ptsTo_uninit_of_full _ (Arm64.leBytes64 rb0.x23)
    refine Entails.trans (bupd_sep_combine h1 (bupd_intro _)) (bupd_mono ?_)
    have hadj : (sp' + 0x10#64) + BitVec.ofNat 64 8 = sp' + 0x18#64 := by
      rw [BitVec.add_assoc]; rfl
    exact ptsToUninit_coalesce_entails hadj
  apply with_cur_regs; intro rb_ret
  refine reaches_bupd_pre
    (Entails.trans (by rw [hsp_eq]; sep_perm) (bupd_lift_right
      (cstrCtx m ∗ regsOwn rb_ret ∗ StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗ R)
      hrecl_10)) ?_
  dsimp only [rb_ret, frcCmdArgCstrStackNeed]
  have hstack_eq : 64 + m.mallocStackNeed - 64 = m.mallocStackNeed := Nat.add_sub_cancel_left _ _
  have hpair_0 := word64_of_leBytes64_pair_0
  have hpair_8 := word64_of_leBytes64_pair_8
  sym_stack_free
  sym_ret
  rw [orr_wzr_w_eq]
  exact Entails.trans (Entails.trans (by sep_cancel) hpost) (bupd_intro _)

private theorem cstr_fail_at_0x7c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (rb0 rb : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hf : CstrFramePreserved rb0 rb)
    (hnone : (if hi : (rb0.x1.truncate 32).toNat < args.length then
        CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = none) :
    let sp' := rb0.sp - 0x40#64
    Reaches onExit (pl.atomAddr frc_cmd_arg_cstrAtom.id + 0x7c#64)
      (cstrCtx m ∗
        regsOwn rb ∗
        StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        ptsToUninit rb0.x2 8 ∗
        FrcOptOutU64Uninit rb0.x3 ∗
        m.Heap physAvail slotsAvail)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcCmdArgCstrStackNeed m) ∗
        (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail).post rb0 rb') := by
  intro sp'
  have hcode : cstrCtx m ⊢ CodeAtomLoaded frc_cmd_arg_cstrAtom pl := sepConj_elim_left _ _
  sym_step
  apply with_cur_regs; intro rb_80
  refine Reaches.mono_pre (by sep_perm)
    (cstr_epilogue_at_0x80 m rb0 rb_80
      (FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        ptsToUninit rb0.x2 8 ∗
        FrcOptOutU64Uninit rb0.x3 ∗
        m.Heap physAvail slotsAvail)
      (fun rv =>
        FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        match (if hi : (rb0.x1.truncate 32).toNat < args.length then
            CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) with
        | some bs =>
          ∃ₛ (sPtr : BitVec 64),
            ⌜rv = 0#64 ∧ sPtr ≠ 0#64 ∧ sPtr.toNat % 16 = 0 ∧
              sPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
              sPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToU64 rb0.x2 .full sPtr ∗
            FrcOptOutU64 rb0.x3 (BitVec.ofNat 64 bs.length) ∗
            ptsTo sPtr .full (bs ++ [0#8]) ∗
            m.Block sPtr (bs.length + 1) ∗
            m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (bs.length + 1))
              (slotsAvail - Mallocng.Pure.mallocSlotsCost (bs.length + 1))
        | none =>
          ⌜rv = 1#64⌝ ∗
          ptsToUninit rb0.x2 8 ∗
          FrcOptOutU64Uninit rb0.x3 ∗
          m.Heap physAvail slotsAvail)
      hsp0 hsp_bnd
      ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
        hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
      ?_)
  rw [hnone]
  refine sepConj_mono_right _ (sepConj_mono_right _
    (pure_sepConj_intro_left (by dsimp only [rb_80]; decide) Entails.rfl))

private theorem cstr_store_at_0xb0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (rb0 rb : MachineRegs) (bs : List (BitVec 8)) (sPtr : BitVec 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hf : CstrFramePreserved rb0 rb)
    (hsome : (if hi : (rb0.x1.truncate 32).toNat < args.length then
        CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = some bs)
    (hs_nz : sPtr ≠ 0#64) (hs_al : sPtr.toNat % 16 = 0)
    (hs_va : sPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT)
    (hs_bnd : sPtr.toNat + (bs.length + 1) ≤ 2 ^ 64)
    (hx0 : rb.x0 = sPtr) (hx19 : rb.x19 = BitVec.ofNat 64 bs.length)
    (hx23 : rb.x23 = rb0.x2) (hx22 : rb.x22 = rb0.x3) :
    let sp' := rb0.sp - 0x40#64
    Reaches onExit (pl.atomAddr frc_cmd_arg_cstrAtom.id + 0xb0#64)
      (cstrCtx m ∗
        regsOwn rb ∗
        StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        ptsTo sPtr .full bs ∗
        ptsToUninit (sPtr + BitVec.ofNat 64 bs.length) 1 ∗
        ptsToUninit rb0.x2 8 ∗
        FrcOptOutU64Uninit rb0.x3 ∗
        m.Block sPtr (bs.length + 1) ∗
        m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (bs.length + 1))
          (slotsAvail - Mallocng.Pure.mallocSlotsCost (bs.length + 1)))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (frcCmdArgCstrStackNeed m) ∗
        (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail).post rb0 rb') := by
  intro sp'
  have hcode : cstrCtx m ⊢ CodeAtomLoaded frc_cmd_arg_cstrAtom pl := sepConj_elim_left _ _
  have hnul_addr : rb.x0 + rb.x19 = sPtr + BitVec.ofNat 64 bs.length := by rw [hx0, hx19]
  sym_steps 3
  have htr0 : BitVec.truncate 8 0#64 = 0#8 := rfl
  have happ : (ptsTo sPtr .full bs ∗ ptsTo (sPtr + BitVec.ofNat 64 bs.length) .full [0#8]) =
      ptsTo sPtr .full (bs ++ [0#8]) := by
    have h := ptsTo_append (addr := sPtr) (dq := .full) (bs1 := bs) (bs2 := [0#8])
      (by simp; omega)
    exact h.symm
  sym_branch hnull
  · -- `out_len == NULL` (`rb0.x3 = 0#64`)
    have hx3_zero : rb0.x3 = 0#64 := by rw [hx22] at hnull; exact beq_iff_eq.mp hnull
    apply with_cur_regs; intro rb_80
    refine Reaches.mono_pre (by rw [hx0, htr0]; dsimp only [sp']; sep_perm)
      (cstr_epilogue_at_0x80 m rb0 rb_80
        (FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
          FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
          ptsTo sPtr .full bs ∗
          ptsTo (sPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsTo rb0.x2 .full (Arm64.leBytes64 sPtr) ∗
          FrcOptOutU64Uninit rb0.x3 ∗
          m.Block sPtr (bs.length + 1) ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (bs.length + 1))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (bs.length + 1)))
        (fun rv =>
          (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail).post rb0
            { rb_80 with x0 := rv })
        hsp0 hsp_bnd
        ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        ?_)
    dsimp only [frcCmdArgCstrSpec]
    rw [hsome]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ sPtr)
    refine pure_sepConj_intro_left ⟨by dsimp only [rb_80]; decide, hs_nz, hs_al, hs_va, hs_bnd⟩ ?_
    unfold FrcOptOutU64Uninit FrcOptOutU64 ptsToU64
    simp only [hx3_zero, ite_true]
    rw [← happ]
    sep_cancel
  · -- `out_len ≠ NULL` (`rb0.x3 ≠ 0#64`)
    have hx3_nz : rb0.x3 ≠ 0#64 := by
      rw [hx22] at hnull; exact beq_eq_false_iff_ne.mp hnull
    have hopt_u : FrcOptOutU64Uninit rb0.x3 = ptsToUninit rb0.x3 8 := by
      unfold FrcOptOutU64Uninit; simp only [hx3_nz, ite_false]
    refine Reaches.mono_pre (by rw [hopt_u]; exact Entails.rfl) ?_
    sym_steps 2
    apply with_cur_regs; intro rb_80
    refine Reaches.mono_pre (by rw [hx0, hx19, htr0]; dsimp only [sp']; sep_perm)
      (cstr_epilogue_at_0x80 m rb0 rb_80
        (FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
          FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
          ptsTo sPtr .full bs ∗
          ptsTo (sPtr + BitVec.ofNat 64 bs.length) .full [0#8] ∗
          ptsTo rb0.x2 .full (Arm64.leBytes64 sPtr) ∗
          ptsTo rb0.x3 .full (Arm64.leBytes64 (BitVec.ofNat 64 bs.length)) ∗
          m.Block sPtr (bs.length + 1) ∗
          m.Heap (physAvail - Mallocng.Pure.mallocPhysCost (bs.length + 1))
            (slotsAvail - Mallocng.Pure.mallocSlotsCost (bs.length + 1)))
        (fun rv =>
          (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail).post rb0
            { rb_80 with x0 := rv })
        hsp0 hsp_bnd
        ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
          hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
        ?_)
    dsimp only [frcCmdArgCstrSpec]
    rw [hsome]
    refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
    refine Entails.trans ?_ (sepExists_intro _ sPtr)
    refine pure_sepConj_intro_left ⟨by dsimp only [rb_80]; decide, hs_nz, hs_al, hs_va, hs_bnd⟩ ?_
    unfold FrcOptOutU64 ptsToU64
    simp only [hx3_nz, ite_false]
    rw [← happ]
    sep_cancel

private theorem mem_of_getElem_eq {α : Type} {xs : List α} {j : Nat} (hj : j < xs.length)
    {v : α} (h : xs[j]'hj = v) : v ∈ xs := by
  rw [← h]; exact List.getElem_mem hj

private theorem not_mem_take_succ {α : Type} {xs : List α} {j : Nat} (hj : j < xs.length) {v : α}
    (hprev : v ∉ xs.take j) (hne : xs[j]'hj ≠ v) : v ∉ xs.take (j + 1) := by
  rw [List.take_succ_eq_append_getElem hj]
  intro hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hprev h1
  · simp only [List.mem_singleton] at h2
    exact hne h2.symm

private theorem cstr_scan_loop_at_0x34 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_malloc_nonempty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x5c = none)
    (hven_memcpy : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x70 = none)
    (rb0 : MachineRegs)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bnd : 64 ≤ rb0.sp.toNat)
    (hi : (rb0.x1.truncate 32).toNat < args.length)
    (hi_p : (rb0.x1.truncate 32).toNat < argPtrs.length)
    (harg_bnd : (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p).toNat +
      (args[(rb0.x1.truncate 32).toNat]'hi).length ≤ 2 ^ 64)
    (harg_lt64 : (args[(rb0.x1.truncate 32).toNat]'hi).length < 2 ^ 64)
    (hbudget : CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) =
        some (args[(rb0.x1.truncate 32).toNat]'hi) →
      (args[(rb0.x1.truncate 32).toNat]'hi).length + 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      Mallocng.Pure.mallocPhysCost ((args[(rb0.x1.truncate 32).toNat]'hi).length + 1) ≤ physAvail ∧
      Mallocng.Pure.mallocSlotsCost ((args[(rb0.x1.truncate 32).toNat]'hi).length + 1) ≤ slotsAvail) :
    let argBs := args[(rb0.x1.truncate 32).toNat]'hi
    let argPtr := argPtrs[(rb0.x1.truncate 32).toNat]'hi_p
    let sp' := rb0.sp - 0x40#64
    ∀ (remLen j : Nat) (rb : MachineRegs),
      j + (remLen + 1) = argBs.length →
      0#8 ∉ argBs.take j →
      CstrFramePreserved rb0 rb →
      rb.x2 = rb0.x2 →
      rb.x3 = rb0.x3 →
      rb.x8 = BitVec.ofNat 64 j →
      rb.x19 = BitVec.ofNat 64 argBs.length →
      rb.x20 = argPtr →
      Reaches onExit (pl.atomAddr frc_cmd_arg_cstrAtom.id + 0x34#64)
        (cstrCtx m ∗
          regsOwn rb ∗
          StackBelow sp' m.mallocStackNeed ∗
          ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
          ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
          ptsToUninit (sp' + 0x18#64) 8 ∗
          ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
          ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
          FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
          FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
          ptsToUninit rb0.x2 8 ∗
          FrcOptOutU64Uninit rb0.x3 ∗
          m.Heap physAvail slotsAvail)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (frcCmdArgCstrStackNeed m) ∗
          (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail).post rb0 rb') := by
  intro argBs argPtr sp' remLen
  have hcode : cstrCtx m ⊢ CodeAtomLoaded frc_cmd_arg_cstrAtom pl := sepConj_elim_left _ _
  have hargBs_bnd : argPtr.toNat + argBs.length ≤ 2 ^ 64 := harg_bnd
  have hargBs_lt : argBs.length < 2 ^ 64 := harg_lt64
  have hslice_eq : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
      ptsTo argPtr dqArg argBs := by
    unfold FrcCmdArgSliceOpt
    simp only [hi, dite_true, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p,
      Option.getD_some, argPtr, argBs]
  induction remLen with
  | zero =>
    intro j rb hlen hno0 hf hx2 hx3 hx8 hx19 hx20
    have hj : j < argBs.length := by omega
    have hsplit1 : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
        (ptsTo argPtr dqArg (argBs.take j) ∗
          ptsTo (argPtr + BitVec.ofNat 64 j) dqArg [argBs[j]'hj] ∗
          ptsTo (argPtr + BitVec.ofNat 64 (j + 1)) dqArg (argBs.drop (j + 1))) := by
      rw [hslice_eq]
      have h := ptsTo_split_three_eq (base := argPtr) (dq := dqArg) (bs := argBs)
        (off := j) (len := 1) (by omega) (by omega)
      have htake1 : (argBs.drop j).take 1 = [argBs[j]'hj] := by
        rw [List.drop_eq_getElem_cons hj]; rfl
      rwa [htake1] at h
    have haddr_j : rb.x20 + rb.x8 = argPtr + BitVec.ofNat 64 j := by rw [hx20, hx8]
    refine Reaches.mono_pre (by rw [hsplit1]; exact Entails.rfl) ?_
    sym_step
    apply with_cur_regs; intro rb_38
    refine Reaches.mono_pre
      (P' := cstrCtx m ∗ regsOwn rb_38 ∗ StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        ptsToUninit rb0.x2 8 ∗
        FrcOptOutU64Uninit rb0.x3 ∗
        m.Heap physAvail slotsAvail)
      (by rw [hsplit1]; sep_perm) ?_
    dsimp only [rb_38]
    sym_branch hnul
    · -- `argBs[j] == 0#8` -> fail at `+0x7c`
      have hbj0 : argBs[j]'hj = 0#8 :=
        zext_byte_eq_ofNat (w := 64) (by decide) (argBs[j]'hj) 0 (by decide) (by simpa using hnul)
      have hmem0 : 0#8 ∈ argBs := mem_of_getElem_eq hj hbj0
      have hnone : (if hi : (rb0.x1.truncate 32).toNat < args.length then
          CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = none := by
        rw [dite_eq_left hi]
        unfold CmdPure.decodeArgCstr
        split
        · rfl
        · rename_i hnot0; exact absurd (List.contains_iff_mem.mpr hmem0) hnot0
      apply with_cur_regs; intro rb_7c
      exact Reaches.mono_pre (by sep_perm)
        (cstr_fail_at_0x7c m dqCmd dqArg op argPtrs args physAvail slotsAvail rb0 rb_7c
          hsp0 hsp_bnd
          ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
          hnone)
    · -- `argBs[j] ≠ 0#8` and `j + 1 = argBs.length`: NUL-free!
      have hbj_nz : argBs[j]'hj ≠ 0#8 := by
        intro h; rw [h] at hnul; simp at hnul
      have hno0_all : 0#8 ∉ argBs := by
        have h1 := not_mem_take_succ hj hno0 hbj_nz
        have heq : j + 1 = argBs.length := by omega
        rwa [heq, List.take_length] at h1
      have hdec_some : CmdPure.decodeArgCstr argBs = some argBs :=
        (CmdPure.decodeArgCstr_eq_some_iff argBs).mpr hno0_all
      obtain ⟨hmax_req, hphys_ok, hslots_ok⟩ := hbudget hdec_some
      have hargBs_max : argBs.length + 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ := hmax_req
      have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 argBs.length := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      sym_steps 2
      sym_branch hne_len
      · -- `j + 1 != argBs.length`: impossible!
        rw [hx19, hx8, hj1] at hne_len; simp at hne_len
      · -- `cmn x19, #1` (`x19 + 1 == 0`)
        sym_step
        sym_branch hcmn
        · -- `argBs.length + 1 == 0 (mod 2^64)`: impossible since `argBs.length + 1 ≤ MAX_MALLOC_REQ`
          have hadd1_eq : BitVec.ofNat 64 argBs.length + 1#64 = BitVec.ofNat 64 (argBs.length + 1) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            have hml : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
            omega
          rw [hx19, hadd1_eq] at hcmn
          have h0 := beq_iff_eq.mp hcmn
          have hml : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
          have := (ofNat64_eq_ofNat64_iff (by omega) (by decide)).mp h0
          omega
        · -- `malloc(argBs.length + 1)` + `memcpy(s, argPtr, argBs.length)` -> `cstr_store_at_0xb0`
          sym_steps 3
          have hmalloc : AbiCallOk onExit (pl.symAddr "malloc") (cstrCtx m)
              (mallocNonOomSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
            m.malloc_ok_in_ctx (by unfold cstrCtx; sep_cancel) physAvail slotsAvail
          have hreq_eq : (rb.x19 + 1#64).toNat = argBs.length + 1 := by
            rw [hx19]
            have hml : Mallocng.Pure.MAX_MALLOC_REQ < 2 ^ 64 := by decide
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
            omega
          have hreq_max : (rb.x19 + 1#64).toNat ≤ Mallocng.Pure.MAX_MALLOC_REQ := by
            rw [hreq_eq]; exact hmax_req
          have hreq_phys : Mallocng.Pure.mallocPhysCost (rb.x19 + 1#64).toNat ≤ physAvail := by
            rw [hreq_eq]; exact hphys_ok
          have hreq_slots : Mallocng.Pure.mallocSlotsCost (rb.x19 + 1#64).toNat ≤ slotsAvail := by
            rw [hreq_eq]; exact hslots_ok
          have hs_malloc : m.mallocStackNeed ≤ m.mallocStackNeed := Nat.le_refl _
          have hsp_eq : rb.sp = sp' := hf.sp_eq
          have hsp_al : sp'.toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bnd
          have hrb_sp_al : rb.sp.toNat % 16 = 0 := by rw [hsp_eq]; exact hsp_al
          refine Reaches.mono_pre (by rw [← hsp_eq]; exact Entails.rfl) ?_
          sym_call hmalloc
          let sPtr := rb_ret.x0
          have hcs_m := hcs
          apply Reaches.assert_pure
            (φ := sPtr ≠ 0#64 ∧ sPtr.toNat % 16 = 0 ∧
              sPtr.toNat + (rb.x19 + 1#64).toNat ≤ USER_VA_LIMIT ∧
              sPtr.toNat + (rb.x19 + 1#64).toNat ≤ 2 ^ 64)
            (by sep_cancel)
          rintro ⟨hs_nz, hs_al, hs_va, hs_bnd⟩
          rw [hreq_eq] at hs_va hs_bnd ⊢
          sym_branch hnull_s
          · exact absurd (beq_iff_eq.mp hnull_s) hs_nz
          · have hsplit_s : ptsToUninit sPtr (argBs.length + 1) =
                (ptsToUninit sPtr argBs.length ∗
                  ptsToUninit (sPtr + BitVec.ofNat 64 argBs.length) 1) :=
              ptsToUninit_add (addr := sPtr) (m := argBs.length) (n := 1) (by omega)
            refine Reaches.mono_pre (by rw [hsplit_s, hslice_eq, ← hx20]; exact Entails.rfl) ?_
            sym_steps 3
            have hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (cstrCtx m)
                (VerifiedLibraries.MuslRust.memcpyUninitSpec dqArg argBs) :=
              AbiCallOk.mono_ctx
                (by unfold cstrCtx; rw [memcpyAtom_eq_muslRust]; sep_cancel)
                (VerifiedLibraries.MuslRust.memcpy_uninit_sym_ok dqArg argBs
                  (by rw [← memcpyAtom_eq_muslRust]; exact hsym_memcpy))
            have hs_memcpy : 0 ≤ m.mallocStackNeed := Nat.zero_le _
            have hx19_toNat : rb.x19.toNat = argBs.length := by
              rw [hx19, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hargBs_lt]
            have hsrc_bnd : rb.x20.toNat + rb.x19.toNat ≤ 2 ^ 64 := by
              rw [hx20, hx19_toNat]; exact hargBs_bnd
            have hdst_bnd : sPtr.toNat + rb.x19.toNat ≤ 2 ^ 64 := by
              rw [hx19_toNat]; omega
            sym_call hmemcpy
            sym_steps 2
            apply with_cur_regs; intro rb_b0
            have hsome_out : (if hi : (rb0.x1.truncate 32).toNat < args.length then
                CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = some argBs := by
              rw [dite_eq_left hi]; exact hdec_some
            refine Reaches.mono_pre (by rw [hsp_eq, hslice_eq, hx20]; dsimp only [sp', sPtr]; sep_cancel)
              (cstr_store_at_0xb0 m dqCmd dqArg op argPtrs args physAvail slotsAvail
                rb0 rb_b0 argBs sPtr hsp0 hsp_bnd
                ⟨by dsimp only [rb_b0]; exact hf.x24_eq,
                  by dsimp only [rb_b0]; exact hf.x25_eq,
                  by dsimp only [rb_b0]; exact hf.x26_eq,
                  by dsimp only [rb_b0]; exact hf.x27_eq,
                  by dsimp only [rb_b0]; exact hf.x28_eq,
                  by dsimp only [rb_b0]; exact hf.sp_eq,
                  by dsimp only [rb_b0]; rw [hcs.d8_eq, hcs_m.d8_eq, hf.d8_eq],
                  by dsimp only [rb_b0]; rw [hcs.d9_eq, hcs_m.d9_eq, hf.d9_eq],
                  by dsimp only [rb_b0]; rw [hcs.d10_eq, hcs_m.d10_eq, hf.d10_eq],
                  by dsimp only [rb_b0]; rw [hcs.d11_eq, hcs_m.d11_eq, hf.d11_eq],
                  by dsimp only [rb_b0]; rw [hcs.d12_eq, hcs_m.d12_eq, hf.d12_eq],
                  by dsimp only [rb_b0]; rw [hcs.d13_eq, hcs_m.d13_eq, hf.d13_eq],
                  by dsimp only [rb_b0]; rw [hcs.d14_eq, hcs_m.d14_eq, hf.d14_eq],
                  by dsimp only [rb_b0]; rw [hcs.d15_eq, hcs_m.d15_eq, hf.d15_eq]⟩
                hsome_out hs_nz hs_al hs_va hs_bnd
                rfl
                (by dsimp only [rb_b0]; exact hx19)
                (by dsimp only [rb_b0]; exact hx2)
                (by dsimp only [rb_b0]; exact hx3))
  | succ rem' ih =>
    intro j rb hlen hno0 hf hx2 hx3 hx8 hx19 hx20
    have hj : j < argBs.length := by omega
    have hsplit1 : FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat =
        (ptsTo argPtr dqArg (argBs.take j) ∗
          ptsTo (argPtr + BitVec.ofNat 64 j) dqArg [argBs[j]'hj] ∗
          ptsTo (argPtr + BitVec.ofNat 64 (j + 1)) dqArg (argBs.drop (j + 1))) := by
      rw [hslice_eq]
      have h := ptsTo_split_three_eq (base := argPtr) (dq := dqArg) (bs := argBs)
        (off := j) (len := 1) (by omega) (by omega)
      have htake1 : (argBs.drop j).take 1 = [argBs[j]'hj] := by
        rw [List.drop_eq_getElem_cons hj]; rfl
      rwa [htake1] at h
    have haddr_j : rb.x20 + rb.x8 = argPtr + BitVec.ofNat 64 j := by rw [hx20, hx8]
    refine Reaches.mono_pre (by rw [hsplit1]; exact Entails.rfl) ?_
    sym_step
    apply with_cur_regs; intro rb_38
    refine Reaches.mono_pre
      (P' := cstrCtx m ∗ regsOwn rb_38 ∗ StackBelow sp' m.mallocStackNeed ∗
        ptsTo sp' .full (Arm64.leBytes64 rb0.x29 ++ Arm64.leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (Arm64.leBytes64 rb0.x23) ∗
        ptsToUninit (sp' + 0x18#64) 8 ∗
        ptsTo (sp' + 0x20#64) .full (Arm64.leBytes64 rb0.x22 ++ Arm64.leBytes64 rb0.x21) ∗
        ptsTo (sp' + 0x30#64) .full (Arm64.leBytes64 rb0.x20 ++ Arm64.leBytes64 rb0.x19) ∗
        FrcCmdOwn rb0.x0 dqCmd op argPtrs args ∗
        FrcCmdArgSliceOpt dqArg argPtrs args (rb0.x1.truncate 32).toNat ∗
        ptsToUninit rb0.x2 8 ∗
        FrcOptOutU64Uninit rb0.x3 ∗
        m.Heap physAvail slotsAvail)
      (by rw [hsplit1]; sep_perm) ?_
    dsimp only [rb_38]
    sym_branch hnul
    · -- `argBs[j] == 0#8` -> fail at `+0x7c`
      have hbj0 : argBs[j]'hj = 0#8 :=
        zext_byte_eq_ofNat (w := 64) (by decide) (argBs[j]'hj) 0 (by decide) (by simpa using hnul)
      have hmem0 : 0#8 ∈ argBs := mem_of_getElem_eq hj hbj0
      have hnone : (if hi : (rb0.x1.truncate 32).toNat < args.length then
          CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = none := by
        rw [dite_eq_left hi]
        unfold CmdPure.decodeArgCstr
        split
        · rfl
        · rename_i hnot0; exact absurd (List.contains_iff_mem.mpr hmem0) hnot0
      apply with_cur_regs; intro rb_7c
      exact Reaches.mono_pre (by sep_perm)
        (cstr_fail_at_0x7c m dqCmd dqArg op argPtrs args physAvail slotsAvail rb0 rb_7c
          hsp0 hsp_bnd
          ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
            hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
          hnone)
    · -- `argBs[j] ≠ 0#8` and `j + 1 < argBs.length` -> continue loop!
      have hbj_nz : argBs[j]'hj ≠ 0#8 := by
        intro h; rw [h] at hnul; simp at hnul
      have hno0' := not_mem_take_succ hj hno0 hbj_nz
      have hj1 : BitVec.ofNat 64 j + 1#64 = BitVec.ofNat 64 (j + 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      sym_steps 2
      sym_branch hne_len
      · apply with_cur_regs; intro rb_next
        exact Reaches.mono_pre (by sep_perm)
          (ih (j + 1) rb_next (by omega) hno0'
            ⟨hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq, hf.x28_eq, hf.sp_eq,
              hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq, hf.d13_eq, hf.d14_eq, hf.d15_eq⟩
            hx2 hx3 (by dsimp only [rb_next]; rw [hx8, hj1]) hx19 hx20)
      · rw [hx19, hx8, hj1] at hne_len
        have heq := bne_eq_false_iff_eq.mp hne_len
        have := (ofNat64_eq_ofNat64_iff hargBs_lt (by omega)).mp heq
        omega

/-- `frc_cmd_arg_cstrAtom` satisfies `frcCmdArgCstrSpec` (`stackNeed = 64 + m.mallocStackNeed`). -/
public theorem frc_cmd_arg_cstr_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_malloc_nonempty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x5c = none)
    (hven_memcpy : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x70 = none)
    (hven_malloc_empty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0xa8 = none) :
    AbiCallOk onExit (pl.atomAddr frc_cmd_arg_cstrAtom.id)
      (CodeAtomLoaded frc_cmd_arg_cstrAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ m.Ctx)
      (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [frcCmdArgCstrSpec, frcCmdArgCstrStackNeed]
  change Reaches onExit _ (cstrCtx m ∗ _) _
  apply Reaches.assert_pure
    (φ := (∀ (hi : (rb0.x1.truncate 32).toNat < args.length),
        CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) =
          some (args[(rb0.x1.truncate 32).toNat]'hi) →
          (args[(rb0.x1.truncate 32).toNat]'hi).length + 1 ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
          Mallocng.Pure.mallocPhysCost ((args[(rb0.x1.truncate 32).toNat]'hi).length + 1) ≤ physAvail ∧
          Mallocng.Pure.mallocSlotsCost ((args[(rb0.x1.truncate 32).toNat]'hi).length + 1) ≤ slotsAvail) ∧
      FrcCmdWf rb0.x0 argPtrs args)
    (by unfold FrcCmdOwn; sep_cancel)
  rintro ⟨hbudget_all, hpure_cmd⟩
  have ⟨hcmd_al, hcmd_bnd, hlen_p, hlt256, harg_bnds⟩ := hpure_cmd
  have hcode : cstrCtx m ⊢ CodeAtomLoaded frc_cmd_arg_cstrAtom pl := sepConj_elim_left _ _
  sym_stack_alloc 64
  have hsp_al : (rb0.sp - 0x40#64).toNat % 16 = 0 := sp_sub64_aligned16 hsp0 hsp_bound
  have hsp_frame_split : ptsToUninit (rb0.sp - 64#64) 64 =
      (ptsToUninit (rb0.sp - 0x40#64) 16 ∗
        ptsToUninit (rb0.sp - 0x40#64 + 0x10#64) 8 ∗
        ptsToUninit (rb0.sp - 0x40#64 + 0x18#64) 8 ∗
        ptsToUninit (rb0.sp - 0x40#64 + 0x20#64) 16 ∗
        ptsToUninit (rb0.sp - 0x40#64 + 0x30#64) 16) := by
    have h1 := ptsToUninit_add (addr := rb0.sp - 64#64) (m := 16) (n := 48) (by decide)
    have h2 := ptsToUninit_add (addr := rb0.sp - 64#64 + 16#64) (m := 8) (n := 40) (by decide)
    have h3 := ptsToUninit_add (addr := rb0.sp - 64#64 + 16#64 + 8#64) (m := 8) (n := 32) (by decide)
    have h4 := ptsToUninit_add (addr := rb0.sp - 64#64 + 16#64 + 8#64 + 8#64) (m := 16) (n := 16) (by decide)
    have ha1 : rb0.sp - 64#64 + 16#64 + 8#64 = rb0.sp - 0x40#64 + 0x18#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha2 : rb0.sp - 64#64 + 16#64 + 8#64 + 8#64 = rb0.sp - 0x40#64 + 0x20#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
    have ha3 : rb0.sp - 64#64 + 16#64 + 8#64 + 8#64 + 16#64 = rb0.sp - 0x40#64 + 0x30#64 := by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl
    rw [h1, h2, h3, h4, ha3, ha2, ha1]
  have hstack_sub : 64 + m.mallocStackNeed - 64 = m.mallocStackNeed := Nat.add_sub_cancel_left _ _
  refine Reaches.mono_pre
    (by rw [hsp_frame_split, hstack_sub]; dsimp only [FrcCmdOwn]; exact Entails.rfl) ?_
  sym_steps 7
  sym_branch hhs
  · -- Out of bounds: `i ≥ args.length` -> fail at `+0x7c`
    have hnot : ¬ (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mp
        (of_decide_eq_true hhs)
      omega
    have hnone : (if hi : (rb0.x1.truncate 32).toNat < args.length then
        CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = none :=
      dite_eq_right hnot
    apply with_cur_regs; intro rb_7c
    refine Reaches.mono_pre (by unfold FrcCmdOwn; sep_cancel)
      (cstr_fail_at_0x7c m dqCmd dqArg op argPtrs args physAvail slotsAvail rb0 rb_7c
        hsp0 hsp_bound
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        hnone)
  · -- In bounds: `hi : i < args.length`
    have hi : (rb0.x1.truncate 32).toNat < args.length := by
      have hcmp := mt (le_ofNat32_iff (by omega : args.length < 2 ^ 32) (rb0.x1.truncate 32)).mpr
        (of_decide_eq_false hhs)
      omega
    have hi_p : (rb0.x1.truncate 32).toNat < argPtrs.length := by omega
    have harg_bndi : (argPtrs[(rb0.x1.truncate 32).toNat]'hi_p).toNat +
        (args[(rb0.x1.truncate 32).toNat]'hi).length ≤ 2 ^ 64 := by
      have h := (harg_bnds _ hi).1
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_p, Option.getD_some] at h
      exact h
    have harg_lt64 : (args[(rb0.x1.truncate 32).toNat]'hi).length < 2 ^ 64 := (harg_bnds _ hi).2
    have hflen := focus_cmd_len (cmdPtr := rb0.x0) (dq := dqCmd) hi
    have hfarg := focus_cmd_arg (cmdPtr := rb0.x0) (dq := dqCmd) hi_p
    refine Reaches.mono_pre (by rw [hflen, hfarg]; exact Entails.rfl) ?_
    have huxtw := add_uxtw3_eq rb0.x0 rb0.x1
    sym_steps 2
    sym_branch hlen0
    · -- Empty string (`args[i].length == 0`): jump to `+0x98`, `malloc(1)`, store NUL -> `+0xb0`
      have hlen_zero : (args[(rb0.x1.truncate 32).toNat]'hi).length = 0 :=
        (ofNat64_eq_ofNat64_iff harg_lt64 (by decide)).mp (beq_iff_eq.mp hlen0)
      have harg_nil : args[(rb0.x1.truncate 32).toNat]'hi = [] := List.eq_nil_of_length_eq_zero hlen_zero
      have hdec_nil : CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) =
          some (args[(rb0.x1.truncate 32).toNat]'hi) := by
        rw [harg_nil]; rfl
      obtain ⟨hmax_req, hphys_ok, hslots_ok⟩ := hbudget_all hi hdec_nil
      rw [hlen_zero] at hmax_req hphys_ok hslots_ok
      sym_steps 4
      have hmalloc : AbiCallOk onExit (pl.symAddr "malloc") (cstrCtx m)
          (mallocNonOomSpec m.Heap m.Block physAvail slotsAvail m.mallocStackNeed) :=
        m.malloc_ok_in_ctx (by unfold cstrCtx; sep_cancel) physAvail slotsAvail
      have hs_malloc : m.mallocStackNeed ≤ m.mallocStackNeed := Nat.le_refl _
      have h1_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := by decide
      sym_call hmalloc
      apply Reaches.assert_pure
        (φ := rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
          rb_ret.x0.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ USER_VA_LIMIT ∧
          rb_ret.x0.toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 2 ^ 64)
        (by sep_cancel)
      rintro ⟨hs_nz, hs_al, hs_va, hs_bnd⟩
      rw [h1_toNat] at hs_va hs_bnd ⊢
      sym_branch hnull_s
      · exact absurd (beq_iff_eq.mp hnull_s) hs_nz
      · apply with_cur_regs; intro rb_b0
        have hsome_nil : (if hi : (rb0.x1.truncate 32).toNat < args.length then
            CmdPure.decodeArgCstr (args[(rb0.x1.truncate 32).toNat]'hi) else none) = some [] := by
          rw [dite_eq_left hi, harg_nil]; rfl
        have hpts_nil : ptsTo rb_ret.x0 .full ([] : List (BitVec 8)) = emp := ptsTo_nil _ _
        have hadd0 : rb_ret.x0 + BitVec.ofNat 64 ([] : List (BitVec 8)).length = rb_ret.x0 :=
          BitVec.add_zero rb_ret.x0
        refine Reaches.mono_pre ?_
          (cstr_store_at_0xb0 m dqCmd dqArg op argPtrs args physAvail slotsAvail
            rb0 rb_b0 [] rb_ret.x0 hsp0 hsp_bound
            ⟨rfl, rfl, rfl, rfl, rfl, rfl,
              by dsimp only [rb_b0]; exact hcs.d8_eq,
              by dsimp only [rb_b0]; exact hcs.d9_eq,
              by dsimp only [rb_b0]; exact hcs.d10_eq,
              by dsimp only [rb_b0]; exact hcs.d11_eq,
              by dsimp only [rb_b0]; exact hcs.d12_eq,
              by dsimp only [rb_b0]; exact hcs.d13_eq,
              by dsimp only [rb_b0]; exact hcs.d14_eq,
              by dsimp only [rb_b0]; exact hcs.d15_eq⟩
            hsome_nil hs_nz hs_al (by simpa using hs_va) (by simpa using hs_bnd)
            rfl
            (by dsimp only [rb_b0]; rw [hlen_zero]; rfl)
            rfl rfl)
        rw [hpts_nil, hadd0]
        unfold FrcCmdOwn
        rw [hflen, hfarg]
        refine Entails.trans ?_
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_left _ (pure_sepConj_intro_left hpure_cmd Entails.rfl))))))))))
        sep_cancel
    · -- Non-empty string (`0 < args[i].length`): enter NUL-scan loop at `+0x34`!
      have hlen_pos : 0 < (args[(rb0.x1.truncate 32).toNat]'hi).length := by
        rcases Nat.eq_zero_or_pos (args[(rb0.x1.truncate 32).toNat]'hi).length with h0 | hpos
        · have h0' : BitVec.ofNat 64 (args[(rb0.x1.truncate 32).toNat]'hi).length = 0#64 := by
            rw [h0]
          exact absurd h0' (beq_eq_false_iff_ne.mp hlen0)
        · exact hpos
      sym_steps 2
      apply with_cur_regs; intro rb_34
      refine Reaches.mono_pre ?_
        (cstr_scan_loop_at_0x34 m dqCmd dqArg op argPtrs args physAvail slotsAvail
          hsym_memcpy hven_malloc_nonempty hven_memcpy rb0 hsp0 hsp_bound
          hi hi_p harg_bndi harg_lt64 (hbudget_all hi)
          ((args[(rb0.x1.truncate 32).toNat]'hi).length - 1) 0 rb_34
          (by omega) (by simp)
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          rfl rfl rfl rfl rfl)
      unfold FrcCmdOwn
      rw [hflen, hfarg]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_left _ (pure_sepConj_intro_left hpure_cmd Entails.rfl))))))))))
      sep_cancel

/-- Symbol-addressed `@[fn_spec]` contract for `frc_cmd_arg_cstr`. -/
@[fn_spec "frc_cmd_arg_cstr"]
public theorem frc_cmd_arg_cstr_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "frc_cmd_arg_cstr" = pl.atomAddr frc_cmd_arg_cstrAtom.id)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_malloc_nonempty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x5c = none)
    (hven_memcpy : pl.veneerAt frc_cmd_arg_cstrAtom.id 0x70 = none)
    (hven_malloc_empty : pl.veneerAt frc_cmd_arg_cstrAtom.id 0xa8 = none) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_cstr")
      (CodeAtomLoaded frc_cmd_arg_cstrAtom pl ∗ CodeAtomLoaded memcpyAtom pl ∗ m.Ctx)
      (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail) := by
  rw [hsym]
  exact frc_cmd_arg_cstr_atom_ok m dqCmd dqArg op argPtrs args physAvail slotsAvail
    hsym_memcpy hven_malloc_nonempty hven_memcpy hven_malloc_empty

/-! ## 10. Context-Lift Convenience Wrappers (`FrcCmdArgsPlacement`, `FrcCmdArgsCtx`) -/

/-- Lift `frc_cmd_parse_next_sym_ok` into any context entailing `FrcCmdArgsCtx pl`. -/
public theorem frc_cmd_parse_next_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FrcCmdArgsPlacement pl) {ctx : SepProp} (hctx : ctx ⊢ FrcCmdArgsCtx pl)
    (inBase : BitVec 64) (dq : Dfrac) (inBytes : List (BitVec 8)) (off : Nat) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_parse_next") ctx
      (frcCmdParseNextSpec inBase dq inBytes off) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold FrcCmdArgsCtx; sep_cancel))
    (frc_cmd_parse_next_sym_ok inBase dq inBytes off hpl.sym_parse_next)

/-- Lift `frc_cmd_arg_i32le_sym_ok` into any context entailing `FrcCmdArgsCtx pl`. -/
public theorem frc_cmd_arg_i32le_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FrcCmdArgsPlacement pl) {ctx : SepProp} (hctx : ctx ⊢ FrcCmdArgsCtx pl)
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_i32le") ctx
      (frcCmdArgI32leSpec dqCmd dqArg op argPtrs args) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold FrcCmdArgsCtx; sep_cancel))
    (frc_cmd_arg_i32le_sym_ok dqCmd dqArg op argPtrs args hpl.sym_arg_i32le)

/-- Lift `frc_cmd_arg_opt_u32le_sym_ok` into any context entailing `FrcCmdArgsCtx pl`. -/
public theorem frc_cmd_arg_opt_u32le_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FrcCmdArgsPlacement pl) {ctx : SepProp} (hctx : ctx ⊢ FrcCmdArgsCtx pl)
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8))) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_opt_u32le") ctx
      (frcCmdArgOptU32leSpec dqCmd dqArg op argPtrs args) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold FrcCmdArgsCtx; sep_cancel))
    (frc_cmd_arg_opt_u32le_sym_ok dqCmd dqArg op argPtrs args hpl.sym_arg_opt_u32le)

/-- Lift `frc_cmd_arg_cstr_sym_ok` into any context entailing `FrcCmdArgsCtx pl ∗ m.Ctx`. -/
public theorem frc_cmd_arg_cstr_in_ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (hpl : FrcCmdArgsPlacement pl)
    {ctx : SepProp} (hctx : ctx ⊢ FrcCmdArgsCtx pl ∗ m.Ctx)
    (dqCmd dqArg : Dfrac) (op : BitVec 8)
    (argPtrs : List (BitVec 64)) (args : List (List (BitVec 8)))
    (physAvail slotsAvail : Nat) :
    AbiCallOk onExit (pl.symAddr "frc_cmd_arg_cstr") ctx
      (frcCmdArgCstrSpec m dqCmd dqArg op argPtrs args physAvail slotsAvail) :=
  AbiCallOk.mono_ctx (Entails.trans hctx (by unfold FrcCmdArgsCtx; sep_cancel))
    (frc_cmd_arg_cstr_sym_ok m dqCmd dqArg op argPtrs args physAvail slotsAvail
      hpl.sym_arg_cstr hpl.sym_memcpy hpl.ven_cstr_malloc_nonempty hpl.ven_cstr_memcpy
      hpl.ven_cstr_malloc_empty)

end VerifiedLibraries.FrcCli
