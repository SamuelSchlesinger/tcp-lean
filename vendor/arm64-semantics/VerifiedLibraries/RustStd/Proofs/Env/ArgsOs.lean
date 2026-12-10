/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsBase
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsLoop

/-!
# `std::env::args_os` Verification (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOs`)

Verifies `_RNvNtCsiKaSbYLw9fL_3std3env7args_os` (`rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom`, `480` B)
for arbitrary command-line argument lists `args : List (List (BitVec 8))` (`args.length < 2 ^ 31`,
covering both `args = []` and `1 ≤ args.length` with `arg.length ≤ MAX_ARG_STRLEN` and `0#8 ∉ arg`):
1. `argsOsStateSpec` + `args_os_state_atom_ok` / `args_os_state_sym_ok`: generic state-threaded
   verification over any `rustAllocStateSpec` provider,
2. `argsOsSpec` + `args_os_atom_ok` / `@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"] args_os_sym_ok`:
   standard `(heap : Nat → Nat → SepProp)` + `(block : BitVec 64 → Nat → SepProp)` verification with
   exact `argsOsPhysCost args` and `argsOsSlotsCost args` budgets,
3. `args_os_mallocng_sym_ok`: turnkey composition over
   `m : MallocngIface onExit pl` and crate-local `___rust_alloc` / `___rust_no_alloc_shim_is_unstable_v2`
   shim atoms.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-! ## 1. Top-Level `std::env::args_os` Specifications -/

/-- Generic state-threaded AAPCS64 specification for `std::env::args_os() -> ArgsOs` (returned via
    32-byte `sret` pointer in `rb.x8`) reading `ARGC` (`unixGlobalsAddr pl + 24#64`) and `ARGV`
    (`unixGlobalsAddr pl + 32#64`). -/
def argsOsStateSpec {State : Type} (pl : LinkPlacement)
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State) : AbiSpec where
  stackNeed := 128 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x8 ≠ 0#64 ∧
      rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
      args.length < 2 ^ 31 ∧
      (0 < args.length →
        argvPtr ≠ 0#64 ∧
        argvPtr.toNat % 8 = 0 ∧
        argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
      (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
      argsOsStateValid stepAlloc validAlloc args st⌝ ∗
    ptsToUninit rb.x8 32 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    pool st
  post := fun rb _rb' =>
    ArgsOsOwn block rb.x8 args ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    pool (argsOsStepState stepAlloc args st)

#derive_abi_frames argsOsStateSpec

/-- Standard `Mallocng`-budgeted AAPCS64 specification for `std::env::args_os() -> ArgsOs` over
    arbitrary `args : List (List (BitVec 8))` (`args.length < 2 ^ 31`, `24 * args.length ≤ MAX_MALLOC_REQ`). -/
def argsOsSpec (pl : LinkPlacement)
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 128 + allocStackNeed
  pre := fun rb =>
    ⌜rb.x8 ≠ 0#64 ∧
      rb.x8.toNat % 8 = 0 ∧
      rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
      args.length < 2 ^ 31 ∧
      24 * args.length ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      (0 < args.length →
        argvPtr ≠ 0#64 ∧
        argvPtr.toNat % 8 = 0 ∧
        argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
      (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
      argsOsPhysCost args ≤ physAvail ∧
      argsOsSlotsCost args ≤ slotsAvail⌝ ∗
    ptsToUninit rb.x8 32 ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    heap physAvail slotsAvail
  post := fun rb _rb' =>
    ArgsOsOwn block rb.x8 args ∗
    ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
    ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
    ArgvCstrsOwn argvPtr dqArr args ∗
    heap (physAvail - argsOsPhysCost args) (slotsAvail - argsOsSlotsCost args)

#derive_abi_frames argsOsSpec

/-! ## 2. Arithmetic & Bitfield Helpers for Prologue (`+0x00 .. +0x9c`) -/

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocStateSpec_frameX16 rustAllocStateSpec_frameX30
  strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

private theorem unix_globals_slot24_32_facts {pl : LinkPlacement}
    (hal : (unixGlobalsAddr pl).toNat % 8 = 0)
    (hbnd : (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64) :
    (unixGlobalsAddr pl + 24#64).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl + 24#64).toNat + 8 ≤ 2 ^ 64 ∧
    (unixGlobalsAddr pl + 32#64).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl + 32#64).toNat + 8 ≤ 2 ^ 64 := by
  let M := 2 ^ 64
  have _ : (unixGlobalsAddr pl).toNat + 64 ≤ M := hbnd
  have h24 : (unixGlobalsAddr pl + 24#64).toNat = (unixGlobalsAddr pl).toNat + 24 := by
    rw [BitVec.toNat_add, show (24#64 : BitVec 64).toNat = 24 from rfl]
    exact Nat.mod_eq_of_lt (by change (unixGlobalsAddr pl).toNat + 24 < M; omega)
  have h32 : (unixGlobalsAddr pl + 32#64).toNat = (unixGlobalsAddr pl).toNat + 32 := by
    rw [BitVec.toNat_add, show (32#64 : BitVec 64).toNat = 32 from rfl]
    exact Nat.mod_eq_of_lt (by change (unixGlobalsAddr pl).toNat + 32 < M; omega)
  change (unixGlobalsAddr pl + 24#64).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl + 24#64).toNat + 8 ≤ M ∧
    (unixGlobalsAddr pl + 32#64).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl + 32#64).toNat + 8 ≤ M
  omega

private theorem mul24_ubfm_eq {n : Nat} (hn : n < 2 ^ 31) :
    (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then
      (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) <<< 3
     else
      ((BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)) &&&
        BitVec.ofNat 64 (Nat.shiftLeft 1 61 - 1)) <<< 3) =
    BitVec.ofNat 64 (24 * n) := by
  have hcond : (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true := rfl
  simp only [hcond, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  have hn64 : n < 2 ^ 64 := by omega
  have h2n : n * 2 < 2 ^ 64 := by omega
  have h3n : n + n * 2 < 2 ^ 64 := by omega
  have h24n : (n + n * 2) * 8 < 2 ^ 64 := by omega
  have hl1 : (BitVec.ofNat 64 n <<< 1).toNat = n * 2 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, Nat.shiftLeft_eq]
    change (n * 2) % 2 ^ 64 = n * 2
    exact Nat.mod_eq_of_lt h2n
  have hadd : (BitVec.ofNat 64 n + (BitVec.ofNat 64 n <<< 1)).toNat = n + n * 2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hl1]
    exact Nat.mod_eq_of_lt h3n
  rw [BitVec.toNat_shiftLeft, hadd, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  change ((n + n * 2) * 8) % 2 ^ 64 = (24 * n) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h24n, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hP : P ⊢ regsOwn rb ∗ R)
    (hk : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hP (hk rb rfl)

private theorem reaches_pure_5th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C D R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ D ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ D ∗ R)) := by ac_rfl
  rw [heq]; exact Reaches.pure_left hk

/-! ## 3. Generic State-Threaded Verification (`args_os_state_atom_ok`) -/

set_option maxHeartbeats 800000 in
/-- Atom-level verification of `rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom` against
    `argsOsStateSpec` for arbitrary `args : List (List (BitVec 8))` (`args.length < 2 ^ 31`). -/
theorem args_os_state_atom_ok {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.atomAddr stdEnvArgsOsAtom.id) ctx
      (argsOsStateSpec pl pool block stepAlloc validAlloc allocStackNeed
        argvPtr dqArgc dqArgv dqArr args st) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [argsOsStateSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (128 + allocStackNeed) ∗
        (⌜rb.x8 ≠ 0#64 ∧
          rb.x8.toNat % 8 = 0 ∧
          rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
          (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
          args.length < 2 ^ 31 ∧
          (0 < args.length →
            argvPtr ≠ 0#64 ∧
            argvPtr.toNat % 8 = 0 ∧
            argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
          (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
          argsOsStateValid stepAlloc validAlloc args st⌝ ∗
        ptsToUninit rb.x8 32 ∗
        ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
        ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
        ArgvCstrsOwn argvPtr dqArr args ∗
        pool st)) =
      (⌜rb.x8 ≠ 0#64 ∧
          rb.x8.toNat % 8 = 0 ∧
          rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
          (unixGlobalsAddr pl).toNat % 8 = 0 ∧
          (unixGlobalsAddr pl).toNat + 64 ≤ 2 ^ 64 ∧
          args.length < 2 ^ 31 ∧
          (0 < args.length →
            argvPtr ≠ 0#64 ∧
            argvPtr.toNat % 8 = 0 ∧
            argvPtr.toNat + 8 * args.length ≤ 2 ^ 64) ∧
          (∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN) ∧
          argsOsStateValid stepAlloc validAlloc args st⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (128 + allocStackNeed) ∗
          ptsToUninit rb.x8 32 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 args.length) ∗
          ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
          ArgvCstrsOwn argvPtr dqArr args ∗
          pool st)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left
    fun ⟨hsret_nz, hsret_al, hsret_bnd, hunix_al, hunix_bnd, hn_lt, hargv_if, hlen_all, hvalid⟩ => ?_
  obtain ⟨hunix24_al, hunix24_bnd, hunix32_al, hunix32_bnd⟩ :=
    unix_globals_slot24_32_facts hunix_al hunix_bnd
  refine Reaches.mono_pre (sepConj_mono_left _ (argsOs_dup_code_ctx hcode)) ?_
  sym_stack_alloc 128
  have hstk_sub : 128 + allocStackNeed - 128 = allocStackNeed :=
    Nat.add_sub_cancel_left 128 allocStackNeed
  rw [hstk_sub]
  have hsp_bound : 128 ≤ rb.sp.toNat := by omega
  have hsp0_al : (rb.sp - 128#64).toNat % 16 = 0 := by
    have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 128 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 128) % 16 = 0; omega
  have hsp0_bnd : (rb.sp - 128#64).toNat + 128 ≤ 2 ^ 64 := by
    have _ := rb.sp.isLt
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 128 ≤ rb.sp.toNat; omega))]
    change (rb.sp.toNat - 128) + 128 ≤ 2 ^ 64; omega
  sym_steps
  sym_branch hbr_argv0
  · -- Path 1: `argvPtr = 0#64` (`args = []`), jumps to `+0x60` -> `+0x6c`
    have hargv_z : argvPtr = 0#64 := eq_of_beq hbr_argv0
    have hargs_nil : args = [] := by
      cases args with
      | nil => rfl
      | cons a rest =>
        exfalso
        exact (hargv_if (by simp)).1 hargv_z
    subst hargs_nil
    sym_steps 3
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rbEpi hrbEpi => ?_
    have h8_32 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
    let R_nil : SepProp :=
      ctx ∗
      ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 ([] : List (List (BitVec 8))).length) ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
      ArgvCstrsOwn argvPtr dqArr [] ∗
      pool st
    refine Reaches.mono_pre
      (P' := CodeAtomLoaded stdEnvArgsOsAtom pl ∗ regsOwn rbEpi ∗
        StackBelow (rb.sp - 128#64) allocStackNeed ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗
        argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
        ptsToUninit rb.x8 32 ∗ R_nil)
      (by dsimp only [R_nil, argsOsCalleeSaved32]; exact Entails.of_eq (by ac_rfl)) ?_
    refine args_os_epilogue_6c_ok rb rbEpi 8#64 0 allocStackNeed R_nil _
      hsp hsp_bound hsp0_al hsp0_bnd hsret_al hsret_bnd (by decide)
      (by subst hrbEpi; rfl)
      (by subst hrbEpi; rfl)
      (by subst hrbEpi; exact h8_32)
      (by subst hrbEpi; rfl)
      (by subst hrbEpi; rfl)
      (by subst hrbEpi; rfl)
      (by subst hrbEpi; exact {}) ?_
    dsimp only [R_nil, argsOsStepState]
    simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, ArgsOsOwn_nil]
    have h8_add0 : (8#64 : BitVec 64) + BitVec.ofNat 64 0 = 8#64 := rfl
    have h0_bv : BitVec.ofNat 64 0 = 0#64 := rfl
    rw [h8_add0, h0_bv]
    have hsret_pure : rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64 :=
      ⟨hsret_nz, hsret_al, hsret_bnd⟩
    sep_cancel
  · -- Path 2: `argvPtr ≠ 0#64`, loads `ARGC` at `+0x30..+0x54`
    have hargv_nz : argvPtr ≠ 0#64 := fun hz => by subst hz; simp at hbr_argv0
    sym_steps
    sym_branch hbr_ls
    · -- `args.length ≤ 0x0555_5555_5555_5555` (`+0x9c: cbz x1, 0x16c`)
      have hubfm := mul24_ubfm_eq hn_lt
      rw [hubfm]
      cases args with
      | nil =>
        -- Subcase 2a: `args = []` (`argc = 0`), jumps to `+0x16c .. +0x184` -> `+0x6c`
        simp only [List.length_nil, Nat.mul_zero]
        have h0_bv : BitVec.ofNat 64 0 = 0#64 := rfl
        rw [h0_bv]
        sym_branch hbr_x1_0
        sym_steps 4
        have h8_32 : BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 := rfl
        have hpair8 := ptsToU64_pair_eq ((rb.sp - 128#64) + 8#64) 0#64 8#64
        have hu24 :
            ptsTo ((rb.sp - 128#64) + 24#64) .full (leBytes64 0#64) =
              ptsToU64 ((rb.sp - 128#64) + 24#64) .full 0#64 := rfl
        rw [h8_32]
        (conv => arg 3; rw [hpair8, hu24])
        sym_branch hbr_x25_nz
        sym_steps 2
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rbEpi hrbEpi => ?_
        let R_nil : SepProp :=
          ctx ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
          ArgvCstrsOwn argvPtr dqArr [] ∗
          pool st
        have hbupd_sp :
            (CodeAtomLoaded stdEnvArgsOsAtom pl ∗ regsOwn rbEpi ∗
              (ptsToUninit (rb.sp - 128#64) 8 ∗
                ptsToU64 ((rb.sp - 128#64) + 8#64) .full 0#64 ∗
                ptsToU64 (((rb.sp - 128#64) + 8#64) + 8#64) .full 8#64 ∗
                ptsToU64 ((rb.sp - 128#64) + 24#64) .full 0#64) ∗
              StackBelow (rb.sp - 128#64) allocStackNeed ∗
              argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
              ptsToUninit rb.x8 32 ∗ R_nil) ⊢
            |==> (CodeAtomLoaded stdEnvArgsOsAtom pl ∗ regsOwn rbEpi ∗
              StackBelow (rb.sp - 128#64) allocStackNeed ∗
              ptsToUninit (rb.sp - 128#64) 32 ∗
              argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
              ptsToUninit rb.x8 32 ∗ R_nil) := by
          have hsp32 := spSlots8_24_to_uninit (rb.sp - 128#64) 0#64 8#64 0#64
          refine Entails.trans
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsp32))) ?_
          refine Entails.trans
            (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _))) ?_
          refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
          refine Entails.trans (bupd_frame_l _ _) ?_
          apply bupd_mono
          sep_cancel
        refine Reaches.mono_pre
          (by dsimp only [R_nil, argsOsCalleeSaved32]; exact Entails.of_eq (by ac_rfl))
          (Reaches.bupd_left hbupd_sp ?_)
        refine args_os_epilogue_6c_ok rb rbEpi 8#64 0 allocStackNeed R_nil _
          hsp hsp_bound hsp0_al hsp0_bnd hsret_al hsret_bnd (by decide)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; rfl)
          (by subst hrbEpi; exact {}) ?_
        dsimp only [R_nil, argsOsStepState]
        simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, ArgsOsOwn_nil]
        have h8_0 : (8#64 : BitVec 64) + BitVec.ofNat 64 0 = 8#64 := rfl
        have h0_eq : BitVec.ofNat 64 0 = 0#64 := rfl
        rw [h8_0, h0_eq]
        have hsret_pure : rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64 :=
          ⟨hsret_nz, hsret_al, hsret_bnd⟩
        sep_cancel
      | cons arg0 rest =>
        -- Subcase 2b: `args = arg0 :: rest` (`1 ≤ n`), allocates `24 * n` buffer and runs loop
        let n := (arg0 :: rest).length
        have hn_pos : 0 < n := by simp [n]
        obtain ⟨_, hargv_al, hargv_bnd⟩ := hargv_if hn_pos
        dsimp only [argsOsStateValid] at hvalid
        obtain ⟨hval_buf, hval_elems⟩ := hvalid
        have h24n_toNat : (BitVec.ofNat 64 (24 * n)).toNat = 24 * n := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have h24n_nz : BitVec.ofNat 64 (24 * n) ≠ 0#64 := by
          intro hz
          have := congrArg BitVec.toNat hz
          rw [h24n_toNat] at this
          change 24 * n = 0 at this
          omega
        have hn_nz : BitVec.ofNat 64 n ≠ 0#64 := by
          intro hz
          have hn_toNat : (BitVec.ofNat 64 n).toNat = n := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have := congrArg BitVec.toNat hz
          rw [hn_toNat] at this
          change n = 0 at this
          omega
        change Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x9c#64) _ _
        sym_branch hbr_x1_0
        · exfalso; exact h24n_nz (eq_of_beq hbr_x1_0)
        · have hven_a4 := hven 0xa4
          have hven_b0 := hven 0xb0
          sym_steps 1
          sym_call hshim_ok
          have hcs_sh0 := hcs
          sym_steps 2
          have halloc_buf_pre :
              validAlloc (BitVec.ofNat 64 (24 * n)).toNat
                (BitVec.zeroExtend 64 (BitVec.truncate 32 8#64)).toNat st := by
            rw [h24n_toNat]
            exact hval_buf
          have halloc_st0 := halloc_ok st
          sym_call halloc_st0
          have hcs_al0 := hcs
          obtain ⟨bufPtr, hbufPtr⟩ : ∃ p : BitVec 64, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
          rw [hbufPtr]
          refine reaches_pure_5th fun ⟨hbuf_nz, hbuf_al, hbuf_va0, hbuf_64_0⟩ => ?_
          have h24r_toNat : (BitVec.ofNat 64 (24 * (rest.length + 1))).toNat = 24 * n := h24n_toNat
          rw [h24r_toNat] at hbuf_va0 hbuf_64_0 ⊢
          sym_steps
          sym_branch hbr_buf0
          · exfalso; exact hbuf_nz (eq_of_beq hbr_buf0)
          · sym_steps 2
            have h8_pair :
                ptsTo ((rb.sp - 128#64) + 8#64) .full
                    (leBytes64 (BitVec.ofNat 64 (rest.length + 1)) ++ leBytes64 bufPtr) =
                  (ptsToU64 ((rb.sp - 128#64) + 8#64) .full (BitVec.ofNat 64 n) ∗
                    ptsToU64 (((rb.sp - 128#64) + 8#64) + 8#64) .full bufPtr) :=
              ptsToU64_pair_eq _ _ _
            have h24_u64 :
                ptsTo ((rb.sp - 128#64) + 24#64) .full (leBytes64 0#64) =
                  ptsToU64 ((rb.sp - 128#64) + 24#64) .full 0#64 := rfl
            (conv => arg 3; rw [h8_pair, h24_u64])
            sym_branch hbr_n0
            · exfalso; exact hn_nz (eq_of_beq hbr_n0)
            · sym_steps 3
              refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rb0 hrb0 => ?_
              have hsimd0 : RtSimdCalleeSaved rb rb0 := by
                subst hrb0
                exact RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs {} hcs_sh0 {}) hcs_al0 {}
              have hargv0_add : argvPtr + BitVec.ofNat 64 (8 * 0) = argvPtr := by simp
              have hbuf0_add : bufPtr + BitVec.ofNat 64 (24 * 0) = bufPtr := by simp
              have hn_len : 24 * (rest.length + 1) = 24 * n := by simp [n]
              let R_loop : SepProp :=
                CodeAtomLoaded stdEnvArgsOsAtom pl ∗
                ptsToUninit (rb.sp - 128#64) 8 ∗
                argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
                ptsToUninit rb.x8 32 ∗
                block bufPtr (24 * n) ∗
                ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
                ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr
              refine Reaches.mono_pre
                (P' := ctx ∗ regsOwn rb0 ∗
                  StackBelow (rb.sp - 128#64) allocStackNeed ∗
                  ptsToU64 ((rb.sp - 128#64) + 8#64) .full (BitVec.ofNat 64 n) ∗
                  ptsToU64 (((rb.sp - 128#64) + 8#64) + 8#64) .full bufPtr ∗
                  ptsToU64 ((rb.sp - 128#64) + 24#64) .full 0#64 ∗
                  ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * 0)) dqArr (arg0 :: rest) ∗
                  ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * 0)) (24 * (rest.length + 1)) ∗
                  pool (stepAlloc (24 * n) st) ∗ R_loop)
                (by
                  rw [hargv0_add, hbuf0_add, hn_len]
                  dsimp only [R_loop, argsOsCalleeSaved32, n]
                  exact Entails.of_eq (by ac_rfl)) ?_
              refine args_os_loop_from_100 pool block stepAlloc validAlloc allocStackNeed
                (rb.sp - 128#64) rb.x8 bufPtr argvPtr 0#64 0 n dqArr arg0 rest
                (stepAlloc (24 * n) st) rb0 R_loop _
                hcode hven hshim_ok halloc_ok hstrlen hmemcpy
                (by simp [n]; omega) hn_lt hsp0_al hsp0_bnd hargv_al hargv_bnd
                hbuf_nz hbuf_al hbuf_64_0 hlen_all hval_elems
                (by subst hrb0; rfl)
                (by subst hrb0; rfl)
                (by subst hrb0; rfl)
                (by subst hrb0; rfl)
                (by subst hrb0; rfl)
                (by subst hrb0; rfl)
                (by subst hrb0; rfl) ?_
              intro rbEpi he_sp he_x19 he_x20 he_x8 he_x26 he_x28 hsimd_loop
              dsimp only [R_loop]
              rw [hargv0_add, hbuf0_add]
              let R_epi : SepProp :=
                ctx ∗
                ArgvCstrsOwn argvPtr dqArr (arg0 :: rest) ∗
                OsStringArrayOwn block bufPtr (arg0 :: rest) ∗
                block bufPtr (24 * n) ∗
                pool (argsOsStepElems stepAlloc (arg0 :: rest) (stepAlloc (24 * n) st)) ∗
                ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
                ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr
              have hbupd_sp :
                  (CodeAtomLoaded stdEnvArgsOsAtom pl ∗ regsOwn rbEpi ∗
                    (ptsToUninit (rb.sp - 128#64) 8 ∗
                      ptsToU64 ((rb.sp - 128#64) + 8#64) .full (BitVec.ofNat 64 n) ∗
                      ptsToU64 (((rb.sp - 128#64) + 8#64) + 8#64) .full bufPtr ∗
                      ptsToU64 ((rb.sp - 128#64) + 24#64) .full (BitVec.ofNat 64 n)) ∗
                    StackBelow (rb.sp - 128#64) allocStackNeed ∗
                    argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
                    ptsToUninit rb.x8 32 ∗ R_epi) ⊢
                  |==> (CodeAtomLoaded stdEnvArgsOsAtom pl ∗ regsOwn rbEpi ∗
                    StackBelow (rb.sp - 128#64) allocStackNeed ∗
                    ptsToUninit (rb.sp - 128#64) 32 ∗
                    argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
                    ptsToUninit rb.x8 32 ∗ R_epi) := by
                have hsp32 := spSlots8_24_to_uninit (rb.sp - 128#64)
                  (BitVec.ofNat 64 n) bufPtr (BitVec.ofNat 64 n)
                refine Entails.trans
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hsp32))) ?_
                refine Entails.trans
                  (sepConj_mono_right _ (sepConj_mono_right _ (bupd_frame_r _ _))) ?_
                refine Entails.trans (sepConj_mono_right _ (bupd_frame_l _ _)) ?_
                refine Entails.trans (bupd_frame_l _ _) ?_
                apply bupd_mono
                sep_cancel
              refine Reaches.mono_pre
                (by dsimp only [R_epi]; exact Entails.of_eq (by ac_rfl))
                (Reaches.bupd_left hbupd_sp ?_)
              have hex28 : rbEpi.x28 = rb.x28 := by
                rw [he_x28]; subst hrb0; rfl
              refine args_os_epilogue_6c_ok rb rbEpi bufPtr n allocStackNeed R_epi _
                hsp hsp_bound hsp0_al hsp0_bnd hsret_al hsret_bnd hn_lt
                he_sp he_x19 he_x20 he_x8 he_x26 hex28 (hsimd0.trans hsimd_loop) ?_
              dsimp only [R_epi, argsOsStepState]
              change _ ⊢
                ArgsOsOwn block rb.x8 (arg0 :: rest) ∗
                ptsToU64 (unixGlobalsAddr pl + 24#64) dqArgc (BitVec.ofNat 64 n) ∗
                ptsToU64 (unixGlobalsAddr pl + 32#64) dqArgv argvPtr ∗
                ArgvCstrsOwn argvPtr dqArr (arg0 :: rest) ∗
                pool (if 0 < n then argsOsStepElems stepAlloc (arg0 :: rest) (stepAlloc (24 * n) st)
                  else st)
              simp only [hn_pos, ↓reduceIte]
              have hbuf_pos : 0 < bufPtr.toNat :=
                Nat.pos_of_ne_zero fun hz => hbuf_nz (BitVec.eq_of_toNat_eq hz)
              have hva_lim : USER_VA_LIMIT = 2 ^ 48 := rfl
              have hbuf_lt63 : bufPtr.toNat < 2 ^ 63 := by omega
              have hown_intro :
                  (ptsToU64 rb.x8 .full bufPtr ∗
                    ptsToU64 (rb.x8 + 8#64) .full bufPtr ∗
                    ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 n) ∗
                    ptsToU64 (rb.x8 + 24#64) .full (bufPtr + BitVec.ofNat 64 (24 * n)) ∗
                    OsStringArrayOwn block bufPtr (arg0 :: rest) ∗
                    block bufPtr (24 * n)) ⊢
                  ArgsOsOwn block rb.x8 (arg0 :: rest) := by
                unfold ArgsOsOwn
                change _ ⊢
                  ⌜rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 32 ≤ 2 ^ 64⌝ ∗
                  if 0 < n then
                    ∃ₛ bPtr : BitVec 64,
                      ⌜bPtr ≠ 0#64 ∧ 0 < bPtr.toNat ∧ bPtr.toNat < 2 ^ 63 ∧
                        bPtr.toNat % 16 = 0 ∧
                        bPtr.toNat + 24 * n ≤ USER_VA_LIMIT ∧
                        bPtr.toNat + 24 * n ≤ 2 ^ 64⌝ ∗
                      ptsToU64 rb.x8 .full bPtr ∗
                      ptsToU64 (rb.x8 + 8#64) .full bPtr ∗
                      ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 n) ∗
                      ptsToU64 (rb.x8 + 24#64) .full (bPtr + BitVec.ofNat 64 (24 * n)) ∗
                      OsStringArrayOwn block bPtr (arg0 :: rest) ∗
                      block bPtr (24 * n)
                  else _
                simp only [hn_pos, ↓reduceIte]
                refine pure_sepConj_intro_left ⟨hsret_nz, hsret_al, hsret_bnd⟩ ?_
                refine Entails.trans ?_ (sepExists_intro _ bufPtr)
                refine pure_sepConj_intro_left
                  ⟨hbuf_nz, hbuf_pos, hbuf_lt63, hbuf_al, hbuf_va0, hbuf_64_0⟩ ?_
                sep_cancel
              refine Entails.trans ?_ (sepConj_mono_left _ hown_intro)
              sep_cancel
    · -- Unreachable `args.length > 0x0555_5555_5555_5555` branch
      exfalso
      simp only [decide_eq_false_iff_not, BitVec.le_def] at hbr_ls
      have hn_toNat : (BitVec.ofNat 64 args.length).toNat = args.length := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hn_toNat] at hbr_ls
      revert hbr_ls
      change ¬ args.length ≤ 384307168202282325 → False
      omega

/-- Symbol-addressed companion to `args_os_state_atom_ok`. -/
theorem args_os_state_sym_ok {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (st : State)
    (hsym : pl.symAddr stdEnvArgsOsSym = pl.atomAddr stdEnvArgsOsAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr stdEnvArgsOsSym) ctx
      (argsOsStateSpec pl pool block stepAlloc validAlloc allocStackNeed
        argvPtr dqArgc dqArgv dqArr args st) := by
  rw [hsym]
  exact args_os_state_atom_ok pool block stepAlloc validAlloc allocStackNeed
    argvPtr dqArgc dqArgv dqArr args st hcode hven hshim_ok halloc_ok hstrlen hmemcpy

/-! ## 4. Standard `Mallocng`-Budgeted Verification (`@[fn_spec] args_os_sym_ok`) -/

/-- Atom-level verification of `rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom` against `argsOsSpec`
    over `rdlAllocSpec` on `___rust_alloc`. -/
theorem args_os_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ p s : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block p s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.atomAddr stdEnvArgsOsAtom.id) ctx
      (argsOsSpec pl heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) := by
  have hstate := args_os_state_atom_ok
    (fun ps : Nat × Nat => heap ps.1 ps.2) block argsOsHeapStep argsOsHeapValid allocStackNeed
    argvPtr dqArgc dqArgv dqArr args (physAvail, slotsAvail)
    hcode hven hshim_ok
    (fun ps => by rw [rustAllocStateSpec_heap_eq]; exact halloc_ok ps.1 ps.2)
    hstrlen hmemcpy
  refine AbiCallOk.conseq
    (spec := argsOsStateSpec pl (fun ps : Nat × Nat => heap ps.1 ps.2) block
      argsOsHeapStep argsOsHeapValid allocStackNeed argvPtr dqArgc dqArgv dqArr
      args (physAvail, slotsAvail))
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hstate
  · dsimp only [argsOsSpec, argsOsStateSpec]
    refine pure_sepConj_elim_left
      fun ⟨h1, h2, h3, h4, h5, h6, hbuf_max, h7, h8, hphys, hslots⟩ => ?_
    exact pure_sepConj_intro_left
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, argsOsStateValid_heap hbuf_max h8 hphys hslots⟩
      Entails.rfl
  · dsimp only [argsOsSpec, argsOsStateSpec]
    rw [argsOsStepState_heap]
    exact Entails.rfl

/-- `@[fn_spec]` contract for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`. -/
@[fn_spec "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"]
theorem args_os_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (allocStackNeed : Nat)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std3env7args_os" =
      pl.atomAddr rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ p s : Nat, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rdlAllocSpec heap block p s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCsiKaSbYLw9fL_3std3env7args_os") ctx
      (argsOsSpec pl heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) := by
  rw [hsym]
  exact args_os_atom_ok heap block allocStackNeed argvPtr dqArgc dqArgv dqArr
    args physAvail slotsAvail hcode hven hshim_ok halloc_ok hstrlen hmemcpy

/-- Turnkey composition of `args_os_sym_ok` with `m : MallocngIface onExit pl` and crate-local
    `___rust_alloc` / `___rust_no_alloc_shim_is_unstable_v2` shim atoms. -/
theorem args_os_mallocng_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {allocShimAtom noAllocShimAtom : CodeAtom}
    (m : MallocngIface onExit pl)
    (argvPtr : BitVec 64) (dqArgc dqArgv dqArr : Dfrac)
    (args : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (hsym : pl.symAddr stdEnvArgsOsSym = pl.atomAddr stdEnvArgsOsAtom.id)
    (hsym_alloc_shim : pl.symAddr rustAllocSym = pl.atomAddr allocShimAtom.id)
    (hsym_no_alloc_shim : pl.symAddr rustNoAllocShimSym = pl.atomAddr noAllocShimAtom.id)
    (hsym_rdl : pl.symAddr rdlAllocSym = pl.atomAddr rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (halloc_shim : ctx ⊢ CodeAtomLoaded allocShimAtom pl)
    (hno_alloc_shim : ctx ⊢ CodeAtomLoaded noAllocShimAtom pl)
    (hrdl : ctx ⊢ CodeAtomLoaded rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom pl)
    (hm : ctx ⊢ m.Ctx)
    (hrel_alloc : relocSiteAt allocShimAtom.relocs 0 =
      some { offset := 0, kind := .jump26, target := .sym rdlAllocSym false, addend := 0 } := by decide)
    (hw0_alloc : (word32OfBytesLE allocShimAtom.bytes 0) &&& 0xfc000000#32 = 0x14000000#32 := by decide)
    (halign_alloc : Nat.max allocShimAtom.align 4 % 4 = 0 := by decide)
    (hbnd_no_alloc : 4 ≤ noAllocShimAtom.bytes.length := by decide)
    (hnone_no_alloc : relocSiteAt noAllocShimAtom.relocs 0 = none := by decide)
    (halign_no_alloc : Nat.max noAllocShimAtom.align 4 % 4 = 0 := by decide)
    (hw0_no_alloc : word32OfBytesLE noAllocShimAtom.bytes 0 = 0xd65f03c0#32 := by decide)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hven_alloc_shim : pl.veneerAt allocShimAtom.id 0x0 = none)
    (hven_rdl : pl.veneerAt rNvCs1njKG4L9aB3_7_rustc11_rdl_allocAtom.id 0x18 = none)
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs)) :
    AbiCallOk onExit (pl.symAddr stdEnvArgsOsSym) ctx
      (argsOsSpec pl m.Heap m.Block m.mallocStackNeed argvPtr dqArgc dqArgv dqArr
        args physAvail slotsAvail) :=
  args_os_sym_ok m.Heap m.Block m.mallocStackNeed argvPtr dqArgc dqArgv dqArr
    args physAvail slotsAvail hsym hcode hven
    (rust_no_alloc_shim_sym_ok hsym_no_alloc_shim hno_alloc_shim
      hbnd_no_alloc hnone_no_alloc halign_no_alloc hw0_no_alloc)
    (fun p s => rust_alloc_shim_ok m p s hsym_alloc_shim hsym_rdl
      halloc_shim hrdl hm hrel_alloc hw0_alloc halign_alloc hven_alloc_shim hven_rdl)
    hstrlen hmemcpy

end VerifiedLibraries.RustStd
end
