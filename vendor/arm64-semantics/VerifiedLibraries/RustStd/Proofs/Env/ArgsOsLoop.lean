/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import VerifiedLibraries.RustStd.Proofs.Env.ArgsOsBase

/-!
# Loop & Epilogue Verification for `std::env::args_os` (`VerifiedLibraries.RustStd.Proofs.Env.ArgsOsLoop`)

Provides internal loop and epilogue building blocks for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`:
1. Generic state-threaded `___rust_alloc` contract (`rustAllocStateSpec`) specializing definitionally
   to `rdlAllocSpec` via `argsOsHeapValid` / `argsOsHeapStep`,
2. Single-iteration verification `args_os_iter_step` (`+0x100 .. +0x0fc`) for arbitrary `i < n < 2 ^ 31`,
   covering both empty (`arg = []`) and non-empty (`0 < arg.length`) command-line arguments,
3. Inductive loop verification `args_os_loop_from_100` (`+0x100 .. +0x06c`) over `arg :: rest`,
4. Unified epilogue verification `args_os_epilogue_6c_ok` (`+0x06c .. +0x098`) shared by all
   `argc = 0` and `argc > 0` paths.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

/-- Mangled symbol name for `std::env::args_os`. -/
abbrev stdEnvArgsOsSym : String := "_RNvNtCsiKaSbYLw9fL_3std3env7args_os"

/-- Generated `CodeAtom` for `_RNvNtCsiKaSbYLw9fL_3std3env7args_os`. -/
abbrev stdEnvArgsOsAtom : CodeAtom := rNvNtCsiKaSbYLw9fL_3std3env7args_osAtom

/-! ## 1. State-Threaded `___rust_alloc` Contract -/

/-- Generic state-threaded AAPCS64 contract for `___rust_alloc(req, align)` returning a fresh
    16-byte-aligned buffer of `req` uninitialized bytes and advancing `pool st` to
    `pool (stepAlloc req st)`. -/
def rustAllocStateSpec {State : Type}
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State)
    (validAlloc : Nat → Nat → State → Prop)
    (st : State) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    let align := rb.x1.toNat
    ⌜validAlloc req align st⌝ ∗
    pool st
  post := fun rb rb' =>
    let req := rb.x0.toNat
    let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + req ≤ USER_VA_LIMIT ∧
      ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗
    block ptr req ∗
    pool (stepAlloc req st)

#derive_abi_frames rustAllocStateSpec

/-- Standard `(physAvail, slotsAvail)` validity predicate matching `rdlAllocSpec`. -/
def argsOsHeapValid (req align : Nat) (ps : Nat × Nat) : Prop :=
  1 ≤ req ∧
  req ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
  align ≤ 16 ∧
  align ≤ req ∧
  Mallocng.Pure.mallocPhysCost req ≤ ps.1 ∧
  Mallocng.Pure.mallocSlotsCost req ≤ ps.2

theorem rustAllocStateSpec_heap_eq (heap : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail stackNeed : Nat) :
    rustAllocStateSpec (fun ps : Nat × Nat => heap ps.1 ps.2) block
      argsOsHeapStep argsOsHeapValid (physAvail, slotsAvail) stackNeed =
    rdlAllocSpec heap block physAvail slotsAvail stackNeed := rfl

/-- Recursive per-element allocator validity along `argsOsStepElems`. -/
def argsOsElemsValid {State : Type}
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop) :
    List (List (BitVec 8)) → State → Prop
  | [], _ => True
  | arg :: rest, st =>
    (0 < arg.length → validAlloc arg.length 1 st) ∧
    argsOsElemsValid stepAlloc validAlloc rest (argsOsStepElem stepAlloc arg st)

/-- Complete allocator validity for `std::env::args_os` on `args` starting at `st`. -/
def argsOsStateValid {State : Type}
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (args : List (List (BitVec 8))) (st : State) : Prop :=
  if 0 < args.length then
    validAlloc (24 * args.length) 8 st ∧
    argsOsElemsValid stepAlloc validAlloc args (stepAlloc (24 * args.length) st)
  else
    True

theorem argsOsElemsValid_heap {rem : List (List (BitVec 8))} {phys slots : Nat}
    (hmax : ∀ arg ∈ rem, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hphys : argsOsElemsPhysCost rem ≤ phys)
    (hslots : argsOsElemsSlotsCost rem ≤ slots) :
    argsOsElemsValid argsOsHeapStep argsOsHeapValid rem (phys, slots) := by
  induction rem generalizing phys slots with
  | nil => trivial
  | cons arg rest ih =>
    have hmax_head : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hmax arg List.mem_cons_self
    have hmax_tail : ∀ a ∈ rest, a.length ≤ Arm64.Process.MAX_ARG_STRLEN :=
      fun a ha => hmax a (List.mem_cons_of_mem arg ha)
    obtain ⟨_, harg_le_req, _⟩ := max_arg_strlen_le_max_malloc_req
    dsimp only [argsOsElemsPhysCost, argsOsElemsSlotsCost,
      argsOsElemPhysCost, argsOsElemSlotsCost] at hphys hslots
    refine ⟨fun hpos => ?_, ?_⟩
    · simp only [hpos, ↓reduceIte] at hphys hslots
      exact ⟨by omega, by omega, by decide, by omega, by omega, by omega⟩
    · dsimp only [argsOsStepElem]
      by_cases hpos : 0 < arg.length
      · simp only [hpos, ↓reduceIte, argsOsHeapStep]
        simp only [hpos, ↓reduceIte] at hphys hslots
        exact ih hmax_tail (by omega) (by omega)
      · simp only [hpos, ↓reduceIte]
        simp only [hpos, ↓reduceIte, Nat.zero_add] at hphys hslots
        exact ih hmax_tail hphys hslots

theorem argsOsStateValid_heap {args : List (List (BitVec 8))} {phys slots : Nat}
    (hbuf_max : 24 * args.length ≤ Mallocng.Pure.MAX_MALLOC_REQ)
    (hmax : ∀ arg ∈ args, arg.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hphys : argsOsPhysCost args ≤ phys)
    (hslots : argsOsSlotsCost args ≤ slots) :
    argsOsStateValid argsOsHeapStep argsOsHeapValid args (phys, slots) := by
  unfold argsOsStateValid argsOsPhysCost argsOsSlotsCost at *
  by_cases hpos : 0 < args.length
  · simp only [hpos, ↓reduceIte] at hphys hslots ⊢
    refine ⟨⟨by omega, hbuf_max, by decide, by omega, by omega, by omega⟩, ?_⟩
    exact argsOsElemsValid_heap hmax (by omega) (by omega)
  · simp [hpos]

/-! ## 2. Spatial & Arithmetic Helpers -/

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocStateSpec_frameX16 rustAllocStateSpec_frameX30
  strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30

theorem argsOs_dup_code_ctx {ctx code : SepProp} [SepPersistent ctx]
    (hcode : ctx ⊢ code) : ctx ⊢ code ∗ ctx := by
  have hd : ctx = (ctx ∗ ctx) := pers_dup ctx
  conv => lhs; rw [hd]
  exact sepConj_mono_left ctx hcode

private theorem split_cstr_for_memcpy {ptr : BitVec 64} {s pad : List (BitVec 8)}
    (hbnd : ptr.toNat + s.length + 1 + pad.length ≤ 2 ^ 64) :
    ptsTo ptr .discarded (s ++ [0#8] ++ pad) =
      (ptsTo ptr .discarded s ∗
        ptsTo (ptr + BitVec.ofNat 64 s.length) .discarded ([0#8] ++ pad)) := by
  rw [List.append_assoc]
  exact ptsTo_append (addr := ptr) (dq := .discarded) (bs1 := s) (bs2 := [0#8] ++ pad)
    (by simp; omega)

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  have hlen1 : (leBytes64 a).length = 8 := by simp [leBytes64]
  have hlen2 : (leBytes64 b).length = 8 := by simp [leBytes64]
  have happ := ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b)
    (by rw [hlen1, hlen2]; decide)
  rw [hlen1] at happ
  exact happ

private theorem reaches_bind_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hP : P ⊢ regsOwn rb ∗ R)
    (hk : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ R) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hP (hk rb rfl)

theorem sp0_off_al_bnd {sp0 : BitVec 64} (k sz : Nat) (kbv : BitVec 64)
    (hkbv : kbv.toNat = k)
    (hsp0_al : sp0.toNat % 16 = 0) (hsp0_bnd : sp0.toNat + 128 ≤ 2 ^ 64)
    (hk8 : k % 8 = 0) (hsz : 1 ≤ sz) (hksz : k + sz ≤ 128) :
    (sp0 + kbv).toNat % 8 = 0 ∧ (sp0 + kbv).toNat + sz ≤ 2 ^ 64 := by
  let M := 2 ^ 64
  have _ : sp0.toNat + 128 ≤ M := hsp0_bnd
  have hk : (sp0 + kbv).toNat = sp0.toNat + k := by
    rw [BitVec.toNat_add, hkbv]
    exact Nat.mod_eq_of_lt (by change sp0.toNat + k < M; omega)
  change (sp0 + kbv).toNat % 8 = 0 ∧ (sp0 + kbv).toNat + sz ≤ M
  omega

private theorem bv_lsl3_eq_mul8 {i : Nat} (hi : i < 2 ^ 31) :
    (BitVec.ofNat 64 i) <<< 3 = BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  have hi64 : i < 2 ^ 64 := by omega
  have h8i : i * 8 < 2 ^ 64 := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi64, Nat.shiftLeft_eq]
  change (i * 8) % 2 ^ 64 = (8 * i) % 2 ^ 64
  rw [Nat.mod_eq_of_lt h8i, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## 3. Single-Iteration Verification (`+0x100 .. +0x0fc`) -/

set_option maxHeartbeats 600000 in
/-- Verify one iteration (`+0x100 .. +0x0fc`) of the `std::env::args_os` argument loop at index
    `i < n` (`n < 2 ^ 31`). -/
theorem args_os_iter_step {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (sp0 sretPtr bufPtr argvPtr argPtr prevIdxBv : BitVec 64)
    (i n : Nat) (dqArr : Dfrac) (arg pad : List (BitVec 8)) (st : State)
    (rbCur : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs))
    (hi_lt : i < n)
    (hn_lt : n < 2 ^ 31)
    (hsp_al : sp0.toNat % 16 = 0)
    (hsp_bnd : sp0.toNat + 128 ≤ 2 ^ 64)
    (hargv_al : argvPtr.toNat % 8 = 0)
    (hargv_bnd : argvPtr.toNat + 8 * n ≤ 2 ^ 64)
    (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_al : bufPtr.toNat % 16 = 0)
    (hbuf_bnd : bufPtr.toNat + 24 * n ≤ 2 ^ 64)
    (hlen_max : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hvalid_elem : 0 < arg.length → validAlloc arg.length 1 st)
    (hrb_sp : rbCur.sp = sp0)
    (hrb_x19 : rbCur.x19 = sretPtr)
    (hrb_x20 : rbCur.x20 = bufPtr)
    (hrb_x24 : rbCur.x24 = argvPtr)
    (hrb_x25 : rbCur.x25 = BitVec.ofNat 64 n)
    (hrb_x26 : rbCur.x26 = BitVec.ofNat 64 i)
    (hrb_x27 : rbCur.x27 = BitVec.ofNat 64 (24 * i))
    (hk : ∀ rbNext : MachineRegs,
      rbNext.sp = sp0 →
      rbNext.x19 = sretPtr →
      rbNext.x20 = bufPtr →
      rbNext.x24 = argvPtr →
      rbNext.x25 = BitVec.ofNat 64 n →
      rbNext.x26 = BitVec.ofNat 64 (i + 1) →
      rbNext.x27 = BitVec.ofNat 64 (24 * (i + 1)) →
      rbNext.x28 = rbCur.x28 →
      rbNext.pstate = subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 (i + 1)) →
      RtSimdCalleeSaved rbCur rbNext →
      Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x0fc#64)
        (ctx ∗ regsOwn rbNext ∗
          StackBelow sp0 allocStackNeed ∗
          ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 (sp0 + 24#64) .full (BitVec.ofNat 64 (i + 1)) ∗
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad ∗
          OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg ∗
          pool (argsOsStepElem stepAlloc arg st) ∗
          R) post) :
    Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x100#64)
      (ctx ∗ regsOwn rbCur ∗
        StackBelow sp0 allocStackNeed ∗
        ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (sp0 + 24#64) .full prevIdxBv ∗
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        pool st ∗
        R) post := by
  have hven_10c := hven 0x10c
  have hven_118 := hven 0x118
  have hven_124 := hven 0x124
  have hven_138 := hven 0x138
  let idxBv := BitVec.ofNat 64 i
  let nextIdxBv := BitVec.ofNat 64 (i + 1)
  let offBv := BitVec.ofNat 64 (24 * i)
  let nextOffBv := BitVec.ofNat 64 (24 * (i + 1))
  let nBv := BitVec.ofNat 64 n
  let argvElemPtr := argvPtr + BitVec.ofNat 64 (8 * i)
  let slotPtr := bufPtr + offBv
  have hnext_idx : idxBv + 1#64 = nextIdxBv := by
    dsimp only [idxBv, nextIdxBv]
    change BitVec.ofNat 64 i + BitVec.ofNat 64 1 = BitVec.ofNat 64 (i + 1)
    rw [← BitVec.ofNat_add]
  have hnext_off : offBv + 24#64 = nextOffBv := by
    dsimp only [offBv, nextOffBv]
    change BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = BitVec.ofNat 64 (24 * (i + 1))
    rw [← BitVec.ofNat_add]
    exact congrArg (BitVec.ofNat 64) (by omega)
  have hidx_ne_n : idxBv ≠ nBv := by
    intro heq
    have hi_toNat : idxBv.toNat = i := by
      dsimp only [idxBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hn_toNat : nBv.toNat = n := by
      dsimp only [nBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have := congrArg BitVec.toNat heq
    omega
  have hldr_ea : argvPtr + (idxBv <<< 3) = argvElemPtr := by
    dsimp only [idxBv, argvElemPtr]
    rw [bv_lsl3_eq_mul8 (by omega)]
  obtain ⟨h8_al, h8_bnd⟩ := sp0_off_al_bnd 8 8 8#64 rfl hsp_al hsp_bnd (by decide) (by decide) (by decide)
  obtain ⟨h24_al, h24_bnd⟩ := sp0_off_al_bnd 24 8 24#64 rfl hsp_al hsp_bnd (by decide) (by decide) (by decide)
  have hargv_elem_toNat : argvElemPtr.toNat = argvPtr.toNat + 8 * i := by
    dsimp only [argvElemPtr]
    have hlt8 : 8 * i < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]
    exact Nat.mod_eq_of_lt (by omega)
  have hargv_elem_al : (argvPtr + (idxBv <<< 3)).toNat % 8 = 0 := by
    rw [hldr_ea]; omega
  have hargv_elem_bnd : (argvPtr + (idxBv <<< 3)).toNat + 8 ≤ 2 ^ 64 := by
    rw [hldr_ea]; omega
  have hslot_toNat : slotPtr.toNat = bufPtr.toNat + 24 * i := by
    dsimp only [slotPtr, offBv]
    have hlt24 : 24 * i < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt24]
    exact Nat.mod_eq_of_lt (by omega)
  have hslot_nz : slotPtr ≠ 0#64 := by
    intro hz
    have hbuf_pos : 0 < bufPtr.toNat :=
      Nat.pos_of_ne_zero fun h0 => hbuf_nz (BitVec.eq_of_toNat_eq h0)
    have := congrArg BitVec.toNat hz
    rw [hslot_toNat] at this
    change bufPtr.toNat + 24 * i = 0 at this
    omega
  have hslot_al : slotPtr.toNat % 8 = 0 := by omega
  have hslot_bnd : slotPtr.toNat + 24 ≤ 2 ^ 64 := by omega
  refine Reaches.mono_pre (sepConj_mono_left _ (argsOs_dup_code_ctx hcode)) ?_
  apply Reaches.assert_pure
    (φ := argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧
      argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64)
    (by unfold cstrPaddedPtsTo; sep_frame)
  rintro ⟨harg_nz, harg_0, hpad7, harg_full64⟩
  obtain ⟨_, _, hmax_pow⟩ := max_arg_strlen_le_max_malloc_req
  have hlen_toNat : (BitVec.ofNat 64 arg.length).toNat = arg.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrb_eq : rbCur =
      { rbCur with
        sp := sp0, x19 := sretPtr, x20 := bufPtr, x24 := argvPtr,
        x25 := nBv, x26 := idxBv, x27 := offBv } := by
    cases rbCur
    dsimp only [nBv, idxBv, offBv] at hrb_sp hrb_x19 hrb_x20 hrb_x24 hrb_x25 hrb_x26 hrb_x27 ⊢
    subst hrb_sp hrb_x19 hrb_x20 hrb_x24 hrb_x25 hrb_x26 hrb_x27; rfl
  change Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x100#64)
    ((CodeAtomLoaded stdEnvArgsOsAtom pl ∗ ctx) ∗ regsOwn rbCur ∗
      StackBelow sp0 allocStackNeed ∗
      ptsToU64 (sp0 + 8#64) .full nBv ∗
      ptsToU64 (sp0 + 24#64) .full prevIdxBv ∗
      ptsToU64 argvElemPtr dqArr argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad ∗
      ptsToUninit slotPtr 24 ∗
      pool st ∗ R) post
  rw [hrb_eq, ← hldr_ea]
  sym_steps
  sym_branch hbr_arg0
  · exfalso; exact harg_nz (eq_of_beq hbr_arg0)
  · sym_steps
    have hstrlen_call := hstrlen argPtr arg pad
    sym_call hstrlen_call
    have hcs_str := hcs
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 arg.length) (by sep_frame)
    intro hx0_str
    sym_steps
    rw [hx0_str]
    sym_branch hbr_len0
    · -- Empty argument (`arg = []`, jumps to `+0x14c`)
      have hlen0 : arg.length = 0 := by
        have := congrArg BitVec.toNat (eq_of_beq hbr_len0)
        rw [hlen_toNat] at this; exact this
      have harg_nil : arg = [] := List.eq_nil_of_length_eq_zero hlen0
      sym_steps
      sym_branch hbr_ne
      · sym_steps 7
        refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rbNext hrbNext => ?_
        have hos_nil :
            (ptsTo slotPtr .full (leBytes64 0#64 ++ leBytes64 1#64) ∗
              ptsToU64 (slotPtr + 16#64) .full 0#64) ⊢
              OsStringOwn block slotPtr [] := by
          rw [ptsToU64_pair_eq, sepConj_assoc]
          exact OsStringOwn_nil_intro hslot_nz hslot_al hslot_bnd
        refine Reaches.mono_pre ?_
          (hk rbNext
            (by subst hrbNext; rfl)
            (by subst hrbNext; rfl)
            (by subst hrbNext; rfl)
            (by subst hrbNext; rfl)
            (by subst hrbNext; rfl)
            (by subst hrbNext; exact hnext_idx)
            (by subst hrbNext; exact hnext_off)
            (by subst hrbNext; rfl)
            (by subst hrbNext; dsimp only; rw [hnext_idx])
            (by subst hrbNext; exact RtSimdCalleeSaved.step_cs {} hcs_str {}))
        subst hrbNext
        rw [hldr_ea, hnext_idx, harg_nil]
        dsimp only [argsOsStepElem]
        simp only [List.length_nil, Nat.lt_irrefl, ↓reduceIte]
        have hzero : BitVec.ofNat 64 0 = 0#64 := rfl
        have hone32 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        have hu24 :
            ptsTo (sp0 + 24#64) .full (leBytes64 nextIdxBv) =
              ptsToU64 (sp0 + 24#64) .full nextIdxBv := rfl
        have hu16 :
            ptsTo (slotPtr + 16#64) .full (leBytes64 0#64) =
              ptsToU64 (slotPtr + 16#64) .full 0#64 := rfl
        rw [hzero, hone32]
        (conv => lhs; simp only [hu24, hu16])
        refine Entails.trans ?_
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_left _ hos_nil))))))))
        dsimp only [nBv, nextIdxBv, argvElemPtr, slotPtr, offBv]
        sep_cancel
      · exfalso
        simp [hidx_ne_n] at hbr_ne
    · -- Non-empty argument (`0 < arg.length`, falls through to `+0x118`)
      have hlen_pos : 0 < arg.length :=
        Nat.pos_of_ne_zero fun hz => by rw [hz] at hbr_len0; simp at hbr_len0
      sym_call hshim_ok
      have hcs_sh := hcs
      sym_steps
      have halloc_pre :
          validAlloc (BitVec.ofNat 64 arg.length).toNat
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat st := by
        rw [hlen_toNat]
        exact hvalid_elem hlen_pos
      have halloc_st := halloc_ok st
      sym_call halloc_st
      have hcs_al := hcs
      obtain ⟨strPtr, hstrPtr⟩ : ∃ p : BitVec 64, rb_ret.x0 = p := ⟨rb_ret.x0, rfl⟩
      rw [hstrPtr]
      apply Reaches.assert_pure
        (φ := strPtr ≠ 0#64 ∧ strPtr.toNat % 16 = 0 ∧
          strPtr.toNat + (BitVec.ofNat 64 arg.length).toNat ≤ USER_VA_LIMIT ∧
          strPtr.toNat + (BitVec.ofNat 64 arg.length).toNat ≤ 2 ^ 64)
        (by sep_frame)
      rintro ⟨hstr_nz, hstr_al, hstr_va0, hstr_64_0⟩
      rw [hlen_toNat] at hstr_va0 hstr_64_0 ⊢
      sym_branch hbr_oom
      · exfalso; exact hstr_nz (eq_of_beq hbr_oom)
      · sym_steps
        have harg_bnd : argPtr.toNat + arg.length ≤ 2 ^ 64 := by omega
        have hcstr_split :
            cstrPaddedPtsTo argPtr .discarded arg pad =
              (⌜argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧
                  argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64⌝ ∗
                ptsTo argPtr .discarded arg ∗
                ptsTo (argPtr + BitVec.ofNat 64 arg.length) .discarded ([0#8] ++ pad)) := by
          unfold cstrPaddedPtsTo
          rw [split_cstr_for_memcpy harg_full64]
        (conv => arg 3; rw [hcstr_split])
        have hmc_call := hmemcpy arg
        sym_call hmc_call
        have hcs_mc := hcs
        sym_steps
        sym_branch hbr_ne
        · sym_steps 7
          refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rbNext hrbNext => ?_
          have hsimd : RtSimdCalleeSaved rbCur rbNext := by
            subst hrbNext
            exact RtSimdCalleeSaved.step_cs
              (RtSimdCalleeSaved.step_cs
                (RtSimdCalleeSaved.step_cs
                  (RtSimdCalleeSaved.step_cs {} hcs_str {})
                  hcs_sh {})
                hcs_al {})
              hcs_mc {}
          have hos_ne :
              (ptsTo slotPtr .full (leBytes64 (BitVec.ofNat 64 arg.length) ++ leBytes64 strPtr) ∗
                ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
                ptsTo strPtr .full arg ∗
                block strPtr arg.length) ⊢
                OsStringOwn block slotPtr arg := by
            rw [ptsToU64_pair_eq]
            have hassoc :
                ((ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
                    ptsToU64 (slotPtr + 8#64) .full strPtr) ∗
                  ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
                  ptsTo strPtr .full arg ∗
                  block strPtr arg.length) =
                (ptsToU64 slotPtr .full (BitVec.ofNat 64 arg.length) ∗
                  ptsToU64 (slotPtr + 8#64) .full strPtr ∗
                  ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) ∗
                  ptsTo strPtr .full arg ∗
                  block strPtr arg.length) := by ac_rfl
            rw [hassoc]
            exact OsStringOwn_nonempty_intro hslot_nz hslot_al hslot_bnd
              hlen_pos hlen_max harg_0 hstr_nz hstr_al hstr_va0 hstr_64_0
          refine Reaches.mono_pre ?_
            (hk rbNext
              (by subst hrbNext; rfl)
              (by subst hrbNext; rfl)
              (by subst hrbNext; rfl)
              (by subst hrbNext; rfl)
              (by subst hrbNext; rfl)
              (by subst hrbNext; exact hnext_idx)
              (by subst hrbNext; exact hnext_off)
              (by subst hrbNext; rfl)
              (by subst hrbNext; dsimp only; rw [hnext_idx])
              hsimd)
          subst hrbNext
          rw [hldr_ea, hnext_idx, hcstr_split]
          dsimp only [argsOsStepElem]
          simp only [hlen_pos, ↓reduceIte]
          have hp_cstr :
              argPtr ≠ 0#64 ∧ 0#8 ∉ arg ∧ 7 ≤ pad.length ∧
                argPtr.toNat + arg.length + 1 + pad.length ≤ 2 ^ 64 :=
            ⟨harg_nz, harg_0, hpad7, harg_full64⟩
          have hu24 :
              ptsTo (sp0 + 24#64) .full (leBytes64 nextIdxBv) =
                ptsToU64 (sp0 + 24#64) .full nextIdxBv := rfl
          have hu16 :
              ptsTo (slotPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 arg.length)) =
                ptsToU64 (slotPtr + 16#64) .full (BitVec.ofNat 64 arg.length) := rfl
          (conv => lhs; simp only [hu24, hu16])
          refine Entails.trans ?_
            (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
              (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                (sepConj_mono_right _ (sepConj_mono_left _ hos_ne))))))))
          dsimp only [nBv, nextIdxBv, argvElemPtr, slotPtr, offBv]
          sep_cancel
        · exfalso
          simp [hidx_ne_n] at hbr_ne

/-! ## 4. Inductive Loop Verification (`+0x100 .. +0x06c`) -/

set_option maxHeartbeats 600000 in
/-- Inductive verification of the `std::env::args_os` loop from `+0x100` (`i < n`) through the
    final exit block `+0x188 .. +0x190`, landing at the common epilogue `+0x06c`. -/
theorem args_os_loop_from_100 {State : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (pool : State → SepProp) (block : BitVec 64 → Nat → SepProp)
    (stepAlloc : Nat → State → State) (validAlloc : Nat → Nat → State → Prop)
    (allocStackNeed : Nat)
    (sp0 sretPtr bufPtr argvPtr prevIdxBv : BitVec 64)
    (i n : Nat) (dqArr : Dfrac)
    (arg : List (BitVec 8)) (rest : List (List (BitVec 8)))
    (st : State) (rbCur : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded stdEnvArgsOsAtom pl)
    (hven : ∀ off : Nat, pl.veneerAt stdEnvArgsOsAtom.id off = none)
    (hshim_ok : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_ok : ∀ s : State, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rustAllocStateSpec pool block stepAlloc validAlloc s allocStackNeed))
    (hstrlen : ∀ (ptr : BitVec 64) (s pad : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "strlen") ctx (strlenPaddedSpec ptr .discarded s pad))
    (hmemcpy : ∀ srcBs : List (BitVec 8),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec .discarded srcBs))
    (hsum : i + 1 + rest.length = n)
    (hn_lt : n < 2 ^ 31)
    (hsp_al : sp0.toNat % 16 = 0)
    (hsp_bnd : sp0.toNat + 128 ≤ 2 ^ 64)
    (hargv_al : argvPtr.toNat % 8 = 0)
    (hargv_bnd : argvPtr.toNat + 8 * n ≤ 2 ^ 64)
    (hbuf_nz : bufPtr ≠ 0#64)
    (hbuf_al : bufPtr.toNat % 16 = 0)
    (hbuf_bnd : bufPtr.toNat + 24 * n ≤ 2 ^ 64)
    (hlen_all : ∀ a ∈ arg :: rest, a.length ≤ Arm64.Process.MAX_ARG_STRLEN)
    (hvalid : argsOsElemsValid stepAlloc validAlloc (arg :: rest) st)
    (hrb_sp : rbCur.sp = sp0)
    (hrb_x19 : rbCur.x19 = sretPtr)
    (hrb_x20 : rbCur.x20 = bufPtr)
    (hrb_x24 : rbCur.x24 = argvPtr)
    (hrb_x25 : rbCur.x25 = BitVec.ofNat 64 n)
    (hrb_x26 : rbCur.x26 = BitVec.ofNat 64 i)
    (hrb_x27 : rbCur.x27 = BitVec.ofNat 64 (24 * i))
    (hk : ∀ rbEpi : MachineRegs,
      rbEpi.sp = sp0 →
      rbEpi.x19 = sretPtr →
      rbEpi.x20 = bufPtr →
      rbEpi.x8 = BitVec.ofNat 64 n →
      rbEpi.x26 = BitVec.ofNat 64 n →
      rbEpi.x28 = rbCur.x28 →
      RtSimdCalleeSaved rbCur rbEpi →
      Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x06c#64)
        (ctx ∗ regsOwn rbEpi ∗
          StackBelow sp0 allocStackNeed ∗
          ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 ((sp0 + 8#64) + 8#64) .full bufPtr ∗
          ptsToU64 (sp0 + 24#64) .full (BitVec.ofNat 64 n) ∗
          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (arg :: rest) ∗
          OsStringArrayOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) (arg :: rest) ∗
          pool (argsOsStepElems stepAlloc (arg :: rest) st) ∗
          R) post) :
    Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x100#64)
      (ctx ∗ regsOwn rbCur ∗
        StackBelow sp0 allocStackNeed ∗
        ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 ((sp0 + 8#64) + 8#64) .full bufPtr ∗
        ptsToU64 (sp0 + 24#64) .full prevIdxBv ∗
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr (arg :: rest) ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * (rest.length + 1)) ∗
        pool st ∗
        R) post := by
  induction rest generalizing i arg prevIdxBv st rbCur R with
  | nil =>
    have hi_eq : i + 1 = n := by simp at hsum; exact hsum
    have hi_lt : i < n := by omega
    obtain ⟨hval_head, _⟩ := hvalid
    have hlen_head : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hlen_all arg List.mem_cons_self
    simp only [ArgvCstrsOwn_cons, ArgvCstrsOwn_nil, List.length_nil, Nat.zero_add, Nat.mul_one]
    (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
    refine Reaches.exists_left fun argPtr => ?_
    (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
    refine Reaches.exists_left fun pad => ?_
    let R_step : SepProp := ptsToU64 ((sp0 + 8#64) + 8#64) .full bufPtr ∗ R
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbCur ∗
        StackBelow sp0 allocStackNeed ∗
        ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (sp0 + 24#64) .full prevIdxBv ∗
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        pool st ∗ R_step)
      (by dsimp only [R_step]; sep_cancel) ?_
    refine args_os_iter_step pool block stepAlloc validAlloc allocStackNeed
      sp0 sretPtr bufPtr argvPtr argPtr prevIdxBv i n dqArr arg pad st rbCur R_step post
      hcode hven hshim_ok halloc_ok hstrlen hmemcpy
      hi_lt hn_lt hsp_al hsp_bnd hargv_al hargv_bnd hbuf_nz hbuf_al hbuf_bnd
      hlen_head hval_head hrb_sp hrb_x19 hrb_x20 hrb_x24 hrb_x25 hrb_x26 hrb_x27 ?_
    intro rbNext hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_x27 hn_x28 hn_pst hsimd1
    dsimp only [R_step]
    rw [hi_eq] at hn_x26 hn_pst ⊢
    refine Reaches.mono_pre (sepConj_mono_left _ (argsOs_dup_code_ctx hcode)) ?_
    have hrbNext_eq : rbNext =
        { rbNext with
          sp := sp0, x19 := sretPtr, x20 := bufPtr, x24 := argvPtr,
          x25 := BitVec.ofNat 64 n, x26 := BitVec.ofNat 64 n,
          pstate := subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 n) } := by
      cases rbNext
      dsimp only at hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_pst ⊢
      subst hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_pst; rfl
    rw [hrbNext_eq]
    obtain ⟨h8_al, h8_bnd⟩ := sp0_off_al_bnd 8 16 8#64 rfl hsp_al hsp_bnd (by decide) (by decide) (by decide)
    sym_branch hbr_eq
    sym_steps 3
    refine reaches_bind_regs (by sep_frame; exact Entails.rfl) fun rbEpi hrbEpi => ?_
    have hsimd_epi : RtSimdCalleeSaved rbCur rbEpi := by
      subst hrbEpi; exact hsimd1.trans {}
    refine Reaches.mono_pre ?_
      (hk rbEpi
        (by subst hrbEpi; rfl)
        (by subst hrbEpi; rfl)
        (by subst hrbEpi; rfl)
        (by subst hrbEpi; rfl)
        (by subst hrbEpi; rfl)
        (by subst hrbEpi; exact hn_x28)
        hsimd_epi)
    subst hrbEpi
    have hargv1 :
        (ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
          cstrPaddedPtsTo argPtr .discarded arg pad) ⊢
        ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr [arg] := by
      simpa only [ArgvCstrsOwn_nil, sepConj_emp] using
        ArgvCstrsOwn_cons_intro
          (argvPtr := argvPtr + BitVec.ofNat 64 (8 * i)) (argPtr := argPtr)
          (dqArr := dqArr) (arg := arg) (pad := pad) (rest := [])
    simp only [OsStringArrayOwn_cons, OsStringArrayOwn_nil, argsOsStepElems]
    refine Entails.trans ?_
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ hargv1)))))))
    sep_cancel
  | cons arg2 rest2 ih =>
    have hi_lt : i < n := by simp at hsum; omega
    have hi1_lt : i + 1 < n := by simp at hsum; omega
    obtain ⟨hval_head, hval_tail⟩ := hvalid
    have hlen_head : arg.length ≤ Arm64.Process.MAX_ARG_STRLEN := hlen_all arg List.mem_cons_self
    have hlen_tail : ∀ a ∈ arg2 :: rest2, a.length ≤ Arm64.Process.MAX_ARG_STRLEN :=
      fun a ha => hlen_all a (List.mem_cons_of_mem arg ha)
    have huninit_split :
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) (24 * ((arg2 :: rest2).length + 1)) =
          (ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
            ptsToUninit ((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) (24 * (rest2.length + 1))) := by
      have hmul : 24 * ((arg2 :: rest2).length + 1) = 24 + 24 * (rest2.length + 1) := by
        simp; omega
      rw [hmul]
      exact ptsToUninit_add (by omega)
    have hargv_step :
        (argvPtr + BitVec.ofNat 64 (8 * i)) + 8#64 = argvPtr + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hslot_step :
        (bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64 = bufPtr + BitVec.ofNat 64 (24 * (i + 1)) := by
      rw [BitVec.add_assoc]
      congr 1
      change BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 24 = _
      rw [← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [huninit_split, ArgvCstrsOwn_cons]
    (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
    refine Reaches.exists_left fun argPtr => ?_
    (conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right])
    refine Reaches.exists_left fun pad => ?_
    let R_step : SepProp :=
      ptsToU64 ((sp0 + 8#64) + 8#64) .full bufPtr ∗
      ArgvCstrsOwn ((argvPtr + BitVec.ofNat 64 (8 * i)) + 8#64) dqArr (arg2 :: rest2) ∗
      ptsToUninit ((bufPtr + BitVec.ofNat 64 (24 * i)) + 24#64) (24 * (rest2.length + 1)) ∗ R
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rbCur ∗
        StackBelow sp0 allocStackNeed ∗
        ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (sp0 + 24#64) .full prevIdxBv ∗
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * i)) 24 ∗
        pool st ∗ R_step)
      (by dsimp only [R_step]; sep_cancel) ?_
    refine args_os_iter_step pool block stepAlloc validAlloc allocStackNeed
      sp0 sretPtr bufPtr argvPtr argPtr prevIdxBv i n dqArr arg pad st rbCur R_step post
      hcode hven hshim_ok halloc_ok hstrlen hmemcpy
      hi_lt hn_lt hsp_al hsp_bnd hargv_al hargv_bnd hbuf_nz hbuf_al hbuf_bnd
      hlen_head hval_head hrb_sp hrb_x19 hrb_x20 hrb_x24 hrb_x25 hrb_x26 hrb_x27 ?_
    intro rbNext hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_x27 hn_x28 hn_pst hsimd1
    dsimp only [R_step]
    have hne_i1 : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (i + 1) := by
      intro heq
      have h1 : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have h2 : (BitVec.ofNat 64 (i + 1)).toNat = i + 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have := congrArg BitVec.toNat heq
      omega
    refine Reaches.mono_pre (sepConj_mono_left _ (argsOs_dup_code_ctx hcode)) ?_
    have hrbNext_eq : rbNext =
        { rbNext with
          sp := sp0, x19 := sretPtr, x20 := bufPtr, x24 := argvPtr,
          x25 := BitVec.ofNat 64 n, x26 := BitVec.ofNat 64 (i + 1),
          x27 := BitVec.ofNat 64 (24 * (i + 1)),
          pstate := subPState (BitVec.ofNat 64 n) (BitVec.ofNat 64 (i + 1)) } := by
      cases rbNext
      dsimp only at hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_x27 hn_pst ⊢
      subst hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_x27 hn_pst; rfl
    rw [hrbNext_eq]
    sym_branch hbr_eq
    · exfalso
      exact hne_i1 (eq_of_beq hbr_eq)
    · rw [← hrbNext_eq, hargv_step, hslot_step]
      let R_ih : SepProp :=
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * i)) dqArr argPtr ∗
        cstrPaddedPtsTo argPtr .discarded arg pad ∗
        OsStringOwn block (bufPtr + BitVec.ofNat 64 (24 * i)) arg ∗ R
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbNext ∗
          StackBelow sp0 allocStackNeed ∗
          ptsToU64 (sp0 + 8#64) .full (BitVec.ofNat 64 n) ∗
          ptsToU64 ((sp0 + 8#64) + 8#64) .full bufPtr ∗
          ptsToU64 (sp0 + 24#64) .full (BitVec.ofNat 64 (i + 1)) ∗
          ArgvCstrsOwn (argvPtr + BitVec.ofNat 64 (8 * (i + 1))) dqArr (arg2 :: rest2) ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 (24 * (i + 1))) (24 * (rest2.length + 1)) ∗
          pool (argsOsStepElem stepAlloc arg st) ∗ R_ih)
        (by dsimp only [R_ih]; sep_cancel) ?_
      refine ih (BitVec.ofNat 64 (i + 1)) (i + 1) arg2
        (argsOsStepElem stepAlloc arg st) rbNext R_ih
        (by simp at hsum; omega) hlen_tail hval_tail
        hn_sp hn_x19 hn_x20 hn_x24 hn_x25 hn_x26 hn_x27 ?_
      intro rbEpi he_sp he_x19 he_x20 he_x8 he_x26 he_x28 hsimd2
      dsimp only [R_ih]
      refine Reaches.mono_pre ?_
        (hk rbEpi he_sp he_x19 he_x20 he_x8 he_x26
          (he_x28.trans hn_x28) (hsimd1.trans hsimd2))
      rw [← hargv_step, ← hslot_step]
      (conv => rhs; rw [OsStringArrayOwn_cons])
      have hargv_fold := ArgvCstrsOwn_cons_intro
        (argvPtr := argvPtr + BitVec.ofNat 64 (8 * i)) (argPtr := argPtr)
        (dqArr := dqArr) (arg := arg) (pad := pad) (rest := arg2 :: rest2)
      dsimp only [argsOsStepElems]
      refine Entails.trans ?_
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (sepConj_mono_left _ hargv_fold)))))))
      sep_cancel

/-! ## 5. Unified Epilogue Verification (`+0x06c .. +0x098`) -/

/-- Callee-saved GPR save area `[sp0 + 32 .. sp0 + 128)` written by `0x04..0x18` of `args_os`. -/
def argsOsCalleeSaved32 (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp0 + 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 48#64) .full (leBytes64 rb.x27) ∗
  ptsToUninit ((sp0 + 48#64) + 8#64) 8 ∗
  ptsTo (sp0 + 64#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (((sp0 + 48#64) + 8#64) + 24#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo ((((sp0 + 48#64) + 8#64) + 24#64) + 16#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (((((sp0 + 48#64) + 8#64) + 24#64) + 16#64) + 16#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-- Collapse the three scratch stack `u64` slots at `sp0 + 8, sp0 + 16, sp0 + 24` together with
    `ptsToUninit sp0 8` back into `ptsToUninit sp0 32` via `bupd`. -/
theorem spSlots8_24_to_uninit (sp0 v8 v16 v24 : BitVec 64) :
    (ptsToUninit sp0 8 ∗
      ptsToU64 (sp0 + 8#64) .full v8 ∗
      ptsToU64 ((sp0 + 8#64) + 8#64) .full v16 ∗
      ptsToU64 (sp0 + 24#64) .full v24) ⊢
      |==> ptsToUninit sp0 32 := by
  have hu8 : ∀ (a v : BitVec 64), ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
    intro a v
    unfold ptsToU64
    have hlen : (leBytes64 v).length = 8 := by simp [leBytes64]
    rw [← hlen]
    exact ptsTo_uninit_of_full a (leBytes64 v)
  have h1 :
      (ptsToUninit sp0 8 ∗
        ptsToU64 (sp0 + 8#64) .full v8 ∗
        ptsToU64 ((sp0 + 8#64) + 8#64) .full v16 ∗
        ptsToU64 (sp0 + 24#64) .full v24) ⊢
      ((|==> ptsToUninit sp0 8) ∗
        (|==> ptsToUninit (sp0 + 8#64) 8) ∗
        (|==> ptsToUninit ((sp0 + 8#64) + 8#64) 8) ∗
        (|==> ptsToUninit (sp0 + 24#64) 8)) :=
    sepConj_mono (bupd_intro _)
      (sepConj_mono (hu8 _ _) (sepConj_mono (hu8 _ _) (hu8 _ _)))
  refine Entails.trans h1 ?_
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  refine Entails.trans (bupd_sepConj _ _) ?_
  apply bupd_mono
  have h32 : ptsToUninit sp0 32 =
      (ptsToUninit sp0 8 ∗
        ptsToUninit (sp0 + 8#64) 8 ∗
        ptsToUninit ((sp0 + 8#64) + 8#64) 8 ∗
        ptsToUninit (sp0 + 24#64) 8) := by
    have ha := ptsToUninit_add (addr := sp0) (m := 8) (n := 24) (by decide)
    have hb := ptsToUninit_add (addr := sp0 + 8#64) (m := 8) (n := 16) (by decide)
    have hc := ptsToUninit_add (addr := (sp0 + 8#64) + 8#64) (m := 8) (n := 8) (by decide)
    have h24_eq : ((sp0 + 8#64) + 8#64) + 8#64 = sp0 + 24#64 := by
      simp only [BitVec.add_assoc]; rfl
    change ptsToUninit sp0 (8 + 24) = _
    rw [ha]
    change (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) (8 + 16)) = _
    rw [hb]
    change (ptsToUninit sp0 8 ∗ ptsToUninit (sp0 + 8#64) 8 ∗
      ptsToUninit ((sp0 + 8#64) + 8#64) (8 + 8)) = _
    rw [hc, h24_eq]
  rw [h32]
  exact Entails.rfl

private theorem epilogue_6c_to_7c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (rb rbEpi : MachineRegs) (outBufPtr : BitVec 64) (n : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsret_al : rb.x8.toNat % 8 = 0)
    (hsret_bnd : rb.x8.toNat + 32 ≤ 2 ^ 64)
    (hk :
      Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x07c#64)
        (CodeAtomLoaded stdEnvArgsOsAtom pl ∗
          regsOwn
            { rbEpi with
              sp := sp0, x8 := BitVec.ofNat 64 n,
              x9 := outBufPtr + BitVec.ofNat 64 (24 * n),
              x19 := rb.x8, x20 := outBufPtr,
              x26 := BitVec.ofNat 64 n, x28 := rb.x28 } ∗
          ptsTo rb.x8 .full (leBytes64 outBufPtr ++ leBytes64 outBufPtr) ∗
          ptsTo (rb.x8 + 16#64) .full
            (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 (outBufPtr + BitVec.ofNat 64 (24 * n))) ∗
          R)
        post) :
    Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x06c#64)
      (CodeAtomLoaded stdEnvArgsOsAtom pl ∗
        regsOwn
          { rbEpi with
            sp := sp0, x19 := rb.x8, x20 := outBufPtr,
            x8 := BitVec.ofNat 64 n, x26 := BitVec.ofNat 64 n, x28 := rb.x28 } ∗
        ptsToUninit rb.x8 32 ∗ R) post := by
  have hsret16_toNat : (rb.x8 + 16#64).toNat = rb.x8.toNat + 16 := by
    let M := 2 ^ 64; have _ : rb.x8.toNat + 32 ≤ M := hsret_bnd
    rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl]
    exact Nat.mod_eq_of_lt (by change rb.x8.toNat + 16 < M; omega)
  have hsret_16_bnd : rb.x8.toNat + 16 ≤ 2 ^ 64 := by omega
  have hsret16_al : (rb.x8 + 16#64).toNat % 8 = 0 := by omega
  have hsret16_bnd : (rb.x8 + 16#64).toNat + 16 ≤ 2 ^ 64 := by omega
  have hsret_split :
      ptsToUninit rb.x8 32 = (ptsToUninit rb.x8 16 ∗ ptsToUninit (rb.x8 + 16#64) 16) :=
    ptsToUninit_add (m := 16) (n := 16) (by decide)
  (conv => arg 3; rw [hsret_split])
  sym_steps 4
  have hmadd :
      outBufPtr + BitVec.ofNat 64 n * BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) =
        outBufPtr + BitVec.ofNat 64 (24 * n) := by
    congr 1
    have h24 : BitVec.zeroExtend 64 (BitVec.truncate 32 24#64) = BitVec.ofNat 64 24 := rfl
    rw [h24, ← BitVec.ofNat_mul]
    exact congrArg (BitVec.ofNat 64) (Nat.mul_comm n 24)
  rw [hmadd]
  refine Reaches.mono_pre ?_ hk
  sep_cancel

private theorem epilogue_7c_to_98 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (rb rbEpi : MachineRegs) (outBufPtr : BitVec 64) (n : Nat)
    (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp0_al : sp0.toNat % 16 = 0)
    (hsp0_bnd : sp0.toNat + 128 ≤ 2 ^ 64)
    (hk :
      Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x098#64)
        (CodeAtomLoaded stdEnvArgsOsAtom pl ∗
          regsOwn
            { rbEpi with
              x8 := BitVec.ofNat 64 n, x9 := outBufPtr + BitVec.ofNat 64 (24 * n),
              x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
              x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
              x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, x30 := rb.x30,
              sp := sp0 + 128#64 } ∗
          argsOsCalleeSaved32 sp0 rb ∗ R)
        post) :
    Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x07c#64)
      (CodeAtomLoaded stdEnvArgsOsAtom pl ∗
        regsOwn
          { rbEpi with
            sp := sp0, x8 := BitVec.ofNat 64 n,
            x9 := outBufPtr + BitVec.ofNat 64 (24 * n),
            x19 := rb.x8, x20 := outBufPtr,
            x26 := BitVec.ofNat 64 n, x28 := rb.x28 } ∗
        argsOsCalleeSaved32 sp0 rb ∗ R) post := by
  dsimp only [argsOsCalleeSaved32] at hk ⊢
  have hoff80 : (((sp0 + 48#64) + 8#64) + 24#64) = sp0 + 80#64 := by simp only [BitVec.add_assoc]; rfl
  have hoff96 : ((((sp0 + 48#64) + 8#64) + 24#64) + 16#64) = sp0 + 96#64 := by simp only [BitVec.add_assoc]; rfl
  have hoff112 : (((((sp0 + 48#64) + 8#64) + 24#64) + 16#64) + 16#64) = sp0 + 112#64 := by simp only [BitVec.add_assoc]; rfl
  rw [hoff112, hoff96, hoff80]
  obtain ⟨h32_al, h32_bnd⟩ := sp0_off_al_bnd 32 16 32#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  obtain ⟨h48_al, h48_bnd⟩ := sp0_off_al_bnd 48 8 48#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  obtain ⟨h64_al, h64_bnd⟩ := sp0_off_al_bnd 64 16 64#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  obtain ⟨h80_al, h80_bnd⟩ := sp0_off_al_bnd 80 16 80#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  obtain ⟨h96_al, h96_bnd⟩ := sp0_off_al_bnd 96 16 96#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  obtain ⟨h112_al, h112_bnd⟩ := sp0_off_al_bnd 112 16 112#64 rfl hsp0_al hsp0_bnd (by decide) (by decide) (by decide)
  sym_steps 7
  rw [← hoff80, ← hoff96, ← hoff112]
  refine Reaches.mono_pre ?_ hk
  sep_cancel

set_option maxHeartbeats 400000 in
/-- Unified verification of the `+0x06c .. +0x098` epilogue of `std::env::args_os` for any
    `n < 2 ^ 31` and `outBufPtr : BitVec 64`. -/
theorem args_os_epilogue_6c_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb rbEpi : MachineRegs) (outBufPtr : BitVec 64) (n extraStack : Nat)
    (R postBody : SepProp)
    (_hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 128 ≤ rb.sp.toNat)
    (hsp0_al : (rb.sp - 128#64).toNat % 16 = 0)
    (hsp0_bnd : (rb.sp - 128#64).toNat + 128 ≤ 2 ^ 64)
    (hsret_al : rb.x8.toNat % 8 = 0)
    (hsret_bnd : rb.x8.toNat + 32 ≤ 2 ^ 64)
    (_hn_lt : n < 2 ^ 31)
    (hrb_sp : rbEpi.sp = rb.sp - 128#64)
    (hrb_x19 : rbEpi.x19 = rb.x8)
    (hrb_x20 : rbEpi.x20 = outBufPtr)
    (hrb_x8 : rbEpi.x8 = BitVec.ofNat 64 n)
    (hrb_x26 : rbEpi.x26 = BitVec.ofNat 64 n)
    (hrb_x28 : rbEpi.x28 = rb.x28)
    (hsimd : RtSimdCalleeSaved rb rbEpi)
    (hpost :
      (ptsToU64 rb.x8 .full outBufPtr ∗
        ptsToU64 (rb.x8 + 8#64) .full outBufPtr ∗
        ptsToU64 (rb.x8 + 16#64) .full (BitVec.ofNat 64 n) ∗
        ptsToU64 (rb.x8 + 24#64) .full (outBufPtr + BitVec.ofNat 64 (24 * n)) ∗
        CodeAtomLoaded stdEnvArgsOsAtom pl ∗ R) ⊢ postBody) :
    Reaches onExit (pl.atomAddr stdEnvArgsOsAtom.id + 0x06c#64)
      (CodeAtomLoaded stdEnvArgsOsAtom pl ∗
        regsOwn rbEpi ∗
        StackBelow (rb.sp - 128#64) extraStack ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗
        argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗
        ptsToUninit rb.x8 32 ∗
        R)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp (128 + extraStack) ∗ postBody) := by
  rcases hsimd with ⟨hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  have hrbEpi_eq : rbEpi =
      { rbEpi with
        sp := rb.sp - 128#64, x19 := rb.x8, x20 := outBufPtr,
        x8 := BitVec.ofNat 64 n, x26 := BitVec.ofNat 64 n, x28 := rb.x28 } := by
    cases rbEpi
    dsimp only at hrb_sp hrb_x19 hrb_x20 hrb_x8 hrb_x26 hrb_x28 ⊢
    subst hrb_sp hrb_x19 hrb_x20 hrb_x8 hrb_x26 hrb_x28; rfl
  rw [hrbEpi_eq]
  refine Reaches.mono_pre (by sep_cancel)
    (epilogue_6c_to_7c (rb.sp - 128#64) rb rbEpi outBufPtr n
      (StackBelow (rb.sp - 128#64) extraStack ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗
        argsOsCalleeSaved32 (rb.sp - 128#64) rb ∗ R)
      _ hsret_al hsret_bnd ?_)
  refine Reaches.mono_pre (by sep_cancel)
    (epilogue_7c_to_98 (rb.sp - 128#64) rb rbEpi outBufPtr n
      (StackBelow (rb.sp - 128#64) extraStack ∗
        ptsToUninit (rb.sp - 128#64) 32 ∗
        ptsTo rb.x8 .full (leBytes64 outBufPtr ++ leBytes64 outBufPtr) ∗
        ptsTo (rb.x8 + 16#64) .full
          (leBytes64 (BitVec.ofNat 64 n) ++ leBytes64 (outBufPtr + BitVec.ofNat 64 (24 * n))) ∗ R)
      _ hsp0_al hsp0_bnd ?_)
  dsimp only [argsOsCalleeSaved32]
  have h16_8 : (rb.x8 + 16#64) + 8#64 = rb.x8 + 24#64 := by simp only [BitVec.add_assoc]; rfl
  rw [BitVec.sub_add_cancel]
  sym_stack_free
  sym_ret
  rw [ptsToU64_pair_eq, ptsToU64_pair_eq, h16_8]
  refine Entails.trans ?_ (Entails.trans hpost (bupd_intro _))
  sep_cancel

end VerifiedLibraries.RustStd
end
