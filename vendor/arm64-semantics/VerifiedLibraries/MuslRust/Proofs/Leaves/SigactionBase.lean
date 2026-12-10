/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# `__libc_sigaction` & Signal Global Invariants (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase`)

Verifies `libc_sigactionAtom` (`__libc_sigaction`, `424` bytes) and defines the mutable `.bss`
invariant `MuslSigactionGlobals` (with `MuslSigactionGlobalsInv_init` and `muslSigactionGlobals_init`
from zero-initialized `.bss` atoms `handler_setAtom`, `unmask_doneAtom`, `eintr_valid_flagAtom`):
- LL/SC `ldaxr`/`stlxr` bitmask update on `handler_set` (`sym_stxr` + `exclFuel` induction),
- one-time `SYS_rt_sigprocmask(SIG_UNBLOCK, ...)` when `libc.threaded == 0` and `unmask_done == 0`,
- `dmb ish` + `__eintr_valid_flag = 1` when `!SA_RESTART`,
- `struct k_sigaction` assembly (`SA_RESTORER`, `__restore_rt` / `__restore`, `memcpy` of `sa_mask`),
- `SYS_rt_sigaction` (`query_null`, `query_old`, `set_null`, `set_old`) and `__syscall_ret`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

/-! ## 1. `MuslSigactionGlobals` Invariant & `.bss` Initialization Witnesses -/

/-- Pure value invariant on musl's `sigaction` `.bss` globals
    (`handler_set[0..1]`, `unmask_done`, `__eintr_valid_flag`). -/
def MuslSigactionGlobalsInv (_hs0 _hs1 unmask eintr : BitVec 32) : Prop :=
  (unmask = 0#32 ∨ unmask = 1#32) ∧ (eintr = 0#32 ∨ eintr = 1#32)

theorem MuslSigactionGlobalsInv_init : MuslSigactionGlobalsInv 0#32 0#32 0#32 0#32 :=
  ⟨Or.inl rfl, Or.inl rfl⟩

/-- Spatial ownership of musl's `sigaction` `.bss` globals (`handler_setAtom`,
    `unmask_doneAtom`, `eintr_valid_flagAtom`) together with `MuslSigactionGlobalsInv`
    and natural alignments (`8`-byte aligned `handler_set`, `4`-byte aligned flags). -/
def MuslSigactionGlobals (pl : LinkPlacement) : SepProp :=
  ∃ₛ (hs0 hs1 unmask eintr : BitVec 32),
    ⌜MuslSigactionGlobalsInv hs0 hs1 unmask eintr ∧
      (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
      (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
      (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0⌝ ∗
    ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
    ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
    ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
    ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr

/-- Witness initializing `MuslSigactionGlobals pl` from the zero-initialized `.bss` atoms. -/
theorem muslSigactionGlobals_init (pl : LinkPlacement)
    (hhs_align : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bound : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_align : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_align : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0) :
    (BssDataAtomInit handler_setAtom pl ∗
      BssDataAtomInit unmask_doneAtom pl ∗
      BssDataAtomInit eintr_valid_flagAtom pl) ⊢
      MuslSigactionGlobals pl := by
  dsimp only [BssDataAtomInit, MuslSigactionGlobals, ptsToU32]
  have hsz_hs : handler_setAtom.size = 8 := rfl
  have hsz_un : unmask_doneAtom.size = 4 := rfl
  have hsz_ei : eintr_valid_flagAtom.size = 4 := rfl
  rw [hsz_hs, hsz_un, hsz_ei]
  have hrep8 : List.replicate 8 (0#8 : BitVec 8) = leBytes32 0#32 ++ leBytes32 0#32 := rfl
  have hrep4 : List.replicate 4 (0#8 : BitVec 8) = leBytes32 0#32 := rfl
  rw [hrep8, ptsTo_append (by simp only [leBytes32, List.length_cons, List.length_nil]; omega),
      hrep4]
  have hlen32 : (leBytes32 0#32).length = 4 := rfl
  rw [hlen32]
  refine Entails.trans ?_ (sepExists_intro _ (0#32 : BitVec 32))
  refine Entails.trans ?_ (sepExists_intro _ (0#32 : BitVec 32))
  refine Entails.trans ?_ (sepExists_intro _ (0#32 : BitVec 32))
  refine Entails.trans ?_ (sepExists_intro _ (0#32 : BitVec 32))
  have hinv : MuslSigactionGlobalsInv 0#32 0#32 0#32 0#32 ∧
      (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
      (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
      (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
      (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 :=
    ⟨MuslSigactionGlobalsInv_init, hhs_align, hhs_bound, hun_align, hei_align⟩
  sep_cancel

/-! ## 2. User-Space `struct sigaction` Validity & Old-Action Encoding -/

/-- Valid changeable non-`SIGABRT` musl signal number (`1..31` or `35..64`, excluding `SIGABRT = 6`,
    `SIGKILL = 9`, `SIGSTOP = 19`, and musl-internal signals `32..34`). -/
def ValidMuslSignum (signum : BitVec 32) : Prop :=
  1 ≤ signum.toNat ∧
  signum.toNat ≤ 64 ∧
  signum ≠ LINUX_SIGABRT ∧
  signum ≠ LINUX_SIGKILL ∧
  signum ≠ LINUX_SIGSTOP ∧
  (signum.toNat < 32 ∨ 35 ≤ signum.toNat)

/-- User-space and kernel validity for `sigaction(signum, act, oldact)` (`act ≠ 0`):
    `actBs` is a 152-byte musl `struct sigaction` (`sa_handler` at `+0`, `sa_mask` at `+8`,
    `sa_flags` at `+0x88`), `signum` satisfies `ValidMuslSignum`, and `sa_handler` is
    `SIG_DFL` (`0`), `SIG_IGN` (`1`), or a custom handler on `SIGSEGV` (`11`) / `SIGBUS` (`7`). -/
def ValidMuslSigactionSet (signum : BitVec 32) (actBs : List (BitVec 8)) : Prop :=
  actBs.length = 152 ∧
  ValidMuslSignum signum ∧
  (word64OfBytesLE actBs 0 = SIG_DFL ∨
   word64OfBytesLE actBs 0 = SIG_IGN ∨
   signum = LINUX_SIGSEGV ∨
   signum = LINUX_SIGBUS)

/-- Write the kernel-returned `oldSa` fields (`sa_handler` at `+0`, `sa_mask[0..8)` at `+8`,
    `sa_flags` at `+0x88`) into an existing 152-byte musl `struct sigaction` buffer `oldBs`. -/
def muslWriteOldSigaction (oldBs : List (BitVec 8)) (oldSa : SigAction) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice oldBs 0 (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask))
    0x88 (leBytes32 (oldSa.flags.truncate 32))

@[simp] theorem length_muslWriteOldSigaction {oldBs : List (BitVec 8)} (oldSa : SigAction)
    (hlen : oldBs.length = 152) :
    (muslWriteOldSigaction oldBs oldSa).length = 152 := by
  unfold muslWriteOldSigaction
  have h16 : (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask).length = 16 := rfl
  have h4 : (leBytes32 (oldSa.flags.truncate 32)).length = 4 := rfl
  have hw1 : (AtomSep.Pure.writeSlice oldBs 0
      (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask)).length = 152 := by
    rw [AtomSep.Pure.writeSlice_length (by omega), hlen]
  rw [AtomSep.Pure.writeSlice_length (by omega), hw1]

theorem ValidMuslSignum.sle_zero_false {signum : BitVec 32} (h : ValidMuslSignum signum) :
    signum.sle 0#32 = false := by
  obtain ⟨hlo, hhi, _⟩ := h
  have hmsb : signum.msb = false := by
    rw [BitVec.msb_eq_decide]
    simp only [decide_eq_false_iff_not]
    omega
  have hm0 : (0#32 : BitVec 32).msb = false := rfl
  have ht0 : (0#32 : BitVec 32).toNat = 0 := rfl
  rw [BitVec.sle_eq_decide]
  simp only [BitVec.toInt_eq_msb_cond, hmsb, hm0, ht0, Bool.false_eq_true, ↓reduceIte,
    decide_eq_false_iff_not]
  omega

theorem ValidMuslSigactionSet.toKernel {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs)
    (flags64 restorer mask64 : BitVec 64) :
    ValidRtSigactionSet signum
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ leBytes64 mask64) := by
  obtain ⟨_, hsig, hdisp⟩ := h
  refine ⟨rfl, hsig.sle_zero_false, hsig.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1, ?_⟩
  have hw0 : word64OfBytesLE
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ leBytes64 mask64) 0 = word64OfBytesLE actBs 0 := by
    simp only [List.append_assoc, word64OfBytesLE_append_leBytes64_zero]
  rw [hw0]
  exact hdisp

/-! ## 3. `__libc_sigaction` Specifications (`stackNeed := 144`) -/

/-- Persistent code context required by `__libc_sigaction`. -/
def libcSigactionCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded libc_sigactionAtom pl ∗
  CodeAtomLoaded memcpyAtom pl ∗
  CodeAtomLoaded syscall_retAtom pl

instance instSepPersistentLibcSigactionCodeCtx (pl : LinkPlacement) :
    SepPersistent (libcSigactionCodeCtx pl) := by
  unfold libcSigactionCodeCtx
  infer_instance

/-- `__libc_sigaction(sig, NULL, NULL)` (`act = 0`, `oldact = 0`). -/
def libcSigactionQueryNullSpec : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧ rb.x2 = 0#64⌝
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝

#derive_abi_frames libcSigactionQueryNullSpec

/-- `__libc_sigaction(sig, NULL, oldact)` over uninitialized `oldact` slices (`+0..16` and `+0x88..0x8c`). -/
def libcSigactionQueryOldUninitSpec : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
    ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4
  post := fun rb rb' =>
    ∃ₛ oldSa : SigAction,
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsTo rb.x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
      ptsTo (rb.x2 + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32))

#derive_abi_frames libcSigactionQueryOldUninitSpec

/-- `__libc_sigaction(sig, NULL, oldact)` over uninitialized `oldact` slices (`+0..16` and `+0x88..0x8c`)
    under exclusive kernel signal-disposition ownership `sigActionsOwn acts`. -/
def libcSigactionQueryOldOwnUninitSpec (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
    sigActionsOwn acts ∗
    ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    (sigActionsOwn acts ∗
      ptsTo rb.x2 .full (leBytes64 (acts (rb.x0.truncate 32)).handler ++
        leBytes64 (acts (rb.x0.truncate 32)).mask) ∗
      ptsTo (rb.x2 + 0x88#64) .full (leBytes32 ((acts (rb.x0.truncate 32)).flags.truncate 32)))

#derive_abi_frames libcSigactionQueryOldOwnUninitSpec

/-- `__libc_sigaction(sig, NULL, oldact)` over an initialized 152-byte `oldBs` buffer. -/
def libcSigactionQueryOldSpec (oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧ oldBs.length = 152⌝ ∗
    ptsTo rb.x2 .full oldBs
  post := fun rb rb' =>
    ∃ₛ oldSa : SigAction,
      ⌜rb'.x0 = 0#64⌝ ∗
      ptsTo rb.x2 .full (muslWriteOldSigaction oldBs oldSa)

#derive_abi_frames libcSigactionQueryOldSpec

/-- `__libc_sigaction(sig, act, NULL)` (`act ≠ 0`, `oldact = 0`). -/
def libcSigactionSetNullSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ rb.x2 = 0#64 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsTo rb.x1 dqAct actBs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ((∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗
      ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
      ptsTo rb.x1 dqAct actBs)

#derive_abi_frames libcSigactionSetNullSpec

/-- `__libc_sigaction(sig, act, oldact)` (`act ≠ 0`, `oldact ≠ 0`) over uninitialized `oldact` slices. -/
def libcSigactionSetOldUninitSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsTo rb.x1 dqAct actBs ∗
    ptsToUninit rb.x2 16 ∗
    ptsToUninit (rb.x2 + 0x88#64) 4
  post := fun rb rb' =>
    ∃ₛ newSa : SigAction,
      ⌜rb'.x0 = 0#64⌝ ∗
      (sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo rb.x1 dqAct actBs ∗
        ptsTo rb.x2 .full (leBytes64 (acts (rb.x0.truncate 32)).handler ++
          leBytes64 (acts (rb.x0.truncate 32)).mask) ∗
        ptsTo (rb.x2 + 0x88#64) .full (leBytes32 ((acts (rb.x0.truncate 32)).flags.truncate 32)))

#derive_abi_frames libcSigactionSetOldUninitSpec

/-- `__libc_sigaction(sig, act, oldact)` (`act ≠ 0`, `oldact ≠ 0`) over a 152-byte `oldBs` buffer. -/
def libcSigactionSetOldSpec (pl : LinkPlacement)
    (dqThr dqAct : Dfrac) (thrByte : BitVec 8) (acts : BitVec 32 → SigAction)
    (actBs oldBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 ∧
      oldBs.length = 152 ∧
      ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗
    ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
    ptsTo rb.x1 dqAct actBs ∗
    ptsTo rb.x2 .full oldBs
  post := fun rb rb' =>
    ∃ₛ newSa : SigAction,
      ⌜rb'.x0 = 0#64⌝ ∗
      (sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa) ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo rb.x1 dqAct actBs ∗
        ptsTo rb.x2 .full (muslWriteOldSigaction oldBs (acts (rb.x0.truncate 32))))

#derive_abi_frames libcSigactionSetOldSpec

/-! ## 4. Syscall, Old-Buffer Splitting, Stack Bounds, & LL/SC Helpers -/

/-- Persistent-code-context wrapper for `SYS_rt_sigprocmask` (`135`, `SIG_UNBLOCK = 1`) on a
    non-`SIGABRT` mask when `sigMaskOwn 0#64` holds (`0#64 &&& ~~~req = 0#64`). -/
theorem step_sys_rt_sigprocmask_unblock_zero_in_ctx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx R : SepProp} [SepPersistent ctx]
    {rb : MachineRegs} {dq : Dfrac} {setBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ codeAt pc (leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : rb.x0.truncate 32 = 1#32)
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ sigMaskOwn 0#64 ∗ ptsTo rb.x1 dq setBs ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ sigMaskOwn 0#64 ∗ ptsTo rb.x1 dq setBs ∗ R) post := by
  refine Reaches.step_sys_rt_sigprocmask_unblock_nonabrt_in_ctx
    hcode halign hnr hhow hset_ne hset_len hold hsz ?_ hnoabrt
  simpa only [BitVec.zero_and] using hcont

set_option maxRecDepth 2048 in
/-- Extract `codeAt` and alignment for `svc #0` at `+0xd4` (`212`) of `libc_sigactionAtom`. -/
theorem with_libc_sigaction_svc_d4 {onExit : ProcessOutcome → Prop}
    {Q : SepProp} {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hk :
      (libcSigactionCodeCtx pl ⊢
        codeAt (pl.atomAddr libc_sigactionAtom.id + 212#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr libc_sigactionAtom.id + 212#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 212#64)
        (libcSigactionCodeCtx pl ∗ Q) post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 212#64)
      (libcSigactionCodeCtx pl ∗ Q) post := by
  have hlen : libc_sigactionAtom.bytes.length = 424 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := libc_sigactionAtom) (pl := pl)
    (off := 212) (by decide) (by omega) (by decide) (by decide)
  have hctx0 : libcSigactionCodeCtx pl ⊢ CodeAtomLoaded libc_sigactionAtom pl :=
    sepConj_elim_left _ _
  have hpure : (libcSigactionCodeCtx pl ∗ Q) ⊢
      ⌜(pl.atomAddr libc_sigactionAtom.id + 212#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx0 (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE libc_sigactionAtom.bytes 212 = svc0InstrWord := by decide
  have hcode :
      libcSigactionCodeCtx pl ⊢
        codeAt (pl.atomAddr libc_sigactionAtom.id + 212#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx0 (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

set_option maxRecDepth 2048 in
/-- Extract `codeAt` and alignment for `svc #0` at `+0x158` (`344`) of `libc_sigactionAtom`. -/
theorem with_libc_sigaction_svc_158 {onExit : ProcessOutcome → Prop}
    {Q : SepProp} {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hk :
      (libcSigactionCodeCtx pl ⊢
        codeAt (pl.atomAddr libc_sigactionAtom.id + 344#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr libc_sigactionAtom.id + 344#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 344#64)
        (libcSigactionCodeCtx pl ∗ Q) post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 344#64)
      (libcSigactionCodeCtx pl ∗ Q) post := by
  have hlen : libc_sigactionAtom.bytes.length = 424 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := libc_sigactionAtom) (pl := pl)
    (off := 344) (by decide) (by omega) (by decide) (by decide)
  have hctx0 : libcSigactionCodeCtx pl ⊢ CodeAtomLoaded libc_sigactionAtom pl :=
    sepConj_elim_left _ _
  have hpure : (libcSigactionCodeCtx pl ∗ Q) ⊢
      ⌜(pl.atomAddr libc_sigactionAtom.id + 344#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx0 (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE libc_sigactionAtom.bytes 344 = svc0InstrWord := by decide
  have hcode :
      libcSigactionCodeCtx pl ⊢
        codeAt (pl.atomAddr libc_sigactionAtom.id + 344#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx0 (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

/-- Stack pointer offset non-null and non-wrapping bounds inside `__libc_sigaction`'s 112-byte frame
    under `144 ≤ sp.toNat`. -/
theorem libc_sigaction_sp_bounds {sp : BitVec 64} (hcap : 144 ≤ sp.toNat) :
    (sp - 112#64) + 48#64 ≠ 0#64 ∧
    ((sp - 112#64) + 48#64).toNat + 32 ≤ 2 ^ 64 ∧
    ((sp - 112#64) + 72#64).toNat + 8 ≤ 2 ^ 64 ∧
    (sp - 112#64) + 80#64 ≠ 0#64 ∧
    ((sp - 112#64) + 80#64).toNat + 32 ≤ 2 ^ 64 ∧
    ((sp - 112#64) + 104#64).toNat + 8 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 112#64).toNat = sp.toNat - 112 := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · rw [BitVec.le_def]; change 112 ≤ sp.toNat; omega
  have hadd48 : ((sp - 112#64) + 48#64).toNat = sp.toNat - 64 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 112 + 48) % 2 ^ 64 = sp.toNat - 64
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hadd72 : ((sp - 112#64) + 72#64).toNat = sp.toNat - 40 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 112 + 72) % 2 ^ 64 = sp.toNat - 40
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hadd80 : ((sp - 112#64) + 80#64).toNat = sp.toNat - 32 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 112 + 80) % 2 ^ 64 = sp.toNat - 32
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hadd104 : ((sp - 112#64) + 104#64).toNat = sp.toNat - 8 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 112 + 104) % 2 ^ 64 = sp.toNat - 8
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, by omega, by omega, ?_, by omega, by omega⟩
  · intro hz; have h0 : ((sp - 112#64) + 48#64).toNat = 0 := by rw [hz]; rfl
    omega
  · intro hz; have h0 : ((sp - 112#64) + 80#64).toNat = 0 := by rw [hz]; rfl
    omega

/-- Decompose a 152-byte `ptsTo addr .full oldBs` into uninitialized `+0..16` and `+136..140`
    slices plus untouched middle/tail slices via `|==>`. -/
theorem split_old_sigaction_buf (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hlen : oldBs.length = 152) :
    ptsTo addr .full oldBs ⊢ |==>
      (ptsToUninit addr 16 ∗
       ptsToUninit (addr + 0x88#64) 4 ∗
       ptsTo (addr + 16#64) .full ((oldBs.drop 16).take 120) ∗
       ptsTo (addr + 140#64) .full (oldBs.drop 140)) := by
  have heq : oldBs =
      oldBs.take 16 ++ ((oldBs.drop 16).take 120 ++
        ((oldBs.drop 136).take 4 ++ oldBs.drop 140)) := by
    have h1 : oldBs = oldBs.take 16 ++ oldBs.drop 16 := (List.take_append_drop 16 oldBs).symm
    have h2 : oldBs.drop 16 = (oldBs.drop 16).take 120 ++ (oldBs.drop 16).drop 120 :=
      (List.take_append_drop 120 (oldBs.drop 16)).symm
    have h3 : (oldBs.drop 16).drop 120 = oldBs.drop 136 := by rw [List.drop_drop]
    have h4 : oldBs.drop 136 = (oldBs.drop 136).take 4 ++ (oldBs.drop 136).drop 4 :=
      (List.take_append_drop 4 (oldBs.drop 136)).symm
    have h5 : (oldBs.drop 136).drop 4 = oldBs.drop 140 := by rw [List.drop_drop]
    conv => lhs; rw [h1, h2, h3, h4, h5]
  have ht16 : (oldBs.take 16).length = 16 := by simp [hlen]
  have ht120 : ((oldBs.drop 16).take 120).length = 120 := by simp [hlen]
  have ht4 : ((oldBs.drop 136).take 4).length = 4 := by simp [hlen]
  have hd140 : (oldBs.drop 140).length = 12 := by simp [hlen]
  conv => lhs; rw [heq]
  rw [ptsTo_append (by simp [ht16, ht120, ht4, hd140]),
      ht16,
      ptsTo_append (by simp [ht120, ht4, hd140]),
      ht120,
      ptsTo_append (by simp [ht4, hd140]),
      ht4]
  have ha136 : addr + BitVec.ofNat 64 16 + BitVec.ofNat 64 120 = addr + 0x88#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha140 : addr + 0x88#64 + BitVec.ofNat 64 4 = addr + 140#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha16 : addr + BitVec.ofNat 64 16 = addr + 16#64 := rfl
  rw [ha136, ha140, ha16]
  sep_frame

/-- Recombine written `+0..16` and `+136..140` slices with untouched middle/tail slices back into
    `ptsTo addr .full (muslWriteOldSigaction oldBs oldSa)`. -/
theorem merge_old_sigaction_buf (addr : BitVec 64) (oldBs : List (BitVec 8)) (oldSa : SigAction)
    (hlen : oldBs.length = 152) :
    (ptsTo addr .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
     ptsTo (addr + 0x88#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗
     ptsTo (addr + 16#64) .full ((oldBs.drop 16).take 120) ∗
     ptsTo (addr + 140#64) .full (oldBs.drop 140)) ⊢
    ptsTo addr .full (muslWriteOldSigaction oldBs oldSa) := by
  let p0 := leBytes64 oldSa.handler ++ leBytes64 oldSa.mask
  let p1 := leBytes32 (oldSa.flags.truncate 32)
  have hp0 : p0.length = 16 := rfl
  have hp1 : p1.length = 4 := rfl
  have ht120 : ((oldBs.drop 16).take 120).length = 120 := by simp [hlen]
  have hd140 : (oldBs.drop 140).length = 12 := by simp [hlen]
  have hw : muslWriteOldSigaction oldBs oldSa =
      p0 ++ ((oldBs.drop 16).take 120 ++ (p1 ++ oldBs.drop 140)) := by
    unfold muslWriteOldSigaction AtomSep.Pure.writeSlice
    change (oldBs.take 0 ++ p0 ++ oldBs.drop (0 + p0.length)).take 0x88 ++ p1 ++
        (oldBs.take 0 ++ p0 ++ oldBs.drop (0 + p0.length)).drop (0x88 + p1.length) =
      p0 ++ ((oldBs.drop 16).take 120 ++ (p1 ++ oldBs.drop 140))
    have htake0 : oldBs.take 0 = [] := rfl
    rw [htake0, List.nil_append, Nat.zero_add, hp0, hp1]
    have h136 : (0x88 : Nat) = 136 := rfl
    have h140 : (0x88 + 4 : Nat) = 140 := rfl
    rw [h136, h140, List.take_append, List.drop_append, hp0,
        List.take_of_length_le (l := p0) (by rw [hp0]; omega),
        List.drop_eq_nil_of_le («as» := p0) (by rw [hp0]; omega),
        List.nil_append, List.drop_drop]
    simp only [List.append_assoc]
  have ha136 : addr + BitVec.ofNat 64 16 + BitVec.ofNat 64 120 = addr + 0x88#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha140 : addr + 0x88#64 + BitVec.ofNat 64 4 = addr + 140#64 := by
    rw [BitVec.add_assoc]; rfl
  have ha16 : addr + BitVec.ofNat 64 16 = addr + 16#64 := rfl
  have hb0 : p0.length + ((oldBs.drop 16).take 120 ++ (p1 ++ oldBs.drop 140)).length ≤ 2 ^ 64 := by
    simp only [List.length_append, hp0, ht120, hp1, hd140]; omega
  have hb1 : ((oldBs.drop 16).take 120).length + (p1 ++ oldBs.drop 140).length ≤ 2 ^ 64 := by
    simp only [List.length_append, ht120, hp1, hd140]; omega
  have hb2 : p1.length + (oldBs.drop 140).length ≤ 2 ^ 64 := by
    simp only [hp1, hd140]; omega
  conv =>
    rhs
    rw [hw, ptsTo_append hb0, hp0, ptsTo_append hb1, ht120, ptsTo_append hb2, hp1,
        ha136, ha140, ha16]
  change (ptsTo addr .full p0 ∗
     ptsTo (addr + 0x88#64) .full p1 ∗
     ptsTo (addr + 16#64) .full ((oldBs.drop 16).take 120) ∗
     ptsTo (addr + 140#64) .full (oldBs.drop 140)) ⊢ _
  sep_perm

private theorem truncate32_or_zeroExtend64 (a b : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 a ||| BitVec.zeroExtend 64 b) = a ||| b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change ((a.setWidth 64 ||| b.setWidth 64).setWidth 32).getLsbD i = (a ||| b).getLsbD i
  simp [hi]

/-- Verify the LL/SC `ldaxr`/`orr`/`stlxr`/`cbnz`/`b 0x54` loop at `+0x80..+0x90` of
    `libc_sigactionAtom`, atomically OR-ing `rb.x5.truncate 32` into `handler_set[0]`. -/
theorem libc_sigaction_llsc_hs0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb : MachineRegs} {hs0 : BitVec 32} {R : SepProp} {post : BitVec 64 → SepProp}
    (hhs_align : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hcont : ∀ (x3' : BitVec 64),
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 84#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id, x2 := 0#64, x3 := x3' } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full (rb.x5.truncate 32 ||| hs0) ∗ R)
        post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 128#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id } ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗ R)
      post := by
  have hhs_align4 : (pl.atomAddr handler_setAtom.id).toNat % 4 = 0 := by omega
  apply Reaches.intro_exclFuel
  intro k
  induction k generalizing rb with
  | zero =>
    have hpre :
        (exclFuel 0 ∗ (libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗ R)) =
        (libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗ exclFuel 0 ∗ R) := by ac_rfl
    rw [hpre]
    sym_steps 2
    sym_stxr hk0
    · sym_branch hcbnz
      sym_steps 1
      rw [truncate32_or_zeroExtend64]
      norm_regs
      refine Reaches.mono_pre ?_ (hcont ((rb.x5.truncate 32 ||| hs0).zeroExtend 64))
      sep_frame
    · omega
  | succ k ih =>
    have hpre :
        (exclFuel (k + 1) ∗ (libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗ R)) =
        (libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := pl.atomAddr handler_setAtom.id } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗ exclFuel (k + 1) ∗ R) := by ac_rfl
    rw [hpre]
    sym_steps 2
    sym_stxr hk
    · sym_branch hcbnz
      sym_steps 1
      rw [truncate32_or_zeroExtend64]
      norm_regs
      refine Reaches.mono_pre ?_ (hcont ((rb.x5.truncate 32 ||| hs0).zeroExtend 64))
      sep_frame
    · sym_branch hcbnz
      rw [Nat.add_sub_cancel, truncate32_or_zeroExtend64]
      norm_regs
      have hih := ih (rb := { rb with x2 := 1#64, x3 := (rb.x5.truncate 32 ||| hs0).zeroExtend 64 })
        (fun x3' => by
          norm_regs
          exact hcont x3')
      refine Reaches.mono_pre ?_ hih
      dsimp only
      sep_perm

end VerifiedLibraries.MuslRust
end
