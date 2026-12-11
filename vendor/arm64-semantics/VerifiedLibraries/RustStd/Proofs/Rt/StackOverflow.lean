/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaltstack
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowMake
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas4Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
public import VerifiedLibraries.RustStd.Proofs.Builtins.Swp4Rel

/-!
# Rust `std::sys::pal::unix::stack_overflow::imp` Proofs (`StackOverflow`)

Re-exports `StackOverflowMake` (`make_handler` for `main_thread = true`) and verifies
`drop_handler` (empty `THREAD_INFO` `BTreeMap`, `root = 0#64`) for both:
1. `drop_handler_zero_ok_of_deps` / `drop_handler_zero_sym_ok`: `data = 0#64` (skips
   `sigaltstack`/`munmap`, acquires and releases the empty `THREAD_INFO` mutex).
2. `drop_handler_active_ok_of_deps` / `drop_handler_active_sym_ok`: `data = base + 4096#64`
   (queries `getauxval(51)`, disables the alternate signal stack via `sigaltstackDisablePadSpec`,
   unmaps `[base, base + pgLen)` via `munmap`, and acquires/releases the empty `THREAD_INFO` mutex).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

attribute [local simp]
  errnoLocationSpec_frameX16 errnoLocationSpec_frameX30
  munmapSpec_frameX16 munmapSpec_frameX30
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  aarch64Cas8AcqSpec_frameX16 aarch64Cas8AcqSpec_frameX30
  aarch64Swp4RelSpec_frameX16 aarch64Swp4RelSpec_frameX30

abbrev globalPanicCountSym : String :=
  "_RNvNtNtCsiKaSbYLw9fL_3std9panicking11panic_count18GLOBAL_PANIC_COUNT"

abbrev dropHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handlerAtom

/-- Shared `THREAD_INFO` mutex + `GLOBAL_PANIC_COUNT` resources preserved by `drop_handler` when
    the `THREAD_INFO` `BTreeMap` is empty (`root = 0#64`). -/
def dropHandlerMutexSep (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8) : SepProp :=
  tpidrOwn .discarded tp ∗
  ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
  ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
  ptsToU64 (unixGlobalsAddr pl + 40#64) dqRoot 0#64 ∗
  ptsToU32 (unixGlobalsAddr pl + 64#64) .full 0#32 ∗
  ptsToU8 (unixGlobalsAddr pl + 68#64) dqPoison 0#8 ∗
  ptsToU64 (unixGlobalsAddr pl + 72#64) .full 0#64

/-- Contract for `drop_handler(0)` (`stackNeed := 240`, no `sigaltstack` or `munmap` calls). -/
def dropHandlerZeroSpec (pl : LinkPlacement) (tp : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 240
  pre := fun rb =>
    ⌜rb.x0 = 0#64 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64⌝ ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  post := fun _ _ =>
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

#derive_abi_frames dropHandlerZeroSpec

/-- Contract for `drop_handler(base + 4096)` (`stackNeed := 304` = `240` local + `64` `munmap`). -/
def dropHandlerActiveSpec (pl : LinkPlacement) (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 304
  pre := fun rb =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    let sas : SigAltStack := { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 }
    ⌜rb.x0 = base + 4096#64 ∧
      base + 4096#64 ≠ 0#64 ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + pgLen ≤ USER_VA_LIMIT ∧
      sas.onSigStack (rb.sp - 256#64) = false ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn sas ∗
    protNoneRange base 4096 ∗
    ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag
  post := fun _ _ =>
    let pgLen := altStackTotalPgLen auxPairs
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
    physMem (pgLen - 4096) ∗
    dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag

#derive_abi_frames dropHandlerActiveSpec

private theorem unixGlobals_align_facts {u : BitVec 64} (halign : u.toNat % 8 = 0)
    (hbnd : u.toNat + 96 ≤ 2 ^ 64) :
    (u + 64#64).toNat % 4 = 0 ∧ (u + 72#64).toNat % 8 = 0 ∧
    (u + 40#64).toNat % 8 = 0 ∧ (u + 88#64).toNat % 8 = 0 := by
  have h64 : (u + 64#64).toNat = u.toNat + 64 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 64 < 2 ^ 64; omega)
  have h72 : (u + 72#64).toNat = u.toNat + 72 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 72 < 2 ^ 64; omega)
  have h40 : (u + 40#64).toNat = u.toNat + 40 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 40 < 2 ^ 64; omega)
  have h88 : (u + 88#64).toNat = u.toNat + 88 := by
    rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by change u.toNat + 88 < 2 ^ 64; omega)
  omega

private theorem sp_sub152_bounds {sp : BitVec 64} (hcap : 304 ≤ sp.toNat) :
    sp - 152#64 ≠ 0#64 ∧ (sp - 152#64).toNat + 24 ≤ 2 ^ 64 ∧
    (sp - 152#64).toNat ≤ 18446744073709551592 ∧
    sp - 240#64 + 88#64 = sp - 152#64 ∧ sp - 240#64 - 16#64 = sp - 256#64 := by
  have hlt := sp.isLt
  have hsub : (sp - 152#64).toNat = sp.toNat - 152 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 152 ≤ sp.toNat; omega)]; rfl
  have hs240 : (sp - 240#64).toNat = sp.toNat - 240 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 240 ≤ sp.toNat; omega)]; rfl
  have hs256 : (sp - 256#64).toNat = sp.toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 256 ≤ sp.toNat; omega)]; rfl
  have hne : sp - 152#64 ≠ 0#64 := fun heq => by
    have h0 : (sp - 152#64).toNat = 0 := by rw [heq]; rfl
    omega
  have ha1 : sp - 240#64 + 88#64 = sp - 152#64 := BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_add, hs240, Nat.mod_eq_of_lt (by change sp.toNat - 240 + 88 < 2 ^ 64; omega),
      hsub]; change sp.toNat - 240 + 88 = sp.toNat - 152; omega
  have ha2 : sp - 240#64 - 16#64 = sp - 256#64 := BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs240]; change 16 ≤ sp.toNat - 240; omega),
      hs240, hs256]; change sp.toNat - 240 - 16 = sp.toNat - 256; omega
  exact ⟨hne, by omega, by omega, ha1, ha2⟩

private theorem altStack_munmapRegion (base : BitVec 64) {pgLen : Nat} (h4096 : 4096 ≤ pgLen)
    (hlim : pgLen ≤ 2 ^ 36) :
    MunmapRegion
      (protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (pgLen - 4096))
      base pgLen (pgLen - 4096) := by
  have heq_len : 4096 + (pgLen - 4096) = pgLen := by omega
  have heq_ref : 0 + (pgLen - 4096) = pgLen - 4096 := by omega
  have hsep := MunmapRegion.sep
    (.protNone base 4096 (by decide))
    (.uninit (base + 4096#64) (pgLen - 4096) (by omega))
    (by omega)
  rwa [heq_len, heq_ref] at hsep

private theorem resolve_unixGlobals (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) off =
    unixGlobalsAddr pl + BitVec.ofInt 64 off := by
  simp [LinkPlacement.resolveTarget, unixGlobalsAddr]

private theorem saved_reg_offs (sp0 : BitVec 64) :
    sp0 + 176#64 + 16#64 = sp0 + 192#64 ∧
    sp0 + 192#64 + 16#64 = sp0 + 208#64 ∧
    sp0 + 208#64 + 16#64 = sp0 + 224#64 := by
  simp only [BitVec.add_assoc]; exact ⟨rfl, rfl, rfl⟩

private theorem with_regs_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rb ∗ rest)
    (k : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre hperm (k rb rfl)

set_option maxHeartbeats 400000 in
/-- Shared proof of `drop_handler` from `+0x68` (`bl __errno_location`) to `+0x2f8` (`ret`). -/
private theorem drop_handler_from_68 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (stackCap : Nat) (R : SepProp) (rb0 rb : MachineRegs)
    (hcap_ge : 240 ≤ stackCap) (hsp_cap : stackCap ≤ rb0.sp.toNat)
    (hsp_mid : (rb0.sp - 240#64).toNat % 16 = 0) (hrb_sp : rb.sp = rb0.sp - 240#64)
    (hcs_mid : CalleeSavedPreserved rb0
      { rb with x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
                x23 := rb0.x23, x24 := rb0.x24, x25 := rb0.x25, x26 := rb0.x26,
                x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp })
    (halign : (unixGlobalsAddr pl).toNat % 8 = 0) (hbnd : (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    Reaches onExit (pl.atomAddr dropHandlerAtom.id + 0x68#64)
      ((CodeAtomLoaded dropHandlerAtom pl ∗
          GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx) ∗
        regsOwn rb ∗
        StackBelow (rb0.sp - 240#64) (stackCap - 240) ∗
        ptsToUninit (rb0.sp - 240#64) 160 ∗
        ptsTo (rb0.sp - 240#64 + 160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (rb0.sp - 240#64 + 176#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
        ptsTo (rb0.sp - 240#64 + 192#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
        ptsTo (rb0.sp - 240#64 + 208#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
        ptsTo (rb0.sp - 240#64 + 224#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗
        R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp stackCap ∗
          (dropHandlerMutexSep pl tp dqLse dqPanic dqRoot dqPoison lseFlag ∗ R)) := by
  dsimp only [dropHandlerMutexSep]
  obtain ⟨h64_align4, h72_align8, h40_align8, _⟩ := unixGlobals_align_facts halign hbnd
  have hrb_sp_align : rb.sp.toNat % 16 = 0 := by rw [hrb_sp]; exact hsp_mid
  rw [← hrb_sp]
  sym_call herrno
  rw [hrb_sp]
  apply Reaches.assert_pure (φ := rb_ret.x0 = tp - 0xa4#64) (by sep_frame)
  intro hx0_errno; rw [hx0_errno]
  sym_steps 6; norm_regs
  simp only [resolve_unixGlobals, show (BitVec.ofInt 64 64) = 64#64 from rfl]
  sym_call hcas4
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (0#32).zeroExtend 64) (by sep_frame)
  intro hx0_cas4; rw [hx0_cas4]
  sym_steps 1; sym_branch hbne_cas4
  sym_steps 4; sym_branch hbne_panic1
  sym_steps 9; norm_regs
  sym_call hcas8
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_cas8; rw [hx0_cas8]
  sym_steps 1; sym_branch hbeq_cas8
  sym_steps 3; sym_branch hcbz_root
  simp only [resolve_unixGlobals, show (BitVec.ofInt 64 72) = 72#64 from rfl]
  sym_steps 1; sym_branch htbnz_p
  sym_steps 2; sym_branch hbne_panic2
  sym_steps 2; norm_regs
  simp only [resolve_unixGlobals, show (BitVec.ofInt 64 64) = 64#64 from rfl]
  sym_call hswp4
  simp only [← pure_sepConj_pure]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (1#32).zeroExtend 64) (by sep_frame)
  intro hx0_swp4; rw [hx0_swp4]
  sym_steps 1; sym_branch hbeq_swp4
  sym_steps 6; sym_stack_free; sym_ret

/-- Parameterized `CodeAtom` proof of `drop_handler(0)`. -/
theorem drop_handler_zero_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id)
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx)
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropHandlerZeroSpec]
  apply Reaches.assert_pure (φ := rb.x0 = 0#64 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0_0, halign, hbnd⟩
  apply Reaches.assert_pure (φ := 240 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_cap
  have hsp_mid : (rb.sp - 240#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 240 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 240) % 16 = 0; omega
  rw [hx0_0]; sym_stack_alloc 240; sym_steps 7
  rcases saved_reg_offs (rb.sp - 240#64) with ⟨ho1, ho2, ho3⟩; rw [ho1, ho2, ho3]
  sym_branch hcbz_data
  · refine with_regs_front (by sep_frame; exact Entails.rfl) fun rb_mid hrb_mid => ?_
    have htail := drop_handler_from_68 onExit pl calleeCtx tp
      dqLse dqPanic dqRoot dqPoison lseFlag 240 emp rb rb_mid (by decide) hsp_cap hsp_mid
      (by rw [hrb_mid]) (by rw [hrb_mid]) halign hbnd herrno hcas4 hcas8 hswp4
      hven_68 hven_84 hven_c8 hven_2d4
    refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ htail)
    intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_); sep_perm
  · exfalso; rw [hx0_0] at hcbz_data; revert hcbz_data; decide

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler"]
theorem drop_handler_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp : BitVec 64) (dqLse dqPanic dqRoot dqPoison : Dfrac) (lseFlag : BitVec 8)
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler" =
      pl.atomAddr dropHandlerAtom.id)
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler")
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
        calleeCtx)
      (dropHandlerZeroSpec pl tp dqLse dqPanic dqRoot dqPoison lseFlag) := by
  rw [hsym]
  exact drop_handler_zero_ok_of_deps onExit pl calleeCtx tp
    dqLse dqPanic dqRoot dqPoison lseFlag
    herrno hcas4 hcas8 hswp4 hven_68 hven_84 hven_c8 hven_2d4

private theorem uninit24_of_disable_uss (sp1 stackSz : BitVec 64) :
    (ptsTo sp1 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsToUninit (sp1 + 12#64) 4 ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 stackSz)) ⊢
    |==> ptsToUninit sp1 24 := by
  have hu1 := ptsTo_uninit_of_full sp1 (leBytes64 0#64 ++ leBytes32 SS_DISABLE)
  have hu2 := ptsTo_uninit_of_full (sp1 + 16#64) (leBytes64 stackSz)
  have hl1 : (leBytes64 0#64 ++ leBytes32 SS_DISABLE).length = 12 := rfl
  have hl2 : (leBytes64 stackSz).length = 8 := rfl
  rw [hl1] at hu1
  rw [hl2] at hu2
  have h12_4 : (ptsTo sp1 .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsToUninit (sp1 + 12#64) 4) ⊢ |==> ptsToUninit sp1 16 := by
    refine Entails.trans (sepConj_mono_left _ hu1) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
    rw [← ptsToUninit_add (addr := sp1) (m := 12) (n := 4) (by decide)]
    exact Entails.rfl
  rw [← sepConj_assoc]
  refine Entails.trans (sepConj_mono h12_4 hu2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := sp1) (m := 16) (n := 8) (by decide)]
  exact Entails.rfl

private theorem merge_uninit160 (sp0 : BitVec 64) :
    (ptsToUninit sp0 88 ∗
      ptsToUninit (sp0 + 88#64) 24 ∗
      ptsToUninit (sp0 + 112#64) 48) =
    ptsToUninit sp0 160 := by
  have h1 : (ptsToUninit sp0 88 ∗ ptsToUninit (sp0 + 88#64) 24) = ptsToUninit sp0 112 :=
    (ptsToUninit_add (addr := sp0) (m := 88) (n := 24) (by decide)).symm
  have h2 : (ptsToUninit sp0 112 ∗ ptsToUninit (sp0 + 112#64) 48) = ptsToUninit sp0 160 :=
    (ptsToUninit_add (addr := sp0) (m := 112) (n := 48) (by decide)).symm
  rw [← sepConj_assoc, h1, h2]

private theorem prep_disable_uss {sp0 : BitVec 64} (bs : List (BitVec 8)) :
    (ptsTo (sp0 + 88#64) .full (leBytes64 0#64) ∗
      ptsTo (sp0 + 96#64) .full (leBytes32 (BitVec.truncate 32 2#64)) ∗
      ptsToUninit (sp0 + 96#64 + 4#64) 4 ∗
      ptsTo (sp0 + 104#64) .full bs) =
    (ptsTo (sp0 + 88#64) .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) ∗
      ptsToUninit (sp0 + 88#64 + 12#64) 4 ∗
      ptsTo (sp0 + 88#64 + 16#64) .full bs) := by
  have ha96 : sp0 + 96#64 = (sp0 + 88#64) + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha100 : sp0 + 96#64 + 4#64 = (sp0 + 88#64) + 12#64 := by simp only [BitVec.add_assoc]; rfl
  have ha104 : sp0 + 104#64 = (sp0 + 88#64) + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hdis : BitVec.truncate 32 2#64 = SS_DISABLE := rfl
  have hm : ptsTo (sp0 + 88#64) .full (leBytes64 0#64 ++ leBytes32 SS_DISABLE) =
      (ptsTo (sp0 + 88#64) .full (leBytes64 0#64) ∗
        ptsTo ((sp0 + 88#64) + 8#64) .full (leBytes32 SS_DISABLE)) := by
    rw [ptsTo_append (by simp only [leBytes64, leBytes32, List.length_cons, List.length_nil]; omega)]
    rfl
  rw [ha100, ha96, ha104, hdis, ← sepConj_assoc, ← sepConj_assoc, ← hm, sepConj_assoc]

set_option maxHeartbeats 400000 in
/-- Parameterized `CodeAtom` proof of `drop_handler(base + 4096)`. -/
theorem drop_handler_active_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec
        (protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none)
    (hven_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none)
    (hven_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none)
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit (pl.atomAddr dropHandlerAtom.id)
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗
        calleeCtx)
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [dropHandlerActiveSpec]
  apply Reaches.assert_pure (φ :=
    rb.x0 = base + 4096#64 ∧ base + 4096#64 ≠ 0#64 ∧
    MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
    base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
    ({ sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } :
      SigAltStack).onSigStack (rb.sp - 256#64) = false ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0_eq, hdata_ne0, _hbase_min, hbase_pg, hbase_lim, hon_sas,
    halign, hbnd, haux_hi, haux_keys, haux_ptr⟩
  apply Reaches.assert_pure (φ := 304 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hsp_cap
  have hsp_mid : (rb.sp - 240#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 240 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 240) % 16 = 0; omega
  obtain ⟨hsp152_ne, hsp152_24, hsp152_le, hsp152_eq, hsp256_eq⟩ := sp_sub152_bounds hsp_cap
  obtain ⟨_hsz_lo, _hsz_hi, _hsz_add, hsz_pos, hpg_lo, hpg_hi⟩ := altStackDataSize_bounds haux_hi
  obtain ⟨_, _, _, h88_align8⟩ := unixGlobals_align_facts halign hbnd
  have hdata_beq_false : ((base + 4096#64) == 0#64) = false := beq_false_of_ne hdata_ne0
  rw [hx0_eq]; sym_stack_alloc 240; sym_steps 7
  rcases saved_reg_offs (rb.sp - 240#64) with ⟨ho1, ho2, ho3⟩; rw [ho1, ho2, ho3]
  sym_branch hcbz_data
  · exfalso; rw [hx0_eq] at hcbz_data; exact hdata_ne0 (eq_of_beq hcbz_data)
  · sym_steps 2
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 51#64) = 51#64 from rfl]
    sym_call hgetauxval; have hcs1 := hcs
    apply Reaches.assert_pure (φ := rb_ret.x0 = lookupAuxvFirst auxPairs 51#64) (by sep_frame)
    intro hx0_aux; rw [hx0_aux]; sym_steps 6; norm_regs
    have hcsel : (if decide (12288#64 < lookupAuxvFirst auxPairs 51#64) = true
        then lookupAuxvFirst auxPairs 51#64
        else BitVec.zeroExtend 64 (BitVec.truncate 32 12288#64)) = altStackDataSize auxPairs := by
      unfold altStackDataSize; dsimp only; by_cases h : 12288#64 < lookupAuxvFirst auxPairs 51#64 <;> simp [h]
    rw [hcsel]; sym_steps 5; norm_regs
    sep_rw [prep_disable_uss (sp0 := rb.sp - 240#64) (leBytes64 (altStackDataSize auxPairs))]
    rw [show rb.sp - 240#64 + 160#64 - 72#64 = rb.sp - 152#64 by
          rw [show rb.sp - 240#64 + 160#64 - 72#64 = rb.sp - 240#64 + 88#64 by
            simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl]; exact hsp152_eq,
        show rb.sp - 240#64 + 96#64 + 4#64 + 12#64 = rb.sp - 240#64 + 112#64 by
          simp only [BitVec.add_assoc]; rfl, hsp152_eq]
    have hon_sas' : ({ sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } :
        SigAltStack).onSigStack (rb.sp - 240#64 - 16#64) = false := by rw [hsp256_eq]; exact hon_sas
    sym_call hsas_disable; have hcs2 := hcs
    sym_steps 2; norm_regs; rw [hx0_eq, BitVec.add_sub_cancel base 4096#64]
    have hreg := altStack_munmapRegion base hpg_lo hpg_hi
    sym_call hmunmap
    sep_rw [uninit24_of_disable_uss (rb.sp - 152#64) (altStackDataSize auxPairs)]
    rw [← hsp152_eq]; sep_rw [merge_uninit160 (rb.sp - 240#64)]
    refine with_regs_front (by sep_frame; exact Entails.rfl) fun rb_mid hrb_mid => ?_
    have hcs_mid : CalleeSavedPreserved rb
        { rb_mid with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                      x29 := rb.x29, x30 := rb.x30, sp := rb.sp } := by
      subst hrb_mid; constructor <;>
        simp only [
          hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq,
          hcs2.d8_eq, hcs2.d9_eq, hcs2.d10_eq, hcs2.d11_eq, hcs2.d12_eq, hcs2.d13_eq, hcs2.d14_eq, hcs2.d15_eq,
          hcs1.d8_eq, hcs1.d9_eq, hcs1.d10_eq, hcs1.d11_eq, hcs1.d12_eq, hcs1.d13_eq, hcs1.d14_eq, hcs1.d15_eq]
    have htail := drop_handler_from_68 onExit pl calleeCtx tp
      dqLse dqPanic dqRoot dqPoison lseFlag 304
      (ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
        ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗
        sigAltStackOwn { sp := 0#64, size := 0#64, ssFlags := SS_DISABLE } ∗
        physMem (altStackTotalPgLen auxPairs - 4096))
      rb rb_mid (by decide) hsp_cap hsp_mid (by rw [hrb_mid]) hcs_mid
      halign hbnd herrno hcas4 hcas8 hswp4
      hven_68 hven_84 hven_c8 hven_2d4
    refine Reaches.mono_pre (by sep_frame) (Reaches.mono_post ?_ htail)
    intro pc'; refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_); sep_perm

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler"]
theorem drop_handler_active_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (tp libcAddr auxvPtr base : BitVec 64)
    (dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv : Dfrac)
    (lseFlag : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler" =
      pl.atomAddr dropHandlerAtom.id)
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hsas_disable : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackDisablePadSpec
        { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 }
        (altStackDataSize auxPairs)))
    (hmunmap : AbiCallOk onExit (pl.symAddr "munmap") calleeCtx
      (munmapSpec
        (protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096))
        (altStackTotalPgLen auxPairs - 4096)))
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") calleeCtx (errnoLocationSpec tp))
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") calleeCtx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32))
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") calleeCtx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hswp4 : AbiCallOk onExit (pl.symAddr "__aarch64_swp4_rel") calleeCtx
      (aarch64Swp4RelSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 1#32))
    (hven_28 : pl.veneerAt dropHandlerAtom.id 0x28 = none)
    (hven_58 : pl.veneerAt dropHandlerAtom.id 0x58 = none)
    (hven_64 : pl.veneerAt dropHandlerAtom.id 0x64 = none)
    (hven_68 : pl.veneerAt dropHandlerAtom.id 0x68 = none)
    (hven_84 : pl.veneerAt dropHandlerAtom.id 0x84 = none)
    (hven_c8 : pl.veneerAt dropHandlerAtom.id 0xc8 = none)
    (hven_2d4 : pl.veneerAt dropHandlerAtom.id 0x2d4 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12drop_handler")
      (CodeAtomLoaded dropHandlerAtom pl ∗
        GotSlotFrozen pl (.sym globalPanicCountSym false) ∗ calleeCtx)
      (dropHandlerActiveSpec pl tp libcAddr auxvPtr base
        dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs) := by
  rw [hsym]; exact drop_handler_active_ok_of_deps onExit pl calleeCtx tp libcAddr auxvPtr base
    dqLse dqPanic dqRoot dqPoison dqPage dqLibc dqAuxv lseFlag auxPairs
    hgetauxval hsas_disable hmunmap herrno hcas4 hcas8 hswp4
    hven_28 hven_58 hven_64 hven_68 hven_84 hven_c8 hven_2d4
end VerifiedLibraries.RustStd
end
