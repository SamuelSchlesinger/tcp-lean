/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.SetThreadArea

/-!
# MuslRust `__init_tp` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.InitTp`)

Verifies GCC-compiled `init_tpAtom` (`__init_tp(td)`, `stackNeed := 32`):
1. Stores `td->self = td` at `[td, td + 8)` and advances `x0 := td + 0xc8`.
2. Calls `__set_thread_area(td + 0xc8)` at offset `0x18`, setting `TPIDR_EL0 := td + 0xc8` and
   returning `0`.
3. Sets `libc.can_do_threads := 1` at `__libc + 0x0`, sets `td->detach_state := 2` at `td + 0x28`,
   invokes `SYS_set_tid_address(&__thread_list_lock)` (`w8 = 96`) at offset `0x48`, populates
   `td->prev = td->next = td` (`td + 0x08`, `td + 0x10`), `td->sysinfo` (`*__sysinfo` at `td + 0x18`),
   `td->tid` (`SIM_TID` at `td + 0x20`), `td->robust_list.head` (`td + 0x78` at `td + 0x78`), and
   `td->locale` (`__libc + 0x38` at `td + 0x98`), returning `0`.
4. Freezes `tpidrOwn .full (td + 0xc8)` to persistent `tpidrOwn .discarded (td + 0xc8)`, exposing
   both `tpidrOwn .discarded (td + 0xc8)` (for `RustStd` thread-local storage at `tp + 0x10`) and
   `ErrnoOwn` (`[td + 0x24, td + 0x28) = (td + 0xc8) - 0xa4`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- AAPCS64 contract for `__init_tp(td)` (`stackNeed := 32`): initializes `200`-byte thread
    descriptor `td`, sets `libc.can_do_threads := 1`, installs `TPIDR_EL0 := td + 0xc8` frozen
    into both `tpidrOwn .discarded (rb.x0 + 0xc8#64)` and `ErrnoOwn`, and returns `0`. -/
def initTpSpec (pl : LinkPlacement) (oldTp : BitVec 64)
    (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 .full tdBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    tpidrOwn .full oldTp
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    tpidrOwn .discarded (rb.x0 + 0xc8#64) ∗
    ErrnoOwn ∗
    ptsTo (pl.symAddr "__libc") .full (AtomSep.Pure.writeSlice libcBs 0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames initTpSpec

private theorem split_td_for_init_tp (td : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = Pure.pthreadPrefixBytes) :
    ptsTo td .full bs ⊢ |==>
      (ptsToUninit td 36 ∗
        ptsToU32 ((td + 0xc8#64) - 0xa4#64) .full (word32OfBytesLE bs 0x24) ∗
        ptsToUninit (td + 40#64) 160) := by
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  rw [Pure.tp_sub_0xa4_eq_td_add_0x24]
  dsimp only [ptsToU32]
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega : 0x24 + 4 ≤ bs.length)]
  sep_frame

private theorem freeze_tpidr_and_errnoOwn (tp : BitVec 64) (errnoVal : BitVec 32) :
    (tpidrOwn .full tp ∗ ptsToU32 (tp - 0xa4#64) .full errnoVal) ⊢
      |==> (tpidrOwn .discarded tp ∗ ErrnoOwn) := by
  refine Entails.trans (sepConj_mono_left _ (tpidrOwn_persist .full tp)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  apply bupd_mono
  have hdup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp := by
    sep_cancel
  refine Entails.trans (sepConj_mono_left _ hdup) ?_
  rw [sepConj_assoc]
  apply sepConj_mono_right
  unfold ErrnoOwn
  refine Entails.trans ?_
    (sepExists_intro
      (fun t => ∃ₛ ev, tpidrOwn .discarded t ∗ ptsToU32 (t - 0xa4#64) .full ev)
      tp)
  exact sepExists_intro
    (fun ev => tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full ev)
    errnoVal

private theorem mk_with_x0 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
    x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64)
    (pstate : PState) (fpsr : BitVec 32) (simd : SimdRegs) (v : BitVec 64) :
    ({ MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
        x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd
       with x0 := v } : MachineRegs) =
    MachineRegs.mk v x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16
      x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp pstate fpsr simd := rfl

/-- General `init_tpAtom` contract parameterized over any persistent code/callee context `ctx`. -/
theorem init_tp_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tpAtom pl)
    (hset_tp : AbiCallOk onExit
      (pl.callTarget init_tpAtom.id 0x18 (.sym "__set_thread_area" false))
      ctx (setThreadAreaSpec oldTp)) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id) ctx
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [initTpSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tdBs.length = Pure.pthreadPrefixBytes ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨htd_bound, htd_len, hlibc_len, hsys_len⟩
  have _ := htd_bound
  have _ := htd_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hsys_len' : sysinfoBs.length = 8 := hsys_len
  sep_apply split_td_for_init_tp
  sym_stack_alloc 32
  sym_steps
  sym_call hset_tp
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0
  rw [hx0]
  sym_steps
  apply step_atom_svc_set_tid_address_noReloc (atom := init_tpAtom) (pl := pl) (off := 0x48) hcode
  · rfl
  · have hpc : (pl.atomAddr init_tpAtom.id + BitVec.ofNat 64 0x48) + 4#64 =
        pl.atomAddr init_tpAtom.id + 76#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [hpc, mk_with_x0]
    sym_steps
    sym_stack_free
    have h1_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
    rw [h1_eq]
    sep_apply freeze_tpidr_and_errnoOwn
    sym_ret

/-- Concrete `init_tpAtom` contract against `set_thread_areaAtom`. -/
theorem init_tp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.atomAddr init_tpAtom.id)
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  apply init_tp_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
    oldTp tdBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_set]
    exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) (set_thread_area_sym_ok oldTp hsym_set)

@[fn_spec "__init_tp"]
theorem init_tp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp : BitVec 64) (tdBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_set : pl.veneerAt init_tpAtom.id 0x18 = none) :
    AbiCallOk onExit (pl.symAddr "__init_tp")
      (CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl)
      (initTpSpec pl oldTp tdBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact init_tp_atom_ok onExit pl oldTp tdBs libcBs sysinfoDq sysinfoBs hsym_set hven_set

end VerifiedLibraries.MuslRust
end
