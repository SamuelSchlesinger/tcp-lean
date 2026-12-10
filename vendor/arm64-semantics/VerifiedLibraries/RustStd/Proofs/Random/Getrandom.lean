/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.MuslRust.Proofs.Contracts
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Linux `getrandom` & `hashmap_random_keys` (`VerifiedLibraries.RustStd.Proofs.Random.Getrandom`)

Verifies the static-musl Linux `SYS_getrandom` fast path of:
1. `MuslRust.syscallAtom` (`syscall(SYS_getrandom, buf, len, flags)`) against
   `ProofLib`'s `step_sys_getrandom_in_ctx` and `MuslRust.syscall_ret_sym_fast_ok`.
2. `std::sys::random::linux::getrandom`
   (`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom`) when
   `GETRANDOM_AVAILABLE != 0` and weak libc `getrandom` is absent (`pl.undefWeak "getrandom" = true`),
   supporting both blocking (`w2 = 0`) and insecure/nonblocking (`w2 ≠ 0`) callers.
3. `std::sys::random::linux::hashmap_random_keys`
   (`rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom`,
   `@[fn_spec "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keys"]`),
   filling a 16-byte stack buffer via `linux::getrandom` and returning `(k0, k1)` in `(x0, x1)`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Atom Aliases & Pure Helpers -/

abbrev getrandomAtom : CodeAtom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandomAtom

abbrev hashmapKeysAtom : CodeAtom :=
  rNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keysAtom

abbrev getrandomAvailAtom : ObjDataAtom :=
  rNvNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE_0Atom

private theorem len_lt_syscallErrThreshold {n : Nat} (hle : n ≤ MAX_RW_COUNT) :
    BitVec.ofNat 64 n < VerifiedLibraries.MuslRust.syscallErrThreshold := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat]
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hthr : VerifiedLibraries.MuslRust.syscallErrThreshold.toNat = 0xfffffffffffff001 := rfl
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  rw [hthr, hp64, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem len_add_one_ne_zero {n : Nat} (hpos : 0 < n) (hle : n ≤ MAX_RW_COUNT) :
    BitVec.ofNat 64 n + 1#64 ≠ 0#64 := by
  intro h0
  have := congrArg BitVec.toNat h0
  have hmax : MAX_RW_COUNT = 0x7ffff000 := rfl
  have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl, hp64,
    Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
    Nat.mod_eq_of_lt (show n + 1 < 18446744073709551616 by omega)] at this
  omega

private theorem grnd_flags_valid_zero :
    (0#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (0#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

private theorem grnd_flags_valid_nonblock :
    (1#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (1#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

private theorem grnd_flags_valid_insecure :
    (4#32 : BitVec 32) &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
    (4#32 : BitVec 32) &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
  decide

/-! ## 1. `MuslRust.syscallAtom` for `SYS_getrandom` -/

/-- AAPCS64 contract for musl `syscall(SYS_getrandom, bufPtr, len, flags)` on a non-empty buffer
    (`0 < oldBytes.length ≤ MAX_RW_COUNT`). Non-deterministically fills `bufPtr` with
    `oldBytes.length` bytes and returns `x0 = oldBytes.length`. -/
@[expose] def muslSyscallGetrandomSpec (bufPtr : BitVec 64) (oldBytes : List (BitVec 8))
    (flags : BitVec 32) : AbiSpec where
  stackNeed := 128
  pre := fun rb =>
    ⌜rb.x0 = SYS_GETRANDOM ∧
      rb.x1 = bufPtr ∧
      rb.x2 = BitVec.ofNat 64 oldBytes.length ∧
      rb.x3.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT⌝ ∗
    ptsTo bufPtr .full oldBytes
  post := fun _ rb' =>
    ∃ₛ bytes : List (BitVec 8),
      ⌜bytes.length = oldBytes.length ∧ rb'.x0 = BitVec.ofNat 64 oldBytes.length⌝ ∗
      ptsTo bufPtr .full bytes

#derive_abi_frames muslSyscallGetrandomSpec

/-- Atom-level verification of `MuslRust.syscallAtom` for `SYS_getrandom`. -/
theorem musl_syscall_getrandom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none) :
    AbiCallOk onExit
      (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
      ctx
      (muslSyscallGetrandomSpec bufPtr oldBytes flags) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslSyscallGetrandomSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = SYS_GETRANDOM ∧ rb0.x1 = bufPtr ∧
      rb0.x2 = BitVec.ofNat 64 oldBytes.length ∧ rb0.x3.truncate 32 = flags ∧
      flags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
      flags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT)
    (by sep_frame)
  rintro ⟨hx0, hx1, hx2, hx3, hfm, hfe, hpos, hmax⟩
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_sys
  have hsvc_word : ctx ⊢
      ⌜(pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord) := by
    have h := Entails.trans hcode_sys
      (codeAtomLoaded_word_noReloc (atom := VerifiedLibraries.MuslRust.syscallAtom) (pl := pl)
        (off := 0x4c) (by decide) (by decide) (by decide) (by decide))
    have hw : word32OfBytesLE VerifiedLibraries.MuslRust.syscallAtom.bytes 0x4c = svc0InstrWord := by
      decide
    rwa [hw] at h
  sep_apply hsvc_word
  apply Reaches.assert_pure
    (φ := (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64).toNat % 4 = 0)
    (by sep_frame)
  intro hpc_align
  sym_stack_alloc 96
  stack_frame split (rb0.sp - 96#64) [16, 16, 8, 8, 16, 16, 8, 8]
  norm_regs
  conv => arg 3; rw [hx0, hx1, hx2]
  sym_steps to 0x4c
  sym_bind_regs rbSvc
  have hlen_toNat : (BitVec.ofNat 64 oldBytes.length).toNat = oldBytes.length := by
    rw [BitVec.toNat_ofNat]
    have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    rw [hp64, Nat.mod_eq_of_lt (by omega)]
  have hcode_svc_ctx :
      (ctx ∗ codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord)) ⊢
      codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord) := by sep_cancel
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_getrandom_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
        (leBytes32 svc0InstrWord))
      (pc := pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64)
      (rb := rbSvc) (oldBytes := oldBytes)
      hcode_svc_ctx hpc_align rfl
      (by dsimp [rbSvc]; rw [← BitVec.truncate_eq_setWidth, hx3]; exact hfm)
      (by dsimp [rbSvc]; rw [← BitVec.truncate_eq_setWidth, hx3]; exact hfe)
      (by dsimp [rbSvc]; rw [hlen_toNat]; exact hmax)
      (by dsimp [rbSvc]; rw [hlen_toNat])
      (by dsimp [rbSvc]; rw [hlen_toNat]; exact hpos)
      (fun bytes hbytes => ?_))
  have hpc50 : (pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x4c#64) + 4#64 =
      pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id + 0x50#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [hpc50]
  dsimp only [rbSvc] at hbytes ⊢
  rw [hlen_toNat] at hbytes
  have hlt_thr : BitVec.ofNat 64 oldBytes.length < VerifiedLibraries.MuslRust.syscallErrThreshold :=
    len_lt_syscallErrThreshold hmax
  have hret_ctx : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx
      VerifiedLibraries.MuslRust.syscallRetOkSpec :=
    AbiCallOk.mono_ctx hcode_ret (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok hsym_ret)
  norm_regs
  sym_call hret_ctx
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 oldBytes.length) (by sep_frame)
  intro hx0_ret
  sym_steps to 0x58
  stack_frame join (rb0.sp - 96#64)
  sym_stack_free
  sym_pack_post [bytes]

/-- Symbol-level `AbiCallOk` for musl `syscall` specialized to `SYS_getrandom`. -/
theorem musl_syscall_getrandom_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (flags : BitVec 32)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none) :
    AbiCallOk onExit (pl.symAddr "syscall") ctx
      (muslSyscallGetrandomSpec bufPtr oldBytes flags) := by
  rw [hsym_sys]
  exact musl_syscall_getrandom_atom_ok onExit pl ctx bufPtr oldBytes flags
    hcode_sys hsym_ret hcode_ret hven_ret

/-! ## 2. `std::sys::random::linux::getrandom` (Fast Linux `SYS_getrandom` Path) -/

/-- AAPCS64 contract for `std::sys::random::linux::getrandom(buf, len, insecure)` on the static-musl
    fast path (`GETRANDOM_AVAILABLE != 0`, weak libc `getrandom` undefined). Non-deterministically
    fills `bufPtr` with `oldBytes.length` bytes for both blocking (`w2 = 0`) and
    nonblocking/insecure (`w2 ≠ 0`) callers. -/
@[expose] def linuxGetrandomSpec (pl : LinkPlacement) (bufPtr : BitVec 64)
    (oldBytes : List (BitVec 8)) (gdq : Dfrac) (b0 b4 : BitVec 8) : AbiSpec where
  stackNeed := 672
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧
      rb.x1 = BitVec.ofNat 64 oldBytes.length ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧
      b0 ≠ 0#8⌝ ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
    ptsTo bufPtr .full oldBytes
  post := fun _ _ =>
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4] ∗
    ∃ₛ bytes : List (BitVec 8),
      ⌜bytes.length = oldBytes.length⌝ ∗
      ptsTo bufPtr .full bytes

#derive_abi_frames linuxGetrandomSpec

set_option maxHeartbeats 400000 in
/-- Atom-level verification of `std::sys::random::linux::getrandom` on the fast `SYS_getrandom`
    path (`GETRANDOM_AVAILABLE != 0`, static musl with undefined weak `"getrandom"`). -/
theorem linux_getrandom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (bufPtr : BitVec 64) (oldBytes : List (BitVec 8)) (gdq : Dfrac) (b0 b4 : BitVec 8)
    (hcode_gr : ctx ⊢ CodeAtomLoaded getrandomAtom pl)
    (hgot_gr : ctx ⊢ GotSlotFrozen pl (.sym "getrandom" true))
    (hsym_gr_null : pl.symAddr "getrandom" = 0#64)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_sys_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none)
    (hven_gr_110 : pl.veneerAt getrandomAtom.id 0x110 = none)
    (hven_gr_28c : pl.veneerAt getrandomAtom.id 0x28c = none) :
    AbiCallOk onExit
      (pl.atomAddr getrandomAtom.id)
      ctx
      (linuxGetrandomSpec pl bufPtr oldBytes gdq b0 b4) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [linuxGetrandomSpec]
  apply Reaches.assert_pure
    (φ := rb0.x0 = bufPtr ∧ rb0.x1 = BitVec.ofNat 64 oldBytes.length ∧
      0 < oldBytes.length ∧ oldBytes.length ≤ MAX_RW_COUNT ∧ b0 ≠ 0#8)
    (by sep_frame)
  rintro ⟨hx0, hx1, hpos, hmax, hb0_ne⟩
  have hlen_ne0 : BitVec.ofNat 64 oldBytes.length ≠ 0#64 := by
    intro h0
    have := congrArg BitVec.toNat h0
    have hmax_val : MAX_RW_COUNT = 0x7ffff000 := rfl
    have hp64 : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    simp only [BitVec.toNat_ofNat, show (0#64 : BitVec 64).toNat = 0 from rfl, hp64,
      Nat.mod_eq_of_lt (show oldBytes.length < 18446744073709551616 by omega)] at this
    omega
  apply Reaches.dupl_pers (C := ctx)
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_gr
  sep_apply hgot_gr
  sym_stack_alloc 96
  stack_frame split (rb0.sp - 96#64) [16, 16, 16, 16, 16, 16]
  sym_stack_alloc 448
  norm_regs
  conv => arg 3; rw [hx0, hx1]
  sym_steps to 0x34
  sym_branch hcbz_avail
  · exfalso
    have h8 : b0 = 0#8 := by
      have h32 := beq_iff_eq.mp hcbz_avail
      have := congrArg (BitVec.truncate 8) h32
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using this
    exact hb0_ne h8
  · sym_branch hcbz_len
    · exfalso
      exact hlen_ne0 (beq_iff_eq.mp hcbz_len)
    · sym_branch hcbz_insec
      · -- Blocking path (`w2 = 0`, `+0x1ac .. +0x2ac -> +0x470`)
        sym_steps to 0x1b4
        conv => arg 3; rw [hsym_gr_null]
        sym_branch hcbz_got
        -- `GOT["getrandom"] = 0` -> `+0x278`: `syscall(278, bufPtr, len, 0)`
        sym_steps to 0x28c
        have ⟨hfm0, hfe0⟩ := grnd_flags_valid_zero
        sym_call (musl_syscall_getrandom_sym_ok onExit pl ctx bufPtr oldBytes 0#32
          hsym_sys hcode_sys hsym_ret hcode_ret hven_sys_ret)
        conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        apply Reaches.exists_left
        intro bytes
        apply Reaches.assert_pure
          (φ := bytes.length = oldBytes.length ∧ rb_ret.x0 = BitVec.ofNat 64 oldBytes.length)
          (by sep_frame)
        rintro ⟨hbytes_len, hx0_ret⟩
        conv => arg 3; rw [hx0_ret]
        sym_steps to 0x294
        sym_branch hcmn
        · exfalso
          exact len_add_one_ne_zero hpos hmax (beq_iff_eq.mp hcmn)
        · sym_steps to 0x29c
          sym_branch hlo
          · exfalso; simp at hlo
          · sym_steps to 0x2a8
            sym_branch hne
            sym_steps to 0x48c
            sym_stack_free
            stack_frame join (rb0.sp - 96#64)
            sym_stack_free
            sym_pack_post [bytes]
      · -- Insecure/nonblocking path (`w2 ≠ 0`, `+0x40 .. +0x50 -> +0xf0 .. +0x130 -> +0x470`)
        sym_steps to 0x50
        conv => arg 3; rw [hsym_gr_null]
        sym_branch hcbz_got
        -- `GOT["getrandom"] = 0` -> `+0xf0`: `syscall(278, bufPtr, len, flags)`
        sym_steps to 0x110
        let grFlags : BitVec 32 := if b4 = 0#8 then 1#32 else 4#32
        have ⟨hgr_fm, hgr_fe⟩ :
            grFlags &&& ~~~GRND_KNOWN_MASK = 0#32 ∧
            grFlags &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE) := by
          dsimp [grFlags]
          by_cases hb4 : b4 = 0#8
          · simp [hb4, grnd_flags_valid_nonblock]
          · simp [hb4, grnd_flags_valid_insecure]
        have hcsinc_eq :
            (if (BitVec.zeroExtend 32 b4 != BitVec.truncate 32 0#64) = true then
              BitVec.zeroExtend 64 (BitVec.truncate 32 4#64)
            else
              BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64) =
            BitVec.zeroExtend 64 grFlags := by
          dsimp [grFlags]
          by_cases hb4 : b4 = 0#8
          · subst hb4; decide
          · have hne32 : BitVec.setWidth 32 b4 ≠ 0#32 := by
              intro h0
              have h8 := congrArg (BitVec.setWidth 8) h0
              exact hb4 (by simpa using h8)
            simp [hb4, hne32]
        have htrunc_gr : BitVec.truncate 32 (BitVec.zeroExtend 64 grFlags) = grFlags := by
          dsimp [grFlags]
          by_cases hb4 : b4 = 0#8 <;> simp [hb4]
        conv => arg 3; rw [hcsinc_eq]
        sym_call (musl_syscall_getrandom_sym_ok onExit pl ctx bufPtr oldBytes grFlags
          hsym_sys hcode_sys hsym_ret hcode_ret hven_sys_ret)
        conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        apply Reaches.exists_left
        intro bytes
        apply Reaches.assert_pure
          (φ := bytes.length = oldBytes.length ∧ rb_ret.x0 = BitVec.ofNat 64 oldBytes.length)
          (by sep_frame)
        rintro ⟨hbytes_len, hx0_ret⟩
        conv => arg 3; rw [hx0_ret]
        sym_steps to 0x118
        sym_branch hcmn
        · exfalso
          exact len_add_one_ne_zero hpos hmax (beq_iff_eq.mp hcmn)
        · sym_steps to 0x120
          sym_branch hlo
          · exfalso; simp at hlo
          · sym_steps to 0x12c
            sym_branch hne
            sym_steps to 0x48c
            sym_stack_free
            stack_frame join (rb0.sp - 96#64)
            sym_stack_free
            sym_pack_post [bytes]

#derive_fn_specs sym "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux9getrandom"
  from linux_getrandom_atom_ok as linux_getrandom_sym_ok

/-! ## 3. `std::sys::random::linux::hashmap_random_keys` -/

/-- AAPCS64 contract for `std::sys::random::linux::hashmap_random_keys() -> (u64, u64)`.
    Fills 16 stack bytes via `linux::getrandom` and returns two arbitrary 64-bit keys in
    `(x0, x1)` while preserving `GETRANDOM_AVAILABLE`. -/
@[expose] def hashmapRandomKeysSpec (pl : LinkPlacement) (gdq : Dfrac)
    (b0 b4 : BitVec 8) : AbiSpec where
  stackNeed := 704
  pre := fun _ =>
    ⌜b0 ≠ 0#8⌝ ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]
  post := fun _ _ =>
    ptsTo (pl.atomAddr getrandomAvailAtom.id) gdq [b0] ∗
    ptsTo (pl.atomAddr getrandomAvailAtom.id + 4#64) gdq [b4]

#derive_abi_frames hashmapRandomKeysSpec

/-- Atom-level verification of `std::sys::random::linux::hashmap_random_keys`. -/
theorem hashmap_random_keys_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (gdq : Dfrac) (b0 b4 : BitVec 8)
    (hcode_hk : ctx ⊢ CodeAtomLoaded hashmapKeysAtom pl)
    (hcode_gr : ctx ⊢ CodeAtomLoaded getrandomAtom pl)
    (hgot_gr : ctx ⊢ GotSlotFrozen pl (.sym "getrandom" true))
    (hsym_gr_null : pl.symAddr "getrandom" = 0#64)
    (hsym_sys : pl.symAddr "syscall" = pl.atomAddr VerifiedLibraries.MuslRust.syscallAtom.id)
    (hcode_sys : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscallAtom pl)
    (hsym_ret : pl.symAddr "__syscall_ret" =
      pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hcode_ret : ctx ⊢ CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    (hven_hk_gr : pl.veneerAt hashmapKeysAtom.id 0x1c = none)
    (hven_sys_ret : pl.veneerAt VerifiedLibraries.MuslRust.syscallAtom.id 0x50 = none)
    (hven_gr_110 : pl.veneerAt getrandomAtom.id 0x110 = none)
    (hven_gr_28c : pl.veneerAt getrandomAtom.id 0x28c = none) :
    AbiCallOk onExit
      (pl.atomAddr hashmapKeysAtom.id)
      ctx
      (hashmapRandomKeysSpec pl gdq b0 b4) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [hashmapRandomKeysSpec]
  apply Reaches.assert_pure (φ := b0 ≠ 0#8) (by sep_frame)
  intro hb0_ne
  apply Reaches.dupl_pers (C := ctx)
  sep_apply hcode_hk
  sym_stack_alloc 32
  stack_frame split (rb0.sp - 32#64) [16, 16]
  norm_regs
  sym_steps to 0x1c
  sym_call (linux_getrandom_atom_ok onExit pl ctx (rb0.sp - 32#64)
    (leBytes64 0#64 ++ leBytes64 0#64) gdq b0 b4
    hcode_gr hgot_gr hsym_gr_null hsym_sys hcode_sys hsym_ret hcode_ret
    hven_sys_ret hven_gr_110 hven_gr_28c)
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Reaches.exists_left
  intro bytes
  apply Reaches.assert_pure (φ := bytes.length = (leBytes64 0#64 ++ leBytes64 0#64).length)
    (by sep_frame)
  intro hlen_raw
  have hlen : bytes.length = 16 := by simpa [leBytes64] using hlen_raw
  have h16_eq : bytes =
      leBytes64 (word64OfBytesLE bytes 0) ++
      leBytes64 (word64OfBytesLE bytes 8) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero,
      List.take_of_length_le (l := bytes.drop 8) (by simp [hlen]),
      List.take_append_drop]
  have hpts16 : ptsTo (rb0.sp - 32#64) .full bytes =
      ptsTo (rb0.sp - 32#64) .full
        (leBytes64 (word64OfBytesLE bytes 0) ++
         leBytes64 (word64OfBytesLE bytes 8)) := by
    rw [← h16_eq]
  sep_rw [hpts16]
  sym_steps to 0x2c
  stack_frame join (rb0.sp - 32#64)
  sym_stack_free
  sym_pack_post

#derive_fn_specs sym "_RNvNtNtNtCsiKaSbYLw9fL_3std3sys6random5linux19hashmap_random_keys"
  from hashmap_random_keys_atom_ok as hashmap_random_keys_sym_ok

end VerifiedLibraries.RustStd

end
