/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflow
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit

/-!
# Buffered `StdinLock` Operations (`VerifiedLibraries.RustStd.Proofs.Io.StdinBuf`)

Verifies the buffered standard-input lock and `BufRead` entry points over
`m : MallocngIface onExit pl`:
1. Shared byte-slice and stack-alignment lemmas (`stdio_*`).
2. Locked and unlocked `stdin::INSTANCE` predicates (`StdinLockedHdr`, `StdinLockedEmptyAt`,
   `StdinInstanceUnlocked`, and `stdinInstanceReady_entails_unlocked`).
3. `Stdin::lock` (`stdinLockSpec`, `stdin_lock_atom_ok`, `stdin_lock_sym_ok`).
4. `<StdinLock as BufRead>::fill_buf` (`stdinFillBufSpec`, `stdin_fill_buf_atom_ok`,
   `stdin_fill_buf_sym_ok`).
5. `<StdinLock as BufRead>::consume` (`stdinConsumeFullSpec`, `stdin_consume_full_atom_ok`,
   `stdin_consume_full_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust

attribute [local simp]
  aarch64Cas4AcqSpec_frameX16 aarch64Cas4AcqSpec_frameX30
  muslStdinReadSpec_frameX16 muslStdinReadSpec_frameX30

abbrev stdinLockSym : String :=
  "_RNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lock"

abbrev stdinLockAtom : CodeAtom :=
  rNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lockAtom

abbrev stdinFillBufSym : String :=
  "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_buf"

abbrev stdinFillBufAtom : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_bufAtom

abbrev stdinConsumeSym : String :=
  "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consume"

abbrev stdinConsumeAtom : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom

/-! ## 1. Shared Byte-Slice & Stack-Alignment Helpers -/

theorem stdio_readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

theorem stdio_readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

theorem stdio_sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega

theorem stdio_uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

theorem stdio_split_u64_pair_zero (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    have : (leBytes64 v1).length = 8 := rfl; have : (leBytes64 v2).length = 8 := rfl; omega
  rw [ptsTo_append hbnd, show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl]; rfl

/-! ## 2. Locked & Unlocked `stdin::INSTANCE` Spatial Predicates -/

/-- Locked `stdin::INSTANCE` header at `stdinInstanceAddr pl` (`mutex = 1#32`, `Once = COMPLETE`)
    with buffer pointer `bufPtr` (`8192` B `m.Block`) and indices `pos ≤ filled ≤ 8192`. -/
@[expose] def StdinLockedHdr {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (pos filled : Nat) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
    bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
    pos ≤ filled ∧ filled ≤ 8192⌝ ∗
  ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
  ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
  ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
  ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 pos) ∗
  ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 filled) ∗
  ptsToU8 (base + 40#64) .full 0#8 ∗ ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
  m.Block bufPtr 8192 ∗
  ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
  ptsTo (base + 52#64) .full (List.replicate 4 0#8)

/-- Locked `stdin::INSTANCE` whose `BufReader` window is empty (`pos = filled ≤ 8192`), with full
    8192-byte uninitialized buffer ownership ready for `read`. -/
@[expose] def StdinLockedEmptyAt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) : SepProp :=
  ∃ₛ n : Nat, StdinLockedHdr pl m bufPtr n n ∗ ptsToUninit bufPtr 8192

/-- Unlocked `stdin::INSTANCE` after `StdinLock` drop, generalizing `StdinInstanceReady` to allow
    any `pos ≤ filled ≤ 8192` left behind after buffered reading. -/
@[expose] def StdinInstanceUnlocked {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  let base := stdinInstanceAddr pl
  ∃ₛ (bufPtr : BitVec 64) (pos filled : Nat),
    ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
      pos ≤ filled ∧ filled ≤ 8192⌝ ∗
    ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
    ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
    ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 pos) ∗
    ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 filled) ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗ ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr 8192 ∗ m.Block bufPtr 8192 ∗
    ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
    ptsTo (base + 52#64) .full (List.replicate 4 0#8)

theorem stdinInstanceReady_entails_unlocked {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) :
    StdinInstanceReady pl m ⊢ StdinInstanceUnlocked pl m := by
  unfold StdinInstanceReady StdinPayloadReady StdinInstanceUnlocked
  dsimp only [Pure.STDIN_BUF_CAP]
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun bufPtr => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  have hfront : ∀ {A B C : SepProp} {φ : Prop},
      ((⌜φ⌝ ∗ A) ∗ B ∗ C) = (⌜φ⌝ ∗ A ∗ B ∗ C) := fun {_ _ _ _} => by simp only [sepConj_assoc]
  rw [hfront]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ ?_
  sep_cancel

theorem stdin_field_aligns {base : BitVec 64}
    (hal : base.toNat % 8 = 0) (hbnd : base.toNat + 56 ≤ 2 ^ 48) :
    base.toNat % 4 = 0 ∧
    (base + 8#64).toNat % 8 = 0 ∧
    (base + 16#64).toNat % 8 = 0 ∧
    (base + 24#64).toNat % 8 = 0 ∧
    (base + 32#64).toNat % 8 = 0 ∧
    (base + 24#64).toNat + 16 ≤ 2 ^ 64 := by
  have h48 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 48) :
      (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 8 rfl (by decide), ha 16 rfl (by decide), ha 24 rfl (by decide), ha 32 rfl (by decide)]
  omega

/-! ## 3. `Stdin::lock`, `StdinLock::fill_buf`, & `StdinLock::consume` -/

/-- Contract for `Stdin::lock` (`stdinLockAtom`) from `StdinInstanceReady pl m`. -/
@[expose] def stdinLockSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdinPtr : BitVec 64)
    (dqPtr dqLse dqPanic : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = stdinPtr ∧ stdinPtr.toNat % 8 = 0⌝ ∗ ptsToU64 stdinPtr dqPtr (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗ StdinInstanceReady pl m
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl ∧ rb'.x1.truncate 32 = 0#32⌝ ∗
    ptsToU64 stdinPtr dqPtr (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    ∃ₛ bufPtr : BitVec 64, StdinLockedEmptyAt pl m bufPtr

#derive_abi_frames stdinLockSpec

theorem stdin_lock_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (stdinPtr : BitVec 64)
    (dqPtr dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded stdinLockAtom pl)
    (hven_cas : pl.veneerAt stdinLockAtom.id 0x1c = none)
    (hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (_hpanic_al : (pl.symAddr globalPanicCountSym).toNat % 8 = 0)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)) :
    AbiCallOk onExit (pl.atomAddr stdinLockAtom.id) ctx
      (stdinLockSpec pl m stdinPtr dqPtr dqLse dqPanic lseFlag) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [stdinLockSpec]
  conv =>
    arg 3
    dsimp only [StdinInstanceReady, StdinPayloadReady]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun bufPtr => ?_
  apply Reaches.assert_pure (φ := rb.x0 = stdinPtr ∧ stdinPtr.toNat % 8 = 0) (by sep_frame)
  rintro ⟨hx0, hptr_al⟩
  apply Reaches.assert_pure
    (φ := stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
      bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩
  apply Reaches.assert_pure (φ := 32 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp32 := stdio_sp_sub_aligned 32 (by decide) hsp hsp_cap (by decide)
  have ⟨hbase_al4, _, _, _, _, _⟩ := stdin_field_aligns hbase_al hbase_bnd
  subst hx0; sym_stack_alloc 32; sym_steps; sym_call hcas4
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame; exact ‹_ ∧ _›.1); intro hx0_cas
  sym_steps 1; sym_branch hbne_cas
  · exfalso; rw [hx0_cas] at hbne_cas; cases hbne_cas
  · sym_steps; sym_stack_free; sym_ret
    refine Entails.trans ?_ (bupd_intro _)
    dsimp only [Pure.STDIN_BUF_CAP] at hbuf_va hbuf_64
    sep_cancel
    refine Entails.trans ?_ (sepExists_intro _ bufPtr)
    dsimp only [StdinLockedEmptyAt, StdinLockedHdr]
    refine Entails.trans ?_ (sepExists_intro _ 0)
    sep_cancel
    exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, by omega, by omega⟩

#derive_fn_specs sym "_RNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lock"
  from stdin_lock_atom_ok as stdin_lock_sym_ok

/-- Contract for `<StdinLock as BufRead>::fill_buf` when the buffered window is empty (`pos = filled`). -/
@[expose] def stdinFillBufSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (lockPtr sretPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x8 = sretPtr ∧
      lockPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    ptsToUninit sretPtr 16 ∗
    StdinLockedEmptyAt pl m bufPtr ∗
    stdinStream rem
  post := fun _ _ =>
    let chunk := rem.take 8192
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    ptsToU64 sretPtr .full bufPtr ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 chunk.length) ∗
    StdinLockedHdr pl m bufPtr 0 chunk.length ∗
    ptsTo bufPtr .full chunk ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length) ∗
    stdinStream (rem.drop 8192)

#derive_abi_frames stdinFillBufSpec

theorem stdin_fill_buf_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (lockPtr sretPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (rem : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdinFillBufAtom pl)
    (hven_read : pl.veneerAt stdinFillBufAtom.id 0x50 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem)) :
    AbiCallOk onExit (pl.atomAddr stdinFillBufAtom.id) ctx
      (stdinFillBufSpec pl m lockPtr sretPtr bufPtr dqLock rem) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [stdinFillBufSpec]
  conv =>
    arg 3
    dsimp only [StdinLockedEmptyAt, StdinLockedHdr]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun n => ?_
  apply Reaches.assert_pure
    (φ := rb.x0 = lockPtr ∧ rb.x8 = sretPtr ∧
      lockPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hx0, hx8, hlock_al, hsret_al, hsret_bnd⟩
  apply Reaches.assert_pure
    (φ := stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
      n ≤ 8192)
    (by
      sep_frame
      rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩
      exact ⟨h1, h2, by omega, h4, h5, h6, by omega, h9⟩)
  rintro ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, hn_le⟩
  apply Reaches.assert_pure (φ := 96 ≤ rb.sp.toNat)
    (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  have hsp64 := stdio_sp_sub_aligned 64 (by decide) hsp (by omega) (by decide)
  have ⟨_, h8_al, h16_al, h24_al, h32_al, h24_16⟩ := stdin_field_aligns hbase_al hbase_bnd
  subst hx0 hx8
  sym_stack_alloc 64
  sym_steps
  sym_branch hblo_buf
  · exfalso; simp at hblo_buf
  · sym_steps
    have hthr8192 : (8192#64 : BitVec 64) < syscallErrThreshold := by decide
    sym_call hread
    simp only [decide_true, ↓reduceIte]
    let chunk := rem.take 8192
    have hchunk_le : chunk.length ≤ 8192 := by
      dsimp only [chunk]; rw [List.length_take]; omega
    apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 chunk.length) (by sep_frame)
    intro hx0_rd
    sym_steps 1
    sym_branch hcmn_err
    · sym_steps
      sym_stack_free
      rw [stdio_split_u64_pair_zero rb.x8 _ _]
      simp only [stdio_readSlice16_word0, stdio_readSlice16_word8]
      sym_ret
      refine Entails.trans ?_ (bupd_intro _)
      dsimp only [StdinLockedHdr]
      have h0_8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#8 := rfl
      rw [hx0_rd, h0_8]
      sep_cancel
      exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, by omega, hchunk_le⟩
    · exfalso
      rw [hx0_rd] at hcmn_err
      simp only [bne_eq_false_iff_eq] at hcmn_err
      have hc1 : (BitVec.ofNat 64 chunk.length).toNat = chunk.length := by
        rw [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by change chunk.length < 18446744073709551616; omega)
      have hv := congrArg BitVec.toNat hcmn_err
      rw [BitVec.toNat_add, hc1, show (1#64 : BitVec 64).toNat = 1 from rfl,
        show (0#64 : BitVec 64).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by change chunk.length + 1 < 18446744073709551616; omega)] at hv
      omega

#derive_fn_specs sym "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_buf"
  from stdin_fill_buf_atom_ok as stdin_fill_buf_sym_ok

/-- Contract for `<StdinLock as BufRead>::consume(chunk.length)` consuming the entire filled chunk. -/
@[expose] def stdinConsumeFullSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (lockPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (chunk : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = BitVec.ofNat 64 chunk.length ∧ lockPtr.toNat % 8 = 0⌝ ∗
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    StdinLockedHdr pl m bufPtr 0 chunk.length ∗
    ptsTo bufPtr .full chunk ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)
  post := fun _ _ =>
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    StdinLockedEmptyAt pl m bufPtr

#derive_abi_frames stdinConsumeFullSpec

theorem stdin_consume_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (lockPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (chunk : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdinConsumeAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdinConsumeAtom.id) ctx
      (stdinConsumeFullSpec pl m lockPtr bufPtr dqLock chunk) := by
  apply AbiCallOk.of_exact_stack; intro rb _hsp
  dsimp only [stdinConsumeFullSpec, StdinLockedHdr]
  apply Reaches.assert_pure
    (φ := rb.x0 = lockPtr ∧ rb.x1 = BitVec.ofNat 64 chunk.length ∧ lockPtr.toNat % 8 = 0)
    (by sep_frame)
  rintro ⟨hx0, hx1, hlock_al⟩
  apply Reaches.assert_pure
    (φ := stdinInstanceAddr pl ≠ 0#64 ∧ (stdinInstanceAddr pl).toNat % 8 = 0 ∧
      (stdinInstanceAddr pl).toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
      chunk.length ≤ 8192)
    (by
      sep_frame
      rcases ‹_ ∧ _› with ⟨h1, h2, h3, h4, h5, h6, h7, _, h9⟩
      exact ⟨h1, h2, by omega, h4, h5, h6, by omega, h9⟩)
  rintro ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, hchunk_le⟩
  have ⟨_, _, _, h24_al, h32_al, h24_16⟩ := stdin_field_aligns hbase_al hbase_bnd
  subst hx0
  refine stdio_uninit_of_ptsTo_left (addr := bufPtr) (bs := chunk) (n := chunk.length)
    (by sep_frame; exact Entails.rfl) rfl ?_
  have huninit_merge :
      (ptsToUninit bufPtr chunk.length ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)) =
      ptsToUninit bufPtr 8192 := by
    have heq : 8192 = chunk.length + (8192 - chunk.length) := by omega
    conv => rhs; rw [heq]
    exact (ptsToUninit_add (by omega)).symm
  sym_steps
  sym_ret
  refine Entails.trans ?_ (bupd_intro _)
  have hcsel :
      (if decide (BitVec.ofNat 64 chunk.length < rb.x1) = true then BitVec.ofNat 64 chunk.length
       else rb.x1) = BitVec.ofNat 64 chunk.length := by
    rw [hx1]; simp
  rw [hcsel]
  sep_cancel
  dsimp only [StdinLockedEmptyAt, StdinLockedHdr]
  refine Entails.trans ?_ (sepExists_intro _ chunk.length)
  rw [← huninit_merge]
  sep_cancel
  exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, by omega, hchunk_le⟩

#derive_fn_specs sym "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consume"
  from stdin_consume_full_atom_ok as stdin_consume_full_sym_ok

end VerifiedLibraries.RustStd

end
