/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionBase
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# `__libc_sigaction` Core Block & Epilogue Proofs (`VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionLibc`)

Proves the `k_sigaction` preparation path (`libc_sigaction_prepare_ksa`) and both return epilogues
(`libc_sigaction_epilogue_null`, `libc_sigaction_epilogue_old_uninit`) of `libc_sigactionAtom`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Reaches
open AtomSep.ObjLink

/-! ## 1. Pure & Slice Helpers for `struct sigaction` / `struct k_sigaction` -/

private theorem word64_readSlice_0 {bs : List (BitVec 8)} (hlen : bs.length = 152) :
    word64OfBytesLE (AtomSep.Pure.readSlice bs 0 8) 0 = word64OfBytesLE bs 0 := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rfl

private theorem length_drop8_take8 {bs : List (BitVec 8)} (hlen : bs.length = 152) :
    ((bs.drop 8).take 8).length = 8 := by
  simp [hlen]

private theorem ptsTo_split_actBs_8_8 (addr : BitVec 64) (dq : Dfrac) (actBs : List (BitVec 8))
    (hlen : actBs.length = 152) :
    ptsTo addr dq actBs =
      (ptsTo addr dq (actBs.take 8) ∗
       ptsTo (addr + 8#64) dq ((actBs.drop 8).take 8) ∗
       ptsTo (addr + 16#64) dq (actBs.drop 16)) := by
  have heq : actBs = actBs.take 8 ++ ((actBs.drop 8).take 8 ++ actBs.drop 16) := by
    have h1 : actBs = actBs.take 8 ++ actBs.drop 8 := (List.take_append_drop 8 actBs).symm
    have h2 : actBs.drop 8 = (actBs.drop 8).take 8 ++ (actBs.drop 8).drop 8 :=
      (List.take_append_drop 8 (actBs.drop 8)).symm
    have h3 : (actBs.drop 8).drop 8 = actBs.drop 16 := by rw [List.drop_drop]
    conv => lhs; rw [h1, h2, h3]
  have ht8 : (actBs.take 8).length = 8 := by simp [hlen]
  have hm8 : ((actBs.drop 8).take 8).length = 8 := by simp [hlen]
  have hd16 : (actBs.drop 16).length = 136 := by simp [hlen]
  have hb1 : (actBs.take 8).length + ((actBs.drop 8).take 8 ++ actBs.drop 16).length ≤ 2 ^ 64 := by
    simp only [List.length_append, ht8, hm8, hd16]; omega
  have hb2 : ((actBs.drop 8).take 8).length + (actBs.drop 16).length ≤ 2 ^ 64 := by
    simp only [hm8, hd16]; omega
  conv => lhs; rw [heq, ptsTo_append hb1, ht8, ptsTo_append hb2, hm8]
  have ha8 : addr + BitVec.ofNat 64 8 = addr + 8#64 := rfl
  have ha16 : addr + 8#64 + BitVec.ofNat 64 8 = addr + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha8, ha16]

private theorem toKernel_maskSlice {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs)
    (flags64 restorer : BitVec 64) :
    ValidRtSigactionSet signum
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8) := by
  obtain ⟨hlen, hsig, hdisp⟩ := h
  have hlen_mask : ((actBs.drop 8).take 8).length = 8 := length_drop8_take8 hlen
  have hlen32 :
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8).length = 32 := by
    simp only [List.length_append, hlen_mask]
    rfl
  refine ⟨hlen32, hsig.sle_zero_false, hsig.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1, ?_⟩
  have hw0 : word64OfBytesLE
      (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 flags64 ++
        leBytes64 restorer ++ (actBs.drop 8).take 8) 0 =
      word64OfBytesLE actBs 0 := by
    simp only [List.append_assoc, word64OfBytesLE_append_leBytes64_zero]
  rw [hw0]
  exact hdisp

private theorem custom_sig_of_not_le_one {signum : BitVec 32} {actBs : List (BitVec 8)}
    (h : ValidMuslSigactionSet signum actBs)
    (hgt : ¬ (word64OfBytesLE actBs 0 ≤ 1#64)) :
    signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS := by
  rcases h.2.2 with hdfl | hign | hsegv | hbus
  · exfalso; apply hgt; rw [hdfl]; decide
  · exfalso; apply hgt; rw [hign]; decide
  · exact Or.inl hsegv
  · exact Or.inr hbus

/-! ## 2. `k_sigaction` Assembly (`+0x100 .. +0x13c`) -/

private def extractPreRegs {r1 r2 : MachineRegs} (_ : CalleeSavedPreserved r1 r2) : MachineRegs := r1

def KeepX22To28 (a b : MachineRegs) : Prop :=
  (b.x22 = a.x22 ∧ b.x23 = a.x23 ∧ b.x24 = a.x24 ∧ b.x25 = a.x25 ∧
   b.x26 = a.x26 ∧ b.x27 = a.x27 ∧ b.x28 = a.x28) ∧
  (b.simd.v8.truncate 64  = a.simd.v8.truncate 64 ∧
   b.simd.v9.truncate 64  = a.simd.v9.truncate 64 ∧
   b.simd.v10.truncate 64 = a.simd.v10.truncate 64 ∧
   b.simd.v11.truncate 64 = a.simd.v11.truncate 64 ∧
   b.simd.v12.truncate 64 = a.simd.v12.truncate 64 ∧
   b.simd.v13.truncate 64 = a.simd.v13.truncate 64 ∧
   b.simd.v14.truncate 64 = a.simd.v14.truncate 64 ∧
   b.simd.v15.truncate 64 = a.simd.v15.truncate 64)

theorem KeepX22To28.refl (r : MachineRegs) : KeepX22To28 r r :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

theorem KeepX22To28.of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) :
    KeepX22To28 a b :=
  ⟨⟨h.x22_eq, h.x23_eq, h.x24_eq, h.x25_eq, h.x26_eq, h.x27_eq, h.x28_eq⟩,
   ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩⟩

theorem KeepX22To28.trans {a b c : MachineRegs}
    (h1 : KeepX22To28 a b) (h2 : KeepX22To28 b c) : KeepX22To28 a c :=
  ⟨⟨h2.1.1.trans h1.1.1, h2.1.2.1.trans h1.1.2.1, h2.1.2.2.1.trans h1.1.2.2.1,
    h2.1.2.2.2.1.trans h1.1.2.2.2.1, h2.1.2.2.2.2.1.trans h1.1.2.2.2.2.1,
    h2.1.2.2.2.2.2.1.trans h1.1.2.2.2.2.2.1, h2.1.2.2.2.2.2.2.trans h1.1.2.2.2.2.2.2⟩,
   ⟨h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1,
    h2.2.2.2.2.1.trans h1.2.2.2.2.1, h2.2.2.2.2.2.1.trans h1.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1.trans h1.2.2.2.2.2.2.2.1,
    h2.2.2.2.2.2.2.2.2.trans h1.2.2.2.2.2.2.2.2⟩⟩

theorem KeepX22To28.to_cs_base {rb rb1 : MachineRegs} (hk : KeepX22To28 rb rb1) :
    CalleeSavedPreserved
      { rb with x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21, x29 := rb1.x29, sp := rb1.sp } rb1 :=
  ⟨rfl, rfl, rfl, hk.1.1, hk.1.2.1, hk.1.2.2.1, hk.1.2.2.2.1,
   hk.1.2.2.2.2.1, hk.1.2.2.2.2.2.1, hk.1.2.2.2.2.2.2, rfl, rfl,
   hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1,
   hk.2.2.2.2.2.1, hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2⟩

theorem truncate32_sxtw_expand (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
      ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)).truncate 32 = x.truncate 32 := by
  have hm : ∀ (i : Nat) (hi : i < 32), (4294967295#32)[i] = true := by decide
  ext i hi
  simp [hm i hi]

private theorem libc_sigaction_build_ksa {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqAct : Dfrac} {actBs : List (BitVec 8)} {signum : BitVec 32}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hsp_aligned : rb.sp.toNat % 16 = 0)
    (hdst72_nowrap : (rb.sp + 72#64).toNat + 8 ≤ 2 ^ 64)
    (hact_nowrap : rb.x4.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet signum actBs)
    (hx6 : rb.x6 = word64OfBytesLE actBs 0)
    (hcont : ∀ (ksaBs : List (BitVec 8)) (rb1 : MachineRegs),
      ValidRtSigactionSet signum ksaBs →
      rb1.x1 = rb.sp + 48#64 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.sp = rb.sp →
      KeepX22To28 rb rb1 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 320#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn rb1 ∗
          StackBelow rb.sp 32 ∗
          ptsTo (rb.sp + 48#64) .full ksaBs ∗
          ptsTo rb.x4 dqAct actBs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 256#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 32 ∗
        ptsToUninit (rb.sp + 48#64) 32 ∗
        ptsTo rb.x4 dqAct actBs ∗ R)
      post := by
  have hlen152 : actBs.length = 152 := hvalid.1
  have hsrc8_nowrap : (rb.x4 + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    have h4lt : rb.x4.toNat < 2 ^ 64 := rb.x4.isLt
    rw [BitVec.toNat_add]
    change (rb.x4.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hlen_mask : ((actBs.drop 8).take 8).length = 8 := length_drop8_take8 hlen152
  have hsplit32 : ptsToUninit (rb.sp + 48#64) 32 =
      (ptsToUninit (rb.sp + 48#64) 24 ∗ ptsToUninit (rb.sp + 72#64) 8) := by
    rw [show (32 : Nat) = 24 + 8 from rfl, ptsToUninit_add (by decide)]
    have ha72 : rb.sp + 48#64 + BitVec.ofNat 64 24 = rb.sp + 72#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha72]
  rw [hsplit32, ptsTo_split_actBs_8_8 rb.x4 dqAct actBs hlen152]
  sym_steps 14
  sym_call (memcpy_uninit_sym_ok (onExit := onExit) (pl := pl)
    dqAct ((actBs.drop 8).take 8) hsym_memcpy)
  sym_steps 1
  let f64 := (extractPreRegs hcs).x3
  let r64 := (extractPreRegs hcs).x4
  have hgo : ∀ (rb1 : MachineRegs),
      rb1.x1 = rb.sp + 48#64 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.sp = rb.sp →
      KeepX22To28 rb rb1 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 320#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn rb1 ∗
          StackBelow rb.sp 32 ∗
          ptsTo (rb.sp + 72#64) .full ((actBs.drop 8).take 8) ∗
          ptsTo (rb.x4 + 8#64) dqAct ((actBs.drop 8).take 8) ∗
          ⌜rb_ret.x0 = rb.sp + 72#64⌝ ∗
          ptsTo (rb.sp + 48#64 + 16#64) .full (leBytes64 r64) ∗
          ptsTo (rb.sp + 48#64) .full (leBytes64 rb.x6 ++ leBytes64 f64) ∗
          ptsTo rb.x4 dqAct (actBs.take 8) ∗
          ptsTo (rb.x4 + 16#64) dqAct (actBs.drop 16) ∗ R)
        post := by
    intro rb1 hx1 hx20 hx21 hsp1 hk22
    refine Reaches.mono_pre ?_
      (hcont
        (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 f64 ++
          leBytes64 r64 ++ (actBs.drop 8).take 8)
        rb1 (toKernel_maskSlice hvalid f64 r64) hx1 hx20 hx21 hsp1 hk22)
    rw [ptsTo_split_actBs_8_8 rb.x4 dqAct actBs hlen152]
    have hmerge : ∀ (a b : BitVec 64),
        (ptsTo (rb.sp + 48#64) .full (leBytes64 rb.x6 ++ leBytes64 a) ∗
         ptsTo (rb.sp + 48#64 + 16#64) .full (leBytes64 b) ∗
         ptsTo (rb.sp + 72#64) .full ((actBs.drop 8).take 8)) ⊢
        ptsTo (rb.sp + 48#64) .full
          (leBytes64 (word64OfBytesLE actBs 0) ++ leBytes64 a ++
            leBytes64 b ++ (actBs.drop 8).take 8) := by
      intro a b
      rw [← hx6]
      have h16 : (leBytes64 rb.x6 ++ leBytes64 a).length = 16 := rfl
      have h24 : ((leBytes64 rb.x6 ++ leBytes64 a) ++ leBytes64 b).length = 24 := rfl
      have hb8 : (leBytes64 b).length = 8 := rfl
      have hb24 : ((leBytes64 rb.x6 ++ leBytes64 a) ++ leBytes64 b).length +
          ((actBs.drop 8).take 8).length ≤ 2 ^ 64 := by
        rw [h24, hlen_mask]; decide
      have hb16 : (leBytes64 rb.x6 ++ leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by
        rw [h16, hb8]; decide
      conv =>
        rhs
        rw [ptsTo_append hb24, h24, ptsTo_append hb16, h16]
      have ha72 : rb.sp + 48#64 + BitVec.ofNat 64 24 = rb.sp + 72#64 := by
        rw [BitVec.add_assoc]; rfl
      have ha16 : rb.sp + 48#64 + BitVec.ofNat 64 16 = rb.sp + 48#64 + 16#64 := rfl
      rw [ha72, ha16]
      sep_perm
    sep_frame
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (hmerge f64 r64)
    sep_perm
  exact hgo _ rfl rfl rfl rfl
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
     ⟨hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩⟩

/-! ## 3. Custom Handler Globals Path (`+0x24 .. +0x140`) -/

private theorem libc_sigaction_at_6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqAct : Dfrac} {actBs : List (BitVec 8)}
    {hs0 hs1 unmask eintr : BitVec 32}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_align : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bound : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_align : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_align : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hlen152 : actBs.length = 152)
    (hact_nowrap : rb.x4.toNat + 152 ≤ 2 ^ 64)
    (hcont : ∀ (rb1 : MachineRegs),
      rb1.x4 = rb.x4 →
      rb1.x6 = word64OfBytesLE actBs 0 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.sp = rb.sp →
      KeepX22To28 rb rb1 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 256#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn rb1 ∗
          MuslSigactionGlobals pl ∗
          ptsTo rb.x4 dqAct actBs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 108#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
        ptsTo rb.x4 dqAct actBs ∗ R)
      post := by
  have _ := hact_nowrap
  sym_steps 1
  sym_branch htbz
  · rw [← hsym_eintr]
    sym_steps 7
    rw [hsym_eintr, word64_readSlice_0 hlen152]
    norm_regs
    refine Reaches.mono_pre ?_
      (hcont { rb with x0 := (word32OfBytesLE (AtomSep.Pure.readSlice actBs 136 4) 0).zeroExtend 64,
                       x1 := 1#64, x6 := word64OfBytesLE actBs 0 }
        rfl rfl rfl rfl rfl (KeepX22To28.refl rb))
    have hpack :
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
         ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
         ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
         ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full 1#32) ⊢
        MuslSigactionGlobals pl := by
      dsimp only [MuslSigactionGlobals]
      refine Entails.trans ?_ (sepExists_intro _ hs0)
      refine Entails.trans ?_ (sepExists_intro _ hs1)
      refine Entails.trans ?_ (sepExists_intro _ unmask)
      refine Entails.trans ?_ (sepExists_intro _ 1#32)
      have hinv' : MuslSigactionGlobalsInv hs0 hs1 unmask 1#32 ∧
          (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
          (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
          (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 :=
        ⟨⟨hinv.1, Or.inr rfl⟩, hhs_align, hhs_bound, hun_align, hei_align⟩
      sep_cancel
    sep_frame
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ hpack
    change (ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full 1#32 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
      ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
      ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask) ⊢ _
    sep_perm
  · sym_steps 2
    rw [word64_readSlice_0 hlen152]
    norm_regs
    refine Reaches.mono_pre ?_
      (hcont { rb with x0 := (word32OfBytesLE (AtomSep.Pure.readSlice actBs 136 4) 0).zeroExtend 64,
                       x6 := word64OfBytesLE actBs 0 }
        rfl rfl rfl rfl rfl (KeepX22To28.refl rb))
    have hpack :
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
         ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
         ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
         ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr) ⊢
        MuslSigactionGlobals pl := by
      dsimp only [MuslSigactionGlobals]
      refine Entails.trans ?_ (sepExists_intro _ hs0)
      refine Entails.trans ?_ (sepExists_intro _ hs1)
      refine Entails.trans ?_ (sepExists_intro _ unmask)
      refine Entails.trans ?_ (sepExists_intro _ eintr)
      have hinv' : MuslSigactionGlobalsInv hs0 hs1 unmask eintr ∧
          (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 ∧
          (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 ∧
          (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 ∧
          (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 :=
        ⟨hinv, hhs_align, hhs_bound, hun_align, hei_align⟩
      sep_cancel
    sep_frame
    refine Entails.trans (sepConj_elim_right _ _) ?_
    exact hpack

private theorem libc_sigaction_set_globals_from_60 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {hs0 hs1 unmask eintr : BitVec 32}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hinv : MuslSigactionGlobalsInv hs0 hs1 unmask eintr)
    (hhs_align : (pl.atomAddr handler_setAtom.id).toNat % 8 = 0)
    (hhs_bound : (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64)
    (hun_align : (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0)
    (hei_align : (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0)
    (hsp_aligned : rb.sp.toNat % 16 = 0)
    (hsp80_ne : rb.sp + 80#64 ≠ 0#64)
    (hlen152 : actBs.length = 152)
    (hact_nowrap : rb.x4.toNat + 152 ≤ 2 ^ 64)
    (hcont : ∀ (rb1 : MachineRegs),
      rb1.x4 = rb.x4 →
      rb1.x6 = word64OfBytesLE actBs 0 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.sp = rb.sp →
      KeepX22To28 rb rb1 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 256#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn rb1 ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToUninit (rb.sp + 80#64) 32 ∗
          ptsTo rb.x4 dqAct actBs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 96#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb ∗
        sigMaskOwn 0#64 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
        ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
        ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
        ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToUninit (rb.sp + 80#64) 32 ∗
        ptsTo rb.x4 dqAct actBs ∗ R)
      post := by
  sym_steps 2
  sym_branch hthr
  · sym_steps 2
    rcases hinv.1 with hun0 | hun1
    · subst hun0
      sym_branch hcbnz
      have hsplit80 : ptsToUninit (rb.sp + 80#64) 32 =
          (ptsToUninit (rb.sp + 80#64) 8 ∗ ptsToUninit (rb.sp + 88#64) 24) := by
        rw [show (32 : Nat) = 8 + 24 from rfl, ptsToUninit_add (by decide)]
        have ha88 : rb.sp + 80#64 + BitVec.ofNat 64 8 = rb.sp + 88#64 := by
          rw [BitVec.add_assoc]; rfl
        rw [ha88]
      rw [hsplit80]
      sym_steps 7
      norm_regs
      refine with_libc_sigaction_svc_d4 fun hcode halign => ?_
      refine Reaches.mono_pre ?_
        (step_sys_rt_sigprocmask_unblock_zero_in_ctx
          (ctx := libcSigactionCodeCtx pl)
          (rb := { rb with x0 := 1#64, x1 := rb.sp + 80#64, x2 := 0#64, x3 := 8#64,
                           x5 := Obj.pageOf (pl.atomAddr unmask_doneAtomId),
                           x6 := 0x300000000#64, x8 := 135#64 })
          (dq := .full)
          (setBs := leBytes64 0x300000000#64)
          (R := ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
                ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
                ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full 0#32 ∗
                ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
                ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                ptsToUninit (rb.sp + 88#64) 24 ∗
                ptsTo rb.x4 dqAct actBs ∗ R)
          hcode halign rfl rfl (by dsimp only; exact hsp80_ne) rfl rfl rfl (by decide) ?_)
      · dsimp only
        sep_perm
      rw [show pl.atomAddr libc_sigactionAtom.id + 212#64 + 4#64 =
        pl.atomAddr libc_sigactionAtom.id + 216#64 by rw [BitVec.add_assoc]; rfl]
      dsimp only
      sym_step
      sym_step
      sym_step
      norm_regs
      apply Reaches.bupd_left (Q :=
        libcSigactionCodeCtx pl ∗
          regsOwn { rb with x0 := 1#64, x1 := rb.sp + 80#64, x2 := 0#64, x3 := 8#64,
                            x5 := Obj.pageOf (pl.atomAddr unmask_doneAtomId),
                            x6 := 0x300000000#64, x8 := 135#64 } ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
          ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
          ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full 1#32 ∗
          ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
          ptsTo rb.x4 dqAct actBs ∗
          (sigMaskOwn 0#64 ∗
           ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
           ptsToUninit (rb.sp + 80#64) 32 ∗ R))
      · rw [hsplit80]
        sep_frame
      exact libc_sigaction_at_6c (dqAct := dqAct)
        (rb := { rb with x0 := 1#64, x1 := rb.sp + 80#64, x2 := 0#64, x3 := 8#64,
                         x5 := Obj.pageOf (pl.atomAddr unmask_doneAtomId),
                         x6 := 0x300000000#64, x8 := 135#64 })
        (R := sigMaskOwn 0#64 ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsToUninit (rb.sp + 80#64) 32 ∗ R)
        hsym_eintr ⟨Or.inr rfl, hinv.2⟩
        hhs_align hhs_bound hun_align hei_align hlen152 hact_nowrap
        (fun rb1 hx4 hx6 hx20 hx21 hsp1 hk22 => by
          dsimp only at hx4 hx20 hx21 hsp1
          refine Reaches.mono_pre ?_ (hcont rb1 hx4 hx6 hx20 hx21 hsp1 hk22)
          sep_perm)
    · subst hun1
      sym_branch hcbnz
      norm_regs
      refine Reaches.mono_pre ?_
        (libc_sigaction_at_6c
          (dqAct := dqAct) (hs0 := hs0) (hs1 := hs1)
          (rb := { rb with x0 := 1#64, x5 := Obj.pageOf (pl.atomAddr unmask_doneAtomId) })
          (R := sigMaskOwn 0#64 ∗
                ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                ptsToUninit (rb.sp + 80#64) 32 ∗ R)
          hsym_eintr ⟨Or.inr rfl, hinv.2⟩
          hhs_align hhs_bound hun_align hei_align hlen152 hact_nowrap
          (fun rb1 hx4 hx6 hx20 hx21 hsp1 hk22 => by
            dsimp only at hx4
            refine Reaches.mono_pre ?_ (hcont rb1 hx4 hx6 hx20 hx21 hsp1 hk22)
            dsimp only
            sep_perm))
      dsimp only
      sep_perm
  · norm_regs
    refine Reaches.mono_pre ?_
      (libc_sigaction_at_6c
        (dqAct := dqAct)
        (rb := { rb with x0 := thrByte.zeroExtend 64 })
        (R := sigMaskOwn 0#64 ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              ptsToUninit (rb.sp + 80#64) 32 ∗ R)
        hsym_eintr hinv
        hhs_align hhs_bound hun_align hei_align hlen152 hact_nowrap
        (fun rb1 hx4 hx6 hx20 hx21 hsp1 hk22 => by
          dsimp only at hx4
          refine Reaches.mono_pre ?_ (hcont rb1 hx4 hx6 hx20 hx21 hsp1 hk22)
          dsimp only
          sep_perm))
    dsimp only
    sep_perm

private theorem unpack_muslSigactionGlobals {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {pl : LinkPlacement} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ (hs0 hs1 unmask eintr : BitVec 32),
      MuslSigactionGlobalsInv hs0 hs1 unmask eintr →
      (pl.atomAddr handler_setAtom.id).toNat % 8 = 0 →
      (pl.atomAddr handler_setAtom.id).toNat + 8 ≤ 2 ^ 64 →
      (pl.atomAddr unmask_doneAtom.id).toNat % 4 = 0 →
      (pl.atomAddr eintr_valid_flagAtom.id).toNat % 4 = 0 →
      Reaches onExit pc
        (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
         ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
         ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
         ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗ Rest)
        post) :
    Reaches onExit pc (MuslSigactionGlobals pl ∗ Rest) post := by
  dsimp only [MuslSigactionGlobals]
  simp only [sepExists_sepConj_left]
  apply Reaches.exists_left; intro hs0
  apply Reaches.exists_left; intro hs1
  apply Reaches.exists_left; intro unmask
  apply Reaches.exists_left; intro eintr
  simp only [sepConj_assoc]
  apply Reaches.pure_left
  rintro ⟨hinv, hhs_align, hhs_bound, hun_align, hei_align⟩
  exact hk hs0 hs1 unmask eintr hinv hhs_align hhs_bound hun_align hei_align

theorem libc_sigaction_prepare_ksa {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {dqThr dqAct : Dfrac} {thrByte : BitVec 8} {actBs : List (BitVec 8)}
    {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_eintr : pl.symAddr "__eintr_valid_flag" = pl.atomAddr eintr_valid_flagAtom.id)
    (hven_138 : pl.veneerAt libc_sigactionAtom.id 0x138 = none)
    (hsp_aligned : rb.sp.toNat % 16 = 0)
    (hdst72_nowrap : (rb.sp + 72#64).toNat + 8 ≤ 2 ^ 64)
    (hsp80_ne : rb.sp + 80#64 ≠ 0#64)
    (hact_nowrap : rb.x4.toNat + 152 ≤ 2 ^ 64)
    (hvalid : ValidMuslSigactionSet (rb.x0.truncate 32) actBs)
    (hcont : ∀ (ksaBs : List (BitVec 8)) (rb1 : MachineRegs),
      ValidRtSigactionSet (rb.x0.truncate 32) ksaBs →
      rb1.x1 = rb.sp + 48#64 →
      rb1.x20 = rb.x20 →
      rb1.x21 = rb.x21 →
      rb1.sp = rb.sp →
      KeepX22To28 rb rb1 →
      Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 320#64)
        (libcSigactionCodeCtx pl ∗
          regsOwn rb1 ∗
          StackBelow rb.sp 32 ∗
          ptsTo (rb.sp + 48#64) .full ksaBs ∗
          ptsToUninit (rb.sp + 80#64) 32 ∗
          sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo rb.x4 dqAct actBs ∗ R)
        post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 36#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb ∗
        StackBelow rb.sp 32 ∗
        ptsToUninit (rb.sp + 48#64) 32 ∗
        ptsToUninit (rb.sp + 80#64) 32 ∗
        sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsTo rb.x4 dqAct actBs ∗ R)
      post := by
  have hlen152 : actBs.length = 152 := hvalid.1
  sym_steps 2
  rw [word64_readSlice_0 hlen152]
  sym_branch hls
  · sym_steps 1
    norm_regs
    have hgo_fc : ∀ (ps : PState),
        Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 256#64)
          (libcSigactionCodeCtx pl ∗
            regsOwn { rb with x0 := (word32OfBytesLE (AtomSep.Pure.readSlice actBs 136 4) 0).zeroExtend 64,
                              x6 := word64OfBytesLE actBs 0, pstate := ps } ∗
            ptsTo rb.x4 dqAct actBs ∗
            StackBelow rb.sp 32 ∗
            ptsToUninit (rb.sp + 48#64) 32 ∗
            ptsToUninit (rb.sp + 80#64) 32 ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)
          post := by
      intro ps
      refine Reaches.mono_pre ?_
        (libc_sigaction_build_ksa
          (dqAct := dqAct)
          (rb := { rb with x0 := (word32OfBytesLE (AtomSep.Pure.readSlice actBs 136 4) 0).zeroExtend 64,
                           x6 := word64OfBytesLE actBs 0, pstate := ps })
          (R := ptsToUninit (rb.sp + 80#64) 32 ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
                ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)
          hsym_memcpy hven_138 hsp_aligned hdst72_nowrap hact_nowrap hvalid rfl
          (fun ksaBs rb1 hksa hx1 hx20 hx21 hsp1 hk22 => by
            dsimp only at hx1 hx20 hx21 hsp1
            refine Reaches.mono_pre ?_ (hcont ksaBs rb1 hksa hx1 hx20 hx21 hsp1 hk22)
            dsimp only
            sep_perm))
      dsimp only
      sep_perm
    exact hgo_fc _
  · have hgt : ¬ (word64OfBytesLE actBs 0 ≤ 1#64) := by
      intro hle
      have hdec : decide (word64OfBytesLE actBs 0 ≤ 1#64) = true := decide_eq_true hle
      simp [hdec] at hls
    have hgo_30 : ∀ (ps0 : PState),
        Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 48#64)
          (libcSigactionCodeCtx pl ∗
            regsOwn { rb with x6 := word64OfBytesLE actBs 0, pstate := ps0 } ∗
            ptsTo rb.x4 dqAct actBs ∗
            StackBelow rb.sp 32 ∗
            ptsToUninit (rb.sp + 48#64) 32 ∗
            ptsToUninit (rb.sp + 80#64) 32 ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)
          post := by
      intro ps0
      rw [show (libcSigactionCodeCtx pl ∗
            regsOwn { rb with x6 := word64OfBytesLE actBs 0, pstate := ps0 } ∗
            ptsTo rb.x4 dqAct actBs ∗
            StackBelow rb.sp 32 ∗
            ptsToUninit (rb.sp + 48#64) 32 ∗
            ptsToUninit (rb.sp + 80#64) 32 ∗
            sigMaskOwn 0#64 ∗
            MuslSigactionGlobals pl ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R) =
          (MuslSigactionGlobals pl ∗
            (libcSigactionCodeCtx pl ∗
             regsOwn { rb with x6 := word64OfBytesLE actBs 0, pstate := ps0 } ∗
             ptsTo rb.x4 dqAct actBs ∗
             StackBelow rb.sp 32 ∗
             ptsToUninit (rb.sp + 48#64) 32 ∗
             ptsToUninit (rb.sp + 80#64) 32 ∗
             sigMaskOwn 0#64 ∗
             ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)) by ac_rfl]
      apply unpack_muslSigactionGlobals
      intro hs0 hs1 unmask eintr hinv hhs_align hhs_bound hun_align hei_align
      rw [show (ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
            ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
            ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
            ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
            (libcSigactionCodeCtx pl ∗
             regsOwn { rb with x6 := word64OfBytesLE actBs 0, pstate := ps0 } ∗
             ptsTo rb.x4 dqAct actBs ∗
             StackBelow rb.sp 32 ∗
             ptsToUninit (rb.sp + 48#64) 32 ∗
             ptsToUninit (rb.sp + 80#64) 32 ∗
             sigMaskOwn 0#64 ∗
             ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ R)) =
          (libcSigactionCodeCtx pl ∗
            regsOwn { rb with x6 := word64OfBytesLE actBs 0, pstate := ps0 } ∗
            ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
            ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
            ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
            ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
            ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            StackBelow rb.sp 32 ∗
            ptsToUninit (rb.sp + 48#64) 32 ∗
            ptsToUninit (rb.sp + 80#64) 32 ∗
            ptsTo rb.x4 dqAct actBs ∗ (sigMaskOwn 0#64 ∗ R)) by ac_rfl]
      have hgo_llsc : ∀ (rb80 : MachineRegs) (m64 : BitVec 64),
          rb80.x0 = pl.atomAddr handler_setAtom.id →
          rb80.x1 = m64 →
          (m64 = 1024#64 ∨ m64 = 64#64) →
          rb80.x4 = rb.x4 →
          rb80.x20 = rb.x20 →
          rb80.x21 = rb.x21 →
          rb80.sp = rb.sp →
          KeepX22To28 rb rb80 →
          Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 128#64)
            (libcSigactionCodeCtx pl ∗
              regsOwn rb80 ∗
              ptsToU32 (pl.atomAddr handler_setAtom.id) .full hs0 ∗
              ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
              ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
              ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
              ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
              StackBelow rb.sp 32 ∗
              ptsToUninit (rb.sp + 48#64) 32 ∗
              ptsToUninit (rb.sp + 80#64) 32 ∗
              ptsTo rb.x4 dqAct actBs ∗ (sigMaskOwn 0#64 ∗ R))
            post := by
        intro rb80 m64 hx0 hx1 hm64 hx4_80 hx20_80 hx21_80 hsp_80 hk22_80
        have hrb80 : rb80 = { rb80 with x0 := pl.atomAddr handler_setAtom.id } := by
          cases rb80; dsimp only at hx0 ⊢; subst hx0; rfl
        conv => arg 3; rw [hrb80]
        refine libc_sigaction_llsc_hs0 hhs_align (fun x3' => ?_)
        have hgo_60 : ∀ (ps60 : PState),
            Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 96#64)
              (libcSigactionCodeCtx pl ∗
                regsOwn { rb80 with x0 := pl.atomAddr handler_setAtom.id, x1 := 0#64, x2 := 0#64,
                                    x3 := x3', pstate := ps60 } ∗
                ptsToU32 (pl.atomAddr handler_setAtom.id) .full (rb80.x5.truncate 32 ||| hs0) ∗
                ptsToU32 (pl.atomAddr handler_setAtom.id + 4#64) .full hs1 ∗
                ptsToU32 (pl.atomAddr unmask_doneAtom.id) .full unmask ∗
                ptsToU32 (pl.atomAddr eintr_valid_flagAtom.id) .full eintr ∗
                ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                StackBelow rb.sp 32 ∗
                ptsToUninit (rb.sp + 48#64) 32 ∗
                ptsToUninit (rb.sp + 80#64) 32 ∗
                ptsTo rb.x4 dqAct actBs ∗ (sigMaskOwn 0#64 ∗ R))
              post := by
          intro ps60
          have hsp80_al : rb80.sp.toNat % 16 = 0 := by rw [hsp_80]; exact hsp_aligned
          have hsp80_ne' : rb80.sp + 80#64 ≠ 0#64 := by rw [hsp_80]; exact hsp80_ne
          have hact80_nw : rb80.x4.toNat + 152 ≤ 2 ^ 64 := by rw [hx4_80]; exact hact_nowrap
          refine Reaches.mono_pre ?_
            (libc_sigaction_set_globals_from_60
              (dqThr := dqThr) (dqAct := dqAct) (thrByte := thrByte)
              (hs0 := rb80.x5.truncate 32 ||| hs0) (hs1 := hs1) (unmask := unmask) (eintr := eintr)
              (rb := { rb80 with x0 := pl.atomAddr handler_setAtom.id, x1 := 0#64, x2 := 0#64,
                                 x3 := x3', pstate := ps60 })
              (R := StackBelow rb.sp 32 ∗ ptsToUninit (rb.sp + 48#64) 32 ∗ R)
              hsym_eintr hinv hhs_align hhs_bound hun_align hei_align hsp80_al hsp80_ne' hlen152 hact80_nw
              (fun rb1 hx4_1 hx6_1 hx20_1 hx21_1 hsp_1 hk22_1 => by
                dsimp only at hx4_1 hx20_1 hx21_1 hsp_1
                have hx4' : rb1.x4 = rb.x4 := hx4_1.trans hx4_80
                have hx20' : rb1.x20 = rb.x20 := hx20_1.trans hx20_80
                have hx21' : rb1.x21 = rb.x21 := hx21_1.trans hx21_80
                have hsp' : rb1.sp = rb.sp := hsp_1.trans hsp_80
                have hk22' : KeepX22To28 rb rb1 := hk22_80.trans hk22_1
                have hsp1_al : rb1.sp.toNat % 16 = 0 := by rw [hsp']; exact hsp_aligned
                have hdst72_1 : (rb1.sp + 72#64).toNat + 8 ≤ 2 ^ 64 := by rw [hsp']; exact hdst72_nowrap
                have hact1_nw : rb1.x4.toNat + 152 ≤ 2 ^ 64 := by rw [hx4']; exact hact_nowrap
                refine Reaches.mono_pre ?_
                  (libc_sigaction_build_ksa
                    (dqAct := dqAct) (rb := rb1)
                    (R := sigMaskOwn 0#64 ∗
                          MuslSigactionGlobals pl ∗
                          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
                          ptsToUninit (rb.sp + 80#64) 32 ∗ R)
                    hsym_memcpy hven_138 hsp1_al hdst72_1 hact1_nw hvalid hx6_1
                    (fun ksaBs rb2 hksa hx1_2 hx20_2 hx21_2 hsp_2 hk22_2 => by
                      rw [hsp'] at hx1_2 hsp_2
                      refine Reaches.mono_pre ?_
                        (hcont ksaBs rb2 hksa hx1_2 (hx20_2.trans hx20') (hx21_2.trans hx21') hsp_2
                          (hk22'.trans hk22_2))
                      rw [hsp', hx4']
                      sep_perm))
                dsimp only
                rw [hsp', hx4', hx4_80, hsp_80]
                sep_perm))
          dsimp only
          rw [hsp_80, hx4_80]
          sep_perm
        rcases hm64 with rfl | rfl <;>
        · sym_steps 2
          rw [hx1]
          sym_branch hbne
          norm_regs
          exact hgo_60 _
      rcases custom_sig_of_not_le_one hvalid hgt with hsig | hsig
      · sym_steps 1
        rw [hsig]
        dsimp only [LINUX_SIGSEGV]
        sym_steps 6
        sym_branch hcbnz
        sym_steps 1
        norm_regs
        exact hgo_llsc _ 1024#64 (BitVec.add_zero _) rfl (Or.inl rfl) rfl rfl rfl rfl (KeepX22To28.refl rb)
      · sym_steps 1
        rw [hsig]
        dsimp only [LINUX_SIGBUS]
        sym_steps 6
        sym_branch hcbnz
        sym_steps 1
        norm_regs
        exact hgo_llsc _ 64#64 (BitVec.add_zero _) rfl (Or.inr rfl) rfl rfl rfl rfl (KeepX22To28.refl rb)
    norm_regs
    exact hgo_30 _

/-! ## 4. `__libc_sigaction` Epilogues (`+0x15c .. +0x1a4 .. +0x180`) -/

set_option maxRecDepth 2048 in
private theorem step_libc_sigaction_ccmp_164_false {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hne : ConditionHolds .NE rb.pstate = false)
    (hcont : Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 360#64)
      (libcSigactionCodeCtx pl ∗ regsOwn { rb with pstate := PState.ofBits4 0#4 } ∗ R) post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 356#64)
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen : libc_sigactionAtom.bytes.length = 424 := rfl
  have hw : word32OfBytesLE libc_sigactionAtom.bytes 356 = 0x7a401800#32 := rfl
  refine step_atom_pure_noReloc (ctx := libcSigactionCodeCtx pl) (atom := libc_sigactionAtom) (off := 356)
    (inst := .condCompareImm .W32 true (.gpr 0#5) 0#5 0#4 .NE)
    (by dsimp only [libcSigactionCodeCtx]; exact sepConj_elim_left _ _)
    (hoff_align := by decide) (hoff_bound := by omega)
    (hnone := by decide) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondComparePure]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, MachineRegs.setPState, BitVec.add_assoc]
  rfl

set_option maxRecDepth 2048 in
private theorem step_libc_sigaction_ccmp_164_true {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hne : ConditionHolds .NE rb.pstate = true)
    (hcont : Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 360#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn (rb.setPState
          (subPState
            (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (rb.readReg64 (.gpr 0#5)))))
            (BitVec.truncate 32 (BitVec.zeroExtend 64 0#5)))) ∗ R) post) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 356#64)
      (libcSigactionCodeCtx pl ∗ regsOwn rb ∗ R) post := by
  have hlen : libc_sigactionAtom.bytes.length = 424 := rfl
  have hw : word32OfBytesLE libc_sigactionAtom.bytes 356 = 0x7a401800#32 := rfl
  refine step_atom_pure_noReloc (ctx := libcSigactionCodeCtx pl) (atom := libc_sigactionAtom) (off := 356)
    (inst := .condCompareImm .W32 true (.gpr 0#5) 0#5 0#4 .NE)
    (by dsimp only [libcSigactionCodeCtx]; exact sepConj_elim_left _ _)
    (hoff_align := by decide) (hoff_bound := by omega)
    (hnone := by decide) (halign_atom := by decide)
    (hdec := by rw [hw]; rfl) (heval := ?_) (hcont := hcont)
  dsimp only [evalPureInstr?, evalCondComparePure]
  rw [hne, BitVec.add_assoc]
  rfl

theorem libc_sigaction_epilogue_null {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb rb1 : MachineRegs} {PostR : SepProp}
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hcap : 144 ≤ rb.sp.toNat)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hx0 : rb1.x0 = 0#64)
    (hx20 : rb1.x20 = 0#64)
    (hsp1 : rb1.sp = rb.sp - 112#64)
    (hk22 : KeepX22To28 rb rb1) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 348#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb1 ∗
        StackBelow (rb.sp - 112#64) 32 ∗
        ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
        ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
        ptsToUninit ((rb.sp - 112#64) + 80#64) 32 ∗
        PostR)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 144 ∗ (⌜rb'.x0 = 0#64⌝ ∗ PostR)) := by
  have hsp1_al : rb1.sp.toNat % 16 = 0 := by
    rw [hsp1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 112) % 16 = 0
    omega
  have hcs_base := hk22.to_cs_base
  obtain ⟨⟨hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, _⟩ := hk22
  sym_steps 2
  rw [hx20, hx0]
  norm_regs
  refine step_libc_sigaction_ccmp_164_false (by dsimp only; decide) ?_
  sym_branch hbeq
  sym_steps 1
  have hsxtw0 : (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = 0#64 := by decide
  rw [hsxtw0, hsp1]
  have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_ret
  sym_steps 3
  norm_regs
  rw [hx0_ret, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  sym_stack_free
  sym_ret

theorem libc_sigaction_epilogue_old_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb rb1 : MachineRegs} {oldSa : SigAction} {PostR : SepProp}
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hven_1a0 : pl.veneerAt libc_sigactionAtom.id 0x1a0 = none)
    (hcap : 144 ≤ rb.sp.toNat)
    (hsp_al : rb.sp.toNat % 16 = 0)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 152 ≤ 2 ^ 64)
    (hx0 : rb1.x0 = 0#64)
    (hx3 : rb1.x3 = 8#64)
    (hx4 : rb1.x4 = (rb.sp - 112#64) + 80#64)
    (hx20 : rb1.x20 = rb.x2)
    (hsp1 : rb1.sp = rb.sp - 112#64)
    (hk22 : KeepX22To28 rb rb1) :
    Reaches onExit (pl.atomAddr libc_sigactionAtom.id + 348#64)
      (libcSigactionCodeCtx pl ∗
        regsOwn rb1 ∗
        StackBelow (rb.sp - 112#64) 32 ∗
        ptsTo (rb.sp - 112#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 112#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 112#64) + 32#64) .full (leBytes64 rb.x21) ∗
        ptsToUninit ((rb.sp - 112#64) + 40#64) 8 ∗
        ptsToUninit ((rb.sp - 112#64) + 48#64) 32 ∗
        ptsTo ((rb.sp - 112#64) + 80#64) .full (SigAction.toBytes oldSa) ∗
        ptsToUninit rb.x2 16 ∗
        ptsToUninit (rb.x2 + 136#64) 4 ∗
        PostR)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 144 ∗
          (⌜rb'.x0 = 0#64⌝ ∗
           ptsTo rb.x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) ∗
           ptsTo (rb.x2 + 136#64) .full (leBytes32 (oldSa.flags.truncate 32)) ∗
           PostR)) := by
  have hsp1_al : rb1.sp.toNat % 16 = 0 := by
    rw [hsp1, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; omega)]
    change (rb.sp.toNat - 112) % 16 = 0
    omega
  obtain ⟨_, _, _, hsp80_nw, _⟩ := libc_sigaction_sp_bounds hcap
  have hsp104_nw : ((rb.sp - 112#64) + 104#64).toNat + 8 ≤ 2 ^ 64 := by
    have heq104 : (rb.sp - 112#64) + 104#64 = ((rb.sp - 112#64) + 80#64) + 24#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [heq104, BitVec.toNat_add]
    change (((rb.sp - 112#64) + 80#64).toNat + 24) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hold8_nw : (rb.x2 + 8#64).toNat + 8 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add]
    change (rb.x2.toNat + 8) % 2 ^ 64 + 8 ≤ 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hold16_nw : (leBytes64 oldSa.handler).length + (leBytes64 oldSa.mask).length ≤ 2 ^ 64 := by
    change 8 + 8 ≤ 2 ^ 64; decide
  have hsplit_ksa : ptsTo ((rb.sp - 112#64) + 80#64) .full (SigAction.toBytes oldSa) =
      (ptsTo ((rb.sp - 112#64) + 80#64) .full (leBytes64 oldSa.handler) ∗
       ptsTo ((rb.sp - 112#64) + 88#64) .full (leBytes64 oldSa.flags) ∗
       ptsTo ((rb.sp - 112#64) + 96#64) .full (leBytes64 oldSa.restorer) ∗
       ptsTo ((rb.sp - 112#64) + 104#64) .full (leBytes64 oldSa.mask)) := by
    dsimp only [SigAction.toBytes]
    have hl24 : (leBytes64 oldSa.handler ++ leBytes64 oldSa.flags ++ leBytes64 oldSa.restorer).length = 24 := rfl
    have hl16 : (leBytes64 oldSa.handler ++ leBytes64 oldSa.flags).length = 16 := rfl
    have hl8 : (leBytes64 oldSa.handler).length = 8 := rfl
    rw [ptsTo_append (by rw [hl24]; change 24 + 8 ≤ 2 ^ 64; decide), hl24,
        ptsTo_append (by rw [hl16]; change 16 + 8 ≤ 2 ^ 64; decide), hl16,
        ptsTo_append (by rw [hl8]; change 8 + 8 ≤ 2 ^ 64; decide), hl8]
    have ha88 : (rb.sp - 112#64) + 80#64 + BitVec.ofNat 64 8 = (rb.sp - 112#64) + 88#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha96 : (rb.sp - 112#64) + 80#64 + BitVec.ofNat 64 16 = (rb.sp - 112#64) + 96#64 := by
      rw [BitVec.add_assoc]; rfl
    have ha104 : (rb.sp - 112#64) + 80#64 + BitVec.ofNat 64 24 = (rb.sp - 112#64) + 104#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [ha88, ha96, ha104]
    ac_rfl
  have hsplit_u16 : ptsToUninit rb.x2 16 =
      (ptsToUninit rb.x2 8 ∗ ptsToUninit (rb.x2 + 8#64) 8) := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ptsToUninit_add (by decide)]
  have hcs_base := hk22.to_cs_base
  obtain ⟨⟨hx22, hx23, hx24, hx25, hx26, hx27, hx28⟩, _⟩ := hk22
  rw [hsplit_ksa, hsplit_u16]
  sym_steps 2
  rw [hx20, hx0]
  norm_regs
  have hne_old : (rb.x2 != 0#64) = true := bne_iff_ne.mpr hold_ne
  refine step_libc_sigaction_ccmp_164_true (by dsimp only; rw [conditionHolds_NE_subPState]; exact hne_old) ?_
  dsimp only [MachineRegs.setPState, MachineRegs.readReg64, MachineRegs.readGpr]
  sym_branch hbeq
  rw [hsp1, hx3, hx4]
  sym_steps 7
  norm_regs
  sym_call (memcpy_uninit_sym_ok (onExit := onExit) (pl := pl)
    .full (leBytes64 oldSa.mask) hsym_memcpy)
  sym_steps 2
  have hsxtw0 : (0#64 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      0#64 &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = 0#64 := by decide
  rw [hsxtw0]
  have hlt_err : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call (syscall_ret_sym_fast_ok (onExit := onExit) (pl := pl) hsym_ret)
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_ret
  sym_steps 3
  norm_regs
  rw [hx0_ret, hx22, hx23, hx24, hx25, hx26, hx27, hx28]
  have hmerge_old16 : ptsTo rb.x2 .full (leBytes64 oldSa.handler ++ leBytes64 oldSa.mask) =
      (ptsTo rb.x2 .full (leBytes64 oldSa.handler) ∗
       ptsTo (rb.x2 + 8#64) .full (leBytes64 oldSa.mask)) := by
    rw [ptsTo_append hold16_nw]; rfl
  rw [hmerge_old16]
  sym_stack_free
  sym_ret

end VerifiedLibraries.MuslRust
end
