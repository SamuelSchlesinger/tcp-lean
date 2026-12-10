/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.CopyTls
public import VerifiedLibraries.Musl.Proofs.InitTp

/-!
# Musl `static_init_tls` (`__init_tls`) Proof (`VerifiedLibraries.Musl.Proofs.StaticInitTls`)

Verifies `init_tlsAtom` (`static_init_tls(aux)` / weak alias `__init_tls(aux)`) on static binaries
with no `PT_TLS` program header (`p_type ≠ 7` across all `phnum` program headers):
1. Saves `x30` at `[sp - 16, sp - 8)` and reads `phnum = aux[5]` (`aux + 0x28`).
2. When `phnum ≠ 0`, loads `phdrAddr = aux[3]` (`aux + 0x18`), `phent = 56 = aux[4]` (`aux + 0x20`),
   `__default_stacksize`, and `_DYNAMIC` (`GotSlotFrozen`), then scans all `phnum` 56-byte program
   headers `[phdrAddr + 56*i, phdrAddr + 56*(i+1))` (`ptsTo phdrAddr phdrDq phdrBytes`), optionally
   updating `__default_stacksize` on `PT_GNU_STACK` while keeping `tls_phdr = x8 = 0#64`.
3. Branches via `cbz x8, 0xd8` to the `main_tls` (`48` B `.bss`) dummy fallback, computing
   `tls_size = 0xe0#64` and `tls_align = 8#64`, storing both at `__libc + 0x18..0x28`, selecting
   `builtin_tlsAtom` (`336` B `.bss`), and calling `__copy_tls` followed by `__init_tp`.
4. Produces `ErrnoOwn`, preserves `aux` and `phdr`, and sets `libc.can_do_threads = 1` at
   `__libc + 0x0`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- AAPCS64 contract for `static_init_tls(aux)` (`__init_tls`) on a static binary with no `PT_TLS`
    program header (`∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32`). -/
@[expose] def staticInitTlsSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 64
  pre := fun rb =>
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    ErrnoOwn ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64))
        0 [1#8]) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsSpec

private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem readSlice8_eq_leBytes64_word64 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm

private theorem readSlice16_eq_leBytes64_pair {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 16 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 16 =
      leBytes64 (word64OfBytesLE bs off) ++ leBytes64 (word64OfBytesLE bs (off + 8)) := by
  unfold AtomSep.Pure.readSlice
  have htake : (bs.drop off).take 16 = (bs.drop off).take 8 ++ ((bs.drop off).drop 8).take 8 := by
    conv => lhs; rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add]
  rw [htake, List.drop_drop,
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      ← AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)]

private theorem readSlice4_curPhdr_eq_leBytes32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 56 ≤ bs.length) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 56) 0 4 =
      leBytes32 (word32OfBytesLE bs off) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, List.take_take, show min 4 56 = 4 from rfl]
  exact (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm

private theorem pack_stacksize_out (pl : LinkPlacement) (bs : List (BitVec 8))
    (hlen : bs.length = default_stacksizeAtom.size) :
    ptsTo (pl.symAddr "__default_stacksize") .full bs ⊢
      ∃ₛ stackSzOut,
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut := by
  refine Entails.trans ?_
    (sepExists_intro
      (fun stackSzOut =>
        ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut)
      bs)
  sep_frame

/-- Shared fallback tail from `static_init_tls + 0xd8` (`main_tls` zero-`PT_TLS` sizing ->
    `builtin_tlsAtom` -> `bl __copy_tls` -> `bl __init_tp` -> `ldr x30, [sp], #0x10` -> `ret`). -/
private theorem static_init_tls_tail_at_0xd8
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (tlsSize : BitVec 64) (memBs : List (BitVec 8)) (libcDq : Dfrac)
      (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x178 (.sym "__copy_tls" false))
        ctx (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x17c (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hcs : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xd8#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 16#64) 48 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
        ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 64 ∗
          (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have _ := hsp0
  have _ := hsp_bound
  have _ := hsys_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hsp_cur : rb.sp = rb0.sp - 16#64 := hcs.sp_eq
  dsimp only [BssDataAtomInit]
  -- `0xd8 .. 0x174`, stepping straight through constant `b.hi` (`0x11c`) and `b.lo` (`0x14c`) to `0x178: bl __copy_tls`
  sym_steps
  have hpatch_len : (leBytes64 0xe0#64 ++ leBytes64 8#64).length = 16 := by decide
  have hlibc1_len :
      (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)).length =
        libcAtom.size := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', hpatch_len]; decide)]
    exact hlibc_len
  have hlibc1_16 :
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x10 8 =
        leBytes64 0#64 := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlibc_len', hpatch_len]; decide) (by omega)]
    exact hlibc16
  have hlibc1_24 :
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x18 16 =
        leBytes64 0xe0#64 ++ leBytes64 8#64 := by
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x18)
      (patch := leBytes64 0xe0#64 ++ leBytes64 8#64) (by rw [hlibc_len', hpatch_len]; decide)
    rw [hpatch_len] at hsame
    exact hsame
  have hlibc1_40 :
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x28 8 =
        leBytes64 0#64 := by
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlibc_len', hpatch_len]; decide) (by omega)]
    exact hlibc40
  have h224_hi : 224 ≤ Pure.builtinTlsBytes := by decide
  have hcopy_pre :
      (pl.atomAddr builtin_tlsAtomId).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      builtin_tlsAtom.size = Pure.builtinTlsBytes ∧
      True ∧
      224 ≤ Pure.builtinTlsBytes ∧
      (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)).length =
        libcAtom.size ∧
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x10 8 =
        leBytes64 0#64 ∧
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x18 16 =
        leBytes64 0xe0#64 ++ leBytes64 8#64 ∧
      AtomSep.Pure.readSlice
          (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0x28 8 =
        leBytes64 0#64 :=
    ⟨hbuiltin_bound, rfl, trivial, h224_hi, hlibc1_len, hlibc1_16, hlibc1_24, hlibc1_40⟩
  rw [hsp_cur]
  sym_call (hcopy 0xe0#64 (List.replicate builtin_tlsAtom.size 0#8) .full
    (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)))
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) ∧
      (Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs (pl.atomAddr builtin_tlsAtomId) (List.replicate builtin_tlsAtom.size 0#8)).length =
        (Pure.copyTlsPad8 (pl.atomAddr builtin_tlsAtomId)).toNat ∧
      (copyTlsTdBs (pl.atomAddr builtin_tlsAtomId) 0xe0#64
        (List.replicate builtin_tlsAtom.size 0#8)).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs (pl.atomAddr builtin_tlsAtomId) 0xe0#64
        (List.replicate builtin_tlsAtom.size 0#8)).length =
        Pure.builtinTlsBytes - (Pure.copyTlsPad8 (pl.atomAddr builtin_tlsAtomId)).toNat -
          Pure.pthreadPrefixBytes)
    (by sep_cancel)
  rintro ⟨hx0_td, htd_bound, _, htd_len, _⟩
  have hinit_pre :
      (Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsTdBs (pl.atomAddr builtin_tlsAtomId) 0xe0#64
        (List.replicate builtin_tlsAtom.size 0#8)).length = Pure.pthreadPrefixBytes ∧
      (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)).length =
        libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size :=
    ⟨htd_bound, htd_len, hlibc1_len, hsys_len⟩
  rw [hx0_td]
  sym_call (hinit_tp
    (copyTlsTdBs (pl.atomAddr builtin_tlsAtomId) 0xe0#64
      (List.replicate builtin_tlsAtom.size 0#8))
    (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)))
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0_zero
  rw [hx0_zero]
  -- `0x180: tbz w0, #0x1f, 0x18c` (taken since `w0 = 0`), `0x18c: ldr x30, [sp], #0x10`
  sym_steps 2
  sym_stack_free
  sep_apply pack_stacksize_out
  dsimp only [staticInitTlsSpec]
  sym_ret

private theorem ofNat64_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  have h : BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := ofNat64_add n 1
  rw [← h]
  exact BitVec.add_sub_cancel _ _

private theorem ofNat64_add_two_ne_one {n : Nat} (hlt : n + 2 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 2) ≠ 1#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h1] at ht
  omega

private theorem recombine_phdr_slice (phdrAddr : BitVec 64) (phdrDq : Dfrac)
    (phdrBytes : List (BitVec 8)) (off : Nat)
    (hbnd : off + 56 ≤ phdrBytes.length)
    (hlen64 : phdrBytes.length ≤ 2 ^ 64) :
    (ptsTo phdrAddr phdrDq (phdrBytes.take off) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 off) phdrDq (AtomSep.Pure.readSlice phdrBytes off 56) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 (off + 56)) phdrDq (phdrBytes.drop (off + 56))) =
      ptsTo phdrAddr phdrDq phdrBytes :=
  (ptsTo_split_slice hbnd hlen64).symm

private theorem cs_of_mk {pre rb : MachineRegs}
    (hcs : CalleeSavedPreserved pre rb)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x30 : BitVec 64}
    {pstate : PState} {fpsr : BitVec 32} :
    CalleeSavedPreserved pre
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        rb.x19 rb.x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29
        x30 rb.sp pstate fpsr
        (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5
          rb.simd.v6 rb.simd.v7 rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12
          rb.simd.v13 rb.simd.v14 rb.simd.v15 rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19
          rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23 rb.simd.v24 rb.simd.v25 rb.simd.v26
          rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)) :=
  ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq, hcs.x25_eq,
   hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, hcs.x29_eq, hcs.sp_eq,
   hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := h

private theorem with_cur_regs_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (h : let r := rb; let b := bs; Reaches onExit pc (ctx ∗ regsOwn r ∗ ptsTo addr dq b ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ rest) post := h

/-- Loop latch from `static_init_tls + 0x90`: recombines the 56-byte `phdr` slice, decrements
    `x10`, advances `x18` by `56`, and either invokes `ih` (`rem ≥ 2`) at `+0x38` or steps through
    `cbz x8, 0xd8` (`rem = 1`, `x8 = 0#64`) into `static_init_tls_tail_at_0xd8`. -/
private theorem phdr_scan_latch_at_0x90
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (rem idx : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (tlsSize : BitVec 64) (memBs : List (BitVec 8)) (libcDq : Dfrac)
      (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x178 (.sym "__copy_tls" false))
        ctx (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x17c (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hrem_pos : 1 ≤ rem)
    (hsum : idx + rem = phnum.toNat)
    (hcs : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb)
    (hx8 : rb.x8 = 0#64)
    (hx10 : rb.x10 = BitVec.ofNat 64 rem)
    (hx11 : rb.x11 = Arm64.Obj.pageOf (pl.symAddr "__default_stacksize"))
    (hx14 : rb.x14 = 56#64)
    (hx18 : rb.x18 = phdrAddr + BitVec.ofNat 64 (56 * idx))
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (ih : ∀ (rem' idx' : Nat), rem' < rem → 1 ≤ rem' → idx' + rem' = phnum.toNat →
      ∀ (rb' : MachineRegs) (stackSz' : List (BitVec 8)),
        CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb' →
        rb'.x8 = 0#64 →
        rb'.x10 = BitVec.ofNat 64 rem' →
        rb'.x11 = Arm64.Obj.pageOf (pl.symAddr "__default_stacksize") →
        rb'.x14 = 56#64 →
        rb'.x18 = phdrAddr + BitVec.ofNat 64 (56 * idx') →
        stackSz'.length = default_stacksizeAtom.size →
        Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x38#64)
          (ctx ∗ regsOwn rb' ∗
            StackBelow (rb0.sp - 16#64) 48 ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
            ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            BssDataAtomInit main_tlsAtom pl ∗
            BssDataAtomInit builtin_tlsAtom pl ∗
            tpidrOwn .full oldTp)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb'', ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
              regsOwn rb'' ∗ StackBelow rb0.sp 64 ∗
              (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
                stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb'')) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x90#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 16#64) 48 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
        ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq
            (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq
            (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 64 ∗
          (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have hphnum_lt : phnum.toNat < 2 ^ 64 := phnum.isLt
  rw [recombine_phdr_slice phdrAddr phdrDq phdrBytes (56 * idx) (by omega) (by omega)]
  rcases rem with _ | _ | rem'
  · omega
  · -- Base case `rem = 1`: `0x90: subs x10, 1, 1`, `0x94: add x18`, `0x98: b.ne` (not taken),
    -- `0x9c: cbz x8, 0xd8` (taken since `x8 = 0#64`), landing at `0xd8`
    have hx10' : rb.x10 = 1#64 := hx10
    sym_steps 2
    rw [hx8, hx10', hx14, hx18]
    sym_steps 2
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (static_init_tls_tail_at_0xd8 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
        auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
        hcode hcopy hinit_tp hsp0 hsp_bound (cs_of_mk hcs)
        hbuiltin_bound hstack_len hlibc_len hlibc16 hlibc40 hsys_len)
    sep_cancel
  · -- Inductive step `rem = rem' + 2`
    sym_steps 2
    rw [hx8, hx10, hx14, hx18]
    sym_branch hbne
    · -- Taken (`0x38`): invoke `ih (rem' + 1) (idx + 1)`
      apply with_cur_regs; intro rb_next
      refine Reaches.mono_pre ?_
        (ih (rem' + 1) (idx + 1) (by omega) (by omega) (by omega) rb_next stackSzCur
          (cs_of_mk hcs)
          rfl
          (ofNat64_succ_sub_one (rem' + 1))
          hx11
          rfl
          (by
            dsimp only [rb_next]
            rw [BitVec.add_assoc, show (56#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl,
              ofNat64_add, show 56 * idx + 56 = 56 * (idx + 1) by omega])
          hstack_len)
      sep_cancel
    · -- Fallthrough (`(BitVec.ofNat 64 (rem' + 2) != 1#64) = false`): impossible
      have hne : BitVec.ofNat 64 (rem' + 2) ≠ 1#64 :=
        ofNat64_add_two_ne_one (by omega)
      rw [bne_eq_false_iff_eq] at hbne
      exact absurd hbne hne

private theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  change BitVec.setWidth 32 (BitVec.setWidth 64 w) = w
  rw [BitVec.setWidth_setWidth_of_le w (by decide), BitVec.setWidth_eq]

/-- Shared `PT_TLS` / `PT_GNU_STACK` check from `static_init_tls + 0x68` into `+0x90`. -/
private theorem phdr_scan_at_0x68
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (rem idx : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (tlsSize : BitVec 64) (memBs : List (BitVec 8)) (libcDq : Dfrac)
      (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x178 (.sym "__copy_tls" false))
        ctx (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x17c (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hrem_pos : 1 ≤ rem)
    (hsum : idx + rem = phnum.toNat)
    (hcs : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb)
    (hx0 : rb.x0 = BitVec.zeroExtend 64 (word32OfBytesLE phdrBytes (56 * idx)))
    (hx8 : rb.x8 = 0#64)
    (hx10 : rb.x10 = BitVec.ofNat 64 rem)
    (hx11 : rb.x11 = Arm64.Obj.pageOf (pl.symAddr "__default_stacksize"))
    (hx14 : rb.x14 = 56#64)
    (hx18 : rb.x18 = phdrAddr + BitVec.ofNat 64 (56 * idx))
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (ih : ∀ (rem' idx' : Nat), rem' < rem → 1 ≤ rem' → idx' + rem' = phnum.toNat →
      ∀ (rb' : MachineRegs) (stackSz' : List (BitVec 8)),
        CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb' →
        rb'.x8 = 0#64 →
        rb'.x10 = BitVec.ofNat 64 rem' →
        rb'.x11 = Arm64.Obj.pageOf (pl.symAddr "__default_stacksize") →
        rb'.x14 = 56#64 →
        rb'.x18 = phdrAddr + BitVec.ofNat 64 (56 * idx') →
        stackSz'.length = default_stacksizeAtom.size →
        Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x38#64)
          (ctx ∗ regsOwn rb' ∗
            StackBelow (rb0.sp - 16#64) 48 ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
            ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSz' ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            BssDataAtomInit main_tlsAtom pl ∗
            BssDataAtomInit builtin_tlsAtom pl ∗
            tpidrOwn .full oldTp)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb'', ⌜CalleeSavedPreserved rb0 rb''⌝ ∗
              regsOwn rb'' ∗ StackBelow rb0.sp 64 ∗
              (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
                stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb'')) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x68#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 16#64) 48 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
        ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        (ptsTo phdrAddr phdrDq (phdrBytes.take (56 * idx)) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx)) phdrDq
            (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56) ∗
          ptsTo (phdrAddr + BitVec.ofNat 64 (56 * idx + 56)) phdrDq
            (phdrBytes.drop (56 * idx + 56))) ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 64 ∗
          (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hne7 : (word32OfBytesLE phdrBytes (56 * idx) == BitVec.truncate 32 7#64) = false :=
    beq_eq_false_iff_ne.mpr (hno_tls idx (by omega))
  generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx18 ⊢
  -- `0x68: cmp w0, #7; 0x6c: csel x8, x18, x8, eq; 0x70: cmp w0, w16`, stopping at `0x74: b.ne 0x90`
  sym_steps 3
  rw [hx0, hx8, hx10, hx11, hx14, hx18]
  simp only [truncate32_zeroExtend64, hne7, Bool.false_eq_true, ↓reduceIte]
  sym_branch hb_gnu
  · -- `p_type ≠ PT_GNU_STACK` -> `0x90`
    subst hcur_eq
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (phdr_scan_latch_at_0x90 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
        auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
        rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hbuiltin_bound
        hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum (cs_of_mk hcs)
        rfl rfl rfl rfl rfl hstack_len ih)
    sep_cancel
  · -- `p_type = PT_GNU_STACK`: `0x78: ldr x0, [x18, #0x28]; 0x7c: cmp x0, x13`, stopping at `0x80`
    sym_steps 2
    sym_branch hb_ls
    · -- `p_memsz ≤ stackSz` -> `0x90`
      subst hcur_eq
      apply with_cur_regs; intro rb_next
      refine Reaches.mono_pre ?_
        (phdr_scan_latch_at_0x90 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
          auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
          rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hbuiltin_bound
          hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum (cs_of_mk hcs)
          rfl rfl rfl rfl rfl hstack_len ih)
      sep_cancel
    · -- `p_memsz > stackSz`: `0x84: cmp; 0x88: csel; 0x8c: str w13, [x11]` -> `0x90`
      sym_steps 3
      subst hcur_eq
      apply with_cur_regs_ptsTo; intro rb_next stackSzNext
      refine Reaches.mono_pre ?_
        (phdr_scan_latch_at_0x90 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
          auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzNext libcBs sysinfoDq sysinfoBs
          rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hbuiltin_bound
          hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum (cs_of_mk hcs)
          rfl rfl rfl rfl rfl rfl ih)
      sep_cancel

/-- Program-header scan loop (`static_init_tls + 0x38 .. +0x9c`) by strong induction on remaining
    header count `rem`. -/
private theorem phdr_scan_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 : MachineRegs)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (tlsSize : BitVec 64) (memBs : List (BitVec 8)) (libcDq : Dfrac)
      (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x178 (.sym "__copy_tls" false))
        ctx (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x17c (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    ∀ (rem idx : Nat), 1 ≤ rem → idx + rem = phnum.toNat →
      ∀ (rb : MachineRegs) (stackSzCur : List (BitVec 8)),
        CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } rb →
        rb.x8 = 0#64 →
        rb.x10 = BitVec.ofNat 64 rem →
        rb.x11 = Arm64.Obj.pageOf (pl.symAddr "__default_stacksize") →
        rb.x14 = 56#64 →
        rb.x18 = phdrAddr + BitVec.ofNat 64 (56 * idx) →
        stackSzCur.length = default_stacksizeAtom.size →
        Reaches onExit (pl.atomAddr init_tlsAtom.id + 0x38#64)
          (ctx ∗ regsOwn rb ∗
            StackBelow (rb0.sp - 16#64) 48 ∗
            ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x30) ∗
            ptsToUninit ((rb0.sp - 16#64) + 8#64) 8 ∗
            ptsTo rb0.x0 auxDq auxBytes ∗
            ptsTo phdrAddr phdrDq phdrBytes ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
            ptsTo (pl.symAddr "__libc") .full libcBs ∗
            ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
            BssDataAtomInit main_tlsAtom pl ∗
            BssDataAtomInit builtin_tlsAtom pl ∗
            tpidrOwn .full oldTp)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗
            ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp 64 ∗
              (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
                stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx hrem_pos hsum rb stackSzCur hcs hx8 hx10 hx11 hx14 hx18 hstack_len
    have ih' := fun rem' idx' hlt => ih rem' hlt idx'
    have _ := hcode
    have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * idx) 56).length = 56 :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [ptsTo_split_slice (base := phdrAddr) (dq := phdrDq) (fullBs := phdrBytes)
        (off := 56 * idx) (width := 56) (by omega) (by omega)]
    generalize hcur_eq : phdrAddr + BitVec.ofNat 64 (56 * idx) = curPhdr at hx18 ⊢
    -- `0x38: ldr w0, [x18]; 0x3c: cmp w0, #6`, stopping at `0x40: b.ne 0x50`
    have hpre18 : regsOwn rb = regsOwn { rb with x18 := curPhdr } := by
      rw [← hx18]
    rw [hpre18]
    sym_steps 2
    rw [readSlice4_curPhdr_eq_leBytes32 (bs := phdrBytes) (off := 56 * idx) (by omega),
        word32OfBytesLE_leBytes32]
    sym_branch hb6
    · -- `p_type ≠ PT_PHDR` (`0x50: cbz x15, 0x68`)
      sym_branch hdyn0
      · -- `_DYNAMIC == 0` -> `0x68`
        subst hcur_eq
        apply with_cur_regs; intro rb_next
        refine Reaches.mono_pre ?_
          (phdr_scan_at_0x68 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
            auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
            rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hno_tls
            hbuiltin_bound hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum
            (cs_of_mk hcs) rfl hx8 hx10 hx11 hx14 rfl hstack_len ih')
        sep_cancel
      · -- `_DYNAMIC ≠ 0`: `0x54: cmp w0, #2`, stopping at `0x58: b.ne 0x68`
        sym_step
        sym_branch hb2
        · -- `p_type ≠ PT_DYNAMIC` -> `0x68`
          subst hcur_eq
          apply with_cur_regs; intro rb_next
          refine Reaches.mono_pre ?_
            (phdr_scan_at_0x68 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
              auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
              rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hno_tls
              hbuiltin_bound hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum
              (cs_of_mk hcs) rfl hx8 hx10 hx11 hx14 rfl hstack_len ih')
          sep_cancel
        · -- `p_type = PT_DYNAMIC`: `0x5c: ldr x9, [x18, #0x10]; 0x60: sub x9, x15, x9; 0x64: b 0x90`
          sym_steps 3
          subst hcur_eq
          apply with_cur_regs; intro rb_next
          refine Reaches.mono_pre ?_
            (phdr_scan_latch_at_0x90 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
              auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
              rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hbuiltin_bound
              hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum
              (cs_of_mk hcs) hx8 hx10 hx11 hx14 rfl hstack_len ih')
          sep_cancel
    · -- `p_type = PT_PHDR`: `0x44: ldr x9, [x18, #0x10]; 0x48: sub x9, x12, x9; 0x4c: b 0x90`
      sym_steps 3
      subst hcur_eq
      apply with_cur_regs; intro rb_next
      refine Reaches.mono_pre ?_
        (phdr_scan_latch_at_0x90 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
          auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
          rem idx hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hbuiltin_bound
          hlibc_len hlibc16 hlibc40 hsys_len hrem_pos hsum
          (cs_of_mk hcs) hx8 hx10 hx11 hx14 rfl hstack_len ih')
      sep_cancel

/-- General `init_tlsAtom` (`static_init_tls` / `__init_tls`) contract parameterized over any
    persistent context `ctx`. -/
theorem static_init_tls_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_DYNAMIC" true))
    (hcopy : ∀ (tlsSize : BitVec 64) (memBs : List (BitVec 8)) (libcDq : Dfrac)
      (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x178 (.sym "__copy_tls" false))
        ctx (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x17c (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs)) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id) ctx
      (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
        stackSzBs libcBs sysinfoDq sysinfoBs) := by
  have _ := hcode
  have _ := hgot
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [staticInitTlsSpec]
  apply Reaches.assert_pure
    (φ := 48 ≤ auxBytes.length ∧
      rb0.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
      sysinfoBs.length = sysinfoAtom.size)
    (by sep_cancel)
  rintro ⟨haux_len, _, haux24, haux32, haux40, hphdr_len, hphdr_bound, hno_tls,
    hbuiltin_bound, hstack_len, hlibc_len, hlibc16, hlibc40, hsys_len⟩
  have _ : stackSzBs.length = 4 := hstack_len
  have hcs_sp : CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64 } { rb0 with sp := rb0.sp - 16#64 } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym_stack_alloc 16
  -- `0x00: str x30, [sp, #-0x10]!`; `0x04: ldr x10, [x0, #0x28]`, stopping at `0x08: cbz x10, 0xd8`
  sym_steps 2
  rw [readSlice8_eq_leBytes64_word64 (bs := auxBytes) (off := 40) (by omega),
      word64OfBytesLE_leBytes64, haux40]
  sym_branch hphnum0
  · -- `phnum == 0`: jumps directly to `0xd8`
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (static_init_tls_tail_at_0xd8 onExit pl ctx rb0 rb_next oldTp phdrAddr phnum
        auxDq auxBytes phdrDq phdrBytes stackSzBs stackSzBs libcBs sysinfoDq sysinfoBs
        hcode hcopy hinit_tp hsp0 hsp_bound (cs_of_mk hcs_sp)
        hbuiltin_bound hstack_len hlibc_len hlibc16 hlibc40 hsys_len)
    sep_cancel
  · -- `phnum ≠ 0`: `0x0c .. 0x34` (11 instructions), landing at `0x38`
    have hphnum_ne : phnum ≠ 0#64 := beq_eq_false_iff_ne.mp hphnum0
    have hphnum_pos : 1 ≤ phnum.toNat := by
      rcases Nat.eq_zero_or_pos phnum.toNat with hz | hpos
      · exact absurd (BitVec.eq_of_toNat_eq hz) hphnum_ne
      · exact hpos
    sym_steps 11
    rw [readSlice16_eq_leBytes64_pair (bs := auxBytes) (off := 24) (by omega),
        haux24, haux32]
    simp only [word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
      word64OfBytesLE_leBytes64]
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (phdr_scan_loop onExit pl ctx rb0 oldTp phdrAddr phnum
        auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs sysinfoDq sysinfoBs
        hcode hcopy hinit_tp hsp0 hsp_bound hphdr_len hphdr_bound hno_tls
        hbuiltin_bound hlibc_len hlibc16 hlibc40 hsys_len
        phnum.toNat 0 hphnum_pos (Nat.zero_add phnum.toNat) rb_next stackSzBs
        (cs_of_mk hcs_sp) rfl
        (by
          dsimp only [rb_next]
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
        rfl rfl
        (by
          dsimp only [rb_next]
          exact (BitVec.add_zero phdrAddr).symm)
        hstack_len)
    sep_cancel

/-- Concrete `init_tlsAtom` (`static_init_tls`) contract against `copy_tlsAtom`, `init_tpAtom`,
    `set_thread_areaAtom`, and `GotSlotFrozen pl (.sym "_DYNAMIC" true)`. -/
theorem static_init_tls_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x178 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x17c = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.atomAddr init_tlsAtom.id)
      (CodeAtomLoaded init_tlsAtom pl ∗
        CodeAtomLoaded copy_tlsAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗
        CodeAtomLoaded set_thread_areaAtom pl ∗
        GotSlotFrozen pl (.sym "_DYNAMIC" true))
      (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
        stackSzBs libcBs sysinfoDq sysinfoBs) := by
  apply static_init_tls_ok_of_ctx onExit pl
    (CodeAtomLoaded init_tlsAtom pl ∗
      CodeAtomLoaded copy_tlsAtom pl ∗
      CodeAtomLoaded init_tpAtom pl ∗
      CodeAtomLoaded set_thread_areaAtom pl ∗
      GotSlotFrozen pl (.sym "_DYNAMIC" true))
    oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs sysinfoDq sysinfoBs
  · exact sepConj_elim_left _ _
  · exact Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (sepConj_elim_right _ _)))
  · intro tlsSize memBs libcDq libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_copy]
    exact AbiCallOk.mono_ctx
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
      (copy_tls_zero_sym_ok tlsSize memBs libcDq libcBs' hsym_copy)
  · intro tdBs libcBs'
    rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_init_tp]
    exact AbiCallOk.mono_ctx
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (sepConj_mono (Entails.rfl) (sepConj_elim_left _ _))))
      (init_tp_sym_ok oldTp tdBs libcBs' sysinfoDq sysinfoBs hsym_init_tp hsym_set_tp hven_set_tp)

@[fn_spec "__init_tls"]
theorem init_tls_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (oldTp phdrAddr phnum : BitVec 64)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hsym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id)
    (hsym_copy : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hsym_init_tp : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id)
    (hsym_set_tp : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id)
    (hven_copy : pl.veneerAt init_tlsAtom.id 0x178 = none)
    (hven_init_tp : pl.veneerAt init_tlsAtom.id 0x17c = none)
    (hven_set_tp : pl.veneerAt init_tpAtom.id 0x0c = none) :
    AbiCallOk onExit (pl.symAddr "__init_tls")
      (CodeAtomLoaded init_tlsAtom pl ∗
        CodeAtomLoaded copy_tlsAtom pl ∗
        CodeAtomLoaded init_tpAtom pl ∗
        CodeAtomLoaded set_thread_areaAtom pl ∗
        GotSlotFrozen pl (.sym "_DYNAMIC" true))
      (staticInitTlsSpec pl oldTp phdrAddr phnum auxDq auxBytes phdrDq phdrBytes
        stackSzBs libcBs sysinfoDq sysinfoBs) := by
  rw [hsym]
  exact static_init_tls_atom_ok onExit pl oldTp phdrAddr phnum
    auxDq auxBytes phdrDq phdrBytes stackSzBs libcBs sysinfoDq sysinfoBs
    hsym_copy hsym_init_tp hsym_set_tp hven_copy hven_init_tp hven_set_tp

end VerifiedLibraries.Musl

end
