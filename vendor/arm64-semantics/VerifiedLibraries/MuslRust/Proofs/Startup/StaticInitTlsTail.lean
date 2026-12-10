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
public import VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitTp

/-!
# MuslRust `static_init_tls` Spec & Tail Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTlsTail`)

Defines `staticInitTlsLibcSetup`, `staticInitTlsLibcOut`, and `staticInitTlsRustSpec` (`stackNeed := 96`),
and proves the post-scan tail (`+0xb0 .. +0x1a0`) of `init_tlsAtom` (`static_init_tls` / `__init_tls`):
populating `main_tls`, writing `tls_head`/`tls_size`/`tls_align`/`tls_cnt` into `__libc`, taking the
static `builtin_tls` (`0x140 ≤ 0x150`) fast path (`0` `mmap` syscalls), and invoking `__copy_tls`
followed by `__init_tp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `struct __libc` byte image after `static_init_tls` writes `tls_head = mainTlsAddr` (`+0x10`),
    `tls_cnt = 1` (`+0x28`), and `(tls_size = 0x140, tls_align = 8)` (`+0x18..0x28`). -/
def staticInitTlsLibcSetup (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice
    (AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr))
      0x28 (leBytes64 1#64))
    0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)

/-- `struct __libc` byte image after `static_init_tls` + `__init_tp` (`can_do_threads = 1` at `+0x0`). -/
def staticInitTlsLibcOut (mainTlsAddr : BitVec 64) (libcBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0 [1#8]

theorem staticInitTlsLibcSetup_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcSetup mainTlsAddr libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcSetup
  have hcsz : libcAtom.size = 104 := rfl
  have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hlen, hcsz, AtomSep.Pure.leBytes64_length]; decide), hlen, hcsz]
  have h2 :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)) 0x28 (leBytes64 1#64)).length = 104 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  rw [AtomSep.Pure.writeSlice_length
    (by rw [h2, List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide), h2, hcsz]

theorem staticInitTlsLibcOut_length (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    (staticInitTlsLibcOut mainTlsAddr libcBs).length = libcAtom.size := by
  unfold staticInitTlsLibcOut
  have hs := staticInitTlsLibcSetup_length mainTlsAddr hlen
  have hcsz : libcAtom.size = 104 := rfl
  rw [AtomSep.Pure.writeSlice_length (by rw [hs, hcsz]; decide), hs]

/-- Fields `+0x02..0x04` (`secure`, `need_locks`), `+0x08..0x10` (`auxv`), and `+0x30..0x38`
    (`page_size`) of `__libc` are preserved untouched across `static_init_tls`. -/
theorem staticInitTlsLibcOut_disjoint_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 2 2 =
      AtomSep.Pure.readSlice libcBs 2 2 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 8 8 =
      AtomSep.Pure.readSlice libcBs 8 8 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcOut mainTlsAddr libcBs) 0x30 8 =
      AtomSep.Pure.readSlice libcBs 0x30 8 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hs3 : s3.length = 104 := staticInitTlsLibcSetup_length mainTlsAddr hlen
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  unfold staticInitTlsLibcOut staticInitTlsLibcSetup
  change AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 2 2 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 8 8 = _ ∧
    AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice s3 0 [1#8]) 0x30 8 = _
  refine ⟨?_, ?_, ?_⟩
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
  · rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs3]; decide) (by decide)]
    dsimp only [s3]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]; rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]

/-- AAPCS64 contract for `static_init_tls(aux)` (`__init_tls`, `stackNeed := 96`) on a static
    `MuslRust` binary with unique `PT_TLS` header at `tlsIdx < phnum.toNat` (`filesz = 48`,
    `memsz = 80`, `align = 8`). -/
@[expose] def staticInitTlsRustSpec (pl : LinkPlacement)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜48 ≤ auxBytes.length ∧
      rb.x0.toNat + auxBytes.length ≤ 2 ^ 64 ∧
      word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
      word64OfBytesLE auxBytes 0x20 = 56#64 ∧
      word64OfBytesLE auxBytes 0x28 = phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum.toNat ∧
      phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
      tlsIdx < phnum.toNat ∧
      (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum.toNat, (word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size⌝ ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
    ptsTo (pl.symAddr "__libc") .full libcBs ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
    BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl ∗
    tpidrOwn .full oldTp
  post := fun rb _ =>
    let tp := Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo rb.x0 auxDq auxBytes ∗
    ptsTo phdrAddr phdrDq phdrBytes ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    (∃ₛ stackSzOut,
      ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
    ptsTo (pl.symAddr "__libc") .full
      (staticInitTlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs) ∗
    ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs

#derive_abi_frames staticInitTlsRustSpec

/-! ## Shared Internal Helpers for `StaticInitTls` -/

namespace StaticInitTlsInternal

theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem ofNat64_succ_sub_one (n : Nat) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  rw [← ofNat64_add n 1]
  exact BitVec.add_sub_cancel _ _

theorem ofNat64_succ_ne_zero {n : Nat} (hlt : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro h
  have ht := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at ht
  change n + 1 = 0 at ht
  omega

theorem readSlice8_eq_leBytes64_word64 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 8 ≤ bs.length) :
    AtomSep.Pure.readSlice bs off 8 = leBytes64 (word64OfBytesLE bs off) :=
  (AtomSep.Pure.leBytes64_word64OfBytesLE hbnd).symm

theorem readSlice4_curPhdr_eq_leBytes32 {bs : List (BitVec 8)} {off : Nat}
    (hbnd : off + 56 ≤ bs.length) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 56) 0 4 =
      leBytes32 (word32OfBytesLE bs off) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_zero, List.take_take, show min 4 56 = 4 from rfl]
  exact (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm

theorem readSlice8_curPhdr_eq_leBytes64 {bs : List (BitVec 8)} {off sub : Nat}
    (hsub : sub + 8 ≤ 56) (hbnd : off + 56 ≤ bs.length) :
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice bs off 56) sub 8 =
      leBytes64 (word64OfBytesLE bs (off + sub)) := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.drop_drop, List.take_take, show min 8 (56 - sub) = 8 by omega]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by omega)).symm

theorem recombine_phdr_slice (phdrAddr : BitVec 64) (phdrDq : Dfrac)
    (phdrBytes : List (BitVec 8)) (off : Nat)
    (hbnd : off + 56 ≤ phdrBytes.length)
    (hlen64 : phdrBytes.length ≤ 2 ^ 64) :
    (ptsTo phdrAddr phdrDq (phdrBytes.take off) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 off) phdrDq (AtomSep.Pure.readSlice phdrBytes off 56) ∗
      ptsTo (phdrAddr + BitVec.ofNat 64 (off + 56)) phdrDq (phdrBytes.drop (off + 56))) =
      ptsTo phdrAddr phdrDq phdrBytes :=
  (ptsTo_split_slice hbnd hlen64).symm

theorem truncate32_zeroExtend64 (w : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 w) = w := by
  change BitVec.setWidth 32 (BitVec.setWidth 64 w) = w
  rw [BitVec.setWidth_setWidth_of_le w (by decide), BitVec.setWidth_eq]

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

private theorem size_pad_sub_zero {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (0#64 - (0x50#64 + tdataVaddr)) &&& 7#64 = 0#64 := by
  rw [BitVec.zero_sub]
  exact Pure.staticInitTls_size_pad_zero halign

private theorem offset_mask_zero_7 {tdataVaddr : BitVec 64} (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& 7#64 = 0#64 :=
  Pure.staticInitTls_offset_mask_zero halign

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem writeSlices_six_words {b0 b1 b2 b3 b4 b5 : List (BitVec 8)}
    (h0 : b0.length = 8) (h1 : b1.length = 8) (h2 : b2.length = 8)
    (h3 : b3.length = 8) (h4 : b4.length = 8) (h5 : b5.length = 8) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2))
          32 b4)
        24 b3)
      40 b5 =
      b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
  have hs1 :
      AtomSep.Pure.writeSlice (b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0) 8 (b1 ++ b2) =
        b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b0 ++ b0 ++ b0 ++ b0 ++ b0 = b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) by simp [List.append_assoc],
        take_append_exact h0,
        show b0 ++ (b0 ++ b0 ++ b0 ++ b0 ++ b0) = (b0 ++ b0 ++ b0) ++ (b0 ++ b0 ++ b0) by simp [List.append_assoc],
        show 8 + (b1 ++ b2).length = 24 by simp [h1, h2],
        drop_append_exact (by simp [h0] : (b0 ++ b0 ++ b0).length = 24)]
    simp only [List.append_assoc]
  have hs2 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0) 32 b4 =
        b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b0 ++ b0 = (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32),
        show (b0 ++ b1 ++ b2 ++ b0) ++ (b0 ++ b0) = (b0 ++ b1 ++ b2 ++ b0 ++ b0) ++ b0 by simp [List.append_assoc],
        show 32 + b4.length = 40 by simp [h4],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0 ++ b0).length = 40)]
  have hs3 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0) 24 b3 =
        b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0 := by
    unfold AtomSep.Pure.writeSlice
    rw [show b0 ++ b1 ++ b2 ++ b0 ++ b4 ++ b0 = (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) by simp [List.append_assoc],
        take_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2).length = 24),
        show (b0 ++ b1 ++ b2) ++ (b0 ++ b4 ++ b0) = (b0 ++ b1 ++ b2 ++ b0) ++ (b4 ++ b0) by simp [List.append_assoc],
        show 24 + b3.length = 32 by simp [h3],
        drop_append_exact (by simp [h0, h1, h2] : (b0 ++ b1 ++ b2 ++ b0).length = 32)]
    simp only [List.append_assoc]
  have hs4 :
      AtomSep.Pure.writeSlice (b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b0) 40 b5 =
        b0 ++ b1 ++ b2 ++ b3 ++ b4 ++ b5 := by
    unfold AtomSep.Pure.writeSlice
    rw [take_append_exact (by simp [h0, h1, h2, h3, h4] : (b0 ++ b1 ++ b2 ++ b3 ++ b4).length = 40),
        show 40 + b5.length = 48 by simp [h5],
        List.drop_eq_nil_of_le (by simp [h0, h1, h2, h3, h4]),
        List.append_nil]
  rw [hs1, hs2, hs3, hs4]

private theorem writeSlices_mainTls_eq (tdataVaddr : BitVec 64) :
    AtomSep.Pure.writeSlice
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
            (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
          32 (leBytes64 8#64))
        24 (leBytes64 0x50#64))
      40 (leBytes64 0x10#64) =
      mainTlsModuleBytes tdataVaddr := by
  have hrep48 :
      List.replicate 48 0#8 =
        leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
          leBytes64 0#64 ++ leBytes64 0#64 ++ leBytes64 0#64 := by decide
  rw [hrep48, mainTlsModuleBytes_def]
  exact writeSlices_six_words
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
    (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)

private theorem staticInitTlsLibcSetup_slices (mainTlsAddr : BitVec 64) {libcBs : List (BitVec 8)}
    (hlen : libcBs.length = libcAtom.size) :
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x10 16 =
      leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x20 8 = leBytes64 8#64 ∧
    AtomSep.Pure.readSlice (staticInitTlsLibcSetup mainTlsAddr libcBs) 0x28 8 = leBytes64 1#64 := by
  have hlen' : libcBs.length = 104 := hlen
  let s1 := AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 mainTlsAddr)
  let s2 := AtomSep.Pure.writeSlice s1 0x28 (leBytes64 1#64)
  let s3 := AtomSep.Pure.writeSlice s2 0x18 (leBytes64 0x140#64 ++ leBytes64 8#64)
  have hs1 : s1.length = 104 := by
    dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide), hlen']
  have hs2 : s2.length = 104 := by
    dsimp only [s2]; rw [AtomSep.Pure.writeSlice_length (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide), hs1]
  have hp16 : (leBytes64 0x140#64 ++ leBytes64 8#64).length = 16 := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
  have hsplit16 : AtomSep.Pure.readSlice s3 0x10 16 =
      AtomSep.Pure.readSlice s3 0x10 8 ++ AtomSep.Pure.readSlice s3 0x18 8 := by
    unfold AtomSep.Pure.readSlice
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr10 : AtomSep.Pure.readSlice s3 0x10 8 = leBytes64 mainTlsAddr := by
    dsimp only [s3]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide) (by rw [AtomSep.Pure.leBytes64_length]; omega)]
    dsimp only [s1]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := libcBs) (off := 0x10)
      (patch := leBytes64 mainTlsAddr) (by rw [hlen', AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hsame
    exact hsame
  have hr18_16 : AtomSep.Pure.readSlice s3 0x18 16 = leBytes64 0x140#64 ++ leBytes64 8#64 := by
    dsimp only [s3]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s2) (off := 0x18)
      (patch := leBytes64 0x140#64 ++ leBytes64 8#64) (by rw [hs2, hp16]; decide)
    rw [hp16] at hsame
    exact hsame
  have hr18_split : AtomSep.Pure.readSlice s3 0x18 16 =
      AtomSep.Pure.readSlice s3 0x18 8 ++ AtomSep.Pure.readSlice s3 0x20 8 := by
    unfold AtomSep.Pure.readSlice
    rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add, List.drop_drop]
  have hr18 : AtomSep.Pure.readSlice s3 0x18 8 = leBytes64 0x140#64 := by
    have ht := congrArg (List.take 8) hr18_16
    rw [hr18_split, take_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        staticInitTlsLibcSetup_length mainTlsAddr hlen]; decide)),
      take_append_exact (AtomSep.Pure.leBytes64_length _)] at ht
    exact ht
  have hr20 : AtomSep.Pure.readSlice s3 0x20 8 = leBytes64 8#64 := by
    have hd := congrArg (List.drop 8) hr18_16
    rw [hr18_split, drop_append_exact (by
      unfold AtomSep.Pure.readSlice
      exact List.length_take_of_le (by rw [List.length_drop, show s3.length = 104 from
        staticInitTlsLibcSetup_length mainTlsAddr hlen]; decide)),
      drop_append_exact (AtomSep.Pure.leBytes64_length _)] at hd
    exact hd
  have hr28 : AtomSep.Pure.readSlice s3 0x28 8 = leBytes64 1#64 := by
    dsimp only [s3]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hs2, hp16]; decide) (by rw [hp16]; omega)]
    dsimp only [s2]
    have hsame := AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 0x28)
      (patch := leBytes64 1#64) (by rw [hs1, AtomSep.Pure.leBytes64_length]; decide)
    rw [AtomSep.Pure.leBytes64_length] at hsame
    exact hsame
  change AtomSep.Pure.readSlice s3 0x10 16 = _ ∧
    AtomSep.Pure.readSlice s3 0x20 8 = _ ∧
    AtomSep.Pure.readSlice s3 0x28 8 = _
  rw [hsplit16, hr10, hr18]
  exact ⟨rfl, hr20, hr28⟩

abbrev StaticTlsFramePreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with sp := rb0.sp - 16#64, x29 := rb.x29 } rb

theorem framePreserved_of_mk {rb0 rb : MachineRegs}
    (hcs : StaticTlsFramePreserved rb0 rb)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x29 x30 : BitVec 64}
    {pstate : PState} {fpsr : BitVec 32} :
    StaticTlsFramePreserved rb0
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        rb.x19 rb.x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 x29
        x30 rb.sp pstate fpsr
        (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5
          rb.simd.v6 rb.simd.v7 rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12
          rb.simd.v13 rb.simd.v14 rb.simd.v15 rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19
          rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23 rb.simd.v24 rb.simd.v25 rb.simd.v26
          rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)) :=
  ⟨hcs.x19_eq, hcs.x20_eq, hcs.x21_eq, hcs.x22_eq, hcs.x23_eq, hcs.x24_eq, hcs.x25_eq,
   hcs.x26_eq, hcs.x27_eq, hcs.x28_eq, rfl, hcs.sp_eq,
   hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩

theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := h

theorem with_cur_regs_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (h : let r := rb; let b := bs; Reaches onExit pc (ctx ∗ regsOwn r ∗ ptsTo addr dq b ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ rest) post := h

/-! ## Tail (`0xb0 .. 0x1a0`): `main_tls` Setup, `tls_size = 0x140`, `__copy_tls`, & `__init_tp` -/

private theorem static_init_tls_at_0xec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hf : StaticTlsFramePreserved rb0 rb)
    (hx2 : rb.x2 = Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId))
    (hx3 : rb.x3 = tdataVaddr)
    (hx4 : rb.x4 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hx5 : rb.x5 = 8#64)
    (hx6 : rb.x6 = 0x50#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48)
    (hmain_ne : pl.atomAddr main_tlsAtom.id ≠ 0#64)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xec#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id)))
            0x28 (leBytes64 1#64)) ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        ptsTo (pl.atomAddr main_tlsAtom.id) .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
              (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
            32 (leBytes64 8#64)) ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 96 ∗
          (staticInitTlsRustSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
            auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have _ := hsp0
  have _ := hsp_bound
  have _ := hstack_len
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hlibc_cur_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id)))
        0x28 (leBytes64 1#64)).length = 104 := by
    have h1 : (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtom.id))).length = 104 := by
      rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  have hmain_cur_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
          (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
        32 (leBytes64 8#64)).length = 48 := by
    have h1 :
        (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
          (leBytes64 tdataVaddr ++ leBytes64 0x30#64)).length = 48 := by
      rw [AtomSep.Pure.writeSlice_length
        (by rw [List.length_replicate, List.length_append, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes64_length]; decide), List.length_replicate]
    rw [AtomSep.Pure.writeSlice_length (by rw [h1, AtomSep.Pure.leBytes64_length]; decide), h1]
  have hmain_cur3_len :
      (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
            (leBytes64 tdataVaddr ++ leBytes64 0x30#64))
          32 (leBytes64 8#64))
        24 (leBytes64 0x50#64)).length = 48 := by
    rw [AtomSep.Pure.writeSlice_length (by rw [hmain_cur_len, AtomSep.Pure.leBytes64_length]; decide), hmain_cur_len]
  unfold StaticTlsFramePreserved at hf
  have hsp_cur : rb.sp = rb0.sp - 16#64 := hf.sp_eq
  have hregs :
      regsOwn rb =
        regsOwn
          { rb with
            x2 := Arm64.Obj.pageOf (pl.atomAddr main_tlsAtomId),
            x3 := tdataVaddr,
            x4 := Arm64.Obj.pageOf (pl.symAddr "__libc"),
            x5 := 8#64, x6 := 0x50#64, sp := rb0.sp - 16#64 } := by
    rw [← hx2, ← hx3, ← hx4, ← hx5, ← hx6, ← hsp_cur]
  rw [hregs]
  dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom] at hlibc_cur_len ⊢
  sym_steps 9
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of,
    size_pad_sub_zero htdata_align,
    offset_mask_zero_7 htdata_align,
    BitVec.zero_add]
  sym_steps 6
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps
  rw [writeSlices_mainTls_eq tdataVaddr]
  have hsetup_fold :
      AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice
          (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId)))
          0x28 (leBytes64 1#64))
        0x18 (leBytes64 0x140#64 ++ leBytes64 8#64) =
      staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs := rfl
  rw [hsetup_fold]
  have hsetup_len := staticInitTlsLibcSetup_length (pl.atomAddr main_tlsAtom.id) hlibc_len
  have ⟨hs10, hs20, hs28⟩ := staticInitTlsLibcSetup_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  have htdata_le : tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by omega
  have hcopy_pre :
      (pl.atomAddr builtin_tlsAtomId).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      tdataVaddr.toNat ≤ 2 ^ 64 - 48 ∧
      tdataBytes.length = 48 ∧
      (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs).length = libcAtom.size ∧
      AtomSep.Pure.readSlice (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x10 16 =
        leBytes64 (pl.atomAddr main_tlsAtom.id) ++ leBytes64 0x140#64 ∧
      AtomSep.Pure.readSlice (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x20 8 =
        leBytes64 8#64 ∧
      AtomSep.Pure.readSlice (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0x28 8 =
        leBytes64 1#64 :=
    ⟨hbuiltin_bound, hmain_ne, htdata_le, htdata_len, hsetup_len, hs10, hs20, hs28⟩
  sym_call (hcopy (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
  apply Reaches.assert_pure
    (φ := rb_ret.x0 = Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) ∧
      (Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtomId) =
        Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId) + 0xc8#64 ∧
      (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtomId)).toNat % 8 = 0)
    (by sep_cancel)
  rintro ⟨hx0_td, htd_bound, htp_eq_td, htp_mod8⟩
  have htd_len : (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId)).length = Pure.pthreadPrefixBytes :=
    copyTlsRustTdBs_length _
  have hinit_pre :
      (Pure.copyTlsTd8 (pl.atomAddr builtin_tlsAtomId)).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId)).length = Pure.pthreadPrefixBytes ∧
      (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs).length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size :=
    ⟨htd_bound, htd_len, hsetup_len, hsys_len⟩
  conv => arg 3; rw [hx0_td]
  sym_call (hinit_tp
    (copyTlsRustTdBs (pl.atomAddr builtin_tlsAtomId))
    (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs))
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_cancel)
  intro hx0_zero
  conv => arg 3; rw [hx0_zero, ← htp_eq_td]
  sym_steps 2
  sym_stack_free
  sep_apply pack_stacksize_out
  have hout_fold :
      AtomSep.Pure.writeSlice (staticInitTlsLibcSetup (pl.atomAddr main_tlsAtom.id) libcBs) 0 [1#8] =
        staticInitTlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs := rfl
  rw [hout_fold]
  dsimp only [staticInitTlsRustSpec]
  sym_ret

theorem static_init_tls_at_0xb0
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb0 rb : MachineRegs)
    (oldTp phdrAddr phnum tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (auxDq : Dfrac) (auxBytes : List (BitVec 8))
    (phdrDq : Dfrac) (phdrBytes : List (BitVec 8))
    (tdataDq : Dfrac) (tdataBytes : List (BitVec 8))
    (stackSzBs stackSzCur libcBs : List (BitVec 8))
    (sysinfoDq : Dfrac) (sysinfoBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded init_tlsAtom pl)
    (hcopy : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x190 (.sym "__copy_tls" false))
        ctx (copyTlsRustSpec pl (pl.atomAddr main_tlsAtom.id) tdataVaddr
          .full tdataDq .full tdataBytes libcBs'))
    (hinit_tp : ∀ (tdBs libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.callTarget init_tlsAtom.id 0x194 (.sym "__init_tp" false))
        ctx (initTpSpec pl oldTp tdBs libcBs' sysinfoDq sysinfoBs))
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp_bound : 16 ≤ rb0.sp.toNat)
    (hf : StaticTlsFramePreserved rb0 rb)
    (hx3 : rb.x3 = 0#64)
    (hx6 : rb.x6 = phdrAddr + BitVec.ofNat 64 (56 * tlsIdx))
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum.toNat)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum.toNat)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48)
    (hmain_ne : pl.atomAddr main_tlsAtom.id ≠ 0#64)
    (hbuiltin_bound : (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64)
    (hstack_len : stackSzCur.length = default_stacksizeAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size) :
    Reaches onExit (pl.atomAddr init_tlsAtom.id + 0xb0#64)
      (ctx ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 16#64) 80 ∗
        ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo rb0.x0 auxDq auxBytes ∗
        ptsTo phdrAddr phdrDq phdrBytes ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzCur ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") sysinfoDq sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 96 ∗
          (staticInitTlsRustSpec pl oldTp phdrAddr phnum tdataVaddr tlsIdx
            auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
            stackSzBs libcBs sysinfoDq sysinfoBs).post rb0 rb') := by
  have _ := hcode
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have htls_ne_zero : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) ≠ 0#64 := by
    intro hz
    have ht := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at ht
    change phdrAddr.toNat + 56 * tlsIdx = 0 at ht
    omega
  have hcur_len : (AtomSep.Pure.readSlice phdrBytes (56 * tlsIdx) 56).length = 56 :=
    AtomSep.Pure.readSlice_length (by omega)
  rw [ptsTo_split_slice (base := phdrAddr) (dq := phdrDq) (fullBs := phdrBytes)
      (off := 56 * tlsIdx) (width := 56) (by omega) (by omega)]
  generalize htls_eq : phdrAddr + BitVec.ofNat 64 (56 * tlsIdx) = tlsPhdr at hx6 htls_ne_zero ⊢
  have hregs : regsOwn rb = regsOwn { rb with x3 := 0#64, x6 := tlsPhdr } := by
    rw [← hx3, ← hx6]
  rw [hregs]
  dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]
  sym_steps 1
  sym_branch hcbz6
  · exfalso
    rw [beq_iff_eq] at hcbz6
    exact htls_ne_zero hcbz6
  · sym_steps 4
    simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
      AtomSep.Pure.pageOf_add_lo12Of]
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x10)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_vaddr]
    sym_steps 3
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x20)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_filesz]
    sym_steps 2
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x30)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_align]
    have hm1_len :
        (AtomSep.Pure.writeSlice (List.replicate 48 0#8) 8
          (leBytes64 tdataVaddr ++ leBytes64 0x30#64)).length = 48 := by
      rw [AtomSep.Pure.writeSlice_length
        (by rw [List.length_replicate, List.length_append, AtomSep.Pure.leBytes64_length,
          AtomSep.Pure.leBytes64_length]; decide), List.length_replicate]
    have hl1_len :
        (AtomSep.Pure.writeSlice libcBs 0x10 (leBytes64 (pl.atomAddr main_tlsAtomId))).length = 104 := by
      rw [AtomSep.Pure.writeSlice_length (by rw [hlibc_len', AtomSep.Pure.leBytes64_length]; decide), hlibc_len']
    sym_steps 3
    rw [readSlice8_curPhdr_eq_leBytes64 (bs := phdrBytes) (off := 56 * tlsIdx) (sub := 0x28)
        (by decide) (by omega), word64OfBytesLE_leBytes64, htls_memsz]
    sym_steps 1
    subst htls_eq
    sep_apply (Entails.of_eq (recombine_phdr_slice phdrAddr phdrDq phdrBytes (56 * tlsIdx) (by omega) (by omega)))
    rw [sepConj_left_comm]
    conv => arg 3; arg 2; rw [sepConj_left_comm]
    apply with_cur_regs; intro rb_next
    refine Reaches.mono_pre ?_
      (static_init_tls_at_0xec onExit pl ctx rb0 rb_next
        oldTp phdrAddr phnum tdataVaddr tlsIdx
        auxDq auxBytes phdrDq phdrBytes tdataDq tdataBytes
        stackSzBs stackSzCur libcBs sysinfoDq sysinfoBs
        hcode hcopy hinit_tp hsp0 hsp_bound (framePreserved_of_mk hf)
        rfl rfl rfl rfl rfl
        htdata_align htdata_bound htdata_len hmain_ne hbuiltin_bound
        hstack_len hlibc_len hsys_len)
    dsimp only [BssDataAtomInit, main_tlsAtom, builtin_tlsAtom]
    sep_cancel

end StaticInitTlsInternal

end VerifiedLibraries.MuslRust

end
