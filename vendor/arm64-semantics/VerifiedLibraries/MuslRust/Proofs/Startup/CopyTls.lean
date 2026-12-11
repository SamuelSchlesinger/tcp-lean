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

/-!
# MuslRust `__copy_tls` Non-Empty `PT_TLS` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.CopyTls`)

Verifies GCC-compiled `copy_tlsAtom` (`__copy_tls(mem)`, `stackNeed := 80`) for AArch64 Variant I
TLS with `PT_TLS` (`filesz = 48`, `memsz = 80`, `align = 8`) fitting in `builtin_tls` (`336` B):
- `__libc` holds `tls_head = mainTlsAddr ≠ 0`, `tls_size = 0x140#64`, `tls_align = 8#64`,
  `tls_cnt = 1#64`.
- `main_tls` (`48` B at `mainTlsAddr`) holds `{ next = 0, image = tdataVaddr, len = 48,
  size = 80, align = 8, offset = 16 }`.
- Executes 1 loop iteration: stores `tp + 0x10#64` into `dtv[1]` (`mem + 0x138#64`), invokes
  `memcpy(tp + 0x10#64, tdataVaddr, 48)` (parameterized over `memcpySpec` from `Contracts.lean`
  with zero dependency on `Proofs/Leaves/*`), loads `main_tls.next = 0`, exits the loop, stores
  `1#64` at `dtv[0]` (`mem + 0x130#64`) and `dtv` at `td + 0xc0`, and returns `x0 = td` exposing:
  1. `ptsTo td .full (copyTlsRustTdBs mem)` (`200`-byte `struct __pthread` for `__init_tp`), and
  2. `ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8)` (`80`-byte initialized TLS).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- `48`-byte serialized `struct tls_module` for `main_tls` (`next = 0`, `image = tdataVaddr`,
    `len = 0x30`, `size = 0x50`, `align = 8`, `offset = 0x10`). -/
def mainTlsModuleBytes (tdataVaddr : BitVec 64) : List (BitVec 8) :=
  leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 0x30#64 ++
    leBytes64 0x50#64 ++ leBytes64 8#64 ++ leBytes64 0x10#64

theorem mainTlsModuleBytes_def (tdataVaddr : BitVec 64) :
    mainTlsModuleBytes tdataVaddr =
      leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 0x30#64 ++
        leBytes64 0x50#64 ++ leBytes64 8#64 ++ leBytes64 0x10#64 := by
  unfold mainTlsModuleBytes
  rfl

@[simp] theorem mainTlsModuleBytes_length (tdataVaddr : BitVec 64) :
    (mainTlsModuleBytes tdataVaddr).length = 48 := by
  simp [mainTlsModuleBytes]

/-- `200`-byte `struct __pthread` slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` from
    zeroed `builtin_tls` (`td->dtv = mem + 0x130#64` stored at `+0xc0`, all other bytes `0#8`). -/
def copyTlsRustTdBs (mem : BitVec 64) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice (List.replicate 200 0#8) 192 (leBytes64 (Pure.copyTlsDtv1 mem))

@[simp] theorem copyTlsRustTdBs_length (mem : BitVec 64) :
    (copyTlsRustTdBs mem).length = Pure.pthreadPrefixBytes := by
  unfold copyTlsRustTdBs Pure.pthreadPrefixBytes
  rw [AtomSep.Pure.writeSlice_length
    (by rw [List.length_replicate, AtomSep.Pure.leBytes64_length]; decide)]
  exact List.length_replicate

/-- AAPCS64 contract for `__copy_tls(mem)` (`stackNeed := 80`) on zeroed `builtin_tls` (`336` B)
    with 1 `PT_TLS` module (`filesz = 48`, `memsz = 80`, `align = 8`). -/
@[expose] def copyTlsRustSpec (pl : LinkPlacement) (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      mainTlsAddr ≠ 0#64 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 16 = leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
      AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64⌝ ∗
    ptsTo rb.x0 .full (List.replicate Pure.builtinTlsBytes 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let td := Pure.copyTlsTd8 mem
    let tp := Pure.copyTlsTp8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      tp = td + 0xc8#64 ∧
      tp.toNat % 8 = 0⌝ ∗
    ptsTo td .full (copyTlsRustTdBs mem) ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
    ptsTo tdataVaddr tdataDq tdataBytes ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsRustSpec

private theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

private theorem replicate_add_eq (a b : Nat) (x : BitVec 8) :
    List.replicate (a + b) x = List.replicate a x ++ List.replicate b x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]

private theorem ptsTo_replicate_split {base : BitVec 64} (a b : Nat) (b0 : BitVec 8)
    (h64 : a + b ≤ 2 ^ 64) :
    ptsTo base .full (List.replicate (a + b) b0) =
      (ptsTo base .full (List.replicate a b0) ∗
        ptsTo (base + BitVec.ofNat 64 a) .full (List.replicate b b0)) := by
  rw [replicate_add_eq, ptsTo_append (by rw [List.length_replicate, List.length_replicate]; exact h64),
    List.length_replicate]

private theorem split_zero_builtin_for_copyTls (mem : BitVec 64) :
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    let tp := Pure.copyTlsTp8 mem
    let dtv := Pure.copyTlsDtv1 mem
    ptsTo mem .full (List.replicate Pure.builtinTlsBytes 0#8) =
      (ptsTo mem .full (List.replicate pad 0#8) ∗
        ptsTo td .full (List.replicate 200 0#8) ∗
        ptsTo tp .full (List.replicate 16 0#8) ∗
        ptsTo (tp + 0x10#64) .full (List.replicate 48 0#8) ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 32 0#8) ∗
        ptsTo (tp + 0x60#64) .full (List.replicate (8 - pad) 0#8) ∗
        ptsTo dtv .full (List.replicate 8 0#8) ∗
        ptsTo (dtv + 8#64) .full (List.replicate 8 0#8) ∗
        ptsTo (dtv + 16#64) .full (List.replicate 16 0#8)) := by
  have hpad_lt : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  have h336 : Pure.builtinTlsBytes =
      pad + (200 + (16 + (48 + (32 + ((8 - pad) + (8 + (8 + 16))))))) := by
    change 336 = pad + (200 + (16 + (48 + (32 + ((8 - pad) + (8 + (8 + 16)))))))
    omega
  have htd : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htp : Pure.copyTlsTd8 mem + BitVec.ofNat 64 200 = Pure.copyTlsTp8 mem := rfl
  have htp10 : Pure.copyTlsTp8 mem + BitVec.ofNat 64 16 = Pure.copyTlsTp8 mem + 0x10#64 := rfl
  have htp40 : (Pure.copyTlsTp8 mem + 0x10#64) + BitVec.ofNat 64 48 = Pure.copyTlsTp8 mem + 0x40#64 := by
    rw [BitVec.add_assoc]; rfl
  have htp60 : (Pure.copyTlsTp8 mem + 0x40#64) + BitVec.ofNat 64 32 = Pure.copyTlsTp8 mem + 0x60#64 := by
    rw [BitVec.add_assoc]; rfl
  have hdtv : (Pure.copyTlsTp8 mem + 0x60#64) + BitVec.ofNat 64 (8 - pad) = Pure.copyTlsDtv1 mem := by
    unfold Pure.copyTlsTp8 Pure.copyTlsDtv1
    rw [← htd]
    have hc8 : (0xc8#64 : BitVec 64) = BitVec.ofNat 64 200 := rfl
    have h60 : (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 := rfl
    have h130 : (0x130#64 : BitVec 64) = BitVec.ofNat 64 304 := rfl
    rw [hc8, h60, h130, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
        ofNat64_add 96 (8 - pad), ofNat64_add 200 (96 + (8 - pad)),
        ofNat64_add pad (200 + (96 + (8 - pad)))]
    have hsum : pad + (200 + (96 + (8 - pad))) = 304 := by omega
    rw [hsum]
  have hdtv8 : Pure.copyTlsDtv1 mem + BitVec.ofNat 64 8 = Pure.copyTlsDtv1 mem + 8#64 := rfl
  have hdtv16 : (Pure.copyTlsDtv1 mem + 8#64) + BitVec.ofNat 64 8 = Pure.copyTlsDtv1 mem + 16#64 := by
    rw [BitVec.add_assoc]; rfl
  dsimp only
  have h64 : 336 ≤ 2 ^ 64 := by decide
  rw [h336]
  rw [ptsTo_replicate_split pad _ 0#8 (by omega), htd]
  rw [ptsTo_replicate_split 200 _ 0#8 (by omega), htp]
  rw [ptsTo_replicate_split 16 _ 0#8 (by omega), htp10]
  rw [ptsTo_replicate_split 48 _ 0#8 (by omega), htp40]
  rw [ptsTo_replicate_split 32 _ 0#8 (by omega), htp60]
  rw [ptsTo_replicate_split (8 - pad) _ 0#8 (by omega), hdtv]
  rw [ptsTo_replicate_split 8 _ 0#8 (by omega), hdtv8]
  rw [ptsTo_replicate_split 8 16 0#8 (by omega), hdtv16]

private theorem merge_tls_block (tp : BitVec 64) (tdataBytes : List (BitVec 8))
    (hlen : tdataBytes.length = 48) :
    (ptsTo (tp + 0x10#64) .full tdataBytes ∗
      ptsTo (tp + 0x40#64) .full (List.replicate 32 0#8)) =
      ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) := by
  have haddr : (tp + 0x10#64) + BitVec.ofNat 64 tdataBytes.length = tp + 0x40#64 := by
    rw [hlen, BitVec.add_assoc]; rfl
  rw [← haddr, ← ptsTo_append (by rw [hlen, List.length_replicate]; decide)]

private theorem take_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).take n = xs := by
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

private theorem drop_append_exact {xs ys : List (BitVec 8)} {n : Nat} (h : xs.length = n) :
    (xs ++ ys).drop n = ys := by
  rw [List.drop_append_of_le_length (by omega), ← h, List.drop_length, List.nil_append]

private theorem readSlice_mainTls_0 (tdataVaddr : BitVec 64) :
    AtomSep.Pure.readSlice (mainTlsModuleBytes tdataVaddr) 0 8 = leBytes64 0#64 := by
  unfold mainTlsModuleBytes AtomSep.Pure.readSlice
  simp only [List.append_assoc, List.drop_zero]
  exact take_append_exact (AtomSep.Pure.leBytes64_length 0#64)

private theorem readSlice_mainTls_8 (tdataVaddr : BitVec 64) :
    AtomSep.Pure.readSlice (mainTlsModuleBytes tdataVaddr) 8 16 =
      leBytes64 tdataVaddr ++ leBytes64 0x30#64 := by
  unfold mainTlsModuleBytes AtomSep.Pure.readSlice
  simp only [List.append_assoc]
  rw [drop_append_exact (AtomSep.Pure.leBytes64_length 0#64), ← List.append_assoc]
  exact take_append_exact
    (by rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length])

private theorem readSlice_mainTls_40 (tdataVaddr : BitVec 64) :
    AtomSep.Pure.readSlice (mainTlsModuleBytes tdataVaddr) 0x28 8 = leBytes64 0x10#64 := by
  unfold mainTlsModuleBytes AtomSep.Pure.readSlice
  rw [drop_append_exact (by simp [AtomSep.Pure.leBytes64_length] :
    (leBytes64 0#64 ++ leBytes64 tdataVaddr ++ leBytes64 0x30#64 ++
      leBytes64 0x50#64 ++ leBytes64 8#64).length = 40)]
  exact List.take_of_length_le (by rw [AtomSep.Pure.leBytes64_length]; decide)

private theorem readSlice16_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  unfold AtomSep.Pure.readSlice
  exact List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])

private theorem x22_eq_copyTlsTd8 {c : BitVec 64} (hc : c = -0xc8#64) (mem : BitVec 64) :
    mem + (7#64 &&& (c - mem)) = Pure.copyTlsTd8 mem := by
  rw [hc]
  rfl

private theorem x21_eq_copyTlsTp8 {c : BitVec 64} (hc : c = -0xc8#64) (mem : BitVec 64) :
    (mem + (7#64 &&& (c - mem))) + 0xc8#64 = Pure.copyTlsTp8 mem := by
  rw [x22_eq_copyTlsTd8 hc]
  rfl

private abbrev CopyTlsFramePreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with
      sp := rb0.sp - 80#64,
      x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26, x29 := rb.x29 } rb

private theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := h

private theorem copy_tls_rust_epilogue_at_0x78 (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb rb_cur : MachineRegs)
    (mainTlsAddr tdataVaddr td tp dtv : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdBs tdataBytes libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hsp : rb.sp.toNat % 16 = 0)
    (hsp_bound : 80 ≤ rb.sp.toNat)
    (hf : CopyTlsFramePreserved rb rb_cur)
    (hx19 : rb_cur.x19 = mainTlsAddr)
    (hx22 : rb_cur.x22 = td)
    (hx23 : rb_cur.x23 = rb.x0)
    (hx24 : rb_cur.x24 = 0x130#64)
    (hx25 : rb_cur.x25 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hx26 : rb_cur.x26 = dtv)
    (htdBs_len : tdBs.length = 200)
    (htdata_len : tdataBytes.length = 48)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64)
    (htp_def : td + 0xc8#64 = tp)
    (hdtv_def : rb.x0 + 0x130#64 = dtv)
    (htd_bound : td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64)
    (htp_mod8 : tp.toNat % 8 = 0) :
    Reaches onExit (pl.atomAddr copy_tlsAtom.id + 0x78#64)
      (ctx ∗ regsOwn rb_cur ∗ StackBelow (rb.sp - 80#64) 0 ∗
        ptsTo (rb.sp - 80#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
        ptsTo ((rb.sp - 80#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
        ptsTo ((rb.sp - 80#64) + 16#64 + 16#64) .full (leBytes64 rb.x21 ++ leBytes64 rb.x22) ∗
        ptsTo ((rb.sp - 80#64) + 16#64 + 16#64 + 16#64) .full (leBytes64 rb.x23 ++ leBytes64 rb.x24) ∗
        ptsTo ((rb.sp - 80#64) + 64#64) .full (leBytes64 rb.x25 ++ leBytes64 rb.x26) ∗
        ptsTo td .full tdBs ∗
        ptsTo (tp + 0x10#64) .full tdataBytes ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 32 0#8) ∗
        ptsTo dtv .full (List.replicate 8 0#8) ∗
        ptsTo (dtv + 8#64) .full (leBytes64 (tp + 0x10#64)) ∗
        ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__libc") libcDq libcBs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 80 ∗
          ⌜rb'.x0 = td ∧
            td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧
            tp.toNat % 8 = 0⌝ ∗
          ptsTo td .full (AtomSep.Pure.writeSlice tdBs 192 (leBytes64 dtv)) ∗
          ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
          ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__libc") libcDq libcBs) := by
  have _ := hcode
  have _ := hsp
  have _ := htdBs_len
  have _ := htd_bound
  have _ := htp_mod8
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hmain_len : (mainTlsModuleBytes tdataVaddr).length = 48 := mainTlsModuleBytes_length tdataVaddr
  unfold CopyTlsFramePreserved at hf
  have hsp_eq : rb_cur.sp = rb.sp - 80#64 := hf.sp_eq
  have hregs :
      regsOwn rb_cur =
        regsOwn
          { rb_cur with
            x19 := mainTlsAddr, x22 := td, x23 := rb.x0, x24 := 0x130#64,
            x25 := Arm64.Obj.pageOf (pl.symAddr "__libc"), x26 := dtv, sp := rb.sp - 80#64 } := by
    rw [← hx19, ← hx22, ← hx23, ← hx24, ← hx25, ← hx26, ← hsp_eq]
  -- `0x78`: `ldr x19, [x19]` (`main_tls.next = 0#64`), `b 0x58`, `cbz x19, 0x80` taken, `0x80: add x25`
  rw [hregs]
  sym_steps 1
  simp only [readSlice_mainTls_0, word64OfBytesLE_leBytes64]
  sym_steps 4
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  sym_steps 1
  simp only [hlibc40, word64OfBytesLE_leBytes64]
  have hd_slot : ptsTo dtv .full (List.replicate 8 0#8) =
      ptsTo (rb.x0 + 0x130#64) .full (List.replicate 8 0#8) := by rw [hdtv_def]
  rw [hd_slot]
  sym_steps
  sym_stack_free
  simp only [readSlice16_leBytes64_pair,
    word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64]
  have hmerge := merge_tls_block tp tdataBytes htdata_len
  sep_apply hmerge
  have htp_sym : tp = td + 0xc8#64 := htp_def.symm
  rcases hf with ⟨_, _, _, _, _, _, _, _, hx27, hx28, _, _, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  dsimp only [BitVec.truncate, BitVec.setWidth] at hx27 hx28 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 ⊢
  rw [hx27, hx28]
  sym_ret

private theorem copy_tls_rust_body (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (rb : MachineRegs)
    (mainTlsAddr tdataVaddr td tp dtv : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdBs tdataBytes libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit
      (pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false))
      ctx (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes))
    (hsp : rb.sp.toNat % 16 = 0)
    (hmain_ne : mainTlsAddr ≠ 0#64)
    (htdBs_len : tdBs.length = 200)
    (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 16 = leBytes64 mainTlsAddr ++ leBytes64 0x140#64)
    (hlibc32 : AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 8#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64)
    (htd_def : Pure.copyTlsTd8 rb.x0 = td)
    (htp_def : td + 0xc8#64 = tp)
    (hdtv_def : rb.x0 + 0x130#64 = dtv)
    (htd_bound : td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64)
    (htp10_bound : (tp + 0x10#64).toNat + 48 ≤ 2 ^ 64)
    (htp_mod8 : tp.toNat % 8 = 0) :
    Reaches onExit (pl.atomAddr copy_tlsAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 80 ∗
        ptsTo td .full tdBs ∗
        ptsTo (tp + 0x10#64) .full (List.replicate 48 0#8) ∗
        ptsTo (tp + 0x40#64) .full (List.replicate 32 0#8) ∗
        ptsTo dtv .full (List.replicate 8 0#8) ∗
        ptsTo (dtv + 8#64) .full (List.replicate 8 0#8) ∗
        ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
        ptsTo tdataVaddr tdataDq tdataBytes ∗
        ptsTo (pl.symAddr "__libc") libcDq libcBs)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 80 ∗
          ⌜rb'.x0 = td ∧
            td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
            tp = td + 0xc8#64 ∧
            tp.toNat % 8 = 0⌝ ∗
          ptsTo td .full (AtomSep.Pure.writeSlice tdBs 192 (leBytes64 dtv)) ∗
          ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
          ptsTo mainTlsAddr mainTlsDq (mainTlsModuleBytes tdataVaddr) ∗
          ptsTo tdataVaddr tdataDq tdataBytes ∗
          ptsTo (pl.symAddr "__libc") libcDq libcBs) := by
  have _ := hcode
  have _ := hsp
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have hmain_len : (mainTlsModuleBytes tdataVaddr).length = 48 := mainTlsModuleBytes_length tdataVaddr
  have hz48_len : (List.replicate 48 0#8).length = 48 := List.length_replicate
  have htp10_le : (tp + 0x10#64).toNat ≤ 2 ^ 64 - 48 := by omega
  have htdata_le : tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by omega
  sym_stack_alloc 80
  -- Step prologue (`0x00 .. 0x28`, 11 instructions) and fold `pageOf + lo12Of` in `x1`
  sym_steps 11
  simp only [show ∀ x : BitVec 64, Add.add (Arm64.Obj.pageOf x) (Arm64.Obj.lo12Of x) = x from
    AtomSep.Pure.pageOf_add_lo12Of]
  -- Step loads from `__libc` (`0x2c .. 0x40`, 6 instructions)
  sym_steps 6
  simp only [hlibc16, hlibc32, hlibc40,
    word64OfBytesLE_append_leBytes64_zero,
    word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64]
  sym_steps
  rw [x22_eq_copyTlsTd8 _ rb.x0]; rotate_left; · rfl
  have hx20 : rb.x0 + BitVec.ofNat 64 (304 + 8) = dtv + 8#64 := by
    rw [← hdtv_def, BitVec.add_assoc]; rfl
  conv => arg 3; rw [htd_def, htp_def, hdtv_def, hx20]
  -- At `0x58: cbz x19, 0x80` (`x19 = mainTlsAddr ≠ 0#64`)
  sym_branch hbr1
  · exfalso
    simp [hmain_ne] at hbr1
  · -- Iteration 1 (`0x5c .. 0x74`): store `tp + 0x10` at `dtv + 8`, call `memcpy(tp + 0x10, tdataVaddr, 48)`
    sym_steps 1
    simp only [readSlice_mainTls_40, word64OfBytesLE_leBytes64]
    sym_steps 3
    simp only [readSlice_mainTls_8,
      word64OfBytesLE_append_leBytes64_zero,
      word64OfBytesLE_append_leBytes64_eight]
    sym_steps 1
    simp only [readSlice_mainTls_40, word64OfBytesLE_leBytes64]
    sym_steps
    sym_call hmemcpy
    apply with_cur_regs; intro rb_cur
    refine Reaches.mono_pre ?_
      (copy_tls_rust_epilogue_at_0x78 onExit pl ctx rb rb_cur
        mainTlsAddr tdataVaddr td tp dtv mainTlsDq tdataDq libcDq
        tdBs tdataBytes libcBs hcode hsp hsp_bound
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
        rfl rfl rfl rfl rfl rfl
        htdBs_len htdata_len hlibc_len hlibc40 htp_def hdtv_def htd_bound htp_mod8)
    sep_cancel

/-- General `copy_tlsAtom` contract parameterized over persistent `ctx` and `memcpySpec`. -/
theorem copy_tls_rust_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit
      (pl.callTarget copy_tlsAtom.id 0x74 (.sym "memcpy" false))
      ctx (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsRustSpec pl mainTlsAddr tdataVaddr mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [copyTlsRustSpec]
  apply Reaches.assert_pure
    (φ := rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      mainTlsAddr ≠ 0#64 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48 ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 16 = leBytes64 mainTlsAddr ++ leBytes64 0x140#64 ∧
      AtomSep.Pure.readSlice libcBs 0x20 8 = leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 1#64)
    (by sep_cancel)
  rintro ⟨hmem_bound, hmain_ne, htdata_bound, htdata_len, hlibc_len, hlibc16, hlibc32, hlibc40⟩
  have ⟨_, _, _, htp10_toNat, _, htls_le, _, _, _⟩ := Pure.copyTls_rust_builtin_bounds hmem_bound
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hmemsz : Pure.rustTlsMemsz = 80 := rfl
  have htd_bound : (Pure.copyTlsTd8 rb.x0).toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 := by
    have ⟨_, htd_n, _, _, _, htls_le', _, _, _⟩ := Pure.copyTls_rust_builtin_bounds hmem_bound
    have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
    omega
  have htp10_bound : (Pure.copyTlsTp8 rb.x0 + 0x10#64).toNat + 48 ≤ 2 ^ 64 := by omega
  have htp_mod8 : (Pure.copyTlsTp8 rb.x0).toNat % 8 = 0 := Pure.copyTlsTp8_mod8 rb.x0
  have hsplit := split_zero_builtin_for_copyTls rb.x0
  dsimp only at hsplit
  have htdBs_def :
      copyTlsRustTdBs rb.x0 =
        AtomSep.Pure.writeSlice (List.replicate 200 0#8) 192 (leBytes64 (Pure.copyTlsDtv1 rb.x0)) := rfl
  rw [htdBs_def]
  refine Reaches.mono_pre ?_
    (copy_tls_rust_body onExit pl ctx rb mainTlsAddr tdataVaddr
      (Pure.copyTlsTd8 rb.x0) (Pure.copyTlsTp8 rb.x0) (Pure.copyTlsDtv1 rb.x0)
      mainTlsDq tdataDq libcDq (List.replicate 200 0#8) tdataBytes libcBs
      hcode hmemcpy hsp hmain_ne List.length_replicate htdata_bound htdata_len
      hlibc_len hlibc16 hlibc32 hlibc40
      rfl rfl rfl htd_bound htp10_bound htp_mod8)
  rw [hsplit]
  sep_cancel

@[fn_spec "__copy_tls"]
theorem copy_tls_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (mainTlsAddr tdataVaddr : BitVec 64)
    (mainTlsDq tdataDq libcDq : Dfrac)
    (tdataBytes libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id)
    (hven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none)
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx
      (memcpySpec tdataDq (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__copy_tls") ctx
      (copyTlsRustSpec pl mainTlsAddr tdataVaddr mainTlsDq tdataDq libcDq tdataBytes libcBs) := by
  rw [hsym]
  apply copy_tls_rust_ok_of_ctx onExit pl ctx mainTlsAddr tdataVaddr
    mainTlsDq tdataDq libcDq tdataBytes libcBs hcode
  rw [LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven_memcpy]
  exact hmemcpy

end VerifiedLibraries.MuslRust
end
