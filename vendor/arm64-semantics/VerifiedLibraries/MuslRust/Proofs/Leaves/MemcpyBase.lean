/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
meta import Lean
meta import ProofLib.SymExec.Stepper
meta import VerifiedLibraries.MuslRust.Proofs.Contracts
meta import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

/-!
# `memcpy` (`MuslRust` AArch64 `src/string/aarch64/memcpy.S` Proof)

Verifies `memcpyAtom` (`396` B, `stackNeed := 0`) across all size paths (`n = 0`, `1 ≤ n ≤ 3`,
`4 ≤ n ≤ 7`, `8 ≤ n ≤ 15`, `16 ≤ n ≤ 32`, `33 ≤ n ≤ 64`, `65 ≤ n ≤ 96`, `97 ≤ n ≤ 128`, and
`n ≥ 129` destination-aligned 64-byte loop + epilogue) against `memcpyUninitSpec` and
`memcpySpec`, and registers `@[fn_spec "memcpy"]` contracts.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust.MemcpyTac

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Parameterized Destination Prefix Invariant (`DstPrefix`) & Store Steppers -/

/-- Destination sub-buffer `[dst, dst + m)` (`k ≤ m ≤ srcBs.length`) whose first `k` bytes hold
    `srcBs.take k` and whose remaining `m - k` bytes are `ptsToUninit`. -/
@[expose] def DstPrefix (dst : BitVec 64) (srcBs : List (BitVec 8)) (m k : Nat) : SepProp :=
  ptsTo dst .full (srcBs.take k) ∗
    ptsToUninit (dst + BitVec.ofNat 64 k) (m - k)

theorem dstPrefix_zero (dst : BitVec 64) (srcBs : List (BitVec 8)) (m : Nat) :
    ptsToUninit dst m = DstPrefix dst srcBs m 0 := by
  unfold DstPrefix
  simp only [List.take_zero, ptsTo_nil, AtomSep.atomAddr_add_zero, Nat.sub_zero, emp_sepConj]

theorem dstPrefix_full (dst : BitVec 64) (srcBs : List (BitVec 8)) :
    DstPrefix dst srcBs srcBs.length srcBs.length = ptsTo dst .full srcBs := by
  unfold DstPrefix
  simp only [List.take_length, Nat.sub_self, ptsToUninit_zero, sepConj_emp]

private theorem readSlice_take_of_le {bs : List (BitVec 8)} {k off w : Nat}
    (hkw : off + w ≤ k) :
    AtomSep.Pure.readSlice (bs.take k) off w = AtomSep.Pure.readSlice bs off w := by
  unfold AtomSep.Pure.readSlice
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem writeSlice_take_readSlice_eq {bs : List (BitVec 8)} {k off w : Nat}
    (hk : k ≤ bs.length) (hkw : off + w ≤ k) :
    AtomSep.Pure.writeSlice (bs.take k) off (AtomSep.Pure.readSlice bs off w) = bs.take k := by
  have hbnd : off + w ≤ (bs.take k).length := by simp [hk]; omega
  rw [← readSlice_take_of_le hkw]
  unfold AtomSep.Pure.writeSlice
  rw [AtomSep.Pure.readSlice_length hbnd]
  exact (AtomSep.Pure.split_slice_three hbnd).symm

theorem take_append_readSlice {bs : List (BitVec 8)} {off w : Nat} :
    bs.take off ++ AtomSep.Pure.readSlice bs off w = bs.take (off + w) :=
  (List.take_add (l := bs) (i := off) (j := w)).symm

/-- Unified destination store step over `DstPrefix dst srcBs m k`: writing
    `newBs = AtomSep.Pure.readSlice srcBs offSlice W` at `addr = dst + BitVec.ofNat 64 offSlice`
    with `offSlice ≤ k` and `offSlice + W ≤ m ≤ srcBs.length` advances `k` to
    `Nat.max k (offSlice + W)`. -/
private theorem step_atom_copy_chunk {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement} {off : Nat}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc dst addr : BitVec 64}
    {srcBs newBs : List (BitVec 8)} {m k offSlice W : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ atom.bytes.length)
    (hnone : ObjLink.relocSiteAt atom.relocs off = none)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE atom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ DstPrefix dst srcBs m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs m k ∗ R) post := by
  have hbnd_src : offSlice + W ≤ srcBs.length := Nat.le_trans hbnd hm_le
  have hk_src : k ≤ srcBs.length := Nat.le_trans hk_le hm_le
  have hnew_len : newBs.length = W := hnew ▸ AtomSep.Pure.readSlice_length hbnd_src
  by_cases hinside : offSlice + W ≤ k
  · have hmax : max k (offSlice + W) = k := by omega
    unfold DstPrefix
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ ptsTo dst .full (srcBs.take k) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 k) (m - k) ∗ R)) (by sep_cancel) ?_
    have hslice_bnd : offSlice + newBs.length ≤ (srcBs.take k).length := by simp [hk_src]; omega
    refine step_atom_memWrite_slice_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hslice_bnd ?_
    rw [hnew, writeSlice_take_readSlice_eq hk_src hinside]
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; sep_cancel
  · have hk_lt : k ≤ offSlice + W := by omega
    have hmax : max k (offSlice + W) = offSlice + W := by omega
    have hcarve :
        (ctx ∗ regsOwn rb ∗ DstPrefix dst srcBs m k ∗ R) ⊢
        |==> (ctx ∗ regsOwn rb ∗
          ptsTo dst .full (srcBs.take offSlice) ∗
          (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
            ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R) := by
      unfold DstPrefix
      have htake_take : (srcBs.take k).take offSlice = srcBs.take offSlice := by
        rw [List.take_take, Nat.min_eq_left hoff_le_k]
      have hk_add : (dst + BitVec.ofNat 64 k) + BitVec.ofNat 64 ((offSlice + W) - k) =
          dst + BitVec.ofNat 64 (offSlice + W) := by
        rw [AtomSep.atomAddr_add_off_add, show k + (offSlice + W - k) = offSlice + W by omega]
      have hrem_sub : (m - k) - ((offSlice + W) - k) = m - (offSlice + W) := by omega
      rw [← htake_take, ← hk_add, ← hrem_sub]
      sep_frame
    have hu_merge :
        (ptsToUninit (dst + BitVec.ofNat 64 offSlice) (k - offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 k) ((offSlice + W) - k)) =
        ptsToUninit (dst + BitVec.ofNat 64 offSlice) W := by
      symm
      conv => lhs; rw [show W = (k - offSlice) + ((offSlice + W) - k) by omega]
      rw [ptsToUninit_add (by omega), AtomSep.atomAddr_add_off_add,
          show offSlice + (k - offSlice) = k by omega]
    refine Reaches.bupd_left
      (Q := ctx ∗ regsOwn rb ∗ ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (offSlice + W)) (m - (offSlice + W)) ∗ R))
      (Entails.trans hcarve (bupd_mono (by rw [hu_merge]; sep_cancel))) ?_
    refine step_atom_memWrite_uninit_exact_noReloc hctx hoff_align hoff_bound hnone halign_atom
      hdec hsp heval haddr hnew_len ?_
    have hlen_t1 : (srcBs.take offSlice).length = offSlice := by simp [Nat.le_trans hoff_le_k hk_src]
    have hpts_recomb :
        (ptsTo dst .full (srcBs.take offSlice) ∗
          ptsTo (dst + BitVec.ofNat 64 offSlice) .full newBs) =
        ptsTo dst .full (srcBs.take (offSlice + W)) := by
      rw [hnew]
      have happ := ptsTo_append (addr := dst) (dq := .full)
        (bs1 := srcBs.take offSlice) (bs2 := AtomSep.Pure.readSlice srcBs offSlice W)
        (by rw [hlen_t1, AtomSep.Pure.readSlice_length hbnd_src]; omega)
      rw [hlen_t1, take_append_readSlice] at happ
      exact happ.symm
    refine Reaches.mono_pre ?_ hcont
    rw [hmax]; unfold DstPrefix; rw [← hpts_recomb]; sep_cancel

/-! ## 2. Byte Encoding, Offset Normalization & `memcpyAtom` Load / Store Steppers -/

theorem encode_b8_zext {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 1 ≤ srcBs.length) :
    [(((AtomSep.Pure.readSlice srcBs offSlice 1).getD 0 0#8).zeroExtend 64).truncate 8] =
      AtomSep.Pure.readSlice srcBs offSlice 1 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 1).length = 1 :=
    AtomSep.Pure.readSlice_length hbnd
  match hxs : AtomSep.Pure.readSlice srcBs offSlice 1 with
  | [] => simp [hxs] at hlen
  | [b] => exact congrArg (· :: []) (by apply BitVec.eq_of_toNat_eq; simp)
  | _ :: _ :: _ => simp [hxs] at hlen

theorem encode_w32_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 4 ≤ srcBs.length) :
    leBytes32 (word32OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 4) 0) =
      AtomSep.Pure.readSlice srcBs offSlice 4 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 4).length = 4 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes32_word32OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem encode_w32_zext {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 4 ≤ srcBs.length) :
    leBytes32 (((word32OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 4) 0).zeroExtend 64).truncate 32) =
      AtomSep.Pure.readSlice srcBs offSlice 4 := by
  simp only [AtomSep.truncate32_zeroExtend64]
  exact encode_w32_readSlice hbnd

theorem encode_x64_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 8 ≤ srcBs.length) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 8) 0) =
      AtomSep.Pure.readSlice srcBs offSlice 8 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 8).length = 8 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega)]

theorem encode_pair64_readSlice {srcBs : List (BitVec 8)} {offSlice : Nat}
    (hbnd : offSlice + 16 ≤ srcBs.length) :
    leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 16) 0) ++
      leBytes64 (word64OfBytesLE (AtomSep.Pure.readSlice srcBs offSlice 16) 8) =
      AtomSep.Pure.readSlice srcBs offSlice 16 := by
  have hlen : (AtomSep.Pure.readSlice srcBs offSlice 16).length = 16 :=
    AtomSep.Pure.readSlice_length hbnd
  rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
      List.drop_zero]
  change (AtomSep.Pure.readSlice srcBs offSlice 16).take 8 ++
    AtomSep.Pure.readSlice (AtomSep.Pure.readSlice srcBs offSlice 16) 8 8 = _
  rw [take_append_readSlice, List.take_of_length_le (by omega)]

theorem add_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 n + negLit = base + BitVec.ofNat 64 offSlice := by
  subst heq
  subst hm
  conv => lhs; lhs; arg 2; rw [(Nat.sub_add_cancel hle).symm, BitVec.ofNat_add]
  rw [BitVec.add_assoc base, BitVec.add_assoc (BitVec.ofNat 64 (n - (0#64 - negLit).toNat)),
      hneg, BitVec.add_zero]

theorem add_assoc_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + (BitVec.ofNat 64 n + negLit) = base + BitVec.ofNat 64 offSlice := by
  rw [← BitVec.add_assoc]
  exact add_len_neg_lit hm hneg hle heq

theorem add_folded_neg_lit {base : BitVec 64} {n negNat offSlice m : Nat}
    (_hm : 18446744073709551616 - negNat = m)
    (hsum : m + negNat = 18446744073709551616)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 (n + negNat) = base + BitVec.ofNat 64 offSlice := by
  subst heq
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hn : n + negNat = (n - m) + 2 ^ 64 := by
    change n + negNat = (n - m) + 18446744073709551616
    omega
  rw [hn, Nat.add_mod_right]

theorem sub_low_add_lit {base : BitVec 64} {low k offSlice : Nat}
    (hlow : low ≤ k) (heq : k - low = offSlice) :
    base - BitVec.ofNat 64 low + BitVec.ofNat 64 k = base + BitVec.ofNat 64 offSlice := by
  subst heq
  conv => lhs; arg 2; rw [(Nat.sub_add_cancel hlow).symm, Nat.add_comm, BitVec.ofNat_add]
  rw [← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem add_sub16_add_lit {base : BitVec 64} {curOff k offSlice : Nat}
    (hk : 16 ≤ k) (heq : curOff + (k - 16) = offSlice) :
    base + BitVec.ofNat 64 curOff - 16#64 + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 offSlice := by
  subst heq
  have hk' : BitVec.ofNat 64 k = 16#64 + BitVec.ofNat 64 (k - 16) := by
    conv => lhs; rw [(Nat.sub_add_cancel hk).symm, Nat.add_comm]
    rw [BitVec.ofNat_add]
  rw [hk', ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_off_add_lit {base : BitVec 64} {a b offSlice : Nat}
    (heq : a + b = offSlice) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 offSlice := by
  subst heq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem step_memcpy_load {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice width : Nat} {inst : Instr}
    {pc nextPc src addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, width))
    (hfin : evalMemReadFinish? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb
      (AtomSep.Pure.readSlice srcBs offSlice width) = some (nextPc, rb'))
    (haddr : addr = src + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + width ≤ srcBs.length)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗ R) post := by
  rw [hpc0]
  exact step_atom_memRead_slice_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec hsp had haddr hbnd hfin hcont

theorem step_memcpy_store {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Instr}
    {pc nextPc src dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs newBs : List (BitVec 8)} {m k : Nat}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hm_le : m ≤ srcBs.length)
    (hk_le : k ≤ m)
    (hoff_le_k : offSlice ≤ k)
    (hbnd : offSlice + W ≤ m)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs m (max k (offSlice + W)) ∗ R) post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗
        DstPrefix dst srcBs m k ∗ R) post := by
  rw [hpc0]
  refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗
    DstPrefix dst srcBs m k ∗ (ptsTo src dq srcBs ∗ R)) (by sep_cancel) ?_
  refine step_atom_copy_chunk (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl
    hdec hsp heval haddr hnew hdst_bound hm_le hk_le hoff_le_k hbnd ?_
  exact Reaches.mono_pre (by sep_cancel) hcont

theorem step_memcpy_store_uninit {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {R : SepProp}
    {off offSlice W : Nat} {inst : Instr}
    {pc nextPc src dst addr : BitVec 64}
    {rb rb' : MachineRegs}
    {dq : Dfrac} {srcBs newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = dst + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + W ≤ srcBs.length)
    (hnew : newBs = AtomSep.Pure.readSlice srcBs offSlice W)
    (hcont : Reaches onExit nextPc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo src dq srcBs ∗
        ptsTo (dst + BitVec.ofNat 64 offSlice) .full (AtomSep.Pure.readSlice srcBs offSlice W) ∗ R)
      post) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo src dq srcBs ∗
        ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗ R) post := by
  rw [hpc0]
  have hnew_len : newBs.length = W := hnew ▸ AtomSep.Pure.readSlice_length hbnd
  refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗
    ptsToUninit (dst + BitVec.ofNat 64 offSlice) W ∗ (ptsTo src dq srcBs ∗ R)) (by sep_cancel) ?_
  refine step_atom_memWrite_uninit_exact_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl
    hdec hsp heval haddr hnew_len ?_
  rw [hnew]
  exact Reaches.mono_pre (by sep_cancel) hcont

theorem step_memcpy_ret {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    {off : Nat} {inst : Instr} {pc : BitVec 64} {rb rb' : MachineRegs}
    (hpc0 : pc = pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off)
    (hoff_align : off % 4 = 0)
    (hoff_bound : off + 4 ≤ memcpyAtom.bytes.length)
    (hnone : ObjLink.relocSiteAt memcpyAtom.relocs off = none)
    (hdec : Arm64.decode (Arm64.word32OfBytesLE memcpyAtom.bytes off) = some inst)
    (heval : evalPureInstr? (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 off) inst rb' =
      some (rb'.x30, rb'))
    (hx30 : rb'.x30 = rb.x30)
    (hcs : CalleeSavedPreserved rb rb')
    (hcont : rb'.x0 = rb.x0) :
    Reaches onExit pc
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb' ∗ ptsTo rb.x1 dq srcBs ∗
        ptsTo rb.x0 .full srcBs ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb'', ⌜CalleeSavedPreserved rb rb''⌝ ∗ regsOwn rb'' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb''.x0 = rb.x0⌝)) := by
  rw [hpc0]
  refine step_atom_pure_noReloc (ctx := CodeAtomLoaded memcpyAtom pl)
    Entails.rfl hoff_align hoff_bound hnone rfl hdec heval ?_
  rw [hx30]
  refine Reaches.ret rfl hcs ?_
  rw [hcont]
  sep_frame

end VerifiedLibraries.MuslRust.MemcpyTac

end

public meta section

namespace VerifiedLibraries.MuslRust.MemcpyTac

open Lean Meta Elab Tactic
open Arm64 AtomSep AtomSep.ObjLink AtomSep.SymExecImpl VerifiedLibraries.MuslRust

def decodeMemcpyAt (off : Nat) : MetaM (Expr × Expr × Expr × Expr × Expr) :=
  withStepperRecDepth do
    let atomC := mkConst ``memcpyAtom
    let bytesExpr := mkApp (mkConst ``ObjLink.CodeAtom.bytes) atomC
    let relocsExpr := mkApp (mkConst ``ObjLink.CodeAtom.relocs) atomC
    let offLit := mkNatLit off
    let hAlign ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
    let lenExpr := mkApp2 (mkConst ``List.length [Level.zero]) bv8Type bytesExpr
    let hLen396 ← mkExpectedTypeHint
      (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 396))
      (← mkEq lenExpr (mkNatLit 396))
    let hBound396 ← mkDecideProof
      (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], mkNatLit 396])
    let hBound ← mkEqMP (← mkCongrArg (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4]])
      (← mkEqSymm hLen396)) hBound396
    let optRelTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let noneRel := mkApp (mkConst ``Option.none [Level.zero]) (mkConst ``ObjLink.RelocSite)
    let hNone ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optRelTy noneRel)
      (← mkEq (mkApp2 (mkConst ``ObjLink.relocSiteAt) relocsExpr offLit) noneRel)
    let w0 := mkApp2 (mkConst ``Arm64.word32OfBytesLE) bytesExpr offLit
    let some wVal ← evalClosedBitVecNat? 32 w0
      | throwError "memcpy: failed to read word at {off}"
    let wLit := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wVal.toNat)
    let hw ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv32Type wLit) (← mkEq w0 wLit)
    let decLitCall := mkApp (mkConst ``Arm64.decode) wLit
    let decW ← whnf decLitCall
    unless decW.isAppOfArity ``Option.some 2 do
      throwError "memcpy: failed to decode word at {off}"
    let instExpr ← preReduceConcreteRegs (decW.getArg! 1)
    let optInstTy := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
    let someInst := mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Arm64.Instr) instExpr
    let hDecLit ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstTy someInst)
      (← mkEq decLitCall someInst)
    let hDec ← mkEqTrans (← mkCongrArg (mkConst ``Arm64.decode) hw) hDecLit
    return (instExpr, hAlign, hBound, hNone, hDec)

def parseMemcpyGoal (mvarId : MVarId) (off : Nat) :
    MetaM (Expr × Expr × Expr × Expr × Expr) :=
  mvarId.withContext do
    let gTy := (← instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``Reaches 4 do
      throwError "memcpy: expected Reaches goal"
    let pcOrig := gTy.getArg! 1
    let pre := (gTy.getArg! 2).cleanupAnnotations
    let pl := (pre.getArg! 0).cleanupAnnotations.getArg! 1
    let r1 := (pre.getArg! 1).cleanupAnnotations
    let rb := (r1.getArg! 0).cleanupAnnotations.getArg! 0
    let r2 := (r1.getArg! 1).cleanupAnnotations
    let srcBs := (r2.getArg! 0).cleanupAnnotations.getArg! 2
    let baseExpr := mkApp2 (mkConst ``ObjLink.LinkPlacement.atomAddr) pl
      (mkApp (mkConst ``ObjLink.CodeAtom.id) (mkConst ``memcpyAtom))
    let targetPc ← mkAppM ``HAdd.hAdd
      #[baseExpr, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
    let hPc0 ← mkExpectedTypeHint (mkApp2 (mkConst ``Eq.refl [Level.one]) bv64Type targetPc)
      (← mkEq pcOrig targetPc)
    return (baseExpr, targetPc, hPc0, rb, srcBs)

def applyMemcpyThm (mvarId : MVarId) (thmName : Name)
    (namedArgs : Array (Name × Expr)) : MetaM (List (Name × MVarId) × MVarId) :=
  mvarId.withContext do
    let info ← getConstInfo thmName
    let us ← mkFreshLevelMVarsFor info
    let cExpr := mkConst thmName us
    let thmType := info.instantiateTypeLevelParams us
    let (xs, bis, concl) ← forallMetaTelescope thmType
    let bNames := getForallBinderNames thmType xs.size
    let goalType ← instantiateMVars (← mvarId.getType)
    unless (← isDefEq concl goalType) do
      throwError "memcpy `{thmName}` conclusion mismatch:\n  concl: {← instantiateMVars concl}\n  goal:  {goalType}"
    for (nm, val) in namedArgs do
      for k in [0 : bNames.size] do
        if bNames[k]! == nm && !(← xs[k]!.mvarId!.isAssigned) then
          let xTy ← instantiateMVars (← xs[k]!.mvarId!.getType)
          let valTy ← instantiateMVars (← inferType val)
          unless (← isDefEq xTy valTy) do
            throwError "memcpy `{thmName}` arg `{nm}` mismatch:\n  expected: {xTy}\n  got:      {valTy}"
          xs[k]!.mvarId!.assign val
          break
    let mut sideGoals : List (Name × MVarId) := []
    let mut contGoal? : Option MVarId := none
    for k in [0 : xs.size] do
      let xm := xs[k]!.mvarId!
      if !(← xm.isAssigned) then
        let bn := if k < bNames.size then bNames[k]! else Name.anonymous
        if bn == `hcont then
          xm.setKind .syntheticOpaque
          contGoal? := some xm
        else if bis[k]!.isInstImplicit then
          xm.assign (← synthInstOrSepPers (← instantiateMVars (← xm.getType)))
        else
          xm.setKind .syntheticOpaque
          sideGoals := sideGoals ++ [(bn, xm)]
    mvarId.assign (← instantiateMVars (mkAppN cExpr xs))
    let some contGoal := contGoal?
      | throwError "memcpy `{thmName}` missing `hcont`"
    return (sideGoals, contGoal)

def closeMemcpySideGoals (w : Nat) (sideGoals : List (Name × MVarId)) (contGoal : MVarId)
    (restGoals : List MVarId) : TacticM Unit := do
  for (bn, sg) in sideGoals do
    if !(← sg.isAssigned) then
      setGoals [sg]
      if bn == `haddr then
        evalTactic (← `(tactic| first
          | with_reducible rfl
          | simp only [AtomSep.atomAddr_add_zero, BitVec.add_zero]
          | ((with_reducible apply add_folded_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply add_assoc_len_neg_lit) <;> first | rfl | omega)
          | ((with_reducible apply sub_low_add_lit) <;> omega)
          | ((with_reducible apply add_sub16_add_lit) <;> omega)
          | ((with_reducible apply add_off_add_lit); omega)))
      else if bn == `hdst_bound then
        evalTactic (← `(tactic| first | assumption | omega))
      else if bn == `hnew then
        if w == 1 then
          evalTactic (← `(tactic| (apply encode_b8_zext; omega)))
        else if w == 4 then
          evalTactic (← `(tactic| first
            | (apply encode_w32_zext; omega)
            | (apply encode_w32_readSlice; omega)))
        else if w == 8 then
          evalTactic (← `(tactic| (apply encode_x64_readSlice; omega)))
        else
          evalTactic (← `(tactic| (apply encode_pair64_readSlice; omega)))
      else
        evalTactic (← `(tactic| omega))
      unless (← getUnsolvedGoals).isEmpty do
        throwError "memcpy: unsolved side goal `{bn}`:\n{← ppGoal sg}"
  setGoals (contGoal :: restGoals)

scoped syntax (name := memcpyLoadTac) "memcpy_load " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memcpyLoadTac]
def evalMemcpyLoad : Tactic
  | `(tactic| memcpy_load $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, wNat, hAd) ← evalMemReadAddrMeta? targetPc instExpr rb
          | throwError "memcpy_load: evalMemReadAddr? failed at {off}"
        unless wNat == w do
          throwError "memcpy_load: width {wNat} ≠ expected {w}"
        let rawSlice := mkApp3 (mkConst ``AtomSep.Pure.readSlice) srcBs offSliceExpr (mkNatLit w)
        let (_pcN, _rbN, hFin) ← evalMemReadFinishMeta baseExpr targetPc instExpr rb rawSlice rawSlice none off
        applyMemcpyThm g ``step_memcpy_load
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`width, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`had, hAd), (`hfin, hFin)]
      closeMemcpySideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memcpyStoreTac) "memcpy_store " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memcpyStoreTac]
def evalMemcpyStore : Tactic
  | `(tactic| memcpy_store $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memcpy_store: evalMemWrite? failed at {off}"
        applyMemcpyThm g ``step_memcpy_store
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemcpySideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memcpyStoreUninitTac)
  "memcpy_store_uninit " num ppSpace term:max ppSpace num : tactic

@[scoped tactic memcpyStoreUninitTac]
def evalMemcpyStoreUninit : Tactic
  | `(tactic| memcpy_store_uninit $offStx:num $offSliceStx:term $wStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let w := wStx.getNat
      let offSliceExpr ← elabTermEnsuringType offSliceStx (mkConst ``Nat)
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let (sideGoals, contGoal) ← liftMetaM <| withStepperRecDepth do
        let (baseExpr, targetPc, hPc0, rb, _srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let hSp ← proveCheckMemSPAligned instExpr rb
        let some (_eaNorm, _bsNorm, _bsLen, _pcNorm, _rbNorm, hWrite) ←
            evalMemWriteMeta? baseExpr targetPc instExpr rb off
          | throwError "memcpy_store_uninit: evalMemWrite? failed at {off}"
        applyMemcpyThm g ``step_memcpy_store_uninit
          #[(`off, mkNatLit off), (`offSlice, offSliceExpr), (`W, mkNatLit w), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound), (`hnone, hNone),
            (`hdec, hDec), (`hsp, hSp), (`heval, hWrite)]
      closeMemcpySideGoals w sideGoals contGoal restGoals
  | _ => throwUnsupportedSyntax

scoped syntax (name := memcpyRetTac) "memcpy_ret " num : tactic

@[scoped tactic memcpyRetTac]
def evalMemcpyRet : Tactic
  | `(tactic| memcpy_ret $offStx:num) =>
    withMainContext do
      let off := offStx.getNat
      let g :: restGoals ← getUnsolvedGoals | throwNoGoalsToBeSolved
      let allGoals ← liftMetaM <| withStepperRecDepth do
        let (_baseExpr, _targetPc, hPc0, _rb, _srcBs) ← parseMemcpyGoal g off
        let (instExpr, hAlign, hBound, hNone, hDec) ← decodeMemcpyAt off
        let (sgs, lastGoal) ← applyMemcpyThm g ``step_memcpy_ret
          #[(`off, mkNatLit off), (`inst, instExpr),
            (`hpc0, hPc0), (`hoff_align, hAlign), (`hoff_bound, hBound),
            (`hnone, hNone), (`hdec, hDec)]
        return sgs ++ [(`hx0, lastGoal)]
      for (bn, sg) in allGoals do
        if !(← sg.isAssigned) then
          setGoals [sg]
          if bn == `hcs then
            evalTactic (← `(tactic|
              exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                     rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
          else
            evalTactic (← `(tactic| rfl))
      setGoals restGoals
  | _ => throwUnsupportedSyntax

end VerifiedLibraries.MuslRust.MemcpyTac

end

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open MemcpyTac

/-! ## 3. Small & Medium Size Cases (`1 .. 128`) -/

theorem bv64_eq_ofNat_toNat (x : BitVec 64) :
    x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem ubfm_beq_self : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl

private theorem offsets_1_3_fin :
    ∀ k : Fin 4, 1 ≤ k.val →
      let n := k.val; let off1 := (BitVec.ofNat 64 n >>> 1).toNat; let off2 := n - 1
      off1 + 1 ≤ n ∧ off2 + 1 ≤ n ∧ off1 ≤ 1 ∧ off2 ≤ max 1 (off1 + 1) ∧
      max (max (max 0 (0 + 1)) (off1 + 1)) (off2 + 1) = n := by decide

theorem memcpy_case_1_3 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 1 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 3) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x6c)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
                          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
                          pstate := ps } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length 0 ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  let n := srcBs.length
  let off1 := (BitVec.ofNat 64 n >>> 1).toNat
  let off2 := n - 1
  have hfin := offsets_1_3_fin ⟨n, by omega⟩ hn_lo
  dsimp only at hfin
  rcases hfin with ⟨hoff1_bnd, hoff2_bnd, hoff1_le, hoff2_le, hmax_end⟩
  have hx14_eq : rb.x2 >>> 1 = BitVec.ofNat 64 off1 := hx2 ▸ bv64_eq_ofNat_toNat _
  sym_steps 1
  simp only [ubfm_beq_self, ↓reduceIte, hx14_eq]
  memcpy_load 0x70 0 1
  memcpy_load 0x74 off2 1
  memcpy_load 0x78 off1 1
  memcpy_store 0x7c 0 1
  memcpy_store 0x80 off1 1
  memcpy_store 0x84 off2 1
  rw [hmax_end, dstPrefix_full]
  memcpy_ret 0x88

theorem memcpy_case_4_7 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 4 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 7) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x54)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
                          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
                          pstate := ps } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length 0 ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x54 0 4
  memcpy_load 0x58 (srcBs.length - 4) 4
  memcpy_store 0x5c 0 4
  memcpy_store 0x60 (srcBs.length - 4) 4
  rw [show max (max 0 (0 + 4)) ((srcBs.length - 4) + 4) = srcBs.length by omega, dstPrefix_full]
  memcpy_ret 0x64

theorem memcpy_case_8_15 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 8 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 15) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x38)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
                          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
                          pstate := ps } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length 0 ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x38 0 8
  memcpy_load 0x3c (srcBs.length - 8) 8
  memcpy_store 0x40 0 8
  memcpy_store 0x44 (srcBs.length - 8) 8
  rw [show max (max 0 (0 + 8)) ((srcBs.length - 8) + 8) = srcBs.length by omega, dstPrefix_full]
  memcpy_ret 0x48

theorem memcpy_case_16_32 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 16 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 32) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x20)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
                          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
                          pstate := ps } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length 0 ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x20 0 16
  memcpy_load 0x24 (srcBs.length - 16) 16
  memcpy_store 0x28 0 16
  memcpy_store 0x2c (srcBs.length - 16) 16
  rw [show max (max 0 (0 + 16)) ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
  memcpy_ret 0x30

end VerifiedLibraries.MuslRust

end
