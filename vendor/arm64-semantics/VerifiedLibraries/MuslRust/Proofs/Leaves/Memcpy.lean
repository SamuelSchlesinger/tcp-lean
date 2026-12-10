/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase
meta import VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase

/-!
# `memcpy` (`MuslRust` AArch64 `src/string/aarch64/memcpy.S` Proof)

Verifies `memcpyAtom` (`396` B, `stackNeed := 0`) medium (`33 .. 128`), large (`n >= 129`),
and entry-dispatch paths against `memcpyUninitSpec` and `memcpySpec`, building on
`VerifiedLibraries.MuslRust.Proofs.Leaves.MemcpyBase`, and registers `@[fn_spec "memcpy"]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open MemcpyTac

/-! ### Medium Size Cases (`33 .. 128`) -/

private theorem readSlice_append_adj {bs : List (BitVec 8)} {off w1 w2 : Nat} :
    AtomSep.Pure.readSlice bs off w1 ++ AtomSep.Pure.readSlice bs (off + w1) w2 =
      AtomSep.Pure.readSlice bs off (w1 + w2) := by
  unfold AtomSep.Pure.readSlice
  rw [List.take_add, List.drop_drop]

private theorem split_uninit_97_128 {dst : BitVec 64} {n : Nat}
    (hn_lo : 97 ≤ n) (hn_hi : n ≤ 128) :
    ptsToUninit dst n =
      (ptsToUninit dst (n - 64) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 64)) 16 ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 48)) 16 ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 32)) 32) := by
  conv => lhs; rw [show n = (n - 64) + (16 + (16 + 32)) by omega]
  rw [ptsToUninit_add (by omega), ptsToUninit_add (by omega), ptsToUninit_add (by omega)]
  simp only [AtomSep.atomAddr_add_off_add,
    show (n - 64) + 16 = n - 48 by omega,
    show (n - 48) + 16 = n - 32 by omega]

private theorem reanchor_97_128 {dst : BitVec 64} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (ptsToUninit dst (srcBs.length - 64) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 64)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 16) ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 48)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 48) 16)) ⊢
      |==> (DstPrefix dst srcBs 64 0 ∗
        ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96))) := by
  have _ := hdst_bound
  let n := srcBs.length
  have hlen16a : (AtomSep.Pure.readSlice srcBs (n - 64) 16).length = 16 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hlen16b : (AtomSep.Pure.readSlice srcBs (n - 64 + 16) 16).length = 16 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hmerge32 :
      (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 16) ∗
        ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 16)) =
      ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 32) := by
    have h48_eq : (n - 64) + 16 = n - 48 := by omega
    have haddr48 : dst + BitVec.ofNat 64 (n - 48) =
        (dst + BitVec.ofNat 64 (n - 64)) + BitVec.ofNat 64 16 := by
      rw [AtomSep.atomAddr_add_off_add, h48_eq]
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 (n - 64)) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs (n - 64) 16)
      (bs2 := AtomSep.Pure.readSlice srcBs (n - 64 + 16) 16)
      (by rw [hlen16a, hlen16b]; omega)
    rw [readSlice_append_adj, hlen16a, ← haddr48, h48_eq] at happ
    exact happ.symm
  have hsplit32 :
      ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 32) =
      (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full
          (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)) ∗
        ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (n - 96))) := by
    have hslice_eq : AtomSep.Pure.readSlice srcBs (n - 64) 32 =
        AtomSep.Pure.readSlice srcBs (n - 64) (128 - n) ++
          AtomSep.Pure.readSlice srcBs 64 (n - 96) := by
      calc AtomSep.Pure.readSlice srcBs (n - 64) 32
        _ = AtomSep.Pure.readSlice srcBs (n - 64) ((128 - n) + (n - 96)) := by
              congr 1; omega
        _ = AtomSep.Pure.readSlice srcBs (n - 64) (128 - n) ++
              AtomSep.Pure.readSlice srcBs ((n - 64) + (128 - n)) (n - 96) :=
              readSlice_append_adj.symm
        _ = AtomSep.Pure.readSlice srcBs (n - 64) (128 - n) ++
              AtomSep.Pure.readSlice srcBs 64 (n - 96) := by
              rw [show (n - 64) + (128 - n) = 64 by omega]
    have hlen_l : (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length = 128 - n :=
      AtomSep.Pure.readSlice_length (by omega)
    have hlen_r : (AtomSep.Pure.readSlice srcBs 64 (n - 96)).length = n - 96 :=
      AtomSep.Pure.readSlice_length (by omega)
    rw [hslice_eq]
    have happ := ptsTo_append (addr := dst + BitVec.ofNat 64 (n - 64)) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice srcBs (n - 64) (128 - n))
      (bs2 := AtomSep.Pure.readSlice srcBs 64 (n - 96))
      (by rw [hlen_l, hlen_r]; omega)
    rw [hlen_l, AtomSep.atomAddr_add_off_add, show (n - 64) + (128 - n) = 64 by omega] at happ
    exact happ
  have hu64 :
      (ptsToUninit dst (n - 64) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 64)) (128 - n)) =
      DstPrefix dst srcBs 64 0 := by
    rw [← dstPrefix_zero]
    symm
    conv => lhs; rw [show (64 : Nat) = (n - 64) + (128 - n) by omega]
    exact ptsToUninit_add (by omega)
  have hlen_l : (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length = 128 - n :=
    AtomSep.Pure.readSlice_length (by omega)
  change (ptsToUninit dst (n - 64) ∗
    (ptsTo (dst + BitVec.ofNat 64 (n - 64)) .full (AtomSep.Pure.readSlice srcBs (n - 64) 16) ∗
      ptsTo (dst + BitVec.ofNat 64 (n - 48)) .full (AtomSep.Pure.readSlice srcBs (n - 48) 16))) ⊢ _
  rw [hmerge32, hsplit32]
  refine Entails.trans ?_
    (bupd_mono (P := (ptsToUninit dst (n - 64) ∗
        ptsToUninit (dst + BitVec.ofNat 64 (n - 64))
          (AtomSep.Pure.readSlice srcBs (n - 64) (128 - n)).length) ∗
      ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)))
      (by rw [hlen_l, hu64]; exact Entails.rfl))
  sep_frame

private theorem frame_reanchor_97_128 {A B C F : SepProp} {dst : BitVec 64}
    {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (A ∗ B ∗ C ∗
      ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 48)) .full
        (AtomSep.Pure.readSlice srcBs (srcBs.length - 48) 16) ∗
      (ptsToUninit dst (srcBs.length - 64) ∗
        ptsTo (dst + BitVec.ofNat 64 (srcBs.length - 64)) .full
          (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 16) ∗ F)) ⊢
      |==> (A ∗ B ∗ C ∗ DstPrefix dst srcBs 64 0 ∗
        (ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗ F)) := by
  have hr := reanchor_97_128 hdst_bound hn_lo hn_hi
  sep_frame
  exact Entails.trans (by sep_perm) hr

private theorem combine_97_128 {dst : BitVec 64} {srcBs : List (BitVec 8)}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 97 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    (DstPrefix dst srcBs 64 64 ∗
      ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32) =
    DstPrefix dst srcBs srcBs.length (srcBs.length - 32) := by
  have _ := hdst_bound
  unfold DstPrefix
  simp only [Nat.sub_self, ptsToUninit_zero, sepConj_emp,
    show srcBs.length - (srcBs.length - 32) = 32 by omega]
  have hlen64 : (srcBs.take 64).length = 64 := by simp; omega
  have hlen_r : (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)).length =
      srcBs.length - 96 := AtomSep.Pure.readSlice_length (by omega)
  have happ := ptsTo_append (addr := dst) (dq := .full)
    (bs1 := srcBs.take 64) (bs2 := AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96))
    (by rw [hlen64, hlen_r]; omega)
  rw [hlen64, take_append_readSlice, show 64 + (srcBs.length - 96) = srcBs.length - 32 by omega]
    at happ
  change (ptsTo dst .full (srcBs.take 64) ∗
    ptsTo (dst + BitVec.ofNat 64 64) .full (AtomSep.Pure.readSlice srcBs 64 (srcBs.length - 96)) ∗
    ptsToUninit (dst + BitVec.ofNat 64 (srcBs.length - 32)) 32) = _
  rw [← sepConj_assoc, ← happ]

private theorem hi_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = true) : c + 1 ≤ len := by
  have hlt : BitVec.ofNat 64 c < x := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt
  exact hlt

private theorem hi_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = false) : len ≤ c := by
  have hnlt : ¬ (BitVec.ofNat 64 c < x) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  exact Nat.not_lt.mp hnlt

private theorem ls_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x ≤ BitVec.ofNat 64 c) = true) : len ≤ c := by
  have hle : x ≤ BitVec.ofNat 64 c := of_decide_eq_true h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hle
  exact hle

private theorem ls_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x ≤ BitVec.ofNat 64 c) = false) : c + 1 ≤ len := by
  have hnle : ¬ (x ≤ BitVec.ofNat 64 c) := of_decide_eq_false h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnle
  omega

private theorem memcpy_case_33_128 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hlen : srcBs.length = rb.x2.toNat)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 33 ≤ srcBs.length) (hn_hi : srcBs.length ≤ 128) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x90)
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
  memcpy_load 0x90 0 16
  memcpy_load 0x94 16 16
  memcpy_load 0x98 (srcBs.length - 32) 16
  memcpy_load 0x9c (srcBs.length - 16) 16
  sym_steps 1
  sym_branch hgt64
  · have hn_lo65 : 65 ≤ srcBs.length := hi_true_to_le (by decide) hlen hgt64
    memcpy_load 0xc0 32 16
    memcpy_load 0xc4 48 16
    sym_steps 1
    sym_branch hle96
    · have hn_hi96 : srcBs.length ≤ 96 := ls_true_to_le (by decide) hlen hle96
      memcpy_store 0xe0 0 16
      memcpy_store 0xe4 16 16
      memcpy_store 0xe8 32 16
      memcpy_store 0xec 48 16
      memcpy_store 0xf0 (srcBs.length - 32) 16
      memcpy_store 0xf4 (srcBs.length - 16) 16
      rw [show max (max (max (max (max (max 0 (0 + 16)) (16 + 16)) (32 + 16)) (48 + 16))
            ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) = srcBs.length by omega,
          dstPrefix_full]
      memcpy_ret 0xf8
    · have hn_lo97 : 97 ≤ srcBs.length := ls_false_to_le (by decide) hlen hle96
      memcpy_load 0xd0 (srcBs.length - 64) 16
      memcpy_load 0xd4 (srcBs.length - 48) 16
      rw [← dstPrefix_zero, split_uninit_97_128 hn_lo97 hn_hi]
      refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn _ ∗
        ptsTo rb.x1 dq srcBs ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 (srcBs.length - 64)) 16 ∗
        (ptsToUninit (rb.x0 + BitVec.ofNat 64 (srcBs.length - 48)) 16 ∗
          ptsToUninit rb.x0 (srcBs.length - 64) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (srcBs.length - 32)) 32 ∗
          StackBelow rb.sp 0)) (by sep_cancel) ?_
      memcpy_store_uninit 0xd8 (srcBs.length - 64) 16
      refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn _ ∗
        ptsTo rb.x1 dq srcBs ∗ ptsToUninit (rb.x0 + BitVec.ofNat 64 (srcBs.length - 48)) 16 ∗
        (ptsToUninit rb.x0 (srcBs.length - 64) ∗
          ptsTo (rb.x0 + BitVec.ofNat 64 (srcBs.length - 64)) .full
            (AtomSep.Pure.readSlice srcBs (srcBs.length - 64) 16) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (srcBs.length - 32)) 32 ∗
          StackBelow rb.sp 0)) (by sep_cancel) ?_
      memcpy_store_uninit 0xdc (srcBs.length - 48) 16
      refine Reaches.bupd_left (frame_reanchor_97_128 hdst_bound hn_lo97 hn_hi) ?_
      memcpy_store 0xe0 0 16
      memcpy_store 0xe4 16 16
      memcpy_store 0xe8 32 16
      memcpy_store 0xec 48 16
      rw [show max (max (max (max 0 (0 + 16)) (16 + 16)) (32 + 16)) (48 + 16) = 64 by omega]
      refine Reaches.mono_pre (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn _ ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length (srcBs.length - 32) ∗
        StackBelow rb.sp 0)
        (by rw [← combine_97_128 hdst_bound hn_lo97 hn_hi]; sep_cancel) ?_
      memcpy_store 0xf0 (srcBs.length - 32) 16
      memcpy_store 0xf4 (srcBs.length - 16) 16
      rw [show max (max (srcBs.length - 32) ((srcBs.length - 32) + 16))
            ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
      memcpy_ret 0xf8
  · have hn_hi64 : srcBs.length ≤ 64 := hi_false_to_le (by decide) hlen hgt64
    memcpy_store 0xa8 0 16
    memcpy_store 0xac 16 16
    memcpy_store 0xb0 (srcBs.length - 32) 16
    memcpy_store 0xb4 (srcBs.length - 16) 16
    rw [show max (max (max (max 0 (0 + 16)) (16 + 16)) ((srcBs.length - 32) + 16))
          ((srcBs.length - 16) + 16) = srcBs.length by omega, dstPrefix_full]
    memcpy_ret 0xb8

/-! ## 4. Large Size Case (`129 ≤ n`): Destination-Aligned 64-Byte Loop & Epilogue -/

private theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) = x.toNat % 16
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

private theorem and_not15_eq_sub_and15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64) := by
  have hmask : ∀ j : Fin 64,
      (0xfffffffffffffff0#64 : BitVec 64).getLsbD j.val = decide (4 ≤ j.val) := by decide
  have hlsl : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hm := hmask ⟨i, hi⟩
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hi,
      decide_true, Bool.true_and, hm]
    by_cases h4 : i < 4
    · simp [h4, show ¬ (4 ≤ i) by omega]
    · simp [h4, show 4 ≤ i by omega]
  have hsum : (x &&& 0xfffffffffffffff0#64) + (x &&& 15#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [hlsl, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, and_15_toNat_eq_mod]
    have hdiv : (x.toNat / 16) * 16 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt
    rw [Nat.mod_eq_of_lt hdiv, show (x.toNat / 16) * 16 = 16 * (x.toNat / 16) by omega,
        Nat.div_add_mod, Nat.mod_eq_of_lt x.isLt]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

private theorem sub_low_eq_add_head_sub16 (base : BitVec 64) {low : Nat} (hlow : low < 16) :
    base - BitVec.ofNat 64 low = base + BitVec.ofNat 64 (16 - low) - 16#64 := by
  have h16 : (16#64 : BitVec 64) = BitVec.ofNat 64 (16 - low) + BitVec.ofNat 64 low := by
    rw [← BitVec.ofNat_add, show (16 - low) + low = 16 by omega]
  rw [h16, ← BitVec.sub_sub, BitVec.add_sub_cancel]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem extract_single_byte_ptsTo {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {idx : Nat} (hidx : idx < bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs ⊢
      ptsTo (addr + BitVec.ofNat 64 idx) dq (AtomSep.Pure.readSlice bs idx 1) := by
  have hsplit : bs = bs.take idx ++ (AtomSep.Pure.readSlice bs idx 1 ++ bs.drop (idx + 1)) := by
    rw [← List.append_assoc, take_append_readSlice, List.take_append_drop]
  have hlen_t : (bs.take idx).length = idx := List.length_take_of_le (by omega)
  have hlen_s : (AtomSep.Pure.readSlice bs idx 1).length = 1 :=
    AtomSep.Pure.readSlice_length (by omega)
  have hlen_d : (bs.drop (idx + 1)).length = bs.length - (idx + 1) := List.length_drop
  conv => lhs; rw [hsplit]
  rw [ptsTo_append (by rw [hlen_t, List.length_append, hlen_s, hlen_d]; omega), hlen_t]
  rw [ptsTo_append (by rw [hlen_s, hlen_d]; omega)]
  exact Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

/-- Disjointness of `ptsTo dst .full (srcBs.take 16)` and `ptsTo src dq srcBs` guarantees
    `srcBs.length + (dst &&& 15#64).toNat < 2 ^ 64` whenever `16 ≤ srcBs.length`. -/
private theorem len_add_low_lt_two_pow_64 {dst src : BitVec 64} {dq : Dfrac}
    {srcBs : List (BitVec 8)} {R : SepProp}
    (hdst_bound : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : src.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lt : srcBs.length < 2 ^ 64)
    (hn_16 : 16 ≤ srcBs.length) :
    (ptsTo dst .full (srcBs.take 16) ∗ ptsTo src dq srcBs ∗ R) ⊢
      ⌜srcBs.length + (dst &&& 15#64).toNat < 2 ^ 64⌝ := by
  by_cases hlt : srcBs.length + (dst &&& 15#64).toNat < 2 ^ 64
  · exact pure_intro hlt
  · have hmod := and_15_toNat_eq_mod dst
    have hlow_lt : (dst &&& 15#64).toNat < 16 := by rw [hmod]; exact Nat.mod_lt _ (by decide)
    have hlow_pos : 1 ≤ (dst &&& 15#64).toNat := by omega
    have hdst_pos : 1 ≤ dst.toNat := by
      cases hd : dst.toNat with
      | zero => rw [hd] at hmod; omega
      | succ _ => omega
    have hdst_le15 : dst.toNat ≤ 15 := by omega
    have hsrc_le15 : src.toNat ≤ 15 := by omega
    let i0 := 15 - dst.toNat
    let i1 := 15 - src.toNat
    have hlen_t16 : (srcBs.take 16).length = 16 := List.length_take_of_le hn_16
    have hi0_lt : i0 < (srcBs.take 16).length := by omega
    have hi1_lt : i1 < srcBs.length := by omega
    have haddr0 : dst + BitVec.ofNat 64 i0 = 15#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i0 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show dst.toNat + i0 < 2 ^ 64 by omega)]
      show dst.toNat + (15 - dst.toNat) = 15
      omega
    have haddr1 : src + BitVec.ofNat 64 i1 = 15#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i1 < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show src.toNat + i1 < 2 ^ 64 by omega)]
      show src.toNat + (15 - src.toNat) = 15
      omega
    have hext0 :
        ptsTo dst .full (srcBs.take 16) ⊢
          ptsTo 15#64 .full (AtomSep.Pure.readSlice (srcBs.take 16) i0 1) := by
      rw [← haddr0]
      exact extract_single_byte_ptsTo hi0_lt (by rw [hlen_t16]; omega)
    have hext1 :
        ptsTo src dq srcBs ⊢ ptsTo 15#64 dq (AtomSep.Pure.readSlice srcBs i1 1) := by
      rw [← haddr1]
      exact extract_single_byte_ptsTo hi1_lt (by omega)
    have hpos0 : 0 < (AtomSep.Pure.readSlice (srcBs.take 16) i0 1).length := by
      rw [AtomSep.Pure.readSlice_length (by omega)]; omega
    have hpos1 : 0 < (AtomSep.Pure.readSlice srcBs i1 1).length := by
      rw [AtomSep.Pure.readSlice_length (by omega)]; omega
    have hfalse : (ptsTo dst .full (srcBs.take 16) ∗ ptsTo src dq srcBs ∗ R) ⊢ ⌜False⌝ := by
      refine Entails.trans (sepConj_mono hext0 (sepConj_elim_left _ _)) ?_
      refine Entails.trans (sepConj_mono_right _ hext1) ?_
      exact ptsTo_disjoint_full hpos0 hpos1
    exact Entails.trans hfalse (pure_elim False.elim)

private theorem assoc_for_bound (A B C D E F : SepProp) :
    (A ∗ B ∗ C ∗ (D ∗ E) ∗ F) ⊢ (D ∗ C ∗ (A ∗ B ∗ E ∗ F)) := by
  sep_perm

private theorem x3_step_64 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff - 16#64 + 64#64 =
      base + BitVec.ofNat 64 (curOff + 64) - 16#64 := by
  have h1 : (64#64 : BitVec 64) = 16#64 + 48#64 := rfl
  have hsum :
      (base + BitVec.ofNat 64 curOff - 16#64 + 64#64) + 16#64 =
        base + BitVec.ofNat 64 (curOff + 64) := by
    rw [h1, ← BitVec.add_assoc (base + BitVec.ofNat 64 curOff - 16#64), BitVec.sub_add_cancel,
        BitVec.add_assoc (base + _), show (48#64 : BitVec 64) + 16#64 = 64#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hsum, BitVec.add_sub_cancel]

private theorem memcpy_epilogue_ge_129 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (curOff k : Nat)
    (x1Init x2Init x14Init : BitVec 64) (psInit : PState)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_64 : 64 ≤ srcBs.length)
    (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k)
    (hcur_bnd : curOff + 64 ≤ srcBs.length)
    (htail_cov : srcBs.length - 64 ≤ curOff + 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x158)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := x1Init,
          x2 := x2Init,
          x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init,
          pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  memcpy_load 0x158 (srcBs.length - 64) 16
  memcpy_store 0x15c curOff 16
  memcpy_load 0x160 (srcBs.length - 48) 16
  memcpy_store 0x164 (curOff + 16) 16
  memcpy_load 0x168 (srcBs.length - 32) 16
  memcpy_store 0x16c (curOff + 32) 16
  memcpy_load 0x170 (srcBs.length - 16) 16
  memcpy_store 0x174 (curOff + 48) 16
  memcpy_store 0x178 (srcBs.length - 64) 16
  memcpy_store 0x17c (srcBs.length - 48) 16
  memcpy_store 0x180 (srcBs.length - 32) 16
  memcpy_store 0x184 (srcBs.length - 16) 16
  rw [show max (max (max (max (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16))
        ((curOff + 32) + 16)) ((curOff + 48) + 16)) ((srcBs.length - 64) + 16))
        ((srcBs.length - 48) + 16)) ((srcBs.length - 32) + 16)) ((srcBs.length - 16) + 16) =
        srcBs.length by omega, dstPrefix_full]
  memcpy_ret 0x188

set_option maxHeartbeats 400000 in
private theorem memcpy_loop_ge_129 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (extra curOff curRem k : Nat)
    (x14Init : BitVec 64) (psInit : PState) (rb : MachineRegs)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lt : srcBs.length < 2 ^ 64)
    (hk_le : k ≤ srcBs.length)
    (hcur_le_k : curOff ≤ k)
    (hsum : curOff + 128 + curRem = srcBs.length)
    (hrem_lo : extra * 64 + 1 ≤ curRem)
    (hrem_hi : curRem ≤ (extra + 1) * 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x130)
      (CodeAtomLoaded memcpyAtom pl ∗
        regsOwn { rb with
          x1 := rb.x1 + BitVec.ofNat 64 (curOff + 48),
          x2 := BitVec.ofNat 64 curRem,
          x3 := rb.x0 + BitVec.ofNat 64 curOff - 16#64,
          x4 := rb.x1 + BitVec.ofNat 64 srcBs.length,
          x5 := rb.x0 + BitVec.ofNat 64 srcBs.length,
          x6 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 0,
          x7 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs curOff 16) 8,
          x8 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 0,
          x9 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 16) 16) 8,
          x10 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 0,
          x11 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 32) 16) 8,
          x12 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 0,
          x13 := word64OfBytesLE (AtomSep.Pure.readSlice srcBs (curOff + 48) 16) 8,
          x14 := x14Init,
          pstate := psInit } ∗
        ptsTo rb.x1 dq srcBs ∗
        DstPrefix rb.x0 srcBs srcBs.length k ∗ StackBelow rb.sp 0)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb.sp 0 ∗
            (ptsTo rb.x0 .full srcBs ∗ ptsTo rb.x1 dq srcBs ∗ ⌜rb'.x0 = rb.x0⌝)) := by
  have _ := hdst_bound
  induction extra generalizing curOff curRem k psInit with
  | zero =>
    memcpy_store 0x130 curOff 16
    memcpy_load  0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16
    memcpy_load  0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16
    memcpy_load  0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16
    memcpy_load  0x14c (curOff + 112) 16
    sym_steps 1
    sym_branch hhi
    · exfalso
      have hgt64 : 64 + 1 ≤ curRem :=
        hi_true_to_le (by decide)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega
    · rw [x3_step_64]
      norm_regs
      refine Reaches.mono_pre ?_
        (memcpy_epilogue_ge_129 rb (curOff + 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (rb.x1 + BitVec.ofNat 64 (curOff + 112))
          (BitVec.ofNat 64 curRem - 64#64) x14Init
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show curOff + 48 + 64 = curOff + 112 by omega,
        show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega]
      sep_perm
  | succ extra ih =>
    memcpy_store 0x130 curOff 16
    memcpy_load  0x134 (curOff + 64) 16
    memcpy_store 0x138 (curOff + 16) 16
    memcpy_load  0x13c (curOff + 80) 16
    memcpy_store 0x140 (curOff + 32) 16
    memcpy_load  0x144 (curOff + 96) 16
    memcpy_store 0x148 (curOff + 48) 16
    memcpy_load  0x14c (curOff + 112) 16
    sym_steps 1
    sym_branch hhi
    · have hx2_step : BitVec.ofNat 64 curRem - 64#64 = BitVec.ofNat 64 (curRem - 64) :=
        bv64_ofNat_sub (by omega)
      rw [x3_step_64, hx2_step, show curOff + 48 + 64 = (curOff + 64) + 48 by omega]
      norm_regs
      refine Reaches.mono_pre ?_
        (ih (curOff + 64) (curRem - 64)
          (max (max (max (max k (curOff + 16)) ((curOff + 16) + 16)) ((curOff + 32) + 16))
            ((curOff + 48) + 16))
          (subPState (BitVec.ofNat 64 curRem) 64#64)
          (by omega) (by omega) (by omega) (by omega) (by omega))
      simp only [show (curOff + 64) + 16 = curOff + 80 by omega,
        show (curOff + 64) + 32 = curOff + 96 by omega,
        show (curOff + 64) + 48 = curOff + 112 by omega]
      sep_perm
    · exfalso
      have hle64 : curRem ≤ 64 :=
        hi_false_to_le (by decide)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) hhi
      omega

private theorem memcpy_case_ge_129 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dq : Dfrac} {srcBs : List (BitVec 8)}
    (rb : MachineRegs) (ps : PState)
    (hx2 : rb.x2 = BitVec.ofNat 64 srcBs.length)
    (hdst_bound : rb.x0.toNat + srcBs.length ≤ 2 ^ 64)
    (hsrc_bound : rb.x1.toNat + srcBs.length ≤ 2 ^ 64)
    (hn_lo : 129 ≤ srcBs.length) (hn_lt : srcBs.length < 2 ^ 64) :
    Reaches onExit (pl.atomAddr memcpyAtom.id + BitVec.ofNat 64 0x100)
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
  let n := srcBs.length
  let low := (rb.x0 &&& 15#64).toNat
  let head := 16 - low
  have hlow_lt : low < 16 := by
    change (rb.x0 &&& 15#64).toNat < 16
    rw [and_15_toNat_eq_mod]; exact Nat.mod_lt _ (by decide)
  have hhead_le16 : head ≤ 16 := by omega
  have hx14_eq : rb.x0 &&& 15#64 = BitVec.ofNat 64 low := bv64_eq_ofNat_toNat _
  have hx3_eq : rb.x0 &&& 0xfffffffffffffff0#64 = rb.x0 - BitVec.ofNat 64 low := by
    rw [and_not15_eq_sub_and15, hx14_eq]
  have hx2_add : rb.x2 + BitVec.ofNat 64 low = BitVec.ofNat 64 (n + low) := by
    rw [hx2, ← BitVec.ofNat_add]
  memcpy_load 0x100 0 16
  sym_steps 4
  rw [hx14_eq, hx3_eq, hx2_add]
  memcpy_load 0x114 head 16
  memcpy_store 0x118 0 16
  apply Reaches.assert_pure (φ := n + low < 2 ^ 64)
  · unfold DstPrefix
    rw [show max 0 (0 + 16) = 16 by omega]
    exact Entails.trans (assoc_for_bound _ _ _ _ _ _)
      (len_add_low_lt_two_pow_64 hdst_bound hsrc_bound hn_lt (by omega))
  intro hm_lt
  memcpy_load 0x11c (head + 16) 16
  memcpy_load 0x120 (head + 32) 16
  memcpy_load 0x124 (head + 48) 16
  sym_steps 1
  have hm_toNat : n + low = (BitVec.ofNat 64 (n + low)).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]
  sym_branch hle144
  · have hm_le144 : n + low ≤ 144 := ls_true_to_le (by decide) hm_toNat hle144
    rw [sub_low_eq_add_head_sub16 rb.x0 hlow_lt]
    norm_regs
    refine Reaches.mono_pre ?_
      (memcpy_epilogue_ge_129 rb head (max 0 (0 + 16))
        (rb.x1 - BitVec.ofNat 64 low + 64#64)
        (BitVec.ofNat 64 (n + low) - 144#64)
        (BitVec.ofNat 64 low)
        (subPState (BitVec.ofNat 64 (n + low)) 144#64)
        hdst_bound (by omega) (by omega) (by omega) (by omega) (by omega))
    sep_perm
  · have hm_ge145 : 145 ≤ n + low := ls_false_to_le (by decide) hm_toNat hle144
    let rem := (n + low) - 144
    let extra := (rem - 1) / 64
    have hx1_init : rb.x1 - BitVec.ofNat 64 low + 64#64 = rb.x1 + BitVec.ofNat 64 (head + 48) :=
      sub_low_add_lit (by omega) (by omega)
    have hx2_init : BitVec.ofNat 64 (n + low) - 144#64 = BitVec.ofNat 64 rem :=
      bv64_ofNat_sub (by omega)
    rw [sub_low_eq_add_head_sub16 rb.x0 hlow_lt, hx1_init, hx2_init]
    norm_regs
    refine Reaches.mono_pre ?_
      (memcpy_loop_ge_129 extra head rem (max 0 (0 + 16))
        (BitVec.ofNat 64 low)
        (subPState (BitVec.ofNat 64 (n + low)) 144#64) rb
        hdst_bound hn_lt (by omega) (by omega) (by omega) (by omega) (by omega))
    sep_perm

/-! ## 5. Top-Level `memcpy` Atom & `@[fn_spec "memcpy"]` Contracts -/

private theorem lo_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x < BitVec.ofNat 64 c) = true) : len + 1 ≤ c := by
  have hlt : x < BitVec.ofNat 64 c := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt
  omega

private theorem lo_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (x < BitVec.ofNat 64 c) = false) : c ≤ len := by
  have hnlt : ¬ (x < BitVec.ofNat 64 c) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  omega

private theorem tbz_false_ge_of_le {b : Nat} {x : BitVec 64} {len : Nat}
    (hlen : len = x.toNat)
    (h : (!x.getLsbD b) = false) : 2 ^ b ≤ len := by
  have hbit : x.getLsbD b = true := by
    cases hb_val : x.getLsbD b
    · rw [hb_val] at h; simp at h
    · rfl
  rw [BitVec.getLsbD] at hbit
  have hle : 2 ^ b ≤ x.toNat := Nat.ge_two_pow_of_testBit hbit
  omega

private theorem tbz_true_lt8_of_le15 {x : BitVec 64} {len : Nat}
    (hlen : len = x.toNat) (hle15 : len ≤ 15)
    (h : (!x.getLsbD 3) = true) : len ≤ 7 := by
  have hbit : x.getLsbD 3 = false := by
    cases hb_val : x.getLsbD 3
    · rfl
    · rw [hb_val] at h; simp at h
  rw [BitVec.getLsbD, ← hlen] at hbit
  have hfin : ∀ k : Fin 16, k.val.testBit 3 = false → k.val ≤ 7 := by decide
  exact hfin ⟨len, by omega⟩ hbit

private theorem tbz_true_lt4_of_le7 {x : BitVec 64} {len : Nat}
    (hlen : len = x.toNat) (hle7 : len ≤ 7)
    (h : (!x.getLsbD 2) = true) : len ≤ 3 := by
  have hbit : x.getLsbD 2 = false := by
    cases hb_val : x.getLsbD 2
    · rfl
    · rw [hb_val] at h; simp at h
  rw [BitVec.getLsbD, ← hlen] at hbit
  have hfin : ∀ k : Fin 8, k.val.testBit 2 = false → k.val ≤ 3 := by decide
  exact hfin ⟨len, by omega⟩ hbit

private theorem bne_zero_to_pos {x : BitVec 64} {len : Nat}
    (hlen : len = x.toNat) (h : (x == 0#64) = false) : 1 ≤ len := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hx0 : x = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hlen, hz]; rfl)
  rw [hx0] at h
  contradiction

/-- `memcpyAtom` satisfies `memcpyUninitSpec dq srcBs`. -/
theorem memcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [memcpyUninitSpec]
  apply Reaches.assert_pure
    (φ := srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hlen, hdst_bound, hsrc_bound⟩
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ ptsTo rb.x1 dq srcBs ∗
      ptsToUninit rb.x0 rb.x2.toNat ∗ StackBelow rb.sp 0)
    (by sep_cancel) ?_
  have hx2_eq : rb.x2 = BitVec.ofNat 64 srcBs.length := hlen ▸ bv64_eq_ofNat_toNat rb.x2
  have hdst_bound' : rb.x0.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  have hsrc_bound' : rb.x1.toNat + srcBs.length ≤ 2 ^ 64 := by rwa [hlen]
  have hn_lt : srcBs.length < 2 ^ 64 := hlen ▸ rb.x2.isLt
  have hx4_eq : rb.x1 + rb.x2 = rb.x1 + BitVec.ofNat 64 srcBs.length := by rw [hx2_eq]
  have hx5_eq : rb.x0 + rb.x2 = rb.x0 + BitVec.ofNat 64 srcBs.length := by rw [hx2_eq]
  sym_steps 3
  sym_branch hgt128
  · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
    norm_regs
    refine Reaches.mono_pre ?_
      (memcpy_case_ge_129 rb (subPState rb.x2 128#64)
        hx2_eq hdst_bound' hsrc_bound'
        (hi_true_to_le (c := 128) (by decide) hlen hgt128) hn_lt)
    sep_perm
  · have hle128 : srcBs.length ≤ 128 :=
      hi_false_to_le (c := 128) (by decide) hlen hgt128
    sym_steps 1
    sym_branch hgt32
    · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
      norm_regs
      refine Reaches.mono_pre ?_
        (memcpy_case_33_128 rb (subPState rb.x2 32#64)
          hlen hdst_bound' (hi_true_to_le (c := 32) (by decide) hlen hgt32) hle128)
      sep_perm
    · have hle32 : srcBs.length ≤ 32 := hi_false_to_le (c := 32) (by decide) hlen hgt32
      sym_steps 1
      sym_branch hlt16
      · have hle15 : srcBs.length ≤ 15 := by
          have := lo_true_to_le (c := 16) (by decide) hlen hlt16; omega
        sym_branch htbz3
        · have hle7 : srcBs.length ≤ 7 := tbz_true_lt8_of_le15 hlen hle15 htbz3
          sym_branch htbz2
          · have hle3 : srcBs.length ≤ 3 := tbz_true_lt4_of_le7 hlen hle7 htbz2
            sym_branch hzero
            · have hx2_0 : rb.x2 = 0#64 := LawfulBEq.eq_of_beq hzero
              have hnil : srcBs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hx2_0])
              subst hnil
              rw [← hlen]
              simp only [List.length_nil, ptsToUninit_zero, ptsTo_nil, emp_sepConj]
              sym_ret
            · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
              norm_regs
              refine Reaches.mono_pre ?_
                (memcpy_case_1_3 rb (subPState rb.x2 16#64) hx2_eq hdst_bound'
                  (bne_zero_to_pos hlen hzero) hle3)
              sep_perm
          · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
            norm_regs
            refine Reaches.mono_pre ?_
              (memcpy_case_4_7 rb (subPState rb.x2 16#64) hdst_bound'
                (tbz_false_ge_of_le (b := 2) hlen htbz2) hle7)
            sep_perm
        · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
          norm_regs
          refine Reaches.mono_pre ?_
            (memcpy_case_8_15 rb (subPState rb.x2 16#64) hdst_bound'
              (tbz_false_ge_of_le (b := 3) hlen htbz3) hle15)
          sep_perm
      · rw [← hlen, dstPrefix_zero rb.x0 srcBs srcBs.length, hx4_eq, hx5_eq]
        norm_regs
        refine Reaches.mono_pre ?_
          (memcpy_case_16_32 rb (subPState rb.x2 16#64) hdst_bound'
            (lo_false_to_le (c := 16) (by decide) hlen hlt16) hle32)
        sep_perm

/-- `memcpyAtom` satisfies `memcpySpec dq dstBs srcBs`. -/
theorem memcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memcpySpec]
  apply Reaches.assert_pure
    (φ := dstBs.length = rb.x2.toNat ∧ srcBs.length = rb.x2.toNat ∧
      rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64)
    (by sep_cancel)
  rintro ⟨hdst_len, _⟩
  exact Reaches.bupd_left
    (Q := CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (⌜srcBs.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsToUninit rb.x0 rb.x2.toNat ∗ ptsTo rb.x1 dq srcBs))
    (by rw [← hdst_len]; sep_frame)
    (memcpy_uninit_atom_ok onExit pl dq srcBs rb cap hsp hcap)

@[fn_spec "memcpy"]
theorem memcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  rw [hsym]
  exact memcpy_uninit_atom_ok onExit pl dq srcBs

@[fn_spec "memcpy"]
theorem memcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  rw [hsym]
  exact memcpy_atom_ok onExit pl dq dstBs srcBs

end VerifiedLibraries.MuslRust

end
