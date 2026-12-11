/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base
import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8NonAscii

/-!
# `core::str::converts::from_utf8` & `<str>::from_utf8` Proof (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8`)

Verifies:
1. `rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom` (`624` B / `156` instructions,
   backed by `.rodata` `UTF8_CHAR_WIDTH` table `lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom`),
   covering the 16-byte SWAR ASCII fast path (`+0x054`), scalar tail (`+0x070`, `+0x078`),
   outer validation loop (`+0x02c`, `+0x034`), and non-ASCII multi-byte dispatch (`+0x090`),
   registering `@[fn_spec "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8"]` via `#derive_fn_specs`.
2. `rNvMNtCs2kXltWtc1W_4core3stre9from_utf8Atom` (`4` B tail-call wrapper `b converts::from_utf8`),
   registering `@[fn_spec "_RNvMNtCs2kXltWtc1W_4core3stre9from_utf8"]` via `#derive_fn_specs alias`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.ABI.Rust

/-! ## 1. 16-Byte SWAR ASCII Chunk Lemma -/

private theorem leBytes64_ascii_of_mask0 {w : BitVec 64}
    (hm : (w &&& 0x8080808080808080#64) = 0#64) :
    ∀ b ∈ leBytes64 w, b.toNat < 128 := by
  intro b hb
  dsimp [leBytes64] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  have hbit (k : Nat) (_hk : 8 * k + 7 < 64)
      (hmk : (0x8080808080808080#64 : BitVec 64).getLsbD (8 * k + 7) = true) :
      (w.extractLsb' (8 * k) 8).toNat < 128 := by
    apply Pure.byteSign7FalseLt128
    rw [BitVec.getLsbD_extractLsb']
    have h78 : decide (7 < 8) = true := rfl
    rw [h78, Bool.true_and]
    have hc := congrArg (·.getLsbD (8 * k + 7)) hm
    rw [BitVec.getLsbD_and, hmk, Bool.and_true, BitVec.getLsbD_zero] at hc
    exact hc
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hbit 0 (by decide) (by decide)
  · exact hbit 1 (by decide) (by decide)
  · exact hbit 2 (by decide) (by decide)
  · exact hbit 3 (by decide) (by decide)
  · exact hbit 4 (by decide) (by decide)
  · exact hbit 5 (by decide) (by decide)
  · exact hbit 6 (by decide) (by decide)
  · exact hbit 7 (by decide) (by decide)

private theorem mask64_or_eq_zero {a b : BitVec 64}
    (h : ((a ||| b) &&& 0x8080808080808080#64) = 0#64) :
    (a &&& 0x8080808080808080#64) = 0#64 ∧ (b &&& 0x8080808080808080#64) = 0#64 := by
  have hbool {x y z : Bool} (hb : ((x || y) && z) = false) :
      (x && z) = false ∧ (y && z) = false := by
    cases x <;> cases y <;> cases z <;> simp_all
  constructor
  · ext i hi
    have hbit := congrArg (fun x => x[i]'hi) h
    rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hbit
    rw [BitVec.getElem_and, BitVec.getElem_zero]
    exact (hbool hbit).1
  · ext i hi
    have hbit := congrArg (fun x => x[i]'hi) h
    rw [BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_zero] at hbit
    rw [BitVec.getElem_and, BitVec.getElem_zero]
    exact (hbool hbit).2

private theorem isUtf8_take_chunk16 {inBytes : List (BitVec 8)} {idx : Nat}
    (h16 : idx + 16 ≤ inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hm : (((word64OfBytesLE (readSlice inBytes idx 16) 8 |||
             word64OfBytesLE (readSlice inBytes idx 16) 0) &&&
            0x8080808080808080#64) == 0#64) = true) :
    Pure.isUtf8 (inBytes.take (idx + 16)) = true := by
  let s16 := readSlice inBytes idx 16
  have hs16_len : s16.length = 16 := by simp [s16, readSlice]; omega
  obtain ⟨hm8, hm0⟩ := mask64_or_eq_zero (beq_iff_eq.mp hm)
  have ht0 : s16.take 8 = leBytes64 (word64OfBytesLE s16 0) := by
    simpa using (leBytes64_word64OfBytesLE (xs := s16) (off := 0) (by omega)).symm
  have ht8 : s16.drop 8 = leBytes64 (word64OfBytesLE s16 8) := by
    have h := (leBytes64_word64OfBytesLE (xs := s16) (off := 8) (by omega)).symm
    have htk8 : (s16.drop 8).take 8 = s16.drop 8 := List.take_of_length_le (by simp [hs16_len])
    rwa [htk8] at h
  have hs16_ascii : ∀ b ∈ s16, b.toNat < 128 := by
    rw [← List.take_append_drop 8 s16, ht0, ht8]
    intro b hb
    rcases List.mem_append.mp hb with hb0 | hb8
    · exact leBytes64_ascii_of_mask0 hm0 b hb0
    · exact leBytes64_ascii_of_mask0 hm8 b hb8
  apply Pure.isUtf8_take_step htk
  change Pure.isUtf8 s16 = true
  rw [← List.append_nil s16, Pure.isUtf8_append_ascii hs16_ascii]
  rfl

/-! ## 2. Scalar Tail, 16-Byte SWAR ASCII Loop, & Outer Validation Loop -/

private theorem fromUtf8_tail_078
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx0 : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hnon090 : ∀ (rbN : MachineRegs) (idxN : Nat) (hidxN : idxN < inBytes.length),
      idx0 ≤ idxN →
      rbN.x13 = BitVec.zeroExtend 64 (BitVec.signExtend 32 (inBytes[idxN]'hidxN)) →
      (inBytes[idxN]'hidxN).getLsbD 7 = true →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x090#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    ∀ (rem : Nat) (idx : Nat) (rb : MachineRegs),
      rem = inBytes.length - idx →
      idx0 ≤ idx →
      idx < inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rb →
      rb.x9 = BitVec.ofNat 64 idx →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x078#64)
        (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
        (fromUtf8Post rb0 inPtr dqIn inBytes)
  | 0, _, _, hrem, _, hidx, _, _, _ => by omega
  | rem' + 1, idx, rb, hrem, hge0, hidx, htk, hr, hx9 => by
    have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
    have _hin_bnd := hb.in_bnd
    dsimp only [fromUtf8State]
    norm_regs
    conv => arg 3; rw [hr.hx0, hr.hx1, hx9]
    ptsTo_focus inPtr idx 1
    conv => arg 3; rw [utf8ReadSlice_one_getElem hidx]
    sym_step
    conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx]
    ptsTo_unfocus inPtr
    sym_branch hsign
    · sym_steps to 0x030
      sym_branch hhs0
      · exfalso
        rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs0
        have := of_decide_eq_true hhs0; omega
      · ptsTo_focus inPtr idx 1
        conv => arg 3; rw [utf8ReadSlice_one_getElem hidx]
        sym_step
        conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx]
        ptsTo_unfocus inPtr
        sym_branch hsign2
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (hnon090 rb1 idx hidx hge0 rfl hsign htk (fromUtf8Regs_step hr) rfl)
    · have htk1 : Pure.isUtf8 (inBytes.take (idx + 1)) = true :=
        Pure.isUtf8_take_ascii1 hidx hsign htk
      sym_steps to 0x088
      conv => arg 3; simp only [← BitVec.ofNat_add]
      sym_branch hne
      · rw [utf8Bv64_ne_iff_nat hlen_lt (by omega)] at hne
        have _hidx_ne : inBytes.length ≠ idx + 1 := of_decide_eq_true hne
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_tail_078 hb hnon090 rem' (idx + 1) rb1 (by omega) (by omega) (by omega)
            htk1 (fromUtf8Regs_step hr) rfl)
      · rw [utf8Bv64_ne_iff_nat hlen_lt (by omega)] at hne
        have _hidx_eq : inBytes.length = idx + 1 := by have := of_decide_eq_false hne; omega
        have hok : Pure.isUtf8 inBytes = true := by
          rwa [List.take_of_length_le (by omega)] at htk1
        sym_steps to 0x20c
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_ok_20c hb (fromUtf8Regs_step hr) hok)

private theorem fromUtf8_at_070
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx0 idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (hge0 : idx0 ≤ idx)
    (hidx_le : idx ≤ inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hnon090 : ∀ (rbN : MachineRegs) (idxN : Nat) (hidxN : idxN < inBytes.length),
      idx0 ≤ idxN →
      rbN.x13 = BitVec.zeroExtend 64 (BitVec.signExtend 32 (inBytes[idxN]'hidxN)) →
      (inBytes[idxN]'hidxN).getLsbD 7 = true →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x090#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x070#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hr.hx1, hx9]
  sym_steps to 0x074
  sym_branch hhs
  · rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs
    have hge : inBytes.length ≤ idx := of_decide_eq_true hhs
    have hok : Pure.isUtf8 inBytes = true := by rwa [List.take_of_length_le hge] at htk
    sym_steps to 0x030
    sym_branch hhs2
    · sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_ok_20c hb (fromUtf8Regs_step hr) hok)
    · exfalso
      rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs2
      have := of_decide_eq_false hhs2; omega
  · rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs
    have hidx_lt : idx < inBytes.length := by have := of_decide_eq_false hhs; omega
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_tail_078 hb hnon090 (inBytes.length - idx) idx rb1 rfl hge0 hidx_lt htk
        (fromUtf8Regs_step hr) rfl)

private theorem fromUtf8_fast16_054
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx0 : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hnon090 : ∀ (rbN : MachineRegs) (idxN : Nat) (hidxN : idxN < inBytes.length),
      idx0 ≤ idxN →
      rbN.x13 = BitVec.zeroExtend 64 (BitVec.signExtend 32 (inBytes[idxN]'hidxN)) →
      (inBytes[idxN]'hidxN).getLsbD 7 = true →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x090#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    ∀ (rem : Nat) (idx : Nat) (rb : MachineRegs),
      rem = inBytes.length - idx →
      idx0 ≤ idx →
      idx ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rb →
      rb.x9 = BitVec.ofNat 64 idx →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x054#64)
        (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
        (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx rb hrem hge0 hidx_le htk hr hx9
    have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
    have _hin_bnd := hb.in_bnd
    let lim := if inBytes.length < 15 then 0 else inBytes.length - 15
    have hlim_le : lim ≤ inBytes.length := by dsimp [lim]; split <;> omega
    dsimp only [fromUtf8State]
    norm_regs
    conv => arg 3; rw [hr.hx0, hr.hx10, hx9]
    sym_steps to 0x058
    sym_branch hhs
    · sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_at_070 hb (fromUtf8Regs_step hr) rfl hge0 hidx_le htk hnon090)
    · rw [utf8Bv64_le_iff_nat (by omega) (by omega)] at hhs
      have hidx_lim : idx < lim := by have := of_decide_eq_false hhs; omega
      have h16 : idx + 16 ≤ inBytes.length := by
        dsimp [lim] at hidx_lim; split at hidx_lim <;> omega
      have _hsl16 : (readSlice inBytes idx 16).length = 16 := by
        simp [readSlice]; omega
      sym_step
      ptsTo_focus inPtr idx 16
      sym_step
      ptsTo_unfocus inPtr
      sym_steps to 0x06c
      sym_branch hchunk
      · have htk16 : Pure.isUtf8 (inBytes.take (idx + 16)) = true :=
          isUtf8_take_chunk16 h16 htk hchunk
        sym_step
        conv => arg 3; simp only [← BitVec.ofNat_add]
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (ih (inBytes.length - (idx + 16)) (by omega) (idx + 16) rb1
            rfl (by omega) h16 htk16 (fromUtf8Regs_step hr) rfl)
      · sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_at_070 hb (fromUtf8Regs_step hr) rfl hge0 hidx_le htk hnon090)

private theorem fromUtf8_body_034
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (hidx_lt : idx < inBytes.length)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hloop : ∀ (idxN : Nat) (rbN : MachineRegs),
      idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x02c#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x034#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  have _hin_bnd := hb.in_bnd
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hr.hx0, hx9]
  ptsTo_focus inPtr idx 1
  conv => arg 3; rw [utf8ReadSlice_one_getElem hidx_lt]
  sym_step
  conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx_lt]
  ptsTo_unfocus inPtr
  sym_branch hsign
  · sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_non_ascii_090 hb (fromUtf8Regs_step hr) rfl hidx_lt rfl hsign htk
        (fun rbN idxN hgt hle htkN hrN hx9N => hloop idxN rbN hgt hle htkN hrN hx9N))
  · sym_steps to 0x044
    sym_branch _halgn
    · sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_fast16_054 (idx0 := idx) hb
          (fun rbN idxN hltN hge0 hx13N hsignN htkN hrN hx9N =>
            fromUtf8_non_ascii_090 hb hrN hx9N hltN hx13N hsignN htkN
              (fun rbM idxM hgtM hleM htkM hrM hx9M =>
                hloop idxM rbM (by omega) hleM htkM hrM hx9M))
          (inBytes.length - idx) idx rb1 rfl (Nat.le_refl _) (by omega) htk
          (fromUtf8Regs_step hr) rfl)
    · have htk1 : Pure.isUtf8 (inBytes.take (idx + 1)) = true :=
        Pure.isUtf8_take_ascii1 hidx_lt hsign htk
      sym_steps to 0x02c
      conv => arg 3; simp only [← BitVec.ofNat_add]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (hloop (idx + 1) rb1 (by omega) (by omega) htk1 (fromUtf8Regs_step hr) rfl)

private theorem fromUtf8_loop_02c
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac} {inBytes : List (BitVec 8)}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes) :
    ∀ (rem : Nat) (idx : Nat) (rb : MachineRegs),
      rem = inBytes.length - idx →
      idx ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idx) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rb →
      rb.x9 = BitVec.ofNat 64 idx →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x02c#64)
        (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
        (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro idx rb hrem hidx_le htk hr hx9
    have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
    dsimp only [fromUtf8State]
    norm_regs
    conv => arg 3; rw [hr.hx1, hx9]
    sym_steps to 0x030
    sym_branch hhs
    · rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs
      have hge : inBytes.length ≤ idx := of_decide_eq_true hhs
      have hok : Pure.isUtf8 inBytes = true := by rwa [List.take_of_length_le hge] at htk
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_ok_20c hb (fromUtf8Regs_step hr) hok)
    · rw [utf8Bv64_le_iff_nat hlen_lt (by omega)] at hhs
      have hidx_lt : idx < inBytes.length := by have := of_decide_eq_false hhs; omega
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_body_034 hb (fromUtf8Regs_step hr) rfl hidx_lt htk
          (fun idxN rbN _hgt hle htkN hrN hx9N =>
            ih (inBytes.length - idxN) (by omega) idxN rbN rfl hle htkN hrN hx9N))

end VerifiedLibraries.RustStd

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-! ## 3. Exported Atom & `@[fn_spec]` Contracts -/

/-- Atom-level verification of `core::str::converts::from_utf8`. -/
theorem fromUtf8_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (inPtr : BitVec 64) (dqIn : Dfrac) (inBytes : List (BitVec 8)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id)
      (CodeAtomLoaded rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom pl ∗
        RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom pl)
      (fromUtf8Spec inPtr dqIn inBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 _hsp
  dsimp only [fromUtf8Spec]
  apply Reaches.assert_pure
    (φ := inBytes.length < 2 ^ 63 ∧
      rb0.x0 = inPtr ∧ rb0.x1 = BitVec.ofNat 64 inBytes.length ∧
      inPtr.toNat + inBytes.length ≤ 2 ^ 64 ∧ rb0.x8.toNat + 24 ≤ 2 ^ 64)
    (by sep_frame)
  rintro ⟨hlen_lt, hx0, hx1, hin_bnd, hsret_bnd⟩
  sep_apply utf8WidthTab_ro_to_ptsTo
  apply Reaches.assert_pure
    (φ := (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id).toNat + 256 ≤ 2 ^ 48)
    (by sep_frame)
  intro htab_bnd
  have hb : FromUtf8Bounds rb0 pl inPtr inBytes := ⟨hlen_lt, hin_bnd, hsret_bnd, htab_bnd⟩
  norm_regs
  conv => arg 3; rw [hx0, hx1]
  sym_steps to 0x008
  sym_branch hcbz
  · have hnil : inBytes = [] := by
      cases inBytes with
      | nil => rfl
      | cons _ tl =>
        exfalso
        have hlt : tl.length + 1 < 2 ^ 64 := by simp at hlen_lt; omega
        have heq := beq_iff_eq.mp hcbz
        have htn := congrArg BitVec.toNat heq
        simp [Nat.mod_eq_of_lt hlt] at htn
    have hok : Pure.isUtf8 inBytes = true := by rw [hnil]; rfl
    sym_bind_regs rb1
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_ok_20c_raw (rb := rb1) (by constructor <;> rfl) rfl rfl rfl rfl hok)
  · have hlen_pos : 0 < inBytes.length := by
      by_cases hz : inBytes.length = 0
      · exfalso; rw [hz] at hcbz; exact Bool.noConfusion hcbz
      · omega
    sym_steps to 0x034
    have hx10_eq := utf8_x10_init_eq hlen_lt
    sym_bind_regs rb1
    have hr1 : FromUtf8Regs rb0 pl inPtr inBytes.length rb1 :=
      ⟨by constructor <;> rfl, rfl, rfl, rfl, rfl, hx10_eq, rfl⟩
    exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
      (fromUtf8_body_034 hb hr1 rfl hlen_pos rfl
        (fun idxN rbN _hgt hle htkN hrN hx9N =>
          fromUtf8_loop_02c hb (inBytes.length - idxN) idxN rbN rfl hle htkN hrN hx9N))

#derive_fn_specs sym "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8"
  from fromUtf8_atom_ok as fromUtf8_sym_ok

#derive_fn_specs alias "_RNvMNtCs2kXltWtc1W_4core3stre9from_utf8"
  atom rNvMNtCs2kXltWtc1W_4core3stre9from_utf8Atom
  to fromUtf8_sym_ok
  as str_fromUtf8
  using (fromUtf8Spec_frameX16 _ _ _)

end VerifiedLibraries.RustStd

end
