/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8Pure
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base

/-!
# `core::str::converts::from_utf8` Multi-Byte Dispatch (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8NonAscii`)

Verifies the non-ASCII lead-byte dispatch (`+0x090`) of
`rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom` across 2-, 3-, and 4-byte UTF-8 sequences
using the certified `.rodata` `UTF8_CHAR_WIDTH` table (`lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure
open AtomSep.ObjLink
open AtomSep.ABI.Rust

local macro "utf8_byte8_decide " b:term : tactic =>
  `(tactic| (generalize ($b : BitVec 8) = b_tmp; revert b_tmp; exact Pure.ofAllByte8Forall (by decide)))

private theorem regsOwn_set_x14 {rb : MachineRegs} {v : BitVec 64} (h : rb.x14 = v) :
    regsOwn rb = regsOwn { rb with x14 := v } := by
  subst h; cases rb; rfl

private theorem regsOwn_set_x13_x14 {rb : MachineRegs} {v13 v14 : BitVec 64}
    (h13 : rb.x13 = v13) (h14 : rb.x14 = v14) :
    regsOwn rb = regsOwn { rb with x13 := v13, x14 := v14 } := by
  subst h13; subst h14; cases rb; rfl

set_option maxHeartbeats 350000 in
theorem fromUtf8_non_ascii_090
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {inPtr : BitVec 64} {dqIn : Dfrac}
    {inBytes : List (BitVec 8)} {idx : Nat}
    (hb : FromUtf8Bounds rb0 pl inPtr inBytes)
    (hr : FromUtf8Regs rb0 pl inPtr inBytes.length rb)
    (hx9 : rb.x9 = BitVec.ofNat 64 idx)
    (hidx : idx < inBytes.length)
    (hx13 : rb.x13 = BitVec.zeroExtend 64 (BitVec.signExtend 32 (inBytes[idx]'hidx)))
    (hsign : (inBytes[idx]'hidx).getLsbD 7 = true)
    (htk : Pure.isUtf8 (inBytes.take idx) = true)
    (hnext : ∀ (rbN : MachineRegs) (idxN : Nat),
      idx < idxN → idxN ≤ inBytes.length →
      Pure.isUtf8 (inBytes.take idxN) = true →
      FromUtf8Regs rb0 pl inPtr inBytes.length rbN →
      rbN.x9 = BitVec.ofNat 64 idxN →
      Reaches onExit
        (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x02c#64)
        (fromUtf8State pl rb0 rbN inPtr dqIn inBytes) (fromUtf8Post rb0 inPtr dqIn inBytes)) :
    Reaches onExit
      (pl.atomAddr rNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8Atom.id + 0x090#64)
      (fromUtf8State pl rb0 rb inPtr dqIn inBytes)
      (fromUtf8Post rb0 inPtr dqIn inBytes) := by
  have hlen_lt : inBytes.length < 2 ^ 64 := by have := hb.len_lt; omega
  have _hin_bnd := hb.in_bnd
  have _htab_bnd := hb.tab_bnd
  generalize hb0_eq : (inBytes[idx]'hidx) = b0
  rw [hb0_eq] at hx13 hsign
  have hb0_n7f : ¬ (b0 ≤ 0x7f#8) := Pure.byteSign7TrueNotLe7f hsign
  have hb0_tab : b0.toNat < lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.bytes.length := by
    rw [utf8WidthTab_length]; exact b0.isLt
  dsimp only [fromUtf8State]
  norm_regs
  conv => arg 3; rw [hr.hx0, hr.hx1, hr.hx12, hx9, hx13]
  sym_steps to 0x098
  sym_bind_regs rbTab
  have hrbTab_x13 : rbTab.x13 = BitVec.zeroExtend 64 b0 := by
    dsimp only [rbTab]; utf8_byte8_decide b0
  have hrbTab_x14 : rbTab.x14 = BitVec.ofNat 64 b0.toNat := by
    dsimp only [rbTab]; utf8_byte8_decide b0
  sep_rw [regsOwn_set_x13_x14 hrbTab_x13 hrbTab_x14]
  ptsTo_focus (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id) b0.toNat 1
  conv => arg 3; rw [utf8ReadSlice_one_getElem hb0_tab]
  sym_step
  conv => arg 3; rw [← utf8ReadSlice_one_getElem hb0_tab]
  ptsTo_unfocus (pl.atomAddr lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_208Atom.id)
  sym_bind_regs rbW
  have hrbW_x14 : rbW.x14 = BitVec.ofNat 64 (Pure.expectedUtf8Width b0.toNat) := by
    dsimp only [rbW]
    apply BitVec.eq_of_toNat_eq
    have hspec := utf8WidthTab_spec b0
    have hw_lt : Pure.expectedUtf8Width b0.toNat < 2 ^ 64 := by utf8_byte8_decide b0
    simp [BitVec.toNat_setWidth, hspec, Nat.mod_eq_of_lt hw_lt]
  sep_rw [regsOwn_set_x14 hrbW_x14]
  sym_steps to 0x0a0
  sym_branch hw4
  · have hw_eq4 : Pure.expectedUtf8Width b0.toNat = 4 := by revert hw4; utf8_byte8_decide b0
    sym_steps to 0x108
    conv => arg 3; simp only [← BitVec.ofNat_add]
    sym_branch hhs1
    · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
      have hge1 : inBytes.length ≤ idx + 1 := of_decide_eq_true hhs1
      have hd0 : inBytes.drop idx = [b0] := by
        rw [List.drop_eq_getElem_cons hidx, hb0_eq, List.drop_eq_nil_of_le (by omega)]
      have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
        rw [hd0, Pure.isUtf8_singleton_non_ascii hb0_n7f]
      sym_bind_regs rb1
      exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
        (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
          (Pure.utf8ErrProp_of_eof hidx (by omega) htk hdr))
    · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
      have hidx1 : idx + 1 < inBytes.length := by have := of_decide_eq_false hhs1; omega
      ptsTo_focus inPtr (idx + 1) 1
      conv => arg 3; rw [utf8ReadSlice_one_getElem hidx1]
      generalize hb1_eq : (inBytes[idx + 1]'hidx1) = b1v
      sym_step
      rw [← hb1_eq]
      conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx1]
      ptsTo_unfocus inPtr
      have hd01 : inBytes.drop idx = b0 :: b1v :: inBytes.drop (idx + 2) := by
        rw [← hb0_eq, ← hb1_eq, List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]
      have htk2 : (inBytes.drop idx).take 2 = [b0, b1v] := by rw [hd01]; rfl
      sym_steps to 0x114
      sym_branch he240
      · have hb0_f0 : (b0 == 0xf0#8) = true := by revert he240; utf8_byte8_decide b0
        sym_steps to 0x148
        sym_branch hlo48
        · rw [hb1_eq] at hlo48
          have hok1 : (0x90#8 ≤ b1v && Pure.isCont b1v) = true := by
            revert hlo48; utf8_byte8_decide b1v
          have hpre4 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
              match inBytes.drop (idx + 2) ++ tail with
              | [] => false
              | _ :: [] => false
              | b2 :: b3 :: r4 => Pure.isCont b2 && Pure.isCont b3 && Pure.isUtf8 r4 := by
            intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
            rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hb0_f0, hok1]
          have htake4 : ∀ b2 b3 : BitVec 8, Pure.isCont b2 = true → Pure.isCont b3 = true →
              Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2, b3]) = true := by
            intro b2 b3 hc2 hc3; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
              Pure.isUtf8_width4_eq hw_eq4]; simp [hb0_f0, hok1, hc2, hc3]; rfl
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
            (fromUtf8_4byte_184 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre4 htake4 hnext)
        · rw [hb1_eq] at hlo48
          have hok1f : (0x90#8 ≤ b1v && Pure.isCont b1v) = false := by
            revert hlo48; utf8_byte8_decide b1v
          have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
            intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
            rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp [hb0_f0, hok1f]
          sym_steps to 0x230
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
            (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
      · have hb0_nf0 : (b0 == 0xf0#8) = false := by revert he240; utf8_byte8_decide b0
        sym_steps to 0x120
        sym_branch hne244
        · have hb0_nf4 : (b0 == 0xf4#8) = false := by revert hne244; utf8_byte8_decide b0
          sym_steps to 0x174
          sym_branch hhi2
          · exfalso; revert hw_eq4 hb0_nf0 hb0_nf4 hhi2; utf8_byte8_decide b0
          · sym_steps to 0x180
            sym_branch hge64
            · rw [hb1_eq] at hge64
              have hc1f : Pure.isCont b1v = false := by revert hge64; utf8_byte8_decide b1v
              have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
                intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
                rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
                  simp [hb0_nf0, hb0_nf4, hc1f]
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                (fromUtf8_err_1f4 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
            · rw [hb1_eq] at hge64
              have hc1t : Pure.isCont b1v = true := by revert hge64; utf8_byte8_decide b1v
              have hpre4 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                  match inBytes.drop (idx + 2) ++ tail with
                  | [] => false
                  | _ :: [] => false
                  | b2 :: b3 :: r4 => Pure.isCont b2 && Pure.isCont b3 && Pure.isUtf8 r4 := by
                intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
                rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
                  simp [hb0_nf0, hb0_nf4, hc1t]
              have htake4 : ∀ b2 b3 : BitVec 8, Pure.isCont b2 = true → Pure.isCont b3 = true →
                  Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2, b3]) = true := by
                intro b2 b3 hc2 hc3; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                  Pure.isUtf8_width4_eq hw_eq4]; simp [hb0_nf0, hb0_nf4, hc1t, hc2, hc3]; rfl
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                (fromUtf8_4byte_184 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre4 htake4 hnext)
        · have hb0_f4 : (b0 == 0xf4#8) = true := by revert hne244; utf8_byte8_decide b0
          sym_steps to 0x128
          sym_branch hle113
          · rw [hb1_eq] at hle113
            have hok1 : (Pure.isCont b1v && b1v ≤ 0x8f#8) = true := by
              revert hle113; utf8_byte8_decide b1v
            have hpre4 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                match inBytes.drop (idx + 2) ++ tail with
                | [] => false
                | _ :: [] => false
                | b2 :: b3 :: r4 => Pure.isCont b2 && Pure.isCont b3 && Pure.isUtf8 r4 := by
              intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
              rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
                simp [hb0_nf0, hb0_f4, hok1]
            have htake4 : ∀ b2 b3 : BitVec 8, Pure.isCont b2 = true → Pure.isCont b3 = true →
                Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2, b3]) = true := by
              intro b2 b3 hc2 hc3; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                Pure.isUtf8_width4_eq hw_eq4]; simp [hb0_nf0, hb0_f4, hok1, hc2, hc3]; rfl
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (fromUtf8_4byte_184 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre4 htake4 hnext)
          · rw [hb1_eq] at hle113
            have hok1f : (Pure.isCont b1v && b1v ≤ 0x8f#8) = false := by
              revert hle113; utf8_byte8_decide b1v
            have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
              intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width4_eq hw_eq4]
              rcases inBytes.drop (idx + 2) ++ tail with _ | ⟨_, _ | ⟨_, _⟩⟩ <;>
                simp [hb0_nf0, hb0_f4, hok1f]
            sym_steps to 0x230
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
  · sym_steps to 0x0a8
    sym_branch hw3
    · have hw_eq3 : Pure.expectedUtf8Width b0.toNat = 3 := by revert hw3; utf8_byte8_decide b0
      sym_steps to 0x0d8
      conv => arg 3; simp only [← BitVec.ofNat_add]
      sym_branch hhs1
      · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
        have hge1 : inBytes.length ≤ idx + 1 := of_decide_eq_true hhs1
        have hd0 : inBytes.drop idx = [b0] := by
          rw [List.drop_eq_getElem_cons hidx, hb0_eq, List.drop_eq_nil_of_le (by omega)]
        have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
          rw [hd0, Pure.isUtf8_singleton_non_ascii hb0_n7f]
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
            (Pure.utf8ErrProp_of_eof hidx (by omega) htk hdr))
      · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
        have hidx1 : idx + 1 < inBytes.length := by have := of_decide_eq_false hhs1; omega
        ptsTo_focus inPtr (idx + 1) 1
        conv => arg 3; rw [utf8ReadSlice_one_getElem hidx1]
        generalize hb1_eq : (inBytes[idx + 1]'hidx1) = b1v
        sym_step
        rw [← hb1_eq]
        conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx1]
        ptsTo_unfocus inPtr
        have hd01 : inBytes.drop idx = b0 :: b1v :: inBytes.drop (idx + 2) := by
          rw [← hb0_eq, ← hb1_eq, List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]
        have htk2 : (inBytes.drop idx).take 2 = [b0, b1v] := by rw [hd01]; rfl
        sym_steps to 0x0e4
        sym_branch he224
        · have hb0_e0 : (b0 == 0xe0#8) = true := by revert he224; utf8_byte8_decide b0
          sym_steps to 0x138
          sym_branch he160
          · rw [hb1_eq] at he160
            have hok1 : (0xa0#8 ≤ b1v && Pure.isCont b1v) = true := by
              revert he160; utf8_byte8_decide b1v
            have hpre3 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                match inBytes.drop (idx + 2) ++ tail with
                | [] => false
                | b2 :: r3 => Pure.isCont b2 && Pure.isUtf8 r3 := by
              intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
              cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_e0, hok1]
            have htake3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
                Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2]) = true := by
              intro b2 hc2; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                Pure.isUtf8_width3_eq hw_eq3]; simp [hb0_e0, hok1, hc2]; rfl
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (fromUtf8_3byte_1d4 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre3 htake3 hnext)
          · rw [hb1_eq] at he160
            have hok1f : (0xa0#8 ≤ b1v && Pure.isCont b1v) = false := by
              revert he160; utf8_byte8_decide b1v
            have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
              intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
              cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_e0, hok1f]
            sym_steps to 0x230
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
        · have hb0_ne0 : (b0 == 0xe0#8) = false := by revert he224; utf8_byte8_decide b0
          sym_steps to 0x0f0
          sym_branch hne237
          · have hb0_ned : (b0 == 0xed#8) = false := by revert hne237; utf8_byte8_decide b0
            sym_steps to 0x158
            sym_branch hhs12
            · sym_steps to 0x1c4
              sym_branch hne238
              · exfalso; revert hw_eq3 hb0_ne0 hb0_ned hhs12 hne238; utf8_byte8_decide b0
              · sym_steps to 0x1d0
                sym_branch hge64
                · rw [hb1_eq] at hge64
                  have hc1f : Pure.isCont b1v = false := by revert hge64; utf8_byte8_decide b1v
                  have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
                    intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                    cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ned, hc1f]
                  sym_bind_regs rb1
                  exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                    (fromUtf8_err_1f4 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
                · rw [hb1_eq] at hge64
                  have hc1t : Pure.isCont b1v = true := by revert hge64; utf8_byte8_decide b1v
                  have hpre3 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                      match inBytes.drop (idx + 2) ++ tail with
                      | [] => false
                      | b2 :: r3 => Pure.isCont b2 && Pure.isUtf8 r3 := by
                    intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                    cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ned, hc1t]
                  have htake3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
                      Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2]) = true := by
                    intro b2 hc2; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                      Pure.isUtf8_width3_eq hw_eq3]; simp [hb0_ne0, hb0_ned, hc1t, hc2]; rfl
                  sym_bind_regs rb1
                  exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                    (fromUtf8_3byte_1d4 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre3 htake3 hnext)
            · sym_steps to 0x160
              sym_branch hlt64
              · rw [hb1_eq] at hlt64
                have hc1t : Pure.isCont b1v = true := by revert hlt64; utf8_byte8_decide b1v
                have hpre3 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                    match inBytes.drop (idx + 2) ++ tail with
                    | [] => false
                    | b2 :: r3 => Pure.isCont b2 && Pure.isUtf8 r3 := by
                  intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                  cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ned, hc1t]
                have htake3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
                    Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2]) = true := by
                  intro b2 hc2; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                    Pure.isUtf8_width3_eq hw_eq3]; simp [hb0_ne0, hb0_ned, hc1t, hc2]; rfl
                sym_bind_regs rb1
                exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                  (fromUtf8_3byte_1d4 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre3 htake3 hnext)
              · rw [hb1_eq] at hlt64
                have hc1f : Pure.isCont b1v = false := by revert hlt64; utf8_byte8_decide b1v
                have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
                  intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                  cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ned, hc1f]
                sym_steps to 0x230
                sym_bind_regs rb1
                exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                  (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
          · have hb0_ed : (b0 == 0xed#8) = true := by revert hne237; utf8_byte8_decide b0
            sym_steps to 0x0f8
            sym_branch hle97
            · rw [hb1_eq] at hle97
              have hok1 : (Pure.isCont b1v && b1v ≤ 0x9f#8) = true := by
                revert hle97; utf8_byte8_decide b1v
              have hpre3 : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) =
                  match inBytes.drop (idx + 2) ++ tail with
                  | [] => false
                  | b2 :: r3 => Pure.isCont b2 && Pure.isUtf8 r3 := by
                intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ed, hok1]
              have htake3 : ∀ b2 : BitVec 8, Pure.isCont b2 = true →
                  Pure.isUtf8 ((inBytes.drop idx).take 2 ++ [b2]) = true := by
                intro b2 hc2; rw [htk2, List.cons_append, List.cons_append, List.nil_append,
                  Pure.isUtf8_width3_eq hw_eq3]; simp [hb0_ne0, hb0_ed, hok1, hc2]; rfl
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                (fromUtf8_3byte_1d4 hb (fromUtf8Regs_step hr) rfl hidx1 htk hpre3 htake3 hnext)
            · rw [hb1_eq] at hle97
              have hok1f : (Pure.isCont b1v && b1v ≤ 0x9f#8) = false := by
                revert hle97; utf8_byte8_decide b1v
              have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
                intro tail; rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width3_eq hw_eq3]
                cases inBytes.drop (idx + 2) ++ tail <;> simp [hb0_ne0, hb0_ed, hok1f]
              sym_steps to 0x230
              sym_bind_regs rb1
              exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
                (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
    · sym_steps to 0x0b0
      sym_branch hne2
      · have hw_eq0 : Pure.expectedUtf8Width b0.toNat = 0 := by
          revert hsign hw4 hw3 hne2; utf8_byte8_decide b0
        have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
          intro tail
          rw [List.drop_eq_getElem_cons hidx, hb0_eq, List.cons_append]
          exact Pure.isUtf8_width0_false hb0_n7f hw_eq0 _
        sym_bind_regs rb1
        exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
          (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))
      · have hw_eq2 : Pure.expectedUtf8Width b0.toNat = 2 := by
          revert hw4 hw3 hne2; utf8_byte8_decide b0
        sym_steps to 0x0bc
        conv => arg 3; simp only [← BitVec.ofNat_add]
        sym_branch hhs1
        · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
          have hge1 : inBytes.length ≤ idx + 1 := of_decide_eq_true hhs1
          have hd0 : inBytes.drop idx = [b0] := by
            rw [List.drop_eq_getElem_cons hidx, hb0_eq, List.drop_eq_nil_of_le (by omega)]
          have hdr : Pure.isUtf8 (inBytes.drop idx) = false := by
            rw [hd0, Pure.isUtf8_singleton_non_ascii hb0_n7f]
          sym_bind_regs rb1
          exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
            (fromUtf8_err_218 hb (fromUtf8Regs_step hr) rfl
              (Pure.utf8ErrProp_of_eof hidx (by omega) htk hdr))
        · rw [utf8Bv64_le_iff_nat hlen_lt (by have := hb.len_lt; omega)] at hhs1
          have hidx1 : idx + 1 < inBytes.length := by have := of_decide_eq_false hhs1; omega
          ptsTo_focus inPtr (idx + 1) 1
          conv => arg 3; rw [utf8ReadSlice_one_getElem hidx1]
          generalize hb1_eq : (inBytes[idx + 1]'hidx1) = b1v
          sym_step
          rw [← hb1_eq]
          conv => arg 3; rw [← utf8ReadSlice_one_getElem hidx1]
          ptsTo_unfocus inPtr
          have hd01 : inBytes.drop idx = b0 :: b1v :: inBytes.drop ((idx + 1) + 1) := by
            rw [← hb0_eq, ← hb1_eq, List.drop_eq_getElem_cons hidx, List.drop_eq_getElem_cons hidx1]
          sym_steps to 0x0c8
          sym_branch hle65
          · rw [hb1_eq] at hle65
            have hc1t : Pure.isCont b1v = true := by revert hle65; utf8_byte8_decide b1v
            have htk2 : Pure.isUtf8 (inBytes.take ((idx + 1) + 1)) = true := by
              rw [show (idx + 1) + 1 = idx + 2 by omega]
              apply Pure.isUtf8_take_step htk
              rw [hd01, List.take, List.take, List.take, Pure.isUtf8_width2_eq hw_eq2, hc1t]; rfl
            sym_steps to 0x02c
            conv => arg 3; simp only [← BitVec.ofNat_add]
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (hnext rb1 ((idx + 1) + 1) (by omega) (by omega) htk2 (fromUtf8Regs_step hr) rfl)
          · rw [hb1_eq] at hle65
            have hc1f : Pure.isCont b1v = false := by revert hle65; utf8_byte8_decide b1v
            have hirr : ∀ tail : List (BitVec 8), Pure.isUtf8 (inBytes.drop idx ++ tail) = false := by
              intro tail
              rw [hd01, List.cons_append, List.cons_append, Pure.isUtf8_width2_eq hw_eq2, hc1f]; simp
            sym_steps to 0x230
            sym_bind_regs rb1
            exact Reaches.mono_pre (by dsimp only [fromUtf8State]; sep_frame)
              (fromUtf8_err_230 hb (fromUtf8Regs_step hr) rfl (Pure.utf8ErrProp_of_irrec hidx htk hirr))

end VerifiedLibraries.RustStd

end
