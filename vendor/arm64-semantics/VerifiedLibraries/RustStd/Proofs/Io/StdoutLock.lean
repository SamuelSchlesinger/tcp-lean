/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Fmt.WritePrefix
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Proofs.Io.StdoutLockBase
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `StdoutLock::write_all` & `Adapter<StdoutLock>` `fmt::Write` (`Io.StdoutLock`)

Verifies the 4 `VerifiedLibraries/RustStd` code atoms for buffered `StdoutLock` formatting:
1. `<StdoutLock as Write>::write_all` (`stdoutLockWriteAllSpec`,
   `@[fn_spec "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"]`):
   exact `Pure.lineWriterStep` semantics across both `memrchr('\n') = none` (buffered append) and
   `memrchr('\n') = some idx` (direct `unix::Stdout::write_all` when `bufBytes = []`, or
   `memcpy` + `BufWriter::flush_buf` when `0 < bufBytes.length`, followed by suffix buffering).
2. `<Adapter<StdoutLock> as fmt::Write>::write_str` (`adapterStdoutLockWriteStrSpec`, plus
   `.data.rel.ro` vtable slot extraction `adapterStdoutLockVtable_slots` on
   `lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom`).
3. `<Adapter<StdoutLock> as fmt::Write>::write_char` (`adapterStdoutLockWriteCharAsciiSpec`).
4. `<Adapter<StdoutLock> as fmt::Write>::write_fmt` (`adapterStdoutLockWriteFmtSpec`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. `<StdoutLock as Write>::write_all` -/

theorem stdout_lock_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none)
    (hven_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (hflush : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) ctx
        (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes))
    (huwrite : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes)) :
    AbiCallOk onExit (pl.atomAddr lockWriteAllAtom.id) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [stdoutLockWriteAllSpec]
  conv => arg 3; dsimp only [stdoutRefCellWriter, bufWriterStdoutFields]
  simp only [stdout_rl_off_20, stdout_rl_off_28, stdout_rl_off_30]
  refine stdout_reaches_pure_4th
    fun ⟨hx0, hx1, hx2, hlock_align, hr_align, hr_bound, hbuf_bound, hstr_bound, hcap_err, hfit⟩ => ?_
  subst hx0 hx1
  obtain ⟨hr10, hr18, hr20, hr28, hbw_bound⟩ := stdout_reentrant_align_bounds hr_align hr_bound
  have hcap_u64 : cap.toNat < 2 ^ 64 := cap.isLt
  have hbs_u64 : bs.length < 2 ^ 64 := by omega
  have hbuf_u64 : bufBytes.length < 2 ^ 64 := by omega
  sym_stack_alloc 64
  have hsp64 : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0; omega
  · sym_steps
    simp only [stdout_sl_off_24, stdout_sl_off_48b]
    rw [hx2]
    sym_call hmemrchr
    have hcs_mr := hcs
    have htrunc10 :
        BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 10#64)) = Pure.NEWLINE_BYTE := rfl
    simp only [htrunc10]
    cases hfind : Pure.findLastByte bs Pure.NEWLINE_BYTE with
    | none =>
      simp only [Pure.lineWriterStep_of_none hfind]
      apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
      intro hx0_mr
      sym_steps
      sym_branch hne_one
      · sym_steps
        sym_branch hcbz_blen
        · -- `bufBytes = []` -> jumps to `+0xbc`
          have hnil : bufBytes = [] := by
            have hz := congrArg BitVec.toNat (eq_of_beq hcbz_blen)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hbuf_u64] at hz
            exact List.eq_nil_of_length_eq_zero (by simpa using hz)
          refine Reaches.mono_pre ?hpre_bc0 (stdout_lock_write_all_at_bc
            reentrantPtr cap bufPtr rb.x1 dq bs bufBytes outBytes
            (ptsToU64 rb.x0 ldq reentrantPtr)
            rb ?rb_bc0 hsp hsp_bound ⟨hr10, hr18, hr20, hr28⟩ hbuf_bound hstr_bound hcap_err hfit
            ?hx19_0 ?hx20_0 ?hx21_0 ?hx22_0 ?hsp_0 hcode hven_mc2 (hmemcpy bs) ?hcs_0)
          case hpre_bc0 => dsimp only [stdoutLockStackSaved]; sep_cancel; exact sepConj_elim_right _ _
          case hx19_0 => rfl
          case hx20_0 => rfl
          case hx21_0 => rfl
          case hx22_0 => rfl
          case hsp_0 => rfl
          case hcs_0 =>
            exact {
              x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
              d8_eq := hcs_mr.d8_eq, d9_eq := hcs_mr.d9_eq
              d10_eq := hcs_mr.d10_eq, d11_eq := hcs_mr.d11_eq
              d12_eq := hcs_mr.d12_eq, d13_eq := hcs_mr.d13_eq
              d14_eq := hcs_mr.d14_eq, d15_eq := hcs_mr.d15_eq }
        · -- `0 < bufBytes.length` -> checks trailing byte `≠ 0x0a#8`, takes `b.ne +0xbc`
          have hpos : 0 < bufBytes.length := by
            cases hlen0 : bufBytes.length with
            | zero => rw [hlen0] at hcbz_blen; simp at hcbz_blen
            | succ _ => omega
          have hlast_ne := Pure.LineWriterBufInv_last_ne_newline hinv hpos
          let lastB := bufBytes[bufBytes.length - 1]'(by omega)
          have hbuf_split : bufBytes = bufBytes.take (bufBytes.length - 1) ++ [lastB] := by
            conv => lhs; rw [← List.take_append_drop (bufBytes.length - 1) bufBytes]
            congr 1
            have hdrop_take :
                (bufBytes.drop (bufBytes.length - 1)).take 1 = bufBytes.drop (bufBytes.length - 1) :=
              List.take_of_length_le (by rw [List.length_drop]; omega)
            rw [← hdrop_take]
            exact Pure.readSlice_last_byte hpos
          have htake_len : (bufBytes.take (bufBytes.length - 1)).length = bufBytes.length - 1 := by
            rw [List.length_take]; omega
          have heq1 : BitVec.ofNat 64 bufBytes.length =
              BitVec.ofNat 64 (bufBytes.length - 1) + 1#64 := by
            have h1 : bufBytes.length = (bufBytes.length - 1) + 1 := by omega
            have h1_bv : (1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl
            conv => lhs; rw [h1]
            rw [h1_bv]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have hpts_last :
              bufWriterStdoutBuf cap bufPtr bufBytes =
              (ptsTo bufPtr .full (bufBytes.take (bufBytes.length - 1)) ∗
                ptsTo (bufPtr + BitVec.ofNat 64 (bufBytes.length - 1)) .full [lastB] ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length)) := by
            dsimp only [bufWriterStdoutBuf]
            conv => lhs; arg 1; rw [hbuf_split]
            rw [ptsTo_append (by rw [htake_len]; simp; omega), htake_len]
            ac_rfl
          conv => arg 3; rw [hpts_last]
          sym_steps 2
          conv => arg 3; arg 2; arg 1; rw [heq1, ← BitVec.add_assoc]
          generalize hlastPtr : bufPtr + BitVec.ofNat 64 (bufBytes.length - 1) = lastPtr
          sym_steps
          sym_branch hne_nl
          · subst hlastPtr
            rw [← heq1]
            refine Reaches.mono_pre ?hpre_bc1 (stdout_lock_write_all_at_bc
              reentrantPtr cap bufPtr rb.x1 dq bs bufBytes outBytes
              (ptsToU64 rb.x0 ldq reentrantPtr)
              rb ?rb_bc1 hsp hsp_bound ⟨hr10, hr18, hr20, hr28⟩ hbuf_bound hstr_bound hcap_err hfit
              ?hx19_1 ?hx20_1 ?hx21_1 ?hx22_1 ?hsp_1 hcode hven_mc2 (hmemcpy bs) ?hcs_1)
            case hpre_bc1 =>
              rw [hpts_last]
              dsimp only [stdoutLockStackSaved]; sep_cancel; exact sepConj_elim_right _ _
            case hx19_1 => rfl
            case hx20_1 => rfl
            case hx21_1 => rfl
            case hx22_1 => rfl
            case hsp_1 => rfl
            case hcs_1 =>
              exact {
                x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
                d8_eq := hcs_mr.d8_eq, d9_eq := hcs_mr.d9_eq
                d10_eq := hcs_mr.d10_eq, d11_eq := hcs_mr.d11_eq
                d12_eq := hcs_mr.d12_eq, d13_eq := hcs_mr.d13_eq
                d14_eq := hcs_mr.d14_eq, d15_eq := hcs_mr.d15_eq }
          · exfalso
            simp only [bne_eq_false_iff_eq] at hne_nl
            have hlb : lastB = Pure.NEWLINE_BYTE := by
              have h8 := congrArg (BitVec.truncate 8) hne_nl
              simpa [Pure.NEWLINE_BYTE] using h8
            exact hlast_ne hlb
      · exfalso
        rw [hx0_mr] at hne_one
        simp at hne_one
    | some idx =>
      simp only [Pure.lineWriterStep_of_some hfind]
      obtain ⟨hidx_lt, _, _⟩ := Pure.findLastByte_some_props hfind
      apply Reaches.assert_pure (φ := rb_ret.x0 = 1#64 ∧ rb_ret.x1 = BitVec.ofNat 64 idx) (by sep_frame)
      intro ⟨hx0_mr, hx1_mr⟩
      let pre := bs.take (idx + 1)
      let suf := bs.drop (idx + 1)
      have hpre_len : pre.length = idx + 1 := by rw [List.length_take]; omega
      have hsuf_len : suf.length = bs.length - (idx + 1) := by rw [List.length_drop]
      have hbs_split : bs = pre ++ suf := (List.take_append_drop (idx + 1) bs).symm
      have hidx1_bv : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 pre.length := by
        rw [hpre_len]
        apply BitVec.eq_of_toNat_eq
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsuf_bv :
          BitVec.ofNat 64 bs.length - BitVec.ofNat 64 pre.length = BitVec.ofNat 64 suf.length := by
        rw [hpre_len, hsuf_len]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by
          rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega),
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      sym_steps
      sym_branch hne_one
      · exfalso; rw [hx0_mr] at hne_one; simp at hne_one
      · sym_steps
        rw [hx1_mr, hidx1_bv]
        sym_branch hblo
        · exfalso
          rw [hpre_len] at hblo
          simp only [decide_eq_true_iff, BitVec.lt_def, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hbs_u64] at hblo
          have hidx_mod : (idx + 1) % 2 ^ 64 = idx + 1 := Nat.mod_eq_of_lt (by omega)
          omega
        · rw [hsuf_bv]
          have hstr_split :
              ptsTo rb.x1 dq bs =
              (ptsTo rb.x1 dq pre ∗ ptsTo (rb.x1 + BitVec.ofNat 64 pre.length) dq suf) := by
            conv => lhs; rw [hbs_split]
            exact ptsTo_append (by rw [hpre_len, hsuf_len]; omega)
          conv => arg 3; rw [hstr_split]
          sym_steps
          refine Reaches.mono_pre ?hpre_50 (stdout_lock_write_all_at_50
            reentrantPtr cap bufPtr rb.x1 dq bs pre suf bufBytes outBytes hbs_split
            (ptsToU64 rb.x0 ldq reentrantPtr)
            rb ?rb_50 hsp hsp_bound ⟨hr10, hr18, hr20, hr28, hbw_bound⟩ hbuf_bound
            (by rw [hpre_len, hsuf_len]; omega) hcap_err (by rw [hpre_len, hsuf_len]; omega)
            ?hx19_50 ?hx20_50 ?hx21_50 ?hx22_50 ?hx23_50 ?hsp_50
            hcode hven_mc1 hven_fl hven_uw hven_mc3 hmemcpy hflush huwrite ?hcs_50)
          case hpre_50 => dsimp only [stdoutLockStackSaved]; sep_cancel; exact sepConj_elim_right _ _
          case hx19_50 => rfl
          case hx20_50 => rfl
          case hx21_50 => rfl
          case hx22_50 => rfl
          case hx23_50 => rfl
          case hsp_50 => rfl
          case hcs_50 =>
            exact {
              x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl
              d8_eq := hcs_mr.d8_eq, d9_eq := hcs_mr.d9_eq
              d10_eq := hcs_mr.d10_eq, d11_eq := hcs_mr.d11_eq
              d12_eq := hcs_mr.d12_eq, d13_eq := hcs_mr.d13_eq
              d14_eq := hcs_mr.d14_eq, d15_eq := hcs_mr.d15_eq }

@[fn_spec "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"]
theorem stdout_lock_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hinv : Pure.LineWriterBufInv cap.toNat bufBytes)
    (hsym : pl.symAddr stdoutLockWriteAllSym = pl.atomAddr lockWriteAllAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded lockWriteAllAtom pl)
    (hven_mr : pl.veneerAt lockWriteAllAtom.id 0x34 = none)
    (hven_mc1 : pl.veneerAt lockWriteAllAtom.id 0x74 = none)
    (hven_fl : pl.veneerAt lockWriteAllAtom.id 0x84 = none)
    (hven_mc2 : pl.veneerAt lockWriteAllAtom.id 0xdc = none)
    (hven_uw : pl.veneerAt lockWriteAllAtom.id 0xf0 = none)
    (hven_mc3 : pl.veneerAt lockWriteAllAtom.id 0x13c = none)
    (hmemrchr : AbiCallOk onExit (pl.symAddr memrchrSym) ctx (memrchrSpec strPtr dq bs))
    (hmemcpy : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq s))
    (hflush : ∀ (b : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id) ctx
        (bufWriterFlushBufSpec (reentrantPtr + 0x18#64) cap bufPtr b outBytes))
    (huwrite : ∀ (s : List (BitVec 8)),
      AbiCallOk onExit
        (pl.atomAddr rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id) ctx
        (unixStdoutWriteAllSpec strPtr dq s outBytes)) :
    AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  rw [hsym]
  exact stdout_lock_write_all_atom_ok lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes
    hinv hcode hven_mr hven_mc1 hven_fl hven_mc2 hven_uw hven_mc3 hmemrchr hmemcpy hflush huwrite

/-! ## 2. `<Adapter<StdoutLock> as fmt::Write>::write_str` & Vtable Slots -/

private theorem dataAtomRealizesBytes_abs64_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat} {rTarget : RelocSite}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true)
    (hrel_at : relocSiteAt atom.relocs off = some rTarget)
    (hkind : rTarget.kind = .abs64) :
    ∀ (fuel cur : Nat),
      atom.size ≤ cur + fuel → cur ≤ off → off < atom.size →
      dataAtomRealizesBytes atom pl (pl.atomAddr atom.id) fuel cur
        (atom.bytes.drop cur) (slice.drop cur) = true →
      (slice.drop off).take 8 = leBytes64 (pl.resolveTarget rTarget.target rTarget.addend)
  | 0, _, hfuel, hle, hlt, _ => by omega
  | fuel + 1, cur, hfuel, hle, hlt, hloop => by
    unfold dataAtomRealizesBytes at hloop
    have hnge : ¬(cur ≥ atom.size) := by omega
    simp only [hnge, ↓reduceIte] at hloop
    by_cases heq : cur = off
    · subst heq
      rw [hrel_at] at hloop; dsimp only at hloop
      rw [hkind] at hloop; dsimp only at hloop
      simp only [Bool.and_eq_true, beq_iff_eq] at hloop
      exact hloop.1.2
    · cases hrel : relocSiteAt atom.relocs cur with
      | none =>
        rw [hrel] at hloop; dsimp only at hloop
        rw [← List.drop_add_one_eq_tail_drop, ← List.drop_add_one_eq_tail_drop,
          Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 1)
          (by omega) (by omega) hlt hloop.2
      | some r =>
        rw [hrel] at hloop; dsimp only at hloop
        have hmem : r ∈ atom.relocs ∧ r.offset = cur := by
          unfold relocSiteAt at hrel
          exact ⟨List.mem_of_find?_eq_some hrel,
            beq_iff_eq.mp (List.find?_some (p := fun (x : RelocSite) => x.offset == cur) hrel)⟩
        have hk : r.kind = .abs64 := beq_iff_eq.mp (List.all_eq_true.mp hall r hmem.1)
        have hd : off ≤ r.offset ∨ r.offset + 8 ≤ off :=
          of_decide_eq_true (List.all_eq_true.mp hdisj r hmem.1)
        rw [hk] at hloop; dsimp only at hloop
        rw [List.drop_drop, List.drop_drop, Bool.and_eq_true, Bool.and_eq_true] at hloop
        exact dataAtomRealizesBytes_abs64_slot hall hdisj hrel_at hkind fuel (cur + 8)
          (by omega) (by omega) hlt hloop.2

/-- Extract a relocated `.abs64` atom pointer slot `ptsToU64 (base + off) .discarded (pl.atomAddr targetId)`
    from `RODataAtomLoaded atom pl` when all relocations in `atom` are non-overlapping `.abs64` slots. -/
theorem roDataAtomLoaded_abs64_slot {atom : ObjDataAtom} {pl : LinkPlacement}
    {off : Nat} {targetId : AtomId}
    (hall : atom.relocs.all (fun r => r.kind == .abs64) = true := by decide)
    (hdisj : atom.relocs.all (fun r => decide (off ≤ r.offset ∨ r.offset + 8 ≤ off)) = true := by decide)
    (hrel : relocSiteAt atom.relocs off =
      some { offset := off, kind := .abs64, target := .atom targetId 0, addend := 0 } := by decide)
    (hoff8 : off + 8 ≤ atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsToU64 (pl.atomAddr atom.id + BitVec.ofNat 64 off) .discarded
        (pl.atomAddr targetId) := by
  unfold RODataAtomLoaded ptsToU64
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  unfold dataAtomRealizesSlice at hreal
  simp only [Bool.and_eq_true, and_assoc] at hreal
  have htake := dataAtomRealizesBytes_abs64_slot hall hdisj hrel rfl
    atom.size 0 (by omega) (by omega) (by omega)
    (by simpa only [List.drop_zero] using hreal.2.2.2)
  have hres : pl.resolveTarget (.atom targetId 0) 0 = pl.atomAddr targetId := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hres] at htake
  rw [← htake]
  exact ptsTo_discarded_subslice (by omega) (by omega)

/-- `.data.rel.ro` vtable slot `+0x18` (`write_str`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_str_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x18#64) .discarded
        (pl.atomAddr
          rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x18)

/-- `.data.rel.ro` vtable slot `+0x20` (`write_char`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_char_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x20#64) .discarded
        (pl.atomAddr
          rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x20)

/-- `.data.rel.ro` vtable slot `+0x28` (`write_fmt`) for `Adapter<StdoutLock>`. -/
theorem adapterStdoutLockVtable_write_fmt_slot (pl : LinkPlacement) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId + 0x28#64) .discarded
        (pl.atomAddr
          rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9AtomId) :=
  roDataAtomLoaded_abs64_slot (atom := lanon_1699e6c0cf99637dfdb5a66151c647f0_54Atom)
    (pl := pl) (off := 0x28)

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_str(adapterPtr, strPtr, bs.length)`. -/
def adapterStdoutLockWriteStrSpec (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 256
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      adapterPtr.toNat % 8 = 0 ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes bs
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

theorem adapter_stdout_lock_write_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl)
    (hven : pl.veneerAt
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
      0x18 = none)
    (hwrite_all : AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
      ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [adapterStdoutLockWriteStrSpec]
  refine stdout_reaches_pure_4th
    fun ⟨hx0, hx1, hx2, hadapt_align, hlock_align, hr_align, hr_bound, hbuf_bound, hstr_bound, hcap_err, hfit⟩ => ?_
  cases hx0.symm; cases hx1.symm
  sym_stack_alloc 48
  have hsp48 : (rb.sp - 48#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 48 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 48) % 16 = 0; omega
  sym_steps
  rw [hx2]
  sym_call hwrite_all
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0_w
  sym_steps
  sym_branch hcbz_ok
  · sym_steps
    sym_stack_free
    sym_ret
  · exfalso; rw [hx0_w] at hcbz_ok; simp at hcbz_ok

/-! ## 3. `<Adapter<StdoutLock> as fmt::Write>::write_char` (ASCII `< 0x80`) -/

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_char(adapterPtr, c)` on ASCII `c < 0x80`. -/
def adapterStdoutLockWriteCharAsciiSpec (adapterPtr : BitVec 64) (adq : Dfrac)
    (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 272
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧
      rb.x1.truncate 32 = c ∧
      c.toNat < 0x80 ∧
      adapterPtr.toNat % 8 = 0 ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + 1 < cap.toNat⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes (Pure.encodeUtf8Char c)
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 adapterPtr adq lockPtr ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

theorem adapter_stdout_lock_write_char_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id
      0x30 = none)
    (hwrite_all : ∀ (scratchPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr scratchPtr .full
          [c.truncate 8] bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
      ctx
      (adapterStdoutLockWriteCharAsciiSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr c bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [adapterStdoutLockWriteCharAsciiSpec]
  refine stdout_reaches_pure_4th
    fun ⟨hx0, hx1, hc_lt, hadapt_align, hlock_align, hr_align, hr_bound, hbuf_bound, hcap_err, hfit⟩ => ?_
  cases hx0.symm
  simp only [Pure.encodeUtf8Char_ascii hc_lt]
  sym_stack_alloc 64
  have hsp64 : (rb.sp - 64#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 64) % 16 = 0; omega
  sym_steps
  sym_branch hhs_c
  · exfalso
    rw [hx1] at hhs_c
    simp only [decide_eq_true_iff, BitVec.le_def] at hhs_c
    change 0x80 ≤ c.toNat at hhs_c
    omega
  · sym_steps
    have htrunc8 : rb.x1.truncate 8 = c.truncate 8 := by
      have h32 := congrArg (BitVec.truncate 8) hx1
      simpa using h32
    rw [htrunc8]
    have hws :
        Pure.writeSlice (leBytes32 (BitVec.truncate 32 0#64)) 0 [c.truncate 8] =
        [c.truncate 8] ++ [0#8, 0#8, 0#8] := rfl
    have h4_split :
        ptsTo (rb.sp - 64#64 + 12#64) .full
          (Pure.writeSlice (leBytes32 (BitVec.truncate 32 0#64)) 0 [c.truncate 8]) =
        (ptsTo (rb.sp - 64#64 + 12#64) .full [c.truncate 8] ∗
          ptsTo (rb.sp - 64#64 + 12#64 + 1#64) .full [0#8, 0#8, 0#8]) := by
      rw [hws]
      exact ptsTo_append (by simp)
    rw [h4_split]
    have hsp_c_bound : (rb.sp - 64#64 + 12#64).toNat + 1 ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_sub_of_le
        (by rw [BitVec.le_def]; change 64 ≤ rb.sp.toNat; exact hsp_bound)]
      have hlt : rb.sp.toNat - 64 + 12 < 2 ^ 64 := by have := rb.sp.isLt; omega
      change (rb.sp.toNat - 64 + 12) % 2 ^ 64 + 1 ≤ 2 ^ 64
      rw [Nat.mod_eq_of_lt hlt]; have := rb.sp.isLt; omega
    have hwa := hwrite_all (rb.sp - 64#64 + 12#64)
    sym_call hwa
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_w
    rw [hx0_w]
    sym_steps
    have h13 : rb.sp - 64#64 + 12#64 + 1#64 = rb.sp - 64#64 + 13#64 := by
      rw [BitVec.add_assoc]; rfl
    rw [h13]
    sym_stack_free
    sym_ret

/-! ## 4. `<Adapter<StdoutLock> as fmt::Write>::write_fmt` -/

/-- Contract for `<Adapter<StdoutLock> as fmt::Write>::write_fmt(adapterPtr, templatePtr, argsPtr)`,
    delegating via tail-call `B core::fmt::write` with the `Adapter<StdoutLock>` vtable in `x1`. -/
def adapterStdoutLockWriteFmtSpec (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32) : AbiSpec where
  stackNeed := innerNeed
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧ rb.x1 = templatePtr ∧ rb.x2 = argsPtr⌝ ∗ P
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = expectedRet⌝ ∗ Q

/-- Exact target contract expected of `core::fmt::write` by `Adapter<StdoutLock>::write_fmt`. -/
def coreFmtWriteTargetSpec (adapterPtr vtablePtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32) : AbiSpec where
  stackNeed := innerNeed
  pre := fun rb =>
    ⌜rb.x0 = adapterPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr⌝ ∗ P
  post := fun _ rb' =>
    ⌜rb'.x0.truncate 32 = expectedRet⌝ ∗ Q

theorem adapter_stdout_lock_write_fmt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id
      0x10 = none)
    (hfmt : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
        templatePtr argsPtr innerNeed P Q expectedRet)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
      ctx
      (adapterStdoutLockWriteFmtSpec adapterPtr
        templatePtr argsPtr innerNeed P Q expectedRet) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [adapterStdoutLockWriteFmtSpec]
  refine stdout_reaches_pure_4th fun ⟨hx0, hx1, hx2⟩ => ?_
  cases hx0.symm; cases hx1.symm; cases hx2.symm
  sym_steps
  sym_call hfmt

@[fn_spec "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_"]
theorem adapter_stdout_lock_write_str_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_" =
      pl.atomAddr rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom pl)
    (hven : pl.veneerAt
      rNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6Atom.id
      0x18 = none)
    (hwrite_all : AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
      (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvXNvNtCsiKaSbYLw9fL_3std2io17default_write_fmtINtB2_7AdapterNtNtB4_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_strB6_")
      ctx
      (adapterStdoutLockWriteStrSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes) := by
  rw [hsym]
  exact adapter_stdout_lock_write_str_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr strPtr dq bs bufBytes outBytes hcode hven hwrite_all

@[fn_spec "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_"]
theorem adapter_stdout_lock_write_char_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr : BitVec 64) (adq : Dfrac) (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr : BitVec 64) (c : BitVec 32)
    (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_" =
      pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9Atom.id
      0x30 = none)
    (hwrite_all : ∀ (scratchPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr stdoutLockWriteAllSym) ctx
        (stdoutLockWriteAllSpec lockPtr ldq reentrantPtr cap bufPtr scratchPtr .full
          [c.truncate 8] bufBytes outBytes)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write10write_charB9_")
      ctx
      (adapterStdoutLockWriteCharAsciiSpec adapterPtr adq lockPtr ldq reentrantPtr cap bufPtr c bufBytes outBytes) := by
  rw [hsym]
  exact adapter_stdout_lock_write_char_atom_ok adapterPtr adq lockPtr ldq
    reentrantPtr cap bufPtr c bufBytes outBytes hcode hven hwrite_all

@[fn_spec "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_"]
theorem adapter_stdout_lock_write_fmt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (adapterPtr templatePtr argsPtr : BitVec 64)
    (innerNeed : Nat) (P Q : SepProp) (expectedRet : BitVec 32 := 0#32)
    (hsym : pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_" =
      pl.atomAddr rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom pl)
    (hven : pl.veneerAt
      rNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9Atom.id
      0x10 = none)
    (hfmt : AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (coreFmtWriteTargetSpec adapterPtr
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_54AtomId)
        templatePtr argsPtr innerNeed P Q expectedRet)) :
    AbiCallOk onExit
      (pl.symAddr "_RNvYINtNvNtCsiKaSbYLw9fL_3std2io17default_write_fmt7AdapterNtNtB7_5stdio10StdoutLockENtNtCs2kXltWtc1W_4core3fmt5Write9write_fmtB9_")
      ctx
      (adapterStdoutLockWriteFmtSpec adapterPtr templatePtr argsPtr innerNeed P Q expectedRet) := by
  rw [hsym]
  exact adapter_stdout_lock_write_fmt_atom_ok adapterPtr templatePtr argsPtr innerNeed P Q expectedRet
    hcode hven hfmt

end VerifiedLibraries.RustStd

end
