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
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `<unix::Stdout as Write>::write_all` & `BufWriter<StdoutRaw>::flush_buf` (`Io.UnixStdout`)

Verifies the two low-level standard-output flushing routines in `VerifiedLibraries/RustStd`:
1. `_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_`
   (`unixStdoutWriteAllSpec`): writes `bs` (`bs.length < syscallErrThreshold.toNat`, handling both
   `bs = []` and multi-chunk `MAX_RW_COUNT`-clamped partial writes for `0 < bs.length`) to
   `stdoutStream` and returns `x0 = 0#64` (`Ok(())`).
2. `_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_`
   (`bufWriterFlushBufSpec`): flushes the buffered slice `bufBytes` (both the general multi-chunk
   loop `buf_writer_flush_buf_gen_atom_ok` and the single-`write` `cap.toNat ≤ MAX_RW_COUNT` form
   `buf_writer_flush_buf_atom_ok`) to `stdoutStream`, resets `self.len := 0#64`, recombines the heap
   buffer back into `ptsToUninit bufPtr cap.toNat`, and returns `x0 = 0#64` (`Ok(())`).
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-- Symbol name of `core::io::error::os_functions::OS_FUNCTIONS` (GOT-loaded in `unix::Stdout::write_all`). -/
abbrev osFunctionsSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"

/-! ## Shared `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>` Spatial Layout -/

/-- The 25 active bytes of `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>` at `bwPtr`
    (`bwPtr = stdoutGlobalAddr pl + 24#64` inside `STDOUT`):
    `[+0x00] = cap`, `[+0x08] = bufPtr`, `[+0x10] = bufBytes.length`, `[+0x18] = panicked (0#8)`. -/
def bufWriterStdoutFields (bwPtr cap bufPtr : BitVec 64) (bufLen : Nat) : SepProp :=
  ptsToU64 bwPtr .full cap ∗
  ptsToU64 (bwPtr + 0x8#64) .full bufPtr ∗
  ptsToU64 (bwPtr + 0x10#64) .full (BitVec.ofNat 64 bufLen) ∗
  ptsToU8 (bwPtr + 0x18#64) .full 0#8

/-- Heap buffer ownership for `BufWriter<StdoutRaw>` / `LineWriter<StdoutRaw>`:
    `bufBytes` at `[bufPtr .. bufPtr + bufBytes.length)` followed by
    `cap.toNat - bufBytes.length` uninitialized bytes. -/
def bufWriterStdoutBuf (cap bufPtr : BitVec 64) (bufBytes : List (BitVec 8)) : SepProp :=
  ptsTo bufPtr .full bufBytes ∗
  ptsToUninit (bufPtr + BitVec.ofNat 64 bufBytes.length) (cap.toNat - bufBytes.length)

/-! ## 1. `<unix::Stdout as Write>::write_all` -/

/-- Contract for `<std::sys::stdio::unix::Stdout as std::io::Write>::write_all`:
    note `unix::Stdout` is a ZST, so `(x0, x1) = (bufPtr, bs.length)`. -/
def unixStdoutWriteAllSpec (bufPtr : BitVec 64) (dq : Dfrac)
    (bs outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = bufPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      bs.length < syscallErrThreshold.toNat⌝ ∗
    ptsTo bufPtr dq bs ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsTo bufPtr dq bs ∗
    stdoutStream (outBytes ++ bs)

#derive_abi_frames unixStdoutWriteAllSpec

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left hk

private theorem stp_off_48 (s : BitVec 64) : s + 32#64 + 16#64 = s + 48#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_64 (s : BitVec 64) : s + 48#64 + 16#64 = s + 64#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_80 (s : BitVec 64) : s + 64#64 + 16#64 = s + 80#64 := by
  rw [BitVec.add_assoc]; rfl
private theorem stp_off_96 (s : BitVec 64) : s + 80#64 + 16#64 = s + 96#64 := by
  rw [BitVec.add_assoc]; rfl

private abbrev writeAllAtom :=
  rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom

private def stdioStackSaved112 (rb : MachineRegs) : SepProp :=
  ptsToUninit (rb.sp - 112#64) 16 ∗
  ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem unix_stdout_write_all_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Q : SepProp) (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hsp2 : rb2.sp = rb.sp - 112#64)
    (hcode : ctx ⊢ CodeAtomLoaded writeAllAtom pl)
    (hcs2 :
      CalleeSavedPreserved
        { rb with
            x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
            x22 := rb2.x22, x23 := rb2.x23, x24 := rb2.x24,
            x25 := rb2.x25, x26 := rb2.x26, x27 := rb2.x27,
            x28 := rb2.x28, x29 := rb2.x29, sp := rb.sp - 112#64 }
        rb2) :
    Reaches onExit (pl.atomAddr writeAllAtom.id + BitVec.ofNat 64 200)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ stdioStackSaved112 rb ∗ Q)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ Q) := by
  dsimp only [stdioStackSaved112]
  have hrb2 : rb2 = { rb2 with sp := rb.sp - 112#64 } := by
    cases rb2; dsimp at hsp2; subst hsp2; rfl
  conv => arg 3; rw [hrb2]
  sym_steps
  sym_stack_free
  sym_ret

private theorem unix_stdout_write_all_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hlen_err : bs.length < syscallErrThreshold.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded writeAllAtom pl)
    (hven_write : pl.veneerAt writeAllAtom.id 0x64 = none)
    (hwrite :
      ∀ (s out : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq s out))
    (fuel : Nat) (acc rem : List (BitVec 8)) (rb1 : MachineRegs)
    (hbs_split : acc ++ rem = bs)
    (hrem_pos : 0 < rem.length)
    (hfuel : rem.length ≤ fuel)
    (hx0 : rb1.x0 = 1#64)
    (hx1 : rb1.x1 = bufPtr + BitVec.ofNat 64 acc.length)
    (hx2 : rb1.x2 = BitVec.ofNat 64 rem.length)
    (hx20 : rb1.x20 = BitVec.ofNat 64 rem.length)
    (hx21 : rb1.x21 = bufPtr + BitVec.ofNat 64 acc.length)
    (hsp1 : rb1.sp = rb.sp - 112#64)
    (hcs1 :
      CalleeSavedPreserved
        { rb with
            x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21,
            x22 := rb1.x22, x23 := rb1.x23, x24 := rb1.x24,
            x25 := rb1.x25, x26 := rb1.x26, x27 := rb1.x27,
            x28 := rb1.x28, x29 := rb1.x29, sp := rb1.sp }
        rb1) :
    Reaches onExit (pl.atomAddr writeAllAtom.id + BitVec.ofNat 64 100)
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 112#64) 32 ∗ stdioStackSaved112 rb ∗
        ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ acc))
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs)) := by
  induction fuel generalizing acc rem rb1 with
  | zero => omega
  | succ fuel ih =>
    have hrb1 : rb1 = { rb1 with
        x0 := 1#64, x1 := bufPtr + BitVec.ofNat 64 acc.length,
        x2 := BitVec.ofNat 64 rem.length, x20 := BitVec.ofNat 64 rem.length,
        x21 := bufPtr + BitVec.ofNat 64 acc.length, sp := rb.sp - 112#64 } := by
      cases rb1; dsimp at hx0 hx1 hx2 hx20 hx21 hsp1
      subst hx0 hx1 hx2 hx20 hx21 hsp1; rfl
    conv => arg 3; rw [hrb1]
    have hsp112 : (rb.sp - 112#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; exact hsp_bound)]
      change (rb.sp.toNat - 112) % 16 = 0
      omega
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hmax_pos : 0 < MAX_RW_COUNT := by decide
    have hacc_rem_len : acc.length + rem.length = bs.length := by
      rw [← List.length_append, hbs_split]
    have hbs_u64 : bs.length < 2 ^ 64 := by
      have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
      omega
    have hacc_u64 : acc.length < 2 ^ 64 := by omega
    have hrem_u64 : rem.length < 2 ^ 64 := by omega
    have hrem_err : rem.length < syscallErrThreshold.toNat := by omega
    have hacc_toNat : (BitVec.ofNat 64 acc.length).toNat = acc.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_u64]
    have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_u64]
    have hrem_lt_thr : BitVec.ofNat 64 rem.length < syscallErrThreshold := by
      rw [BitVec.lt_def, hrem_toNat]
      exact hrem_err
    have hvac : rem = [] → (bufPtr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT := by
      intro h; rw [h] at hrem_pos; cases hrem_pos
    have hsplit_pts :
        ptsTo bufPtr dq bs =
          (ptsTo bufPtr dq acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) dq rem) := by
      rw [← hbs_split]
      exact ptsTo_append (by omega)
    conv => arg 3; rw [hsplit_pts]
    sym_call (hwrite rem (outBytes ++ acc))
    have hcs_w := hcs
    have hn_pos : 0 < min rem.length MAX_RW_COUNT := by omega
    have hn_le : min rem.length MAX_RW_COUNT ≤ rem.length := Nat.min_le_left _ _
    have hn_u64 : min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
    have hn_toNat :
        (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)).toNat = min rem.length MAX_RW_COUNT := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_u64]
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)) (by sep_frame)
    intro hret_w
    sym_steps
    sym_branch hcmn
    · exfalso
      rw [hret_w] at hcmn
      have hv := congrArg BitVec.toNat (eq_of_beq hcmn)
      rw [BitVec.toNat_add, hn_toNat] at hv
      have hlt64 : min rem.length MAX_RW_COUNT + 1 < 2 ^ 64 := by
        have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      change (min rem.length MAX_RW_COUNT + 1) % 2 ^ 64 = 0 at hv
      rw [Nat.mod_eq_of_lt hlt64] at hv
      omega
    · sym_branch hcbz0
      · exfalso
        rw [hret_w] at hcbz0
        have hv := congrArg BitVec.toNat (eq_of_beq hcbz0)
        rw [hn_toNat] at hv
        change min rem.length MAX_RW_COUNT = 0 at hv
        omega
      · sym_steps
        sym_branch hlo
        · exfalso
          rw [hret_w, decide_eq_true_eq, BitVec.lt_def, hrem_toNat, hn_toNat] at hlo
          omega
        · have hsub_rem :
              BitVec.ofNat 64 rem.length - BitVec.ofNat 64 (min rem.length MAX_RW_COUNT) =
                BitVec.ofNat 64 (rem.length - min rem.length MAX_RW_COUNT) := by
            apply BitVec.eq_of_toNat_eq
            have hd_u64 : rem.length - min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn_toNat, hrem_toNat]; exact hn_le),
              hrem_toNat, hn_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_u64]
          sym_steps
          sym_branch hdone
          · rw [hret_w, hsub_rem] at hdone
            have hd0 : rem.length - min rem.length MAX_RW_COUNT = 0 := by
              have hv := congrArg BitVec.toNat (eq_of_beq hdone)
              have hd_u64 : rem.length - min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd_u64] at hv
              exact hv
            have hn_eq_rem : min rem.length MAX_RW_COUNT = rem.length := by omega
            have hout_eq :
                (outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) = outBytes ++ bs := by
              rw [hn_eq_rem, List.take_length, List.append_assoc, hbs_split]
            refine Reaches.mono_pre ?hpre_ep
              (unix_stdout_write_all_epilogue (ptsTo bufPtr dq bs ∗ stdoutStream (outBytes ++ bs))
                rb ?rb_ep hsp hsp_bound ?hsp_ep hcode ?hcs_ep)
            case hpre_ep =>
              rw [hsplit_pts, ← hout_eq]
              sep_cancel; exact sepConj_elim_right _ _
            case hsp_ep => rfl
            case hcs_ep =>
              exact {
                d8_eq := hcs_w.d8_eq.trans hcs1.d8_eq
                d9_eq := hcs_w.d9_eq.trans hcs1.d9_eq
                d10_eq := hcs_w.d10_eq.trans hcs1.d10_eq
                d11_eq := hcs_w.d11_eq.trans hcs1.d11_eq
                d12_eq := hcs_w.d12_eq.trans hcs1.d12_eq
                d13_eq := hcs_w.d13_eq.trans hcs1.d13_eq
                d14_eq := hcs_w.d14_eq.trans hcs1.d14_eq
                d15_eq := hcs_w.d15_eq.trans hcs1.d15_eq }
          · rw [hret_w, hsub_rem] at hdone
            have hd_pos : 0 < rem.length - min rem.length MAX_RW_COUNT := by
              cases hdz : rem.length - min rem.length MAX_RW_COUNT with
              | zero => rw [hdz] at hdone; simp at hdone
              | succ _ => omega
            sym_steps
            let acc' := acc ++ rem.take (min rem.length MAX_RW_COUNT)
            let rem' := rem.drop (min rem.length MAX_RW_COUNT)
            have hacc'_len : acc'.length = acc.length + min rem.length MAX_RW_COUNT := by
              change (acc ++ rem.take (min rem.length MAX_RW_COUNT)).length = _
              rw [List.length_append, List.length_take]
              omega
            have hrem'_len : rem'.length = rem.length - min rem.length MAX_RW_COUNT :=
              List.length_drop
            have hptr_next :
                bufPtr + BitVec.ofNat 64 acc.length + rb_ret.x0 =
                  bufPtr + BitVec.ofNat 64 acc'.length := by
              rw [hret_w, hacc'_len, BitVec.add_assoc]
              congr 1
              apply BitVec.eq_of_toNat_eq
              have hsum_u64 : acc.length + min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
              rw [BitVec.toNat_add, hacc_toNat, hn_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt hsum_u64]
            have hcnt_next :
                BitVec.ofNat 64 rem.length - rb_ret.x0 = BitVec.ofNat 64 rem'.length := by
              rw [hret_w, hsub_rem, ← hrem'_len]
            refine Reaches.mono_pre ?hpre_ih
              (ih acc' rem' ?rb_next
                (by
                  change (acc ++ rem.take _) ++ rem.drop _ = bs
                  rw [List.append_assoc, List.take_append_drop, hbs_split])
                (by rw [hrem'_len]; exact hd_pos)
                (by rw [hrem'_len]; omega)
                ?hx0_ih ?hx1_ih ?hx2_ih ?hx20_ih ?hx21_ih ?hsp_ih ?hcs_ih)
            case hpre_ih =>
              have hout_assoc :
                  (outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) = outBytes ++ acc' :=
                List.append_assoc _ _ _
              rw [hsplit_pts, hout_assoc]
              sep_cancel; exact sepConj_elim_right _ _
            case hx0_ih => rfl
            case hx1_ih => exact hptr_next
            case hx2_ih => exact hcnt_next
            case hx20_ih => exact hcnt_next
            case hx21_ih => exact hptr_next
            case hsp_ih => rfl
            case hcs_ih =>
              exact {
                d8_eq := hcs_w.d8_eq.trans hcs1.d8_eq
                d9_eq := hcs_w.d9_eq.trans hcs1.d9_eq
                d10_eq := hcs_w.d10_eq.trans hcs1.d10_eq
                d11_eq := hcs_w.d11_eq.trans hcs1.d11_eq
                d12_eq := hcs_w.d12_eq.trans hcs1.d12_eq
                d13_eq := hcs_w.d13_eq.trans hcs1.d13_eq
                d14_eq := hcs_w.d14_eq.trans hcs1.d14_eq
                d15_eq := hcs_w.d15_eq.trans hcs1.d15_eq }

theorem unix_stdout_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false))
    (hven_write :
      pl.veneerAt
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
        0x64 = none)
    (hwrite :
      ∀ (s out : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq s out)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
      ctx
      (unixStdoutWriteAllSpec bufPtr dq bs outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [unixStdoutWriteAllSpec]
  have hpure_front :
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
        (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
          ptsTo bufPtr dq bs ∗ stdoutStream outBytes)) =
      (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
        bufPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < syscallErrThreshold.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 144 ∗
          ptsTo bufPtr dq bs ∗ stdoutStream outBytes)) := by ac_rfl
  rw [hpure_front]
  refine Reaches.pure_left fun ⟨hx0, hx1, _hbuf_bound, hlen_err⟩ => ?_
  subst hx0
  have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
  have hlen_u64 : bs.length < 2 ^ 64 := by
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  sym_stack_alloc 112
  sym_steps
  simp only [stp_off_48, stp_off_64, stp_off_80, stp_off_96, hx1]
  sym_branch hcbz_init
  · have hbs_nil : bs = [] := by
      have hz : (BitVec.ofNat 64 bs.length).toNat = 0 := by
        have h := congrArg BitVec.toNat (eq_of_beq hcbz_init)
        simpa using h
      rw [hlen_toNat] at hz
      exact List.eq_nil_of_length_eq_zero hz
    subst hbs_nil
    refine Reaches.mono_pre ?hpre0
      (unix_stdout_write_all_epilogue (ptsTo rb.x0 dq [] ∗ stdoutStream (outBytes ++ []))
        rb ?rb0 hsp hsp_bound ?hsp0 hcode ?hcs0)
    case hpre0 =>
      dsimp only [stdioStackSaved112]
      simp only [List.append_nil]
      sep_cancel; exact sepConj_elim_right _ _
    case hsp0 => rfl
    case hcs0 => exact {}
  · have hbs_pos : 0 < bs.length := by
      cases hlen0 : bs.length with
      | zero =>
        rw [hlen0] at hcbz_init
        simp at hcbz_init
      | succ _ => omega
    sym_steps
    refine Reaches.mono_pre ?hpre1
      (unix_stdout_write_all_loop rb.x0 dq bs outBytes rb hsp hsp_bound hlen_err
        hcode hven_write hwrite bs.length [] bs ?rb_init
        rfl hbs_pos (Nat.le_refl _)
        ?hx0_1 ?hx1_1 ?hx2_1 ?hx20_1 ?hx21_1 ?hsp_1 ?hcs_1)
    case hpre1 =>
      dsimp only [stdioStackSaved112]
      simp only [List.append_nil]
      sep_cancel; exact sepConj_elim_right _ _
    case hx0_1 => rfl
    case hx1_1 => exact (BitVec.add_zero rb.x0).symm
    case hx2_1 => rfl
    case hx20_1 => rfl
    case hx21_1 => exact (BitVec.add_zero rb.x0).symm
    case hsp_1 => rfl
    case hcs_1 => exact {}

@[fn_spec "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_"]
theorem unix_stdout_write_all_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bufPtr : BitVec 64) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hsym :
      pl.symAddr
        "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_" =
      pl.atomAddr
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id)
    (hcode :
      ctx ⊢ CodeAtomLoaded
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym osFunctionsSym false))
    (hven_write :
      pl.veneerAt
        rNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBaAtom.id
        0x64 = none)
    (hwrite :
      ∀ (s out : List (BitVec 8)),
        AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec dq s out)) :
    AbiCallOk onExit
      (pl.symAddr
        "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_")
      ctx
      (unixStdoutWriteAllSpec bufPtr dq bs outBytes) := by
  rw [hsym]
  exact unix_stdout_write_all_atom_ok bufPtr dq bs outBytes hcode hgot hven_write hwrite

/-! ## 2. `BufWriter<StdoutRaw>::flush_buf` -/

/-- Contract for `BufWriter<StdoutRaw>::flush_buf(self = bwPtr)`:
    flushes `bufBytes` (`bufBytes.length ≤ cap.toNat < syscallErrThreshold.toNat`) to `stdoutStream`,
    resets `self.len := 0`, recombines the heap buffer into `ptsToUninit bufPtr cap.toNat`,
    and returns `x0 = 0#64` (`Ok(())`). -/
def bufWriterFlushBufSpec (bwPtr cap bufPtr : BitVec 64)
    (bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 144
  pre := fun rb =>
    ⌜rb.x0 = bwPtr ∧
      bwPtr.toNat % 8 = 0 ∧
      bwPtr.toNat + 25 ≤ 2 ^ 64 ∧
      bufBytes.length ≤ cap.toNat ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
    bufWriterStdoutBuf cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
    ptsToUninit bufPtr cap.toNat ∗
    stdoutStream (outBytes ++ bufBytes)

#derive_abi_frames bufWriterFlushBufSpec

private theorem bw_field_align {bwPtr : BitVec 64}
    (halign : bwPtr.toNat % 8 = 0) (hbnd : bwPtr.toNat + 25 ≤ 2 ^ 64) :
    (bwPtr + 0x8#64).toNat % 8 = 0 ∧ (bwPtr + 0x10#64).toNat % 8 = 0 := by
  have h8 : (bwPtr + 0x8#64).toNat = bwPtr.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change bwPtr.toNat + 8 < 2 ^ 64; omega)
  have h16 : (bwPtr + 0x10#64).toNat = bwPtr.toNat + 16 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (by change bwPtr.toNat + 16 < 2 ^ 64; omega)
  omega

private abbrev flushBufAtom :=
  rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom

private theorem bufWriterStdoutBuf_to_uninit {cap bufPtr : BitVec 64} {bufBytes : List (BitVec 8)}
    (hlen : bufBytes.length ≤ cap.toNat) :
    bufWriterStdoutBuf cap bufPtr bufBytes ⊢ |==> ptsToUninit bufPtr cap.toNat := by
  dsimp only [bufWriterStdoutBuf]
  have hcap64 : bufBytes.length + (cap.toNat - bufBytes.length) ≤ 2 ^ 64 := by
    have := cap.isLt
    omega
  have hsum : bufBytes.length + (cap.toNat - bufBytes.length) = cap.toNat := by omega
  conv => rhs; rw [← hsum, ptsToUninit_add hcap64]
  exact Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full bufPtr bufBytes)) (bupd_frame_r _ _)

private def flushBufStackSaved (rb : MachineRegs) : SepProp :=
  ptsToUninit (rb.sp - 112#64) 16 ∗
  ptsTo (rb.sp - 112#64 + 16#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (rb.sp - 112#64 + 32#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (rb.sp - 112#64 + 48#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (rb.sp - 112#64 + 64#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (rb.sp - 112#64 + 80#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (rb.sp - 112#64 + 96#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

private theorem buf_writer_flush_buf_epilogue {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (P_rest Q : SepProp) (hupd : P_rest ⊢ |==> Q)
    (rb rb2 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hx28 : rb2.x28 = 0#64) (hsp2 : rb2.sp = rb.sp - 112#64)
    (hcode : ctx ⊢ CodeAtomLoaded flushBufAtom pl)
    (hcs2 :
      CalleeSavedPreserved
        { rb with
            x19 := rb2.x19, x20 := rb2.x20, x21 := rb2.x21,
            x22 := rb2.x22, x23 := rb2.x23, x24 := rb2.x24,
            x25 := rb2.x25, x26 := rb2.x26, x27 := rb2.x27,
            x28 := 0#64, x29 := rb2.x29, sp := rb.sp - 112#64 }
        rb2) :
    Reaches onExit (pl.atomAddr flushBufAtom.id + BitVec.ofNat 64 296)
      (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb ∗ P_rest)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
            ⌜rb'.x0 = 0#64⌝ ∗ Q) := by
  refine Reaches.bupd_left
    (Q := ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb ∗ Q) ?hb ?hk
  case hb =>
    have hassoc :
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb ∗ P_rest) =
        ((ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb) ∗ P_rest) := by ac_rfl
    have hassocQ :
        (ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb ∗ Q) =
        ((ctx ∗ regsOwn rb2 ∗ StackBelow (rb.sp - 112#64) 32 ∗ flushBufStackSaved rb) ∗ Q) := by ac_rfl
    rw [hassoc, hassocQ]
    exact Entails.trans (sepConj_mono_right _ hupd) (bupd_frame_l _ _)
  case hk =>
    dsimp only [flushBufStackSaved]
    have hrb2 : rb2 = { rb2 with x28 := 0#64, sp := rb.sp - 112#64 } := by
      cases rb2; dsimp at hx28 hsp2; subst hx28 hsp2; rfl
    conv => arg 3; rw [hrb2]
    sym_steps
    sym_stack_free
    sym_ret

private theorem buf_writer_flush_buf_gen_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (rb : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hbw8_align : (bwPtr + 0x8#64).toNat % 8 = 0)
    (hbw16_align : (bwPtr + 0x10#64).toNat % 8 = 0)
    (hlen_le_cap : bufBytes.length ≤ cap.toNat)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hcode : ctx ⊢ CodeAtomLoaded flushBufAtom pl)
    (hven_write : pl.veneerAt flushBufAtom.id 0x64 = none)
    (hven_memmove : pl.veneerAt flushBufAtom.id 0xfc = none)
    (hwrite : ∀ (s out : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full s out))
    (hmemmove :
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (fuel : Nat) (acc rem : List (BitVec 8)) (rb1 : MachineRegs)
    (hsplit : acc ++ rem = bufBytes)
    (hrem_pos : 0 < rem.length)
    (hfuel : rem.length ≤ fuel)
    (hx19 : rb1.x19 = bwPtr) (hx20 : rb1.x20 = BitVec.ofNat 64 acc.length)
    (hx23 : rb1.x23 = bufPtr) (hx24 : rb1.x24 = BitVec.ofNat 64 bufBytes.length)
    (hx27 : rb1.x27 = 1#64) (hsp1 : rb1.sp = rb.sp - 112#64)
    (hcs1 :
      CalleeSavedPreserved
        { rb with
            x19 := rb1.x19, x20 := rb1.x20, x21 := rb1.x21,
            x22 := rb1.x22, x23 := rb1.x23, x24 := rb1.x24,
            x25 := rb1.x25, x26 := rb1.x26, x27 := rb1.x27,
            x28 := rb1.x28, x29 := rb1.x29, sp := rb1.sp }
        rb1) :
    Reaches onExit (pl.atomAddr flushBufAtom.id + BitVec.ofNat 64 80)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 112#64) 32 ∗
        flushBufStackSaved rb ∗
        bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗
        stdoutStream (outBytes ++ acc))
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
            ⌜rb'.x0 = 0#64⌝ ∗
            bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
            ptsToUninit bufPtr cap.toNat ∗
            stdoutStream (outBytes ++ bufBytes)) := by
  induction fuel generalizing acc rem rb1 with
  | zero => omega
  | succ fuel ih =>
    conv => arg 3; dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
    have hrb1 : rb1 = { rb1 with
        x19 := bwPtr, x20 := BitVec.ofNat 64 acc.length, x23 := bufPtr,
        x24 := BitVec.ofNat 64 bufBytes.length, x27 := 1#64, sp := rb.sp - 112#64 } := by
      cases rb1; dsimp at hx19 hx20 hx23 hx24 hx27 hsp1
      subst hx19 hx20 hx23 hx24 hx27 hsp1; rfl
    conv => arg 3; rw [hrb1]
    have hsp112 : (rb.sp - 112#64).toNat % 16 = 0 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; exact hsp_bound)]
      change (rb.sp.toNat - 112) % 16 = 0
      omega
    have hlen_err : bufBytes.length < syscallErrThreshold.toNat :=
      Nat.lt_of_le_of_lt hlen_le_cap hcap_err
    have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
    have hmax_pos : 0 < MAX_RW_COUNT := by decide
    have hacc_rem : acc.length + rem.length = bufBytes.length := by
      rw [← List.length_append, hsplit]
    have hlen_u64 : bufBytes.length < 2 ^ 64 := by
      have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
      omega
    have hacc_u64 : acc.length < 2 ^ 64 := by omega
    have hrem_u64 : rem.length < 2 ^ 64 := by omega
    have hrem_err : rem.length < syscallErrThreshold.toNat := by omega
    have hlen_toNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
    have hacc_toNat : (BitVec.ofNat 64 acc.length).toNat = acc.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hacc_u64]
    have hrem_toNat : (BitVec.ofNat 64 rem.length).toNat = rem.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrem_u64]
    have hrem_lt_thr : BitVec.ofNat 64 rem.length < syscallErrThreshold := by
      rw [BitVec.lt_def, hrem_toNat]
      exact hrem_err
    have hsub_len :
        BitVec.ofNat 64 bufBytes.length - BitVec.ofNat 64 acc.length =
          BitVec.ofNat 64 rem.length := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hacc_toNat, hlen_toNat]; omega),
        hlen_toNat, hacc_toNat, hrem_toNat]
      omega
    have hvac : rem = [] → (bufPtr + BitVec.ofNat 64 acc.length).toNat ≤ USER_VA_LIMIT := by
      intro h; rw [h] at hrem_pos; cases hrem_pos
    have hsplit_pts :
        ptsTo bufPtr .full bufBytes =
          (ptsTo bufPtr .full acc ∗ ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full rem) := by
      rw [← hsplit]
      exact ptsTo_append (by omega)
    sym_steps
    simp only [hsub_len]
    conv => arg 3; rw [hsplit_pts]
    sym_call (hwrite rem (outBytes ++ acc))
    have hcs_w := hcs
    have hn_pos : 0 < min rem.length MAX_RW_COUNT := by omega
    have hn_le : min rem.length MAX_RW_COUNT ≤ rem.length := Nat.min_le_left _ _
    have hn_u64 : min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
    have hn_toNat :
        (BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)).toNat = min rem.length MAX_RW_COUNT := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn_u64]
    apply Reaches.assert_pure
      (φ := rb_ret.x0 = BitVec.ofNat 64 (min rem.length MAX_RW_COUNT)) (by sep_frame)
    intro hret_w
    sym_steps
    sym_branch hcmn
    · exfalso
      rw [hret_w] at hcmn
      have hv := congrArg BitVec.toNat (eq_of_beq hcmn)
      rw [BitVec.toNat_add, hn_toNat] at hv
      have hlt64 : min rem.length MAX_RW_COUNT + 1 < 2 ^ 64 := by
        have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      change (min rem.length MAX_RW_COUNT + 1) % 2 ^ 64 = 0 at hv
      rw [Nat.mod_eq_of_lt hlt64] at hv
      omega
    · sym_steps
      sym_branch hcbz0
      · exfalso
        rw [hret_w] at hcbz0
        have hv := congrArg BitVec.toNat (eq_of_beq hcbz0)
        rw [hn_toNat] at hv
        change min rem.length MAX_RW_COUNT = 0 at hv
        omega
      · have hsum_u64 : acc.length + min rem.length MAX_RW_COUNT < 2 ^ 64 := by omega
        have hsum_toNat :
            (BitVec.ofNat 64 (acc.length + min rem.length MAX_RW_COUNT)).toNat =
              acc.length + min rem.length MAX_RW_COUNT := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum_u64]
        have hadd_acc :
            BitVec.ofNat 64 (min rem.length MAX_RW_COUNT) + BitVec.ofNat 64 acc.length =
              BitVec.ofNat 64 (acc.length + min rem.length MAX_RW_COUNT) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, hn_toNat, hacc_toNat, hsum_toNat]
          have hcomm : min rem.length MAX_RW_COUNT + acc.length =
              acc.length + min rem.length MAX_RW_COUNT := Nat.add_comm _ _
          rw [hcomm, Nat.mod_eq_of_lt hsum_u64]
        sym_steps
        sym_branch hls
        · rw [hret_w, hadd_acc, decide_eq_true_eq, BitVec.le_def, hlen_toNat, hsum_toNat] at hls
          have hn_eq_rem : min rem.length MAX_RW_COUNT = rem.length := by omega
          have hdone_sum : acc.length + min rem.length MAX_RW_COUNT = bufBytes.length := by omega
          sym_branch hlo
          · exfalso
            rw [hret_w, hadd_acc, hdone_sum] at hlo
            simp at hlo
          · sym_steps
            simp only [hret_w, hadd_acc, hdone_sum, BitVec.sub_self]
            have hdst_end_bound : bufPtr.toNat + (0#64).toNat ≤ 2 ^ 64 := Nat.le_of_lt bufPtr.isLt
            have hsrc_end_bound :
                (bufPtr + BitVec.ofNat 64 bufBytes.length).toNat + (0#64).toNat ≤ 2 ^ 64 :=
              Nat.le_of_lt (bufPtr + BitVec.ofNat 64 bufBytes.length).isLt
            have hout_eq :
                (outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) =
                  outBytes ++ bufBytes := by
              rw [hn_eq_rem, List.take_length, List.append_assoc, hsplit]
            have hemp_mm : stdoutStream ((outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT)) =
                (ptsTo bufPtr .full [] ∗ ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full [] ∗
                  stdoutStream (outBytes ++ bufBytes)) := by
              rw [hout_eq]
              simp only [ptsTo_nil, emp_sepConj]
            rw [hemp_mm]
            dsimp only [memmoveSpec] at hmemmove
            sym_call hmemmove
            simp only [ptsTo_nil, emp_sepConj]
            have hcs_m := hcs
            sym_steps 3
            refine Reaches.mono_pre ?hpre_ep (buf_writer_flush_buf_epilogue
              (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
                bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream (outBytes ++ bufBytes))
              (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
                ptsToUninit bufPtr cap.toNat ∗ stdoutStream (outBytes ++ bufBytes))
              (bupd_frame_mid (bufWriterStdoutBuf_to_uninit hlen_le_cap))
              rb ?rb_ep hsp hsp_bound ?hx28_ep ?hsp_ep hcode ?hcs_ep)
            case hpre_ep =>
              dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
              rw [hsplit_pts]
              sep_cancel; exact sepConj_elim_right _ _
            case hx28_ep => rfl
            case hsp_ep => rfl
            case hcs_ep =>
              exact {
                d8_eq := hcs_m.d8_eq.trans (hcs_w.d8_eq.trans hcs1.d8_eq)
                d9_eq := hcs_m.d9_eq.trans (hcs_w.d9_eq.trans hcs1.d9_eq)
                d10_eq := hcs_m.d10_eq.trans (hcs_w.d10_eq.trans hcs1.d10_eq)
                d11_eq := hcs_m.d11_eq.trans (hcs_w.d11_eq.trans hcs1.d11_eq)
                d12_eq := hcs_m.d12_eq.trans (hcs_w.d12_eq.trans hcs1.d12_eq)
                d13_eq := hcs_m.d13_eq.trans (hcs_w.d13_eq.trans hcs1.d13_eq)
                d14_eq := hcs_m.d14_eq.trans (hcs_w.d14_eq.trans hcs1.d14_eq)
                d15_eq := hcs_m.d15_eq.trans (hcs_w.d15_eq.trans hcs1.d15_eq) }
        · rw [hret_w, hadd_acc, decide_eq_false_iff_not, BitVec.le_def, hlen_toNat, hsum_toNat] at hls
          let acc' := acc ++ rem.take (min rem.length MAX_RW_COUNT)
          let rem' := rem.drop (min rem.length MAX_RW_COUNT)
          have hacc'_len : acc'.length = acc.length + min rem.length MAX_RW_COUNT := by
            change (acc ++ rem.take (min rem.length MAX_RW_COUNT)).length = _
            rw [List.length_append, List.length_take]
            omega
          have hrem'_len : rem'.length = rem.length - min rem.length MAX_RW_COUNT :=
            List.length_drop
          have hx20_next :
              rb_ret.x0 + BitVec.ofNat 64 acc.length = BitVec.ofNat 64 acc'.length := by
            rw [hret_w, hadd_acc, ← hacc'_len]
          refine Reaches.mono_pre ?hpre_ih
            (ih acc' rem' ?rb_next
              (by
                change (acc ++ rem.take _) ++ rem.drop _ = bufBytes
                rw [List.append_assoc, List.take_append_drop, hsplit])
              (by rw [hrem'_len]; omega)
              (by rw [hrem'_len]; omega)
              ?hx19_ih ?hx20_ih ?hx23_ih ?hx24_ih ?hx27_ih ?hsp_ih ?hcs_ih)
          case hpre_ih =>
            dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
            have hout_assoc :
                (outBytes ++ acc) ++ rem.take (min rem.length MAX_RW_COUNT) = outBytes ++ acc' :=
              List.append_assoc _ _ _
            rw [hsplit_pts, hout_assoc]
            sep_cancel; exact sepConj_elim_right _ _
          case hx19_ih => rfl
          case hx20_ih => exact hx20_next
          case hx23_ih => rfl
          case hx24_ih => rfl
          case hx27_ih => rfl
          case hsp_ih => rfl
          case hcs_ih =>
            exact {
              d8_eq := hcs_w.d8_eq.trans hcs1.d8_eq
              d9_eq := hcs_w.d9_eq.trans hcs1.d9_eq
              d10_eq := hcs_w.d10_eq.trans hcs1.d10_eq
              d11_eq := hcs_w.d11_eq.trans hcs1.d11_eq
              d12_eq := hcs_w.d12_eq.trans hcs1.d12_eq
              d13_eq := hcs_w.d13_eq.trans hcs1.d13_eq
              d14_eq := hcs_w.d14_eq.trans hcs1.d14_eq
              d15_eq := hcs_w.d15_eq.trans hcs1.d15_eq }

private theorem buf_writer_flush_buf_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (rb rb1 : MachineRegs)
    (hsp : rb.sp.toNat % 16 = 0) (hsp_bound : 112 ≤ rb.sp.toNat)
    (hbw8_align : (bwPtr + 0x8#64).toNat % 8 = 0)
    (hbw16_align : (bwPtr + 0x10#64).toNat % 8 = 0)
    (hlen_le_cap : bufBytes.length ≤ cap.toNat)
    (hcap_err : cap.toNat < syscallErrThreshold.toNat)
    (hcap_max : cap.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < bufBytes.length)
    (hx19 : rb1.x19 = bwPtr) (hx20 : rb1.x20 = 0#64)
    (hx23 : rb1.x23 = bufPtr) (hx24 : rb1.x24 = BitVec.ofNat 64 bufBytes.length)
    (hx27 : rb1.x27 = 1#64) (hsp1 : rb1.sp = rb.sp - 112#64)
    (hcode : ctx ⊢ CodeAtomLoaded flushBufAtom pl)
    (hven_write : pl.veneerAt flushBufAtom.id 0x64 = none)
    (hven_memmove : pl.veneerAt flushBufAtom.id 0xfc = none)
    (hwrite :
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove :
      AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hcs1 :
      CalleeSavedPreserved
        { rb with
            x19 := bwPtr, x20 := 0#64, x21 := rb1.x21,
            x22 := rb1.x22, x23 := bufPtr, x24 := BitVec.ofNat 64 bufBytes.length,
            x25 := rb1.x25, x26 := rb1.x26, x27 := 1#64,
            x28 := rb1.x28, x29 := rb1.x29, sp := rb.sp - 112#64 }
        rb1) :
    Reaches onExit (pl.atomAddr flushBufAtom.id + BitVec.ofNat 64 80)
      (ctx ∗ regsOwn rb1 ∗
        StackBelow (rb.sp - 112#64) 32 ∗
        flushBufStackSaved rb ∗
        bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
        bufWriterStdoutBuf cap bufPtr bufBytes ∗
        stdoutStream outBytes)
      (fun pc' =>
        ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
            ⌜rb'.x0 = 0#64⌝ ∗
            bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
            ptsToUninit bufPtr cap.toNat ∗
            stdoutStream (outBytes ++ bufBytes)) := by
  conv => arg 3; dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
  have hrb1 : rb1 = { rb1 with
      x19 := bwPtr, x20 := 0#64, x23 := bufPtr,
      x24 := BitVec.ofNat 64 bufBytes.length, x27 := 1#64, sp := rb.sp - 112#64 } := by
    cases rb1; dsimp at hx19 hx20 hx23 hx24 hx27 hsp1
    subst hx19 hx20 hx23 hx24 hx27 hsp1; rfl
  conv => arg 3; rw [hrb1]
  have hsp112 : (rb.sp - 112#64).toNat % 16 = 0 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 112 ≤ rb.sp.toNat; exact hsp_bound)]
    change (rb.sp.toNat - 112) % 16 = 0
    omega
  have hlen_err : bufBytes.length < syscallErrThreshold.toNat :=
    Nat.lt_of_le_of_lt hlen_le_cap hcap_err
  have hthr : syscallErrThreshold.toNat = 0xfffffffffffff001 := by decide
  have hlen_u64 : bufBytes.length < 2 ^ 64 := by
    have : (0xfffffffffffff001 : Nat) < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  have hlen_lt_thr : BitVec.ofNat 64 bufBytes.length < syscallErrThreshold := by
    rw [BitVec.lt_def, hlen_toNat]
    exact hlen_err
  have hvac : bufBytes = [] → bufPtr.toNat ≤ USER_VA_LIMIT := by
    intro h; rw [h] at hpos; cases hpos
  have hmin_eq : min bufBytes.length MAX_RW_COUNT = bufBytes.length :=
    Nat.min_eq_left (Nat.le_trans hlen_le_cap hcap_max)
  sym_steps
  sym_call hwrite
  simp only [hmin_eq, List.take_length]
  have hcs_w := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = BitVec.ofNat 64 bufBytes.length) (by sep_frame)
  intro hret_w
  sym_steps
  sym_branch hcmn
  · exfalso
    rw [hret_w] at hcmn
    have hnot : (BitVec.ofNat 64 bufBytes.length + 1#64 == 0#64) = false := by
      apply beq_false_of_ne
      intro heq
      have hv := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, hlen_toNat] at hv
      have hlt64 : bufBytes.length + 1 < 2 ^ 64 := by
        have : (0xfffffffffffff001 : Nat) + 1 < 2 ^ 64 := by decide
        omega
      change (bufBytes.length + 1) % 2 ^ 64 = 0 at hv
      rw [Nat.mod_eq_of_lt hlt64] at hv
      omega
    rw [hnot] at hcmn
    cases hcmn
  · sym_steps
    sym_branch hcbz0
    · exfalso
      rw [hret_w] at hcbz0
      have hv := congrArg BitVec.toNat (eq_of_beq hcbz0)
      rw [hlen_toNat] at hv
      change bufBytes.length = 0 at hv
      omega
    · sym_steps
      sym_branch hls
      · sym_branch hlo
        · exfalso
          rw [hret_w] at hlo
          simp at hlo
        · sym_steps
          simp only [hret_w, BitVec.sub_self]
          have hdst_end_bound : bufPtr.toNat + (0#64).toNat ≤ 2 ^ 64 := Nat.le_of_lt bufPtr.isLt
          have hsrc_end_bound :
              (bufPtr + BitVec.ofNat 64 bufBytes.length).toNat + (0#64).toNat ≤ 2 ^ 64 :=
            Nat.le_of_lt (bufPtr + BitVec.ofNat 64 bufBytes.length).isLt
          have hemp_mm : stdoutStream (outBytes ++ bufBytes) =
              (ptsTo bufPtr .full [] ∗ ptsTo (bufPtr + BitVec.ofNat 64 bufBytes.length) .full [] ∗
                stdoutStream (outBytes ++ bufBytes)) := by simp only [ptsTo_nil, emp_sepConj]
          rw [hemp_mm]
          dsimp only [memmoveSpec] at hmemmove
          sym_call hmemmove
          simp only [ptsTo_nil, emp_sepConj]
          have hcs_m := hcs
          sym_steps 3
          refine Reaches.mono_pre ?hpre_ep (buf_writer_flush_buf_epilogue
            (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
              bufWriterStdoutBuf cap bufPtr bufBytes ∗ stdoutStream (outBytes ++ bufBytes))
            (bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
              ptsToUninit bufPtr cap.toNat ∗ stdoutStream (outBytes ++ bufBytes))
            (bupd_frame_mid (bufWriterStdoutBuf_to_uninit hlen_le_cap))
            rb ?rb_ep hsp hsp_bound ?hx28_ep ?hsp_ep hcode ?hcs_ep)
          case hpre_ep =>
            dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
            sep_cancel; exact sepConj_elim_right _ _
          case hx28_ep => rfl
          case hsp_ep => rfl
          case hcs_ep =>
            exact {
              d8_eq := hcs_m.d8_eq.trans (hcs_w.d8_eq.trans hcs1.d8_eq)
              d9_eq := hcs_m.d9_eq.trans (hcs_w.d9_eq.trans hcs1.d9_eq)
              d10_eq := hcs_m.d10_eq.trans (hcs_w.d10_eq.trans hcs1.d10_eq)
              d11_eq := hcs_m.d11_eq.trans (hcs_w.d11_eq.trans hcs1.d11_eq)
              d12_eq := hcs_m.d12_eq.trans (hcs_w.d12_eq.trans hcs1.d12_eq)
              d13_eq := hcs_m.d13_eq.trans (hcs_w.d13_eq.trans hcs1.d13_eq)
              d14_eq := hcs_m.d14_eq.trans (hcs_w.d14_eq.trans hcs1.d14_eq)
              d15_eq := hcs_m.d15_eq.trans (hcs_w.d15_eq.trans hcs1.d15_eq) }
      · exfalso; rw [hret_w] at hls; simp at hls

set_option maxHeartbeats 400000 in
private theorem buf_writer_flush_buf_of_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded flushBufAtom pl)
    (hbody : ∀ (rb rb1 : MachineRegs),
      rb.sp.toNat % 16 = 0 →
      112 ≤ rb.sp.toNat →
      (bwPtr + 0x8#64).toNat % 8 = 0 →
      (bwPtr + 0x10#64).toNat % 8 = 0 →
      bufBytes.length ≤ cap.toNat →
      cap.toNat < syscallErrThreshold.toNat →
      0 < bufBytes.length →
      rb1.x19 = bwPtr →
      rb1.x20 = 0#64 →
      rb1.x23 = bufPtr →
      rb1.x24 = BitVec.ofNat 64 bufBytes.length →
      rb1.x27 = 1#64 →
      rb1.sp = rb.sp - 112#64 →
      CalleeSavedPreserved
        { rb with
            x19 := bwPtr, x20 := 0#64, x21 := rb1.x21,
            x22 := rb1.x22, x23 := bufPtr, x24 := BitVec.ofNat 64 bufBytes.length,
            x25 := rb1.x25, x26 := rb1.x26, x27 := 1#64,
            x28 := rb1.x28, x29 := rb1.x29, sp := rb.sp - 112#64 }
        rb1 →
      Reaches onExit (pl.atomAddr flushBufAtom.id + BitVec.ofNat 64 80)
        (ctx ∗ regsOwn rb1 ∗
          StackBelow (rb.sp - 112#64) 32 ∗
          flushBufStackSaved rb ∗
          bufWriterStdoutFields bwPtr cap bufPtr bufBytes.length ∗
          bufWriterStdoutBuf cap bufPtr bufBytes ∗
          stdoutStream outBytes)
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp 144 ∗
              ⌜rb'.x0 = 0#64⌝ ∗
              bufWriterStdoutFields bwPtr cap bufPtr 0 ∗
              ptsToUninit bufPtr cap.toNat ∗
              stdoutStream (outBytes ++ bufBytes))) :
    AbiCallOk onExit (pl.atomAddr flushBufAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [bufWriterFlushBufSpec]
  conv => arg 3; dsimp only [bufWriterStdoutFields, bufWriterStdoutBuf]
  refine reaches_pure_4th fun ⟨hx0, hbw_align, hbw_bound, hlen_le_cap, _hbuf_bound, hcap_err⟩ => ?_
  subst hx0
  obtain ⟨hbw8_align, hbw16_align⟩ := bw_field_align hbw_align hbw_bound
  have hlen_err : bufBytes.length < syscallErrThreshold.toNat :=
    Nat.lt_of_le_of_lt hlen_le_cap hcap_err
  have hlen_u64 : bufBytes.length < 2 ^ 64 := by
    have : syscallErrThreshold.toNat < 2 ^ 64 := by decide
    omega
  have hlen_toNat : (BitVec.ofNat 64 bufBytes.length).toNat = bufBytes.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen_u64]
  sym_stack_alloc 112
  sym_steps
  simp only [stp_off_48, stp_off_64, stp_off_80, stp_off_96]
  sym_branch hcbz_len
  · have hnil : bufBytes = [] := by
      have hz := congrArg BitVec.toNat (eq_of_beq hcbz_len)
      rw [hlen_toNat] at hz
      exact List.eq_nil_of_length_eq_zero (by simpa using hz)
    subst hnil
    simp only [List.length_nil, BitVec.add_zero, Nat.sub_zero,
      ptsTo_nil, emp_sepConj, List.append_nil]
    sym_steps 2
    refine Reaches.mono_pre ?hpre0 (buf_writer_flush_buf_epilogue
      (bufWriterStdoutFields rb.x0 cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗ stdoutStream outBytes)
      (bufWriterStdoutFields rb.x0 cap bufPtr 0 ∗ ptsToUninit bufPtr cap.toNat ∗ stdoutStream outBytes)
      (bupd_intro _) rb ?rb0 hsp hsp_bound ?hx28_0 ?hsp_0 hcode ?hcs_0)
    case hpre0 =>
      dsimp only [flushBufStackSaved, bufWriterStdoutFields]
      sep_cancel; exact sepConj_elim_right _ _
    case hx28_0 => rfl
    case hsp_0 => rfl
    case hcs_0 => exact {}
  · have hpos : 0 < bufBytes.length := by
      cases hlen0 : bufBytes.length with
      | zero => rw [hlen0] at hcbz_len; simp at hcbz_len
      | succ _ => omega
    sym_steps 7
    refine Reaches.mono_pre ?hpre1
      (hbody rb ?rb1 hsp hsp_bound hbw8_align hbw16_align hlen_le_cap hcap_err hpos
        ?hx19_1 ?hx20_1 ?hx23_1 ?hx24_1 ?hx27_1 ?hsp_1 ?hcs_1)
    case hpre1 =>
      dsimp only [flushBufStackSaved, bufWriterStdoutFields, bufWriterStdoutBuf]
      sep_cancel; exact sepConj_elim_right _ _
    case hx19_1 => rfl
    case hx20_1 => rfl
    case hx23_1 => rfl
    case hx24_1 => rfl
    case hx27_1 => rfl
    case hsp_1 => rfl
    case hcs_1 => exact {}

theorem buf_writer_flush_buf_gen_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : ∀ (s out : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full s out))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] [])) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  refine buf_writer_flush_buf_of_body bwPtr cap bufPtr bufBytes outBytes hcode ?_
  intro rb rb1 hsp hsp_bound hbw8_align hbw16_align hlen_le_cap hcap_err hpos
    hx19 hx20 hx23 hx24 hx27 hsp1 hcs1
  have hout0 : outBytes ++ ([] : List (BitVec 8)) = outBytes := List.append_nil _
  conv => arg 3; rw [← hout0]
  exact buf_writer_flush_buf_gen_body bwPtr cap bufPtr bufBytes outBytes rb
    hsp hsp_bound hbw8_align hbw16_align hlen_le_cap hcap_err
    hcode hven_write hven_memmove hwrite hmemmove
    bufBytes.length [] bufBytes rb1 rfl hpos (Nat.le_refl _)
    hx19 hx20 hx23 hx24 hx27 hsp1
    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
      x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
      d8_eq := hcs1.d8_eq, d9_eq := hcs1.d9_eq, d10_eq := hcs1.d10_eq, d11_eq := hcs1.d11_eq,
      d12_eq := hcs1.d12_eq, d13_eq := hcs1.d13_eq, d14_eq := hcs1.d14_eq, d15_eq := hcs1.d15_eq }

theorem buf_writer_flush_buf_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hcap_max : cap.toNat ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  refine buf_writer_flush_buf_of_body bwPtr cap bufPtr bufBytes outBytes hcode ?_
  intro rb rb1 hsp hsp_bound hbw8_align hbw16_align hlen_le_cap hcap_err hpos
    hx19 hx20 hx23 hx24 hx27 hsp1 hcs1
  exact buf_writer_flush_buf_body bwPtr cap bufPtr bufBytes outBytes rb rb1
    hsp hsp_bound hbw8_align hbw16_align hlen_le_cap hcap_err hcap_max hpos
    hx19 hx20 hx23 hx24 hx27 hsp1 hcode hven_write hven_memmove hwrite hmemmove hcs1

@[fn_spec "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"]
theorem buf_writer_flush_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (bwPtr cap bufPtr : BitVec 64) (bufBytes outBytes : List (BitVec 8))
    (hsym : pl.symAddr
      "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_" =
      pl.atomAddr
        rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom pl)
    (hven_write : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0x64 = none)
    (hven_memmove : pl.veneerAt
      rNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBaAtom.id
      0xfc = none)
    (hwrite : AbiCallOk onExit (pl.symAddr "write") ctx (muslStdoutWriteSpec .full bufBytes outBytes))
    (hmemmove : AbiCallOk onExit (pl.symAddr "memmove") ctx (memmoveSpec .full [] []))
    (hcap_max : cap.toNat ≤ MAX_RW_COUNT := by decide) :
    AbiCallOk onExit
      (pl.symAddr
        "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_")
      ctx (bufWriterFlushBufSpec bwPtr cap bufPtr bufBytes outBytes) := by
  rw [hsym]
  exact buf_writer_flush_buf_atom_ok bwPtr cap bufPtr bufBytes outBytes
    hcode hven_write hven_memmove hwrite hmemmove hcap_max

end VerifiedLibraries.RustStd

end
