/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.ReadWrite
import ProofLib.VDec.V2
import VerifiedLibraries.FrcCli.Generated.WriteAllDecomp

/-!
# `frc_write_all` Proof (`VerifiedLibraries.FrcCli.Proofs.WriteAll`)

Verifies `frc_write_allAtom` (`0x5c` bytes, `stackNeed = 48 + stdio.writeStackNeed`) writing
`bs` (`bs.length < 2 ^ 63`) to `STDOUT_FILENO` (`fd = 1`) via `FrcStdioIface`:
- When `bs = []`, `cbz x19, +0x44` exits immediately without dereferencing `buf` (`rb.x0` may even
  be `0#64`), returning `0#64` and leaving `stdoutStream outBytes` unchanged (`outBytes ++ []`).
- When `bs ≠ []`, `bl write(1, buf, len)` writes `n = min rem.length MAX_RW_COUNT` bytes per
  iteration (`1 ≤ n ≤ rem.length < 2 ^ 63`), advancing `buf += n` and `len -= n` via `b.gt +0x18`
  until `rem = []` (`cbz x19, +0x44`), returning `0#64` with `stdoutStream (outBytes ++ bs)`.
-/

public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Conditional read-buffer ownership for `frc_write_all`: `emp` when `bs = []` (allowing
    `buf = 0#64`), and `ptsTo ptr dq bs` when `bs ≠ []`. -/
@[expose] def frcWriteBuf (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  List.casesOn bs emp (fun b bs' => ptsTo ptr dq (b :: bs'))

/-- AAPCS64 contract for `frc_write_all(buf, len)` (`stackNeed = 48 + sWrite`). -/
@[expose] def frcWriteAllSpec (dq : Dfrac) (bs outBytes : List (BitVec 8)) (sWrite : Nat) : AbiSpec where
  stackNeed := 48 + sWrite
  pre := fun rb =>
    ⌜rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length < 2 ^ 63 ∧
      (bs ≠ [] → rb.x0.toNat + bs.length ≤ 2 ^ 64)⌝ ∗
    stdoutStream outBytes ∗
    frcWriteBuf rb.x0 dq bs
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    stdoutStream (outBytes ++ bs) ∗
    frcWriteBuf rb.x0 dq bs

#derive_abi_frames frcWriteAllSpec

open AtomSep.ABI.V2
open AtomSep.IPM
open VDec.V2
open VerifiedLibraries.FrcCli.Generated.WriteAllDecomp

private abbrev frcWriteAllCallSpec (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (sWrite : Nat) : CallSpec :=
  .fn2 (stackNeed := 48 + sWrite)
    (pre := fun x0 x1 =>
      ⌜x1 = BitVec.ofNat 64 bs.length ∧
        bs.length < 2 ^ 63 ∧
        (bs ≠ [] → x0.toNat + bs.length ≤ 2 ^ 64)⌝ ∗
      stdoutStream outBytes ∗
      frcWriteBuf x0 dq bs)
    (post := fun x0 _x1 r0 =>
      ⌜r0 = 0#64⌝ ∗
      stdoutStream (outBytes ++ bs) ∗
      frcWriteBuf x0 dq bs)

private abbrev frcStdoutWriteCallSpec (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (stackNeed : Nat) : CallSpec :=
  .fn3 (stackNeed := stackNeed)
    (pre := fun x0 x1 x2 =>
      ⌜x0.truncate 32 = 1#32 ∧ x2.toNat = bs.length ∧
        x2 < VerifiedLibraries.MuslRust.syscallErrThreshold ∧
        (bs = [] → x1.toNat ≤ USER_VA_LIMIT)⌝ ∗
      ptsTo x1 dq bs ∗
      stdoutStream outBytes)
    (post := fun _x0 x1 _x2 r0 =>
      let n := min bs.length MAX_RW_COUNT
      ⌜r0 = BitVec.ofNat 64 n⌝ ∗
      ptsTo x1 dq bs ∗
      stdoutStream (outBytes ++ bs.take n))

private theorem stdio_write_fnSpecAt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) (dq : Dfrac) (bs outBytes : List (BitVec 8)) :
    stdio.Ctx ⊢ FnSpecAt onExit (pl.symAddr "write")
      (frcStdoutWriteCallSpec dq bs outBytes stdio.writeStackNeed) :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun _ => Entails.rfl)
    (fun _ _ _ => Entails.rfl)
    (stdio.write_ok dq bs outBytes)

private theorem frcWriteAll_veneers {pl : LinkPlacement}
    (hven : pl.veneerAt frc_write_allAtom.id 0x2c = none) :
    emp ⊢ AtomVeneersLoaded frc_write_allAtom pl :=
  atomVeneersLoaded_of_relocs fun r hr _ => by
    rw [frcWriteAll_relocs_eq] at hr
    rcases List.mem_singleton.mp hr with rfl
    exact hven

private theorem frcWriteAll_checkFnCallSpec (sWrite : Nat) :
    checkFnCallSpec frcWriteAllMachCFG frcWriteAllHints frcWriteAllIR
      (.c 2 1 (48 + sWrite) .sysv) = true := by
  dsimp only [checkFnCallSpec, CallSig.c]
  have hfs : frcWriteAllHints.layout.frameSize = 48 := rfl
  rw [VDec.Lift.FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_le
      frcWriteAllHints.layout (by decide) (Nat.zero_le _),
    hfs, decide_eq_true (Nat.le_add_right 48 sWrite)]
  decide

private theorem frcWriteBuf_eq_ptsTo (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    frcWriteBuf ptr dq bs = ptsTo ptr dq bs := by
  cases bs with
  | nil => exact (ptsTo_nil ptr dq).symm
  | cons _ _ => rfl

private theorem slt_zero_ofNat_pos {n : Nat} (hpos : 0 < n) (hn63 : n < 2 ^ 63) :
    BitVec.slt 0#64 (BitVec.ofNat 64 n) = true := by
  rw [BitVec.slt_eq_decide, decide_eq_true_eq, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
  split <;> omega

/-- `frc_write_allAtom` satisfies `frcWriteAllSpec` (`stackNeed = 48 + stdio.writeStackNeed`). -/
theorem frc_write_all_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (stdio : FrcStdioIface onExit pl) (dq : Dfrac) (bs outBytes : List (BitVec 8))
    (hven : pl.veneerAt frc_write_allAtom.id 0x2c = none) :
    AbiCallOk onExit (pl.atomAddr frc_write_allAtom.id)
      (CodeAtomLoaded frc_write_allAtom pl ∗ stdio.Ctx)
      (frcWriteAllSpec dq bs outBytes stdio.writeStackNeed) := by
  refine liftFn_abiCallOk_decompiled frc_write_allAtom frcWriteAllMachCFG frcWriteAllHints
    frcWriteAllIR (frcWriteAllCallSpec dq bs outBytes stdio.writeStackNeed)
    (sepConj_elim_left _ _)
    (Entails.trans (affine_elim _) (frcWriteAll_veneers hven))
    frcWriteAll_decompiled ?_
    (hchkSpec := by
      dsimp only [frcWriteAllCallSpec, CallSpec.fn2]
      exact frcWriteAll_checkFnCallSpec stdio.writeStackNeed)
  v2_start
  iDestruct H1 as %hpre
  rcases hpre with ⟨hx1, hlt, _hbnd⟩
  subst a1
  wp_steps
  wp_jump
  let Inv : Nat → VDec.IR.BlockId → List VDec.IR.Val → SepProp := fun m bid vs =>
    stdio.Ctx ∗
    ∃ₛ acc rem : List (BitVec 8),
      ⌜bid = 1 ∧ rem.length = m ∧ acc ++ rem = bs ∧
        vs = [.i64 (BitVec.ofNat 64 rem.length), .i64 (a0 + BitVec.ofNat 64 acc.length)]⌝ ∗
      stdoutStream (outBytes ++ acc) ∗
      ptsTo a0 dq bs
  wp_nat_loop Inv with bs.length
  · intro m bid vs ih
    dsimp only [Inv]
    iStart as [#hStdio ⟨acc, rem, [%hinv hOut hBuf]⟩]
    rcases hinv with ⟨rfl, rfl, hsplit, rfl⟩
    cases rem with
    | nil =>
      have hacc : acc = bs := by simpa using hsplit
      subst hacc
      wp_steps
      wp_branch hbr
      · wp_steps
        wp_jump
        wp_steps
        rw [frcWriteBuf_eq_ptsTo]
        wp_ret
      · simp at hbr
    | cons b bs' =>
      have hlen_split : acc.length + (b :: bs').length = bs.length := by
        rw [← List.length_append, hsplit]
      have hpos : 0 < (b :: bs').length := Nat.succ_pos _
      have hlt' : (b :: bs').length < 2 ^ 63 := by omega
      wp_steps
      wp_branch hbr
      · have hzero := beq_iff_eq.mp hbr
        bv_omega
      · wp_steps
        iFocusRo hBuf at acc.length, (b :: bs').length as [hRem hBack]
        have hslice : (bs.drop acc.length).take (b :: bs').length = b :: bs' := by
          rw [← hsplit, List.drop_left, List.take_length]
        rw [hslice]
        iDestruct (stdio_write_fnSpecAt stdio dq (b :: bs') (outBytes ++ acc)) as #hWrite
        have hfs : frcWriteAllHints.layout.frameSize = 48 := rfl
        simp only [frcWriteAllMachCFG]
        wp_call (frcStdoutWriteCallSpec dq (b :: bs') (outBytes ++ acc) stdio.writeStackNeed)
        iSplitL []
        · iPureIntro
          have hthr : VerifiedLibraries.MuslRust.syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
          refine ⟨by decide, by bv_omega, by bv_omega, fun h => absurd h (List.cons_ne_nil _ _)⟩
        iIntros r0 [%hx0_w hRem' hOut']
        iApplyWand hBack hRem' as hBuf
        rw [hx0_w]
        let n := min (b :: bs').length MAX_RW_COUNT
        let chunk := (b :: bs').take n
        let rem' := (b :: bs').drop n
        have hmax : 0 < MAX_RW_COUNT := by decide
        have hn_pos : 0 < n := Nat.lt_min.mpr ⟨hpos, hmax⟩
        have hn_le : n ≤ (b :: bs').length := Nat.min_le_left _ _
        have hchunk_len : chunk.length = n := List.length_take_of_le hn_le
        have hrem'_len : rem'.length = (b :: bs').length - n := List.length_drop
        have hrem'_lt : rem'.length < (b :: bs').length := by omega
        have hsplit_next : (acc ++ chunk) ++ rem' = bs := by
          dsimp only [chunk, rem']
          rw [List.append_assoc, List.take_append_drop]
          exact hsplit
        wp_steps
        wp_branch hgt
        · iApply (ih rem'.length hrem'_lt 1 _)
          dsimp only [Inv]
          iFrame
          iExists (acc ++ chunk), rem'
          have hrem_eq : BitVec.ofNat 64 (b :: bs').length - BitVec.ofNat 64 n =
              BitVec.ofNat 64 rem'.length := by
            rw [hrem'_len]; bv_omega
          have hlen_eq : (acc ++ chunk).length = acc.length + n := by
            rw [List.length_append, hchunk_len]
          rw [hrem_eq, hlen_eq, ← List.append_assoc outBytes acc chunk]
          iFrame!
        · have hslt : BitVec.slt 0#64 (BitVec.ofNat 64 n) = true :=
            slt_zero_ofNat_pos hn_pos (by omega)
          simp only [AtomSep.conditionHolds_GT_subPState] at hgt
          exact absurd (hslt.symm.trans hgt) (by decide)
  · dsimp only [Inv]
    iFrame
    iExists [], bs
    rw [frcWriteBuf_eq_ptsTo, List.append_nil]
    iFrame!

end VerifiedLibraries.FrcCli

end
