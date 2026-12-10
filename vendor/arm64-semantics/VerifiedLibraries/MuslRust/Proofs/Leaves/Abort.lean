/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# MuslRust `__block_app_sigs`, `__block_all_sigs`, `__restore_sigs`, `raise`, & `abort` (`Abort`)

Verifies the single-threaded musl signal-masking and `SIGABRT` termination chain (`D1.A`):
- `block_app_sigsAtom` (`@[fn_spec "__block_app_sigs"]`, `32` bytes),
- `block_all_sigsAtom` (`@[fn_spec "__block_all_sigs"]`, `32` bytes),
- `restore_sigsAtom` (`@[fn_spec "__restore_sigs"]`, `28` bytes: normal return + `.Signaled 6#7` delivery),
- `raiseAtom` (`@[fn_spec "raise"]`, `80` bytes, `stackNeed := 192`), and
- `abortAtom` (`@[fn_spec "abort"]`, `124` bytes, `stackNeed := 256`),
plus additive `MuslRustAbortPlacement` and `MuslRustAbortCtx` bundles so existing `MuslRustLeavesCtx`
callers remain untouched unless they invoke `raise` or `abort`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

attribute [local simp]
  blockAppSigsUninitSpec_frameX16 blockAppSigsUninitSpec_frameX30
  syscallRetOkSpec_frameX16 syscallRetOkSpec_frameX30
  restoreSigsDeliverSigabrtSpec_frameX16 restoreSigsDeliverSigabrtSpec_frameX30
  raiseSigabrtSpec_frameX16 raiseSigabrtSpec_frameX30

/-! ## 1. Pure Bitmask & Stack Helpers -/

private theorem app_mask_bytes_len : app_maskAtom.bytes.length = app_maskAtom.size := rfl
private theorem all_mask_bytes_len : all_maskAtom.bytes.length = all_maskAtom.size := rfl

private theorem eval_block_app_mask (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 0#32 mask ((app_maskAtom.bytes.drop 0).take 8) =
      (mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem eval_block_all_mask (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 0#32 mask ((all_maskAtom.bytes.drop 0).take 8) =
      (mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem eval_restore_mask (setBs : List (BitVec 8)) (mask : BitVec 64) :
    evalRtSigprocmaskUpdate 2#32 mask setBs =
      word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK := rfl

private theorem sigabrt_deliver_of_unblocked {oldMask mask : BitVec 64}
    (hunblk : (oldMask &&& SIGABRT_BIT) = 0#64) :
    (SIGABRT_BIT &&& ~~~evalRtSigprocmaskUpdate 2#32 mask (leBytes64 oldMask)) = SIGABRT_BIT := by
  rw [eval_restore_mask, word64OfBytesLE_leBytes64]
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases hi5 : i = 5
  · subst hi5
    have h5 : (oldMask &&& SIGABRT_BIT)[5] = (0#64 : BitVec 64)[5] := congrArg (·[5]) hunblk
    simp [SIGABRT_BIT, SIGABRT_MASK, SIG_UNBLOCKABLE_MASK] at h5 ⊢
    exact h5
  · have hs : SIGABRT_BIT[i] = false := by
      clear hunblk
      revert i hi hi5
      decide
    simp [hs]

private theorem app_mask_blocks_sigabrt (mask : BitVec 64) :
    (((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) &&& SIGABRT_BIT) ≠ 0#64 := by
  intro h0
  have h5 : (((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) &&& SIGABRT_BIT)[5] =
      (0#64 : BitVec 64)[5] :=
    congrArg (·[5]) h0
  have hm5 : muslAppMaskRaw[5] = true := by decide
  have hu5 : SIG_UNBLOCKABLE_MASK[5] = false := by decide
  have hs5 : SIGABRT_BIT[5] = true := by decide
  simp [hm5, hu5, hs5] at h5

private theorem raise_sp32_ne_zero {sp : BitVec 64} (hcap : 192 ≤ sp.toNat) :
    (sp - 160#64) + 32#64 ≠ 0#64 := by
  have hlt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 160#64).toNat = sp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 160 ≤ sp.toNat; omega))]
    rfl
  have hadd : ((sp - 160#64) + 32#64).toNat = sp.toNat - 128 := by
    rw [BitVec.toNat_add, hsub]
    change (sp.toNat - 160 + 32) % 2 ^ 64 = sp.toNat - 128
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  intro hz
  rw [hz] at hadd
  change 0 = sp.toNat - 128 at hadd
  omega

private theorem split_raise_frame (sp' : BitVec 64) :
    ptsToUninit (sp' + 32#64) 128 =
      (ptsToUninit (sp' + 32#64) 8 ∗ ptsToUninit (sp' + 40#64) 120) := by
  rw [show (128 : Nat) = 8 + 120 from rfl, ptsToUninit_add (by decide), BitVec.add_assoc]
  rfl

private theorem reorder_after_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C Regs Tail Sigs Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : Tail ⊢ Sigs ∗ Rest)
    (hk : Reaches onExit pc (C ∗ Regs ∗ Sigs ∗ Rest) post) :
    Reaches onExit pc (C ∗ Regs ∗ Tail) post :=
  Reaches.mono_pre (sepConj_mono_right C (sepConj_mono_right Regs h)) hk

set_option maxRecDepth 2048 in
private theorem with_block_app_svc {onExit : ProcessOutcome → Prop} {ctx Q : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded block_app_sigsAtom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr block_app_sigsAtom.id + 24#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr block_app_sigsAtom.id + 24#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr block_app_sigsAtom.id + 24#64) (ctx ∗ Q) post) :
    Reaches onExit (pl.atomAddr block_app_sigsAtom.id + 24#64) (ctx ∗ Q) post := by
  have hlen : block_app_sigsAtom.bytes.length = 32 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := block_app_sigsAtom) (pl := pl)
    (off := 24) (by decide) (by omega) (by decide) (by decide)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr block_app_sigsAtom.id + 24#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE block_app_sigsAtom.bytes 24 = svc0InstrWord := by decide
  have hcode : ctx ⊢ codeAt (pl.atomAddr block_app_sigsAtom.id + 24#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

set_option maxRecDepth 2048 in
private theorem with_block_all_svc {onExit : ProcessOutcome → Prop} {ctx Q : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded block_all_sigsAtom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr block_all_sigsAtom.id + 24#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr block_all_sigsAtom.id + 24#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr block_all_sigsAtom.id + 24#64) (ctx ∗ Q) post) :
    Reaches onExit (pl.atomAddr block_all_sigsAtom.id + 24#64) (ctx ∗ Q) post := by
  have hlen : block_all_sigsAtom.bytes.length = 32 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := block_all_sigsAtom) (pl := pl)
    (off := 24) (by decide) (by omega) (by decide) (by decide)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr block_all_sigsAtom.id + 24#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE block_all_sigsAtom.bytes 24 = svc0InstrWord := by decide
  have hcode : ctx ⊢ codeAt (pl.atomAddr block_all_sigsAtom.id + 24#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

set_option maxRecDepth 2048 in
private theorem with_restore_svc {onExit : ProcessOutcome → Prop} {ctx Q : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr restore_sigsAtom.id + 20#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr restore_sigsAtom.id + 20#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr restore_sigsAtom.id + 20#64) (ctx ∗ Q) post) :
    Reaches onExit (pl.atomAddr restore_sigsAtom.id + 20#64) (ctx ∗ Q) post := by
  have hlen : restore_sigsAtom.bytes.length = 28 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := restore_sigsAtom) (pl := pl)
    (off := 20) (by decide) (by omega) (by decide) (by decide)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr restore_sigsAtom.id + 20#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE restore_sigsAtom.bytes 20 = svc0InstrWord := by decide
  have hcode : ctx ⊢ codeAt (pl.atomAddr restore_sigsAtom.id + 20#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

set_option maxRecDepth 2048 in
private theorem with_raise_svc {onExit : ProcessOutcome → Prop} {ctx Q : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded raiseAtom pl)
    (hk :
      (ctx ⊢ codeAt (pl.atomAddr raiseAtom.id + 44#64) (leBytes32 svc0InstrWord)) →
      (pl.atomAddr raiseAtom.id + 44#64).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr raiseAtom.id + 44#64) (ctx ∗ Q) post) :
    Reaches onExit (pl.atomAddr raiseAtom.id + 44#64) (ctx ∗ Q) post := by
  have hlen : raiseAtom.bytes.length = 80 := by decide
  have hw0 := codeAtomLoaded_word_noReloc (atom := raiseAtom) (pl := pl)
    (off := 44) (by decide) (by omega) (by decide) (by decide)
  have hpure : (ctx ∗ Q) ⊢ ⌜(pl.atomAddr raiseAtom.id + 44#64).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans hctx (Entails.trans hw0 (sepConj_elim_left _ _)))
  have hw : word32OfBytesLE raiseAtom.bytes 44 = svc0InstrWord := by decide
  have hcode : ctx ⊢ codeAt (pl.atomAddr raiseAtom.id + 44#64) (leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hctx (Entails.trans hw0 (sepConj_elim_right _ _))
  exact Reaches.assert_pure hpure (hk hcode)

/-! ## 2. `__block_app_sigs` & `__block_all_sigs` (`block_app_sigsAtom`, `block_all_sigsAtom`) -/

def blockAppSigsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded block_app_sigsAtom pl ∗ RODataAtomLoaded app_maskAtom pl

instance instSepPersistentBlockAppSigsCodeCtx (pl : LinkPlacement) :
    SepPersistent (blockAppSigsCodeCtx pl) := by
  unfold blockAppSigsCodeCtx; infer_instance

theorem block_app_sigs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mask pend : BitVec 64)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64) :
    AbiCallOk onExit (pl.atomAddr block_app_sigsAtom.id)
      (blockAppSigsCodeCtx pl) (blockAppSigsUninitSpec mask pend) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [blockAppSigsUninitSpec]
  have hro : RODataAtomLoaded app_maskAtom pl ⊢
      ptsTo (pl.atomAddr app_maskAtomId + 0#64) .discarded ((app_maskAtom.bytes.drop 0).take 8) :=
    roDataAtomLoaded_extract_slice (atom := app_maskAtom) (pl := pl)
      (off := 0) (len := 8) (by decide) rfl app_mask_bytes_len
  rw [BitVec.add_zero] at hro
  have hctx_ro : blockAppSigsCodeCtx pl ⊢
      blockAppSigsCodeCtx pl ∗
        ptsTo (pl.atomAddr app_maskAtom.id) .discarded ((app_maskAtom.bytes.drop 0).take 8) := by
    have hdup : blockAppSigsCodeCtx pl ⊢ blockAppSigsCodeCtx pl ∗ blockAppSigsCodeCtx pl := by
      sep_cancel
    exact Entails.trans hdup (sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) hro))
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ (pend &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
      (blockAppSigsCodeCtx pl ∗
        ptsTo (pl.atomAddr app_maskAtom.id) .discarded ((app_maskAtom.bytes.drop 0).take 8) ∗
        regsOwn rb ∗ StackBelow rb.sp 0 ∗
        sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsToUninit rb.x0 8))
  · refine Entails.trans (sepConj_mono_left _ hctx_ro) ?_; sep_perm
  apply Reaches.pure_left
  rintro ⟨hold_ne, hnodeliv⟩
  have hctx_code : blockAppSigsCodeCtx pl ⊢ CodeAtomLoaded block_app_sigsAtom pl :=
    sepConj_elim_left _ _
  sym_steps 6
  have hpage : Add.add (Obj.pageOf (pl.atomAddr app_maskAtomId))
      (Obj.lo12Of (pl.atomAddr app_maskAtomId)) = pl.atomAddr app_maskAtom.id :=
    pageOf_add_lo12Of (pl.atomAddr app_maskAtomId)
  rw [hpage]
  norm_regs
  refine with_block_app_svc hctx_code fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    blockAppSigsCodeCtx pl ∗
      regsOwn { rb with x0 := 0#64, x1 := pl.atomAddr app_maskAtom.id, x2 := rb.x0,
                        x3 := 8#64, x8 := 135#64 } ∗
      sigMaskOwn mask ∗ sigPendingOwn pend ∗
      ptsTo (pl.atomAddr app_maskAtom.id) .discarded ((app_maskAtom.bytes.drop 0).take 8) ∗
      ptsToUninit rb.x0 8 ∗ StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_rt_sigprocmask_set_mask_old_in_ctx hcode halign rfl
    (Or.inl rfl) (by dsimp only; exact happ_ne0) rfl (by dsimp only; exact hold_ne) rfl
    (by dsimp only; rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_app_mask]; exact hnodeliv) ?_
  dsimp only
  rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_app_mask,
      show pl.atomAddr block_app_sigsAtom.id + 24#64 + 4#64 =
        pl.atomAddr block_app_sigsAtom.id + 28#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps 1
  sym_ret

@[fn_spec "__block_app_sigs"]
theorem block_app_sigs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mask pend : BitVec 64)
    (hsym : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide) :
    AbiCallOk onExit (pl.symAddr "__block_app_sigs")
      (blockAppSigsCodeCtx pl) (blockAppSigsUninitSpec mask pend) := by
  rw [hsym]
  exact block_app_sigs_atom_ok onExit pl mask pend happ_ne0

def blockAllSigsCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded block_all_sigsAtom pl ∗ RODataAtomLoaded all_maskAtom pl

instance instSepPersistentBlockAllSigsCodeCtx (pl : LinkPlacement) :
    SepPersistent (blockAllSigsCodeCtx pl) := by
  unfold blockAllSigsCodeCtx; infer_instance

theorem block_all_sigs_null_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (mask pend : BitVec 64)
    (hall_ne0 : pl.atomAddr all_maskAtom.id ≠ 0#64) :
    AbiCallOk onExit (pl.atomAddr block_all_sigsAtom.id)
      (blockAllSigsCodeCtx pl) (blockAllSigsNullSpec mask pend) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [blockAllSigsNullSpec]
  have hro : RODataAtomLoaded all_maskAtom pl ⊢
      ptsTo (pl.atomAddr all_maskAtomId + 0#64) .discarded ((all_maskAtom.bytes.drop 0).take 8) :=
    roDataAtomLoaded_extract_slice (atom := all_maskAtom) (pl := pl)
      (off := 0) (len := 8) (by decide) rfl all_mask_bytes_len
  rw [BitVec.add_zero] at hro
  have hctx_ro : blockAllSigsCodeCtx pl ⊢
      blockAllSigsCodeCtx pl ∗
        ptsTo (pl.atomAddr all_maskAtom.id) .discarded ((all_maskAtom.bytes.drop 0).take 8) := by
    have hdup : blockAllSigsCodeCtx pl ⊢ blockAllSigsCodeCtx pl ∗ blockAllSigsCodeCtx pl := by
      sep_cancel
    exact Entails.trans hdup (sepConj_mono_right _ (Entails.trans (sepConj_elim_right _ _) hro))
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 = 0#64 ∧ (pend &&& ~~~((mask ||| muslAllMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
      (blockAllSigsCodeCtx pl ∗
        ptsTo (pl.atomAddr all_maskAtom.id) .discarded ((all_maskAtom.bytes.drop 0).take 8) ∗
        regsOwn rb ∗ StackBelow rb.sp 0 ∗
        sigMaskOwn mask ∗ sigPendingOwn pend))
  · refine Entails.trans (sepConj_mono_left _ hctx_ro) ?_; sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0, hnodeliv⟩
  have hctx_code : blockAllSigsCodeCtx pl ⊢ CodeAtomLoaded block_all_sigsAtom pl :=
    sepConj_elim_left _ _
  sym_steps 6
  have hpage : Add.add (Obj.pageOf (pl.atomAddr all_maskAtomId))
      (Obj.lo12Of (pl.atomAddr all_maskAtomId)) = pl.atomAddr all_maskAtom.id :=
    pageOf_add_lo12Of (pl.atomAddr all_maskAtomId)
  rw [hpage, hx0]
  norm_regs
  refine with_block_all_svc hctx_code fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    blockAllSigsCodeCtx pl ∗
      regsOwn { rb with x0 := 0#64, x1 := pl.atomAddr all_maskAtom.id, x2 := 0#64,
                        x3 := 8#64, x8 := 135#64 } ∗
      sigMaskOwn mask ∗ sigPendingOwn pend ∗
      ptsTo (pl.atomAddr all_maskAtom.id) .discarded ((all_maskAtom.bytes.drop 0).take 8) ∗
      StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_rt_sigprocmask_set_mask_in_ctx hcode halign rfl
    (Or.inl rfl) (by dsimp only; exact hall_ne0) rfl rfl rfl
    (by dsimp only; rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_all_mask]; exact hnodeliv) ?_
  dsimp only
  rw [show BitVec.truncate 32 0#64 = 0#32 from rfl, eval_block_all_mask,
      show pl.atomAddr block_all_sigsAtom.id + 24#64 + 4#64 =
        pl.atomAddr block_all_sigsAtom.id + 28#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps 1
  sym_ret

@[fn_spec "__block_all_sigs"]
theorem block_all_sigs_null_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (mask pend : BitVec 64)
    (hsym : pl.symAddr "__block_all_sigs" = pl.atomAddr block_all_sigsAtom.id)
    (hall_ne0 : pl.atomAddr all_maskAtom.id ≠ 0#64 := by decide) :
    AbiCallOk onExit (pl.symAddr "__block_all_sigs")
      (blockAllSigsCodeCtx pl) (blockAllSigsNullSpec mask pend) := by
  rw [hsym]
  exact block_all_sigs_null_atom_ok onExit pl mask pend hall_ne0

/-! ## 3. `__restore_sigs` (`restore_sigsAtom`) -/

theorem restore_sigs_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl) (restoreSigsSpec dqSet setBs mask pend) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [restoreSigsSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧ setBs.length = 8 ∧
      (pend &&& ~~~(word64OfBytesLE setBs 0 &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64⌝ ∗
      (CodeAtomLoaded restore_sigsAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗
        ptsTo rb.x0 dqSet setBs ∗ sigMaskOwn mask ∗ sigPendingOwn pend))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hset_ne, hset_len, hnodeliv⟩
  sym_steps 5
  norm_regs
  refine with_restore_svc Entails.rfl fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    CodeAtomLoaded restore_sigsAtom pl ∗
      regsOwn { rb with x0 := 2#64, x1 := rb.x0, x2 := 0#64, x3 := 8#64, x8 := 135#64 } ∗
      sigMaskOwn mask ∗ sigPendingOwn pend ∗
      ptsTo rb.x0 dqSet setBs ∗ StackBelow rb.sp 0)
  · sep_perm
  refine Reaches.step_sys_rt_sigprocmask_set_mask_in_ctx hcode halign rfl
    (Or.inr (Or.inr rfl)) (by dsimp only; exact hset_ne) hset_len rfl rfl
    (by dsimp only; rw [show BitVec.truncate 32 2#64 = 2#32 from rfl, eval_restore_mask]; exact hnodeliv) ?_
  dsimp only
  rw [show BitVec.truncate 32 2#64 = 2#32 from rfl, eval_restore_mask,
      show pl.atomAddr restore_sigsAtom.id + 20#64 + 4#64 =
        pl.atomAddr restore_sigsAtom.id + 24#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps 1
  sym_ret

@[fn_spec "__restore_sigs"]
theorem restore_sigs_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqSet : Dfrac) (setBs : List (BitVec 8)) (mask pend : BitVec 64)
    (hsym : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__restore_sigs")
      (CodeAtomLoaded restore_sigsAtom pl) (restoreSigsSpec dqSet setBs mask pend) := by
  rw [hsym]
  exact restore_sigs_atom_ok onExit pl dqSet setBs mask pend

theorem restore_sigs_deliver_sigabrt_reaches {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb : MachineRegs}
    {dqSet dqFs : Dfrac} {oldMask mask : BitVec 64}
    {acts : BitVec 32 → SigAction}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded restore_sigsAtom pl)
    (hset_ne : rb.x0 ≠ 0#64)
    (hunblk : (oldMask &&& SIGABRT_BIT) = 0#64)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr restore_sigsAtom.id)
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 dqSet (leBytes64 oldMask) ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
      post := by
  sym_steps 5
  norm_regs
  refine with_restore_svc hctx fun hcode halign => ?_
  apply Reaches.mono_pre (P' :=
    ctx ∗
      regsOwn { rb with x0 := 2#64, x1 := rb.x0, x2 := 0#64, x3 := 8#64, x8 := 135#64 } ∗
      ptsTo rb.x0 dqSet (leBytes64 oldMask) ∗
      sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗ R)
  · sep_perm
  exact Reaches.step_sys_rt_sigprocmask_deliver_sigabrt_in_ctx post hcode halign rfl
    (Or.inr (Or.inr rfl)) (by dsimp only; exact hset_ne) rfl rfl rfl
    (by dsimp only; exact sigabrt_deliver_of_unblocked hunblk) hdfl hexit

theorem restore_sigs_deliver_sigabrt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dqSet dqFs : Dfrac) (oldMask mask : BitVec 64)
    (acts : BitVec 32 → SigAction)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.atomAddr restore_sigsAtom.id)
      (CodeAtomLoaded restore_sigsAtom pl)
      (restoreSigsDeliverSigabrtSpec onExit dqSet dqFs oldMask mask acts outBytes errBytes entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb _hsp
  dsimp only [restoreSigsDeliverSigabrtSpec]
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0 ≠ 0#64 ∧
      (oldMask &&& SIGABRT_BIT) = 0#64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
      (CodeAtomLoaded restore_sigsAtom pl ∗ regsOwn rb ∗
        ptsTo rb.x0 dqSet (leBytes64 oldMask) ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn SIGABRT_BIT ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗
        StackBelow rb.sp 0))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hset_ne, hunblk, hdfl, hexit⟩
  exact restore_sigs_deliver_sigabrt_reaches Entails.rfl hset_ne hunblk hdfl hexit

@[fn_spec "__restore_sigs"]
theorem restore_sigs_deliver_sigabrt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dqSet dqFs : Dfrac) (oldMask mask : BitVec 64)
    (acts : BitVec 32 → SigAction)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__restore_sigs")
      (CodeAtomLoaded restore_sigsAtom pl)
      (restoreSigsDeliverSigabrtSpec onExit dqSet dqFs oldMask mask acts outBytes errBytes entries) := by
  rw [hsym]
  exact restore_sigs_deliver_sigabrt_atom_ok onExit pl dqSet dqFs oldMask mask acts outBytes errBytes entries

/-! ## 4. `raise(SIGABRT)` (`raiseAtom`, `stackNeed := 192`) -/

abbrev raiseCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded raiseAtom pl ∗
  blockAppSigsCodeCtx pl ∗
  CodeAtomLoaded syscall_retAtom pl ∗
  CodeAtomLoaded restore_sigsAtom pl

instance instSepPersistentRaiseCodeCtx (pl : LinkPlacement) :
    SepPersistent (raiseCodeCtx pl) := by
  unfold raiseCodeCtx; infer_instance

theorem raise_sigabrt_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr raiseAtom.id)
      (raiseCodeCtx pl)
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [raiseSigabrtSpec, ptsToU32]
  apply Reaches.assert_pure (φ := 192 ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame)
  intro hcap
  have hsp32_ne0 : (rb.sp - 160#64) + 32#64 ≠ 0#64 := raise_sp32_ne_zero hcap
  apply Reaches.mono_pre (P' :=
    ⌜rb.x0.truncate 32 = LINUX_SIGABRT ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
      (raiseCodeCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 192 ∗
        tpidrOwn .discarded tp ∗ ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hx0_sig, hdfl, hunblk, hexit⟩
  have hctx_block : raiseCodeCtx pl ⊢ blockAppSigsCodeCtx pl := by
    unfold raiseCodeCtx; sep_cancel
  have hctx_ret : raiseCodeCtx pl ⊢ CodeAtomLoaded syscall_retAtom pl := by
    unfold raiseCodeCtx; sep_cancel
  have hctx_restore : raiseCodeCtx pl ⊢ CodeAtomLoaded restore_sigsAtom pl := by
    unfold raiseCodeCtx; sep_cancel
  sym_stack_alloc 160
  sym_steps 6
  have ha32 : ((rb.sp - 160#64) + 16#64) + 16#64 = (rb.sp - 160#64) + 32#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [ha32, split_raise_frame (rb.sp - 160#64)]
  norm_regs
  have hblk_pre :
      (rb.sp - 160#64) + 32#64 ≠ 0#64 ∧
      (0#64 &&& ~~~((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)) = 0#64 :=
    ⟨hsp32_ne0, BitVec.zero_and⟩
  have hblk_call : AbiCallOk onExit (pl.symAddr "__block_app_sigs") (raiseCodeCtx pl)
      (blockAppSigsUninitSpec mask 0#64) :=
    AbiCallOk.mono_ctx hctx_block (block_app_sigs_sym_ok mask 0#64 hsym_block happ_ne0)
  dsimp only [raiseCodeCtx, blockAppSigsCodeCtx] at hblk_call ⊢
  sym_call hblk_call
  have hx20_6 :
      BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 LINUX_SIGABRT)) = 6#64 := rfl
  rw [hx0_sig, hx20_6]
  sym_steps 3
  -- Step `ldursw x0, [x0, #-0xa8]` (`tp - 0xa8#64` holds `leBytes32 1#32`)
  sym_steps 1
  norm_regs
  refine with_raise_svc (ctx := CodeAtomLoaded raiseAtom pl) Entails.rfl fun hcode_tk halign_tk => ?_
  refine reorder_after_regs
    (Sigs := sigActionsOwn acts ∗
      sigMaskOwn ((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
      sigPendingOwn 0#64)
    (Rest :=
      CodeAtomLoaded block_app_sigsAtom pl ∗ RODataAtomLoaded app_maskAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl ∗ CodeAtomLoaded restore_sigsAtom pl ∗
      StackBelow (rb.sp - 160#64) 32 ∗
      ptsTo (rb.sp - 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
      ptsTo ((rb.sp - 160#64) + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo ((rb.sp - 160#64) + 32#64) .full (leBytes64 mask) ∗
      ptsToUninit ((rb.sp - 160#64) + 40#64) 120 ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa8#64) dqTid (leBytes32 1#32) ∗
      stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)
    (by sep_frame) ?_
  simp only [sepConj_assoc]
  refine Reaches.step_sys_tkill_sigabrt_blocked_in_ctx hcode_tk halign_tk rfl rfl rfl
    hdfl (app_mask_blocks_sigabrt mask) ?_
  dsimp only
  rw [BitVec.zero_or,
      show pl.atomAddr raiseAtom.id + 44#64 + 4#64 =
        pl.atomAddr raiseAtom.id + 48#64 by rw [BitVec.add_assoc]; rfl]
  have hret_pre : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  have hret_call : AbiCallOk onExit (pl.symAddr "__syscall_ret") (raiseCodeCtx pl)
      syscallRetOkSpec :=
    AbiCallOk.mono_ctx hctx_ret (syscall_ret_sym_fast_ok hsym_ret)
  dsimp only [raiseCodeCtx, blockAppSigsCodeCtx] at hret_call ⊢
  sym_call hret_call
  sym_steps 2
  norm_regs
  have hrest_pre :
      (rb.sp - 160#64) + 32#64 ≠ 0#64 ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :=
    ⟨hsp32_ne0, hunblk, hdfl, hexit⟩
  have hrest_call : AbiCallOk onExit (pl.symAddr "__restore_sigs") (raiseCodeCtx pl)
      (restoreSigsDeliverSigabrtSpec onExit .full dqFs mask
        ((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)
        acts outBytes errBytes entries) :=
    AbiCallOk.mono_ctx hctx_restore
      (restore_sigs_deliver_sigabrt_sym_ok .full dqFs mask
        ((mask ||| muslAppMaskRaw) &&& ~~~SIG_UNBLOCKABLE_MASK)
        acts outBytes errBytes entries hsym_restore)
  dsimp only [raiseCodeCtx, blockAppSigsCodeCtx] at hrest_call ⊢
  sym_call hrest_call
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

@[fn_spec "raise"]
theorem raise_sigabrt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "raise")
      (raiseCodeCtx pl)
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hsym]
  exact raise_sigabrt_atom_ok onExit pl tp dqTid dqFs acts mask outBytes errBytes entries
    hsym_block hsym_ret hsym_restore happ_ne0 hven_block hven_ret hven_restore

/-! ## 5. `abort()` (`abortAtom`, `stackNeed := 256`) & Additive Placement/Context Bundles -/

abbrev MuslRustAbortCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded abortAtom pl ∗ raiseCodeCtx pl

instance instSepPersistentMuslRustAbortCtx (pl : LinkPlacement) :
    SepPersistent (MuslRustAbortCtx pl) := by
  unfold MuslRustAbortCtx; infer_instance

theorem abort_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64)
    (hven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.atomAddr abortAtom.id)
      (MuslRustAbortCtx pl)
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [abortSpec]
  apply Reaches.mono_pre (P' :=
    ⌜(acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs })⌝ ∗
      (MuslRustAbortCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp 256 ∗
        tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa8#64) dqTid 1#32 ∗
        sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries))
  · sep_perm
  apply Reaches.pure_left
  rintro ⟨hdfl, hunblk, hexit⟩
  have hctx_raise : MuslRustAbortCtx pl ⊢ raiseCodeCtx pl := sepConj_elim_right _ _
  sym_stack_alloc 64
  sym_steps 3
  norm_regs
  have hraise_pre :
      BitVec.truncate 32 6#64 = LINUX_SIGABRT ∧
      (acts LINUX_SIGABRT).handler = SIG_DFL ∧
      (mask &&& SIGABRT_BIT) = 0#64 ∧
      (∀ fs : FsState, fs.entries = entries →
        onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :=
    ⟨rfl, hdfl, hunblk, hexit⟩
  have hraise_call : AbiCallOk onExit (pl.symAddr "raise") (MuslRustAbortCtx pl)
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
    AbiCallOk.mono_ctx hctx_raise
      (raise_sigabrt_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
        hsym_raise hsym_block hsym_ret hsym_restore happ_ne0 hven_block hven_ret hven_restore)
  dsimp only [MuslRustAbortCtx, raiseCodeCtx, blockAppSigsCodeCtx] at hraise_call ⊢
  sym_call hraise_call
  apply Reaches.assert_pure (φ := False) (by sep_frame)
  exact False.elim

@[fn_spec "abort"]
theorem abort_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hsym : pl.symAddr "abort" = pl.atomAddr abortAtom.id)
    (hsym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id)
    (hsym_block : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hsym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id)
    (happ_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide)
    (hven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none)
    (hven_block : pl.veneerAt raiseAtom.id 0x18 = none)
    (hven_ret : pl.veneerAt raiseAtom.id 0x30 = none)
    (hven_restore : pl.veneerAt raiseAtom.id 0x3c = none) :
    AbiCallOk onExit (pl.symAddr "abort")
      (MuslRustAbortCtx pl)
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) := by
  rw [hsym]
  exact abort_atom_ok onExit pl tp dqTid dqFs acts mask outBytes errBytes entries
    hsym_raise hsym_block hsym_ret hsym_restore happ_ne0
    hven_abort_raise hven_block hven_ret hven_restore

/-- Additive symbol-resolution, `.rodata` non-null, and veneer-absence placement bundle for
    `MuslRust`'s `raise(SIGABRT)` and `abort()` chain (`D1.A`). -/
structure MuslRustAbortPlacement (pl : LinkPlacement) : Prop where
  sym_abort : pl.symAddr "abort" = pl.atomAddr abortAtom.id := by decide
  sym_raise : pl.symAddr "raise" = pl.atomAddr raiseAtom.id := by decide
  sym_block_app : pl.symAddr "__block_app_sigs" = pl.atomAddr block_app_sigsAtom.id := by decide
  sym_restore : pl.symAddr "__restore_sigs" = pl.atomAddr restore_sigsAtom.id := by decide
  sym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id := by decide
  app_mask_ne0 : pl.atomAddr app_maskAtom.id ≠ 0#64 := by decide
  ven_abort_raise : pl.veneerAt abortAtom.id 0x0c = none := by decide
  ven_raise_block : pl.veneerAt raiseAtom.id 0x18 = none := by decide
  ven_raise_ret : pl.veneerAt raiseAtom.id 0x30 = none := by decide
  ven_raise_restore : pl.veneerAt raiseAtom.id 0x3c = none := by decide

theorem muslRust_raise_sigabrt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustAbortPlacement pl) (hctx : ctx ⊢ raiseCodeCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "raise") ctx
      (raiseSigabrtSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (raise_sigabrt_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
      hpl.sym_raise hpl.sym_block_app hpl.sym_ret hpl.sym_restore hpl.app_mask_ne0
      hpl.ven_raise_block hpl.ven_raise_ret hpl.ven_raise_restore)

theorem muslRust_abort_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} (hpl : MuslRustAbortPlacement pl) (hctx : ctx ⊢ MuslRustAbortCtx pl)
    (tp : BitVec 64) (dqTid dqFs : Dfrac)
    (acts : BitVec 32 → SigAction) (mask : BitVec 64)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry) :
    AbiCallOk onExit (pl.symAddr "abort") ctx
      (abortSpec onExit tp dqTid dqFs acts mask outBytes errBytes entries) :=
  AbiCallOk.mono_ctx hctx
    (abort_sym_ok tp dqTid dqFs acts mask outBytes errBytes entries
      hpl.sym_abort hpl.sym_raise hpl.sym_block_app hpl.sym_ret hpl.sym_restore hpl.app_mask_ne0
      hpl.ven_abort_raise hpl.ven_raise_block hpl.ven_raise_ret hpl.ven_raise_restore)

end VerifiedLibraries.MuslRust
end
