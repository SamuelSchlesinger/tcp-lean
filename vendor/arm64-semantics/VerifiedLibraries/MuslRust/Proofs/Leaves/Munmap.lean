/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.VmWaitDummy
import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet

/-!
# Musl `munmap` Proof (`VerifiedLibraries.MuslRust.Proofs.Leaves.Munmap`)

Verifies `munmapAtom` (`munmap(addr, len)`) against `munmapSpec P refund` (`stackNeed := 64`),
composing `vm_wait_sym_ok` (`bl __vm_wait` at `+0x14`), `Reaches.step_sys_munmap_in_ctx`
(`svc #0` at `+0x24`), and `syscall_ret_sym_fast_ok` (`bl __syscall_ret` at `+0x28`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

private theorem with_atom_svc_word {onExit : ProcessOutcome → Prop}
    {Q : SepProp} (atom : CodeAtom) {pl : LinkPlacement} (off : Nat)
    {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (CodeAtomLoaded atom pl ∗ Q) post := by
  have hw0 :=
    codeAtomLoaded_word_noReloc (atom := atom) (pl := pl) hoff_align hoff_bound hnone halign_atom
  have hpure : (CodeAtomLoaded atom pl ∗ Q) ⊢ ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode :
      CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

private theorem reaches_perm_svc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx P R rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hperm : ctx ∗ regsOwn rb ∗ rest ⊢ ctx ∗ regsOwn rb ∗ P ∗ R)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ P ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post :=
  Reaches.mono_pre hperm h

private theorem extract_pre_pure {ctx : SepProp} {rb : MachineRegs} {cap : Nat} {φ : Prop}
    {rest : SepProp} :
    (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (⌜φ⌝ ∗ rest)) ⊢
    (⌜φ⌝ ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ rest)) := by
  sep_perm

private theorem munmapCtx_entails_vm_wait (pl : LinkPlacement) :
    (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded vm_waitAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem munmapCtx_entails_ret (pl : LinkPlacement) :
    (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
      CodeAtomLoaded syscall_retAtom pl) ⊢
    CodeAtomLoaded syscall_retAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _)

private theorem munmap_atom_ok_aux (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (hvw : AbiCallOk onExit (pl.symAddr "__vm_wait")
      (CodeAtomLoaded munmapAtom pl ∗ calleeCtx) dummyNoopSpec)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded munmapAtom pl ∗ calleeCtx) syscallRetOkSpec)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none)
    (rb : MachineRegs) (hsp : rb.sp.toNat % 16 = 0)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit (pl.atomAddr munmapAtom.id)
      ((CodeAtomLoaded munmapAtom pl ∗ calleeCtx) ∗
        regsOwn rb ∗ StackBelow rb.sp 64 ∗ P)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb.sp 64 ∗ (munmapSpec P refund).post rb rb') := by
  dsimp only [munmapSpec]
  sym_stack_alloc 32
  sym_steps
  sym_call hvw
  sym_steps
  refine with_atom_svc_word munmapAtom 0x24 fun hcode halign => ?_
  refine reaches_perm_svc (P := P)
    (R := calleeCtx ∗ StackBelow (rb.sp - 32#64) 32 ∗
      ptsTo (rb.sp - 32#64 + 16#64) .full (leBytes64 rb.x19 ++ leBytes64 rb.x20) ∗
      ptsTo (rb.sp - 32#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30))
    (by sep_perm) ?_
  apply Reaches.step_sys_munmap_in_ctx (P := P) (refund := refund) hcode halign
  · rfl
  · exact hpg
  · exact hlen_pos
  · exact hlim
  · exact hreg
  rw [atomAddr_add_off_add4]
  have h0_lt : (0#64 : BitVec 64) < syscallErrThreshold := by decide
  sym_call hret
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
  intro hx0
  rw [hx0]
  sym_steps
  sym_stack_free
  sym_ret

/-- `munmapAtom` satisfies `munmapSpec P refund`. -/
theorem munmap_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (P : SepProp) (refund : Nat)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.atomAddr munmapAtom.id)
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapSpec P refund) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [munmapSpec]
  apply Reaches.mono_pre extract_pre_pure
  apply Reaches.pure_left
  rintro ⟨hpg, hlen_pos, hlim, hreg⟩
  exact munmap_atom_ok_aux onExit pl P refund
    (CodeAtomLoaded vm_waitAtom pl ∗ CodeAtomLoaded syscall_retAtom pl)
    (AbiCallOk.mono_ctx (munmapCtx_entails_vm_wait pl)
      (vm_wait_sym_ok hsym_vw))
    (AbiCallOk.mono_ctx (munmapCtx_entails_ret pl)
      (syscall_ret_sym_fast_ok hsym_ret))
    hndef_vw hven_vw hven_ret rb hsp hpg hlen_pos hlim hreg

@[fn_spec "munmap"]
theorem munmap_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (P : SepProp) (refund : Nat)
    (hsym : pl.symAddr "munmap" = pl.atomAddr munmapAtom.id)
    (hsym_vw : pl.symAddr "__vm_wait" = pl.atomAddr vm_waitAtom.id)
    (hndef_vw : pl.undefWeak "__vm_wait" = false)
    (hsym_ret : pl.symAddr "__syscall_ret" = pl.atomAddr syscall_retAtom.id)
    (hven_vw : pl.veneerAt munmapAtom.id 0x14 = none)
    (hven_ret : pl.veneerAt munmapAtom.id 0x28 = none) :
    AbiCallOk onExit (pl.symAddr "munmap")
      (CodeAtomLoaded munmapAtom pl ∗ CodeAtomLoaded vm_waitAtom pl ∗
        CodeAtomLoaded syscall_retAtom pl)
      (munmapSpec P refund) := by
  rw [hsym]
  exact munmap_atom_ok onExit pl P refund hsym_vw hndef_vw hsym_ret hven_vw hven_ret

end VerifiedLibraries.MuslRust
end
