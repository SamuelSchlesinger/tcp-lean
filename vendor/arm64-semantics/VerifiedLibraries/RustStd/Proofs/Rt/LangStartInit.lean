/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Poll
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction
public import VerifiedLibraries.MuslRust.Proofs.Leaves.SigactionWrapper
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sysconf
public import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Relax
public import VerifiedLibraries.RustStd.Proofs.Rt.Cleanup

/-! # Rust `std::rt::lang_start_internal` Init Segment (`+0x000 .. +0x390`) -/

set_option autoImplicit false
@[expose] public section
namespace VerifiedLibraries.RustStd
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

attribute [local simp] aarch64Cas8RelaxSpec_frameX16 aarch64Cas8RelaxSpec_frameX30
  pollStdioSpec_frameX16 pollStdioSpec_frameX30
  signalSpec_frameX16 signalSpec_frameX30
  sysconfPagesizeSpec_frameX16 sysconfPagesizeSpec_frameX30
  makeHandlerMainSpec_frameX16 makeHandlerMainSpec_frameX30
  sigactionQueryOldOwnUninitSpec_frameX16 sigactionQueryOldOwnUninitSpec_frameX30
  sigactionSetNullSpec_frameX16 sigactionSetNullSpec_frameX30

abbrev langStartInternalAtom : CodeAtom := rNvNtCsiKaSbYLw9fL_3std2rt19lang_start_internalAtom
abbrev signalHandlerAtomId : AtomId :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp14signal_handlerAtomId

/-- Preservation of callee-saved SIMD registers `d8..d15` across mid-function segments. -/
structure RtSimdCalleeSaved (pre post : MachineRegs) : Prop where
  d8_eq  : post.simd.v8.truncate 64  = pre.simd.v8.truncate 64  := by rfl
  d9_eq  : post.simd.v9.truncate 64  = pre.simd.v9.truncate 64  := by rfl
  d10_eq : post.simd.v10.truncate 64 = pre.simd.v10.truncate 64 := by rfl
  d11_eq : post.simd.v11.truncate 64 = pre.simd.v11.truncate 64 := by rfl
  d12_eq : post.simd.v12.truncate 64 = pre.simd.v12.truncate 64 := by rfl
  d13_eq : post.simd.v13.truncate 64 = pre.simd.v13.truncate 64 := by rfl
  d14_eq : post.simd.v14.truncate 64 = pre.simd.v14.truncate 64 := by rfl
  d15_eq : post.simd.v15.truncate 64 = pre.simd.v15.truncate 64 := by rfl

theorem RtSimdCalleeSaved.refl (rb : MachineRegs) : RtSimdCalleeSaved rb rb := {}
theorem RtSimdCalleeSaved.of_cs {a b : MachineRegs} (h : CalleeSavedPreserved a b) : RtSimdCalleeSaved a b :=
  ⟨h.d8_eq, h.d9_eq, h.d10_eq, h.d11_eq, h.d12_eq, h.d13_eq, h.d14_eq, h.d15_eq⟩
theorem RtSimdCalleeSaved.trans {a b c : MachineRegs}
    (h1 : RtSimdCalleeSaved a b) (h2 : RtSimdCalleeSaved b c) : RtSimdCalleeSaved a c :=
  ⟨h2.d8_eq.trans h1.d8_eq, h2.d9_eq.trans h1.d9_eq, h2.d10_eq.trans h1.d10_eq, h2.d11_eq.trans h1.d11_eq,
   h2.d12_eq.trans h1.d12_eq, h2.d13_eq.trans h1.d13_eq, h2.d14_eq.trans h1.d14_eq, h2.d15_eq.trans h1.d15_eq⟩
theorem RtSimdCalleeSaved.step_cs {a pre post b : MachineRegs}
    (h1 : RtSimdCalleeSaved a pre) (hcs : CalleeSavedPreserved pre post) (h2 : RtSimdCalleeSaved post b) :
    RtSimdCalleeSaved a b := (h1.trans (of_cs hcs)).trans h2

/-- Mid-function callee-saved/argument register invariant of `lang_start_internal`. -/
def langStartMidRegs (rb rbM : MachineRegs) (sp0 tp : BitVec 64) : Prop :=
  rbM.sp = sp0 ∧ rbM.x29 = sp0 + 160#64 ∧ rbM.x19 = rb.x0 ∧ rbM.x21 = rb.x1 ∧
  rbM.x22 = rb.x2 ∧ rbM.x20 = rb.x3 ∧ rbM.x27 = tp ∧ RtSimdCalleeSaved rb rbM

/-- Saved callee-saved GPR spill area `[sp0 + 160 .. sp0 + 256)` of `lang_start_internal`. -/
def langStartSavedRegs (sp0 : BitVec 64) (rb : MachineRegs) : SepProp :=
  ptsTo (sp0 + 160#64) .full (leBytes64 rb.x29 ++ leBytes64 rb.x30) ∗
  ptsTo (sp0 + 176#64) .full (leBytes64 rb.x28 ++ leBytes64 rb.x27) ∗
  ptsTo (sp0 + 192#64) .full (leBytes64 rb.x26 ++ leBytes64 rb.x25) ∗
  ptsTo (sp0 + 208#64) .full (leBytes64 rb.x24 ++ leBytes64 rb.x23) ∗
  ptsTo (sp0 + 224#64) .full (leBytes64 rb.x22 ++ leBytes64 rb.x21) ∗
  ptsTo (sp0 + 240#64) .full (leBytes64 rb.x20 ++ leBytes64 rb.x19)

/-- Existentially quantified kernel signal-disposition ownership after `lang_start_internal`
    installs `SIGPIPE`, `SIGSEGV`, and `SIGBUS` dispositions, preserving `LINUX_SIGABRT` at `{}`. -/
def langStartSigActionsPost : SepProp :=
  ∃ₛ acts : BitVec 32 → SigAction, ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts

theorem langStartSigActionsPost_def :
    langStartSigActionsPost =
      ∃ₛ acts : BitVec 32 → SigAction, ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts := rfl

private theorem langStartSigActionsPost_intro (acts : BitVec 32 → SigAction)
    (h6 : acts LINUX_SIGABRT = {}) :
    sigActionsOwn acts ⊢ langStartSigActionsPost :=
  Entails.trans (pure_sepConj_intro_left h6 Entails.rfl)
    (sepExists_intro (fun acts => ⌜acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts) acts)

private def sigactionQueryOldOwnUninitFlatSpec (acts : BitVec 32 → SigAction) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
      rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64⌝ ∗
    sigActionsOwn acts ∗
    ptsToUninit rb.x2 16 ∗ ptsToUninit (rb.x2 + 0x88#64) 4
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗
    (sigActionsOwn acts ∗
      ptsTo rb.x2 .full (leBytes64 (acts (rb.x0.truncate 32)).handler ++
        leBytes64 (acts (rb.x0.truncate 32)).mask) ∗
      ptsTo (rb.x2 + 0x88#64) .full (leBytes32 ((acts (rb.x0.truncate 32)).flags.truncate 32)))

private #derive_abi_frames sigactionQueryOldOwnUninitFlatSpec

private def sigactionSetNullFlatSpec (pl : LinkPlacement) (dqThr dqAct : Dfrac)
    (thrByte : BitVec 8) (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 224
  pre := fun rb => ⌜rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ rb.x2 = 0#64 ∧
    ValidMuslSigactionSet (rb.x0.truncate 32) actBs⌝ ∗
    sigActionsOwn acts ∗
    sigMaskOwn 0#64 ∗
    MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo rb.x1 dqAct actBs
  post := fun rb rb' => ⌜rb'.x0 = 0#64⌝ ∗
    ((∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗
      sigMaskOwn 0#64 ∗
      MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsTo rb.x1 dqAct actBs)

private #derive_abi_frames sigactionSetNullFlatSpec

def stdioUfdsBs : List (BitVec 8) := leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes64 2#64
def zeroBytes120 : List (BitVec 8) := List.replicate 120 0#8
def zeroBytes12 : List (BitVec 8) := List.replicate 12 0#8

/-- `152`-byte musl `struct sigaction` installed by `lang_start_internal` (`SA_SIGINFO | SA_ONSTACK`). -/
def handlerActBytes (handler mask : BitVec 64) : List (BitVec 8) :=
  (leBytes64 handler ++ leBytes64 mask) ++ (zeroBytes120 ++ (leBytes32 0x08000004#32 ++ zeroBytes12))

@[simp] theorem length_handlerActBytes (h m : BitVec 64) : (handlerActBytes h m).length = 152 := by
  simp [handlerActBytes, zeroBytes120, zeroBytes12, leBytes64, leBytes32]

theorem validMuslSigactionSet_handler {signum : BitVec 32} (h m : BitVec 64)
    (hsig : signum = LINUX_SIGSEGV ∨ signum = LINUX_SIGBUS) :
    ValidMuslSigactionSet signum (handlerActBytes h m) := by
  refine ⟨length_handlerActBytes h m, ?_, ?_⟩
  · rcases hsig with rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
  · rcases hsig with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem handlerActBytes_slices (h m : BitVec 64) :
    ((handlerActBytes h m).drop 16).take 120 = zeroBytes120 ∧ (handlerActBytes h m).drop 140 = zeroBytes12 := by
  simp [handlerActBytes, zeroBytes120, zeroBytes12, leBytes64, leBytes32]

private theorem zero152_slices :
    ((List.replicate 152 0#8).drop 16).take 120 = zeroBytes120 ∧ (List.replicate 152 0#8).drop 140 = zeroBytes12 :=
  ⟨rfl, rfl⟩

private theorem merge_handler_act (sp0 h m : BitVec 64) :
    (ptsToU64 sp0 .full h ∗ (ptsTo (sp0 + 8#64) .full (leBytes64 m) ∗
      (ptsTo (sp0 + 16#64) .full zeroBytes120 ∗ (ptsTo (sp0 + 0x88#64) .full (leBytes32 0x08000004#32) ∗
       ptsTo (sp0 + 140#64) .full zeroBytes12)))) ⊢ ptsTo sp0 .full (handlerActBytes h m) := by
  dsimp only [handlerActBytes, ptsToU64]
  rw [ptsTo_append (by simp [zeroBytes120, zeroBytes12, leBytes64, leBytes32]), ptsTo_append (by simp [leBytes64]),
      ptsTo_append (by simp [zeroBytes120, zeroBytes12, leBytes32]), ptsTo_append (by simp [zeroBytes12, leBytes32])]
  have h136 : sp0 + 16#64 + BitVec.ofNat 64 zeroBytes120.length = sp0 + 0x88#64 := by
    rw [show zeroBytes120.length = 120 from rfl, BitVec.add_assoc]; rfl
  have h140 : sp0 + 0x88#64 + BitVec.ofNat 64 (leBytes32 0x08000004#32).length = sp0 + 140#64 := by
    rw [BitVec.add_assoc]; rfl
  rw [show sp0 + BitVec.ofNat 64 (leBytes64 h).length = sp0 + 8#64 from rfl,
      show sp0 + BitVec.ofNat 64 (leBytes64 h ++ leBytes64 m).length = sp0 + 16#64 from rfl, h136, h140]
  sep_perm

/-- Installed alternate-signal-stack resources produced by `make_handler(true)`. -/
def altStackInstalled (base : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64)) : SepProp :=
  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
  protNoneRange base 4096 ∗ ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
  anonRange base (altStackTotalPgLen auxPairs)

private theorem altStackInstalled_eq (base : BitVec 64) (auxPairs : List (BitVec 64 × BitVec 64)) (R : SepProp) :
    (sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs, ssFlags := 0#32 } ∗
      (protNoneRange base 4096 ∗ (ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
      (anonRange base (altStackTotalPgLen auxPairs) ∗ R)))) = (altStackInstalled base auxPairs ∗ R) := by
  dsimp only [altStackInstalled]; simp only [sepConj_assoc]

attribute [local irreducible] handlerActBytes zeroBytes120 zeroBytes12 altStackInstalled langStartSigActionsPost

private theorem resolve_unixGlobals (pl : LinkPlacement) (off : Int) :
    pl.resolveTarget (.atom rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId 0) off =
    unixGlobalsAddr pl + BitVec.ofInt 64 off := by simp [LinkPlacement.resolveTarget, unixGlobalsAddr]

private theorem with_regs_front {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {rb : MachineRegs} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ regsOwn rb ∗ rest) (k : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (regsOwn rb' ∗ rest) post) :
    Reaches onExit pc P post := Reaches.mono_pre hperm (k rb rfl)

private theorem uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

private theorem aligned16_orr_6 {x : BitVec 64} (h : x.toNat % 16 = 0) : (x ||| 6#64) = x + 6#64 := by
  apply BitVec.eq_of_toNat_eq; let M := 2 ^ 64; have _ : x.toNat < M := x.isLt
  have hsh : ((x.toNat / 16) <<< 4) = x.toNat := by rw [Nat.shiftLeft_eq]; omega
  have hor := Nat.shiftLeft_add_eq_or_of_lt (a := x.toNat / 16) (b := 6) (i := 4) (by decide)
  rw [hsh] at hor
  rw [BitVec.toNat_or, show (6#64 : BitVec 64).toNat = 6 from rfl, ← hor,
    BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl, Nat.mod_eq_of_lt (show x.toNat + 6 < M by omega)]

private theorem sp_sub256_facts {sp : BitVec 64} (hsp : sp.toNat % 16 = 0) (hcap : 800 ≤ sp.toNat) :
    let sp0 := sp - 256#64
    sp0.toNat % 16 = 0 ∧ sp0 ≠ 0#64 ∧ sp0.toNat + 24 ≤ 2 ^ 64 ∧ sp0.toNat + 152 ≤ 2 ^ 64 := by
  intro sp0; let M := 2 ^ 64; have _ : sp.toNat < M := sp.isLt
  have hsub : sp0.toNat = sp.toNat - 256 := by
    dsimp only [sp0]; rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ sp.toNat; omega))]; rfl
  refine ⟨by omega, fun hz => ?_, by omega, by omega⟩
  rw [hz] at hsub; change 0 = sp.toNat - 256 at hsub; omega

private theorem unix_init_align_facts {u : BitVec 64} (hal : u.toNat % 8 = 0) (hbnd : u.toNat + 124 ≤ 2 ^ 64) :
    (u + 16#64).toNat % 8 = 0 ∧ (u + 24#64).toNat % 8 = 0 ∧ (u + 32#64).toNat % 8 = 0 ∧
    (u + 80#64).toNat % 8 = 0 ∧ (u + 88#64).toNat % 8 = 0 ∧ (u + 96#64).toNat % 8 = 0 ∧ u.toNat + 96 ≤ 2 ^ 64 := by
  let M := 2 ^ 64; have _ : u.toNat + 124 ≤ M := hbnd
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 96) :
      (u + BitVec.ofNat 64 k).toNat = u.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 16 rfl (by decide), ha 24 rfl (by decide), ha 32 rfl (by decide),
      ha 80 rfl (by decide), ha 88 rfl (by decide), ha 96 rfl (by decide)]; omega

private theorem validPpollStdioBuf_3 : ValidPpollStdioBuf 3 stdioUfdsBs := by
  refine ⟨rfl, fun i hi => ?_⟩
  rcases i with _ | _ | _ | i
  · exact ⟨Or.inl rfl, rfl⟩
  · exact ⟨Or.inr (Or.inl rfl), rfl⟩
  · exact ⟨Or.inr (Or.inr rfl), rfl⟩
  · omega

private theorem merge_stdio_ufds (sp0 : BitVec 64) :
    (ptsTo sp0 .full (leBytes64 0#64 ++ leBytes64 1#64) ∗ ptsTo (sp0 + 16#64) .full (leBytes64 2#64)) ⊢
    ptsTo sp0 .full stdioUfdsBs := by
  have h := ptsTo_append (addr := sp0) (dq := .full)
    (bs1 := leBytes64 0#64 ++ leBytes64 1#64) (bs2 := leBytes64 2#64) (by decide)
  rw [show sp0 + BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 1#64).length = sp0 + 16#64 from rfl] at h
  rw [← h]; exact Entails.rfl

private theorem saved_reg_offs (sp0 : BitVec 64) :
    sp0 + 176#64 + 16#64 = sp0 + 192#64 ∧ sp0 + 192#64 + 16#64 = sp0 + 208#64 ∧
    sp0 + 208#64 + 16#64 = sp0 + 224#64 ∧ sp0 + 224#64 + 16#64 = sp0 + 240#64 ∧
    sp0 + 16#64 + 8#64 = sp0 + 24#64 := by
  simp only [BitVec.add_assoc]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem lang_start_init_segA (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb : MachineRegs) (stackTail : Nat) (tp : BitVec 64)
    (dqLse dq1 dq2 : Dfrac) (lseFlag : BitVec 8)
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (rest : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap_544 : 544 ≤ stackTail) (hw4 : rb.x4.truncate 32 = 0#32)
    (_htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") calleeCtx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hpoll : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2))
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + stackTail) ∗
        tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
        stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x1f8#64⌝ ∗
        ∃ₛ rbA : MachineRegs, ⌜langStartMidRegs rb rbA sp0 tp ∧ rbA.x23 = 0#64⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbA ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗ tpidrOwn .discarded tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗ ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ rest) := by
  intro sp0
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  obtain ⟨hsp0_al, _, hsp0_24, _⟩ := sp_sub256_facts hsp (by omega)
  obtain ⟨hu16_al, _, _, _, _, hu96_al, _⟩ := unix_init_align_facts hunix_al hunix_bnd
  have hpoll_pre : 0 < (BitVec.truncate 32 3#64).toNat ∧ (BitVec.truncate 32 3#64).toNat ≤ FsState.maxOpenFds ∧
      (rb.sp - 256#64).toNat + (BitVec.truncate 32 3#64).toNat * 8 ≤ 2 ^ 64 ∧
      ValidPpollStdioBuf (BitVec.truncate 32 3#64).toNat stdioUfdsBs ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#32 ∧
      (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) :=
    ⟨by decide, by decide, hsp0_24, validPpollStdioBuf_3, rfl, he1, he2⟩
  sym_stack_alloc 256; sym_steps 12; rw [hw4]
  rcases saved_reg_offs (rb.sp - 256#64) with ⟨ho1, ho2, ho3, ho4, ho5⟩
  simp only [ho1, ho2, ho3, ho4, Nat.add_sub_cancel_left]
  sym_steps 7; sym_branch hcbnz_tid
  sym_steps 4; simp only [resolve_unixGlobals pl 96, show (BitVec.ofInt 64 96) = 96#64 from rfl]
  sym_steps 2; sym_branch hbeq_exh; sym_steps 4; norm_regs
  sym_call hcas8; have hcs1 := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by simp only [← pure_sepConj_pure]; sep_frame); intro hx0_cas8; rw [hx0_cas8]
  sym_steps 2; sym_branch hbne_cas8; sym_steps 10; rw [ho5]; norm_regs
  have hm_ufds := merge_stdio_ufds sp0
  refine Reaches.mono_pre (P' := ptsTo sp0 .full stdioUfdsBs ∗ ?_)
    (by dsimp only [sp0] at hm_ufds ⊢; refine Entails.trans ?_ (sepConj_mono_left _ hm_ufds); sep_frame; exact Entails.rfl) ?_
  sym_call hpoll; have hcs2 := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame); intro hx0_poll; rw [hx0_poll]
  simp only [show ppollClearRevents stdioUfdsBs = stdioUfdsBs from rfl]
  sym_steps 1; sym_branch hbne_poll; sym_steps 4; rw [aligned16_orr_6 hsp0_al]; sym_steps 3
  sym_steps 1; sym_branch hbeq_i1; sym_steps 1; sym_branch htbz_i1; sym_steps 1
  sym_steps 1; sym_branch hbeq_i2; sym_steps 1; sym_branch htbz_i2; sym_steps 1
  sym_steps 1; sym_branch hbeq_i3; sym_steps 1; sym_branch htbz_i3; sym_steps 1
  sym_steps 1; sym_branch hbeq_done
  refine uninit_of_ptsTo_left (addr := rb.sp - 256#64) (n := 24) (by sep_frame; exact Entails.rfl) (by decide) ?_
  have huninit160 : (ptsToUninit (rb.sp - 256#64) 24 ∗ ptsToUninit (rb.sp - 256#64 + 24#64) 136) ⊢
      ptsToUninit (rb.sp - 256#64) 160 := by
    rw [← ptsToUninit_add (addr := rb.sp - 256#64) (m := 24) (n := 136) (by decide)]; exact Entails.rfl
  refine Reaches.mono_pre (P' := ptsToUninit (rb.sp - 256#64) 160 ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ huninit160); sep_frame; exact Entails.rfl) ?_
  refine with_regs_front (by sep_frame; exact Entails.rfl) fun rbA hrbA => ?_
  have hsimd : RtSimdCalleeSaved rb rbA :=
    RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs {} hcs1 {}) hcs2 (by subst hrbA; exact {})
  have hpure : langStartMidRegs rb rbA sp0 tp ∧ rbA.x23 = 0#64 := by
    subst hrbA; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsimd⟩, rfl⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x1f8#64) _)
  dsimp only [sp0, langStartSavedRegs] at hpure ⊢
  refine Entails.trans ?_ (sepExists_intro _ rbA); sep_frame

private theorem sp0_sig_align {sp0 : BitVec 64} (hal : sp0.toNat % 16 = 0) (hbnd : sp0.toNat + 152 ≤ 2 ^ 64) :
    sp0.toNat % 8 = 0 ∧ (sp0 + 0x88#64).toNat % 4 = 0 ∧ (sp0 + 144#64).toNat % 8 = 0 := by
  let M := 2 ^ 64; have _ : sp0.toNat + 152 ≤ M := hbnd
  have ha136 : (sp0 + 0x88#64).toNat = sp0.toNat + 136 := by
    rw [BitVec.toNat_add, show (0x88#64 : BitVec 64).toNat = 136 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  have ha144 : (sp0 + 144#64).toNat = sp0.toNat + 144 := by
    rw [BitVec.toNat_add, show (144#64 : BitVec 64).toNat = 144 from rfl]; exact Nat.mod_eq_of_lt (by omega)
  omega

private theorem add_one_beq_zero_false {x : BitVec 64} (hne : x ≠ -1#64) : (x + 1#64 == 0#64) = false := by
  refine beq_false_of_ne fun heq => hne (BitVec.eq_of_toNat_eq ?_)
  let M := 2 ^ 64; have _ : x.toNat < M := x.isLt
  have ht : (x + 1#64).toNat = 0 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl] at ht
  rw [show (-1#64 : BitVec 64).toNat = M - 1 by decide]; omega

private theorem with_exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {Q : α → SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ (∃ₛ x, Q x) ∗ R) (k : ∀ x : α, Reaches onExit pc (Q x ∗ R) post) : Reaches onExit pc P post :=
  Reaches.mono_pre hperm (by rw [sepExists_sepConj_left]; exact Reaches.exists_left k)

private def segBStackScratch (sp0 mask : BitVec 64) (flags : BitVec 32) : SepProp :=
  ptsToU64 sp0 .full 0#64 ∗ ptsTo (sp0 + 8#64) .full (leBytes64 mask) ∗
  ptsTo (sp0 + 16#64) .full zeroBytes120 ∗ ptsTo (sp0 + 0x88#64) .full (leBytes32 flags) ∗
  ptsTo (sp0 + 140#64) .full zeroBytes12 ∗ ptsToUninit (sp0 + 152#64) 8

private theorem validMuslSignum_of {s : BitVec 32} (h : s = 13#32 ∨ s = 11#32 ∨ s = 7#32) : ValidMuslSignum s := by
  rcases h with rfl | rfl | rfl <;> refine ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩

private theorem merge_zero_act152 (sp0 : BitVec 64) :
    (ptsTo sp0 .full (leBytes128 0#128) ∗ (ptsTo (sp0 + 16#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      (ptsTo (sp0 + 48#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      (ptsTo (sp0 + 80#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
      (ptsTo (sp0 + 112#64) .full (leBytes128 0#128 ++ leBytes128 0#128) ∗
       ptsTo (sp0 + 144#64) .full (leBytes64 0#64)))))) ⊢ ptsTo sp0 .full (List.replicate 152 0#8) := by
  have z16 : leBytes128 0#128 = List.replicate 16 0#8 := by decide +kernel
  have z32 : List.replicate 16 0#8 ++ List.replicate 16 0#8 = List.replicate 32 0#8 := by decide +kernel
  have z8 : leBytes64 0#64 = List.replicate 8 0#8 := by decide +kernel
  have hrep : List.replicate 152 0#8 = List.replicate 16 0#8 ++ (List.replicate 32 0#8 ++
      (List.replicate 32 0#8 ++ (List.replicate 32 0#8 ++ (List.replicate 32 0#8 ++ List.replicate 8 0#8)))) := by
    decide +kernel
  rw [z16, z32, z8]
  conv => rhs; rw [hrep, ptsTo_append (by simp), ptsTo_append (by simp),
    ptsTo_append (by simp), ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate]
  have h48 : sp0 + 16#64 + BitVec.ofNat 64 32 = sp0 + 48#64 := by rw [BitVec.add_assoc]; rfl
  have h80 : sp0 + 48#64 + BitVec.ofNat 64 32 = sp0 + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h112 : sp0 + 80#64 + BitVec.ofNat 64 32 = sp0 + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h144 : sp0 + 112#64 + BitVec.ofNat 64 32 = sp0 + 144#64 := by rw [BitVec.add_assoc]; rfl
  rw [show sp0 + BitVec.ofNat 64 16 = sp0 + 16#64 from rfl, h48, h80, h112, h144]; exact Entails.rfl

private theorem split_sa16 (sp0 h m : BitVec 64) :
    ptsTo sp0 .full (leBytes64 h ++ leBytes64 m) ⊢ ptsToU64 sp0 .full h ∗ ptsTo (sp0 + 8#64) .full (leBytes64 m) := by
  dsimp only [ptsToU64]; rw [ptsTo_append (by simp [leBytes64])]; exact Entails.rfl

set_option maxHeartbeats 400000 in
private theorem lang_start_init_segB (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbA : MachineRegs) (sp0 : BitVec 64) (stackTail : Nat) (tp auxvPtr : BitVec 64)
    (dqThr dqLibc dqAuxv : Dfrac) (thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64)) (rest : SepProp)
    (hsp0_al : sp0.toNat % 16 = 0) (hsp0_ne0 : sp0 ≠ 0#64) (hsp0_152 : sp0.toNat + 152 ≤ 2 ^ 64)
    (hcap_544 : 544 ≤ stackTail) (hrbA : langStartMidRegs rb rbA sp0 tp) (hx23A : rbA.x23 = 0#64)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64) (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hsignal : ∀ acts, AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts))
    (hsysconf : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc))
    (hsig_q : ∀ acts, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts))
    (hmake : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) calleeCtx
      (makeHandlerMainSpecAt vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs))
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none) :
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x1f8#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbA ∗ StackBelow sp0 stackTail ∗
        ptsToUninit sp0 160 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗ ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x2e4#64⌝ ∗
        ∃ₛ rbB : MachineRegs, ∃ₛ base : BitVec 64, ∃ₛ acts1 : BitVec 32 → SigAction,
          ∃ₛ mask11 : BitVec 64, ∃ₛ flags11 : BitVec 32,
          ⌜langStartMidRegs rb rbB sp0 tp ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
            base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
            acts1 7#32 = {} ∧ acts1 LINUX_SIGABRT = {}⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbB ∗ StackBelow sp0 stackTail ∗
          segBStackScratch sp0 mask11 flags11 ∗ MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn ∗ sigActionsOwn acts1 ∗ sigMaskOwn 0#64 ∗
          altStackInstalled base auxPairs ∗ rest) := by
  rcases hrbA with ⟨hspA, hx29A, hx19A, hx21A, hx22A, hx20A, hx27A, hsimdA⟩
  obtain ⟨_, _, _, hu80_al, hu88_al, _, hu96_bnd⟩ := unix_init_align_facts hunix_al hunix_bnd
  obtain ⟨hsp0_8, _, hsp0_144⟩ := sp0_sig_align hsp0_al hsp0_152
  sym_steps 3; rw [hx23A]; sym_branch hbgt; sym_branch hcbz; sym_steps 1; rw [hspA]; norm_regs
  have hsig_pre : ValidMuslSignum (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 13#64))) ∧
      (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = SIG_DFL ∨ BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = SIG_IGN ∨
       BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 13#64)) = LINUX_SIGSEGV ∨
       BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 13#64)) = LINUX_SIGBUS) :=
    ⟨validMuslSignum_of (Or.inl rfl), Or.inr (Or.inl rfl)⟩
  have hsig13 : AbiCallOk onExit (pl.symAddr "signal") calleeCtx
      (signalSpec pl dqThr thrByte (fun _ => {})) := hsignal (fun _ => {})
  sym_call hsig13; have hcs1 := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame; try assumption)
  intro hx0_sig_eq
  refine with_exists_left (by sep_frame; exact Entails.rfl) fun sa13 => ?_
  have hcmn_f := add_one_beq_zero_false (hx0_sig_eq ▸ (by decide : (0#64 : BitVec 64) ≠ -1#64))
  let acts1 := updateSigActions (fun _ => {})
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 13#64))) sa13
  have hacts1_11 : acts1 (BitVec.truncate 32 11#64) = {} :=
    updateSigActions_ne (fun _ => {}) sa13 (by decide)
  have hacts1_7 : acts1 7#32 = {} :=
    updateSigActions_ne (fun _ => {}) sa13 (by decide)
  have hacts1_6 : acts1 LINUX_SIGABRT = {} :=
    updateSigActions_ne (fun _ => {}) sa13 (by decide)
  sym_steps 1; sym_branch hbeq_sigerr; sym_steps 1; norm_regs
  have hsys_pre : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 30#64)) = 30#32 := rfl
  sym_call hsysconf; have hcs2 := hcs
  apply Reaches.assert_pure (φ := rb_ret.x0 = 4096#64) (by sep_frame); intro hx0_sys; rw [hx0_sys]
  sym_steps 13; norm_regs
  rw [show sp0 + 48#64 + 32#64 = sp0 + 80#64 by rw [BitVec.add_assoc]; rfl,
      show sp0 + 80#64 + 32#64 = sp0 + 112#64 by rw [BitVec.add_assoc]; rfl]
  have hm152 := merge_zero_act152 sp0
  refine Reaches.mono_pre (P' := ptsTo sp0 .full (List.replicate 152 0#8) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hm152); sep_frame; exact Entails.rfl) ?_
  refine Reaches.bupd_left (Entails.trans (sepConj_mono_left _ (split_old_sigaction_buf sp0 (List.replicate 152 0#8) rfl))
    (bupd_frame_r _ _)) ?_
  rw [zero152_slices.1, zero152_slices.2]; simp only [sepConj_assoc]
  have hq11_pre : ValidMuslSignum (BitVec.truncate 32 11#64) ∧ True ∧ sp0 ≠ 0#64 ∧ sp0.toNat ≤ 2 ^ 64 - 152 :=
    ⟨validMuslSignum_of (Or.inr (Or.inl rfl)), trivial, hsp0_ne0, by omega⟩
  simp only [Nat.reducePow, Nat.reduceSub] at hq11_pre
  have hq11 : AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionQueryOldOwnUninitFlatSpec acts1) := hsig_q acts1
  sym_call hq11; have hcs3 := hcs
  rw [hacts1_11]
  have hsa16 := split_sa16 sp0 0#64 ({} : SigAction).mask
  refine Reaches.mono_pre (P' := (ptsToU64 sp0 .full 0#64 ∗ ptsTo (sp0 + 8#64) .full (leBytes64 ({} : SigAction).mask)) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hsa16); sep_frame; exact Entails.rfl) ?_
  simp only [sepConj_assoc]; sym_steps 1; sym_branch hcbz_sa11
  have hscr : (ptsToU64 sp0 .full 0#64 ∗ (ptsTo (sp0 + 8#64) .full (leBytes64 ({} : SigAction).mask) ∗
      (ptsTo (sp0 + 16#64) .full zeroBytes120 ∗ (ptsTo (sp0 + 0x88#64) .full (leBytes32 (({} : SigAction).flags.truncate 32)) ∗
      (ptsTo (sp0 + 140#64) .full zeroBytes12 ∗ ptsToUninit (sp0 + 152#64) 8))))) ⊢
      segBStackScratch sp0 ({} : SigAction).mask (({} : SigAction).flags.truncate 32) := Entails.rfl
  refine Reaches.mono_pre (P' := segBStackScratch sp0 ({} : SigAction).mask (({} : SigAction).flags.truncate 32) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hscr); sep_frame; exact Entails.rfl) ?_
  sym_steps 2; sym_branch hcbnz_need1
  sym_steps 3; simp only [resolve_unixGlobals pl 4, show (BitVec.ofInt 64 4) = 4#64 from rfl]
  sym_steps 2; norm_regs
  have hmake_pre : BitVec.truncate 32 1#64 = 1#32 ∧ (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat ≤ 2 ^ 64 - 96 ∧ (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
    ⟨rfl, hunix_al, by omega, haux_51, haux_nz, haux_bnd⟩
  simp only [Nat.reducePow, Nat.reduceSub] at hmake_pre
  have hmake16 := makeHandlerMainSpecAt_frameX16 vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs
  have hmake30 := makeHandlerMainSpecAt_frameX30 vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs
  sym_call hmake; have hcs4 := hcs
  refine with_exists_left (by sep_frame; exact Entails.rfl) fun base => ?_
  simp only [sepConj_assoc, altStackInstalled_eq]
  apply Reaches.assert_pure (φ := rb_ret.x0 = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
    base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT)
    (by simp only [← pure_sepConj_pure]; sep_frame)
  rintro ⟨hx0_make, hbase_min, hbase_pg, hbase_lim⟩; rw [hx0_make]; sym_steps 2
  refine with_regs_front (by sep_frame; exact Entails.rfl) fun rbB hrbB => ?_
  have hsimdB : RtSimdCalleeSaved rb rbB :=
    RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs
      (RtSimdCalleeSaved.step_cs (hsimdA.trans {}) hcs1 {}) hcs2 {}) hcs3 {}) hcs4 (by subst hrbB; exact {})
  have hpure : langStartMidRegs rb rbB sp0 tp ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      acts1 7#32 = {} ∧ acts1 LINUX_SIGABRT = {} := by
    subst hrbB
    exact ⟨⟨rfl, hx29A, hx19A, hx21A, hx22A, hx20A, hx27A, hsimdB⟩,
      hbase_min, hbase_pg, hbase_lim, hacts1_7, hacts1_6⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x2e4#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbB)
  refine Entails.trans ?_ (sepExists_intro _ base)
  refine Entails.trans ?_ (sepExists_intro _ acts1)
  refine Entails.trans ?_ (sepExists_intro _ ({} : SigAction).mask)
  refine Entails.trans ?_ (sepExists_intro _ (({} : SigAction).flags.truncate 32)); sep_frame

set_option maxHeartbeats 400000 in
private theorem lang_start_init_segC (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb rbB : MachineRegs) (sp0 : BitVec 64) (stackTail : Nat) (tp mainFnAddr : BitVec 64)
    (acts1 : BitVec 32 → SigAction) (mask11 : BitVec 64) (flags11 : BitVec 32)
    (dqThr dqVt : Dfrac) (thrByte : BitVec 8) (rest : SepProp)
    (hsp0_al : sp0.toNat % 16 = 0) (hsp0_ne0 : sp0 ≠ 0#64) (hsp0_152 : sp0.toNat + 152 ≤ 2 ^ 64)
    (hcap_224 : 224 ≤ stackTail) (hrbB : langStartMidRegs rb rbB sp0 tp)
    (hacts1_7 : acts1 7#32 = {}) (hacts1_6 : acts1 LINUX_SIGABRT = {})
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64)
    (_hvtab_al : (rb.x1 + 40#64).toNat % 8 = 0)
    (hsig_q : ∀ acts, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts))
    (hsig_set : ∀ acts actBs, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullSpec pl dqThr .full thrByte acts actBs))
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none) :
    Reaches onExit (pl.atomAddr langStartInternalAtom.id + 0x2e4#64)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbB ∗ StackBelow sp0 stackTail ∗
        segBStackScratch sp0 mask11 flags11 ∗ sigActionsOwn acts1 ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
        ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
        ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x390#64⌝ ∗
        ∃ₛ rbC : MachineRegs, ⌜langStartMidRegs rb rbC sp0 tp ∧ rbC.x0 = rb.x0 ∧ rbC.x8 = mainFnAddr⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbC ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
          ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗ ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
          ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗ rest) := by
  rcases hrbB with ⟨hspB, hx29B, hx19B, hx21B, hx22B, hx20B, hx27B, hsimdB⟩
  subst hspB
  obtain ⟨hsp0_8, hsp0_136, _⟩ := sp0_sig_align hsp0_al hsp0_152
  obtain ⟨_, hu24_al, hu32_al, _, _, _, _⟩ := unix_init_align_facts hunix_al hunix_bnd
  dsimp only [segBStackScratch]; simp only [sepConj_assoc]
  sym_steps 9; norm_regs
  have hm11 := merge_handler_act rbB.sp (pl.atomAddr signalHandlerAtomId) mask11
  refine Reaches.mono_pre (P' := ptsTo rbB.sp .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) mask11) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hm11); sep_frame; exact Entails.rfl) ?_
  have hset11_pre : rbB.sp ≠ 0#64 ∧ rbB.sp.toNat ≤ 2 ^ 64 - 152 ∧ True ∧
      ValidMuslSigactionSet (BitVec.truncate 32 11#64) (handlerActBytes (pl.atomAddr signalHandlerAtomId) mask11) :=
    ⟨hsp0_ne0, by omega, trivial, validMuslSigactionSet_handler _ _ (Or.inl rfl)⟩
  simp only [Nat.reducePow, Nat.reduceSub] at hset11_pre
  have hset11 : AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullFlatSpec pl dqThr .full thrByte acts1 (handlerActBytes (pl.atomAddr signalHandlerAtomId) mask11)) :=
    hsig_set acts1 _
  sym_call hset11; have hcs1 := hcs
  refine with_exists_left (by sep_frame; exact Entails.rfl) fun sa11 => ?_
  let acts2 := updateSigActions acts1 (BitVec.truncate 32 11#64) sa11
  have hacts2_7 : acts2 (BitVec.truncate 32 7#64) = {} :=
    (updateSigActions_ne acts1 sa11 (by decide)).trans hacts1_7
  have hacts2_6 : acts2 LINUX_SIGABRT = {} :=
    (updateSigActions_ne acts1 sa11 (by decide)).trans hacts1_6
  refine Reaches.bupd_left (Entails.trans (Q := ptsTo rbB.sp .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) mask11) ∗ ?_)
    (by sep_frame; exact Entails.rfl) (Entails.trans (sepConj_mono_left _
      (split_old_sigaction_buf rbB.sp _ (length_handlerActBytes _ _))) (bupd_frame_r _ _))) ?_
  rw [(handlerActBytes_slices (pl.atomAddr signalHandlerAtomId) mask11).1,
      (handlerActBytes_slices (pl.atomAddr signalHandlerAtomId) mask11).2]
  simp only [sepConj_assoc]; sym_steps 3; norm_regs
  have hq7_pre : ValidMuslSignum (BitVec.truncate 32 7#64) ∧ True ∧ rbB.sp ≠ 0#64 ∧ rbB.sp.toNat ≤ 2 ^ 64 - 152 :=
    ⟨validMuslSignum_of (Or.inr (Or.inr rfl)), trivial, hsp0_ne0, by omega⟩
  simp only [Nat.reducePow, Nat.reduceSub] at hq7_pre
  have hq7 : AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitFlatSpec acts2) :=
    hsig_q acts2
  sym_call hq7; have hcs2 := hcs
  rw [hacts2_7]
  have hsa7 := split_sa16 rbB.sp 0#64 ({} : SigAction).mask
  refine Reaches.mono_pre (P' := (ptsToU64 rbB.sp .full 0#64 ∗ ptsTo (rbB.sp + 8#64) .full (leBytes64 ({} : SigAction).mask)) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hsa7); sep_frame; exact Entails.rfl) ?_
  simp only [sepConj_assoc]; sym_steps 1; sym_branch hcbnz_sa7
  sym_steps 2; sym_branch hcbnz_need2
  sym_steps 9; norm_regs
  have hm7 := merge_handler_act rbB.sp (pl.atomAddr signalHandlerAtomId) ({} : SigAction).mask
  refine Reaches.mono_pre (P' := ptsTo rbB.sp .full (handlerActBytes (pl.atomAddr signalHandlerAtomId) ({} : SigAction).mask) ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hm7); sep_frame; exact Entails.rfl) ?_
  have hset7_pre : rbB.sp ≠ 0#64 ∧ rbB.sp.toNat ≤ 2 ^ 64 - 152 ∧ True ∧
      ValidMuslSigactionSet (BitVec.truncate 32 7#64) (handlerActBytes (pl.atomAddr signalHandlerAtomId) ({} : SigAction).mask) :=
    ⟨hsp0_ne0, by omega, trivial, validMuslSigactionSet_handler _ _ (Or.inr rfl)⟩
  simp only [Nat.reducePow, Nat.reduceSub] at hset7_pre
  have hset7 : AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullFlatSpec pl dqThr .full thrByte acts2 (handlerActBytes (pl.atomAddr signalHandlerAtomId) ({} : SigAction).mask)) :=
    hsig_set acts2 _
  sym_call hset7; have hcs3 := hcs
  refine with_exists_left (by sep_frame; exact Entails.rfl) fun sa7 => ?_
  have hacts3_6 : updateSigActions acts2 (BitVec.truncate 32 7#64) sa7 LINUX_SIGABRT = {} :=
    (updateSigActions_ne acts2 sa7 (by decide)).trans hacts2_6
  refine Reaches.mono_pre (P' := langStartSigActionsPost ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ (langStartSigActionsPost_intro
          (updateSigActions acts2 (BitVec.truncate 32 7#64) sa7) hacts3_6)); sep_frame; exact Entails.rfl) ?_
  refine uninit_of_ptsTo_left (addr := rbB.sp) (n := 152) (by sep_frame; exact Entails.rfl)
    (length_handlerActBytes _ _) ?_
  have hun160 : (ptsToUninit rbB.sp 152 ∗ ptsToUninit (rbB.sp + 152#64) 8) ⊢ ptsToUninit rbB.sp 160 := by
    rw [← ptsToUninit_add (addr := rbB.sp) (m := 152) (n := 8) (by decide)]; exact Entails.rfl
  refine Reaches.mono_pre (P' := ptsToUninit rbB.sp 160 ∗ ?_)
    (by refine Entails.trans ?_ (sepConj_mono_left _ hun160); sep_frame; exact Entails.rfl) ?_
  rw [hx19B, hx20B, hx21B, hx22B]
  sym_steps 1; simp only [resolve_unixGlobals pl 24, show (BitVec.ofInt 64 24) = 24#64 from rfl]
  have hu32_eq : unixGlobalsAddr pl + 32#64 = unixGlobalsAddr pl + 24#64 + 8#64 := by rw [BitVec.add_assoc]; rfl
  rw [hu32_eq] at hu32_al ⊢
  sym_steps 4; norm_regs; rw [← hu32_eq]
  refine with_regs_front (by sep_frame; exact Entails.rfl) fun rbC hrbC => ?_
  have hsimdC : RtSimdCalleeSaved rb rbC :=
    RtSimdCalleeSaved.step_cs (RtSimdCalleeSaved.step_cs
      (RtSimdCalleeSaved.step_cs (hsimdB.trans {}) hcs1 {}) hcs2 {}) hcs3 (by subst hrbC; exact {})
  have hpure : langStartMidRegs rb rbC rbB.sp tp ∧ rbC.x0 = rb.x0 ∧ rbC.x8 = mainFnAddr := by
    subst hrbC; exact ⟨⟨rfl, hx29B, rfl, rfl, rfl, rfl, hx27B, hsimdC⟩, rfl, rfl⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x390#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbC); sep_frame

set_option maxHeartbeats 400000 in
/-- Granularity-parameterized init segment (`+0x000 .. +0x390`) of `std::rt::lang_start_internal`. -/
theorem lang_start_init_reaches_at (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb : MachineRegs) (stackTail : Nat) (tp auxvPtr mainFnAddr : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 : Dfrac) (lseFlag thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (rest : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap_544 : 544 ≤ stackTail) (hw4 : rb.x4.truncate 32 = 0#32)
    (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64)
    (hvtab_al : (rb.x1 + 40#64).toNat % 8 = 0)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64) (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") calleeCtx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hpoll : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2))
    (hsignal : ∀ acts, AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts))
    (hsysconf : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc))
    (hsig_q : ∀ acts, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts))
    (hsig_set : ∀ acts actBs, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullSpec pl dqThr .full thrByte acts actBs))
    (hmake : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) calleeCtx
      (makeHandlerMainSpecAt vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs))
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none)
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none)
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + stackTail) ∗
        tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
        stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
        ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x390#64⌝ ∗
        ∃ₛ rbC : MachineRegs, ∃ₛ base : BitVec 64,
          ⌜langStartMidRegs rb rbC sp0 tp ∧ rbC.x0 = rb.x0 ∧ rbC.x8 = mainFnAddr ∧
            MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
            base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbC ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
          tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
          ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs ∗ rest) := by
  intro sp0
  apply Reaches.assert_pure (φ := 256 + stackTail ≤ rb.sp.toNat) (by dsimp only [StackBelow]; sep_frame); intro hsp_cap
  obtain ⟨hsp0_al, hsp0_ne0, _, hsp0_152⟩ := sp_sub256_facts hsp (by omega)
  refine Reaches.trans (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (lang_start_init_segA onExit pl calleeCtx rb stackTail tp dqLse dq1 dq2 lseFlag stdinBytes e1 e2 _
      hsp hcap_544 hw4 htls_al hunix_al hunix_bnd he1 he2 hcas8 hpoll hven_7c hven_b4)) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbA
  apply Reaches.pure_left; rintro ⟨hrbA, hx23A⟩
  refine Reaches.trans (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (lang_start_init_segB vg onExit pl calleeCtx rb rbA sp0 stackTail tp auxvPtr dqThr dqLibc dqAuxv thrByte auxPairs _
      hsp0_al hsp0_ne0 hsp0_152 hcap_544 hrbA hx23A hunix_al hunix_bnd haux_51 haux_nz haux_bnd
      hsignal hsysconf hsig_q hmake hven_248 hven_258 hven_290 hven_2d8)) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbB
  apply Reaches.exists_left; intro base; apply Reaches.exists_left; intro acts1
  apply Reaches.exists_left; intro mask11; apply Reaches.exists_left; intro flags11
  apply Reaches.pure_left; rintro ⟨hrbB, hbase_min, hbase_pg, hbase_lim, hacts1_7, hacts1_6⟩
  refine Reaches.trans (Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (lang_start_init_segC onExit pl calleeCtx rb rbB sp0 stackTail tp mainFnAddr acts1 mask11 flags11 dqThr dqVt thrByte _
      hsp0_al hsp0_ne0 hsp0_152 (by omega) hrbB hacts1_7 hacts1_6 hunix_al hunix_bnd hvtab_al hsig_q hsig_set
      hven_308 hven_318 hven_374)) fun _ => ?_
  apply Reaches.pure_left; rintro rfl; apply Reaches.exists_left; intro rbC
  apply Reaches.pure_left; rintro ⟨hrbC, hx0C, hx8C⟩
  have hpure : langStartMidRegs rb rbC sp0 tp ∧ rbC.x0 = rb.x0 ∧ rbC.x8 = mainFnAddr ∧
      MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT :=
    ⟨hrbC, hx0C, hx8C, hbase_min, hbase_pg, hbase_lim⟩
  refine Reaches.mono_pre ?_ (Reaches.refl onExit (pl.atomAddr langStartInternalAtom.id + 0x390#64) _)
  refine Entails.trans ?_ (sepExists_intro _ rbC)
  refine Entails.trans ?_ (sepExists_intro _ base); sep_frame

/-- Full init segment (`+0x000 .. +0x390`) of `std::rt::lang_start_internal` at `.gib64`. -/
theorem lang_start_init_reaches (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (rb : MachineRegs) (stackTail : Nat) (tp auxvPtr mainFnAddr : BitVec 64)
    (dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 : Dfrac) (lseFlag thrByte : BitVec 8)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry) (rest : SepProp)
    (hsp : rb.sp.toNat % 16 = 0) (hcap_544 : 544 ≤ stackTail) (hw4 : rb.x4.truncate 32 = 0#32)
    (htls_al : (tp + currentThreadIdTlsOff pl).toNat % 8 = 0)
    (hunix_al : (unixGlobalsAddr pl).toNat % 8 = 0) (hunix_bnd : (unixGlobalsAddr pl).toNat + 124 ≤ 2 ^ 64)
    (hvtab_al : (rb.x1 + 40#64).toNat % 8 = 0)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile) (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (haux_51 : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35)
    (haux_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64) (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hcas8 : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") calleeCtx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hpoll : AbiCallOk onExit (pl.symAddr "poll") calleeCtx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2))
    (hsignal : ∀ acts, AbiCallOk onExit (pl.symAddr "signal") calleeCtx (signalSpec pl dqThr thrByte acts))
    (hsysconf : AbiCallOk onExit (pl.symAddr "sysconf") calleeCtx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc))
    (hsig_q : ∀ acts, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx (sigactionQueryOldOwnUninitSpec acts))
    (hsig_set : ∀ acts actBs, AbiCallOk onExit (pl.symAddr "sigaction") calleeCtx
      (sigactionSetNullSpec pl dqThr .full thrByte acts actBs))
    (hmake : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) calleeCtx
      (makeHandlerMainSpec pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs))
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none)
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none)
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none) :
    let sp0 := rb.sp - 256#64
    Reaches onExit (pl.atomAddr langStartInternalAtom.id)
      (CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + stackTail) ∗
        tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗ ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
        ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
        stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
        ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlots 2 ∗ rest)
      (fun pc' => ⌜pc' = pl.atomAddr langStartInternalAtom.id + 0x390#64⌝ ∗
        ∃ₛ rbC : MachineRegs, ∃ₛ base : BitVec 64,
          ⌜langStartMidRegs rb rbC sp0 tp ∧ rbC.x0 = rb.x0 ∧ rbC.x8 = mainFnAddr ∧
            MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
            base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          CodeAtomLoaded langStartInternalAtom pl ∗ calleeCtx ∗ regsOwn rbC ∗ StackBelow sp0 stackTail ∗
          ptsToUninit sp0 160 ∗ langStartSavedRegs sp0 rb ∗
          tpidrOwn .discarded tp ∗ ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ptsToU64 (rb.x1 + 40#64) dqVt mainFnAddr ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗ ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) .full rb.x2 ∗ ptsToU64 (unixGlobalsAddr pl + 32#64) .full rb.x3 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
          ErrnoOwn ∗ langStartSigActionsPost ∗ sigMaskOwn 0#64 ∗ altStackInstalled base auxPairs ∗ rest) := by
  intro sp0
  rw [← vaSlotsAt_gib64]
  exact lang_start_init_reaches_at .gib64 onExit pl calleeCtx rb stackTail tp auxvPtr mainFnAddr
    dqLse dqThr dqLibc dqAuxv dqVt dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2 rest
    hsp hcap_544 hw4 htls_al hunix_al hunix_bnd hvtab_al he1 he2 haux_51 haux_nz haux_bnd
    hcas8 hpoll hsignal hsysconf hsig_q hsig_set
    ((makeHandlerMainSpecAt_gib64 pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs).symm ▸ hmake)
    hven_7c hven_b4 hven_248 hven_258 hven_290 hven_2d8 hven_308 hven_318 hven_374

end VerifiedLibraries.RustStd
end
