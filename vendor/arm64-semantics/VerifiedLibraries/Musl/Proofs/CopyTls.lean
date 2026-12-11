/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.VDec.V2
import VerifiedLibraries.Musl.Generated.CopyTlsDecomp

/-!
# Musl `__copy_tls` Zero-`PT_TLS` Proof (`VerifiedLibraries.Musl.Proofs.CopyTls`)

Verifies `copy_tlsAtom` (`__copy_tls(mem)`) on the static zero-`PT_TLS` state where
`libc` (`__libc`) holds:
- `tls_head = 0#64` at `__libc + 0x10`,
- `tls_size = tlsSize` (`0xe0 ≤ tlsSize.toNat ≤ 0x150`) at `__libc + 0x18`,
- `tls_align = 8#64` at `__libc + 0x20`,
- `tls_cnt = 0#64` at `__libc + 0x28`.

Because `tls_head = 0#64`, `cbz x21` at `+0x40` jumps directly to `+0x7c` (with zero `memcpy`
dependency), stores `0#64` at `dtv = mem + (tlsSize - 8#64)`, stores `dtv` at `td + 0xc0` where
`td = Pure.copyTlsTd8 mem`, and returns `x0 = td` while splitting the `336`-byte `mem` buffer so
the `200`-byte thread descriptor `ptsTo td .full tdBs` is exposed directly for `__init_tp`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Musl

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink

/-- Prefix padding bytes `[mem, td)` (`pad = (Pure.copyTlsPad8 mem).toNat` bytes) preserved by
    `__copy_tls(mem)`. -/
def copyTlsPrefixBs (mem : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  memBs.take (Pure.copyTlsPad8 mem).toNat

/-- `200`-byte thread-descriptor slice `[td, td + 0xc8)` produced by `__copy_tls(mem)` on the
    zero-`PT_TLS` path (with `td->dtv = mem + (tlsSize - 8#64)` stored at `+0xc0`). -/
def copyTlsTdBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  AtomSep.Pure.writeSlice ((memBs.drop (Pure.copyTlsPad8 mem).toNat).take 200) 192
    (leBytes64 (mem + (tlsSize - 8#64)))

/-- Trailing bytes `[td + 0xc8, mem + 0x150)` (`336 - pad - 200` bytes, containing the zeroed DTV
    header at `mem + (tlsSize - 8#64)`) after `__copy_tls(mem)`. -/
def copyTlsSuffixBs (mem tlsSize : BitVec 64) (memBs : List (BitVec 8)) : List (BitVec 8) :=
  let pad := (Pure.copyTlsPad8 mem).toNat
  let gap := (tlsSize.toNat - 8) - (pad + 200)
  let r2 := (memBs.drop pad).drop 200
  r2.take gap ++ (leBytes64 0#64 ++ (r2.drop gap).drop 8)

/-- AAPCS64 contract for `__copy_tls(mem)` on the zero-`PT_TLS` static binary state. -/
@[expose] def copyTlsZeroSpec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) : AbiSpec where
  stackNeed := 48
  pre := fun rb =>
    ⌜rb.x0.toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      memBs.length = Pure.builtinTlsBytes ∧
      0xe0 ≤ tlsSize.toNat ∧
      tlsSize.toNat ≤ Pure.builtinTlsBytes ∧
      libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x18 16 = leBytes64 tlsSize ++ leBytes64 8#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64⌝ ∗
    ptsTo rb.x0 .full memBs ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs
  post := fun rb rb' =>
    let mem := rb.x0
    let pad := (Pure.copyTlsPad8 mem).toNat
    let td := Pure.copyTlsTd8 mem
    ⌜rb'.x0 = td ∧
      td.toNat + Pure.pthreadPrefixBytes ≤ 2 ^ 64 ∧
      (copyTlsPrefixBs mem memBs).length = pad ∧
      (copyTlsTdBs mem tlsSize memBs).length = Pure.pthreadPrefixBytes ∧
      (copyTlsSuffixBs mem tlsSize memBs).length =
        Pure.builtinTlsBytes - pad - Pure.pthreadPrefixBytes⌝ ∗
    ptsTo mem .full (copyTlsPrefixBs mem memBs) ∗
    ptsTo td .full (copyTlsTdBs mem tlsSize memBs) ∗
    ptsTo (td + 0xc8#64) .full (copyTlsSuffixBs mem tlsSize memBs) ∗
    ptsTo (pl.symAddr "__libc") libcDq libcBs

#derive_abi_frames copyTlsZeroSpec

private abbrev copyTlsZeroCallSpec (pl : LinkPlacement) (tlsSize : BitVec 64)
    (memBs : List (BitVec 8)) (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    AtomSep.ABI.V2.CallSpec :=
  .fn1 (stackNeed := 48)
    (pre := fun mem =>
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs).pre
        { AtomSep.Process.initMachineRegs 0#64 with x0 := mem })
    (post := fun mem ret =>
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs).post
        { AtomSep.Process.initMachineRegs 0#64 with x0 := mem }
        { AtomSep.Process.initMachineRegs 0#64 with x0 := ret })

/-- Call configuration for `copy_tlsAtom` on the call-free zero-`PT_TLS` path: disabling all direct
    callee signatures lets `liftFnAtom_sound` discharge the unreachable `memcpy` call site without
    requiring `AtomVeneersLoaded`. -/
private abbrev copyTlsNoCallCfg (pl : LinkPlacement) : VDec.V2.CallCfg where
  symAddr := fun
    | 0 => pl.symAddr "memcpy"
    | 1 => pl.symAddr "__libc"
    | _ => 0#64
  symSig? := fun _ => some (99, 99)
  maxCalleeStack := 0
  sretSyms := []
  flavor := .sysv
  retCount := 1

private theorem copyTls_lift_noCalls {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tlsSize : BitVec 64}
    {memBs : List (BitVec 8)} {libcDq : Dfrac} {libcBs : List (BitVec 8)}
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl)
    (hok : VDec.V2.FnV2Ok onExit (copyTlsNoCallCfg pl) emp
      Generated.CopyTlsDecomp.muslCopyTlsIR
      (copyTlsZeroCallSpec pl tlsSize memBs libcDq libcBs)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  let cfg := copyTlsNoCallCfg pl
  let spec := copyTlsZeroCallSpec pl tlsSize memBs libcDq libcBs
  let irSpec : VDec.IR.IRCallSpec :=
    { pre := fun args => ⌜VDec.V2.ArgsMatchSig spec.sig args⌝ ∗ spec.pre (VDec.V2.abiValsOfVals args)
      post := fun args rv =>
        if cfg.validRets rv then spec.post (VDec.V2.abiValsOfVals args) (VDec.V2.abiValsOfVals rv)
        else ∃ₛ R : SepProp, R }
  have hnoCall : ∀ {symId irSpec},
      (VDec.V2.v2CalleeEnv onExit cfg).hasCall symId irSpec → False := by
    rintro _ _ ⟨_, _, _, hsig, hfits, _⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsig
    unfold AtomSep.ABI.V2.CallSig.fitsCall at hfits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfits; omega
  have hcallees : VDec.Lift.CalleeAbiEnv onExit copy_tlsAtom pl ctx 0
      Generated.CopyTlsDecomp.muslCopyTlsMachCFG.symSigs (VDec.V2.v2CalleeEnv onExit cfg) [] .sysv :=
    { call26_ok := fun _ _ _ _ _ _ _ _ h => (hnoCall h).elim
      symAddr_ok := fun symId tgt _ _ hsig => by
        rcases symId with _ | _ | symId <;>
          simp [VDec.V2.v2CalleeEnv, cfg, Generated.CopyTlsDecomp.muslCopyTlsMachCFG,
            LinkPlacement.targetBase] at hsig ⊢
        · rcases hsig with ⟨rfl, _, _⟩; rfl
        · rcases hsig with ⟨rfl, _, _⟩; rfl
      selfCall_ok := fun _ _ _ _ _ h => (hnoCall h).elim }
  have hbridge : VDec.Lift.FnAbiBridge Generated.CopyTlsDecomp.muslCopyTlsHints
      Generated.CopyTlsDecomp.muslCopyTlsHints.blockIns[0]!
      irSpec (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) .sysv := by
    have hssa : (Generated.CopyTlsDecomp.muslCopyTlsHints.blockIns[0]!).ssaLocs =
        [(.gpr 0#5, .i64)] := rfl
    have hrr : Generated.CopyTlsDecomp.muslCopyTlsHints.retRegs = [(.gpr 0#5, .i64)] := rfl
    refine { stackEq := rfl, pre_ok := fun rb0 => ?_, post_ok := fun rb0 rb' args retVals _ hvm hret => ?_ }
    · rw [hssa]
      refine Entails.trans (pure_sepConj_intro_left ⟨rfl, trivial⟩
        (pure_sepConj_intro_left ⟨trivial, trivial⟩ Entails.rfl))
        (sepExists_intro (fun a => ⌜VDec.Lift.valsMatchEntryLocs rb0 [(.gpr 0#5, .i64)] a⌝ ∗ irSpec.pre a)
          [.i64 rb0.x0])
    · rw [hssa] at hvm; rw [hrr] at hret
      match args, retVals with
      | [.i64 w0], [.i64 wr0] =>
        obtain ⟨hw0, _⟩ := hvm; obtain ⟨hwr0, _⟩ := hret
        have hw0' : w0 = rb0.x0 := hw0.symm; have hwr0' : wr0 = rb'.x0 := hwr0.symm
        subst hw0'; subst hwr0'; exact Entails.rfl
      | [], _ | .i32 _ :: _, _ | .v128 _ :: _, _ | .flags _ :: _, _
      | .i64 _ :: _ :: _, _ => simp [VDec.Lift.valsMatchEntryLocs] at hvm
      | [.i64 _], [] | [.i64 _], .i32 _ :: _ | [.i64 _], .v128 _ :: _
      | [.i64 _], .flags _ :: _ | [.i64 _], .i64 _ :: _ :: _ =>
        simp [VDec.Lift.valsMatchRetRegs, Generated.CopyTlsDecomp.muslCopyTlsHints] at hret
  have hirOk : VDec.IR.IRFnOk Generated.CopyTlsDecomp.muslCopyTlsIR
      (VDec.V2.v2CalleeEnv onExit cfg) irSpec := by
    intro allocaBase args
    have hall : Generated.CopyTlsDecomp.muslCopyTlsIR.allocas = [] := rfl
    rw [hall]; dsimp only [irSpec, VDec.IR.allocasUninit]; rw [sepConj_emp]
    refine VDec.IR.IRReaches.pure_left fun hmatch => ?_
    have hwp := hok allocaBase args (fun _ _ h => by rw [hall] at h; cases h) hmatch
    rw [hall] at hwp; dsimp only [VDec.IR.allocasUninit] at hwp
    rw [emp_sepConj, sepConj_emp] at hwp
    have hir := VDec.V2.wpBlock_sound hwp
    rw [hall, List.isEmpty_nil] at hir
    exact VDec.IR.IRReaches.mono_posts (fun _ => by simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl)
      (fun _ => by simp only [sepConj_emp]; exact Entails.rfl) hir
  exact VDec.Lift.liftFnAtom_sound copy_tlsAtom Generated.CopyTlsDecomp.muslCopyTlsMachCFG
    Generated.CopyTlsDecomp.muslCopyTlsHints Generated.CopyTlsDecomp.muslCopyTlsIR
    (VDec.V2.v2CalleeEnv onExit cfg) irSpec (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs)
    Generated.CopyTlsDecomp.muslCopyTlsHints.blockIns[0]!
    hcode Generated.CopyTlsDecomp.muslCopyTls_decompiled
    Generated.CopyTlsDecomp.muslCopyTls_all64 rfl hcallees hbridge hirOk
    VDec.V2.v2CalleeEnv_calleeAddrOk

private theorem copyTls_dtv_addr (mem tlsSize : BitVec 64) (hlo : 0xe0 ≤ tlsSize.toNat) :
    (Pure.copyTlsTd8 mem + 0xc8#64) +
      BitVec.ofNat 64 ((tlsSize.toNat - 8) - ((Pure.copyTlsPad8 mem).toNat + 200)) =
      mem + (tlsSize - 8#64) := by
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  have htd : mem + BitVec.ofNat 64 (Pure.copyTlsPad8 mem).toNat = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsub : tlsSize - 8#64 = BitVec.ofNat 64 (tlsSize.toNat - 8) := by
    have hlt := tlsSize.isLt
    have hsub_lt : tlsSize.toNat - 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
    have heq : BitVec.ofNat 64 (tlsSize.toNat - 8) + 8#64 = tlsSize := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsub_lt]
      have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
      rw [h8, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt]
    conv => lhs; rw [← heq]
    exact BitVec.add_sub_cancel _ _
  rw [← htd, hsub]
  have hc8 : (0xc8#64 : BitVec 64) = BitVec.ofNat 64 200 := rfl
  rw [hc8, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
    show (Pure.copyTlsPad8 mem).toNat + (200 + (tlsSize.toNat - 8 - ((Pure.copyTlsPad8 mem).toNat + 200))) =
      tlsSize.toNat - 8 by omega]

private theorem ptsTo_focus_ro_pair {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off : Nat} {a b : BitVec 64} (hbound : off + 16 ≤ bs.length)
    (hread : AtomSep.Pure.readSlice bs off 16 = leBytes64 a ++ leBytes64 b) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 off) dq (leBytes64 a) ∗
      ptsTo ((base + BitVec.ofNat 64 off) + 8#64) dq (leBytes64 b) ∗
      (ptsTo (base + BitVec.ofNat 64 off) dq (leBytes64 a) ∗
        ptsTo ((base + BitVec.ofNat 64 off) + 8#64) dq (leBytes64 b) -∗ ptsTo base dq bs) := by
  have h1 := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wand (base := base) (dq := dq) (off := off) (len := 16) hbound
  have heq : (bs.drop off).take 16 = leBytes64 a ++ leBytes64 b := hread
  rw [heq, ptsTo_append (by rw [length_leBytes64, length_leBytes64]; decide), length_leBytes64] at h1
  simpa only [sepConj_assoc] using h1

private theorem ptsTo_split3_copyTls {mem : BitVec 64} {memBs : List (BitVec 8)}
    (hlen : memBs.length = Pure.builtinTlsBytes) :
    let pad := (Pure.copyTlsPad8 mem).toNat
    ptsTo mem .full memBs ⊢
      ptsTo mem .full (memBs.take pad) ∗
      ptsTo (Pure.copyTlsTd8 mem) .full ((memBs.drop pad).take 200) ∗
      ptsTo (Pure.copyTlsTd8 mem + 0xc8#64) .full ((memBs.drop pad).drop 200) := by
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hpad : (Pure.copyTlsPad8 mem).toNat < 8 := Pure.copyTlsPad8_toNat_lt mem
  let pad := (Pure.copyTlsPad8 mem).toNat
  have htd : mem + BitVec.ofNat 64 pad = Pure.copyTlsTd8 mem := by
    unfold Pure.copyTlsTd8; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have htl1 : (memBs.take pad).length = pad := List.length_take_of_le (by omega)
  have htl2 : ((memBs.drop pad).take 200).length = 200 := List.length_take_of_le (by rw [List.length_drop]; omega)
  have hdl2 : ((memBs.drop pad).drop 200).length = 336 - pad - 200 := by rw [List.length_drop, List.length_drop]; omega
  apply Entails.of_eq
  conv => lhs; rw [show memBs = memBs.take pad ++ ((memBs.drop pad).take 200 ++ (memBs.drop pad).drop 200) by
    rw [List.take_append_drop, List.take_append_drop]]
  rw [ptsTo_append (by rw [htl1, List.length_append, htl2, hdl2]; omega), htl1, htd,
    ptsTo_append (by rw [htl2, hdl2]; omega), htl2]

private theorem ptsTo_focus_writeSlice {base : BitVec 64} {bs : List (BitVec 8)}
    {off len : Nat} (hbound : off + len ≤ bs.length) :
    ptsTo base .full bs ⊢
      ∃ₛ oldBs : List (BitVec 8), ⌜oldBs.length = len⌝ ∗
        ptsTo (base + BitVec.ofNat 64 off) .full oldBs ∗
        (∀ₛ bs' : List (BitVec 8), ⌜bs'.length = len⌝ -∗
          ptsTo (base + BitVec.ofNat 64 off) .full bs' -∗
          ptsTo base .full (AtomSep.Pure.writeSlice bs off bs')) := by
  have h1 := AtomSep.IPM.EnvsEntails.ptsTo_focus_wand
    (base := base) (bs := bs) (off := off) (len := len) (endOff := off + len) rfl hbound
  refine Entails.trans h1 (Entails.trans ?_ (sepExists_intro _ ((bs.drop off).take len)))
  refine pure_sepConj_intro_left (List.length_take_of_le (by rw [List.length_drop]; omega))
    (sepConj_mono_right _ (sepForall_intro fun bs' => Entails.trans (sepForall_elim _ bs') (sepImp_intro ?_)))
  rw [sepConj_comm]
  refine pure_sepConj_elim_left fun hbs' => ?_
  rw [show AtomSep.Pure.writeSlice bs off bs' = bs.take off ++ bs' ++ bs.drop (off + len) by
    unfold AtomSep.Pure.writeSlice; rw [hbs']]
  rw [← sepConj_emp (⌜bs'.length = len⌝ -∗ _)]
  exact Entails.trans (sepConj_mono_right _ (pure_intro hbs')) (sepImp_mp _ _)

/-- General `copy_tlsAtom` zero-`PT_TLS` contract parameterized over any persistent context `ctx`. -/
theorem copy_tls_zero_ok_of_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded copy_tlsAtom pl) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id) ctx
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  refine copyTls_lift_noCalls hcode ?_
  v2_start
  iUnfold [copyTlsZeroSpec]
  iDestruct H as %hpre
  rcases hpre with ⟨hmem_bound, hmem_len, htls_lo, htls_hi, hlibc_len, hlibc16, hlibc24, hlibc40⟩
  have hlibc_len' : libcBs.length = 104 := hlibc_len
  have h336 : Pure.builtinTlsBytes = 336 := rfl
  have hc8 : Pure.pthreadPrefixBytes = 200 := rfl
  have ⟨hpad_lt, htd_toNat, htd_end_le, _, _⟩ := Pure.copyTls_builtin_bounds hmem_bound
  -- Block 0: load `__libc` fields (`tls_size`, `tls_align`, `tls_cnt`, `tls_head`)
  wp_steps
  iDestruct (ptsTo_focus_ro_pair (base := pl.symAddr "__libc") (dq := libcDq)
    (off := 24) (by omega) hlibc24) as [hL24 hL32 hBackPair]
  wp_steps
  iCombine hL24 hL32 as hPair
  iApplyWand hBackPair hPair as H11
  iFocusRo H11 at 40, 8 as [hL40 hBack40]
  wp_steps
  iApplyWand hBack40 hL40 as H11
  iFocusRo H11 at 16, 8 as [hL16 hBack16]
  wp_steps
  iApplyWand hBack16 hL16 as H11
  -- Simplify loaded `__libc` words and branch on `tls_head = 0#64`
  rw [show (libcBs.drop 40).take 8 = leBytes64 0#64 from hlibc40,
      show (libcBs.drop 16).take 8 = leBytes64 0#64 from hlibc16]
  wp_steps
  wp_branch hbr
  · -- True branch (`tls_head = 0#64`): Block 4 stores `0#64` at `dtv` and `dtv` at `td + 0xc0`
    let pad := (Pure.copyTlsPad8 a0).toNat
    let gap := (tlsSize.toNat - 8) - (pad + 200)
    have hdtv_eq : (a0 + tlsSize) + (~~~(0#64 : BitVec 64) <<< 3) = a0 + (tlsSize - 8#64) := by
      rw [show (~~~(0#64 : BitVec 64) <<< 3) = -8#64 by decide, BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    have htd_eq : a0 + ((8#64 - 1#64) &&& (0xffffffffffffff38#64 - a0)) = Pure.copyTlsTd8 a0 := by
      rw [show (8#64 - 1#64 : BitVec 64) = 7#64 from rfl,
          show (0xffffffffffffff38#64 : BitVec 64) = -0xc8#64 from rfl, BitVec.and_comm]; rfl
    have hgap_le : gap + 8 ≤ ((memBs.drop pad).drop 200).length := by
      rw [List.length_drop, List.length_drop]; omega
    have htd0_len : ((memBs.drop pad).take 200).length = 200 :=
      List.length_take_of_le (by rw [List.length_drop]; omega)
    iDestruct (ptsTo_split3_copyTls hmem_len) as [hPre hTd hSuf]
    iDestruct (ptsTo_focus_writeSlice (base := Pure.copyTlsTd8 a0 + 0xc8#64) (off := gap) (len := 8)
      hgap_le) as ⟨dtv0, %hdtv0_len, hDtv, hBackSuf⟩
    iDestruct (ptsTo_focus_writeSlice (base := Pure.copyTlsTd8 a0) (off := 192) (len := 8)
      (by rw [htd0_len]; decide)) as ⟨tdDtv0, %htdDtv0_len, hTdDtv, hBackTd⟩
    rw [hdtv_eq, htd_eq, copyTls_dtv_addr a0 tlsSize htls_lo]
    wp_steps
    iSpecialize hBackSuf with (leBytes64 0#64)
    iSpecialize hBackSuf with %(length_leBytes64 0#64)
    iApplyWand hBackSuf hDtv as hSuf
    iSpecialize hBackTd with (leBytes64 (a0 + (tlsSize - 8#64)))
    iSpecialize hBackTd with %(length_leBytes64 _)
    iApplyWand hBackTd hTdDtv as hTd
    have hfold_suf :
        AtomSep.Pure.writeSlice ((memBs.drop pad).drop 200) gap (leBytes64 0#64) =
          copyTlsSuffixBs a0 tlsSize memBs := by
      have hws : ∀ (r : List (BitVec 8)) (g : Nat),
          AtomSep.Pure.writeSlice r g (leBytes64 0#64) =
            r.take g ++ (leBytes64 0#64 ++ (r.drop g).drop 8) := fun r g => by
        unfold AtomSep.Pure.writeSlice; rw [length_leBytes64, List.append_assoc, List.drop_drop, Nat.add_comm]
      exact hws _ _
    rw [hfold_suf]
    wp_ret_raw
    rw [sepConj_emp]
    iSplitL []
    · iPureIntro
      refine ⟨trivial, by omega, ?_, ?_, ?_⟩
      · unfold copyTlsPrefixBs; exact List.length_take_of_le (by omega)
      · unfold copyTlsTdBs
        rw [AtomSep.Pure.writeSlice_length (by rw [htd0_len, length_leBytes64]; decide)]; exact htd0_len
      · unfold copyTlsSuffixBs
        rw [List.length_append, List.length_append, length_leBytes64,
          List.length_take_of_le (by rw [List.length_drop, List.length_drop]; omega),
          List.length_drop, List.length_drop, List.length_drop, List.length_drop]; omega
    · iFrame
  · simp at hbr

/-- Concrete `copy_tlsAtom` zero-`PT_TLS` contract. -/
theorem copy_tls_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr copy_tlsAtom.id)
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) :=
  copy_tls_zero_ok_of_ctx onExit pl (CodeAtomLoaded copy_tlsAtom pl)
    tlsSize memBs libcDq libcBs Entails.rfl

@[fn_spec "__copy_tls"]
theorem copy_tls_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tlsSize : BitVec 64) (memBs : List (BitVec 8))
    (libcDq : Dfrac) (libcBs : List (BitVec 8))
    (hsym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id) :
    AbiCallOk onExit (pl.symAddr "__copy_tls")
      (CodeAtomLoaded copy_tlsAtom pl)
      (copyTlsZeroSpec pl tlsSize memBs libcDq libcBs) := by
  rw [hsym]
  exact copy_tls_zero_atom_ok onExit pl tlsSize memBs libcDq libcBs

end VerifiedLibraries.Musl

end
