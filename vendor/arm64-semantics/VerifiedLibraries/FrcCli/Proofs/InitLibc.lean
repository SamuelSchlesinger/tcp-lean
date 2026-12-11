/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.RuntimeDeps
public import VerifiedLibraries.Musl.Proofs.InitLibc
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail
public import VerifiedLibraries.Mallocng.Proofs.Deps

/-!
# Hybrid `FrcCli` `__init_libc` Proof (`VerifiedLibraries.FrcCli.Proofs.InitLibc`)

Verifies Zig-compiled `init_libcAtom` (`105` instructions, `stackNeed = 448 = 384 + 64`) linked
against Rust `libc.a`'s `memsetAtom` (`MuslRust.memsetUninitSpec`, `stackNeed = 0`) and Zig CRT's
`__init_tls` / `__init_ssp`, freezing `LibcPostInitCtx` and assembling `MallocngLibcAuxvCtx` directly
from `ExecveStackLayout`.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-! ## 1. Placement, Context, Globals, & `frcInitLibcSpec` -/

/-- Pure symbol-resolution, veneer-absence, and `.bss` address-bound side conditions for
    `__init_libc` and its callees in `libfrc_cli_runtime.a`. Every field defaults to `by decide`. -/
structure FrcInitLibcPlacement (pl : LinkPlacement) : Prop where
  init_libc_sym : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtom.id := by decide
  memset_sym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  ven_memset : pl.veneerAt init_libcAtom.id 0x20 = none := by decide
  init_tls_sym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id := by decide
  ven_init_tls : pl.veneerAt init_libcAtom.id 0xd8 = none := by decide
  copy_tls_sym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id := by decide
  ven_copy_tls : pl.veneerAt init_tlsAtom.id 0x178 = none := by decide
  init_tp_sym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id := by decide
  ven_init_tp : pl.veneerAt init_tlsAtom.id 0x17c = none := by decide
  set_tp_sym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id := by decide
  ven_set_tp : pl.veneerAt init_tpAtom.id 0x0c = none := by decide
  init_ssp_sym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id := by decide
  ndef_init_ssp : pl.undefWeak "__init_ssp" = false := by decide
  ven_init_ssp : pl.veneerAt init_libcAtom.id 0xe0 = none := by decide
  environ_sym : pl.symAddr "__environ" = pl.atomAddr environAtom.id := by decide
  libc_sym : pl.symAddr "__libc" = pl.atomAddr libcAtom.id := by decide
  hwcap_sym : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtom.id := by decide
  sysinfo_sym : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtom.id := by decide
  progname_full_sym : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtom.id := by decide
  progname_sym : pl.symAddr "__progname" = pl.atomAddr prognameAtom.id := by decide
  default_stacksize_sym :
    pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtom.id := by decide
  libc_bound : (pl.atomAddr libcAtom.id).toNat + libcAtom.size ≤ 2 ^ 64 := by decide
  builtin_tls_bound :
    (pl.atomAddr builtin_tlsAtom.id).toNat + VerifiedLibraries.Musl.Pure.builtinTlsBytes ≤ 2 ^ 64 := by decide

/-- Persistent loaded-code and GOT context required by `FrcCli`'s `__init_libc` and its callees. -/
def FrcInitLibcCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded init_tlsAtom pl ∗
  CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗
  CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗
  GotSlotFrozen pl (.sym "_DYNAMIC" true)

instance instSepPersistentFrcInitLibcCtx (pl : LinkPlacement) :
    SepPersistent (FrcInitLibcCtx pl) := by
  unfold FrcInitLibcCtx
  infer_instance

/-- Initial writable `.data` and zero-initialized `.bss` globals consumed by `FrcCli`'s `__init_libc`
    (definitional alias for `VerifiedLibraries.Musl.initLibcGlobalsInit pl`). -/
abbrev FrcInitLibcGlobalsInit (pl : LinkPlacement) : SepProp :=
  VerifiedLibraries.Musl.initLibcGlobalsInit pl

/-- Non-TLS mutable globals retained after `__init_libc` once `struct __libc` fields `+0x02..0x04`,
    `+0x08..0x10`, and `+0x30..0x38` are frozen into `LibcPostInitCtx`. -/
def FrcInitLibcGlobalsPost (pl : LinkPlacement) : SepProp :=
  (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
  (∃ₛ environOut, ⌜environOut.length = environAtom.size⌝ ∗
    ptsTo (pl.symAddr "__environ") .full environOut) ∗
  (∃ₛ hwcapOut, ⌜hwcapOut.length = hwcapAtom.size⌝ ∗
    ptsTo (pl.symAddr "__hwcap") .full hwcapOut) ∗
  (∃ₛ sysinfoOut, ⌜sysinfoOut.length = sysinfoAtom.size⌝ ∗
    ptsTo (pl.symAddr "__sysinfo") .full sysinfoOut) ∗
  (∃ₛ progFullOut, ⌜progFullOut.length = progname_fullAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname_full") .full progFullOut) ∗
  (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname") .full progOut)

/-- AAPCS64 contract for `FrcCli`'s `__init_libc(envp, pn)` (`stackNeed = 448 = 384 + 64`) on a
    static binary with no `PT_TLS` program header (`∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32`),
    producing `ErrnoOwn`, frozen `MallocngLibcAuxvCtx`, and `FrcInitLibcGlobalsPost`. -/
def frcInitLibcSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 448
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
      phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    FrcInitLibcGlobalsInit pl ∗
    tpidrOwn .full oldTp
  post := fun _ _ =>
    VerifiedLibraries.Musl.ErrnoOwn ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    VerifiedLibraries.Mallocng.MallocngLibcAuxvCtx
      (pl.symAddr "__libc")
      (execveAuxvPtr sp0 inputs)
      (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
      (execveRandomAddr inputs)
      inputs.init.auxv.randomBytes
      0#8 ∗
    FrcInitLibcGlobalsPost pl

#derive_abi_frames frcInitLibcSpec

/-! ## 2. Assembling `MallocngLibcAuxvCtx` from `ExecveStackLayout` & `LibcPostInitCtx` -/

private theorem encodeAuxvPairs_length (pairs : List (BitVec 64 × BitVec 64)) :
    (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs).length = (pairs.length + 1) * 16 := by
  induction pairs with
  | nil => decide
  | cons p ps ih =>
    rcases p with ⟨k, v⟩
    simp only [VerifiedLibraries.MuslRust.encodeAuxvPairs, List.length_append,
      AtomSep.Pure.leBytes64_length, ih, List.length_cons]
    omega

private theorem execveAuxvPtr_bound {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) (hsp : sp0 = execveInitialSp inputs) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (execveAuxvPtr sp0 inputs).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    (execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 := by
  intro pairs
  have hb := execve_nat_bounds hv
  have htask : TASK_SIZE = 2 ^ 48 := rfl
  have hpairs_len : pairs.length = 18 + inputs.init.auxv.extra.length :=
    length_execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  have hextra_le : inputs.init.auxv.extra.length ≤ 6 := hv.2.1.1.extra_le
  have harg_le : 8 * (inputs.argv.length + inputs.envp.length) ≤ 128 * 1024 * 1024 := by
    have htot := hv.1.total
    have hceil := hv.2.1.2.size_ceil
    unfold argBytes argLimit STK_LIM ARG_MAX at htot
    unfold STACK_SIZE_MAX at hceil
    omega
  have hauxv_nat :
      (execveAuxvPtr sp0 inputs).toNat =
        execveInitialSpNat inputs + 8 * (inputs.argv.length + inputs.envp.length + 3) := by
    subst hsp
    unfold execveAuxvPtr
    rw [BitVec.toNat_add, hb.2.2.2.2.2.2.1, BitVec.toNat_ofNat]
    have hlt1 : 8 * (inputs.argv.length + inputs.envp.length + 3) < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨by omega, by omega⟩

private theorem execveStackLayout_encodeAuxvPairs_drop {sp0 : BitVec 64} {inputs : ProcessInputs}
    {phdrAddr : BitVec 64} {phnum : Nat} {entryAddr : BitVec 64}
    (hv : inputs.Valid) (hsp : sp0 = execveInitialSp inputs) :
    ∀ (rem k : Nat),
      k + rem = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length →
      ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ⊢
        ptsTo (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) .discarded
          (VerifiedLibraries.MuslRust.encodeAuxvPairs
            ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k)) := by
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let auxvPtr := execveAuxvPtr sp0 inputs
  let E := ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hbnd := (execveAuxvPtr_bound (phdrAddr := phdrAddr) (phnum := phnum)
    (entryAddr := entryAddr) hv hsp).1
  intro rem
  induction rem with
  | zero =>
    intro k hk_rem
    have hk_eq : k = pairs.length := by omega
    have hdrop : pairs.drop k = [] := by rw [hk_eq, List.drop_length]
    rw [hdrop, hk_eq]
    dsimp only [VerifiedLibraries.MuslRust.encodeAuxvPairs]
    have hnull :
        E ⊢ ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * pairs.length)) .discarded 0#64 ∗
          ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * pairs.length + 8)) .discarded 0#64 :=
      ExecveStackLayout.auxv_null_ptsTo
    dsimp only [ptsToU64] at hnull
    have haddr :
        (auxvPtr + BitVec.ofNat 64 (16 * pairs.length)) +
          BitVec.ofNat 64 (leBytes64 0#64).length =
          auxvPtr + BitVec.ofNat 64 (16 * pairs.length + 8) := by
      rw [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ptsTo_append (by decide), haddr]
    exact hnull
  | succ rem' ih =>
    intro k hk_rem
    have hk : k < pairs.length := by dsimp only [pairs]; omega
    have hdrop : pairs.drop k = pairs[k] :: pairs.drop (k + 1) := List.drop_eq_getElem_cons hk
    rw [hdrop]
    rcases he : pairs[k] with ⟨tag, val⟩
    dsimp only [VerifiedLibraries.MuslRust.encodeAuxvPairs]
    have hentry :
        E ⊢ ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (pairs[k]'hk).1 ∗
          ptsToU64 (auxvPtr + BitVec.ofNat 64 (16 * k + 8)) .discarded (pairs[k]'hk).2 :=
      ExecveStackLayout.auxv_entry_ptsTo hk
    rw [he] at hentry
    dsimp only [ptsToU64] at hentry
    have haddr8 :
        (auxvPtr + BitVec.ofNat 64 (16 * k)) + BitVec.ofNat 64 (leBytes64 tag).length =
          auxvPtr + BitVec.ofNat 64 (16 * k + 8) := by
      rw [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp16 :
        E ⊢ ptsTo (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (leBytes64 tag ++ leBytes64 val) := by
      rw [ptsTo_append (by rw [AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide),
        haddr8]
      exact hentry
    have htail := ih (k + 1) (by omega)
    have hcomb :
        E ⊢ ptsTo (auxvPtr + BitVec.ofNat 64 (16 * k)) .discarded (leBytes64 tag ++ leBytes64 val) ∗
          ptsTo (auxvPtr + BitVec.ofNat 64 (16 * (k + 1))) .discarded
            (VerifiedLibraries.MuslRust.encodeAuxvPairs (pairs.drop (k + 1))) :=
      Entails.trans (sepAnd_intro hp16 htail) (Entails.of_eq (pers_and_eq_sepConj _ _))
    have h16_len : (leBytes64 tag ++ leBytes64 val).length = 16 := by
      rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]
    have haddr16 :
        (auxvPtr + BitVec.ofNat 64 (16 * k)) +
          BitVec.ofNat 64 (leBytes64 tag ++ leBytes64 val).length =
          auxvPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
      rw [h16_len, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (auxvPtr + BitVec.ofNat 64 ·) (by omega)
    have htot_len :
        (leBytes64 tag ++ leBytes64 val).length +
          (VerifiedLibraries.MuslRust.encodeAuxvPairs (pairs.drop (k + 1))).length ≤ 2 ^ 64 := by
      rw [h16_len, encodeAuxvPairs_length, List.length_drop]
      dsimp only [pairs] at hbnd hk_rem ⊢
      omega
    rw [ptsTo_append htot_len, haddr16]
    exact hcomb

/-- Combine persistent `ExecveStackLayout` and `LibcPostInitCtx` into `MallocngLibcAuxvCtx`. -/
theorem mallocngLibcAuxvCtx_of_execve (libcAddr sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      VerifiedLibraries.MuslRust.LibcPostInitCtx libcAddr (execveAuxvPtr sp0 inputs) 0#8) ⊢
    (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
      VerifiedLibraries.Mallocng.MallocngLibcAuxvCtx
        libcAddr (execveAuxvPtr sp0 inputs) pairs
        (execveRandomAddr inputs) inputs.init.auxv.randomBytes 0#8) := by
  intro pairs
  let E := ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr
  have hvalid_dup : E ⊢ ⌜inputs.Valid ∧ sp0 = execveInitialSp inputs ∧ sp0.toNat % 16 = 0⌝ ∗ E :=
    Entails.trans (Entails.of_eq (pers_dup E)) (sepConj_mono_left E ExecveStackLayout.valid_and_sp)
  refine Entails.trans (sepConj_mono_left _ hvalid_dup) ?_
  rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun ⟨hv, hsp, _⟩ => ?_
  have hbnd := execveAuxvPtr_bound (phdrAddr := phdrAddr) (phnum := phnum)
    (entryAddr := entryAddr) hv hsp
  have htag_nz : ∀ p ∈ pairs, p.1 ≠ 0#64 :=
    execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1
  have htag_rand : ∀ p ∈ pairs, p.1 = 25#64 → p.2 = execveRandomAddr inputs := by
    have hpw := execveAuxvEntries_pairwise_tags phdrAddr 56 phnum entryAddr hv.2.1.1
    have hscan :=
      (scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    intro p hp hp1
    have hmem : (25#64, p.2) ∈ pairs := by
      rcases p with ⟨t, v⟩
      dsimp only at hp1
      subst hp1
      exact hp
    have h1 := scanAuxvPairs_of_mem_pairwise hpw hmem
    exact h1.symm.trans hscan
  have hauxv_pts :
      E ⊢ ptsTo (execveAuxvPtr sp0 inputs) .discarded
        (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs) := by
    have h0 := execveStackLayout_encodeAuxvPairs_drop (phdrAddr := phdrAddr) (phnum := phnum)
      (entryAddr := entryAddr) hv hsp pairs.length 0 (Nat.zero_add _)
    simpa [Nat.mul_zero, BitVec.add_zero, List.drop_zero] using h0
  have hrand_pts : E ⊢ ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
    ExecveStackLayout.random_ptsTo
  have he_all :
      E ⊢ E ∗
        ptsTo (execveAuxvPtr sp0 inputs) .discarded
          (VerifiedLibraries.MuslRust.encodeAuxvPairs pairs) ∗
        ptsTo (execveRandomAddr inputs) .discarded inputs.init.auxv.randomBytes :=
    Entails.trans (Entails.of_eq (pers_dup E))
      (sepConj_mono_right E
        (Entails.trans (Entails.of_eq (pers_dup E)) (sepConj_mono hauxv_pts hrand_pts)))
  unfold VerifiedLibraries.Mallocng.MallocngLibcAuxvCtx
  refine Entails.trans (sepConj_mono_left _ he_all) ?_
  have hpure :
      (∀ p ∈ pairs, p.1 ≠ 0#64) ∧
      (∀ p ∈ pairs, p.1 = 25#64 → p.2 = execveRandomAddr inputs) ∧
      (execveAuxvPtr sp0 inputs).toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
      inputs.init.auxv.randomBytes.length = 16 ∧
      (execveRandomAddr inputs).toNat + 16 ≤ 2 ^ 64 :=
    ⟨htag_nz, htag_rand, hbnd.1, hv.2.1.1.random16, hbnd.2⟩
  refine Entails.trans ?_ (sepConj_mono_right E (pure_sepConj_intro_left hpure Entails.rfl))
  sep_perm

/-! ## 3. Byte-Slice, Auxiliary-Table, & Frame Helpers for Zig `init_libcAtom` -/

private theorem replicate_zero_flatMap_leBytes64 (n : Nat) :
    (List.replicate n 0#64).flatMap leBytes64 = List.replicate (8 * n) 0#8 := by
  have hz : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, hz, ih]
    rfl

private theorem initAuxTable_flatMap_leBytes64 :
    VerifiedLibraries.Musl.Pure.initAuxTable.flatMap leBytes64 = List.replicate 304 0#8 :=
  replicate_zero_flatMap_leBytes64 VerifiedLibraries.Musl.Pure.auxCnt

private theorem pure_scanAuxvPairs_eq_foldl (pairs : List (BitVec 64 × BitVec 64))
    (tbl : List (BitVec 64)) (tag : BitVec 64)
    (htbl : tbl.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (htag : tag.toNat < VerifiedLibraries.Musl.Pure.auxCnt) :
    (VerifiedLibraries.Musl.Pure.scanAuxvPairs pairs tbl)[tag.toNat]'(by simp [htbl, htag]) =
      pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) (tbl[tag.toNat]'(by omega)) := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    simp only [VerifiedLibraries.Musl.Pure.scanAuxvPairs_cons, List.foldl_cons]
    have hlen' :
        (VerifiedLibraries.Musl.Pure.updateAuxSlot tbl p.1 p.2).length =
          VerifiedLibraries.Musl.Pure.auxCnt := by
      simp [htbl]
    rw [ih (VerifiedLibraries.Musl.Pure.updateAuxSlot tbl p.1 p.2) hlen']; congr 1
    by_cases heq : p.1 == tag
    · have hp : p.1 = tag := beq_iff_eq.mp heq; subst hp; simp only [beq_self_eq_true, ↓reduceIte]
      exact VerifiedLibraries.Musl.Pure.updateAuxSlot_getElem_same htbl htag
    · simp only [Bool.not_eq_true] at heq
      have hne_bv : p.1 ≠ tag := beq_eq_false_iff_ne.mp heq
      have hne_nat : tag.toNat ≠ p.1.toNat := fun h => hne_bv (BitVec.eq_of_toNat_eq h.symm)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact VerifiedLibraries.Musl.Pure.updateAuxSlot_getElem_ne htbl htag hne_nat

private theorem pure_scanAuxvPairs_init_eq_process (pairs : List (BitVec 64 × BitVec 64))
    (tag : BitVec 64) (htag : tag.toNat < VerifiedLibraries.Musl.Pure.auxCnt) :
    (VerifiedLibraries.Musl.Pure.scanAuxvPairs pairs
      VerifiedLibraries.Musl.Pure.initAuxTable)[tag.toNat]'(by simp [htag]) =
      AtomSep.Process.scanAuxvPairs pairs tag := by
  rw [pure_scanAuxvPairs_eq_foldl pairs VerifiedLibraries.Musl.Pure.initAuxTable tag
    VerifiedLibraries.Musl.Pure.initAuxTable_length htag]
  have hz : VerifiedLibraries.Musl.Pure.initAuxTable[tag.toNat]'(by simp [htag]) = 0#64 := by
    simp [VerifiedLibraries.Musl.Pure.initAuxTable]
  rw [hz]; rfl

private abbrev FrcInitLibcFramePreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved { rb0 with sp := rb0.sp - 0x180#64, x19 := rb.x19, x20 := rb.x20 } rb

private theorem framePreserved_of_mk {rb0 rb : MachineRegs} (hf : FrcInitLibcFramePreserved rb0 rb)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x30 : BitVec 64}
    {pstate : PState} {fpsr : BitVec 32} :
    FrcInitLibcFramePreserved rb0
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        x19 x20 rb.x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 rb.x29 x30 rb.sp pstate fpsr
        (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5
          rb.simd.v6 rb.simd.v7 rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12
          rb.simd.v13 rb.simd.v14 rb.simd.v15 rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19
          rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23 rb.simd.v24 rb.simd.v25 rb.simd.v26
          rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)) :=
  ⟨rfl, rfl, hf.x21_eq, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq,
   hf.x28_eq, hf.x29_eq, hf.sp_eq, hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq,
   hf.d13_eq, hf.d14_eq, hf.d15_eq⟩

private theorem sp_frame_aux_bound {sp0 : BitVec 64} (hsp_bound : 384 ≤ sp0.toNat) :
    ((sp0 - 0x180#64) + 0x30#64).toNat + 304 ≤ 2 ^ 64 := by
  have hlt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have h180 : (0x180#64 : BitVec 64).toNat = 384 := by decide
  have h30 : (0x30#64 : BitVec 64).toNat = 48 := by decide
  have hsub : (sp0 - 0x180#64).toNat = sp0.toNat - 384 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h180]; exact hsp_bound), h180]
  have hadd : ((sp0 - 0x180#64) + 0x30#64).toNat = sp0.toNat - 384 + 48 := by
    rw [BitVec.toNat_add, hsub, h30, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sp_frame_aligned16 {sp0 : BitVec 64}
    (hsp0 : sp0.toNat % 16 = 0) (hsp_bound : 384 ≤ sp0.toNat) :
    (sp0 - 0x180#64).toNat % 16 = 0 := by
  have h180 : (0x180#64 : BitVec 64).toNat = 384 := by decide
  have hsub : (sp0 - 0x180#64).toNat = sp0.toNat - 384 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h180]; exact hsp_bound), h180]
  omega

private theorem zext64_bne_zero_ne_false {b : BitVec 8} (hb : b ≠ 0#8) :
    (b.zeroExtend 64 != 0#64) ≠ false := by
  intro hzero; rw [bne_eq_false_iff_eq] at hzero; apply hb; apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat hzero
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat ⊢
  have hlt : b.toNat < 256 := b.isLt; omega

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64}
    (htag : tag.toNat < VerifiedLibraries.Musl.Pure.auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have hlt : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hsh : tag.toNat <<< 3 = 8 * tag.toNat := by omega
  rw [hsh, Nat.mod_eq_of_lt (by omega)]

private theorem pack_frcInitLibcGlobalsPost (pl : LinkPlacement)
    {environBs hwcapBs sysinfoBs progFullBs progBs : List (BitVec 8)}
    (henv : environBs.length = environAtom.size)
    (hhw : hwcapBs.length = hwcapAtom.size)
    (hsys : sysinfoBs.length = sysinfoAtom.size)
    (hpf : progFullBs.length = progname_fullAtom.size)
    (hp : progBs.length = prognameAtom.size) :
    ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__environ") .full environBs ∗
      ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs) ⊢
      FrcInitLibcGlobalsPost pl := by
  unfold FrcInitLibcGlobalsPost
  exact sepConj_mono Entails.rfl
    (sepConj_mono (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_entails_exists_len henv)
      (sepConj_mono (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_entails_exists_len hhw)
        (sepConj_mono (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_entails_exists_len hsys)
          (sepConj_mono (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_entails_exists_len hpf)
            (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_entails_exists_len hp)))))

/-! ## 4. Tail (`0xd4..0x1a0`): `__init_tls`, `__init_ssp`, Non-SUID Check, & Freezing -/

private theorem init_libc_tail_at_0xd4
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs environBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : FrcInitLibcPlacement pl)
    (htls : AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
      (VerifiedLibraries.Musl.staticInitTlsSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
        .full (tblFinal.flatMap leBytes64) .discarded phdrBytes stackSzBs libcBs .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) VerifiedLibraries.Musl.dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hf : FrcInitLibcFramePreserved rb0 rb) (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_len : phdrBytes.length = 56 * phnum) (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (htbl_len : tblFinal.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (henv_len : environBs.length = environAtom.size) (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs))
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64)
    (hlibc48 : AtomSep.Pure.readSlice libcBs 0x30 8 = leBytes64 4096#64) :
    let sp' := rb0.sp - 0x180#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xd4#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow sp' 64 ∗
        ptsToUninit sp' 48 ∗ ptsTo (sp' + 0x30#64) .full (tblFinal.flatMap leBytes64) ∗
        ptsTo (sp' + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 448 ∗
        (frcInitLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp).post rb0 rb') := by
  intro sp'; unfold FrcInitLibcFramePreserved at hf
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have haux_len : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.flatMap_leBytes64_length, htbl_len]; rfl
  have haux_bnd : (sp' + 0x30#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [haux_len]; exact sp_frame_aux_bound hsp_bound
  have hphnum_toNat : (BitVec.ofNat 64 phnum).toNat = phnum := Nat.mod_eq_of_lt hphnum_lt
  have hw24 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 3) = phdrAddr
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.word64OfBytesLE_flatMap_leBytes64 tblFinal 3
      (by rw [htbl_len]; decide), htbl3]
  have hw32 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 4) = 56#64
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.word64OfBytesLE_flatMap_leBytes64 tblFinal 4
      (by rw [htbl_len]; decide), htbl4]
  have hw40 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 5) = BitVec.ofNat 64 phnum
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.word64OfBytesLE_flatMap_leBytes64 tblFinal 5
      (by rw [htbl_len]; decide), htbl5]
  have hven_tls : pl.veneerAt init_libcAtom.id 0xd8 = none := hpl.ven_init_tls
  have hndef_ssp : pl.undefWeak "__init_ssp" = false := hpl.ndef_init_ssp
  have hven_ssp : pl.veneerAt init_libcAtom.id 0xe0 = none := hpl.ven_init_ssp
  sym_step; rw [hsp_eq]
  have htls_pre :
      48 ≤ (tblFinal.flatMap leBytes64).length ∧
      (sp' + 0x30#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum ∧
      phdrBytes.length = 56 * (BitVec.ofNat 64 phnum).toNat ∧
      phdrAddr.toNat + 56 * (BitVec.ofNat 64 phnum).toNat ≤ 2 ^ 64 ∧
      (∀ i < (BitVec.ofNat 64 phnum).toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + VerifiedLibraries.Musl.Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧ libcBs.length = libcAtom.size ∧
      AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
      AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
      sysinfoBs.length = sysinfoAtom.size := by
    refine ⟨by omega, haux_bnd, hw24, hw32, hw40, ?_, ?_, ?_, hpl.builtin_tls_bound,
      hstack_len, hlibc_len, hlibc16, hlibc40, hsys_len⟩
    · rw [hphnum_toNat]; exact hphdr_len
    · rw [hphnum_toNat]; exact hphdr_bound
    · rw [hphnum_toNat]; exact hno_tls
  sym_call htls; sym_step; sym_call hssp; sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 88 16 =
      leBytes64 (tblFinal[11]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[12]'(by rw [htbl_len]; decide)) from
      VerifiedLibraries.MuslRust.InitLibcInternal.readSlice16_flatMap_leBytes64 tblFinal 11
        (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_uid]
  sym_steps 3
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 104 16 =
      leBytes64 (tblFinal[13]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[14]'(by rw [htbl_len]; decide)) from
      VerifiedLibraries.MuslRust.InitLibcInternal.readSlice16_flatMap_leBytes64 tblFinal 13
        (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_gid]
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 184 8 =
      leBytes64 (tblFinal[23]'(by rw [htbl_len]; decide)) from
      VerifiedLibraries.MuslRust.InitLibcInternal.readSlice_flatMap_leBytes64 tblFinal 23
        (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl_sec]
  sym_steps 4; dsimp only [sp']; sym_stack_free; rw [BitVec.sub_add_cancel]
  let libcMid := AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)
  let libcOut := AtomSep.Pure.writeSlice libcMid 0 [1#8]
  have hcsz : libcAtom.size = 104 := rfl
  have hmid_w : 0x18 + (leBytes64 0xe0#64 ++ leBytes64 8#64).length ≤ libcBs.length := by
    rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length,
      hlibc_len, hcsz]; decide
  have hmid_len : libcMid.length = 104 := by
    dsimp only [libcMid]
    rw [AtomSep.Pure.writeSlice_length hmid_w, hlibc_len, hcsz]
  have hout_w : 0 + ([1#8] : List (BitVec 8)).length ≤ libcMid.length := by
    rw [hmid_len]; decide
  have hout_len : libcOut.length = 104 := by
    dsimp only [libcOut]
    rw [AtomSep.Pure.writeSlice_length hout_w, hmid_len]
  have hout2 : AtomSep.Pure.readSlice libcOut 2 2 = [0#8, 0#8] := by
    dsimp only [libcOut, libcMid]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hout_w (Or.inr (by decide)),
      AtomSep.Pure.readSlice_writeSlice_disjoint hmid_w (Or.inl (by decide)), hlibc2]
  have hout8 : AtomSep.Pure.readSlice libcOut 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcOut, libcMid]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hout_w (Or.inr (by decide)),
      AtomSep.Pure.readSlice_writeSlice_disjoint hmid_w (Or.inl (by decide)), hlibc8]
  have hout48 : AtomSep.Pure.readSlice libcOut 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcOut, libcMid]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hout_w (Or.inr (by decide)),
      AtomSep.Pure.readSlice_writeSlice_disjoint hmid_w
        (Or.inr (by rw [List.length_append, AtomSep.Pure.leBytes64_length, AtomSep.Pure.leBytes64_length]; decide)),
      hlibc48]
  sym_ret
  have hfreeze :
      ptsTo (pl.symAddr "__libc") .full libcOut ⊢
        |==> VerifiedLibraries.MuslRust.LibcPostInitCtx
          (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) 0#8 :=
    VerifiedLibraries.MuslRust.InitLibcInternal.freeze_libcPostInitCtx
      (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) libcOut hout_len hout2 hout8 hout48
  have hglobals := pack_frcInitLibcGlobalsPost pl henv_len hhw_len hsys_len hpf_len hp_len
  let R_rest : SepProp :=
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    FrcInitLibcGlobalsPost pl
  refine Entails.trans ?_ (Entails.trans (sepConj_mono_left R_rest hfreeze)
    (Entails.trans (bupd_frame_r _ R_rest) ?_))
  · dsimp only [R_rest]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ hglobals))
    sep_cancel
  · apply bupd_mono
    dsimp only [R_rest]
    refine Entails.trans (by sep_perm :
      (VerifiedLibraries.MuslRust.LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) 0#8 ∗
        (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ FrcInitLibcGlobalsPost pl)) ⊢
      ((ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          VerifiedLibraries.MuslRust.LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) 0#8) ∗
        FrcInitLibcGlobalsPost pl)) ?_
    refine Entails.trans
      (sepConj_mono_left _
        (mallocngLibcAuxvCtx_of_execve (pl.symAddr "__libc") sp0 inputs phdrAddr phnum entryAddr))
      (by sep_cancel)

/-! ## 5. Basename Loop (`0x88..0xd0`), `auxv` Loop (`0x48..0x88`), & Prologue (`0x00..0x48`) -/

private theorem init_libc_basename_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx R : SepProp)
    [SepPersistent calleeCtx] (rb0 : MachineRegs) (rest : List (BitVec 8)) (rb : MachineRegs)
    (curPtr : BitVec 64) (progBs : List (BitVec 8)) (post : BitVec 64 → SepProp)
    (hf : FrcInitLibcFramePreserved rb0 rb) (hx8 : rb.x8 = Arm64.Obj.pageOf (pl.symAddr "__progname"))
    (hx9 : rb.x9 = curPtr) (hnn : 0#8 ∉ rest) (hp_len : progBs.length = prognameAtom.size)
    (hcont : ∀ (rb_out : MachineRegs) (progBs_out : List (BitVec 8)),
      FrcInitLibcFramePreserved rb0 rb_out → progBs_out.length = prognameAtom.size →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0xd4#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb_out ∗
          ptsTo (pl.symAddr "__progname") .full progBs_out ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xc0#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗
        ptsTo curPtr .discarded (rest ++ [0#8]) ∗ ptsTo (pl.symAddr "__progname") .full progBs ∗ R)
      post := by
  induction rest generalizing rb curPtr progBs with
  | nil =>
    simp only [List.nil_append]; sym_step; rw [hx9]; sym_steps 4
    apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_out
    refine Reaches.mono_pre ?_ (hcont rb_out progBs (framePreserved_of_mk hf) hp_len); sep_cancel
  | cons b rest' ih =>
    have hb_ne : b ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
    have hnn' : 0#8 ∉ rest' := fun h => hnn (List.mem_cons_of_mem b h)
    have _ : progBs.length = 8 := hp_len
    simp only [List.cons_append]
    refine Reaches.mono_pre
      (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _
          (VerifiedLibraries.MuslRust.InitLibcInternal.ptsTo_discarded_cons_split curPtr b (rest' ++ [0#8]))))) ?_
    sym_step; rw [hx9, hx8]; sym_steps 2
    sym_branch _hslash
    · sym_step; apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb1
      refine Reaches.mono_pre ?_
        (ih rb1 (curPtr + 1#64) (leBytes64 (curPtr + 1#64))
          (framePreserved_of_mk hf) rfl rfl hnn' (AtomSep.Pure.leBytes64_length _)); sep_cancel
    · sym_branch hzero
      · apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb1
        refine Reaches.mono_pre ?_
          (ih rb1 (curPtr + 1#64) progBs (framePreserved_of_mk hf) rfl rfl hnn' hp_len); sep_cancel
      · exact absurd hzero (zext64_bne_zero_ne_false hb_ne)

private theorem init_libc_at_0x88
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs environBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : FrcInitLibcPlacement pl)
    (htls : ∀ (libcBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
        (VerifiedLibraries.Musl.staticInitTlsSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full (tblFinal.flatMap leBytes64) .discarded phdrBytes stackSzBs libcBs' .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) VerifiedLibraries.Musl.dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hf : FrcInitLibcFramePreserved rb0 rb) (hx19 : rb.x19 = execveArgvStrBase inputs)
    (hphnum_lt : phnum < 2 ^ 64) (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (htbl_len : tblFinal.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (henv_len : environBs.length = environAtom.size) (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs))
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64) :
    let sp' := rb0.sp - 0x180#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x88#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow sp' 64 ∗
        ptsToUninit sp' 48 ∗ ptsTo (sp' + 0x30#64) .full (tblFinal.flatMap leBytes64) ∗
        ptsTo (sp' + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 448 ∗
        (frcInitLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp).post rb0 rb') := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.flatMap_leBytes64_length, htbl_len]; rfl
  have _ : libcBs.length = 104 := hlibc_len
  have _ : progFullBs.length = 8 := hpf_len
  have _ : progBs.length = 8 := hp_len
  refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers_exists
    (by sep_cancel) ExecveStackLayout.argv0_cstr_ptsTo fun s0 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hnn, hbase_nz⟩ => ?_
  have _hbase_beq : (execveArgvStrBase inputs == 0#64) = false := beq_eq_false_iff_ne.mpr hbase_nz
  have hrb_sp : rb = { rb with sp := sp' } := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq]
  have hf' : FrcInitLibcFramePreserved rb0 { rb with sp := sp' } := hrb_sp ▸ hf
  rw [hrb_sp, hx19]; sym_steps 3
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 48 8 =
      leBytes64 (tblFinal[6]'(by rw [htbl_len]; decide)) from
      VerifiedLibraries.MuslRust.InitLibcInternal.readSlice_flatMap_leBytes64 tblFinal 6
        (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl6]
  sym_steps 10
  let libcBs' := AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)
  have hcsz : libcAtom.size = 104 := rfl
  have hw48 : 48 + (leBytes64 4096#64).length ≤ libcBs.length := by
    rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide
  have hlibc'_len : libcBs'.length = libcAtom.size := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.writeSlice_length hw48, hlibc_len]
  have hlibc'2 : AtomSep.Pure.readSlice libcBs' 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw48 (Or.inl (by decide)), hlibc2]
  have hlibc'8 : AtomSep.Pure.readSlice libcBs' 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw48 (Or.inl (by decide)), hlibc8]
  have hlibc'16 : AtomSep.Pure.readSlice libcBs' 0x10 8 = leBytes64 0#64 := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw48 (Or.inl (by decide)), hlibc16]
  have hlibc'40 : AtomSep.Pure.readSlice libcBs' 0x28 8 = leBytes64 0#64 := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw48 (Or.inl (by decide)), hlibc40]
  have hlibc'48 : AtomSep.Pure.readSlice libcBs' 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcBs']
    have h8 : (leBytes64 4096#64).length = 8 := AtomSep.Pure.leBytes64_length _
    simpa [h8] using AtomSep.Pure.readSlice_writeSlice_same hw48
  apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_c0
  refine Reaches.mono_pre ?_
    (init_libc_basename_loop onExit pl calleeCtx
      (StackBelow sp' 64 ∗ ptsToUninit sp' 48 ∗
        ptsTo (sp' + 0x30#64) .full (tblFinal.flatMap leBytes64) ∗
        ptsTo (sp' + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs' ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 s0 rb_c0 (execveArgvStrBase inputs) (leBytes64 (execveArgvStrBase inputs)) _
      (framePreserved_of_mk hf') rfl rfl hnn (AtomSep.Pure.leBytes64_length _)
      (fun rb_d4 progBs_out hf_d4 hp_out =>
        Reaches.mono_pre (by sep_cancel)
          (init_libc_tail_at_0xd4 onExit pl calleeCtx rb0 rb_d4 sp0 inputs phdrAddr phnum entryAddr
            phdrBytes oldTp tblFinal stackSzBs environBs hwcapBs sysinfoBs
            (leBytes64 (execveArgvStrBase inputs)) progBs_out libcBs' hpl (htls libcBs') hssp
            hsp0 hsp_bound hf_d4 hphnum_lt hphdr_len hphdr_bound hno_tls htbl_len htbl3 htbl4 htbl5
            htbl_uid htbl_gid htbl_sec hstack_len henv_len hhw_len hsys_len
            (AtomSep.Pure.leBytes64_length _) hp_out hlibc'_len
            hlibc'2 hlibc'8 hlibc'16 hlibc'40 hlibc'48))); sep_cancel

private theorem init_libc_at_0x60
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs environBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : FrcInitLibcPlacement pl)
    (htls : ∀ (libcBs' sysinfoBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
        (VerifiedLibraries.Musl.staticInitTlsSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full (tblFinal.flatMap leBytes64) .discarded phdrBytes stackSzBs libcBs' .full sysinfoBs'))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) VerifiedLibraries.Musl.dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 384 ≤ rb0.sp.toNat)
    (hf : FrcInitLibcFramePreserved rb0 rb) (hx19 : rb.x19 = execveArgvStrBase inputs)
    (hphnum_lt : phnum < 2 ^ 64) (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (hno_tls : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)
    (htbl_len : tblFinal.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (henv_len : environBs.length = environAtom.size) (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs))
    (hlibc16 : AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64)
    (hlibc40 : AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64) :
    let sp' := rb0.sp - 0x180#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x60#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow sp' 64 ∗
        ptsToUninit sp' 48 ∗ ptsTo (sp' + 0x30#64) .full (tblFinal.flatMap leBytes64) ∗
        ptsTo (sp' + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 448 ∗
        (frcInitLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp).post rb0 rb') := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [VerifiedLibraries.MuslRust.InitLibcInternal.flatMap_leBytes64_length, htbl_len]; rfl
  have _ : hwcapBs.length = 8 := hhw_len
  have _ : sysinfoBs.length = 8 := hsys_len
  have hrb_sp : rb = { rb with sp := sp' } := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq]
  have hf' : FrcInitLibcFramePreserved rb0 { rb with sp := sp' } := hrb_sp ▸ hf
  rw [hrb_sp]; sym_steps 4; sym_branch _hsys
  · apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_88
    refine Reaches.mono_pre (by sep_cancel)
      (init_libc_at_0x88 onExit pl calleeCtx rb0 rb_88 sp0 inputs phdrAddr phnum entryAddr
        phdrBytes oldTp tblFinal stackSzBs environBs _ sysinfoBs progFullBs progBs libcBs
        hpl (fun libcBs' => htls libcBs' sysinfoBs) hssp hsp0 hsp_bound (framePreserved_of_mk hf')
        hx19 hphnum_lt hphdr_len hphdr_bound hno_tls htbl_len htbl3 htbl4 htbl5 htbl6 htbl_uid
        htbl_gid htbl_sec hstack_len henv_len (AtomSep.Pure.leBytes64_length _) hsys_len
        hpf_len hp_len hlibc_len hlibc2 hlibc8 hlibc16 hlibc40)
  · sym_steps 3; apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_88
    refine Reaches.mono_pre (by sep_cancel)
      (init_libc_at_0x88 onExit pl calleeCtx rb0 rb_88 sp0 inputs phdrAddr phnum entryAddr
        phdrBytes oldTp tblFinal stackSzBs environBs _ _ progFullBs progBs libcBs
        hpl (fun libcBs' => htls libcBs' _) hssp hsp0 hsp_bound (framePreserved_of_mk hf') hx19
        hphnum_lt hphdr_len hphdr_bound hno_tls htbl_len htbl3 htbl4 htbl5 htbl6 htbl_uid htbl_gid
        htbl_sec hstack_len henv_len (AtomSep.Pure.leBytes64_length _)
        (AtomSep.Pure.leBytes64_length _) hpf_len hp_len hlibc_len hlibc2 hlibc8 hlibc16 hlibc40)

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := VerifiedLibraries.Musl.Pure.scanAuxvPairs pairs
      VerifiedLibraries.Musl.Pure.initAuxTable
    tbl.length = VerifiedLibraries.Musl.Pure.auxCnt ∧
    tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧
    tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  rcases hscan with ⟨_, h3, h4, h5, h6, _, _, _, h11, h12, h13, h14, _, _, _, h23, _, _, _, _,
    huid_eq, hgid_eq, _⟩
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < VerifiedLibraries.Musl.Pure.auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem init_libc_auxv_step_body
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx R : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp' sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (k : Nat)
    (tbl : List (BitVec 64)) (post : BitVec 64 → SepProp)
    (hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    (htbl_len : tbl.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (hf : FrcInitLibcFramePreserved rb0 rb)
    (hx8 : rb.x8 = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).1)
    (hx9 : rb.x9 = sp' + 0x30#64) (hx19 : rb.x19 = execveArgvStrBase inputs)
    (hx20 : rb.x20 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)))
    (hcont : ∀ (rb_58 : MachineRegs), FrcInitLibcFramePreserved rb0 rb_58 →
      rb_58.x9 = sp' + 0x30#64 → rb_58.x19 = execveArgvStrBase inputs →
      rb_58.x20 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)) →
      let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x58#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb_58 ∗
          ptsTo (sp' + 0x30#64) .full
            ((VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2).flatMap leBytes64) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x48#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗
        ptsTo (sp' + 0x30#64) .full (tbl.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
  sym_step; rw [hx8, hx9, hx19, hx20]; sym_branch hhi
  · have hnot_lt : ¬ e.1.toNat < VerifiedLibraries.Musl.Pure.auxCnt :=
      mt (VerifiedLibraries.Musl.Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mpr
        (BitVec.not_le.mpr (of_decide_eq_true hhi))
    have hupd : VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2 = tbl := by
      simp [VerifiedLibraries.Musl.Pure.updateAuxSlot, hnot_lt]
    apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_58
    have hc := hcont rb_58 (framePreserved_of_mk hf) rfl rfl rfl
    dsimp only at hc; rw [hupd] at hc; refine Reaches.mono_pre ?_ hc; sep_cancel
  · have hlt : e.1.toNat < VerifiedLibraries.Musl.Pure.auxCnt :=
      (VerifiedLibraries.Musl.Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mp
        (BitVec.not_lt.mp (of_decide_eq_false hhi))
    have hupd : VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2 = tbl.set e.1.toNat e.2 := by
      simp [VerifiedLibraries.Musl.Pure.updateAuxSlot, hlt]
    refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers (by sep_cancel)
      (Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hk) (sepConj_elim_right _ _)) ?_
    dsimp only [ptsToU64]
    have hx20_split : execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)) =
        (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k + 8)) + 8#64 := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
    rw [hx20_split]
    generalize hvalAddr : execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k + 8) = valAddr
    sym_step; subst hvalAddr; rw [← hx20_split]
    have hbnd_off : 8 * e.1.toNat + 8 ≤ (tbl.flatMap leBytes64).length := by
      rw [VerifiedLibraries.MuslRust.InitLibcInternal.flatMap_leBytes64_length, htbl_len]
      have : VerifiedLibraries.Musl.Pure.auxCnt = 38 := rfl; omega
    have hlen_64 : (tbl.flatMap leBytes64).length ≤ 2 ^ 64 := by
      rw [VerifiedLibraries.MuslRust.InitLibcInternal.flatMap_leBytes64_length, htbl_len]; decide
    have hsplit_slot : ptsTo (sp' + 0x30#64) .full (tbl.flatMap leBytes64) =
        (ptsTo ((sp' + 0x30#64) + (e.1 <<< 3)) .full (leBytes64 (tbl[e.1.toNat]'(htbl_len ▸ hlt))) ∗
          ptsTo (sp' + 0x30#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
          ptsTo ((sp' + 0x30#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
            ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) := by
      rw [AtomSep.ptsTo_split_slice (base := sp' + 0x30#64) hbnd_off hlen_64,
        VerifiedLibraries.MuslRust.InitLibcInternal.readSlice_flatMap_leBytes64 tbl e.1.toNat
          (htbl_len ▸ hlt),
        ← bv_shiftLeft3_eq_ofNat_mul8 hlt, sepConj_left_comm]
    rw [hsplit_slot]; sym_step
    apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_58
    have hc := hcont rb_58 (framePreserved_of_mk hf) rfl rfl rfl; dsimp only at hc
    have hrecomb :
        (ptsTo ((sp' + 0x30#64) + (e.1 <<< 3)) .full (leBytes64 e.2) ∗
          ptsTo (sp' + 0x30#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
          ptsTo ((sp' + 0x30#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
            ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) =
        ptsTo (sp' + 0x30#64) .full
          ((VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2).flatMap leBytes64) := by
      have hbnd_w : 8 * e.1.toNat + (leBytes64 e.2).length ≤ (tbl.flatMap leBytes64).length := by
        rw [AtomSep.Pure.leBytes64_length]; exact hbnd_off
      have h1 := AtomSep.ptsTo_writeSlice_recombine (base := sp' + 0x30#64) (dq := .full)
        hbnd_w hlen_64
      rw [AtomSep.Pure.leBytes64_length] at h1
      rw [sepConj_left_comm, bv_shiftLeft3_eq_ofNat_mul8 hlt, h1,
        VerifiedLibraries.MuslRust.InitLibcInternal.writeSlice_flatMap_leBytes64 tbl e.1.toNat e.2
          (htbl_len ▸ hlt),
        hupd]
    dsimp only [e] at hrecomb; refine Reaches.mono_pre ?_ hc; rw [← hrecomb]; sep_cancel

private theorem init_libc_auxv_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx R : SepProp)
    [SepPersistent calleeCtx] (rb0 : MachineRegs) (sp' sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (rem k : Nat) (rb : MachineRegs)
    (tbl : List (BitVec 64)) (post : BitVec 64 → SepProp) (hv : inputs.Valid)
    (hk_rem : k + (rem + 1) = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    (htbl_len : tbl.length = VerifiedLibraries.Musl.Pure.auxCnt)
    (hf : FrcInitLibcFramePreserved rb0 rb)
    (hx8 : rb.x8 = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'(by omega)).1)
    (hx9 : rb.x9 = sp' + 0x30#64) (hx19 : rb.x19 = execveArgvStrBase inputs)
    (hx20 : rb.x20 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)))
    (hcont : ∀ (rb_60 : MachineRegs), FrcInitLibcFramePreserved rb0 rb_60 →
      rb_60.x19 = execveArgvStrBase inputs →
      let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x60#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb_60 ∗
          ptsTo (sp' + 0x30#64) .full
            ((VerifiedLibraries.Musl.Pure.scanAuxvPairs (pairs.drop k) tbl).flatMap leBytes64) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x48#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗
        ptsTo (sp' + 0x30#64) .full (tbl.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing k rb tbl with
  | zero =>
    have hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    refine init_libc_auxv_step_body onExit pl calleeCtx R rb0 rb sp'
      sp0 inputs phdrAddr phnum entryAddr k tbl post hk htbl_len hf hx8 hx9 hx19 hx20 ?_
    intro rb_58 hf_58 _hx9_58 hx19_58 hx20_58; dsimp only
    let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
    let tbl' := VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2
    have hdrop :
        VerifiedLibraries.Musl.Pure.scanAuxvPairs
          ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl = tbl' := by
      rw [List.drop_eq_getElem_cons hk, VerifiedLibraries.Musl.Pure.scanAuxvPairs_cons,
        List.drop_eq_nil_of_le (by omega), VerifiedLibraries.Musl.Pure.scanAuxvPairs_nil]
    have hx20_end : rb_58.x20 = execveAuxvPtr sp0 inputs +
        BitVec.ofNat 64 (16 * (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) := by
      rw [hx20_58]; exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
    refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers (by sep_cancel)
      (Entails.trans ExecveStackLayout.auxv_null_ptsTo (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb_58' : MachineRegs :=
      { rb_58 with x20 := execveAuxvPtr sp0 inputs +
          BitVec.ofNat 64 (16 * (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) }
    have hrb58 : rb_58 = rb_58' := by rw [AtomSep.MachineRegs.eta_eq rb_58, hx20_end]
    have hf58' : FrcInitLibcFramePreserved rb0 rb_58' := hrb58 ▸ hf_58
    rw [hrb58]; dsimp only [rb_58']; sym_steps 2
    apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_60
    have hc := hcont rb_60 (framePreserved_of_mk hf58') hx19_58
    dsimp only at hc; rw [hdrop] at hc
    refine Reaches.mono_pre ?_ hc; sep_cancel
  | succ rem' ih =>
    have hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    have hk1 : k + 1 < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    refine init_libc_auxv_step_body onExit pl calleeCtx R rb0 rb sp'
      sp0 inputs phdrAddr phnum entryAddr k tbl post hk htbl_len hf hx8 hx9 hx19 hx20 ?_
    intro rb_58 hf_58 hx9_58 hx19_58 hx20_58; dsimp only
    let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
    let e1 := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k + 1]'hk1
    let tbl' := VerifiedLibraries.Musl.Pure.updateAuxSlot tbl e.1 e.2
    have htbl'_len : tbl'.length = VerifiedLibraries.Musl.Pure.auxCnt := by simp [tbl', htbl_len]
    have hdrop :
        VerifiedLibraries.Musl.Pure.scanAuxvPairs
          ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
          VerifiedLibraries.Musl.Pure.scanAuxvPairs
            ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl' := by
      rw [List.drop_eq_getElem_cons hk, VerifiedLibraries.Musl.Pure.scanAuxvPairs_cons]
    have htag1_nz : e1.1 ≠ 0#64 :=
      execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1 e1 (List.getElem_mem hk1)
    refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers (by sep_cancel)
      (Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hk1) (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb_58' : MachineRegs :=
      { rb_58 with x9 := sp' + 0x30#64, x20 := execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)) }
    have hrb58 : rb_58 = rb_58' := by rw [AtomSep.MachineRegs.eta_eq rb_58, hx9_58, hx20_58]
    have hf58' : FrcInitLibcFramePreserved rb0 rb_58' := hrb58 ▸ hf_58
    rw [hrb58]; dsimp only [rb_58']; sym_step; sym_branch hnz
    · apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_next
      have hx20_next : rb_next.x20 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1 + 1)) :=
        congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
      refine Reaches.mono_pre ?_
        (ih (k + 1) rb_next tbl' (by omega) htbl'_len (framePreserved_of_mk hf58')
          rfl rfl hx19_58 hx20_next
          (fun rb_60 hf_60 hx19_60 => by
            have hc := hcont rb_60 hf_60 hx19_60; dsimp only at hc; rwa [hdrop] at hc)); sep_cancel
    · exact absurd (bne_eq_false_iff_eq.mp hnz) htag1_nz

private theorem unpack_frcInitLibcGlobalsInit (pl : LinkPlacement) (hpl : FrcInitLibcPlacement pl) :
    FrcInitLibcGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl := by
  change (RWDataAtomInit default_stacksizeAtom pl ∗ BssDataAtomInit environAtom pl ∗
    BssDataAtomInit hwcapAtom pl ∗ BssDataAtomInit sysinfoAtom pl ∗
    BssDataAtomInit progname_fullAtom pl ∗ BssDataAtomInit prognameAtom pl ∗
    BssDataAtomInit libcAtom pl ∗ BssDataAtomInit main_tlsAtom pl ∗
    BssDataAtomInit builtin_tlsAtom pl) ⊢ _
  unfold RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  dsimp only [BssDataAtomInit]
  rw [← hpl.environ_sym, ← hpl.hwcap_sym, ← hpl.sysinfo_sym,
    ← hpl.progname_full_sym, ← hpl.progname_sym, ← hpl.libc_sym]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

private theorem init_libc_envp_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx R : SepProp)
    [SepPersistent calleeCtx] (rb0 : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (rem j : Nat) (rb : MachineRegs)
    (post : BitVec 64 → SepProp) (hv : inputs.Valid) (hj_rem : j + rem = inputs.envp.length)
    (hf : FrcInitLibcFramePreserved rb0 rb) (hx19 : rb.x19 = execveArgvStrBase inputs)
    (hx20 : rb.x20 = execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j))
    (hcont : ∀ (rb_34 : MachineRegs), FrcInitLibcFramePreserved rb0 rb_34 →
      rb_34.x19 = execveArgvStrBase inputs → rb_34.x20 = execveAuxvPtr sp0 inputs →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x34#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb_34 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x2c#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing j rb with
  | zero =>
    have hj : j = inputs.envp.length := by omega
    refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers
      (by sep_cancel) ExecveStackLayout.envp_null_ptsTo ?_
    dsimp only [ptsToU64]
    have hrb : rb = { rb with
        x20 := execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * inputs.envp.length) } := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx20, hj]
    have hf' : FrcInitLibcFramePreserved rb0 { rb with
        x20 := execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * inputs.envp.length) } := hrb ▸ hf
    rw [hrb]; sym_steps 2; apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_34
    have hx20_auxv : rb_34.x20 = execveAuxvPtr sp0 inputs := by
      rw [execveAuxvPtr_eq_envpPtr_add]
      exact congrArg (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
    refine Reaches.mono_pre ?_ (hcont rb_34 (framePreserved_of_mk hf') hx19 hx20_auxv); sep_cancel
  | succ rem' ih =>
    have hj : j < inputs.envp.length := by omega
    refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers
      (by sep_cancel) (ExecveStackLayout.envp_ptr_ptsTo hj) ?_
    dsimp only [ptsToU64]
    have hrb : rb = { rb with x20 := execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j) } := by
      rw [AtomSep.MachineRegs.eta_eq rb, hx20]
    have hf' : FrcInitLibcFramePreserved rb0 { rb with
        x20 := execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * j) } := hrb ▸ hf
    rw [hrb]; sym_step; sym_branch hnz
    · apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_next
      have hx20_next : rb_next.x20 = execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * (j + 1)) :=
        congrArg (execveEnvpPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
      refine Reaches.mono_pre ?_
        (ih (j + 1) rb_next (by omega) (framePreserved_of_mk hf') hx19 hx20_next); sep_cancel
    · exact absurd (bne_eq_false_iff_eq.mp hnz) (execveEnvpAddr_ne_zero hv hj)

private def frcInitLibcCalleeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded init_tlsAtom pl ∗
  CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗
  CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗
  GotSlotFrozen pl (.sym "_DYNAMIC" true)

private instance instSepPersistentFrcInitLibcCalleeCtx (pl : LinkPlacement) :
    SepPersistent (frcInitLibcCalleeCtx pl) := by
  unfold frcInitLibcCalleeCtx; infer_instance

/-- `FrcCli`'s `init_libcAtom` satisfies `frcInitLibcSpec` (`stackNeed = 448`). -/
theorem frc_init_libc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : FrcInitLibcPlacement pl) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (FrcInitLibcCtx pl)
      (frcInitLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0; dsimp only [frcInitLibcSpec]
  have hctx_eq : FrcInitLibcCtx pl = (CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl) := rfl
  rw [hctx_eq]
  have hmemset : AbiCallOk onExit (pl.symAddr "memset")
      (CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl)
      VerifiedLibraries.MuslRust.memsetUninitSpec :=
    AbiCallOk.mono_ctx (by unfold frcInitLibcCalleeCtx; sep_cancel)
      (frc_memset_uninit_sym_ok hpl.memset_sym)
  have htls : ∀ (stackSzBs auxBytes libcBs sysinfoBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls")
        (CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl)
        (VerifiedLibraries.Musl.staticInitTlsSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full auxBytes .discarded phdrBytes stackSzBs libcBs .full sysinfoBs) :=
    fun stackSzBs auxBytes libcBs sysinfoBs =>
      AbiCallOk.mono_ctx (by unfold frcInitLibcCalleeCtx; sep_cancel)
        (VerifiedLibraries.Musl.init_tls_sym_ok oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full auxBytes .discarded phdrBytes stackSzBs libcBs .full sysinfoBs
          hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
          hpl.ven_copy_tls hpl.ven_init_tp hpl.ven_set_tp)
  have hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl)
      VerifiedLibraries.Musl.dummyNoopSpec :=
    AbiCallOk.mono_ctx (by unfold frcInitLibcCalleeCtx; sep_cancel)
      (VerifiedLibraries.Musl.init_ssp_sym_ok hpl.init_ssp_sym)
  refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers_pure (by sep_cancel)
    (ExecveStackLayout.valid_and_sp (sp := sp0) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)) fun ⟨hv, _⟩ => ?_
  apply Reaches.assert_pure
    (φ := rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)) (by sep_cancel)
  rintro ⟨hx0, hx1, hphnum_lt, hphdr_len, hphdr_bound, hno_tls⟩
  have hunpack :
      ((CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 448 ∗
        (⌜rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs ∧
            phnum < 2 ^ 64 ∧ phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
            (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ FrcInitLibcGlobalsInit pl ∗ tpidrOwn .full oldTp)) ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ((CodeAtomLoaded init_libcAtom pl ∗ frcInitLibcCalleeCtx pl) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 448 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
          ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
          BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp) := by
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (unpack_frcInitLibcGlobalsInit pl hpl)))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_mono fun stackSzBs => ?_; sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun stackSzBs =>
    Reaches.pure_left fun hstack_len => ?_); sym_stack_alloc 384
  have hsp_al : (rb0.sp - 0x180#64).toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hven_memset : pl.veneerAt init_libcAtom.id 0x20 = none := hpl.ven_memset
  sym_steps 8; rw [hx0, hx1]
  have hmemset_bnd : ((rb0.sp - 0x180#64) + 0x30#64).toNat + (0x130#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    sp_frame_aux_bound hsp_bound
  sym_call hmemset
  have hmemset_len : (BitVec.zeroExtend 64 (BitVec.truncate 32 304#64)).toNat = 304 := by decide
  have hmemset_byte :
      BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)))) = 0#8 := by decide
  rw [hmemset_len, hmemset_byte, ← initAuxTable_flatMap_leBytes64]
  have _ : (List.replicate environAtom.size 0#8).length = 8 := rfl
  sym_steps 2; apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_2c
  have hf_2c : FrcInitLibcFramePreserved rb0 rb_2c := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  have hx20_0 : rb_2c.x20 = execveEnvpPtr sp0 inputs + BitVec.ofNat 64 (8 * 0) := by simp [rb_2c]
  refine Reaches.mono_pre (by sep_cancel)
    (init_libc_envp_loop onExit pl (frcInitLibcCalleeCtx pl)
      (StackBelow (rb0.sp - 0x180#64) 64 ∗ ptsToUninit (rb0.sp - 0x180#64) 48 ∗
        ptsTo ((rb0.sp - 0x180#64) + 0x30#64) .full
          (VerifiedLibraries.Musl.Pure.initAuxTable.flatMap leBytes64) ∗
        ptsTo ((rb0.sp - 0x180#64) + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x180#64) + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 sp0 inputs phdrAddr phnum entryAddr inputs.envp.length 0 rb_2c _
      hv (Nat.zero_add _) hf_2c rfl hx20_0 fun rb_34 hf_34 hx19_34 hx20_34 => ?_)
  have _ : (List.replicate libcAtom.size 0#8).length = 104 := rfl
  let rb_34' : MachineRegs :=
    { rb_34 with x19 := execveArgvStrBase inputs, x20 := execveAuxvPtr sp0 inputs, sp := rb0.sp - 0x180#64 }
  have hrb34 : rb_34 = rb_34' := by
    unfold FrcInitLibcFramePreserved at hf_34
    rw [AtomSep.MachineRegs.eta_eq rb_34, hx19_34, hx20_34, hf_34.sp_eq]
  have hf_34' : FrcInitLibcFramePreserved rb0 rb_34' := hrb34 ▸ hf_34
  rw [hrb34]; dsimp only [rb_34']; sym_steps 2
  have hk0 : 0 < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by simp; omega
  refine VerifiedLibraries.MuslRust.InitLibcInternal.reaches_dup_pers
    (E := ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr)
    (by sep_cancel) (Entails.trans (ExecveStackLayout.auxv_entry_ptsTo (sp := sp0) hk0) (sepConj_elim_left _ _)) ?_
  dsimp only [ptsToU64]; simp only [Nat.mul_zero, BitVec.add_zero]; sym_step; sym_branch hz0
  · exact absurd (beq_iff_eq.mp hz0)
      (execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1 _ (List.getElem_mem hk0))
  · sym_step; apply VerifiedLibraries.MuslRust.InitLibcInternal.with_cur_regs; intro rb_48
    let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
      (leBytes64 (execveAuxvPtr sp0 inputs))
    have hw8 : 8 + (leBytes64 (execveAuxvPtr sp0 inputs)).length ≤
        (List.replicate libcAtom.size 0#8).length := by
      rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide
    have hlibc0_len : libcBs0.length = libcAtom.size := by
      dsimp only [libcBs0]
      rw [AtomSep.Pure.writeSlice_length hw8, List.length_replicate]
    have hlibc0_2 : AtomSep.Pure.readSlice libcBs0 2 2 = [0#8, 0#8] := by
      dsimp only [libcBs0]
      rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw8 (Or.inl (by decide))]; decide
    have hlibc0_8 : AtomSep.Pure.readSlice libcBs0 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
      dsimp only [libcBs0]
      have h8 : (leBytes64 (execveAuxvPtr sp0 inputs)).length = 8 := AtomSep.Pure.leBytes64_length _
      simpa [h8] using AtomSep.Pure.readSlice_writeSlice_same hw8
    have hlibc0_16 : AtomSep.Pure.readSlice libcBs0 0x10 8 = leBytes64 0#64 := by
      dsimp only [libcBs0]
      rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw8
        (Or.inr (by rw [AtomSep.Pure.leBytes64_length]; decide))]; decide
    have hlibc0_40 : AtomSep.Pure.readSlice libcBs0 0x28 8 = leBytes64 0#64 := by
      dsimp only [libcBs0]
      rw [AtomSep.Pure.readSlice_writeSlice_disjoint hw8
        (Or.inr (by rw [AtomSep.Pure.leBytes64_length]; decide))]; decide
    obtain ⟨htbl_len, htbl3, htbl4, htbl5, htbl6, htbl_uid, htbl_gid, htbl_sec⟩ :=
      aux_table_slots_of_valid phdrAddr phnum entryAddr hv
    have hk_rem0 : 0 + (((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length - 1) + 1) =
        (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    have hloop0 := init_libc_auxv_loop onExit pl (frcInitLibcCalleeCtx pl)
      (StackBelow (rb0.sp - 0x180#64) 64 ∗ ptsToUninit (rb0.sp - 0x180#64) 48 ∗
        ptsTo ((rb0.sp - 0x180#64) + 0x160#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x180#64) + 0x170#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs0 ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 (rb0.sp - 0x180#64) sp0 inputs phdrAddr phnum entryAddr
      ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length - 1) 0 rb_48
      VerifiedLibraries.Musl.Pure.initAuxTable
      _ hv hk_rem0 (by decide) (framePreserved_of_mk hf_34') rfl rfl rfl rfl
      (fun rb_60 hf_60 hx19_60 => by
        dsimp only [List.drop_zero]; exact Reaches.mono_pre (by sep_cancel)
          (init_libc_at_0x60 onExit pl (frcInitLibcCalleeCtx pl) rb0 rb_60 sp0 inputs phdrAddr
            phnum entryAddr phdrBytes oldTp
            (VerifiedLibraries.Musl.Pure.scanAuxvPairs
              (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)
              VerifiedLibraries.Musl.Pure.initAuxTable)
            stackSzBs (leBytes64 (execveEnvpPtr sp0 inputs)) (List.replicate hwcapAtom.size 0#8)
            (List.replicate sysinfoAtom.size 0#8) (List.replicate progname_fullAtom.size 0#8)
            (List.replicate prognameAtom.size 0#8) libcBs0 hpl
            (fun libcBs' sysinfoBs' => htls stackSzBs _ libcBs' sysinfoBs') hssp hsp0 hsp_bound
            hf_60 hx19_60 hphnum_lt hphdr_len hphdr_bound hno_tls htbl_len htbl3 htbl4 htbl5 htbl6
            htbl_uid htbl_gid htbl_sec hstack_len (AtomSep.Pure.leBytes64_length _)
            List.length_replicate List.length_replicate List.length_replicate List.length_replicate
            hlibc0_len hlibc0_2 hlibc0_8 hlibc0_16 hlibc0_40))
    exact Reaches.mono_pre (by sep_cancel) hloop0

@[fn_spec "__init_libc"]
theorem frc_init_libc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : FrcInitLibcPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (FrcInitLibcCtx pl)
      (frcInitLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact frc_init_libc_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl

end VerifiedLibraries.FrcCli

end
