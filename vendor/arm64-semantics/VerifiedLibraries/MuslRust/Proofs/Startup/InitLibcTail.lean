/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Pure.Auxv
public import VerifiedLibraries.MuslRust.Proofs.Pure.Tls
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
public import VerifiedLibraries.MuslRust.Proofs.Startup.StaticInitTls

set_option autoImplicit false

/-!
# MuslRust `__init_libc` Spec, Freezing, & Tail (`VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail`)

Defines the placement bundle `MuslRustInitLibcPlacement`, persistent context `initLibcRustCtx`,
and AAPCS64 contract `initLibcRustSpec` for GCC-compiled `init_libcAtom` (`__init_libc`) in
`libmusl_rust_runtime.a`, together with `LibcPostInitCtx` freezing and the second half of
`__init_libc` (`+0xa0 .. +0x1d4`: `page_size`, `__progname` basename loop, `__init_tls`,
`__init_ssp`, non-SUID checks, and epilogue).
-/

@[expose] public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open AtomSep.Process

/-! ## 1. Context, Placement, & Contract (`initLibcRustCtx`, `MuslRustInitLibcPlacement`, `initLibcRustSpec`) -/

/-- Persistent code-atom and GOT context required by `init_libcAtom` and its startup callees
    (`__init_tls` → `__copy_tls` + `__init_tp` → `__set_thread_area`, `__init_ssp`). -/
def initLibcRustCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗
  CodeAtomLoaded init_tlsAtom pl ∗
  CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗
  CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗
  GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗
  GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded memcpyAtom pl

instance instSepPersistentInitLibcRustCtx (pl : LinkPlacement) :
    SepPersistent (initLibcRustCtx pl) := by
  unfold initLibcRustCtx; infer_instance

/-- Pure symbol-resolution, veneer-absence, and `.bss` address-bound side conditions for
    `__init_libc` and its callees on `pl : LinkPlacement`. Every field defaults to `by decide`. -/
structure MuslRustInitLibcPlacement (pl : LinkPlacement) : Prop where
  init_libc_sym : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtom.id := by decide
  ven_memset : pl.veneerAt init_libcAtom.id 0x28 = none := by decide
  init_tls_sym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id := by decide
  ven_init_tls : pl.veneerAt init_libcAtom.id 0x108 = none := by decide
  copy_tls_sym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id := by decide
  ven_copy_tls : pl.veneerAt init_tlsAtom.id 0x190 = none := by decide
  ven_memcpy : pl.veneerAt copy_tlsAtom.id 0x74 = none := by decide
  init_tp_sym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id := by decide
  ven_init_tp : pl.veneerAt init_tlsAtom.id 0x194 = none := by decide
  set_tp_sym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id := by decide
  ven_set_tp : pl.veneerAt init_tpAtom.id 0x18 = none := by decide
  init_ssp_sym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id := by decide
  ndef_init_ssp : pl.undefWeak "__init_ssp" = false := by decide
  ven_init_ssp : pl.veneerAt init_libcAtom.id 0x110 = none := by decide
  environ_sym : pl.symAddr "__environ" = pl.atomAddr environAtom.id := by decide
  libc_sym : pl.symAddr "__libc" = pl.atomAddr libcAtom.id := by decide
  hwcap_sym : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtom.id := by decide
  sysinfo_sym : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtom.id := by decide
  progname_full_sym : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtom.id := by decide
  progname_sym : pl.symAddr "__progname" = pl.atomAddr prognameAtom.id := by decide
  default_stacksize_sym :
    pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtom.id := by decide
  dynamic_sym : pl.symAddr "_DYNAMIC" = 0#64 := by decide
  main_tls_ne_zero : pl.atomAddr main_tlsAtom.id ≠ 0#64 := by decide
  libc_bound : (pl.atomAddr libcAtom.id).toNat + libcAtom.size ≤ 2 ^ 64 := by decide
  builtin_tls_bound :
    (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 := by decide

/-- Initial writable `.data` and zero-initialized `.bss` globals consumed by `__init_libc`. -/
def initLibcRustGlobalsInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗
  BssDataAtomInit environAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗
  BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit progname_fullAtom pl ∗
  BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit libcAtom pl ∗
  BssDataAtomInit main_tlsAtom pl ∗
  BssDataAtomInit builtin_tlsAtom pl

/-- Mutable global-variable ownership retained after `__init_libc` (alongside frozen
    `LibcPostInitCtx` and initialized TLS). -/
def initLibcRustGlobalsPost (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs) : SepProp :=
  (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
  ptsToU64 (pl.symAddr "__environ") .full (execveEnvpPtr sp0 inputs) ∗
  (∃ₛ hwcapOut, ⌜hwcapOut.length = hwcapAtom.size⌝ ∗
    ptsTo (pl.symAddr "__hwcap") .full hwcapOut) ∗
  (∃ₛ sysinfoOut, ⌜sysinfoOut.length = sysinfoAtom.size⌝ ∗
    ptsTo (pl.symAddr "__sysinfo") .full sysinfoOut) ∗
  (∃ₛ progFullOut, ⌜progFullOut.length = progname_fullAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname_full") .full progFullOut) ∗
  (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname") .full progOut) ∗
  (∃ₛ thrByte : BitVec 8, ptsTo (pl.symAddr "__libc" + 1#64) .full [thrByte])

/-- AAPCS64 contract for GCC `__init_libc(envp, pn)` (`stackNeed = 496 = 400 + 96`) on a static
    Musl+Rust binary with a single `PT_TLS` program header (`filesz = 48`, `memsz = 80`, `align = 8`). -/
def initLibcRustSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 496
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧
      rb.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧
      tdataBytes.length = 48⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsInit pl ∗
    tpidrOwn .full oldTp
  post := fun _ _ =>
    let tp := Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)
    ⌜tp.toNat % 8 = 0⌝ ∗
    tpidrOwn .discarded tp ∗
    ErrnoOwn ∗
    ptsTo (tp + 0x10#64) .full (tdataBytes ++ List.replicate 32 0#8) ∗
    LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗
    ptsTo tdataVaddr .discarded tdataBytes ∗
    initLibcRustGlobalsPost pl sp0 inputs

#derive_abi_frames initLibcRustSpec

/-! ## 2. Shared Internal Helpers for `InitLibc` -/

namespace InitLibcInternal

theorem replicate_zero_flatMap_leBytes64 (n : Nat) :
    (List.replicate n 0#64).flatMap leBytes64 = List.replicate (8 * n) 0#8 := by
  have hz : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, hz, ih]; rfl

theorem initAuxTable_flatMap_leBytes64 :
    Pure.initAuxTable.flatMap leBytes64 = List.replicate 304 0#8 :=
  replicate_zero_flatMap_leBytes64 Pure.auxCnt

theorem flatMap_leBytes64_length (tbl : List (BitVec 64)) :
    (tbl.flatMap leBytes64).length = 8 * tbl.length := by
  induction tbl with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, AtomSep.Pure.leBytes64_length, ih,
      List.length_cons]; omega

theorem drop_eight_add_leBytes64 (w : BitVec 64) (n : Nat) (rest : List (BitVec 8)) :
    List.drop (8 * (n + 1)) (leBytes64 w ++ rest) = List.drop (8 * n) rest := by
  have hw : (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length w
  have hnil : List.drop (8 * (n + 1)) (leBytes64 w) = [] :=
    List.drop_eq_nil_of_le (by rw [hw]; omega)
  have hsub : 8 * (n + 1) - (leBytes64 w).length = 8 * n := by rw [hw]; omega
  rw [List.drop_append, hnil, List.nil_append, hsub]

theorem readSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (hk : k < tbl.length),
      AtomSep.Pure.readSlice (tbl.flatMap leBytes64) (8 * k) 8 = leBytes64 (tbl[k]'hk)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: _, 0, _ => by
    unfold AtomSep.Pure.readSlice
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    exact List.take_left' (AtomSep.Pure.leBytes64_length w)
  | _ :: ws, k + 1, hk => by
    unfold AtomSep.Pure.readSlice; rw [List.flatMap_cons, drop_eight_add_leBytes64]
    exact readSlice_flatMap_leBytes64 ws k (Nat.lt_of_succ_lt_succ hk)

theorem readSlice16_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (hk : k + 1 < tbl.length),
      AtomSep.Pure.readSlice (tbl.flatMap leBytes64) (8 * k) 16 =
        leBytes64 (tbl[k]'(Nat.lt_of_succ_lt hk)) ++ leBytes64 (tbl[k + 1]'hk)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: [], 0, hk => absurd hk (by simp)
  | _ :: [], _ + 1, hk => absurd hk (by simp)
  | w0 :: w1 :: _, 0, _ => by
    have hw : (leBytes64 w0 ++ leBytes64 w1).length = 16 := by simp [AtomSep.Pure.leBytes64_length]
    unfold AtomSep.Pure.readSlice
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero,
      List.getElem_cons_succ]; rw [← List.append_assoc]; exact List.take_left' hw
  | _ :: ws, k + 1, hk => by
    unfold AtomSep.Pure.readSlice; rw [List.flatMap_cons, drop_eight_add_leBytes64]
    exact readSlice16_flatMap_leBytes64 ws k (Nat.lt_of_succ_lt_succ hk)

theorem writeSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (val : BitVec 64), k < tbl.length →
      AtomSep.Pure.writeSlice (tbl.flatMap leBytes64) (8 * k) (leBytes64 val) =
        (tbl.set k val).flatMap leBytes64
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: _, 0, val, _ => by
    have hlen : (leBytes64 w).length = (leBytes64 val).length := by
      simp [AtomSep.Pure.leBytes64_length]
    simp only [Nat.mul_zero, List.flatMap_cons, List.set_cons_zero]
    exact AtomSep.writeSlice_append_left_exact hlen
  | w :: ws, k + 1, val, hk => by
    have hsub : 8 * (k + 1) - 8 = 8 * k := by omega
    simp only [List.flatMap_cons, List.set_cons_succ]
    rw [AtomSep.writeSlice_append_right_of_le (AtomSep.Pure.leBytes64_length w) (by omega), hsub,
      writeSlice_flatMap_leBytes64 ws k val (Nat.lt_of_succ_lt_succ hk)]

theorem word64OfBytesLE_flatMap_leBytes64 (tbl : List (BitVec 64)) (k : Nat)
    (hk : k < tbl.length) : word64OfBytesLE (tbl.flatMap leBytes64) (8 * k) = tbl[k]'hk := by
  have hbnd : 8 * k + 8 ≤ (tbl.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length]; omega
  have hle : leBytes64 (word64OfBytesLE (tbl.flatMap leBytes64) (8 * k)) =
      leBytes64 (tbl[k]'hk) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd]; exact readSlice_flatMap_leBytes64 tbl k hk
  simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle

theorem pure_scanAuxvPairs_eq_foldl (pairs : List (BitVec 64 × BitVec 64))
    (tbl : List (BitVec 64)) (tag : BitVec 64)
    (htbl : tbl.length = Pure.auxCnt) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs tbl)[tag.toNat]'(by simp [htbl, htag]) =
      pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) (tbl[tag.toNat]'(by omega)) := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    simp only [Pure.scanAuxvPairs_cons, List.foldl_cons]
    have hlen' : (Pure.updateAuxSlot tbl p.1 p.2).length = Pure.auxCnt := by simp [htbl]
    rw [ih (Pure.updateAuxSlot tbl p.1 p.2) hlen']; congr 1
    by_cases heq : p.1 == tag
    · have hp : p.1 = tag := beq_iff_eq.mp heq; subst hp; simp only [beq_self_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_same htbl htag
    · simp only [Bool.not_eq_true] at heq
      have hne_bv : p.1 ≠ tag := beq_eq_false_iff_ne.mp heq
      have hne_nat : tag.toNat ≠ p.1.toNat := fun h => hne_bv (BitVec.eq_of_toNat_eq h.symm)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_ne htbl htag hne_nat

theorem pure_scanAuxvPairs_init_eq_process (pairs : List (BitVec 64 × BitVec 64))
    (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs Pure.initAuxTable)[tag.toNat]'(by simp [htag]) =
      AtomSep.Process.scanAuxvPairs pairs tag := by
  rw [pure_scanAuxvPairs_eq_foldl pairs Pure.initAuxTable tag Pure.initAuxTable_length htag]
  have hz : Pure.initAuxTable[tag.toNat]'(by simp [htag]) = 0#64 := by simp [Pure.initAuxTable]
  rw [hz]; rfl

/-- Frame invariant across GCC `__init_libc` (`sp = rb0.sp - 0x190#64`; `x19, x20, x21, x29, x30`
    are saved on the stack and restored at `+0x1c8 .. +0x1d0`, while `x22..x28`, `d8..d15` stay
    untouched). -/
abbrev InitLibcFramePreserved (rb0 rb : MachineRegs) : Prop :=
  CalleeSavedPreserved
    { rb0 with sp := rb0.sp - 0x190#64, x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x29 := rb.x29 } rb

theorem framePreserved_of_mk {rb0 rb : MachineRegs} (hf : InitLibcFramePreserved rb0 rb)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x29 x30 : BitVec 64}
    {pstate : PState} {fpsr : BitVec 32} :
    InitLibcFramePreserved rb0
      (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
        x19 x20 x21 rb.x22 rb.x23 rb.x24 rb.x25 rb.x26 rb.x27 rb.x28 x29 x30 rb.sp pstate fpsr
        (SimdRegs.mk rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3 rb.simd.v4 rb.simd.v5
          rb.simd.v6 rb.simd.v7 rb.simd.v8 rb.simd.v9 rb.simd.v10 rb.simd.v11 rb.simd.v12
          rb.simd.v13 rb.simd.v14 rb.simd.v15 rb.simd.v16 rb.simd.v17 rb.simd.v18 rb.simd.v19
          rb.simd.v20 rb.simd.v21 rb.simd.v22 rb.simd.v23 rb.simd.v24 rb.simd.v25 rb.simd.v26
          rb.simd.v27 rb.simd.v28 rb.simd.v29 rb.simd.v30 rb.simd.v31)) :=
  ⟨rfl, rfl, rfl, hf.x22_eq, hf.x23_eq, hf.x24_eq, hf.x25_eq, hf.x26_eq, hf.x27_eq,
   hf.x28_eq, rfl, hf.sp_eq, hf.d8_eq, hf.d9_eq, hf.d10_eq, hf.d11_eq, hf.d12_eq,
   hf.d13_eq, hf.d14_eq, hf.d15_eq⟩

theorem with_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {ctx rest : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : let r := rb; Reaches onExit pc (ctx ∗ regsOwn r ∗ rest) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ rest) post := h

theorem sp_frame_aux_bound {sp : BitVec 64} (hsp_bound : 400 ≤ sp.toNat) :
    ((sp - 0x190#64) + 0x60#64).toNat + 304 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 0x190#64).toNat = sp.toNat - 400 := by
    have h400 : (0x190#64 : BitVec 64).toNat = 400 := by decide
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h400]
  have hadd : ((sp - 0x190#64) + 0x60#64).toNat = sp.toNat - 400 + 96 := by
    have h96 : (0x60#64 : BitVec 64).toNat = 96 := by decide
    rw [BitVec.toNat_add, hsub, h96, Nat.mod_eq_of_lt (by omega)]
  omega

theorem sp_frame_aligned16 {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0)
    (hsp_bound : 400 ≤ sp.toNat) :
    (sp - 0x190#64).toNat % 16 = 0 := by
  have hsub : (sp - 0x190#64).toNat = sp.toNat - 400 := by
    have h400 : (0x190#64 : BitVec 64).toNat = 400 := by decide
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h400]
  omega

theorem ptsTo_entails_exists_len {addr : BitVec 64} {bs : List (BitVec 8)} {sz : Nat}
    (hlen : bs.length = sz) :
    ptsTo addr .full bs ⊢ ∃ₛ out, ⌜out.length = sz⌝ ∗ ptsTo addr .full out :=
  Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
    (sepExists_intro (fun out => ⌜out.length = sz⌝ ∗ ptsTo addr .full out) bs)

theorem pack_initLibcRustGlobalsPost (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    {hwcapBs sysinfoBs progFullBs progBs : List (BitVec 8)}
    (hhw : hwcapBs.length = hwcapAtom.size)
    (hsys : sysinfoBs.length = sysinfoAtom.size)
    (hpf : progFullBs.length = progname_fullAtom.size)
    (hp : progBs.length = prognameAtom.size) :
    ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
      ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗
      (∃ₛ thrByte : BitVec 8, ptsTo (pl.symAddr "__libc" + 1#64) .full [thrByte])) ⊢
      initLibcRustGlobalsPost pl sp0 inputs := by
  unfold initLibcRustGlobalsPost
  dsimp only [ptsToU64]
  exact sepConj_mono Entails.rfl (sepConj_mono Entails.rfl
    (sepConj_mono (ptsTo_entails_exists_len hhw)
      (sepConj_mono (ptsTo_entails_exists_len hsys)
        (sepConj_mono (ptsTo_entails_exists_len hpf)
          (sepConj_mono (ptsTo_entails_exists_len hp) Entails.rfl)))))

/-- Freeze disjoint read-only fields (`+0x02..0x04 = [0, 0]`, `+0x08..0x10 = auxvPtr`,
    `+0x30..0x38 = 4096`) out of `ptsTo libcAddr .full libcOut` (`104` bytes) into persistent
    `LibcPostInitCtx libcAddr auxvPtr`, while retaining `+0x01` (`__libc.threaded`) for `signal` /
    `sigaction` callers. -/
theorem freeze_libcPostInitCtx_and_threaded (libcAddr auxvPtr : BitVec 64)
    (libcOut : List (BitVec 8))
    (hlen : libcOut.length = 104)
    (hs2 : AtomSep.Pure.readSlice libcOut 2 2 = [0#8, 0#8])
    (hs8 : AtomSep.Pure.readSlice libcOut 8 8 = leBytes64 auxvPtr)
    (hs30 : AtomSep.Pure.readSlice libcOut 0x30 8 = leBytes64 4096#64) :
    ptsTo libcAddr .full libcOut ⊢
      (|==> LibcPostInitCtx libcAddr auxvPtr) ∗
      (∃ₛ thrByte : BitVec 8, ptsTo (libcAddr + 1#64) .full [thrByte]) := by
  have hs_drop4_4 : AtomSep.Pure.readSlice (libcOut.drop 4) 4 8 = leBytes64 auxvPtr := by
    unfold AtomSep.Pure.readSlice at hs8 ⊢
    rw [List.drop_drop, show 4 + 4 = 8 from rfl]
    exact hs8
  have hs_drop16_32 : AtomSep.Pure.readSlice (libcOut.drop 16) 0x20 8 = leBytes64 4096#64 := by
    unfold AtomSep.Pure.readSlice at hs30 ⊢
    rw [List.drop_drop, show 16 + 0x20 = 0x30 from rfl]
    exact hs30
  have htake2_len : (libcOut.take 2).length = 2 := by rw [List.length_take, hlen]; decide
  have hsplit0 :
      ptsTo libcAddr .full (libcOut.take 2) =
        (ptsTo (libcAddr + 1#64) .full (AtomSep.Pure.readSlice (libcOut.take 2) 1 1) ∗
          ptsTo libcAddr .full ((libcOut.take 2).take 1) ∗
          ptsTo (libcAddr + 2#64) .full ((libcOut.take 2).drop 2)) := by
    rw [ptsTo_split_slice (base := libcAddr) (dq := .full) (fullBs := libcOut.take 2)
        (off := 1) (width := 1) (by omega) (by omega), sepConj_left_comm]
  have hthr_len : (AtomSep.Pure.readSlice (libcOut.take 2) 1 1).length = 1 := by
    unfold AtomSep.Pure.readSlice
    rw [List.length_take, List.length_drop, htake2_len]
    decide
  obtain ⟨thrByte, hthr_eq⟩ : ∃ b, AtomSep.Pure.readSlice (libcOut.take 2) 1 1 = [b] := by
    cases h : AtomSep.Pure.readSlice (libcOut.take 2) 1 1 with
    | nil => simp [h] at hthr_len
    | cons b rest =>
      cases rest with
      | nil => exact ⟨b, rfl⟩
      | cons _ _ => simp [h] at hthr_len
  have hsplit1 :
      ptsTo libcAddr .full libcOut =
        (ptsTo (libcAddr + 2#64) .full [0#8, 0#8] ∗
          ptsTo libcAddr .full (libcOut.take 2) ∗
          ptsTo (libcAddr + 4#64) .full (libcOut.drop 4)) := by
    rw [ptsTo_split_slice (base := libcAddr) (dq := .full) (fullBs := libcOut)
        (off := 2) (width := 2) (by omega) (by omega), hs2, sepConj_left_comm]
  have hsplit2 :
      ptsTo (libcAddr + 4#64) .full (libcOut.drop 4) =
        (ptsTo (libcAddr + 8#64) .full (leBytes64 auxvPtr) ∗
          ptsTo (libcAddr + 4#64) .full ((libcOut.drop 4).take 4) ∗
          ptsTo (libcAddr + 0x10#64) .full (libcOut.drop 16)) := by
    have hd4 : (libcOut.drop 4).length = 100 := by rw [List.length_drop, hlen]
    rw [ptsTo_split_slice (base := libcAddr + 4#64) (dq := .full) (fullBs := libcOut.drop 4)
        (off := 4) (width := 8) (by omega) (by omega), hs_drop4_4, List.drop_drop,
        BitVec.add_assoc, BitVec.add_assoc,
        show (4#64 : BitVec 64) + 4#64 = 8#64 from rfl,
        show (4#64 : BitVec 64) + BitVec.ofNat 64 (4 + 8) = 0x10#64 from rfl,
        show 4 + (4 + 8) = 16 from rfl, sepConj_left_comm]
  have hsplit3 :
      ptsTo (libcAddr + 0x10#64) .full (libcOut.drop 16) =
        (ptsTo (libcAddr + 0x30#64) .full (leBytes64 4096#64) ∗
          ptsTo (libcAddr + 0x10#64) .full ((libcOut.drop 16).take 0x20) ∗
          ptsTo (libcAddr + 0x38#64) .full (libcOut.drop 56)) := by
    have hd16 : (libcOut.drop 16).length = 88 := by rw [List.length_drop, hlen]
    rw [ptsTo_split_slice (base := libcAddr + 0x10#64) (dq := .full) (fullBs := libcOut.drop 16)
        (off := 0x20) (width := 8) (by omega) (by omega), hs_drop16_32, List.drop_drop,
        BitVec.add_assoc, BitVec.add_assoc,
        show (0x10#64 : BitVec 64) + BitVec.ofNat 64 0x20 = 0x30#64 from rfl,
        show (0x10#64 : BitVec 64) + BitVec.ofNat 64 (0x20 + 8) = 0x38#64 from rfl,
        show 16 + (0x20 + 8) = 56 from rfl, sepConj_left_comm]
  have hcarve :
      ptsTo libcAddr .full libcOut ⊢
        (ptsTo (libcAddr + 2#64) .full [0#8, 0#8] ∗
          ptsTo (libcAddr + 8#64) .full (leBytes64 auxvPtr) ∗
          ptsTo (libcAddr + 0x30#64) .full (leBytes64 4096#64)) ∗
        ptsTo (libcAddr + 1#64) .full [thrByte] := by
    rw [hsplit1, hsplit0, hthr_eq, hsplit2, hsplit3]
    sep_cancel
  unfold LibcPostInitCtx
  dsimp only [ptsToU64]
  refine Entails.trans hcarve
    (sepConj_mono ?_ (sepExists_intro (fun b => ptsTo (libcAddr + 1#64) .full [b]) thrByte))
  refine Entails.trans
    (sepConj_mono (ptsTo_persist _ _ _)
      (Entails.trans (sepConj_mono (ptsTo_persist _ _ _) (ptsTo_persist _ _ _))
        (bupd_sepConj _ _)))
    (bupd_sepConj _ _)

theorem freeze_libcPostInitCtx (libcAddr auxvPtr : BitVec 64) (libcOut : List (BitVec 8))
    (hlen : libcOut.length = 104)
    (hs2 : AtomSep.Pure.readSlice libcOut 2 2 = [0#8, 0#8])
    (hs8 : AtomSep.Pure.readSlice libcOut 8 8 = leBytes64 auxvPtr)
    (hs30 : AtomSep.Pure.readSlice libcOut 0x30 8 = leBytes64 4096#64) :
    ptsTo libcAddr .full libcOut ⊢ |==> LibcPostInitCtx libcAddr auxvPtr :=
  Entails.trans (freeze_libcPostInitCtx_and_threaded libcAddr auxvPtr libcOut hlen hs2 hs8 hs30)
    (sepConj_elim_left _ _)

theorem ptsTo_discarded_cons_split (addr : BitVec 64) (b : BitVec 8)
    (rest : List (BitVec 8)) :
    ptsTo addr .discarded (b :: rest) ⊢
      ptsTo addr .discarded [b] ∗ ptsTo (addr + 1#64) .discarded rest := by
  sep_frame

theorem reaches_dup_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P E Q : SepProp} [SepPersistent E] {post : BitVec 64 → SepProp}
    (hdup : P ⊢ E ∗ P) (hext : E ⊢ Q) (h : Reaches onExit pc (Q ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hdup (sepConj_mono_left P hext)) h

theorem reaches_dup_pers_exists {α : Type} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P E : SepProp} [SepPersistent E] {Φ : α → SepProp}
    {post : BitVec 64 → SepProp} (hdup : P ⊢ E ∗ P) (hext : E ⊢ ∃ₛ x, Φ x)
    (h : ∀ x, Reaches onExit pc (Φ x ∗ P) post) : Reaches onExit pc P post := by
  refine reaches_dup_pers hdup hext ?_; rw [sepExists_sepConj_left]; exact Reaches.exists_left h

theorem reaches_dup_pers_pure {φ : Prop} {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {P E : SepProp} [SepPersistent E] {post : BitVec 64 → SepProp}
    (hdup : P ⊢ E ∗ P) (hext : E ⊢ ⌜φ⌝) (h : φ → Reaches onExit pc P post) :
    Reaches onExit pc P post :=
  reaches_dup_pers hdup hext (Reaches.pure_left h)

theorem zext64_beq_zero_ne_true {b : BitVec 8} (hb : b ≠ 0#8) :
    (b.zeroExtend 64 == 0#64) ≠ true := by
  intro hzero; rw [beq_iff_eq] at hzero; apply hb; apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat hzero
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat ⊢
  have hlt : b.toNat < 256 := b.isLt; omega

/-! ## 3. Tail (`+0x104 .. +0x1d4`): `__init_tls`, `__init_ssp`, Non-SUID Check, & Epilogue -/

theorem init_libc_tail_at_0x104
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (calleeCtx : SepProp)
    [SepPersistent calleeCtx] (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (htls : AbiCallOk onExit (pl.symAddr "__init_tls") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
      (staticInitTlsRustSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
        stackSzBs libcBs .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp") (CodeAtomLoaded init_libcAtom pl ∗ calleeCtx)
      dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 400 ≤ rb0.sp.toNat)
    (hf : InitLibcFramePreserved rb0 rb)
    (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hphnum_lt : phnum < 2 ^ 64)
    (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum)
    (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum)
    (hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0)
    (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48)
    (htbl_len : tblFinal.length = Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hhw_len : hwcapBs.length = hwcapAtom.size)
    (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size)
    (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs))
    (hlibc30 : AtomSep.Pure.readSlice libcBs 0x30 8 = leBytes64 4096#64) :
    let sp' := rb0.sp - 0x190#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ calleeCtx) ∗ regsOwn rb ∗ StackBelow sp' 96 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 496 ∗
        ⌜(Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗
        ErrnoOwn ∗
        ptsTo (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full
          (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
  intro sp'; unfold InitLibcFramePreserved at hf
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have haux_len : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [flatMap_leBytes64_length, htbl_len]; rfl
  have haux_bnd : (sp' + 0x60#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [haux_len]; exact sp_frame_aux_bound hsp_bound
  have hphnum_toNat : (BitVec.ofNat 64 phnum).toNat = phnum := Nat.mod_eq_of_lt hphnum_lt
  have hw24 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 3) = phdrAddr
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 3 (by rw [htbl_len]; decide), htbl3]
  have hw32 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 4) = 56#64
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 4 (by rw [htbl_len]; decide), htbl4]
  have hw40 : word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum := by
    change word64OfBytesLE (tblFinal.flatMap leBytes64) (8 * 5) = BitVec.ofNat 64 phnum
    rw [word64OfBytesLE_flatMap_leBytes64 tblFinal 5 (by rw [htbl_len]; decide), htbl5]
  have htdata_le : tdataVaddr.toNat ≤ 2 ^ 64 - 48 := by omega
  have hven_tls : pl.veneerAt init_libcAtom.id 0x108 = none := hpl.ven_init_tls
  have hndef_ssp : pl.undefWeak "__init_ssp" = false := hpl.ndef_init_ssp
  have hven_ssp : pl.veneerAt init_libcAtom.id 0x110 = none := hpl.ven_init_ssp
  have hx4' : rb.x4 = sp' + 0x60#64 := hx4
  sym_step
  rw [hsp_eq, hx4']
  have htls_pre :
      48 ≤ (tblFinal.flatMap leBytes64).length ∧
      (sp' + 0x60#64).toNat + (tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x18 = phdrAddr ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x20 = 56#64 ∧
      word64OfBytesLE (tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 phnum ∧
      0 < phdrAddr.toNat ∧
      phdrBytes.length = 56 * (BitVec.ofNat 64 phnum).toNat ∧
      phdrAddr.toNat + 56 * (BitVec.ofNat 64 phnum).toNat ≤ 2 ^ 64 ∧
      tlsIdx < (BitVec.ofNat 64 phnum).toNat ∧
      (∀ i < (BitVec.ofNat 64 phnum).toNat, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < (BitVec.ofNat 64 phnum).toNat, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧
      tdataVaddr.toNat ≤ 2 ^ 64 - 48 ∧
      tdataBytes.length = 48 ∧
      pl.symAddr "_DYNAMIC" = 0#64 ∧
      pl.atomAddr main_tlsAtom.id ≠ 0#64 ∧
      (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
      stackSzBs.length = default_stacksizeAtom.size ∧
      libcBs.length = libcAtom.size ∧
      sysinfoBs.length = sysinfoAtom.size := by
    rw [hphnum_toNat]
    exact ⟨by omega, haux_bnd, hw24, hw32, hw40, hphdr_pos, hphdr_len, hphdr_bound,
      htls_lt, hphdr6, htls_iff, htls_vaddr, htls_filesz, htls_memsz, htls_align,
      htdata_align, htdata_le, htdata_len, hpl.dynamic_sym, hpl.main_tls_ne_zero,
      hpl.builtin_tls_bound, hstack_len, hlibc_len, hsys_len⟩
  sym_call htls
  sym_step
  sym_call hssp
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 88 16 =
      leBytes64 (tblFinal[11]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[12]'(by rw [htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 tblFinal 11 (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_uid]
  sym_steps 3
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 104 16 =
      leBytes64 (tblFinal[13]'(by rw [htbl_len]; decide)) ++
        leBytes64 (tblFinal[14]'(by rw [htbl_len]; decide)) from
      readSlice16_flatMap_leBytes64 tblFinal 13 (by rw [htbl_len]; decide),
    word64OfBytesLE_append_leBytes64_zero, word64OfBytesLE_append_leBytes64_eight,
    word64OfBytesLE_leBytes64, htbl_gid]
  sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 184 8 =
      leBytes64 (tblFinal[23]'(by rw [htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 tblFinal 23 (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl_sec]
  -- `0x17c: cbnz x0, 0x120` (not taken), `0x180: b 0x1c8`,
  -- `0x1c8: ldp x19, x20, [sp, #0x10]`, `0x1cc: ldr x21, [sp, #0x20]`, `0x1d0: ldp x29, x30, [sp], #0x190`
  sym_steps 5
  dsimp only [sp']
  sym_stack_free
  rw [BitVec.sub_add_cancel]
  let libcOut := staticInitTlsLibcOut (pl.atomAddr main_tlsAtom.id) libcBs
  have hlibc_out_len : libcOut.length = 104 := staticInitTlsLibcOut_length _ hlibc_len
  obtain ⟨hs_out2, hs_out8, hs_out30⟩ :=
    staticInitTlsLibcOut_disjoint_slices (pl.atomAddr main_tlsAtom.id) hlibc_len
  rw [hlibc2] at hs_out2
  rw [hlibc8] at hs_out8
  rw [hlibc30] at hs_out30
  sym_ret
  have hpost_upd :
      (ptsTo (pl.symAddr "__libc") .full libcOut ∗
        ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
          ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
          ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
          ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
          ptsTo (pl.symAddr "__progname") .full progBs)) ⊢
      |==> (LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
    refine Entails.trans
      (sepConj_mono_left _
        (freeze_libcPostInitCtx_and_threaded (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs)
          libcOut hlibc_out_len hs_out2 hs_out8 hs_out30)) ?_
    refine Entails.trans ?_
      (Entails.trans
        (sepConj_mono Entails.rfl
          (Entails.trans
            (pack_initLibcRustGlobalsPost pl sp0 inputs hhw_len hsys_len hpf_len hp_len)
            (bupd_intro _)))
        (bupd_sepConj _ _))
    sep_perm
  refine Entails.trans ?_ hpost_upd
  sep_cancel

end InitLibcInternal

end VerifiedLibraries.MuslRust

end
