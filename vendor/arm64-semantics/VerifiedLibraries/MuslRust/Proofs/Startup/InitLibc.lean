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
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitLibcTail

set_option autoImplicit false

/-!
# MuslRust `__init_libc` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.InitLibc`)

Verifies GCC-compiled `init_libcAtom` (`__init_libc(envp, pn)`, `stackNeed := 496`) against
`initLibcRustSpec`, delegating `+0x104 .. +0x1d4` to `InitLibcInternal.init_libc_tail_at_0x104`.
-/

public section

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process InitLibcInternal

private abbrev initLibcCalleeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true) ∗
  GotSlotFrozen pl (.sym "__environ" false) ∗ GotSlotFrozen pl (.sym "__progname_full" false) ∗
  GotSlotFrozen pl (.sym "__progname" false) ∗
  CodeAtomLoaded memsetAtom pl ∗ CodeAtomLoaded memcpyAtom pl

private theorem ofNat64_shiftLeft3 (j : Nat) :
    (BitVec.ofNat 64 j) <<< 3 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_mul_mod, Nat.mul_comm]

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64} (htag : tag.toNat < Pure.auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have _ : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  have hsh : tag.toNat <<< 3 = 8 * tag.toNat := by omega
  rw [hsh, Nat.mod_eq_of_lt (by omega)]

/-! ## 1. Basename Loop (`+0xec .. +0x100`) & `+0xa0 .. +0xd0` -/

private theorem init_libc_basename_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp) (rb0 : MachineRegs)
    (rest : List (BitVec 8)) (rb : MachineRegs) (curPtr : BitVec 64) (progBs : List (BitVec 8))
    (post : BitVec 64 → SepProp) (hf : InitLibcFramePreserved rb0 rb) (hx0 : rb.x0 = curPtr + 1#64)
    (hx2 : rb.x2 = pl.symAddr "__progname") (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hnn : 0#8 ∉ rest) (hp_len : progBs.length = prognameAtom.size)
    (hcont : ∀ (rb_out : MachineRegs) (progBs_out : List (BitVec 8)),
      InitLibcFramePreserved rb0 rb_out → rb_out.x4 = (rb0.sp - 0x190#64) + 0x60#64 →
      progBs_out.length = prognameAtom.size →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x104#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_out ∗
          ptsTo (pl.symAddr "__progname") .full progBs_out ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xec#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ptsTo curPtr .discarded (rest ++ [0#8]) ∗ ptsTo (pl.symAddr "__progname") .full progBs ∗ R)
      post := by
  induction rest generalizing rb curPtr progBs with
  | nil =>
    simp only [List.nil_append]
    let rb' : MachineRegs :=
      { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; apply with_cur_regs; intro rb_out
    exact Reaches.mono_pre (by sep_cancel) (hcont rb_out progBs (framePreserved_of_mk hf') rfl hp_len)
  | cons b rest' ih =>
    have hb_ne : b ≠ 0#8 := fun h => hnn (h ▸ List.mem_cons_self ..)
    have hnn' : 0#8 ∉ rest' := fun h => hnn (List.mem_cons_of_mem b h)
    have _ : progBs.length = 8 := hp_len
    simp only [List.cons_append]
    refine Reaches.mono_pre (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (ptsTo_discarded_cons_split curPtr b (rest' ++ [0#8]))))) ?_
    let rb' : MachineRegs :=
      { rb with x0 := curPtr + 1#64, x2 := pl.symAddr "__progname", x4 := (rb0.sp - 0x190#64) + 0x60#64 }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx4]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_step; sym_branch hzero
    · exact absurd hzero (zext64_beq_zero_ne_true hb_ne)
    · sym_step; sym_branch _hne
      · sym_step; apply with_cur_regs; intro rb1
        have hx0_next : rb1.x0 = (curPtr + 1#64) + 1#64 := by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl
        exact Reaches.mono_pre (by sep_cancel)
          (ih rb1 (curPtr + 1#64) progBs (framePreserved_of_mk hf') hx0_next rfl rfl hnn' hp_len)
      · sym_steps 3; apply with_cur_regs; intro rb1
        have hx0_next : rb1.x0 = (curPtr + 1#64) + 1#64 := by dsimp only [rb1]; rw [BitVec.add_assoc]; rfl
        exact Reaches.mono_pre (by sep_cancel)
          (ih rb1 (curPtr + 1#64) (leBytes64 (curPtr + 1#64))
            (framePreserved_of_mk hf') hx0_next rfl rfl hnn' (AtomSep.Pure.leBytes64_length _))

private theorem init_libc_at_0xa0
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 rb : MachineRegs) (sp0 : BitVec 64)
    (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64)
    (tlsIdx : Nat) (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (tblFinal : List (BitVec 64)) (stackSzBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (htls : ∀ (libcBs' : List (BitVec 8)), AbiCallOk onExit (pl.symAddr "__init_tls")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
      (staticInitTlsRustSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
        stackSzBs libcBs' .full sysinfoBs))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 400 ≤ rb0.sp.toNat)
    (hf : InitLibcFramePreserved rb0 rb) (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hx20 : rb.x20 = execveArgvStrBase inputs) (hx21 : rb.x21 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hphnum_lt : phnum < 2 ^ 64) (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum) (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum)
    (hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0) (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48) (htbl_len : tblFinal.length = Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs)) :
    let sp' := rb0.sp - 0x190#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0xa0#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗ StackBelow sp' 96 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 496 ∗
        ⌜(Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗ ErrnoOwn ∗
        ptsTo (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full
          (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (tblFinal.flatMap leBytes64).length = 304 := by rw [flatMap_leBytes64_length, htbl_len]; rfl
  have _ : libcBs.length = 104 := hlibc_len
  have _ : progFullBs.length = 8 := hpf_len
  have _ : progBs.length = 8 := hp_len
  refine reaches_dup_pers_exists (by sep_cancel) ExecveStackLayout.argv0_cstr_ptsTo fun s0 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, hnn, hbase_nz⟩ => ?_
  have hbase_beq : (execveArgvStrBase inputs == 0#64) = false := beq_eq_false_iff_ne.mpr hbase_nz
  let rb' : MachineRegs :=
    { rb with sp := sp', x4 := (rb0.sp - 0x190#64) + 0x60#64, x20 := execveArgvStrBase inputs,
              x21 := Arm64.Obj.pageOf (pl.symAddr "__libc") }
  have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx4, hx20, hx21]
  have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
  rw [hrb]; dsimp only [rb']; sym_steps 2
  rw [show AtomSep.Pure.readSlice (tblFinal.flatMap leBytes64) 48 8 =
      leBytes64 (tblFinal[6]'(by rw [htbl_len]; decide)) from
      readSlice_flatMap_leBytes64 tblFinal 6 (by rw [htbl_len]; decide),
    word64OfBytesLE_leBytes64, htbl6,
    show Add.add (Arm64.Obj.pageOf (pl.symAddr "__libc")) (Arm64.Obj.lo12Of (pl.symAddr "__libc")) =
      pl.symAddr "__libc" from AtomSep.Pure.pageOf_add_lo12Of _]
  sym_steps 11
  let libcBs' := AtomSep.Pure.writeSlice libcBs 48 (leBytes64 4096#64)
  have hcsz : libcAtom.size = 104 := rfl
  have hlibc'_len : libcBs'.length = libcAtom.size := by
    dsimp only [libcBs']
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide), hlibc_len]
  have hlibc'2 : AtomSep.Pure.readSlice libcBs' 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs']
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'8 : AtomSep.Pure.readSlice libcBs' 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs']
    rwa [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide) (Or.inl (by decide))]
  have hlibc'30 : AtomSep.Pure.readSlice libcBs' 0x30 8 = leBytes64 4096#64 := by
    dsimp only [libcBs']
    exact AtomSep.Pure.readSlice_writeSlice_same
      (by rw [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]; decide)
  apply with_cur_regs; intro rb_ec
  exact Reaches.mono_pre (by sep_cancel)
    (init_libc_basename_loop onExit pl
      (StackBelow sp' 96 ∗ ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full (leBytes64 (execveArgvStrBase inputs)) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs' ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 s0 rb_ec (execveArgvStrBase inputs) (leBytes64 (execveArgvStrBase inputs)) _
      (framePreserved_of_mk hf') rfl rfl rfl hnn (AtomSep.Pure.leBytes64_length _)
      (fun rb_104 progBs_out hf_104 hx4_104 hp_out =>
        Reaches.mono_pre (by sep_cancel)
          (init_libc_tail_at_0x104 onExit pl (initLibcCalleeCtx pl) rb0 rb_104 sp0 inputs
            phdrAddr phnum entryAddr tdataVaddr tlsIdx phdrBytes tdataBytes oldTp tblFinal
            stackSzBs hwcapBs sysinfoBs (leBytes64 (execveArgvStrBase inputs)) progBs_out libcBs'
            hpl (htls libcBs') hssp hsp0 hsp_bound hf_104 hx4_104
            hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
            htbl_len htbl3 htbl4 htbl5 htbl_uid htbl_gid htbl_sec
            hstack_len hhw_len hsys_len (AtomSep.Pure.leBytes64_length _) hp_out hlibc'_len
            hlibc'2 hlibc'8 hlibc'30)))

/-! ## 2. `__hwcap`, `__sysinfo` (`+0x84 .. +0xa0`), & Top-Tested `auxv` Scan Loop (`+0x68 .. +0x80`) -/

private theorem init_libc_at_0x84
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (rb0 rb : MachineRegs) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64) (tblFinal : List (BitVec 64))
    (stackSzBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8))
    (hpl : MuslRustInitLibcPlacement pl)
    (htls : ∀ (libcBs' sysinfoBs' : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls")
        (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
        (staticInitTlsRustSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          .full (tblFinal.flatMap leBytes64) .discarded phdrBytes .discarded tdataBytes
          stackSzBs libcBs' .full sysinfoBs'))
    (hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : 400 ≤ rb0.sp.toNat)
    (hf : InitLibcFramePreserved rb0 rb)
    (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hx20 : rb.x20 = execveArgvStrBase inputs)
    (hx21 : rb.x21 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hphnum_lt : phnum < 2 ^ 64) (hphdr_pos : 0 < phdrAddr.toNat)
    (hphdr_len : phdrBytes.length = 56 * phnum) (hphdr_bound : phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64)
    (htls_lt : tlsIdx < phnum)
    (hphdr6 : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
      word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr)
    (htls_iff : ∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx)
    (htls_vaddr : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr)
    (htls_filesz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64)
    (htls_memsz : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64)
    (htls_align : word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64)
    (htdata_align : tdataVaddr.toNat % 8 = 0) (htdata_bound : tdataVaddr.toNat + 48 ≤ 2 ^ 64)
    (htdata_len : tdataBytes.length = 48) (htbl_len : tblFinal.length = Pure.auxCnt)
    (htbl3 : tblFinal[3]'(by rw [htbl_len]; decide) = phdrAddr)
    (htbl4 : tblFinal[4]'(by rw [htbl_len]; decide) = 56#64)
    (htbl5 : tblFinal[5]'(by rw [htbl_len]; decide) = BitVec.ofNat 64 phnum)
    (htbl6 : tblFinal[6]'(by rw [htbl_len]; decide) = 4096#64)
    (htbl_uid : tblFinal[11]'(by rw [htbl_len]; decide) = tblFinal[12]'(by rw [htbl_len]; decide))
    (htbl_gid : tblFinal[13]'(by rw [htbl_len]; decide) = tblFinal[14]'(by rw [htbl_len]; decide))
    (htbl_sec : tblFinal[23]'(by rw [htbl_len]; decide) = 0#64)
    (hstack_len : stackSzBs.length = default_stacksizeAtom.size)
    (hhw_len : hwcapBs.length = hwcapAtom.size) (hsys_len : sysinfoBs.length = sysinfoAtom.size)
    (hpf_len : progFullBs.length = progname_fullAtom.size)
    (hp_len : progBs.length = prognameAtom.size) (hlibc_len : libcBs.length = libcAtom.size)
    (hlibc2 : AtomSep.Pure.readSlice libcBs 2 2 = [0#8, 0#8])
    (hlibc8 : AtomSep.Pure.readSlice libcBs 8 8 = leBytes64 (execveAuxvPtr sp0 inputs)) :
    let sp' := rb0.sp - 0x190#64
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x84#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗ StackBelow sp' 96 ∗
        ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo (sp' + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo (sp' + 0x20#64) .full (leBytes64 rb0.x21) ∗ ptsToUninit (sp' + 0x28#64) 56 ∗
        ptsTo (sp' + 0x60#64) .full (tblFinal.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗ ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
        ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 496 ∗
        ⌜(Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)).toNat % 8 = 0⌝ ∗
        tpidrOwn .discarded (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id)) ∗ ErrnoOwn ∗
        ptsTo (Pure.copyTlsTp8 (pl.atomAddr builtin_tlsAtom.id) + 0x10#64) .full
          (tdataBytes ++ List.replicate 32 0#8) ∗
        LibcPostInitCtx (pl.symAddr "__libc") (execveAuxvPtr sp0 inputs) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        initLibcRustGlobalsPost pl sp0 inputs) := by
  intro sp'
  have hsp_al : sp'.toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hsp_eq : rb.sp = sp' := hf.sp_eq
  have _ : (tblFinal.flatMap leBytes64).length = 304 := by
    rw [flatMap_leBytes64_length, htbl_len]; rfl
  have _ : hwcapBs.length = 8 := hhw_len
  have _ : sysinfoBs.length = 8 := hsys_len
  let rb' : MachineRegs :=
    { rb with sp := sp', x4 := (rb0.sp - 0x190#64) + 0x60#64,
              x20 := execveArgvStrBase inputs,
              x21 := Arm64.Obj.pageOf (pl.symAddr "__libc") }
  have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hsp_eq, hx4, hx20, hx21]
  have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
  rw [hrb]; dsimp only [rb']
  sym_steps 4
  sym_branch _hsys
  · apply with_cur_regs; intro rb_a0
    refine Reaches.mono_pre (by sep_cancel)
      (init_libc_at_0xa0 onExit pl rb0 rb_a0 sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp tblFinal stackSzBs _ sysinfoBs progFullBs progBs libcBs
        hpl (fun libcBs' => htls libcBs' sysinfoBs) hssp hsp0 hsp_bound (framePreserved_of_mk hf')
        rfl rfl rfl hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
        htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
        htbl_len htbl3 htbl4 htbl5 htbl6 htbl_uid htbl_gid htbl_sec
        hstack_len (AtomSep.Pure.leBytes64_length _) hsys_len hpf_len hp_len hlibc_len hlibc2 hlibc8)
  · sym_steps 2
    apply with_cur_regs; intro rb_a0
    refine Reaches.mono_pre (by sep_cancel)
      (init_libc_at_0xa0 onExit pl rb0 rb_a0 sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp tblFinal stackSzBs _ _ progFullBs progBs libcBs
        hpl (fun libcBs' => htls libcBs' _) hssp hsp0 hsp_bound (framePreserved_of_mk hf')
        rfl rfl rfl hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
        htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
        htbl_len htbl3 htbl4 htbl5 htbl6 htbl_uid htbl_gid htbl_sec
        hstack_len (AtomSep.Pure.leBytes64_length _) (AtomSep.Pure.leBytes64_length _)
        hpf_len hp_len hlibc_len hlibc2 hlibc8)

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := Pure.scanAuxvPairs pairs Pure.initAuxTable
    tbl.length = Pure.auxCnt ∧ tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧ tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  rcases hscan with ⟨_, h3, h4, h5, h6, _, _, _, h11, h12, h13, h14, _, _, _, h23, _, _, _, _,
    huid_eq, hgid_eq, _⟩
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem init_libc_auxv_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp)
    (rb0 : MachineRegs) (sp' sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (rem k : Nat) (rb : MachineRegs) (tbl : List (BitVec 64))
    (post : BitVec 64 → SepProp) (hv : inputs.Valid)
    (hk_rem : k + rem = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length)
    (htbl_len : tbl.length = Pure.auxCnt)
    (hf : InitLibcFramePreserved rb0 rb)
    (hx0 : rb.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k))
    (hx4 : rb.x4 = sp' + 0x60#64)
    (hx20 : rb.x20 = execveArgvStrBase inputs)
    (hx21 : rb.x21 = Arm64.Obj.pageOf (pl.symAddr "__libc"))
    (hcont : ∀ (rb_84 : MachineRegs), InitLibcFramePreserved rb0 rb_84 →
      rb_84.x4 = sp' + 0x60#64 →
      rb_84.x20 = execveArgvStrBase inputs →
      rb_84.x21 = Arm64.Obj.pageOf (pl.symAddr "__libc") →
      let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x84#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_84 ∗
          ptsTo (sp' + 0x60#64) .full ((Pure.scanAuxvPairs (pairs.drop k) tbl).flatMap leBytes64) ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x68#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ptsTo (sp' + 0x60#64) .full (tbl.flatMap leBytes64) ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing k rb tbl with
  | zero =>
    have hk : k = (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    refine reaches_dup_pers (by sep_cancel)
      (Entails.trans ExecveStackLayout.auxv_null_ptsTo (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb' : MachineRegs :=
      { rb with x0 := execveAuxvPtr sp0 inputs +
                  BitVec.ofNat 64 (16 * (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length),
                x4 := sp' + 0x60#64, x20 := execveArgvStrBase inputs,
                x21 := Arm64.Obj.pageOf (pl.symAddr "__libc") }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hk, hx4, hx20, hx21]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']
    sym_steps 2
    apply with_cur_regs; intro rb_84
    have hdrop :
        Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
          tbl := by
      rw [List.drop_eq_nil_of_le (by omega), Pure.scanAuxvPairs_nil]
    have hc := hcont rb_84 (framePreserved_of_mk hf') rfl rfl rfl
    dsimp only at hc; rw [hdrop] at hc
    refine Reaches.mono_pre ?_ hc; sep_cancel
  | succ rem' ih =>
    have hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length := by omega
    let e := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk
    have htag_nz : e.1 ≠ 0#64 :=
      execveAuxvEntries_tag_ne_zero phdrAddr 56 phnum entryAddr hv.2.1.1 e (List.getElem_mem hk)
    refine reaches_dup_pers (by sep_cancel)
      (Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hk) (sepConj_elim_left _ _)) ?_
    dsimp only [ptsToU64]
    let rb' : MachineRegs :=
      { rb with x0 := execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k),
                x4 := sp' + 0x60#64, x20 := execveArgvStrBase inputs,
                x21 := Arm64.Obj.pageOf (pl.symAddr "__libc") }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx4, hx20, hx21]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']
    sym_step
    sym_branch hz
    · exact absurd (beq_iff_eq.mp hz) htag_nz
    · sym_step
      sym_branch hhi
      · have hnot_lt : ¬ e.1.toNat < Pure.auxCnt :=
          mt (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mpr (BitVec.not_le.mpr (of_decide_eq_true hhi))
        have hupd : Pure.updateAuxSlot tbl e.1 e.2 = tbl := by simp [Pure.updateAuxSlot, hnot_lt]
        have hdrop :
            Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
              Pure.scanAuxvPairs
                ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl := by
          rw [List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons, hupd]
        sym_step; apply with_cur_regs; intro rb_next
        have hx0_next : rb_next.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)) := by
          dsimp only [rb_next]; exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
        refine Reaches.mono_pre ?_
          (ih (k + 1) rb_next tbl (by omega) htbl_len (framePreserved_of_mk hf') hx0_next rfl rfl rfl
            (fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
              have hc := hcont rb_84 hf_84 hx4_84 hx20_84 hx21_84; dsimp only at hc; rwa [hdrop] at hc))
        sep_cancel
      · have hlt : e.1.toNat < Pure.auxCnt :=
          (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mp (BitVec.not_lt.mp (of_decide_eq_false hhi))
        let tbl' := Pure.updateAuxSlot tbl e.1 e.2
        have htbl'_len : tbl'.length = Pure.auxCnt := by simp [tbl', htbl_len]
        have hupd : tbl' = tbl.set e.1.toNat e.2 := by simp [tbl', Pure.updateAuxSlot, hlt]
        have hdrop :
            Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop k) tbl =
              Pure.scanAuxvPairs ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).drop (k + 1)) tbl' := by
          rw [List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons]
        refine reaches_dup_pers (by sep_cancel)
          (Entails.trans (ExecveStackLayout.auxv_entry_ptsTo hk) (sepConj_elim_right _ _)) ?_
        dsimp only [ptsToU64]
        have hval_addr : execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k + 8) =
            (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * k)) + 8#64 := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rw [hval_addr]; sym_step
        have hbnd_off : 8 * e.1.toNat + 8 ≤ (tbl.flatMap leBytes64).length := by
          rw [flatMap_leBytes64_length, htbl_len]; have : Pure.auxCnt = 38 := rfl; omega
        have hlen_64 : (tbl.flatMap leBytes64).length ≤ 2 ^ 64 := by
          rw [flatMap_leBytes64_length, htbl_len]; decide
        have hsplit_slot : ptsTo (sp' + 0x60#64) .full (tbl.flatMap leBytes64) =
            (ptsTo ((sp' + 0x60#64) + (e.1 <<< 3)) .full (leBytes64 (tbl[e.1.toNat]'(htbl_len ▸ hlt))) ∗
              ptsTo (sp' + 0x60#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
              ptsTo ((sp' + 0x60#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
                ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) := by
          rw [AtomSep.ptsTo_split_slice (base := sp' + 0x60#64) hbnd_off hlen_64,
            readSlice_flatMap_leBytes64 tbl e.1.toNat (htbl_len ▸ hlt),
            ← bv_shiftLeft3_eq_ofNat_mul8 hlt, sepConj_left_comm]
        rw [hsplit_slot]; sym_steps 3; apply with_cur_regs; intro rb_next
        have hx0_next : rb_next.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * (k + 1)) := by
          dsimp only [rb_next]; exact congrArg (execveAuxvPtr sp0 inputs + BitVec.ofNat 64 ·) (by omega)
        have hrecomb :
            (ptsTo ((sp' + 0x60#64) + (e.1 <<< 3)) .full (leBytes64 e.2) ∗
              ptsTo (sp' + 0x60#64) .full ((tbl.flatMap leBytes64).take (8 * e.1.toNat)) ∗
              ptsTo ((sp' + 0x60#64) + BitVec.ofNat 64 (8 * e.1.toNat + 8)) .full
                ((tbl.flatMap leBytes64).drop (8 * e.1.toNat + 8))) =
            ptsTo (sp' + 0x60#64) .full (tbl'.flatMap leBytes64) := by
          have hbnd_w : 8 * e.1.toNat + (leBytes64 e.2).length ≤ (tbl.flatMap leBytes64).length := by
            rw [AtomSep.Pure.leBytes64_length]; exact hbnd_off
          have h1 := AtomSep.ptsTo_writeSlice_recombine (base := sp' + 0x60#64) (dq := .full)
            hbnd_w hlen_64
          rw [AtomSep.Pure.leBytes64_length] at h1
          rw [sepConj_left_comm, bv_shiftLeft3_eq_ofNat_mul8 hlt, h1,
            writeSlice_flatMap_leBytes64 tbl e.1.toNat e.2 (htbl_len ▸ hlt), hupd]
        refine Reaches.mono_pre ?_
          (ih (k + 1) rb_next tbl' (by omega) htbl'_len (framePreserved_of_mk hf')
            hx0_next rfl rfl rfl
            (fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
              have hc := hcont rb_84 hf_84 hx4_84 hx20_84 hx21_84
              dsimp only at hc; rwa [hdrop] at hc))
        rw [← hrecomb]; sep_cancel

/-! ## 3. Prologue, `memset`, `envp` Scan (`+0x00 .. +0x64`), & `@[fn_spec "__init_libc"]` -/

private theorem unpack_initLibcRustGlobalsInit (pl : LinkPlacement)
    (hpl : MuslRustInitLibcPlacement pl) :
    initLibcRustGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl := by
  unfold initLibcRustGlobalsInit RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  rw [hpl.environ_sym, hpl.hwcap_sym, hpl.sysinfo_sym,
    hpl.progname_full_sym, hpl.progname_sym, hpl.libc_sym]
  dsimp only [BssDataAtomInit]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

private theorem init_libc_envp_loop
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (R : SepProp) (rb0 : MachineRegs)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (rem j : Nat) (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hv : inputs.Valid) (hj_rem : j + rem = inputs.envp.length) (hf : InitLibcFramePreserved rb0 rb)
    (hx2 : rb.x2 = BitVec.ofNat 64 j) (hx4 : rb.x4 = (rb0.sp - 0x190#64) + 0x60#64)
    (hx19 : rb.x19 = execveEnvpPtr sp0 inputs) (hx20 : rb.x20 = execveArgvStrBase inputs)
    (hcont : ∀ (rb_4c : MachineRegs), InitLibcFramePreserved rb0 rb_4c →
      rb_4c.x2 = BitVec.ofNat 64 (inputs.envp.length + 1) →
      rb_4c.x4 = (rb0.sp - 0x190#64) + 0x60#64 → rb_4c.x19 = execveEnvpPtr sp0 inputs →
      rb_4c.x20 = execveArgvStrBase inputs →
      Reaches onExit (pl.atomAddr init_libcAtom.id + 0x4c#64)
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb_4c ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post) :
    Reaches onExit (pl.atomAddr init_libcAtom.id + 0x40#64)
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗ R) post := by
  induction rem generalizing j rb with
  | zero =>
    have hj : j = inputs.envp.length := by omega
    refine reaches_dup_pers (by sep_cancel) ExecveStackLayout.envp_null_ptsTo ?_
    dsimp only [ptsToU64]; rw [← ofNat64_shiftLeft3 inputs.envp.length]
    let rb' : MachineRegs :=
      { rb with x2 := BitVec.ofNat 64 inputs.envp.length, x4 := (rb0.sp - 0x190#64) + 0x60#64,
                x19 := execveEnvpPtr sp0 inputs, x20 := execveArgvStrBase inputs }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx2, hj, hx4, hx19, hx20]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 3; apply with_cur_regs; intro rb_4c
    have hx2_end : rb_4c.x2 = BitVec.ofNat 64 (inputs.envp.length + 1) :=
      (BitVec.ofNat_add inputs.envp.length 1).symm
    exact Reaches.mono_pre (by sep_cancel) (hcont rb_4c (framePreserved_of_mk hf') hx2_end rfl rfl rfl)
  | succ rem' ih =>
    have hj : j < inputs.envp.length := by omega
    refine reaches_dup_pers (by sep_cancel) (ExecveStackLayout.envp_ptr_ptsTo hj) ?_
    dsimp only [ptsToU64]; rw [← ofNat64_shiftLeft3 j]
    let rb' : MachineRegs :=
      { rb with x2 := BitVec.ofNat 64 j, x4 := (rb0.sp - 0x190#64) + 0x60#64,
                x19 := execveEnvpPtr sp0 inputs, x20 := execveArgvStrBase inputs }
    have hrb : rb = rb' := by rw [AtomSep.MachineRegs.eta_eq rb, hx2, hx4, hx19, hx20]
    have hf' : InitLibcFramePreserved rb0 rb' := hrb ▸ hf
    rw [hrb]; dsimp only [rb']; sym_steps 2; sym_branch hnz
    · apply with_cur_regs; intro rb_next
      have hx2_next : rb_next.x2 = BitVec.ofNat 64 (j + 1) := (BitVec.ofNat_add j 1).symm
      exact Reaches.mono_pre (by sep_cancel)
        (ih (j + 1) rb_next (by omega) (framePreserved_of_mk hf') hx2_next rfl rfl rfl)
    · exact absurd (bne_eq_false_iff_eq.mp hnz) (execveEnvpAddr_ne_zero hv hj)

/-- `init_libcAtom` (`__init_libc`) satisfies `initLibcRustSpec`, parameterized over `memset`
    (`memsetUninitSpec`) and `memcpy` (`memcpySpec`). -/
theorem init_libc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcRustCtx pl)
      (initLibcRustSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp0
  dsimp only [initLibcRustSpec]
  have hctx_eq : initLibcRustCtx pl = (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) := rfl
  rw [hctx_eq]
  rw [hctx_eq] at hmemset hmemcpy
  have htls : ∀ (stackSzBs auxBytes libcBs sysinfoBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "__init_tls")
        (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl)
        (staticInitTlsRustSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
          .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs) :=
    fun stackSzBs auxBytes libcBs sysinfoBs =>
      init_tls_sym_ok oldTp phdrAddr (BitVec.ofNat 64 phnum) tdataVaddr tlsIdx
        .full auxBytes .discarded phdrBytes .discarded tdataBytes stackSzBs libcBs .full sysinfoBs
        hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
        hpl.ven_copy_tls hpl.ven_memcpy hpl.ven_init_tp hpl.ven_set_tp
        (by unfold initLibcCalleeCtx; sep_cancel) (by unfold initLibcCalleeCtx; sep_cancel)
        (by unfold initLibcCalleeCtx; sep_cancel) (by unfold initLibcCalleeCtx; sep_cancel)
        (by unfold initLibcCalleeCtx; sep_cancel) hmemcpy
  have hssp : AbiCallOk onExit (pl.symAddr "__init_ssp")
      (CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) dummyNoopSpec :=
    AbiCallOk.mono_ctx (by unfold initLibcCalleeCtx; sep_cancel) (init_ssp_sym_ok hpl.init_ssp_sym)
  refine reaches_dup_pers_pure (by sep_cancel)
    (ExecveStackLayout.valid_and_sp (sp := sp0) (inputs := inputs)
      (phdrAddr := phdrAddr) (phent := 56) (phnum := phnum) (entryAddr := entryAddr)) fun ⟨hv, _⟩ => ?_
  let φ : Prop :=
    rb0.x0 = execveEnvpPtr sp0 inputs ∧ rb0.x1 = execveArgvStrBase inputs ∧
      phnum < 2 ^ 64 ∧ 0 < phdrAddr.toNat ∧ phdrBytes.length = 56 * phnum ∧
      phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧ tlsIdx < phnum ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 6#32 →
        word64OfBytesLE phdrBytes (56 * i + 0x10) = phdrAddr) ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) = 7#32 ↔ i = tlsIdx) ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x10) = tdataVaddr ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x20) = 0x30#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x28) = 0x50#64 ∧
      word64OfBytesLE phdrBytes (56 * tlsIdx + 0x30) = 8#64 ∧
      tdataVaddr.toNat % 8 = 0 ∧ tdataVaddr.toNat + 48 ≤ 2 ^ 64 ∧ tdataBytes.length = 48
  apply Reaches.assert_pure (φ := φ) (by sep_cancel)
  rintro ⟨hx0, hx1, hphnum_lt, hphdr_pos, hphdr_len, hphdr_bound, htls_lt, hphdr6, htls_iff,
    htls_vaddr, htls_filesz, htls_memsz, htls_align, htdata_align, htdata_bound, htdata_len⟩
  have hunpack :
      ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
        (⌜φ⌝ ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
          initLibcRustGlobalsInit pl ∗ tpidrOwn .full oldTp)) ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ((CodeAtomLoaded init_libcAtom pl ∗ initLibcCalleeCtx pl) ∗ regsOwn rb0 ∗ StackBelow rb0.sp 496 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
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
        (sepConj_mono_right _ (sepConj_mono_left _ (unpack_initLibcRustGlobalsInit pl hpl))))))))) ?_
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    refine sepExists_mono fun stackSzBs => ?_; sep_cancel
  refine Reaches.mono_pre hunpack (Reaches.exists_left fun stackSzBs =>
    Reaches.pure_left fun hstack_len => ?_)
  sym_stack_alloc 400
  have hsp_al : (rb0.sp - 0x190#64).toNat % 16 = 0 := sp_frame_aligned16 hsp0 hsp_bound
  have hven_memset : pl.veneerAt init_libcAtom.id 0x28 = none := hpl.ven_memset
  sym_steps 10; rw [hx0, hx1]; simp only [BitVec.add_assoc]
  have hoff20 : (16#64 : BitVec 64) + 16#64 = 0x20#64 := rfl
  have hoff28 : (16#64 : BitVec 64) + (16#64 + 8#64) = 0x28#64 := rfl
  have hsplit_uninit : ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 360 =
      (ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 56 ∗
        ptsToUninit ((rb0.sp - 0x190#64) + 0x60#64) 304) := by
    have hadd := ptsToUninit_add (addr := (rb0.sp - 0x190#64) + 0x28#64) (m := 56) (n := 304) (by decide)
    have hoff : ((rb0.sp - 0x190#64) + 0x28#64) + BitVec.ofNat 64 56 = (rb0.sp - 0x190#64) + 0x60#64 := by
      rw [BitVec.add_assoc]; rfl
    rwa [hoff] at hadd
  rw [hoff20, hoff28, hsplit_uninit]
  have hmemset_bnd : ((rb0.sp - 0x190#64) + 0x60#64).toNat + (0x130#64 : BitVec 64).toNat ≤ 2 ^ 64 :=
    sp_frame_aux_bound hsp_bound
  generalize hn_aux : (0x130#64 : BitVec 64) = n_aux at hmemset_bnd ⊢
  have hn_304 : n_aux.toNat = 304 := by subst hn_aux; rfl
  rw [← hn_304]
  sym_call hmemset
  rw [hn_304, show BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)) = 0#8 from rfl,
    ← initAuxTable_flatMap_leBytes64]
  apply Reaches.assert_pure (φ := rb_ret.x0 = (rb0.sp - 0x190#64) + 0x60#64) (by sep_cancel); intro hpure
  have _ : (List.replicate environAtom.size 0#8).length = 8 := rfl
  sym_step; rw [hpure]; sym_steps 4; apply with_cur_regs; intro rb_40
  have hf_40 : InitLibcFramePreserved rb0 rb_40 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hcs.d8_eq, hcs.d9_eq, hcs.d10_eq, hcs.d11_eq, hcs.d12_eq, hcs.d13_eq, hcs.d14_eq, hcs.d15_eq⟩
  refine Reaches.mono_pre ?hpre (init_libc_envp_loop onExit pl
    (StackBelow (rb0.sp - 0x190#64) 96 ∗
      ptsTo (rb0.sp - 0x190#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
      ptsTo ((rb0.sp - 0x190#64) + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
      ptsTo ((rb0.sp - 0x190#64) + 0x20#64) .full (leBytes64 rb0.x21) ∗
      ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 56 ∗
      ptsTo ((rb0.sp - 0x190#64) + 0x60#64) .full (Pure.initAuxTable.flatMap leBytes64) ∗
      ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
      ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
      ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
      ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
      ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
      BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
    rb0 sp0 inputs phdrAddr phnum entryAddr inputs.envp.length 0 rb_40 _
    hv (Nat.zero_add _) hf_40 rfl rfl rfl rfl fun rb_4c hf_4c hx2_4c hx4_4c hx19_4c hx20_4c => ?_)
  case hpre => sep_cancel
  have _ : (List.replicate libcAtom.size 0#8).length = 104 := rfl
  let rb_4c' : MachineRegs :=
    { rb_4c with sp := rb0.sp - 0x190#64, x2 := BitVec.ofNat 64 (inputs.envp.length + 1),
                 x4 := (rb0.sp - 0x190#64) + 0x60#64, x19 := execveEnvpPtr sp0 inputs,
                 x20 := execveArgvStrBase inputs }
  have hrb4c : rb_4c = rb_4c' := by
    unfold InitLibcFramePreserved at hf_4c
    rw [AtomSep.MachineRegs.eta_eq rb_4c, hf_4c.sp_eq, hx2_4c, hx4_4c, hx19_4c, hx20_4c]
  have hf_4c' : InitLibcFramePreserved rb0 rb_4c' := hrb4c ▸ hf_4c
  rw [hrb4c]; dsimp only [rb_4c']; sym_steps 4
  rw [show Add.add (Arm64.Obj.pageOf (pl.symAddr "__libc")) (Arm64.Obj.lo12Of (pl.symAddr "__libc")) =
    pl.symAddr "__libc" from AtomSep.Pure.pageOf_add_lo12Of _]
  sym_steps 3; apply with_cur_regs; intro rb_68
  have hauxv_ptr :
      execveEnvpPtr sp0 inputs + (BitVec.ofNat 64 (inputs.envp.length + 1)) <<< 3 =
        execveAuxvPtr sp0 inputs := by rw [ofNat64_shiftLeft3, execveAuxvPtr_eq_envpPtr_add]
  have hx0_68 : rb_68.x0 = execveAuxvPtr sp0 inputs + BitVec.ofNat 64 (16 * 0) := by
    dsimp only [rb_68]; rw [hauxv_ptr, show BitVec.ofNat 64 (16 * 0) = 0#64 from rfl, BitVec.add_zero]
  let libcBs0 := AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8 (leBytes64 (execveAuxvPtr sp0 inputs))
  have hlibc0_eq :
      AtomSep.Pure.writeSlice (List.replicate libcAtom.size 0#8) 8
        (leBytes64 (execveEnvpPtr sp0 inputs + (BitVec.ofNat 64 (inputs.envp.length + 1)) <<< 3)) = libcBs0 := by
    rw [hauxv_ptr]
  rw [hlibc0_eq]
  have hlibc0_len : libcBs0.length = libcAtom.size := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.writeSlice_length (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)]
    exact List.length_replicate
  have hlibc0_2 : AtomSep.Pure.readSlice libcBs0 2 2 = [0#8, 0#8] := by
    dsimp only [libcBs0]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide) (Or.inl (by decide))]; decide
  have hlibc0_8 : AtomSep.Pure.readSlice libcBs0 8 8 = leBytes64 (execveAuxvPtr sp0 inputs) := by
    dsimp only [libcBs0]
    exact AtomSep.Pure.readSlice_writeSlice_same (by rw [AtomSep.Pure.leBytes64_length, List.length_replicate]; decide)
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, htbl6, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid phdrAddr phnum entryAddr hv
  refine Reaches.mono_pre (by sep_cancel)
    (init_libc_auxv_loop onExit pl
      (StackBelow (rb0.sp - 0x190#64) 96 ∗
        ptsTo (rb0.sp - 0x190#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
        ptsTo ((rb0.sp - 0x190#64) + 0x10#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
        ptsTo ((rb0.sp - 0x190#64) + 0x20#64) .full (leBytes64 rb0.x21) ∗
        ptsToUninit ((rb0.sp - 0x190#64) + 0x28#64) 56 ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ ptsTo tdataVaddr .discarded tdataBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (leBytes64 (execveEnvpPtr sp0 inputs)) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full libcBs0 ∗ BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗ tpidrOwn .full oldTp)
      rb0 (rb0.sp - 0x190#64) sp0 inputs phdrAddr phnum entryAddr
      (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length 0 rb_68 Pure.initAuxTable _
      hv (Nat.zero_add _) (by decide) (framePreserved_of_mk hf_4c') hx0_68 rfl rfl rfl
      (fun rb_84 hf_84 hx4_84 hx20_84 hx21_84 => by
        dsimp only [List.drop_zero]
        exact Reaches.mono_pre (by sep_cancel)
          (init_libc_at_0x84 onExit pl rb0 rb_84 sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
            phdrBytes tdataBytes oldTp
            (Pure.scanAuxvPairs (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr) Pure.initAuxTable)
            stackSzBs (List.replicate hwcapAtom.size 0#8) (List.replicate sysinfoAtom.size 0#8)
            (List.replicate progname_fullAtom.size 0#8) (List.replicate prognameAtom.size 0#8) libcBs0
            hpl (fun libcBs' sysinfoBs' => htls stackSzBs _ libcBs' sysinfoBs') hssp hsp0 hsp_bound
            hf_84 hx4_84 hx20_84 hx21_84
            hphnum_lt hphdr_pos hphdr_len hphdr_bound htls_lt hphdr6 htls_iff
            htls_vaddr htls_filesz htls_memsz htls_align htdata_align htdata_bound htdata_len
            htbl_len htbl3 htbl4 htbl5 htbl6 htbl_uid htbl_gid htbl_sec
            hstack_len List.length_replicate List.length_replicate
            List.length_replicate List.length_replicate hlibc0_len hlibc0_2 hlibc0_8)))

@[fn_spec "__init_libc"]
theorem init_libc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr tdataVaddr : BitVec 64) (tlsIdx : Nat)
    (phdrBytes tdataBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslRustInitLibcPlacement pl)
    (hmemset : AbiCallOk onExit (pl.symAddr "memset") (initLibcRustCtx pl) memsetUninitSpec)
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") (initLibcRustCtx pl)
      (memcpySpec .discarded (List.replicate 48 0#8) tdataBytes)) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcRustCtx pl)
      (initLibcRustSpec pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
        phdrBytes tdataBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr tdataVaddr tlsIdx
    phdrBytes tdataBytes oldTp hpl hmemset hmemcpy

end VerifiedLibraries.MuslRust

end
