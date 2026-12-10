/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapBase
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapMid
public import VerifiedLibraries.Mallocng.Proofs.AllocSlotNewMmapPrep

/-!
# Root `mmap` Group Allocation (`AllocSlotNewMmap`)

Verifies `alloc_slot+0x35c .. 0x4a4` (chaining into `allocSlot_group_init_4a4` from
`AllocSlotNewMmapBase` via helpers from `AllocSlotNewMmapMid` and `AllocSlotNewMmapPrep`):
- `allocSlot_new_mmap_43c`: anonymous `PROT_READ | PROT_WRITE` `mmap` at `0x454`, unreachable
  `MAP_FAILED` branch `0x45c`, `m->flags` upper-52-bit `maplen` bitfield write, `mmap_counter`
  increment, `active_idx` clamping, and pure `insertRootMmapGroup_inv` / `TrimmedRootMmapWitness`
  transition into `allocSlot_group_init_4a4`.
- `allocSlot_new_root_35c`: composes `step_bounces_seq_35c_to_3f0`, `step_override_3f0_to_43c`, and
  `allocSlot_new_mmap_43c` to match `hcont_35c` of `allocSlot_new_cnt_280`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.Mallocng

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## Root `mmap` Execution (`0x43c .. 0x4a4` & `0x35c .. 0x4a4`) -/

set_option maxHeartbeats 400000 in
/-- Steps `alloc_slot+0x43c .. 0x4a4` (anonymous `mmap`, `m->flags` upper bits, `mmap_counter`,
    and `active_idx` clamping) and chains into `allocSlot_group_init_4a4`. -/
theorem allocSlot_new_mmap_43c {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {rb0 rb : MachineRegs} {sc req cnt pgLen : Nat}
    {st0 st3 : Pure.MallocngState} {m : BitVec 64}
    {physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hpre : RootMmapPre sc req cnt pgLen)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv3 : Pure.MallocngStateInv st3) (hcarved : CarvedMetaOk st3 m)
    (hring3 : st3.activeRings[sc]? = some [])
    (hring_lt3 : ∀ k, k < sc → st3.activeRings[k]? = st0.activeRings[k]?)
    (htbl3 : st3.allocTable = st0.allocTable)
    (hmono3 : Pure.AllocSlotMetaMono st0 st3)
    (hpg_le_b2 : pgLen ≤ physBudget2) (hsl2 : 2 ≤ slotsBudget2)
    (hphys_hi2 : physBudget2 ≤ physBudget) (hslots_hi2 : slotsBudget2 ≤ slotsBudget)
    (hextra_fn : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt - 1)
        (Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      AllocSlotExtraPost fastSmall sc req st0 (Pure.insertRootMmapGroupState st5 sc newG)
        st3.groups.length physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2))
    (hphys_cap3 : 4096 * st3.metaAreas.length + (st3.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget2 ≤ maxHeapPhysInit vg)
    (hx19 : rb.x19 = m) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hx26 : rb.x26 = BitVec.ofNat 64 pgLen) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x43c#64)
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st3.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  have hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeps_ctx : ctx ⊢ deps.Ctx :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxAddr := pl.atomAddr malloc_contextAtomId
  rcases hpre with ⟨hsc7, hsc, hcnt1, hcnt32, hbranch⟩
  have hpre_full : RootMmapPre sc req cnt pgLen := ⟨hsc7, hsc, hcnt1, hcnt32, hbranch⟩
  obtain ⟨hpg_mod, hmp_mul, hmp_pos, _, hmp52, hpg_pos, hpg_1m, hpg_id, _hphys_pg, hs16, hfit_pg⟩ :=
    rootMmap_page_props hpre_full hreq_lt
  let mapPages := pgLen / 4096
  have hphys_split : physMem physBudget2 = (physMem pgLen ∗ physMem (physBudget2 - pgLen)) := by
    conv => lhs; rw [show physBudget2 = pgLen + (physBudget2 - pgLen) by omega]
    exact physMem_add pgLen (physBudget2 - pgLen)
  have hslots_split : vaSlotsAt vg slotsBudget2 = (vaSlotsAt vg 2 ∗ vaSlotsAt vg (slotsBudget2 - 2)) := by
    conv => lhs; rw [show slotsBudget2 = 2 + (slotsBudget2 - 2) by omega]
    exact vaSlotsAt_add vg 2 (slotsBudget2 - 2)
  have hsp'_al : sp'.toNat % 16 = 0 :=
    sp_sub96_aligned16 hsp0 (by unfold allocSlotStackNeed at hsp_bound; omega)
  have hcap64 : 64 ≤ allocSlotStackNeed sc - 96 := by unfold allocSlotStackNeed; omega
  have hven_mmap := hpl.ven_as_mmap
  have hmmap_ok : AbiCallOk onExit (pl.symAddr "__mmap") ctx (VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg) := by
    rw [hpl.sym_mmap_alias]
    exact AbiCallOk.mono_ctx hdeps_ctx deps.mmap_anon_rw_zero_vma_ok
  have hpg_toNat : (BitVec.ofNat 64 pgLen).toNat = pgLen := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : pgLen < 2 ^ 64)]
  have hx1_pos : 0 < (BitVec.ofNat 64 pgLen).toNat := by rw [hpg_toNat]; exact hpg_pos
  have hx1_pg_slot : Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat ≤ vg.maxVmaBytes := by
    refine Nat.le_trans ?_ vg.slotBytes_le_maxVmaBytes
    rw [hpg_toNat, hpg_id]
    cases vg
    · have : VaGranularity.gib64.slotBytes = 68719476736 := rfl; omega
    · have : VaGranularity.gib2.slotBytes = 2147483648 := rfl; omega
    · have : VaGranularity.gib1.slotBytes = 1073741824 := rfl; omega
    · have : VaGranularity.mib512.slotBytes = 536870912 := rfl; omega
    · have : VaGranularity.mib256.slotBytes = 268435456 := rfl; omega
    · have : VaGranularity.mib64.slotBytes = 67108864 := rfl; omega
  have hmmap_pre :
      True ∧
      0 < (BitVec.ofNat 64 pgLen).toNat ∧
      Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat ≤ vg.maxVmaBytes ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)) = 3#32 ∧
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 34#32 ∨
       BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 34#64)) = 131106#32) ∧
      BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551615#64)) = 4294967295#32 ∧
      True :=
    ⟨trivial, hx1_pos, hx1_pg_slot, rfl, Or.inl rfl, rfl, trivial⟩
  have hrb0 : rb = MachineRegs.mk rb.x0 rb.x1 rb.x2 rb.x3 rb.x4 rb.x5 rb.x6 rb.x7 rb.x8 rb.x9
      rb.x10 rb.x11 rb.x12 rb.x13 rb.x14 rb.x15 rb.x16 rb.x17 rb.x18 m
      (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 sc) (Arm64.Obj.pageOf ctxAddr) (BitVec.ofNat 64 sc)
      (BitVec.ofNat 64 (Pure.sizeClassStride sc)) rb.x25 (BitVec.ofNat 64 pgLen) rb.x27 rb.x28
      rb.x29 rb.x30 sp' rb.pstate rb.fpsr (etaSimd rb.simd) := by
    dsimp only [ctxAddr, sp', etaSimd]
    conv => lhs; rw [MachineRegs.eta_eq rb, hx19, hx20, hx21, hx22, hmca, hx23, hx24, hx26,
      hsimd.sp_eq, AtomSep.SimdRegs.eta_eq rb.simd]
  rw [allocMetaStateSep_eq_mmap_split pl st3 physBudget2 slotsBudget2, hphys_split, hslots_split,
      ← show Arm64.pageAlignUp (BitVec.ofNat 64 pgLen).toNat = pgLen by rw [hpg_toNat, hpg_id], hrb0]
  unfold allocSlotFullStackSep
  sym_steps 6
  sym_call hmmap_ok
  rw [hpg_toNat, hpg_id]
  refine Reaches.assert_pure (φ := MMAP_MIN_ADDR ≤ rb_ret.x0.toNat ∧
      rb_ret.x0.toNat % PAGE_SIZE = 0 ∧
      rb_ret.x0.toNat + pgLen ≤ USER_VA_LIMIT) (by sep_frame) ?_
  rintro ⟨hgrp_min, hgrp_pg, hgrp_va⟩
  let grpAddr := rb_ret.x0
  have hsimd_ret : AllocSlotSimd rb0 rb_ret := by
    refine AllocSlotSimd.of_call ?_ hcs
    exact ⟨rfl, hsimd.d8_eq, hsimd.d9_eq, hsimd.d10_eq, hsimd.d11_eq,
      hsimd.d12_eq, hsimd.d13_eq, hsimd.d14_eq, hsimd.d15_eq⟩
  have hx19_r : rb_ret.x19 = m := hcs.x19_eq
  have hx20_r : rb_ret.x20 = BitVec.ofNat 64 cnt := hcs.x20_eq
  have hx21_r : rb_ret.x21 = BitVec.ofNat 64 sc := hcs.x21_eq
  have hx22_r : rb_ret.x22 = Arm64.Obj.pageOf ctxAddr := hcs.x22_eq
  have hx23_r : rb_ret.x23 = BitVec.ofNat 64 sc := hcs.x23_eq
  have hx24_r : rb_ret.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc) := hcs.x24_eq
  have hx26_r : rb_ret.x26 = BitVec.ofNat 64 pgLen := hcs.x26_eq
  have hrb_ret_eq : rb_ret = MachineRegs.mk grpAddr rb_ret.x1 rb_ret.x2 rb_ret.x3 rb_ret.x4 rb_ret.x5
      rb_ret.x6 rb_ret.x7 rb_ret.x8 rb_ret.x9 rb_ret.x10 rb_ret.x11 rb_ret.x12 rb_ret.x13 rb_ret.x14
      rb_ret.x15 rb_ret.x16 rb_ret.x17 rb_ret.x18 m (BitVec.ofNat 64 cnt) (BitVec.ofNat 64 sc)
      (Arm64.Obj.pageOf ctxAddr) (BitVec.ofNat 64 sc) (BitVec.ofNat 64 (Pure.sizeClassStride sc))
      rb_ret.x25 (BitVec.ofNat 64 pgLen) rb_ret.x27 rb_ret.x28 rb_ret.x29 rb_ret.x30 sp'
      rb_ret.pstate rb_ret.fpsr (etaSimd rb_ret.simd) := by
    dsimp only [grpAddr, etaSimd]
    conv => lhs; rw [MachineRegs.eta_eq rb_ret, hx19_r, hx20_r, hx21_r, hx22_r, hx23_r, hx24_r, hx26_r,
      hsimd_ret.sp_eq, AtomSep.SimdRegs.eta_eq rb_ret.simd]
  rw [hrb_ret_eq]
  sym_steps 1; sym_branch hcmn
  · exfalso
    have hpow_va : USER_VA_LIMIT + 1 < 2 ^ 64 := by decide
    have hlt : grpAddr.toNat + 1 < 2 ^ 64 := by dsimp only [grpAddr]; omega
    have hadd_nz : grpAddr + 1#64 ≠ 0#64 := by
      intro hz
      have hzn : (grpAddr + 1#64).toNat = 0 := by rw [hz]; rfl
      rw [BitVec.toNat_add] at hzn
      change (grpAddr.toNat + 1) % 2 ^ 64 = 0 at hzn
      rw [Nat.mod_eq_of_lt hlt] at hzn; omega
    exact absurd (eq_of_beq hcmn) hadd_nz
  · clear hcmn
    have hpow : USER_VA_LIMIT < 2 ^ 64 := by decide
    have hm_al := hcarved.align8
    have hm_lim : m.toNat + 40 ≤ USER_VA_LIMIT := hcarved.va_bound
    have hm32_al : (m + 32#64).toNat % 8 = 0 ∧ (m + 32#64).toNat + 8 ≤ 2 ^ 64 := by
      have h32 : (m + 32#64).toNat = m.toNat + 32 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : m.toNat + 32 < 2 ^ 64)]
      exact ⟨by omega, by omega⟩
    have hm_split : ptsToUninit (m + 16#64) 24 =
        (ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗
          ptsToUninit (m + 28#64) 4 ∗ ptsToUninit (m + 32#64) 8) := by
      rw [show (24 : Nat) = 8 + (4 + (4 + 8)) from rfl,
          ptsToUninit_add (by decide), show (m + 16#64) + BitVec.ofNat 64 8 = m + 24#64 by bv_omega,
          ptsToUninit_add (by decide), show (m + 24#64) + BitVec.ofNat 64 4 = m + 28#64 by bv_omega,
          ptsToUninit_add (by decide), show (m + 28#64) + BitVec.ofNat 64 4 = m + 32#64 by bv_omega]
    have hlsr12 : (BitVec.ofNat 64 pgLen) >>> 12 = BitVec.ofNat 64 mapPages := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, hpg_toNat, BitVec.toNat_ofNat,
          Nat.shiftRight_eq_div_pow, show 2 ^ 12 = 4096 by decide,
          Nat.mod_eq_of_lt (by dsimp only [mapPages]; omega)]
    sym_steps 2
    -- At `0x468`: `ldr x3, [x19, #0x20]` over `ptsToUninit (m + 32#64) 8`
    refine cnt_reaches_with_regs fun rb_468 hrb_468 => ?_
    have hx19_468 : rb_468.x19 = m := by subst hrb_468; rfl
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb_468 ∗ ptsToUninit (m + 32#64) 8 ∗
        (allocSlotFullStackSep rb0 sp' sc ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
          ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
          ptsTo grpAddr .full (List.replicate pgLen 0#8) ∗ anonRange grpAddr pgLen ∗
          vmaTokenAt vg grpAddr pgLen ∗
          ptsToU32 (pl.atomAddr malloc_contextAtom.id + 0x0c#64) .full (BitVec.ofNat 32 st3.mmapCounter) ∗
          physMem (physBudget2 - pgLen) ∗ vaSlotsAt vg (slotsBudget2 - 2) ∗ mallocCtxMmapFrameSep pl st3 ∗
          sepList (groupSepAt vg) st3.groups))
      (by unfold allocSlotFullStackSep; rw [hm_split]; sep_frame) ?_
    let inst468 : Instr := .ldr .W64 .X64 false (.gpr 3#5) (.Offset (.gpr 19#5) 32#64)
    have hdec468 : Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x468) = some inst468 := by
      have hw : word32OfBytesLE alloc_slotAtom.bytes 0x468 = 0xf9401263#32 := by decide +kernel
      rw [hw]; decide
    have had468 : AtomSep.evalMemReadAddr? (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 0x468)
        inst468 rb_468 = some (m + 32#64, 8) := by
      dsimp only [inst468, AtomSep.evalMemReadAddr?, AtomSep.evalAddrModePure, MemWidth.bytes]
      have hr19 : rb_468.readReg64 (.gpr 19#5) = rb_468.x19 := rfl
      rw [hr19, hx19_468]
    refine step_noReloc_read_uninit deps hcode (off := 0x468) (inst := inst468)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide) hdec468 rfl had468 ?_
    intro bs8 hbs8
    refine ⟨_, rfl, ?_⟩
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0x468 + 4#64 = 0x46c#64 from rfl]
    generalize hw_raw_eq : AtomSep.decodeMemSizedPure .X64 false bs8 0 = w_raw
    subst hrb_468
    dsimp only [AtomSep.evalAddrModePure, AtomSep.applyAddrWritebackPure,
      MachineRegs.writeReg, MachineRegs.writeGpr]
    have h0c_al : (ctxAddr + 0x0c#64).toNat % 4 = 0 ∧ (ctxAddr + 0x0c#64).toNat + 4 ≤ 2 ^ 64 := by
      have hal := hpl.ctx_align
      have hbnd := hpl.ctx_bound
      rw [hmca] at hal hbnd; dsimp only [ctxAddr]
      have h12 : (pl.atomAddr malloc_contextAtomId + 0x0c#64).toNat =
          (pl.atomAddr malloc_contextAtomId).toNat + 12 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 12 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega)]
      exact ⟨by omega, by omega⟩
    rw [hmca]
    sym_steps 1; rw [add_pageOf_lo12Of]; sym_steps 4
    -- Now at `0x480` (`str x3, [x19, #0x20]`): capture `w_flags0` and step through `0x4a4`!
    sym_steps 9
    refine cnt_reaches_with_regs fun rb_4a4 hrb_4a4 => ?_
    let activeIdx := Nat.min (cnt - 1) (4080 / Pure.sizeClassStride sc - 1)
    let physBudget' := physBudget2 - pgLen
    let slotsBudget' := slotsBudget2 - 2
    let mc' := (st3.mmapCounter + 1) % 2 ^ 32
    let st4 : Pure.MallocngState := { st3 with mmapCounter := mc' }
    have hinv3_lens : st3.usageByClass.length = 48 ∧ st3.unmapSeq.length = 32 ∧ st3.bounces.length = 32 := by
      rcases hinv3 with ⟨_, _, _, _, hu, hun, hb, _⟩; exact ⟨hu, hun, hb⟩
    let st5 : Pure.MallocngState := { st4 with
      usageByClass := st4.usageByClass.set sc
        (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt) }
    have hinv5_pair : Pure.MallocngStateInv st5 ∧ st5.allocTable = st3.allocTable :=
      Pure.updateAuxCounters_inv hinv3
        (mmapCnt' := mc')
        (usage' := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt))
        (unmap' := st3.unmapSeq) (bounces' := st3.bounces) (seq' := st3.seq)
        (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
        (by rw [List.length_set]; exact hinv3_lens.1) hinv3_lens.2.1 hinv3_lens.2.2
    obtain ⟨hinv5, htbl5⟩ := hinv5_pair
    let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt - 1) activeIdx mapPages none
    let st' := Pure.insertRootMmapGroupState st5 sc newG
    have hcnt_sub : (cnt - 1) + 1 = cnt := by omega
    have hact_clamp := clamp_active_bv hsc hcnt1 hcnt32
    have hgrp_nz : grpAddr ≠ 0#64 := by
      intro hz; dsimp only [grpAddr] at hz; rw [hz] at hgrp_min; simp [MMAP_MIN_ADDR] at hgrp_min
    have hgrp_al16 : grpAddr.toNat % 16 = 0 := by
      change grpAddr.toNat % 4096 = 0 at hgrp_pg; omega
    have hmc_bv : BitVec.ofNat 32 st3.mmapCounter + 1#32 = BitVec.ofNat 32 mc' := by
      dsimp only [mc']; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      simp
    have hmax_le : maxHeapPhysInit vg ≤ Pure.MAX_HEAP_PHYS_INIT := by cases vg <;> decide
    have hok : Pure.AllocSlotPostOk sc req st' st3.groups.length := by
      by_cases hfull : Pure.sizeClassStride sc ≤ Pure.groupStride sc (cnt - 1) mapPages
      · have hoff_b : cnt * Pure.groupStride sc (cnt - 1) mapPages ≤ 0xfffff ∨ cnt - 1 = 0 := by
          by_cases hc1 : cnt = 1
          · exact Or.inr (by omega)
          · left
            rw [Pure.groupStride_multi_slot hsc (Or.inl (by omega))]
            rcases hbranch with ⟨hp, _, _⟩ | ⟨hc1', _, _⟩
            · exact hp
            · exact absurd hc1' hc1
        have hlast0_sc : cnt - 1 = 0 → 28 ≤ sc ∨ (sc = 27 ∧ mapPages = 1) := by
          intro hl0
          have hc1 : cnt = 1 := by omega
          rcases hbranch with ⟨_, hpg_eq, hc1_27⟩ | ⟨_, hsc28, _⟩
          · have h27 := hc1_27 hc1
            by_cases h28 : 28 ≤ sc
            · exact Or.inl h28
            · have hsc27 : sc = 27 := by omega
              right; refine ⟨hsc27, ?_⟩
              have hs27 : Pure.sizeClassStride 27 = 4080 := by decide
              dsimp only [mapPages]
              rw [hpg_eq, hc1, hsc27, hs27]
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
          · exact Or.inl hsc28
        obtain ⟨hinv', _, _⟩ := Pure.insertRootMmapGroup_inv hinv5 hcarved.init_eq hsc hring3
          hcarved.nz hcarved.carved hcarved.not_free hcarved.fresh
          hgrp_nz hgrp_min hgrp_pg (by rw [hmp_mul]; exact hgrp_va)
          hmp_pos (by omega) hact_clamp.2 (by rw [hcnt_sub, hmp_mul]; exact hfit_pg)
          (by rw [hcnt_sub]; exact hoff_b) hfull
          (by dsimp only [st5, st4]; rw [hmp_mul]; omega)
          (fun h0 => by omega) hlast0_sc (by omega) (hdr3 := none)
        have hgPos : st3.groups.length < st'.groups.length := by
          dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]; simp
        have hg_at : st'.groups[st3.groups.length]'hgPos = newG :=
          (List.getElem_append_right (Nat.le_refl st3.groups.length)).trans (by simp)
        obtain ⟨_, hmask_ne, _⟩ := Pure.newGroupMask_props hact_clamp.2 (by omega : cnt - 1 < 32)
        refine Pure.AllocSlotPostOk.of_inv hinv' hgPos (by rw [hg_at]; rfl) (by rw [hg_at]; exact hmask_ne) ?_
        rw [hg_at]; change req + 4 ≤ Pure.groupStride sc (cnt - 1) mapPages; omega
      · -- Trimmed single-slot `mmap` (`cnt = 1`, `28 ≤ sc`, `pgLen = pageAlignUp (req + 20)`):
        rcases hbranch with ⟨_, hpg_eq, _⟩ | ⟨hc1, hsc28, hpg_eq⟩
        · exfalso; apply hfull
          unfold Pure.groupStride; simp only [hsc, ↓reduceIte]
          split
          · dsimp only [mapPages]; rw [hmp_mul, hpg_eq]
            have : cnt * Pure.sizeClassStride sc + 16 ≤
                Arm64.Process.pageAlignUp (cnt * Pure.sizeClassStride sc + 16) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            have := Nat.mul_le_mul_right (Pure.sizeClassStride sc) hcnt1; omega
          · exact Nat.le_refl _
        · subst hc1
          have hact0 : activeIdx = 0 := by dsimp only [activeIdx]; omega
          refine Or.inr ⟨st5, m, grpAddr, mapPages, none, ?_, ?_, rfl⟩
          · refine ⟨by omega, hsc, hinv5, hcarved.init_eq, hring3, hcarved.nz, hcarved.carved,
              hcarved.not_free, hcarved.fresh, hgrp_nz, hgrp_min, hgrp_pg,
              by rw [hmp_mul]; exact hgrp_va, hmp_pos, ?_,
              by dsimp only [st5, st4]; rw [hmp_mul]; omega, by omega⟩
            unfold Pure.groupStride; dsimp only [mapPages]
            simp only [hsc, hmp_pos, decide_true, beq_self_eq_true, Bool.true_and, ↓reduceIte]
            rw [hmp_mul, hpg_eq]
            have : req + 20 ≤ Arm64.Process.pageAlignUp (req + 20) := by
              unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize; omega
            omega
          · dsimp only [st', newG]; rw [hact0]
    obtain ⟨hact_head, hact_other⟩ := activeHeadMetaAddr_insertRoot hinv5 hsc rfl (newG := newG)
    have hnon_act : mallocCtxNonActiveSepAt vg ctxAddr st' sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr st5 sc physBudget' slotsBudget' :=
      mallocCtxNonActiveSepAt_congr_ring ctxAddr physBudget' slotsBudget'
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hact_other
    -- Extract the exact `w_flags0` written at `0x480` and verify its upper 52 bits:
    let w_flags0 : BitVec 64 := (w_raw &&& 0xfff#64) ||| ((BitVec.ofNat 64 mapPages &&& 0xfffffffffffff#64) <<< 12)
    have hw_flags_hi : (w_flags0 &&& 0xfffffffffffff000#64) = BitVec.ofNat 64 mapPages <<< 12 := by
      have hmp_mask : BitVec.ofNat 64 mapPages &&& 0xfffffffffffff#64 = BitVec.ofNat 64 mapPages := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mapPages < 2 ^ 64)]
        change mapPages &&& (2 ^ 52 - 1) = mapPages
        rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hmp52]
      dsimp only [w_flags0]; rw [hmp_mask]
      ext i hi; rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
        mask12_getLsbD, mask52hi_getLsbD hi, hi, decide_true]
      by_cases h12 : i < 12 <;> simp [h12]
    have hzero_bupd := zeroPage_to_newGroupSep (vg := vg) newG rfl hmp_pos hs16
      (by dsimp only [newG, Pure.mkRootMmapGroup, Pure.GroupDesc.stride]; rw [hcnt_sub, hmp_mul]; exact hfit_pg)
      (by dsimp only [newG, Pure.mkRootMmapGroup]; rw [hmp_mul]; exact hgrp_va)
    have hmp_pg_eq : newG.mapPages * 4096 = pgLen := by dsimp only [newG, Pure.mkRootMmapGroup]; exact hmp_mul
    rw [hmp_pg_eq] at hzero_bupd
    refine Reaches.bupd_left (Q := ctx ∗ regsOwn rb_4a4 ∗ allocSlotFullStackSep rb0 sp' sc ∗
        allocMetaStateSepAt vg pl st4 physBudget' slotsBudget' ∗ sepList (groupSepAt vg) st3.groups ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
        ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
        ptsToU64 (m + 32#64) .full w_flags0 ∗
        ptsToUninit newG.groupAddr 8 ∗ ptsToUninit (newG.groupAddr + 8#64) 1 ∗
        ptsToUninit (newG.groupAddr + 9#64) 3 ∗ newGroupBodyTailSepAt vg newG)
      (by
        rw [allocMetaStateSep_eq_mmap_split pl st4 physBudget' slotsBudget',
            mallocCtxMmapFrameSep_set_mc pl st3 mc', hmca]
        have hbfm_ne : (Arm64.BitfieldOp.BFM == Arm64.BitfieldOp.UBFM) = false := rfl
        have hubfm_eq : (Arm64.BitfieldOp.UBFM == Arm64.BitfieldOp.UBFM) = true := rfl
        have hsh52 : Nat.shiftLeft 1 52 - 1 = 0xfffffffffffff := rfl
        simp only [hbfm_ne, hubfm_eq, hsh52, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hflags_bv :
            (w_raw &&& ~~~(0xfffffffffffff#64 <<< 12) |||
              ((BitVec.ofNat 64 pgLen >>> 12 &&& 0xfffffffffffff#64) <<< 12)) = w_flags0 := by
          dsimp only [w_flags0]
          rw [hlsr12, show ~~~(0xfffffffffffff#64 <<< 12) = 0xfff#64 from rfl]
        have hflags_eq : ptsTo (m + 32#64) .full (leBytes64 w_flags0) =
            ptsToU64 (m + 32#64) .full w_flags0 := rfl
        have htr1 : BitVec.truncate 32 1#64 = 1#32 := rfl
        have hst4_mc : st4.mmapCounter = mc' := rfl
        have hng_ga : newG.groupAddr = grpAddr := rfl
        rw [hflags_bv, hflags_eq, htr1, hmc_bv, hst4_mc]
        let F_mmap : SepProp :=
          ctx ∗ regsOwn rb_4a4 ∗ allocSlotFullStackSep rb0 sp' sc ∗
          (ptsToU32 (pl.atomAddr malloc_contextAtomId + 0x0c#64) .full (BitVec.ofNat 32 mc') ∗
            physMem physBudget' ∗ vaSlotsAt vg slotsBudget' ∗ mallocCtxMmapFrameSep pl st3) ∗
          sepList (groupSepAt vg) st3.groups ∗
          ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗
          ptsToUninit (m + 16#64) 8 ∗ ptsToUninit (m + 24#64) 4 ∗ ptsToUninit (m + 28#64) 4 ∗
          ptsToU64 (m + 32#64) .full w_flags0
        refine Entails.trans (Q := (ptsTo newG.groupAddr .full (List.replicate pgLen 0#8) ∗
            anonRange newG.groupAddr pgLen ∗ vmaTokenAt vg newG.groupAddr pgLen) ∗ F_mmap)
          (by dsimp only [F_mmap, physBudget', slotsBudget']; rw [hng_ga]; sep_frame) ?_
        exact Entails.trans (sepConj_mono_left F_mmap hzero_bupd)
          (Entails.trans (bupd_frame_r _ F_mmap)
            (bupd_mono (by dsimp only [F_mmap]; sep_frame)))) ?_
    have hsimd_4a4 : AllocSlotSimd rb0 rb_4a4 := by
      subst hrb_4a4
      exact ⟨rfl, hsimd_ret.d8_eq, hsimd_ret.d9_eq, hsimd_ret.d10_eq, hsimd_ret.d11_eq,
        hsimd_ret.d12_eq, hsimd_ret.d13_eq, hsimd_ret.d14_eq, hsimd_ret.d15_eq⟩
    have hregs_4a4 :
        rb_4a4.x1 = BitVec.ofNat 64 activeIdx ∧
        rb_4a4.x2 = BitVec.ofNat 64 (cnt - 1) ∧
        (BitVec.truncate 32 rb_4a4.x21 &&& 0x3f#32) = BitVec.ofNat 32 sc ∧
        rb_4a4.x28 = BitVec.ofNat 64 ((cnt - 1) + 1) := by
      subst hrb_4a4; dsimp only [activeIdx]
      refine (fun (s : Fin 48) (c : Fin 33) (hs : s.val = sc) (hc : c.val = cnt) => ?_)
        ⟨sc, hsc⟩ ⟨cnt, by omega⟩ rfl rfl
      have hc1' : 1 ≤ c.val := by rw [hc]; exact hcnt1
      rw [← hs, ← hc]; clear hs hc
      revert c s hc1'; decide
    have htbl_st' : st'.allocTable = st0.allocTable := by
      have hhit_none : Pure.groupAllocHit newG = fun _ => none := by
        funext aid
        unfold Pure.groupAllocHit
        dsimp only [newG, Pure.mkRootMmapGroup]
        exact Pure.zipIdx_findSome_replicate_none _ _ 0 _ (fun _ => rfl)
      have htbl_eq5 : st'.allocTable = st5.allocTable := by
        funext aid
        unfold Pure.MallocngState.allocTable
        dsimp only [st', Pure.insertRootMmapGroupState]
        rw [List.findSome?_append, List.findSome?_cons, List.findSome?_nil,
            show Pure.groupAllocHit newG aid = none from congrFun hhit_none aid]
        cases st5.groups.findSome? (Pure.groupAllocHit · aid) <;> rfl
      exact htbl_eq5.trans (htbl5.trans htbl3)
    have hring'_sc : st'.activeRings[sc]? = some [newG.groupId] := by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]
      rw [List.getElem?_set_self (by have := (inv_activeRings_wf hinv3).1; omega)]
    have hring'_lt : ∀ k, k < sc → st'.activeRings[k]? = st0.activeRings[k]? := fun k hk => by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4]
      rw [List.getElem?_set_ne (by omega)]
      exact hring_lt3 k hk
    have hnon_act' : mallocCtxNonActiveSepAt vg ctxAddr st' sc physBudget' slotsBudget' =
        mallocCtxNonActiveSepAt vg ctxAddr
          { st4 with
            usageByClass := st4.usageByClass.set sc
              (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1)) }
          sc physBudget' slotsBudget' := by
      have heq5 : { st4 with
          usageByClass := st4.usageByClass.set sc
            (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 (newG.lastIdx + 1)) } = st5 := by
        dsimp only [st5, newG, Pure.mkRootMmapGroup]; rw [hcnt_sub]
      rw [heq5]; exact hnon_act
    have hphys_cap' : 4096 * st'.metaAreas.length +
        (st'.groups.map Pure.GroupDesc.physBytes).sum + physBudget' ≤ maxHeapPhysInit vg := by
      dsimp only [st', Pure.insertRootMmapGroupState, st5, st4, newG, Pure.mkRootMmapGroup,
        physBudget', mapPages]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      dsimp only [Pure.GroupDesc.physBytes]
      rw [hmp_mul]
      exact (fun {m g p b2 lim : Nat} (hc : m + g + b2 ≤ lim) (hp : p ≤ b2) =>
        (by omega : m + (g + p) + (b2 - p) ≤ lim)) hphys_cap3 hpg_le_b2
    have hg_lim' : newG.groupAddr.toNat + 16 ≤ USER_VA_LIMIT := by
      dsimp only [newG, Pure.mkRootMmapGroup, grpAddr]
      exact (fun {x p lim : Nat} (hva : x + p ≤ lim) (hp : 0 < p) (hm : p % 4096 = 0) =>
        (by omega : x + 16 ≤ lim)) hgrp_va hpg_pos hpg_mod
    have hlast' : newG.lastIdx < 32 := by
      dsimp only [newG, Pure.mkRootMmapGroup]
      exact (fun {c : Nat} (h : c ≤ 32) => (by omega : c - 1 < 32)) hcnt32
    have hphys_hi' : physBudget' ≤ physBudget :=
      (fun {a b c : Nat} (h : b ≤ a) => (by omega : b - c ≤ a)) hphys_hi2
    have hslots_hi' : slotsBudget' ≤ slotsBudget :=
      (fun {a b : Nat} (h : b ≤ a) => (by omega : b - 2 ≤ a)) hslots_hi2
    exact allocSlot_group_init_4a4 (vg := vg) (st_in := st4) (st' := st') (prevGroups := st3.groups)
      (newG := newG) (w_flags0 := w_flags0)
      deps hpl hcode hsp0 hsp_bound hsimd_4a4 hsc
      hcarved.align8 hcarved.va_bound hgrp_al16 hg_lim'
      rfl rfl rfl rfl hact_clamp.2 hlast' hmp52
      rfl rfl hw_flags_hi
      (by subst hrb_4a4; rfl) hregs_4a4.1 hregs_4a4.2.1 (by subst hrb_4a4; rfl)
      hregs_4a4.2.2.1 (by subst hrb_4a4; dsimp only [ctxAddr]; rw [hmca])
      (by subst hrb_4a4; rfl) hregs_4a4.2.2.2
      hinv3_lens.1 hring3 rfl hok (allocSlotMetaMono_of_metaAreas_eq hmono3 rfl)
      hring'_sc hring'_lt htbl_st' hact_head hnon_act'
      (hextra_fn grpAddr) hphys_hi' hslots_hi' hphys_cap'

private theorem allocSlot_root_mmap_extra {fastSmall : Bool}
    {sc req cnt cnt' pgLen physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    {st0 st1 st2 st3 : Pure.MallocngState} {m x5 : BitVec 64}
    (hinv0 : Pure.MallocngStateInv st0)
    (hrel1 : AllocSlotPreActRel st0 st1)
    (husg1 : st1.usageByClass = st0.usageByClass)
    (hmasks1 : ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
      (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
      (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask)
    (hinv2 : Pure.MallocngStateInv st2)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hinv3 : Pure.MallocngStateInv st3)
    (hgrps3 : st3.groups = st2.groups) (hrings3 : st3.activeRings = st2.activeRings)
    (hmas3 : st3.metaAreas = st2.metaAreas) (hfmr3 : st3.freeMetaRing = st2.freeMetaRing)
    (husg3 : st3.usageByClass = st2.usageByClass) (havc3 : st3.availMetaCount = st2.availMetaCount)
    (hngid3 : st3.nextGroupId = st2.nextGroupId)
    (hpre : RootMmapPre sc req cnt' pgLen)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hgt2048 : 2048 < cnt * Pure.sizeClassStride sc + 16)
    (h39_x5 : 39 ≤ sc → x5 = 0#64)
    (hchoice : RootMmapChoice sc req cnt cnt' pgLen x5)
    (higuard : RootCntInUseGuard sc req cnt cnt' pgLen (Pure.rootCntOverrideUsageBv st3 sc))
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget)
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2) (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2) :
    pgLen ≤ physBudget2 ∧ 2 ≤ slotsBudget2 ∧
    (∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      AllocSlotExtraPost fastSmall sc req st0 (Pure.insertRootMmapGroupState st5 sc newG)
        st3.groups.length physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2)) := by
  rcases hpre with ⟨hsc7, hsc, hcnt1', hcnt32', hbranch⟩
  have hpre_full : RootMmapPre sc req cnt' pgLen := ⟨hsc7, hsc, hcnt1', hcnt32', hbranch⟩
  obtain ⟨hpg_mod, hmp_mul, hmp_pos, _, _, hpg_pos, _, _, hphys_pg, _, _⟩ :=
    rootMmap_page_props hpre_full hreq_lt
  have hgrps2 : st2.groups = st1.groups := ham2.2.2.1
  have husg2 : st2.usageByClass = st1.usageByClass := ham2.2.2.2.2.1
  have hngid2 : st2.nextGroupId = st1.nextGroupId := ham2.2.2.2.2.2.2.2.2.2.1
  have hall0_sc : ∀ g0 ∈ st0.groups, g0.sc = sc → g0.availMask = 0#32 ∧ g0.freedMask = 0#32 := by
    intro g0 hg0 hg0_sc
    obtain ⟨i, hi0, rfl⟩ := List.getElem_of_mem hg0
    have hi1 : i < st1.groups.length := hrel1.2.1.symm ▸ hi0
    have hi2 : i < st2.groups.length := hgrps2.symm ▸ hi1
    have h21 : st2.groups[i]'hi2 = st1.groups[i]'hi1 := by simp [hgrps2]
    have hc2 : (st2.groups[i]'hi2).sc = sc := by rw [h21, (hrel1.2.2.1 i hi1 hi0).2.1, hg0_sc]
    obtain ⟨hav2, hfm2, _⟩ := Pure.empty_ring_group_all_nonFree hinv2 hsc hring2 (List.getElem_mem hi2) hc2
    rw [h21, (hmasks1 i hi1 hi0).1] at hav2; rw [h21, (hmasks1 i hi1 hi0).2] at hfm2
    exact ⟨hav2, hfm2⟩
  have hextra10 := AllocSlotExtraPost_of_preActRel true sc req
    (gPos := 0) (physBudget := 0) (slotsBudget := 0) hrel1
  have hphys10 : (st1.groups.map Pure.GroupDesc.physBytes).sum = (st0.groups.map Pure.GroupDesc.physBytes).sum := by
    rcases hextra10.2.2.2.2.2.2.2.2 with ⟨_, hp, _, _⟩ | ⟨_, _, _, _, _, _, _, _, hs2, _⟩
    · exact hp
    · omega
  have hcnt_sub : (cnt' - 1) + 1 = cnt' := by omega
  have hng_dummy : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      newG.userAllocCount = 0 ∧ newG.physBytes = pgLen ∧ newG.groupId = st0.nextGroupId ∧
      (newG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] := by
    intro grpAddr st5 newG
    refine ⟨?_, hmp_mul, ?_, ?_⟩
    · unfold Pure.GroupDesc.userAllocCount Pure.slotUserAllocCount
      dsimp only [newG, Pure.mkRootMmapGroup]; simp
    · dsimp only [newG, Pure.mkRootMmapGroup, st5]
      rw [hngid3, hngid2, hrel1.2.2.2.2.2]
    · dsimp only [newG, Pure.mkRootMmapGroup]
      generalize (cnt' - 1) + 1 = len
      induction len with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih]
  have hpool_st' : ∀ grpAddr : BitVec 64, ∀ k, Pure.PoolStructInvWithInFlight st0 k →
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      Pure.PoolStructInvExceptAt (Pure.insertRootMmapGroupState st5 sc newG) st3.groups.length k := by
    intro grpAddr k hp0 st5 newG
    have hp2 := (hstep2.poolStructInvWithInFlight (hrel1.1 k hp0) ham2).1
    let st4 : Pure.MallocngState := { st3 with mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32 }
    have hinv4 : Pure.MallocngStateInv st4 :=
      (Pure.updateAuxCounters_inv hinv3 (Nat.mod_lt _ (by decide : 0 < 2 ^ 32))
        hinv3.2.2.2.2.1 hinv3.2.2.2.2.2.1 hinv3.2.2.2.2.2.2.1).1
    have hp4 : Pure.PoolStructInvWithInFlight st4 (k + 1) :=
      ⟨fun s hs => by dsimp only [st4]; rw [husg3, hgrps3]; exact hp2.usage_sum s hs,
       fun g hg hf => by dsimp only [st4] at hg ⊢; rw [hgrps3] at hg ⊢; rw [hrings3]; exact hp2.all_free_ring g hg hf,
       fun g hg hm => by dsimp only [st4] at hg; rw [hgrps3] at hg; exact hp2.nested_sc_bound g hg hm,
       by dsimp only [st4]; rw [hmas3, hgrps3, hfmr3, havc3]; exact hp2.meta_supply,
       fun g hg pg hpg idx hp => by dsimp only [st4] at hg hpg; rw [hgrps3] at hg hpg; exact hp2.nested_gid_lt g hg pg hpg idx hp⟩
    have hins := (Pure.PoolStructInvExceptAt_insertRootMmapGroup (metaAddr := m) (groupAddr := grpAddr)
      (activeIdx := Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (hdr3 := none)
      hinv4 hp4 hsc (by dsimp only [st4]; rw [hrings3]; exact hring2) hmp_pos (by omega : cnt' - 1 < 32)).1
    have heq : Pure.insertRootMmapGroupState st5 sc newG =
        { Pure.insertRootMmapGroupState st4 sc
            (Pure.mkRootMmapGroup st4 m grpAddr sc (cnt' - 1)
              (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none) with
          usageByClass := st4.usageByClass.set sc
            (st4.usageByClass.getD sc 0#64 + BitVec.ofNat 64 ((cnt' - 1) + 1)) } := by
      dsimp only [st5, st4, newG, Pure.insertRootMmapGroupState, Pure.mkRootMmapGroup]
      rw [hcnt_sub]
    rw [heq]; exact hins
  have hbase_st' : ∀ grpAddr : BitVec 64,
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 ∧
      Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 ∧
      (∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo = Pure.slottedUserAllocCountAfter st0 gidLo) ∧
      st0.nextGroupId ≤ st'.nextGroupId ∧
      AllocSlotGroupsRel st0 st' := by
    intro grpAddr st5 newG st'
    obtain ⟨hua0, _, hgid_ng, hfilt0⟩ := hng_dummy grpAddr
    change newG.userAllocCount = 0 at hua0
    change newG.groupId = st0.nextGroupId at hgid_ng
    change (newG.slots.filterMap fun sl => match sl with | .userAlloc _ r _ => some r | _ => none) = [] at hfilt0
    have hsl' : Pure.slottedUserAllocCount st' = Pure.slottedUserAllocCount st0 := by
      unfold Pure.slottedUserAllocCount
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (·.sc < 48)).map Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.1
    have hmm' : Pure.mmap63UserAllocCount st' = Pure.mmap63UserAllocCount st0 := by
      unfold Pure.mmap63UserAllocCount
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (·.sc == Pure.MMAP_SC)).map Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.2.1
    have hsla' : ∀ gidLo, Pure.slottedUserAllocCountAfter st' gidLo =
        Pure.slottedUserAllocCountAfter st0 gidLo := fun gidLo => by
      unfold Pure.slottedUserAllocCountAfter
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.filter_append]
      have : (([newG].filter (fun g => decide (g.sc < 48 ∧ gidLo ≤ g.groupId))).map
          Pure.GroupDesc.userAllocCount).sum = 0 := by
        unfold List.filter
        split
        · simp [hua0]
        · rfl
      rw [List.map_append, List.sum_append, this, Nat.add_zero]; exact hextra10.2.2.2.1 gidLo
    refine ⟨hsl', hmm', hsla', ?_, ⟨?_, ?_⟩⟩
    · dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hngid3, hngid2, hrel1.2.2.2.2.2]; omega
    · intro g' hg'
      dsimp only [st', Pure.insertRootMmapGroupState, st5] at hg'
      rw [hgrps3, hgrps2, List.mem_append] at hg'
      rcases hg' with hg1 | hg_new
      · rcases hextra10.2.2.2.2.2.1.1 g' hg1 with h0 | hfresh
        · exact Or.inl h0
        · exact Or.inr hfresh
      · rw [List.mem_singleton] at hg_new; subst hg_new
        exact Or.inr ⟨by omega, hfilt0⟩
    · intro g0 hg0
      obtain ⟨g1, hg1, e1, e2, e3, e4, e5⟩ := hextra10.2.2.2.2.2.1.2 g0 hg0
      refine ⟨g1, ?_, e1, e2, e3, e4, e5⟩
      dsimp only [st', Pure.insertRootMmapGroupState, st5]
      rw [hgrps3, hgrps2, List.mem_append]
      exact Or.inl hg1
  cases fastSmall
  · simp only [Bool.false_eq_true, ↓reduceIte] at hmode_pre
    have hneed4 : 4 ≤ Pure.allocSlotSlotsNeed sc := by
      unfold Pure.allocSlotSlotsNeed; omega
    have hpg_b2 : pgLen ≤ physBudget2 := by omega
    have hsl_b2 : 2 ≤ slotsBudget2 := by omega
    refine ⟨hpg_b2, hsl_b2, fun grpAddr => ?_⟩
    obtain ⟨c1, c2, c3, c4, c5⟩ := hbase_st' grpAddr
    refine ⟨hpool_st' grpAddr, c1, c2, c3, c4, c5, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨by omega, by omega, fun husg0 => ?_, ?_⟩
    · have hinUse2 : (st2.usageByClass.getD sc 0#64).toNat < 8 := by
        rw [husg2, husg1]; exact husg0 sc hsc hall0_sc
      obtain ⟨_, hbounds, _⟩ := root_branch_smallUsage_bounds hsc hinUse2 hrcnt hgt2048
      have hpg_max := root_smallUsage_pgLen_le_max hsc7 hsc hreq_sc hbounds hchoice
      refine root_smallUsage_cap_sub hphys_lo2 hpg_max fun h39_trim => ?_
      let gDummy := Pure.mkRootMmapGroup st3 m 0#64 sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      obtain ⟨hc_39_d, _, _⟩ :=
        allocSlot_root_fastSmall_cases (newG := gDummy) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      obtain ⟨_, hpg_eq, _⟩ := hc_39_d h39_trim
      exact hpg_eq
    · let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      change Pure.AllocSlotOpenTrace sc req st0 st' physBudget slotsBudget
        (physBudget2 - pgLen) (slotsBudget2 - 2)
      have hgrel10 : Pure.GroupsSlotRel st0.groups st1.groups := ⟨hrel1.2.1, hrel1.2.2.1⟩
      have hpu10 : Pure.heapPhysUsed st1 = Pure.heapPhysUsed st0 := by
        unfold Pure.heapPhysUsed; rw [hrel1.2.2.2.1, hphys10]
      have hpu21 : Pure.heapPhysUsed st2 + physBudget2 = Pure.heapPhysUsed st1 + physBudget :=
        hstep2.heapPhysUsed_eq hgrps2
      have hpu'2 : Pure.heapPhysUsed st' = Pure.heapPhysUsed st2 + pgLen := by
        unfold Pure.heapPhysUsed; dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [hmas3, hgrps3, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        change 4096 * st2.metaAreas.length + ((st2.groups.map Pure.GroupDesc.physBytes).sum + newG.physBytes) = _
        rw [show newG.physBytes = pgLen from hmp_mul]; omega
      have hmc10 : Pure.mappedGroupCount st1 = Pure.mappedGroupCount st0 :=
        hgrel10.filter_len_eq (fun g => decide (0 < g.mapPages)) (fun _ _ _ _ _ e4 _ _ => by rw [e4])
      have hsu10 : Pure.heapSlotsUsed st1 = Pure.heapSlotsUsed st0 := by
        unfold Pure.heapSlotsUsed; rw [hrel1.2.2.2.1, hmc10]
      have hsu21 : Pure.heapSlotsUsed st1 + slotsBudget ≤ Pure.heapSlotsUsed st2 + slotsBudget2 :=
        hstep2.heapSlotsUsed_le hgrps2
      have hsu'2 : Pure.heapSlotsUsed st' = Pure.heapSlotsUsed st2 + 2 := by
        unfold Pure.heapSlotsUsed Pure.mappedGroupCount
        dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [hmas3, hgrps3, List.filter_append, List.length_append]
        have hng_f : ([newG].filter (fun g => decide (0 < g.mapPages))).length = 1 := by
          dsimp only [newG, Pure.mkRootMmapGroup]; simp [hmp_pos]
        rw [hng_f]; omega
      have hcnt_exact : cnt = Pure.exactAllocSlotCnt sc (st0.usageByClass.getD sc 0#64).toNat := by
        unfold ReachableSlotCnt at hrcnt; rw [husg2, husg1] at hrcnt; exact hrcnt
      refine ⟨by omega, by omega,
        Pure.AllocSlotStepTrace.rootMmap (cnt' := cnt') (pgLen := pgLen)
          (prevGroups := st3.groups) (newG := newG)
          ⟨hsc7, hsc⟩ hreq_sc ⟨hcnt1', hcnt32'⟩ ⟨hmp_pos, hmp_mul⟩
          ⟨rfl, rfl, by dsimp only [newG, Pure.mkRootMmapGroup]; rw [hcnt_sub]⟩
          (hgrps3 ▸ hgrps2 ▸ hgrel10) rfl ⟨?_, ?_⟩ hall0_sc (hcnt_exact ▸ hgt2048) ?_⟩
      · rcases hstep2.metaSupplyStep with ⟨hma21, hcnt21⟩ | ⟨hf1, ha1, hma21, hf2, ha2⟩
        · exact Or.inl ⟨by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hfmr3, havc3, hcnt21, hrel1.2.2.2.2.1]⟩
        · have hzero0 : st0.freeMetaRing.length + st0.availMetaCount = 0 := by
            have h := hrel1.2.2.2.2.1; rw [hf1, ha1] at h; simpa using h.symm
          exact Or.inr ⟨List.eq_nil_of_length_eq_zero (by omega), by omega,
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hfmr3, hf2],
            by dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [havc3, ha2]⟩
      · intro k hp0
        have heff_eq : Pure.rootCntOverrideUsageBv st3 sc = Pure.rootCntOverrideUsageBv st0 sc := by
          unfold Pure.rootCntOverrideUsageBv; rw [husg3, husg2, husg1]
        have hge_u := Pure.rootCntOverrideUsageBv_ge_usage hinv0 hp0 hsc
        rw [← hcnt_exact]
        rcases higuard with hc_eq | ⟨hlt_u, _, _⟩ | hsingle
        · exact Or.inl hc_eq
        · rw [heff_eq] at hlt_u; exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr hsingle)
      · rw [← hcnt_exact]
        rcases hchoice with ⟨_, rfl, hpg⟩ | ⟨hlt, rfl, hpg⟩ | ⟨hge, ⟨c, hov, rfl, hpg⟩ | ⟨h16k, rfl, hpg⟩⟩
        · exact Or.inl ⟨Pure.GuardedCntOverride.to_isGuarded (Or.inl rfl), hpg⟩
        · exact Or.inr ⟨rfl, hpg, Or.inl (hpg ▸ hlt)⟩
        · exact Or.inl ⟨hov.to_isGuarded, hpg⟩
        · exact Or.inr ⟨rfl, hpg, Or.inr ⟨hpg ▸ hge, hpg ▸ h16k⟩⟩
  · have hmode_pre' : AllocSlotFastSmallPre sc req st0 physBudget slotsBudget := by
      simpa using hmode_pre
    rcases hmode_pre' with ⟨h0_usg, _, hmode_cases⟩
    rcases hstep2 with ⟨hma21, hfmr21, hpb2_eq, hsb2_eq⟩ | ⟨hf, _⟩
    · have hinUse2 : (st2.usageByClass.getD sc 0#64).toNat < 8 := by
        rw [husg2, husg1]; exact h0_usg sc hsc hall0_sc
      obtain ⟨_, hbounds, _⟩ := root_branch_smallUsage_bounds hsc hinUse2 hrcnt hgt2048
      let gDummy := Pure.mkRootMmapGroup st3 m 0#64 sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      obtain ⟨hc_39_d, hc_sw_d, hc_36_d⟩ :=
        allocSlot_root_fastSmall_cases (newG := gDummy) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      have hbudg : pgLen ≤ physBudget2 ∧ 2 ≤ slotsBudget2 := by
        rcases hmode_cases with ⟨h39, hreq1, hlt_s, hpb, hsb⟩ |
          ⟨⟨hsw, hpb_imp⟩ | ⟨hsc32 | hsc36, hpb_imp⟩, hge_s, hsb⟩ | ⟨gPos0, hg0, rest0, hring0_ne, hmask0_ne⟩
        · obtain ⟨_, hpg_eq, _⟩ := hc_39_d ⟨h39, hreq1, hlt_s⟩; exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, _, _, _, hmax, _, _⟩ := hc_sw_d ⟨Or.inl hsw, hge_s⟩
          by_cases hsc23 : sc ≤ 23
          · simp only [hsc23, ↓reduceIte] at hpb
            have hle8k : Pure.maxSmallRootPhys sc ≤ 8192 :=
              (by decide : ∀ s : Fin 24, Pure.isSwissSmallChainSc s.val = true →
                Pure.maxSmallRootPhys s.val ≤ 8192) ⟨sc, by omega⟩ hsw
            exact ⟨by omega, by omega⟩
          · simp only [hsc23, ↓reduceIte] at hpb
            exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, _, _, _, hmax, _, _⟩ := hc_sw_d ⟨Or.inr hsc32, hge_s⟩; exact ⟨by omega, by omega⟩
        · have hpb := hpb_imp hall0_sc
          obtain ⟨_, _, _, hmax, _, _⟩ := hc_36_d ⟨hsc36, hge_s⟩
          rw [hsc36] at hpb; exact ⟨by omega, by omega⟩
        · have hg0_sc := group_sc_of_mem_activeRing hinv0 hg0 hring0_ne (List.Mem.head _)
          obtain ⟨ha, hf⟩ := hall0_sc _ (List.getElem_mem hg0) hg0_sc
          rw [ha, hf] at hmask0_ne; simp at hmask0_ne
      refine ⟨hbudg.1, hbudg.2, fun grpAddr => ?_⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hbase_st' grpAddr
      refine ⟨hpool_st' grpAddr, c1, c2, c3, c4, c5, ?_⟩
      let st5 : Pure.MallocngState :=
        { st3 with
          mmapCounter := (st3.mmapCounter + 1) % 2 ^ 32
          usageByClass := st3.usageByClass.set sc (st3.usageByClass.getD sc 0#64 + BitVec.ofNat 64 cnt') }
      let newG := Pure.mkRootMmapGroup st5 m grpAddr sc (cnt' - 1)
        (Nat.min (cnt' - 1) (4080 / Pure.sizeClassStride sc - 1)) (pgLen / 4096) none
      let st' := Pure.insertRootMmapGroupState st5 sc newG
      change AllocSlotFastSmallPost sc req st0 st' st3.groups.length
        physBudget slotsBudget (physBudget2 - pgLen) (slotsBudget2 - 2)
      obtain ⟨_, hng_phys, hng_gid, _⟩ := hng_dummy grpAddr
      change newG.physBytes = pgLen at hng_phys
      change newG.groupId = st0.nextGroupId at hng_gid
      obtain ⟨hc_39, hc_sw, hc_36⟩ :=
        allocSlot_root_fastSmall_cases (newG := newG) hsc7 hsc hreq_sc (fun _ _ _ => trivial)
          hbounds hgt2048 h39_x5 hchoice hpg_mod hpg_pos rfl rfl rfl
      have hgPos_lt : st3.groups.length < st'.groups.length := by
        dsimp only [st', Pure.insertRootMmapGroupState, st5]; simp
      have hg_get? : st'.groups[st3.groups.length]? = some newG := by
        dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.getElem?_append_right (Nat.le_refl _)]; simp
      have h1_meta := hrel1.2.2.2.2.1
      refine ⟨?_, ?_, Or.inr ⟨newG, ?_, hmp_pos, by omega,
        fun g0 hg0 hsc0 => hall0_sc g0 hg0 hsc0, ?_, ?_, by omega, by omega, ?_, ?_, ?_⟩⟩
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]; rw [hmas3, hma21, hrel1.2.2.2.1]
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.length_append, List.length_singleton, hgrps3, hgrps2, hfmr3, havc3, hrel1.2.1]; omega
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]; exact List.mem_append_right _ (List.Mem.head _)
      · intro g' hg' hmp'
        dsimp only [st', Pure.insertRootMmapGroupState, st5] at hg'
        rw [hgrps3, hgrps2, List.mem_append] at hg'
        rcases hg' with hg1 | hg_new
        · obtain ⟨i, hi1, rfl⟩ := List.getElem_of_mem hg1
          have hi0 : i < st0.groups.length := hrel1.2.1 ▸ hi1
          exact Or.inr ⟨st0.groups[i]'hi0, List.getElem_mem hi0, (hrel1.2.2.1 i hi1 hi0).1⟩
        · rw [List.mem_singleton] at hg_new; subst hg_new; exact Or.inl rfl
      · dsimp only [st', Pure.insertRootMmapGroupState, st5]
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
          hgrps3, hgrps2, hphys10, hng_phys]
      · intro h39_in
        obtain ⟨_, _, s1, s2, s3, s4⟩ := hc_39 h39_in
        exact ⟨hgPos_lt, hg_get?, s1, s2, s3, s4⟩
      · intro hsw_in
        obtain ⟨s1, s2, s3, s4, s5, s6, _, _, s9⟩ := hc_sw hsw_in
        exact ⟨s1, s2, s3, s4, s5, s6, s9⟩
      · intro h36_in
        obtain ⟨s1, s2, s3, _, s5, s6 | ⟨s6a, s6b⟩⟩ := hc_36 h36_in
        · exact ⟨s1, s2, s3, s5, Or.inl s6⟩
        · exact ⟨s1, s2, s3, s5, Or.inr ⟨hgPos_lt, hg_get?, s6a, s6b⟩⟩
    · nomatch hf

/-- Full root `mmap` branch from `alloc_slot+0x35c` (`hcont_35c` of `allocSlot_new_cnt_280`),
    composing `step_bounces_seq_35c_to_3f0`, `step_override_3f0_to_43c`, and `allocSlot_new_mmap_43c`. -/
theorem allocSlot_new_root_35c {vg : VaGranularity} {fastSmall : Bool} {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {rb0 rb : MachineRegs} {sc req cnt : Nat}
    {st0 st1 st2 : Pure.MallocngState} {m : BitVec 64}
    {physBudget slotsBudget physBudget2 slotsBudget2 : Nat}
    (hpl : MallocngPlacement pl)
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_bound : allocSlotStackNeed sc ≤ rb0.sp.toNat)
    (hsimd : AllocSlotSimd rb0 rb)
    (hsc7 : 7 ≤ sc) (hsc : sc < 48)
    (hreq_lt : req < Pure.MMAP_THRESHOLD) (hreq_sc : req + 4 ≤ Pure.sizeClassStride sc)
    (hinv0 : Pure.MallocngStateInv st0)
    (hrel1 : AllocSlotPreActRel st0 st1)
    (husg1 : st1.usageByClass = st0.usageByClass)
    (hmasks1 : ∀ (i : Nat) (h1 : i < st1.groups.length) (h0 : i < st0.groups.length),
      (st1.groups[i]'h1).availMask = (st0.groups[i]'h0).availMask ∧
      (st1.groups[i]'h1).freedMask = (st0.groups[i]'h0).freedMask)
    (hinv2 : Pure.MallocngStateInv st2) (hcarved2 : CarvedMetaOk st2 m)
    (ham2 : Pure.AllocMetaPostPure st1 st2 m)
    (hstep2 : AllocMetaCallStep fastSmall st1 st2 physBudget slotsBudget physBudget2 slotsBudget2)
    (hring2 : st2.activeRings[sc]? = some [])
    (hring_lt2 : ∀ k, k < sc → st2.activeRings[k]? = st0.activeRings[k]?)
    (htbl2 : st2.allocTable = st0.allocTable)
    (hmono2 : Pure.AllocSlotMetaMono st0 st2)
    (hmode_pre : if fastSmall then AllocSlotFastSmallPre sc req st0 physBudget slotsBudget
      else Pure.allocSlotPhysNeed sc req ≤ physBudget ∧ Pure.allocSlotSlotsNeed sc ≤ slotsBudget)
    (hphys_lo2 : physBudget - 4096 ≤ physBudget2) (hphys_hi2 : physBudget2 ≤ physBudget)
    (hslots_lo2 : slotsBudget - 2 ≤ slotsBudget2) (hslots_hi2 : slotsBudget2 ≤ slotsBudget)
    (hphys_cap2 : 4096 * st2.metaAreas.length + (st2.groups.map Pure.GroupDesc.physBytes).sum +
      physBudget2 ≤ maxHeapPhysInit vg)
    (hrcnt : ReachableSlotCnt sc (st2.usageByClass.getD sc 0#64).toNat cnt)
    (hgt2048 : 2048 < cnt * Pure.sizeClassStride sc + 16)
    (hcnt1 : 1 ≤ cnt) (hcnt32 : cnt ≤ 32)
    (hprod : cnt * Pure.sizeClassStride sc ≤ 0xfffff) (hc1_27 : cnt = 1 → 27 ≤ sc)
    (hx0 : rb.x0 = BitVec.ofNat 64 (cnt * Pure.sizeClassStride sc))
    (hx2 : rb.x2 = st2.usageByClass.getD sc 0#64)
    (hx4 : rb.x4 = 4096#64) (hx6 : rb.x6 = BitVec.ofNat 64 (4 * cnt))
    (hx19 : rb.x19 = m) (hx20 : rb.x20 = BitVec.ofNat 64 cnt)
    (hx21 : rb.x21 = BitVec.ofNat 64 sc)
    (hx22 : rb.x22 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (hx23 : rb.x23 = BitVec.ofNat 64 sc)
    (hx24 : rb.x24 = BitVec.ofNat 64 (Pure.sizeClassStride sc))
    (hx25 : rb.x25 = BitVec.ofNat 64 req)
    (hx27 : rb.x27 = BitVec.ofNat 64 (Pure.sizeClassStride sc)) :
    let sp' := rb0.sp - 0x60#64
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + 0x35c#64)
      (ctx ∗ regsOwn rb ∗ allocSlotFullStackSep rb0 sp' sc ∗
        ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
        allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st2.groups)
      (allocSlotRetPostAt vg pl rb0 sc req st0 physBudget slotsBudget fastSmall) := by
  intro sp'
  have hcode : ctx ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  let F_frame : SepProp := allocSlotFullStackSep rb0 sp' sc ∗
    ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
    sepList (groupSepAt vg) st2.groups
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ allocMetaStateSepAt vg pl st2 physBudget2 slotsBudget2 ∗ F_frame)
    (by dsimp only [F_frame]; sep_frame) ?_
  refine step_bounces_seq_35c_to_3f0 hpl hcode hinv2 hsc7 hsc hx21 hx22
    fun rb1 st3 hinv3 hgrps3 hrings3 htbl3 hmas3 hfmr3 hinit3 husg3 havc3 hngid3
      _ h39_x5 g0 g2 g4 g6 g19 g20 g21 g22 g23 g24 g25 _ g27 _ gsp gsm => ?_
  refine step_override_3f0_to_43c hpl hcode hsc7 hsc hreq_lt hreq_sc hcnt1 hcnt32 hprod hc1_27
    (g0.trans hx0) ((g2.trans hx2).trans (by rw [husg3])) (g4.trans hx4) (g6.trans hx6)
    (g20.trans hx20) (g21.trans hx21) (g22.trans hx22)
    (g24.trans hx24) (g25.trans hx25) (g27.trans hx27)
    fun rb2 cnt' pgLen hpre hchoice higuard k19 k20 k21 k22 k23 k24 k26 ksp ksm => ?_
  obtain ⟨hpg_b2, hsl_b2, hextra_fn⟩ :=
    allocSlot_root_mmap_extra hinv0 hrel1 husg1 hmasks1 hinv2 ham2 hstep2 hring2
      hinv3 hgrps3 hrings3 hmas3 hfmr3 husg3 havc3 hngid3 hpre hreq_lt hreq_sc
      hrcnt hgt2048 (fun h => (h39_x5 h).1) hchoice higuard hmode_pre hphys_lo2 hslots_lo2
  have hsimd2 : AllocSlotSimd rb0 rb2 := by
    have hsm_all : rb2.simd = rb.simd := ksm.trans gsm
    exact ⟨(ksp.trans gsp).trans hsimd.sp_eq,
      (congrArg (fun s : SimdRegs => s.v8.truncate 64) hsm_all).trans hsimd.d8_eq,
      (congrArg (fun s : SimdRegs => s.v9.truncate 64) hsm_all).trans hsimd.d9_eq,
      (congrArg (fun s : SimdRegs => s.v10.truncate 64) hsm_all).trans hsimd.d10_eq,
      (congrArg (fun s : SimdRegs => s.v11.truncate 64) hsm_all).trans hsimd.d11_eq,
      (congrArg (fun s : SimdRegs => s.v12.truncate 64) hsm_all).trans hsimd.d12_eq,
      (congrArg (fun s : SimdRegs => s.v13.truncate 64) hsm_all).trans hsimd.d13_eq,
      (congrArg (fun s : SimdRegs => s.v14.truncate 64) hsm_all).trans hsimd.d14_eq,
      (congrArg (fun s : SimdRegs => s.v15.truncate 64) hsm_all).trans hsimd.d15_eq⟩
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb2 ∗ allocSlotFullStackSep rb0 sp' sc ∗
      ptsToU64 m .full 0#64 ∗ ptsToU64 (m + 8#64) .full 0#64 ∗ ptsToUninit (m + 16#64) 24 ∗
      allocMetaStateSepAt vg pl st3 physBudget2 slotsBudget2 ∗ sepList (groupSepAt vg) st3.groups)
    (by dsimp only [F_frame]; rw [hgrps3]; sep_frame) ?_
  exact allocSlot_new_mmap_43c deps hpl hctx hsp0 hsp_bound hsimd2 hpre hreq_lt hreq_sc hinv3
    (CarvedMetaOk.of_aux_eq hcarved2 hinit3 hmas3 hfmr3 hgrps3)
    (by rw [hrings3]; exact hring2)
    (fun k hk => by rw [hrings3]; exact hring_lt2 k hk)
    (htbl3.trans htbl2) (allocSlotMetaMono_of_metaAreas_eq hmono2 hmas3)
    hpg_b2 hsl_b2 hphys_hi2 hslots_hi2 hextra_fn
    (by rw [hmas3, hgrps3]; exact hphys_cap2)
    ((k19.trans g19).trans hx19) k20 k21 ((k22.trans g22).trans hx22)
    ((k23.trans g23).trans hx23) k24 k26

end VerifiedLibraries.Mallocng

end
