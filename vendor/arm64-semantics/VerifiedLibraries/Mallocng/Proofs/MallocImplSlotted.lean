/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.MallocImplSlottedCore

/-!
# Lock Check, Size-Class Bump (`0xc4 .. 0x150`), & Granularity-Parametric Slotted Contracts (`MallocImplSlotted`)

Re-exports `MallocImplSlottedCore` and completes:
1. Lock check & even-to-odd size-class bump (`0xc4 .. 0x150`) at arbitrary `vg : VaGranularity`
   (`step_slotted_c4_id_at`, `step_slotted_c4_at`).
2. Symbol-level open-state and `MallocngHeapPAt vg` / `MallocngHeapAt vg` slotted & combined
   `__libc_malloc_impl` / `malloc` contracts parameterized by `h_alloc_slot`.
-/

set_option autoImplicit false
@[expose] public section

namespace VerifiedLibraries.Mallocng
open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## 1. Lock Check & Size-Class Bump (`0xc4 .. 0x150`) at `vg : VaGranularity` -/

private theorem frame_upd_slotted {rb0 rb rb' r : MachineRegs} (hf : MallocImplFrame rb0 rb) (hrb' : rb' = r)
    (h : r.sp = rb0.sp - 0x50#64 ∧ r.x26 = rb.x26 ∧ r.x27 = rb.x27 ∧ r.x28 = rb.x28 ∧ r.simd = rb.simd := by
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩) : MallocImplFrame rb0 rb' := by
  subst hrb'
  exact ⟨h.1, h.2.1.trans hf.x26_eq, h.2.2.1.trans hf.x27_eq, h.2.2.2.1.trans hf.x28_eq,
    h.2.2.2.2 ▸ hf.d8_eq, h.2.2.2.2 ▸ hf.d9_eq, h.2.2.2.2 ▸ hf.d10_eq, h.2.2.2.2 ▸ hf.d11_eq,
    h.2.2.2.2 ▸ hf.d12_eq, h.2.2.2.2 ▸ hf.d13_eq, h.2.2.2.2 ▸ hf.d14_eq, h.2.2.2.2 ▸ hf.d15_eq⟩

@[irreducible] private def groupSepMasksRestAt (vg : VaGranularity) (g : Pure.GroupDesc) : SepProp :=
  let cnt := g.lastIdx + 1; let endAll := g.groupAddr + BitVec.ofNat 64 (12 + cnt * g.stride)
  ptsToU64 g.metaAddr .full g.prevMeta ∗ ptsToU64 (g.metaAddr + 8#64) .full g.nextMeta ∗
  ptsToU64 (g.metaAddr + 16#64) .full g.groupAddr ∗
  ptsToU64 (g.metaAddr + 32#64) .full (Pure.packMetaFlags g.lastIdx g.freeable g.sc g.mapPages) ∗
  ptsToU64 g.groupAddr .full g.metaAddr ∗
  (∃ₛ b : BitVec 8, ⌜b &&& 0x1f#8 = BitVec.ofNat 8 (g.activeIdx % 32)⌝ ∗ ptsTo (g.groupAddr + 8#64) .full [b]) ∗
  ptsToUninit (g.groupAddr + 9#64) 3 ∗ sepList (slotSep g) g.slots.zipIdx ∗
  (if 0 < g.mapPages then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.mapPages * 4096 - (13 + cnt * g.stride)) ∗
     anonRange g.groupAddr (g.mapPages * 4096) ∗ vmaTokenAt vg g.groupAddr (g.mapPages * 4096)
   else if 12 + cnt * g.stride < g.nestedBytes then
     ptsTo endAll .full [0#8] ∗ ptsToUninit (endAll + 1#64) (g.nestedBytes - (13 + cnt * g.stride))
   else emp)

private theorem groupSepAt_eq_masks_ro (vg : VaGranularity) (g : Pure.GroupDesc) :
    groupSepAt vg g = (ptsToU32 (g.metaAddr + 24#64) .full g.availMask ∗
      ptsToU32 (g.metaAddr + 28#64) .full g.freedMask ∗ groupSepMasksRestAt vg g) := by
  unfold groupSepAt groupSepMasksRestAt; dsimp only; ac_rfl

private theorem active_off_lsl3_slotted {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * sc) :=
  (by decide : ∀ j : Fin 48, (BitVec.ofNat 64 j.val + 0xa#64) <<< 3 = BitVec.ofNat 64 (0x50 + 8 * j.val)) ⟨sc, hsc⟩

private theorem usage_off_lsl3_slotted {sc : Nat} (hsc : sc < 48) :
    (BitVec.ofNat 64 sc + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * sc) :=
  (by decide : ∀ j : Fin 48, (BitVec.ofNat 64 j.val + 0x3a#64) <<< 3 = BitVec.ofNat 64 (0x1d0 + 8 * j.val)) ⟨sc, hsc⟩

private theorem mov_w_ofNat_lt48_slotted {sc : Nat} (hsc : sc < 48) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)))) = BitVec.ofNat 64 sc :=
  (by decide : ∀ j : Fin 48, BitVec.zeroExtend 64 (BitVec.truncate 32
    (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)))) = BitVec.ofNat 64 j.val) ⟨sc, hsc⟩

private theorem reframe_am_slotted {ctx regs S GG AM A B G1 G2 GR : SepProp}
    (hA : AM = (A ∗ G1)) (hB : AM = (B ∗ G2)) :
    (ctx ∗ regs ∗ A ∗ (S ∗ GG ∗ G1 ∗ GR)) ⊢ (ctx ∗ regs ∗ B ∗ (S ∗ GG ∗ G2 ∗ GR)) := by
  have e1 : (ctx ∗ regs ∗ A ∗ (S ∗ GG ∗ G1 ∗ GR)) = (ctx ∗ regs ∗ (A ∗ G1) ∗ S ∗ GG ∗ GR) := by ac_rfl
  have e2 : (ctx ∗ regs ∗ B ∗ (S ∗ GG ∗ G2 ∗ GR)) = (ctx ∗ regs ∗ (B ∗ G2) ∗ S ∗ GG ∗ GR) := by ac_rfl
  rw [e1, ← hA, hB, ← e2]; exact Entails.rfl

private theorem evalPureInstr?_ccmp_w32_imm_slotted (pc : BitVec 64) (rn : Reg) (imm5 : BitVec 5)
    (nzcv : BitVec 4) (cond : CondCode) (rb : MachineRegs) :
    evalPureInstr? pc (.condCompareImm .W32 true rn imm5 nzcv cond) rb =
      some (pc + 4#64, rb.setPState
        (if ConditionHolds cond rb.pstate then
           subPState ((rb.readReg .W32 rn).truncate 32) (BitVec.truncate 32 (imm5.zeroExtend 64))
         else PState.ofBits4 nzcv)) := by
  dsimp only [evalPureInstr?, evalCondComparePure]; cases ConditionHolds cond rb.pstate <;> rfl

section BumpAt

variable {onExit : ProcessOutcome → Prop} {ctx F : SepProp} [SepPersistent ctx]
  {pl : LinkPlacement} {rb0 : MachineRegs} {sc0 req : Nat} {post : BitVec 64 → SepProp}

private abbrev Slow2f4ContAt (pl : LinkPlacement) (rb0 : MachineRegs) (sc req : Nat)
    (onExit : ProcessOutcome → Prop) (ctx P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' → rb'.x19 = BitVec.ofNat 64 sc → rb'.x20 = BitVec.ofNat 64 req →
    rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
    rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x2f4#64) (ctx ∗ regsOwn rb' ∗ P) post

private abbrev Fast150ContAt (pl : LinkPlacement) (rb0 : MachineRegs) (sc req : Nat) (m : BitVec 64)
    (onExit : ProcessOutcome → Prop) (ctx P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' → rb'.x19 = BitVec.ofNat 64 sc → rb'.x20 = BitVec.ofNat 64 req →
    rb'.x22 = m → rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
    rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x150#64) (ctx ∗ regsOwn rb' ∗ P) post

private theorem step_c4_to_108_at {rb : MachineRegs} {m0 : BitVec 64}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8]) (hsc0 : sc0 < 48) (hf : MallocImplFrame rb0 rb)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc0) (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx21 : rb.x21 = BitVec.ofNat 64 sc0)
    (h150 : Fast150ContAt pl rb0 sc0 req m0 onExit ctx
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full m0 ∗ F) post)
    (h2f4 : Slow2f4ContAt pl rb0 sc0 req onExit ctx
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full m0 ∗ F) post)
    (h108 : ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' → sc0 + 1 < 48 →
      (sc0 < 32 ∧ sc0 % 2 = 0 ∧ sc0 ≠ 6) →
      (BitVec.ofNat 64 sc0).getLsbD 0 = false → rb'.x1 = pl.atomAddr malloc_contextAtomId →
      rb'.x19 = BitVec.ofNat 64 sc0 → rb'.x20 = BitVec.ofNat 64 req → rb'.x21 = BitVec.ofNat 64 sc0 →
      rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
      rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x108#64)
        (ctx ∗ regsOwn rb' ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full m0 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full m0 ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hlibc3_bnd : (pl.symAddr "__libc" + 3#64).toNat + 1 ≤ 2 ^ 64 := by have := hpl.libc_bound; bv_omega
  have hact_al : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 (0x50 + 8 * sc0) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hact_bnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * sc0)).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound (0x50 + 8 * sc0) 8 hpl.ctx_bound (by omega)
  rw [← active_off_lsl3_slotted hsc0] at hact_al hact_bnd ⊢
  apply Reaches.dupl_pers; refine Reaches.mono_pre (sepConj_mono_left _ hnl0) ?_
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx19, hx20, hx21, hf.sp_eq]
  sym_steps 9; rw [add_pageOf_lo12Of]; sym_steps 2
  refine step_atom_pure_noReloc (off := 0xf0) (inst := .condCompareImm .W32 true (.gpr 19#5) 3#5 4#4 .EQ)
    hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    (evalPureInstr?_ccmp_w32_imm_slotted _ _ _ _ _ _) ?_
  rw [BitVec.add_assoc, show BitVec.ofNat 64 0xf0 + 4#64 = 0xf4#64 from rfl]
  dsimp only [MachineRegs.setPState]; sym_branch _hble
  · refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (by rw [active_off_lsl3_slotted hsc0]; sep_frame)
      (h150 rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb', hmca]))
  · sym_step
    refine step_atom_pure_noReloc (off := 0xfc) (inst := .condCompareImm .W32 true (.gpr 19#5) 6#5 4#4 .LE)
      hcode (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
      (evalPureInstr?_ccmp_w32_imm_slotted _ _ _ _ _ _) ?_
    rw [BitVec.add_assoc, show BitVec.ofNat 64 0xfc + 4#64 = 0x100#64 from rfl]
    dsimp only [MachineRegs.setPState]; sym_branch _hbeq
    · refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (by rw [active_off_lsl3_slotted hsc0]; sep_frame)
        (h2f4 rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb', hmca]))
    · sym_branch htbnz
      · refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (by rw [active_off_lsl3_slotted hsc0]; sep_frame)
          (h2f4 rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb', hmca]))
      · have h1 : ConditionHolds .EQ
            (if (BitVec.truncate 32 (BitVec.ofNat 64 sc0)).sle 31#32 = true then
              subPState (BitVec.truncate 32 (BitVec.ofNat 64 sc0)) 6#32
            else PState.ofBits4 4#4) = false := by
          simpa [MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64, MachineRegs.readGpr] using _hbeq
        have heven_lt : (sc0 < 32 ∧ sc0 % 2 = 0 ∧ sc0 ≠ 6) ∧
            (BitVec.ofNat 64 sc0).getLsbD 0 = false ∧ sc0 + 1 < 48 :=
          (by decide : ∀ j : Fin 48,
            ConditionHolds .EQ
              (if (BitVec.truncate 32 (BitVec.ofNat 64 j.val)).sle 31#32 = true then
                subPState (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) 6#32
              else PState.ofBits4 4#4) = false →
            (BitVec.ofNat 64 j.val).getLsbD 0 = false →
            (j.val < 32 ∧ j.val % 2 = 0 ∧ j.val ≠ 6) ∧
              (BitVec.ofNat 64 j.val).getLsbD 0 = false ∧ j.val + 1 < 48)
            ⟨sc0, hsc0⟩ h1 htbnz
        refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (by rw [active_off_lsl3_slotted hsc0]; sep_frame)
          (h108 rb' (frame_upd_slotted hf hrb') heven_lt.2.2 heven_lt.1 heven_lt.2.1 (by rw [hrb']) (by rw [hrb'])
            (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb', hmca]))

private theorem toNat_le_12_of_not_hi (x : BitVec 64)
    (h : ConditionHolds .HI (subPState x 12#64) = false) : x.toNat ≤ 12 := by
  unfold subPState at h
  rw [conditionHolds_HI_sub] at h
  have hnot : ¬ (12#64 < x) := by simpa using h
  have hlt : ¬ (12 < x.toNat) := fun h1 => hnot (by simpa [BitVec.lt_def] using h1)
  omega

private theorem step_108_to_114_at {rb : MachineRegs} {u0 : BitVec 64}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc0 : sc0 < 48) (hf : MallocImplFrame rb0 rb) (hx1 : rb.x1 = pl.atomAddr malloc_contextAtomId)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc0) (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx21 : rb.x21 = BitVec.ofNat 64 sc0)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (h2f4 : Slow2f4ContAt pl rb0 sc0 req onExit ctx
      (ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full u0 ∗ F) post)
    (h114 : ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' → u0 = 0#64 →
      rb'.x1 = pl.atomAddr malloc_contextAtomId →
      rb'.x19 = BitVec.ofNat 64 sc0 → rb'.x20 = BitVec.ofNat 64 req →
      rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
      rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x114#64)
        (ctx ∗ regsOwn rb' ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full u0 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x108#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full u0 ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hu0_al : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc0)).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 (0x1d0 + 8 * sc0) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hu0_bnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * sc0)).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound (0x1d0 + 8 * sc0) 8 hpl.ctx_bound (by omega)
  rw [← usage_off_lsl3_slotted hsc0] at hu0_al hu0_bnd ⊢
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx19, hx20, hx21, hx24, hx25, hf.sp_eq]
  sym_steps 2; sym_branch hcbnz
  · refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (Entails.of_eq (by rw [usage_off_lsl3_slotted hsc0]))
      (h2f4 rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))
  · refine reaches_bind_regs fun rb' hrb' => Reaches.mono_pre (Entails.of_eq (by rw [usage_off_lsl3_slotted hsc0]))
      (h114 rb' (frame_upd_slotted hf hrb') (by simpa using hcbnz)
        (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))

private theorem step_114_to_12c_at {rb : MachineRegs} {m1 u1 : BitVec 64}
    (hpl : MallocngPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc0 : sc0 < 48) (hsc1 : sc0 + 1 < 48) (heven : (BitVec.ofNat 64 sc0).getLsbD 0 = false)
    (hf : MallocImplFrame rb0 rb) (hx1 : rb.x1 = pl.atomAddr malloc_contextAtomId)
    (hx19 : rb.x19 = BitVec.ofNat 64 sc0) (hx20 : rb.x20 = BitVec.ofNat 64 req)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (h12c : ∀ rb' : MachineRegs, MallocImplFrame rb0 rb' → rb'.x0 = u1 → rb'.x2 = BitVec.ofNat 64 (sc0 + 1) →
      rb'.x19 = BitVec.ofNat 64 sc0 → rb'.x20 = BitVec.ofNat 64 req → rb'.x22 = m1 →
      rb'.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
      rb'.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x12c#64)
        (ctx ∗ regsOwn rb' ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full m1 ∗
          ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full u1 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x114#64)
      (ctx ∗ regsOwn rb ∗ ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full m1 ∗
        ptsToU64 (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full u1 ∗ F) post := by
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  have hm1_al : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 (0x50 + 8 * (sc0 + 1)) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hm1_bnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound (0x50 + 8 * (sc0 + 1)) 8 hpl.ctx_bound (by omega)
  have hu1_al : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))).toNat % 8 = 0 := by
    rw [← hmca]; exact ctxAddr_off_align8 (0x1d0 + 8 * (sc0 + 1)) hpl.ctx_align hpl.ctx_bound (by omega) (by omega)
  have hu1_bnd : (pl.atomAddr malloc_contextAtomId + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))).toNat + 8 ≤ 2 ^ 64 := by
    rw [← hmca]; exact ctxAddr_off_bound (0x1d0 + 8 * (sc0 + 1)) 8 hpl.ctx_bound (by omega)
  have horr := (by decide : ∀ j : Fin 48, (BitVec.ofNat 64 j.val).getLsbD 0 = false →
    BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 j.val)) ||| 4294967297#64)) =
      BitVec.ofNat 64 (j.val + 1)) ⟨sc0, hsc0⟩ heven
  have hsxtw : (BitVec.ofNat 64 (sc0 + 1) &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if (BitVec.ofNat 64 (sc0 + 1)).getLsbD 31 = true then 0xffffffffffffffff#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = BitVec.ofNat 64 (sc0 + 1) := sbfmSxtw64_ofNat_lt48 hsc1
  rw [← active_off_lsl3_slotted hsc1] at hm1_al hm1_bnd ⊢
  rw [← usage_off_lsl3_slotted hsc1] at hu1_al hu1_bnd ⊢
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx1, hx19, hx20, hx24, hx25, hf.sp_eq]
  sym_step; rw [horr]; sym_step; rw [hsxtw]; sym_steps 4
  refine reaches_bind_regs fun rb' hrb' =>
    Reaches.mono_pre (Entails.of_eq (by rw [active_off_lsl3_slotted hsc1, usage_off_lsl3_slotted hsc1]; ac_rfl))
      (h12c rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
        (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb']))

private theorem step_12c_zero_to_150_at {rb : MachineRegs} {u1 : BitVec 64}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc1 : sc0 + 1 < 48) (hf : MallocImplFrame rb0 rb) (hx0 : rb.x0 = u1) (hx2 : rb.x2 = BitVec.ofNat 64 (sc0 + 1))
    (hx19 : rb.x19 = BitVec.ofNat 64 sc0) (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx22 : rb.x22 = 0#64)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (h2f4 : Slow2f4ContAt pl rb0 sc0 req onExit ctx F post)
    (h150 : (u1 + 3#64).toNat ≤ 12 → Fast150ContAt pl rb0 (sc0 + 1) req 0#64 onExit ctx F post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x12c#64) (ctx ∗ regsOwn rb ∗ F) post := by
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx19, hx20, hx22, hx24, hx25, hf.sp_eq]
  sym_steps 3; sym_branch hbhi
  · exact reaches_bind_regs fun rb' hrb' =>
      h2f4 rb' (frame_upd_slotted hf hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
  · have hu1_le : (u1 + 3#64).toNat ≤ 12 := toNat_le_12_of_not_hi (u1 + 3#64) (by simpa using hbhi)
    sym_step; exact reaches_bind_regs fun rb' hrb' =>
      h150 hu1_le rb' (frame_upd_slotted hf hrb') (by rw [hrb']; exact mov_w_ofNat_lt48_slotted hsc1)
        (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])

private theorem step_12c_meta_to_150_at {rb : MachineRegs} {u1 m1 : BitVec 64} {av1 fm1 : BitVec 32}
    (hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl)
    (hsc1 : sc0 + 1 < 48) (hm1_nz : m1 ≠ 0#64) (hm1_al : m1.toNat % 8 = 0) (hm1_bnd : m1.toNat + 40 ≤ USER_VA_LIMIT)
    (hf : MallocImplFrame rb0 rb) (hx0 : rb.x0 = u1) (hx2 : rb.x2 = BitVec.ofNat 64 (sc0 + 1))
    (hx19 : rb.x19 = BitVec.ofNat 64 sc0) (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx22 : rb.x22 = m1)
    (hx24 : rb.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock"))
    (hx25 : rb.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id))
    (h2f4 : Slow2f4ContAt pl rb0 sc0 req onExit ctx (ptsToU32 (m1 + 24#64) .full av1 ∗ ptsToU32 (m1 + 28#64) .full fm1 ∗ F) post)
    (h150 : (u1.toNat ≤ 12 ∨ (u1 + 3#64).toNat ≤ 12) →
      Fast150ContAt pl rb0 (sc0 + 1) req m1 onExit ctx (ptsToU32 (m1 + 24#64) .full av1 ∗ ptsToU32 (m1 + 28#64) .full fm1 ∗ F) post) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x12c#64)
      (ctx ∗ regsOwn rb ∗ ptsToU32 (m1 + 24#64) .full av1 ∗ ptsToU32 (m1 + 28#64) .full fm1 ∗ F) post := by
  have hpow : USER_VA_LIMIT < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by decide : 48 < 64)
  have hm24_tn : (m1 + 24#64).toNat = m1.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change m1.toNat + 24 < 2 ^ 64; omega)]; rfl
  have hm24_al : (m1 + 24#64).toNat % 4 = 0 := by omega
  have hm24_bnd : (m1 + 24#64).toNat + 4 ≤ 2 ^ 64 := by omega
  have hm28_tn : (m1 + 28#64).toNat = m1.toNat + 28 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change m1.toNat + 28 < 2 ^ 64; omega)]; rfl
  have hm28_al : (m1 + 28#64).toNat % 4 = 0 := by omega
  have hm28_bnd : (m1 + 28#64).toNat + 4 ≤ 2 ^ 64 := by omega
  have hfin144 : ∀ (rb1 : MachineRegs) (x0Val : BitVec 64),
      rb1.sp = rb0.sp - 0x50#64 → rb1.x0 = x0Val → (x0Val = u1 ∨ x0Val = u1 + 3#64) →
      rb1.x2 = BitVec.ofNat 64 (sc0 + 1) →
      rb1.x19 = BitVec.ofNat 64 sc0 → rb1.x20 = BitVec.ofNat 64 req → rb1.x22 = m1 →
      rb1.x24 = Arm64.Obj.pageOf (pl.symAddr "__malloc_lock") →
      rb1.x25 = Arm64.Obj.pageOf (pl.atomAddr malloc_contextAtom.id) → MallocImplFrame rb0 rb1 →
      Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0x144#64)
        (ctx ∗ regsOwn rb1 ∗ ptsToU32 (m1 + 24#64) .full av1 ∗ ptsToU32 (m1 + 28#64) .full fm1 ∗ F) post := by
    intro rb1 x0Val hsp1 hx0_1 hx0_ok hx2_1 hx19_1 hx20_1 hx22_1 hx24_1 hx25_1 hf1
    conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb1, hx0_1, hx2_1, hx19_1, hx20_1, hx22_1, hx24_1, hx25_1, hsp1]
    sym_step; sym_branch hbhi
    · exact reaches_bind_regs fun rb' hrb' =>
        h2f4 rb' (frame_upd_slotted hf1 hrb') (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
    · have hx0_le : x0Val.toNat ≤ 12 := toNat_le_12_of_not_hi x0Val (by simpa using hbhi)
      have hu1_ok : u1.toNat ≤ 12 ∨ (u1 + 3#64).toNat ≤ 12 :=
        hx0_ok.elim (fun h => Or.inl (h ▸ hx0_le)) (fun h => Or.inr (h ▸ hx0_le))
      sym_step; exact reaches_bind_regs fun rb' hrb' =>
        h150 hu1_ok rb' (frame_upd_slotted hf1 hrb') (by rw [hrb']; exact mov_w_ofNat_lt48_slotted hsc1)
          (by rw [hrb']) (by rw [hrb']) (by rw [hrb']) (by rw [hrb'])
  conv => lhs; rw [AtomSep.MachineRegs.eta_eq rb, hx0, hx2, hx19, hx20, hx22, hx24, hx25, hf.sp_eq]
  sym_branch hcbz
  · exfalso; exact hm1_nz (by simpa using hcbz)
  · sym_step; sym_branch _hcbnz1
    · exact reaches_bind_regs fun rb1 hrb1 => hfin144 rb1 u1 (by rw [hrb1]) (by rw [hrb1]) (Or.inl rfl)
        (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
        (frame_upd_slotted hf hrb1)
    · sym_step; sym_branch _hcbnz2
      · exact reaches_bind_regs fun rb1 hrb1 => Reaches.mono_pre (Entails.of_eq (by ac_rfl))
          (hfin144 rb1 u1 (by rw [hrb1]) (by rw [hrb1]) (Or.inl rfl)
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]) (by rw [hrb1]) (frame_upd_slotted hf hrb1))
      · sym_step; exact reaches_bind_regs fun rb1 hrb1 => Reaches.mono_pre (Entails.of_eq (by ac_rfl))
          (hfin144 rb1 (u1 + 3#64) (by rw [hrb1]) (by rw [hrb1]) (Or.inr rfl)
            (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1]) (by rw [hrb1])
            (by rw [hrb1]) (by rw [hrb1]) (frame_upd_slotted hf hrb1))

end BumpAt

theorem step_slotted_c4_zero_id_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {req physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hx19 : rb.x19 = BitVec.ofNat 64 (Pure.sizeToClass req))
    (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx21 : rb.x21 = BitVec.ofNat 64 (Pure.sizeToClass req)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  let sc0 := Pure.sizeToClass req
  have hsc0 : sc0 < 48 := Pure.sizeToClass_lt_48 he.hreq_hi
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans he.hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hnl0 : ctx ⊢ ptsTo (pl.symAddr "__libc" + 3#64) .discarded [0#8] :=
    Entails.trans (Entails.trans he.hctx (by unfold MallocngCoreCodeRodataCtx MallocngLibcAuxvCtx; sep_frame))
      need_locks_zero_of_libcCtx
  have hmca : malloc_contextAtom.id = malloc_contextAtomId := rfl
  let ctxA := pl.atomAddr malloc_contextAtomId
  let fullP : SepProp := mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗
    slottedGhostGlobalsSep γ pl st retiredIds ∗ allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
    sepList (groupSepAt vg) st.groups
  have mk2f4 : ∀ P, P = fullP → Slow2f4ContAt pl rb0 sc0 req onExit ctx P
      (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
    fun P hP rb' hf' hx19' hx20' hx24' hx25' =>
      Reaches.mono_pre (Entails.of_eq (by rw [hP]))
        (step_slotted_slow_2f4_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := fastSmall)
          he hf' hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl) hx19' hx20' hx24' hx25')
  have mk150 : ∀ (sc : Nat) (m : BitVec 64) P, sc < 48 → SlottedSizeClassChoice req sc →
      SlottedBumpUsageGuard st req sc → m = activeHeadMetaAddr st sc →
      P = fullP → Fast150ContAt pl rb0 sc req m onExit ctx P
        (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
    fun sc m P hsc hsc_ch hbump_g hm hP rb' hf' hx19' hx20' hx22' hx24' hx25' =>
      Reaches.mono_pre (Entails.of_eq (by rw [hP]))
        (step_slotted_at_150_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := fastSmall)
          he hf' hsc hsc_ch hbump_g hx19' hx20' (hx22'.trans hm) hx24' hx25')
  let baseRest : SepProp := mallocCtxHeadSep ctxA st ∗
    ptsToU32 (ctxA + 0x0c#64) .full (BitVec.ofNat 32 st.mmapCounter) ∗ mallocCtxMidSep ctxA st ∗
    mallocCtxUnmapSep ctxA st ∗ mallocCtxBouncesSep ctxA st ∗
    ptsTo (ctxA + 0x390#64) .full [st.seq] ∗ mallocCtxTailSepAt vg ctxA st physBudget slotsBudget
  have ham_base : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (mallocCtxActiveSep ctxA st ∗ mallocCtxUsageSep ctxA st ∗ baseRest) := by
    rw [allocMetaStateSep_eq_slotFields (vg := vg), hmca]; dsimp only [ctxA, baseRest]; ac_rfl
  have hpull_m0 : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full (activeHeadMetaAddr st sc0) ∗
        (mallocCtxActiveRestSep ctxA st sc0 ∗ mallocCtxUsageSep ctxA st ∗ baseRest)) := by
    rw [ham_base, mallocCtxActiveSep_extract ctxA st hsc0]; ac_rfl
  have hpull_u0 : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      (ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * sc0)) .full (st.usageByClass.getD sc0 0#64) ∗
        (mallocCtxActiveSep ctxA st ∗ mallocCtxUsageRestSep ctxA st sc0 ∗ baseRest)) := by
    rw [ham_base, mallocCtxUsageSep_extract ctxA st hsc0]; ac_rfl
  refine Reaches.mono_pre
    (Entails.of_eq (show _ = ctx ∗ regsOwn rb ∗
      ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * sc0)) .full (activeHeadMetaAddr st sc0) ∗
      (mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        (mallocCtxActiveRestSep ctxA st sc0 ∗ mallocCtxUsageSep ctxA st ∗ baseRest) ∗
        sepList (groupSepAt vg) st.groups)
      by rw [hpull_m0]; ac_rfl)) ?_
  refine step_c4_to_108_at he.hpl hcode hnl0 hsc0 hf hx19 hx20 hx21
    (mk150 sc0 _ _ hsc0 (Or.inl rfl) (SlottedBumpUsageGuard.of_eq rfl) rfl
      (by dsimp only [ctxA, fullP] at hpull_m0 ⊢; rw [hpull_m0]; ac_rfl))
    (mk2f4 _ (by dsimp only [ctxA, fullP] at hpull_m0 ⊢; rw [hpull_m0]; ac_rfl)) ?_
  intro rb108 hf108 hsc1 hbmp heven hx1_108 hx19_108 hx20_108 hx21_108 hx24_108 hx25_108
  have hch1 : SlottedSizeClassChoice req (sc0 + 1) := Or.inr ⟨hbmp.1, hbmp.2.1, hbmp.2.2, rfl⟩
  refine Reaches.mono_pre (reframe_am_slotted hpull_m0 hpull_u0)
    (step_108_to_114_at he.hpl hcode hsc0 hf108 hx1_108 hx19_108 hx20_108 hx21_108 hx24_108 hx25_108
      (mk2f4 _ (by dsimp only [ctxA, fullP] at hpull_u0 ⊢; rw [hpull_u0]; ac_rfl)) ?_)
  intro rb114 hf114 hu0 hx1_114 hx19_114 hx20_114 hx24_114 hx25_114
  have hpull_114 : allocMetaStateSepAt vg pl st physBudget slotsBudget =
      ((ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full (activeHeadMetaAddr st (sc0 + 1)) ∗
        ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full (st.usageByClass.getD (sc0 + 1) 0#64)) ∗
        (mallocCtxActiveRestSep ctxA st (sc0 + 1) ∗ mallocCtxUsageRestSep ctxA st (sc0 + 1) ∗ baseRest)) := by
    rw [ham_base, mallocCtxActiveSep_extract ctxA st hsc1, mallocCtxUsageSep_extract ctxA st hsc1]; ac_rfl
  refine Reaches.mono_pre
    (Entails.trans (reframe_am_slotted hpull_u0 hpull_114)
      (Entails.of_eq (show _ = ctx ∗ regsOwn rb114 ∗
        ptsToU64 (ctxA + BitVec.ofNat 64 (0x50 + 8 * (sc0 + 1))) .full (activeHeadMetaAddr st (sc0 + 1)) ∗
        ptsToU64 (ctxA + BitVec.ofNat 64 (0x1d0 + 8 * (sc0 + 1))) .full (st.usageByClass.getD (sc0 + 1) 0#64) ∗
        (mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
          (mallocCtxActiveRestSep ctxA st (sc0 + 1) ∗ mallocCtxUsageRestSep ctxA st (sc0 + 1) ∗ baseRest) ∗
          sepList (groupSepAt vg) st.groups) by ac_rfl))) ?_
  refine step_114_to_12c_at he.hpl hcode hsc0 hsc1 heven hf114 hx1_114 hx19_114 hx20_114 hx24_114 hx25_114 ?_
  intro rb12c hf12c hx0_12c hx2_12c hx19_12c hx20_12c hx22_12c hx24_12c hx25_12c
  refine Reaches.mono_pre
    (Entails.of_eq (show _ = ctx ∗ regsOwn rb12c ∗ fullP
      by dsimp only [ctxA, fullP] at hpull_114 ⊢; rw [hpull_114]; ac_rfl)) ?_
  rcases activeHead_of_inv he.hinv hsc1 with hm1_zero | ⟨gPos1, hgPos1, hm1_eq, _, hm1_nz, hm1_al, hm1_bnd⟩
  · exact step_12c_zero_to_150_at hcode hsc1 hf12c hx0_12c hx2_12c hx19_12c hx20_12c
      (hx22_12c.trans hm1_zero) hx24_12c hx25_12c (mk2f4 _ rfl)
      (fun hu1 => mk150 (sc0 + 1) 0#64 _ hsc1 hch1
        (SlottedBumpUsageGuard.of_bump he.hinv hsc1 hu0 (Or.inr hu1)) hm1_zero.symm rfl)
  · let g1 := st.groups[gPos1]'hgPos1
    have hpull_g1 : sepList (groupSepAt vg) st.groups =
        (ptsToU32 (g1.metaAddr + 24#64) .full g1.availMask ∗ ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗
          (groupSepMasksRestAt vg g1 ∗ sepList (groupSepAt vg) (st.groups.take gPos1 ++ st.groups.drop (gPos1 + 1)))) := by
      rw [sepList_extract (groupSepAt vg) st.groups gPos1 hgPos1, groupSepAt_eq_masks_ro vg g1]; ac_rfl
    refine Reaches.mono_pre
      (Entails.of_eq (show _ = ctx ∗ regsOwn rb12c ∗
        ptsToU32 (g1.metaAddr + 24#64) .full g1.availMask ∗ ptsToU32 (g1.metaAddr + 28#64) .full g1.freedMask ∗
        (mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
          allocMetaStateSepAt vg pl st physBudget slotsBudget ∗
          (groupSepMasksRestAt vg g1 ∗ sepList (groupSepAt vg) (st.groups.take gPos1 ++ st.groups.drop (gPos1 + 1))))
        by dsimp only [fullP]; rw [hpull_g1]; ac_rfl)) ?_
    exact step_12c_meta_to_150_at hcode hsc1 hm1_nz hm1_al hm1_bnd hf12c hx0_12c hx2_12c
      hx19_12c hx20_12c (hx22_12c.trans hm1_eq) hx24_12c hx25_12c
      (mk2f4 _ (by dsimp only [fullP]; rw [hpull_g1]; ac_rfl))
      (fun hu1 => mk150 (sc0 + 1) g1.metaAddr _ hsc1 hch1
        (SlottedBumpUsageGuard.of_bump he.hinv hsc1 hu0 hu1) hm1_eq.symm
        (by dsimp only [fullP]; rw [hpull_g1]; ac_rfl))

theorem step_slotted_c4_id_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {req physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hx19 : rb.x19 = BitVec.ofNat 64 (Pure.sizeToClass req))
    (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx21 : rb.x21 = BitVec.ofNat 64 (Pure.sizeToClass req)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (step_slotted_c4_zero_id_at deps he hf hx19 hx20 hx21))

theorem step_slotted_c4_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {pl : LinkPlacement} (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    {γ : GName} {rb0 rb : MachineRegs} {st : Pure.MallocngState}
    {req physBudget slotsBudget stackNeed : Nat} {retiredIds : List Nat} {fastSmall : Bool}
    (he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
      req physBudget slotsBudget stackNeed fastSmall)
    (hf : MallocImplFrame rb0 rb) (hx19 : rb.x19 = BitVec.ofNat 64 (Pure.sizeToClass req))
    (hx20 : rb.x20 = BitVec.ofNat 64 req) (hx21 : rb.x21 = BitVec.ofNat 64 (Pure.sizeToClass req)) :
    Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id + 0xc4#64)
      (ctx ∗ regsOwn rb ∗ mallocImplStackSep rb0 (rb0.sp - 0x50#64) stackNeed ∗ slottedGhostGlobalsSep γ pl st retiredIds ∗
        allocMetaStateSepAt vg pl st physBudget slotsBudget ∗ sepList (groupSepAt vg) st.groups)
      (slottedOpenRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall) :=
  Reaches.mono_post
    (slottedOpenIdRetPostAt_to_open vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
    (step_slotted_c4_id_at deps he hf hx19 hx20 hx21)

/-! ## 2. Symbol-Level Slotted & Combined `malloc` Contracts at `vg : VaGranularity` -/

private theorem malloc_wrap_ok_slotted {onExit : ProcessOutcome → Prop} {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {spec : AbiSpec} (hpl : MallocngPlacement pl)
    (hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl)
    (hok : AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx spec) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx spec := by
  rw [hpl.sym_malloc]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  rw [show pl.atomAddr mallocAtom.id = pl.atomAddr mallocAtom.id + BitVec.ofNat 64 0 by simp]
  have hcs0 : CalleeSavedPreserved rb0 rb0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine Reaches.mono_pre
    (show (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0) ⊢
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp spec.stackNeed ∗ spec.pre rb0 ∗ emp) by sep_frame) ?_
  refine step_atom_tail_jump26_conseq (atom := mallocAtom) (pl := pl) (off := 0x0)
    (rb0 := rb0) (rb := rb0) (cap := spec.stackNeed) (spec := spec) (R := emp)
    hcode_wrap rfl rfl rfl hpl.ndef_libc_malloc_impl (by decide) (by decide) rfl hcs0 hsp0 (Nat.le_refl _)
    (by simp [LinkPlacement.callTarget, hpl.ven_malloc, LinkPlacement.targetBase]; exact hok)
    fun rb' _hcs' => by sep_frame

/-- Zero-tracking ID-exposing symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on
    `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_zero_id_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastSmall : Bool := false)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  rw [hpl.sym_libc_malloc_impl]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  change Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
    (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
      (mallocImplSlottedOpenIdZeroSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall).pre rb0)
    (slottedOpenIdZeroRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
  have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  have hthr_le_max : Pure.MMAP_THRESHOLD ≤ Pure.MAX_MALLOC_REQ := by decide
  rw [stackBelow_split_bottom (Nat.le_refl stackNeed)]
  refine Reaches.assert_pure (φ := stackNeed ≤ rb0.sp.toNat) (by sep_frame) fun hsp_bound => ?_
  cases fastSmall
  · dsimp only [mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧
        Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25)
      (by sep_frame)
      fun ⟨hreq_lo, hreq_lt, hinv, hphys_cost, hslots_cost, hphys_cap, hmeta_guard⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl
      hreq_lo (by omega) (fun hge => by omega) ?_
    intro _hlt rb1 hf1 hx20_1
    refine step_sizeToClass_3c_to_c4 hcode hdeb hsc_ro hreq_lo hreq_lt hf1 hx20_1 ?_
    intro rb2 hf2 hx20_2 hx19_2 hx21_2
    have he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
        rb0.x0.toNat physBudget slotsBudget stackNeed false :=
      ⟨hpl, hctx, h_alloc_slot, hsp0, ⟨hsp_need, hsp_bound⟩, hinv, hreq_lo, hreq_lt,
        ⟨hphys_cost, hslots_cost, hmeta_guard⟩, hphys_cap, rfl⟩
    refine Reaches.mono_pre (by unfold mmapOpenHeapSepAt slottedGhostGlobalsSep; sep_frame)
      (step_slotted_c4_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := false)
        he hf2 hx19_2 hx20_2 hx21_2)
  · dsimp only [mallocImplSlottedOpenIdZeroSpecAt, mallocImplSlottedOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        (∀ sc, SlottedSizeClassChoice rb0.x0.toNat sc →
          AllocSlotFastSmallPre sc rb0.x0.toNat st physBudget slotsBudget) ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg)
      (by sep_frame) fun ⟨hreq_lo, hreq_lt, hinv, hfast_pre, hphys_cap⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl
      hreq_lo (by omega) (fun hge => by omega) ?_
    intro _hlt rb1 hf1 hx20_1
    refine step_sizeToClass_3c_to_c4 hcode hdeb hsc_ro hreq_lo hreq_lt hf1 hx20_1 ?_
    intro rb2 hf2 hx20_2 hx19_2 hx21_2
    have he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
        rb0.x0.toNat physBudget slotsBudget stackNeed true :=
      ⟨hpl, hctx, h_alloc_slot_fast, hsp0, ⟨hsp_need, hsp_bound⟩, hinv, hreq_lo, hreq_lt,
        hfast_pre, hphys_cap, rfl⟩
    refine Reaches.mono_pre (by unfold mmapOpenHeapSepAt slottedGhostGlobalsSep; sep_frame)
      (step_slotted_c4_zero_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := true)
        he hf2 hx19_2 hx20_2 hx21_2)

/-- ID-exposing symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_id_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880) (fastSmall : Bool := false)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  exact Reaches.bupd_post
    (Reaches.mono_post
      (slottedOpenIdZeroRetPostAt_to_id vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed fastSmall)
      (libc_malloc_impl_slotted_zero_id_open_with_slot_ok_at hpl deps hctx
        h_alloc_slot h_alloc_slot_fast st retiredIds physBudget slotsBudget stackNeed fastSmall hsp_need
        rb0 stackNeed hsp0 (Nat.le_refl _)))

/-- Open-state symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` on `1 ≤ req < MMAP_THRESHOLD` at `vg`. -/
theorem libc_malloc_impl_slotted_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (fastSmall : Bool)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget fastSmall))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) := by
  refine AbiCallOk.conseq
    (spec := mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall)
    (Nat.le_refl _) (fun _ => Entails.rfl)
    (mallocImplSlottedOpenIdSpecAt_post_to_open vg γ pl st retiredIds physBudget slotsBudget stackNeed fastSmall) ?_
  cases fastSmall
  · rw [hpl.sym_libc_malloc_impl]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    change Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed false).pre rb0)
      (slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed false)
    have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hthr_le_max : Pure.MMAP_THRESHOLD ≤ Pure.MAX_MALLOC_REQ := by decide
    rw [stackBelow_split_bottom (Nat.le_refl stackNeed)]
    refine Reaches.assert_pure (φ := stackNeed ≤ rb0.sp.toNat) (by sep_frame) fun hsp_bound => ?_
    dsimp only [mallocImplSlottedOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
        Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physBudget ∧
        Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsBudget ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg ∧
        metaShiftGuardAt vg st 25)
      (by sep_frame)
      fun ⟨hreq_lo, hreq_lt, hinv, hphys_cost, hslots_cost, hphys_cap, hmeta_guard⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl
      hreq_lo (by omega) (fun hge => by omega) ?_
    intro _hlt rb1 hf1 hx20_1
    refine step_sizeToClass_3c_to_c4 hcode hdeb hsc_ro hreq_lo hreq_lt hf1 hx20_1 ?_
    intro rb2 hf2 hx20_2 hx19_2 hx21_2
    have he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
        rb0.x0.toNat physBudget slotsBudget stackNeed false :=
      ⟨hpl, hctx, h_alloc_slot, hsp0, ⟨hsp_need, hsp_bound⟩, hinv, hreq_lo, hreq_lt,
        ⟨hphys_cost, hslots_cost, hmeta_guard⟩, hphys_cap, rfl⟩
    refine Reaches.mono_pre (by unfold mmapOpenHeapSepAt slottedGhostGlobalsSep; sep_frame)
      (step_slotted_c4_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := false)
        he hf2 hx19_2 hx20_2 hx21_2)
  · rw [hpl.sym_libc_malloc_impl]; apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    change Reaches onExit (pl.atomAddr mallocng_malloc_libc_malloc_implAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        (mallocImplSlottedOpenIdSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed true).pre rb0)
      (slottedOpenIdRetPostAt vg γ pl rb0 st retiredIds physBudget slotsBudget stackNeed true)
    have hcode : ctx ⊢ CodeAtomLoaded mallocng_malloc_libc_malloc_implAtom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hdeb : ctx ⊢ RODataAtomLoaded debruijn32_4681Atom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hsc_ro : ctx ⊢ RODataAtomLoaded malloc_size_classesAtom pl :=
      Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
    have hthr_le_max : Pure.MMAP_THRESHOLD ≤ Pure.MAX_MALLOC_REQ := by decide
    rw [stackBelow_split_bottom (Nat.le_refl stackNeed)]
    refine Reaches.assert_pure (φ := stackNeed ≤ rb0.sp.toNat) (by sep_frame) fun hsp_bound => ?_
    dsimp only [mallocImplSlottedOpenIdSpecAt]
    refine Reaches.assert_pure
      (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧ Pure.MallocngStateInv st ∧
        (∀ sc, SlottedSizeClassChoice rb0.x0.toNat sc →
          AllocSlotFastSmallPre sc rb0.x0.toNat st physBudget slotsBudget) ∧
        4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
          physBudget ≤ maxHeapPhysInit vg)
      (by sep_frame) fun ⟨hreq_lo, hreq_lt, hinv, hfast_pre, hphys_cap⟩ => ?_
    refine Reaches.mono_pre
      (show _ ⊢ ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp stackNeed ∗
        mmapOpenHeapSepAt vg γ pl st retiredIds physBudget slotsBudget by sep_frame) ?_
    refine step_mallocImpl_prologue_00_to_38 hcode hsp0 (by omega) hsp_bound rfl
      hreq_lo (by omega) (fun hge => by omega) ?_
    intro _hlt rb1 hf1 hx20_1
    refine step_sizeToClass_3c_to_c4 hcode hdeb hsc_ro hreq_lo hreq_lt hf1 hx20_1 ?_
    intro rb2 hf2 hx20_2 hx19_2 hx21_2
    have he : SlottedEnvAt ctx deps auxvPtr pairs randPtr rand16 secureByte rb0 st
        rb0.x0.toNat physBudget slotsBudget stackNeed true :=
      ⟨hpl, hctx, h_alloc_slot, hsp0, ⟨hsp_need, hsp_bound⟩, hinv, hreq_lo, hreq_lt,
        hfast_pre, hphys_cap, rfl⟩
    refine Reaches.mono_pre (by unfold mmapOpenHeapSepAt slottedGhostGlobalsSep; sep_frame)
      (step_slotted_c4_id_at deps (γ := γ) (retiredIds := retiredIds) (fastSmall := true)
        he hf2 hx19_2 hx20_2 hx21_2)

theorem libc_malloc_impl_swiss_slotted_open_with_slot_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot_fast : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget true))
    (st : Pure.MallocngState) (retiredIds : List Nat)
    (physBudget slotsBudget : Nat) (stackNeed : Nat := 4880)
    (hsp_need : 896 ≤ stackNeed := by decide) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocImplSlottedOpenSpecAt vg γ pl st retiredIds physBudget slotsBudget stackNeed true) :=
  libc_malloc_impl_slotted_open_with_slot_ok_at hpl deps hctx true h_alloc_slot_fast st retiredIds
    physBudget slotsBudget stackNeed hsp_need

/-- Fold `mmapOpenHeapSepAt vg γ pl st retiredIds (pa + pe) (sa + se)` into `MallocngHeapPAt vg Q`. -/
theorem mmapOpenHeapSepAt_to_heapPAt {vg : VaGranularity} {Q : HeapStatePred} {γ : GName}
    {pl : LinkPlacement} {st : Pure.MallocngState} {retiredIds : List Nat} {pa pe sa se : Nat}
    (hinv : Pure.MallocngStateInv st)
    (hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      pa + pe ≤ maxHeapPhysInit vg)
    (hQ : Q st pa pe sa se) :
    mmapOpenHeapSepAt vg γ pl st retiredIds (pa + pe) (sa + se) ⊢
      MallocngHeapPAt vg Q γ pl pa sa := by
  unfold mmapOpenHeapSepAt allocMetaStateSepAt MallocngHeapPAt
  refine Entails.trans ?_ (sepExists_intro _ st)
  refine Entails.trans ?_ (sepExists_intro _ pe)
  refine Entails.trans ?_ (sepExists_intro _ se)
  refine Entails.trans ?_ (sepExists_intro _ retiredIds)
  exact pure_sepConj_intro_left ⟨hinv, hcap, hQ⟩ (by sep_frame)

/-- `AbiSpec` for `malloc(req)` / `__libc_malloc_impl(req)` stepping `heapIn → heapOut` at `vg`. -/
def mallocNonOomStepSpecAt (vg : VaGranularity) (heapIn heapOut : Nat → Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (physAvail slotsAvail : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := (mallocNonOomSpecAt vg heapIn block physAvail slotsAvail stackNeed).pre
  post := (mallocNonOomSpecAt vg heapOut block physAvail slotsAvail stackNeed).post

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` stepping
    `MallocngHeapPAt vg P → MallocngHeapPAt vg Q` (`fastSmall = false`, `fastOnly = false`). -/
theorem libc_malloc_impl_pq_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hmax_le : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by cases vg <;> decide
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocNonOomStepSpecAt, mallocNonOomSpecAt, mallocNonOomSpec]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt vg ∧
      Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail ∧ Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail)
    (by sep_frame) fun ⟨hreq1, hreq_hi, hpcost, hscost⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg ∧
      P st physAvail pe slotsAvail se)
    (by sep_frame) fun ⟨hinv, hcap, hP⟩ => ?_
  have hm25 : metaShiftGuardAt vg st 25 := hmeta_guard st pe se hinv hcap hP
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_with_slot_ok_at (γ := γ) hpl deps hctx false h_alloc_slot
      st retiredIds (physAvail + pe) (slotsAvail + se) 4880 (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 25 :=
        ⟨hreq1, hlt, hinv, by omega, by omega, by omega, hm25⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have ⟨hinv'', hcap'', _, _, sc, _, _, _, _, hsc48, hchoice, _, hextra, _, _, _⟩ := hstep
      have ⟨hpb_rem, hsb_rem, _⟩ := hextra.2.2.2.2.2.2
      have hneed_p := Pure.allocSlotPhysNeed_le_mallocPhysCost hreq1 hlt hsc48 hchoice.to_or
      have hneed_s := Pure.allocSlotSlotsNeed_le_mallocSlotsCost sc rb0.x0.toNat hlt
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ'' := hslot st st'' pe se rb0.x0.toNat physRem slotsRem hreq1 hlt
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv'' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap'') hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_core_open_ok_at (γ := γ) hpl deps hctx st retiredIds
      (physAvail + pe) (slotsAvail + se) 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpecAt, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      have hslot_le := maxMallocReqAt_le_mmapSlot vg
      have hreq_b : rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) :=
        le_maxMmapSlotReqAtBudget_of_guard (by omega)
          (hva_guard rb0.x0.toNat st pe se hge hreq_hi hpcost hscost hinv hcap hP)
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧
          rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg (slotsAvail + se) ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ physAvail + pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsAvail + se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
            (physAvail + pe) ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0 :=
        ⟨hge, hreq_b, hinv, by omega, by omega, by omega, metaShiftGuardAt_mono hm25 (by omega)⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpecAt]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hout := Mmap63OpenStepAt.slot_outcome hstep
      have ⟨hinv', hcap', _⟩ := hstep
      have hcost_p : Pure.mallocPhysCost rb0.x0.toNat = Arm64.pageAlignUp (rb0.x0.toNat + 20) + 16384 := by
        unfold Pure.mallocPhysCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]; rfl
      have hcost_s : Pure.mallocSlotsCost rb0.x0.toNat = 12 := by
        unfold Pure.mallocSlotsCost; simp only [Nat.not_lt.mpr hge, ↓reduceIte]
      have hsc_le6 : vmaTokenSlotCost vg (Arm64.pageAlignUp (rb0.x0.toNat + 20)) ≤ 6 :=
        vmaTokenSlotCost_le_six vg (Arm64.pageAlignUp (rb0.x0.toNat + 20))
      have hrem_le : physAvail - Pure.mallocPhysCost rb0.x0.toNat ≤ physRem ∧
          slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat ≤ slotsRem := by
        rcases hout with ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, hpb_lo, _, hsb_lo, _⟩ <;> omega
      let pa' := physAvail - Pure.mallocPhysCost rb0.x0.toNat
      let sa' := slotsAvail - Pure.mallocSlotsCost rb0.x0.toNat
      have hp_eq : pa' + (physRem - pa') = physRem := by dsimp only [pa']; omega
      have hs_eq : sa' + (slotsRem - sa') = slotsRem := by dsimp only [sa']; omega
      have hQ' := hmmap st st' newG pe se rb0.x0.toNat physRem slotsRem hge hreq_hi
        hpcost hscost hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl pa' sa' := by
        rw [← hp_eq, ← hs_eq]
        exact mmapOpenHeapSepAt_to_heapPAt hinv' (by rw [Nat.add_assoc _ pa', hp_eq]; exact hcap') hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Symbol-level `malloc(req)` stepping `MallocngHeapPAt vg P → MallocngHeapPAt vg Q`. -/
theorem malloc_pq_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      SlottedOpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st'' physRem slotsRem →
      Q st'' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      Mmap63OpenStepAt vg false req (physAvail + pe) (slotsAvail + se) st st' newG physRem slotsRem →
      Q st' (physAvail - Pure.mallocPhysCost req) (physRem - (physAvail - Pure.mallocPhysCost req))
        (slotsAvail - Pure.mallocSlotsCost req) (slotsRem - (slotsAvail - Pure.mallocSlotsCost req)))
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat) (st : Pure.MallocngState) (pe se : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      P st physAvail pe slotsAvail se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) (slotsAvail + se) := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomStepSpecAt vg (MallocngHeapPAt vg P γ pl) (MallocngHeapPAt vg Q γ pl)
        (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_ok_slotted hpl hcode_wrap
    (libc_malloc_impl_pq_with_slot_sym_ok_at hpl deps hctx h_alloc_slot physAvail slotsAvail hslot hmmap hmeta_guard hva_guard)

/-- Symbol-level `AbiCallOk` for `__libc_malloc_impl(req)` at `vg : VaGranularity` (`mallocNonOomSpecAt`). -/
theorem libc_malloc_impl_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have h0 := libc_malloc_impl_pq_with_slot_sym_ok_at (P := fun _ _ _ _ _ => True) (Q := fun _ _ _ _ _ => True)
    (γ := γ) hpl deps hctx h_alloc_slot physAvail slotsAvail
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun st pe _ hinv hcap _ => hmeta_guard st pe hinv hcap)
    (fun req _ _ _ hge hhi hpc hsc _ _ _ =>
      largeVaReserveGuardAt_mono (hva_guard req hge hhi hpc hsc) (Nat.le_refl _) (Nat.le_add_right _ _))
  rw [MallocngHeapPAt_true_fn_eq vg γ pl] at h0
  exact h0

/-- Symbol-level `AbiCallOk` for `malloc(req)` at `vg : VaGranularity` (`mallocNonOomSpecAt`). -/
theorem malloc_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (physAvail slotsAvail : Nat)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe : Nat),
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        physAvail + pe ≤ maxHeapPhysInit vg →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg →
      Pure.mallocPhysCost req ≤ physAvail → Pure.mallocSlotsCost req ≤ slotsAvail →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) slotsAvail := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocNonOomSpecAt vg (MallocngHeapAt vg γ pl) (MallocngBlock γ) physAvail slotsAvail 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_ok_slotted hpl hcode_wrap
    (libc_malloc_impl_with_slot_sym_ok_at hpl deps hctx h_alloc_slot physAvail slotsAvail hmeta_guard hva_guard)

/-- Amortized open-pool `malloc(req)` `AbiSpec` stepping `heapIn → heapOut` at `pa = 0, sa = 0`
    under caller request predicate `reqCond req`. -/
def mallocOpenPoolStepSpecAt (vg : VaGranularity) (reqCond : Nat → Prop)
    (heapIn heapOut : SepProp) (block : BitVec 64 → Nat → SepProp) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    let req := rb.x0.toNat
    ⌜1 ≤ req ∧ req ≤ maxMallocReqAt vg ∧ reqCond req⌝ ∗ heapIn
  post := fun rb rb' =>
    let req := rb.x0.toNat; let ptr := rb'.x0
    ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧ ptr.toNat + req ≤ USER_VA_LIMIT ∧ ptr.toNat + req ≤ 2 ^ 64⌝ ∗
    ptsToUninit ptr req ∗ block ptr req ∗ heapOut

/-- Amortized open-pool `__libc_malloc_impl(req)` contract (`pa = 0, sa = 0`, `fastSmall = false`,
    `fastOnly = false`) stepping `MallocngHeapPAt vg P γ pl 0 0 → MallocngHeapPAt vg Q γ pl 0 0`
    whenever `P` implies sufficient `(pe, se)` headroom for `req`. -/
theorem libc_malloc_impl_open_pool_step_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {reqCond : Nat → Prop}
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (hbudget : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st → P st 0 pe 0 se →
      Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      SlottedOpenStepAt vg false req pe se st st'' physRem slotsRem →
      Q st'' 0 physRem 0 slotsRem)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      Mmap63OpenStepAt vg false req pe se st st' newG physRem slotsRem →
      Q st' 0 physRem 0 slotsRem)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) se := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "__libc_malloc_impl") ctx
      (mallocOpenPoolStepSpecAt vg reqCond (MallocngHeapPAt vg P γ pl 0 0)
        (MallocngHeapPAt vg Q γ pl 0 0) (MallocngBlock γ) 4880) := by
  have hmax_le : maxMallocReqAt vg ≤ Pure.MAX_MALLOC_REQ := by cases vg <;> decide
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  dsimp only [mallocOpenPoolStepSpecAt]
  refine Reaches.assert_pure
    (φ := 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMallocReqAt vg ∧ reqCond rb0.x0.toNat)
    (by sep_frame) fun ⟨hreq1, hreq_hi, hrc⟩ => ?_
  conv => lhs; unfold MallocngHeapPAt; simp only [sepExists_sepConj_right]
  refine Reaches.exists_left fun st => Reaches.exists_left fun pe =>
    Reaches.exists_left fun se => Reaches.exists_left fun retiredIds => ?_
  refine Reaches.assert_pure
    (φ := Pure.MallocngStateInv st ∧
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
        0 + pe ≤ maxHeapPhysInit vg ∧ P st 0 pe 0 se)
    (by sep_frame) fun ⟨hinv, hcap0, hP⟩ => ?_
  have ⟨hpcost, hscost⟩ := hbudget st pe se rb0.x0.toNat hreq1 hreq_hi hrc hinv hP
  have hcap : 4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum +
      pe ≤ maxHeapPhysInit vg := by omega
  have hm25 : metaShiftGuardAt vg st 25 :=
    hmeta_guard st pe se rb0.x0.toNat hreq1 hreq_hi hrc hinv hcap hP
  by_cases hlt : rb0.x0.toNat < Pure.MMAP_THRESHOLD
  · have hopen := libc_malloc_impl_slotted_open_with_slot_ok_at (γ := γ) hpl deps hctx false h_alloc_slot
      st retiredIds pe se 4880 (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplSlottedOpenSpecAt, mallocImplSlottedOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hp_in : 1 ≤ rb0.x0.toNat ∧ rb0.x0.toNat < Pure.MMAP_THRESHOLD ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 25 :=
        ⟨hreq1, hlt, hinv, hpcost, hscost, hcap, hm25⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplSlottedOpenSpecAt]
      refine sepExists_elim fun st'' => sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ'' := hslot st st'' pe se rb0.x0.toNat physRem slotsRem hreq1 hlt hrc hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st'' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
            hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ''
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)
  · have hge : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat := Nat.le_of_not_lt hlt
    have hopen := libc_malloc_impl_mmap_core_open_ok_at (γ := γ) hpl deps hctx st retiredIds
      pe se 4880 false (by decide) rb0 4880 hsp0 (Nat.le_refl _)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hopen)
    · dsimp only [mallocImplMmapOpenSpecAt, mallocImplMmapOpenIdSpecAt]
      unfold mmapOpenHeapSepAt allocMetaStateSepAt
      simp only [Nat.zero_add]
      have hslot_le := maxMallocReqAt_le_mmapSlot vg
      have hreq_b : rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg se :=
        le_maxMmapSlotReqAtBudget_of_guard (by omega)
          (hva_guard st pe se rb0.x0.toNat hge hreq_hi hrc hinv hcap hP)
      have hp_in : Pure.MMAP_THRESHOLD ≤ rb0.x0.toNat ∧ rb0.x0.toNat ≤ maxMmapSlotReqAtBudget vg se ∧
          Pure.MallocngStateInv st ∧ Pure.mallocPhysCost rb0.x0.toNat ≤ pe ∧
          Pure.mallocSlotsCost rb0.x0.toNat ≤ se ∧
          4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg ∧
          metaShiftGuardAt vg st 0 :=
        ⟨hge, hreq_b, hinv, hpcost, hscost, hcap, metaShiftGuardAt_mono hm25 (by omega)⟩
      sep_frame
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
      dsimp only [mallocImplMmapOpenSpecAt]
      refine sepExists_elim fun st' => sepExists_elim fun newG =>
        sepExists_elim fun physRem => sepExists_elim fun slotsRem => ?_
      refine pure_sepConj_elim_left fun ⟨hptr_nz, hptr_16, hptr_va, hptr_64, hstep⟩ => ?_
      have hQ' := hmmap st st' newG pe se rb0.x0.toNat physRem slotsRem hge hreq_hi hrc hinv hcap hP hstep
      have hfold : mmapOpenHeapSepAt vg γ pl st' retiredIds physRem slotsRem ⊢
          MallocngHeapPAt vg Q γ pl 0 0 := by
        simpa only [Nat.zero_add] using
          mmapOpenHeapSepAt_to_heapPAt (pa := 0) (pe := physRem) (sa := 0) (se := slotsRem)
            hstep.1 (by simpa only [Nat.add_zero] using hstep.2.1) hQ'
      refine pure_sepConj_intro_left ⟨hptr_nz, hptr_16, hptr_va, hptr_64⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ hfold)

/-- Amortized open-pool `malloc(req)` contract (`pa = 0, sa = 0`, `fastSmall = false`, `fastOnly = false`)
    stepping `MallocngHeapPAt vg P γ pl 0 0 → MallocngHeapPAt vg Q γ pl 0 0`. -/
theorem malloc_open_pool_step_with_slot_sym_ok_at {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx] {P Q : HeapStatePred} {reqCond : Nat → Prop}
    {γ : GName} {pl : LinkPlacement}
    (hpl : MallocngPlacement pl) (deps : MallocngCoreDepsIfaceAt vg onExit pl)
    {auxvPtr : BitVec 64} {pairs : List (BitVec 64 × BitVec 64)}
    {randPtr : BitVec 64} {rand16 : List (BitVec 8)} {secureByte : BitVec 8}
    (hctx : ctx ⊢ MallocngCoreCodeRodataCtx pl deps.Ctx auxvPtr pairs randPtr rand16 secureByte)
    (h_alloc_slot : ∀ sc req st physBudget slotsBudget,
      AbiCallOk onExit (pl.atomAddr alloc_slotAtom.id) ctx
        (allocSlotSpecAt vg pl sc req st physBudget slotsBudget false))
    (hbudget : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st → P st 0 pe 0 se →
      Pure.mallocPhysCost req ≤ pe ∧ Pure.mallocSlotsCost req ≤ se)
    (hslot : ∀ (st st'' : Pure.MallocngState) (pe se req physRem slotsRem : Nat),
      1 ≤ req → req < Pure.MMAP_THRESHOLD → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      SlottedOpenStepAt vg false req pe se st st'' physRem slotsRem →
      Q st'' 0 physRem 0 slotsRem)
    (hmmap : ∀ (st st' : Pure.MallocngState) (newG : Pure.GroupDesc) (pe se req physRem slotsRem : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      Mmap63OpenStepAt vg false req pe se st st' newG physRem slotsRem →
      Q st' 0 physRem 0 slotsRem)
    (hmeta_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      1 ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      metaShiftGuardAt vg st 25 := by
        intros
        simp only [metaShiftGuardAt_gib64, metaShiftGuardAt_gib2, metaShiftGuardAt_gib1,
          metaShiftGuardAt_mib512, metaShiftGuardAt_mib256, metaShiftGuardAt_mib64] <;>
        first | trivial | assumption | omega)
    (hva_guard : ∀ (st : Pure.MallocngState) (pe se req : Nat),
      Pure.MMAP_THRESHOLD ≤ req → req ≤ maxMallocReqAt vg → reqCond req →
      Pure.MallocngStateInv st →
      4096 * st.metaAreas.length + (st.groups.map Pure.GroupDesc.physBytes).sum + pe ≤ maxHeapPhysInit vg →
      P st 0 pe 0 se →
      largeVaReserveGuardAt vg (Arm64.pageAlignUp (req + 20)) se := by
        intros
        simp only [largeVaReserveGuardAt_gib64, largeVaReserveGuardAt_gib2,
          largeVaReserveGuardAt_gib1, largeVaReserveGuardAt_mib512,
          largeVaReserveGuardAt_mib256, largeVaReserveGuardAt_mib64] <;>
        first | trivial | assumption | omega) :
    AbiCallOk onExit (pl.symAddr "malloc") ctx
      (mallocOpenPoolStepSpecAt vg reqCond (MallocngHeapPAt vg P γ pl 0 0)
        (MallocngHeapPAt vg Q γ pl 0 0) (MallocngBlock γ) 4880) := by
  have hcode_wrap : ctx ⊢ CodeAtomLoaded mallocAtom pl :=
    Entails.trans hctx (by unfold MallocngCoreCodeRodataCtx; sep_frame)
  exact malloc_wrap_ok_slotted hpl hcode_wrap
    (libc_malloc_impl_open_pool_step_with_slot_sym_ok_at hpl deps hctx h_alloc_slot hbudget hslot hmmap hmeta_guard hva_guard)

end VerifiedLibraries.Mallocng

end
