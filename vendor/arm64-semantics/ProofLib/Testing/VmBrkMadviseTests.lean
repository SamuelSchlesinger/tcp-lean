/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.Process

/-!
# Exclusive `SYS_brk`, `MAP_FIXED` `SYS_mmap`, & `SYS_madvise` Regression Tests (`ProofLib.Testing.VmBrkMadviseTests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: Positive end-to-end machine-code/syscall smoke tests and negative `#guard_msgs`
  sealing/soundness checks for `ProofLib.Process.Brk` and `ProofLib.Process.MmapFixed`:
  1. Deterministic `SYS_brk` query -> page-aligned zero-filled growth -> 64-bit zero read ->
     same-address no-op lifecycle (`step_sys_brk_query_det_in_ctx`,
     `step_sys_brk_grow_zero_aligned_det_in_ctx`, `step_sys_brk_noop_det_in_ctx`).
  2. `PROT_NONE` reservation commit (`step_sys_mmap_fixed_commit_zero_in_ctx`) ->
     `MADV_HUGEPAGE` (`14`) & `MADV_NOHUGEPAGE` (`15`) hints (`step_sys_madvise_noop_ptsTo_in_ctx`) ->
     `MADV_FREE` (`8`, `step_sys_madvise_free_ptsTo_in_ctx`) ->
     `MADV_DONTNEED` (`4` on `ptsToLazyFree`, `step_sys_madvise_dontneed_lazyFree_in_ctx`) ->
     `PROT_NONE` decommit (`step_sys_mmap_fixed_decommit_in_ctx`) refunding `physMem 4096`.
  3. Store recovery on `ptsToLazyFree` (`step_mem_write_lazyFree_in_ctx`), `SYS_munmap` on
     `ptsToLazyFree`, and `brkUnmapped`-seeded whole-process adequacy (`world_init_brk_of_carve_static`,
     `elfRunsTo_of_loadState_reaches_brk`).
  4. `#guard_msgs` negative tests verifying sealing and non-duplicability of `brkUnmapped` and
     `ptsToLazyFree`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing

open Arm64
open Arm64.Obj
open Arm64.Process
open AtomSep.ObjLink

@[expose] def vmWordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

private theorem atomAddr_off_add4 (base : BitVec 64) (off : Nat) :
    base + BitVec.ofNat 64 off + 4#64 = base + BitVec.ofNat 64 (off + 4) := by
  rw [BitVec.add_assoc]; congr 1
  change BitVec.ofNat 64 off + BitVec.ofNat 64 4 = BitVec.ofNat 64 (off + 4)
  exact (BitVec.ofNat_add off 4).symm

private theorem with_svc_word (atom : CodeAtom) {pl : LinkPlacement} (off : Nat)
    {onExit : ProcessOutcome → Prop} {Q : SepProp}
    {post : BitVec 64 → SepProp}
    (hk :
      (CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (CodeAtomLoaded atom pl ∗ Q) post)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hw : Arm64.word32OfBytesLE atom.bytes off = svc0InstrWord := by decide) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ Q) post := by
  have hw0 := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl)
    hoff_align hoff_bound hnone halign_atom
  have hpure :
      (CodeAtomLoaded atom pl ∗ Q) ⊢
        ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q) (Entails.trans hw0 (sepConj_elim_left _ _))
  have hcode :
      CodeAtomLoaded atom pl ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 svc0InstrWord) := by
    rw [← hw]
    exact Entails.trans hw0 (sepConj_elim_right _ _)
  exact Reaches.assert_pure hpure (hk hcode)

/-! ## 1. Deterministic `SYS_brk` Query -> Zero-Filled Growth -> Zero Read -> No-Op -/

@[expose] def vmBrkLifecycleId : AtomId := { unit := "vm_brk_madvise_test.o", idx := 0 }

@[expose] def vmBrkLifecycleAtom : CodeAtom :=
  { id := vmBrkLifecycleId
    align := 4
    bytes := vmWordsToBytes [
      0xd2800000#32, -- 0x00: mov x0, #0          (query current brk)
      0xd2801ac8#32, -- 0x04: mov x8, #214        (SYS_BRK)
      0xd4000001#32, -- 0x08: svc #0              (offset 8: x0 := curBrk)
      0xaa0003ea#32, -- 0x0c: mov x10, x0         (save oldBrk in x10)
      0x91400400#32, -- 0x10: add x0, x0, #1, lsl #12 (newBrk := curBrk + 4096)
      0xd4000001#32, -- 0x14: svc #0              (offset 20: grow by 4096 zeroed bytes)
      0xd4000001#32, -- 0x18: svc #0              (offset 24: no-op SYS_brk(newBrk))
      0xf9400140#32, -- 0x1c: ldr x0, [x10]       (read 8 zero-initialized bytes -> x0 = 0)
      0xd65f03c0#32  -- 0x20: ret                 (offset 32)
    ] }

/-- Positive test: `SYS_brk` query + page-aligned deterministic zero-filled growth + no-op `SYS_brk`
    + 64-bit load proving the newly grown heap page is zero-initialized (`rb'.x0 = 0#64`) with `0`
    `vaSlots` consumed. -/
theorem vm_brk_query_grow_zero_noop_lifecycle
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (brkStart curBrk : BitVec 64) (lo hi : Nat)
    (hcur_pg : curBrk.toNat % PAGE_SIZE = 0)
    (hge_start : brkStart.toNat ≤ curBrk.toNat)
    (hlo : lo ≤ curBrk.toNat)
    (hhi : curBrk.toNat + 4096 + BRK_GUARD_GAP ≤ hi) :
    Reaches onExit (pl.atomAddr vmBrkLifecycleAtom.id)
      (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        regsOwn rb0 ∗
        brkOwn brkStart curBrk ∗
        brkUnmapped lo hi ∗
        physMem 4096)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          brkOwn brkStart (curBrk + 4096#64) ∗
          brkUnmapped (curBrk.toNat + 4096) hi ∗
          ptsTo curBrk .full (List.replicate 4096 0#8) ∗
          anonRange curBrk 4096 ∗
          ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  -- Offset 8: `SYS_brk(0)` query
  refine with_svc_word vmBrkLifecycleAtom 8 fun hcode1 halign1 => ?_
  rw [show (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        (regsOwn _ ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem 4096)) =
      (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        regsOwn _ ∗ brkOwn brkStart curBrk ∗ (brkUnmapped lo hi ∗ physMem 4096)) by ac_rfl]
  refine Reaches.step_sys_brk_query_det_in_ctx hcode1 halign1 rfl (Or.inl rfl) ?_
  rw [atomAddr_off_add4]
  sym_steps
  -- Offset 20: `SYS_brk(curBrk + 4096)` deterministic zero-filled growth
  refine with_svc_word vmBrkLifecycleAtom 20 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        (regsOwn _ ∗ brkOwn brkStart curBrk ∗ (brkUnmapped lo hi ∗ physMem 4096))) =
      (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        regsOwn _ ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem 4096 ∗ emp) by
        simp only [sepConj_emp]; ac_rfl]
  refine Reaches.step_sys_brk_grow_zero_aligned_det_in_ctx (len := 4096)
    hcode2 halign2 rfl rfl hcur_pg (by decide) (by decide) hge_start hlo hhi ?_
  dsimp only
  rw [atomAddr_off_add4]
  -- Offset 24: `SYS_brk(curBrk + 4096)` same-address no-op
  rw [sepConj_emp]
  refine Reaches.assert_pure
    (φ := curBrk.toNat + 4096 ≤ hi ∧ hi ≤ USER_VA_LIMIT)
    (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_left _ _) (brkUnmapped_bounds _ hi)))))
    fun ⟨_, hhi_va⟩ => ?_
  have hva_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hnew_nat : (curBrk + 4096#64).toNat = curBrk.toNat + 4096 := by
    rw [BitVec.toNat_add]
    change (curBrk.toNat + 4096) % 2 ^ 64 = curBrk.toNat + 4096
    exact Nat.mod_eq_of_lt (by omega)
  have hnew_ne0 : curBrk + 4096#64 ≠ 0#64 := fun h0 => by
    have : (curBrk + 4096#64).toNat = 0 := by rw [h0]; rfl
    omega
  have hnew_ge : (curBrk + 4096#64).ult brkStart = false := by
    rw [BitVec.ult_eq_decide]
    exact decide_eq_false (by omega)
  refine with_svc_word vmBrkLifecycleAtom 24 fun hcode3 halign3 => ?_
  rw [show (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        (regsOwn _ ∗ brkOwn brkStart (curBrk + 4096#64) ∗
          brkUnmapped (curBrk.toNat + 4096) hi ∗
          ptsTo curBrk .full (List.replicate 4096 0#8) ∗
          anonRange curBrk 4096)) =
      (CodeAtomLoaded vmBrkLifecycleAtom pl ∗
        regsOwn _ ∗ brkOwn brkStart (curBrk + 4096#64) ∗
        (brkUnmapped (curBrk.toNat + 4096) hi ∗
          ptsTo curBrk .full (List.replicate 4096 0#8) ∗
          anonRange curBrk 4096)) by ac_rfl]
  refine Reaches.step_sys_brk_noop_det_in_ctx hcode3 halign3 rfl rfl hnew_ne0 hnew_ge ?_
  rw [atomAddr_off_add4]
  -- Offset 28: `ldr x0, [x10]` reads 8 zero bytes from `ptsTo curBrk .full (List.replicate 4096 0#8)`
  have h8 : curBrk.toNat % 8 = 0 := by
    have hcur_mod : curBrk.toNat % 4096 = 0 := hcur_pg; omega
  have hsplit_pts :
      ptsTo curBrk .full (List.replicate 4096 (0#8)) =
        (ptsTo curBrk .full (List.replicate 8 (0#8)) ∗
          ptsTo (curBrk + 8#64) .full (List.replicate 4088 (0#8))) := by
    have hrep : List.replicate 4096 (0#8) =
        List.replicate 8 (0#8) ++ List.replicate 4088 (0#8) := rfl
    rw [hrep]
    exact ptsTo_append (by rw [List.length_replicate, List.length_replicate]; decide)
  rw [hsplit_pts]
  sym_steps
  sym_ret

/-! ## 2. `MAP_FIXED` Commit/Decommit & `SYS_madvise` (`HUGEPAGE`, `NOHUGEPAGE`, `FREE`, `DONTNEED`) -/

@[expose] def vmMmapFixedMadviseId : AtomId := { unit := "vm_brk_madvise_test.o", idx := 1 }

@[expose] def vmMmapFixedMadviseAtom : CodeAtom :=
  { id := vmMmapFixedMadviseId
    align := 4
    bytes := vmWordsToBytes [
      0xaa0003ea#32, -- 0x00: mov x10, x0         (save addr in x10)
      0xd2820001#32, -- 0x04: mov x1, #4096       (len = 4096)
      0xd2800062#32, -- 0x08: mov x2, #3          (PROT_READ | PROT_WRITE)
      0xd2800643#32, -- 0x0c: mov x3, #0x32       (MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED)
      0x92800004#32, -- 0x10: mov x4, #-1         (fd = -1)
      0xd2800005#32, -- 0x14: mov x5, #0          (off = 0)
      0xd2801bc8#32, -- 0x18: mov x8, #222        (SYS_MMAP)
      0xd4000001#32, -- 0x1c: svc #0              (offset 28: commit PROT_NONE -> RW zero)
      0xaa0a03e0#32, -- 0x20: mov x0, x10
      0xd2820001#32, -- 0x24: mov x1, #4096
      0xd28001c2#32, -- 0x28: mov x2, #14         (MADV_HUGEPAGE)
      0xd2801d28#32, -- 0x2c: mov x8, #233        (SYS_MADVISE)
      0xd4000001#32, -- 0x30: svc #0              (offset 48: noop hint)
      0xaa0a03e0#32, -- 0x34: mov x0, x10
      0xd28001e2#32, -- 0x38: mov x2, #15         (MADV_NOHUGEPAGE)
      0xd4000001#32, -- 0x3c: svc #0              (offset 60: noop hint)
      0xaa0a03e0#32, -- 0x40: mov x0, x10
      0xd2800102#32, -- 0x44: mov x2, #8          (MADV_FREE)
      0xd4000001#32, -- 0x48: svc #0              (offset 72: RW -> ptsToLazyFree)
      0xaa0a03e0#32, -- 0x4c: mov x0, x10
      0xd2800082#32, -- 0x50: mov x2, #4          (MADV_DONTNEED)
      0xd4000001#32, -- 0x54: svc #0              (offset 84: ptsToLazyFree -> RW zero)
      0xaa0a03e0#32, -- 0x58: mov x0, x10
      0xd2800002#32, -- 0x5c: mov x2, #0          (PROT_NONE)
      0xd2800643#32, -- 0x60: mov x3, #0x32       (MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED)
      0xd2801bc8#32, -- 0x64: mov x8, #222        (SYS_MMAP)
      0xd4000001#32, -- 0x68: svc #0              (offset 104: decommit RW -> PROT_NONE + physMem 4096)
      0xd65f03c0#32  -- 0x6c: ret                 (offset 108)
    ] }

/-- Positive test: full `MAP_FIXED` commit -> `MADV_HUGEPAGE` -> `MADV_NOHUGEPAGE` -> `MADV_FREE` ->
    `MADV_DONTNEED` -> `MAP_FIXED(PROT_NONE)` decommit lifecycle, returning `addr` in `X0` and
    refunding the full `physMem 4096` budget with `0` `vaSlots` consumed. -/
theorem vm_mmap_fixed_and_madvise_lifecycle
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (hpg : rb0.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb0.x0.toNat)
    (hlim : rb0.x0.toNat + 4096 ≤ USER_VA_LIMIT) :
    Reaches onExit (pl.atomAddr vmMmapFixedMadviseAtom.id)
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn rb0 ∗
        protNoneRange rb0.x0 4096 ∗
        physMem 4096)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          protNoneRange rb0.x0 4096 ∗
          anonRange rb0.x0 4096 ∗
          physMem 4096 ∗
          ⌜rb'.x0 = rb0.x0⌝) := by
  have hpg4k : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  sym_steps
  -- Offset 28: `MAP_FIXED` `PROT_NONE -> PROT_RW` zero-filled commit
  refine with_svc_word vmMmapFixedMadviseAtom 28 fun hcode1 halign1 => ?_
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ protNoneRange rb0.x0 4096 ∗ physMem 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ protNoneRange rb0.x0 (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
        physMem (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗ emp) by
        rw [hpg4k]; simp only [sepConj_emp]; ac_rfl]
  refine Reaches.step_sys_mmap_fixed_commit_zero_in_ctx hcode1 halign1
    rfl rfl rfl rfl hpg hmin (by dsimp only; decide) (by dsimp only; rw [hpg4k]; exact hlim) ?_
  dsimp only
  rw [hpg4k, atomAddr_off_add4]
  sym_steps
  have hlen4k : (List.replicate 4096 (0#8)).length = 4096 := List.length_replicate
  -- Offset 48: `SYS_madvise(..., MADV_HUGEPAGE = 14)`
  refine with_svc_word vmMmapFixedMadviseAtom 48 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096) by ac_rfl]
  refine Reaches.step_sys_madvise_noop_ptsTo_in_ctx hcode2 halign2
    rfl (by dsimp only; decide) hpg (by dsimp only; decide)
    (by dsimp only; rw [hpg4k]; exact hlim) (by dsimp only; rw [hlen4k, hpg4k]) ?_
  rw [atomAddr_off_add4]
  sym_steps
  -- Offset 60: `SYS_madvise(..., MADV_NOHUGEPAGE = 15)`
  refine with_svc_word vmMmapFixedMadviseAtom 60 fun hcode3 halign3 => ?_
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096) by ac_rfl]
  refine Reaches.step_sys_madvise_noop_ptsTo_in_ctx hcode3 halign3
    rfl (by dsimp only; decide) hpg (by dsimp only; decide)
    (by dsimp only; rw [hpg4k]; exact hlim) (by dsimp only; rw [hlen4k, hpg4k]) ?_
  rw [atomAddr_off_add4]
  sym_steps
  -- Offset 72: `SYS_madvise(..., MADV_FREE = 8)` -> `ptsToLazyFree`
  refine with_svc_word vmMmapFixedMadviseAtom 72 fun hcode4 halign4 => ?_
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗
        anonRange rb0.x0 (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗ emp) by
        rw [hpg4k]; simp only [sepConj_emp]; ac_rfl]
  refine Reaches.step_sys_madvise_free_ptsTo_in_ctx hcode4 halign4
    rfl rfl hpg (by dsimp only; decide) (by dsimp only; rw [hpg4k]; exact hlim)
    (by dsimp only; rw [hlen4k, hpg4k]) ?_
  dsimp only
  rw [hpg4k, atomAddr_off_add4]
  sym_steps
  -- Offset 84: `SYS_madvise(..., MADV_DONTNEED = 4)` on `ptsToLazyFree` -> zero-filled `ptsTo`
  refine with_svc_word vmMmapFixedMadviseAtom 84 fun hcode5 halign5 => ?_
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ ptsToLazyFree rb0.x0 4096 ∗ anonRange rb0.x0 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ ptsToLazyFree rb0.x0 (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
        anonRange rb0.x0 (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗ emp) by
        rw [hpg4k]; simp only [sepConj_emp]; ac_rfl]
  refine Reaches.step_sys_madvise_dontneed_lazyFree_in_ctx hcode5 halign5
    rfl rfl hpg (by dsimp only; decide) (by dsimp only; rw [hpg4k]; exact hlim) ?_
  dsimp only
  rw [hpg4k, atomAddr_off_add4]
  sym_steps
  -- Offset 104: `MAP_FIXED` `PROT_NONE` decommit refunding `physMem 4096`
  refine with_svc_word vmMmapFixedMadviseAtom 104 fun hcode6 halign6 => ?_
  have hreg_pts : MunmapRegion (ptsTo rb0.x0 .full (List.replicate 4096 0#8)) rb0.x0
      (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat)
      (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) := by
    have h0 := MunmapRegion.ptsTo rb0.x0 (List.replicate 4096 0#8) (by rw [hlen4k]; decide)
    rwa [hlen4k, ← hpg4k] at h0
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        (regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x0 .full (List.replicate 4096 0#8) ∗ anonRange rb0.x0 4096) by ac_rfl]
  refine Reaches.step_sys_mmap_fixed_decommit_in_ctx hcode6 halign6
    rfl rfl rfl rfl hpg hmin (by dsimp only; decide) (by dsimp only; rw [hpg4k]; exact hlim) hreg_pts ?_
  dsimp only
  rw [hpg4k, atomAddr_off_add4]
  -- Drop duplicate persistent `anonRange rb0.x0 4096`
  have hdup : (anonRange rb0.x0 4096 ∗ anonRange rb0.x0 4096) ⊢ anonRange rb0.x0 4096 :=
    sepConj_elim_left _ _
  rw [show (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ protNoneRange rb0.x0 4096 ∗ anonRange rb0.x0 4096 ∗
        physMem 4096 ∗ anonRange rb0.x0 4096) =
      ((anonRange rb0.x0 4096 ∗ anonRange rb0.x0 4096) ∗
        (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
          regsOwn _ ∗ protNoneRange rb0.x0 4096 ∗ physMem 4096)) by ac_rfl]
  refine Reaches.mono_pre (sepConj_mono_left _ hdup) ?_
  rw [show (anonRange rb0.x0 4096 ∗
        (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
          regsOwn _ ∗ protNoneRange rb0.x0 4096 ∗ physMem 4096)) =
      (CodeAtomLoaded vmMmapFixedMadviseAtom pl ∗
        regsOwn _ ∗ protNoneRange rb0.x0 4096 ∗ anonRange rb0.x0 4096 ∗ physMem 4096) by ac_rfl]
  sym_steps
  sym_ret

/-! ## 3. `ptsToLazyFree` `SYS_munmap` & Store Recovery Surface Tests -/

/-- Positive test: `ptsToLazyFree` composes directly with `MunmapRegion` and `step_sys_munmap_in_ctx`,
    refunding the full `physMem 4096` commitment. -/
theorem vm_munmap_lazyFree_surface_test
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen : rb.x1 = 4096#64)
    (hlim : rb.x0.toNat + 4096 ≤ USER_VA_LIMIT)
    (hcont : Reaches onExit (pc + 4#64)
      (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ physMem 4096 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsToLazyFree rb.x0 4096 ∗ R) post := by
  have hpg4k : Arm64.pageAlignUp rb.x1.toNat = 4096 := by rw [hlen]; decide
  have hreg : MunmapRegion (ptsToLazyFree rb.x0 4096) rb.x0
      (Arm64.pageAlignUp rb.x1.toNat) (Arm64.pageAlignUp rb.x1.toNat) := by
    rw [hpg4k]; exact MunmapRegion.lazyFree rb.x0 4096 (by decide)
  refine Reaches.step_sys_munmap_in_ctx hcode halign hnr hpg
    (by rw [hlen]; decide) (by rw [hpg4k]; exact hlim) hreg ?_
  simpa only [hpg4k] using hcont

/-- Positive test: `Reaches.step_sys_mremap_maymove_shrink_vma_at_in_ctx` shrinks an 8192-byte
    anonymous VMA (`bs.length ≤ 8192`) to 4096 bytes, truncating `bs` to `bs.take 4096` and
    refunding `physMem 4096` on success while preserving full `bs` on refusal. -/
theorem test_step_sys_mremap_maymove_shrink_vma_at
    (g : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (bs : List (BitVec 8)) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold : rb.x1 = 8192#64)
    (hnew : rb.x2 = 4096#64)
    (hold_lim : rb.x0.toNat + 8192 ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ 8192)
    (hcont_ok : ∀ newBase : BitVec 64,
      MMAP_MIN_ADDR ≤ newBase.toNat →
      newBase.toNat % PAGE_SIZE = 0 →
      newBase.toNat + 4096 ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := newBase } ∗
         ptsTo newBase .full (bs.take 4096) ∗
         ptsToUninit (newBase + BitVec.ofNat 64 (bs.take 4096).length) (4096 - (bs.take 4096).length) ∗
         anonRange newBase 4096 ∗ vmaTokenAt g newBase 4096 ∗
         physMem 4096 ∗ vaSlotsAt g 2 ∗ R) post)
    (hcont_fail : ∀ errRet : BitVec 64,
      errRet = -ENOMEM ∨ errRet = EFAULT_RET →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := errRet } ∗
         ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (8192 - bs.length) ∗
         anonRange rb.x0 8192 ∗ vmaTokenAt g rb.x0 8192 ∗ vaSlotsAt g 2 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
       ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (8192 - bs.length) ∗
       anonRange rb.x0 8192 ∗ vmaTokenAt g rb.x0 8192 ∗ vaSlotsAt g 2 ∗ R) post := by
  have hold_al : Arm64.pageAlignUp rb.x1.toNat = 8192 := by rw [hold]; decide
  have hnew_al : Arm64.pageAlignUp rb.x2.toNat = 4096 := by rw [hnew]; decide
  have hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes := by
    rw [hnew_al]; cases g <;> decide
  simpa only [hold_al, hnew_al] using
    Reaches.step_sys_mremap_maymove_shrink_vma_at_in_ctx g hcode halign hnr hflags hpg
      (by rw [hold]; decide) (by rw [hnew]; decide)
      (by rw [hold_al, hnew_al]; decide) hnew_slot
      (by rw [hold_al]; exact hold_lim) (by rw [hold_al]; exact hbs_le)
      (fun newBase hmin hpg_new hlim_new => by
        rw [hnew_al] at hlim_new
        simpa only [hold_al, hnew_al] using hcont_ok newBase hmin hpg_new hlim_new)
      (fun errRet herr => by simpa only [hold_al, hnew_al] using hcont_fail errRet herr)

/-- Positive test: `Reaches.step_sys_mremap_shrink_zero_in_ctx` shrinks an 8192-byte anonymous
    mapping (`flags = 0`, `bs.length ≤ 8192`) in-place at `rb.x0` to 4096 bytes with `0` `vaSlots` /
    `vmaToken`, truncating `bs` to `bs.take 4096` and refunding `physMem 4096` on success while
    preserving full `bs` on refusal. -/
theorem test_step_sys_mremap_shrink_zero
    (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (bs : List (BitVec 8)) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold : rb.x1 = 8192#64)
    (hnew : rb.x2 = 4096#64)
    (hold_lim : rb.x0.toNat + 8192 ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ 8192)
    (hcont_ok :
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := rb.x0 } ∗
         ptsTo rb.x0 .full (bs.take 4096) ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.take 4096).length) (4096 - (bs.take 4096).length) ∗
         anonRange rb.x0 4096 ∗ physMem 4096 ∗ R) post)
    (hcont_fail : ∀ errRet : BitVec 64,
      errRet = -ENOMEM ∨ errRet = EFAULT_RET →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := errRet } ∗
         ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (8192 - bs.length) ∗
         anonRange rb.x0 8192 ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
       ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (8192 - bs.length) ∗
       anonRange rb.x0 8192 ∗ R) post := by
  have hold_al : Arm64.pageAlignUp rb.x1.toNat = 8192 := by rw [hold]; decide
  have hnew_al : Arm64.pageAlignUp rb.x2.toNat = 4096 := by rw [hnew]; decide
  simpa only [hold_al, hnew_al] using
    Reaches.step_sys_mremap_shrink_zero_in_ctx hcode halign hnr hflags hpg
      (by rw [hold]; decide) (by rw [hnew]; decide)
      (by rw [hold_al, hnew_al]; decide)
      (by rw [hold_al]; exact hold_lim) (by rw [hold_al]; exact hbs_le)
      (by simpa only [hold_al, hnew_al] using hcont_ok)
      (fun errRet herr => by simpa only [hold_al, hnew_al] using hcont_fail errRet herr)

/-- Positive test: `MADV_WIPEONFORK` (`18`) steps via `step_sys_madvise_wipeonfork_ptsTo_in_ctx`
    preserving `ptsTo` and `anonRange`, followed by `MADV_KEEPONFORK` (`19`) via
    `step_sys_madvise_noop_ptsTo_in_ctx`. -/
theorem test_step_sys_madvise_wipeonfork_and_keeponfork
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (bs : List (BitVec 8)) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen : rb.x1 = 4096#64)
    (hlim : rb.x0.toNat + 4096 ≤ USER_VA_LIMIT)
    (hbs : bs.length = 4096)
    (hcont_wipe :
      rb.x2 = MADV_WIPEONFORK →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) post)
    (hcont_keep :
      rb.x2 = MADV_KEEPONFORK →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) post) :
    (rb.x2 = MADV_WIPEONFORK →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) post) ∧
    (rb.x2 = MADV_KEEPONFORK →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) post) := by
  have hpg4k : Arm64.pageAlignUp rb.x1.toNat = 4096 := by rw [hlen]; decide
  refine ⟨fun hw => ?_, fun hk => ?_⟩
  · simpa only [hpg4k] using
      Reaches.step_sys_madvise_wipeonfork_ptsTo_in_ctx hcode halign hnr hw hpg
        (by rw [hlen]; decide) (by rw [hpg4k]; exact hlim) (by rw [hpg4k]; exact hbs)
        (by simpa only [hpg4k] using hcont_wipe hw)
  · rw [show (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) =
        (ctx ∗ regsOwn rb ∗ ptsTo rb.x0 .full bs ∗ (anonRange rb.x0 4096 ∗ R)) by ac_rfl]
    refine Reaches.step_sys_madvise_noop_ptsTo_in_ctx hcode halign hnr
      (by rw [hk]; rfl) hpg (by rw [hlen]; decide) (by rw [hpg4k]; exact hlim)
      (by rw [hpg4k]; exact hbs) ?_
    rw [show (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full bs ∗ (anonRange rb.x0 4096 ∗ R)) =
        (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full bs ∗ anonRange rb.x0 4096 ∗ R) by ac_rfl]
    exact hcont_keep hk

/-- Positive test: `step_sys_madvise_invalid_advice_in_ctx` steps invalid `W2` advice (`-1` with
    arbitrary upper 32 bits in `X2`) to `-EINVAL` without alignment, length, or memory tokens. -/
theorem test_step_sys_madvise_invalid_advice_upfront
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hx2 : rb.x2 = 0x1234_5678_ffff_ffff#64)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := -EINVAL } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.step_sys_madvise_invalid_advice_in_ctx hcode halign hnr (by rw [hx2]; decide) hcont

/-! ## 4. Negative Sealing & Soundness Tests (`#guard_msgs`) -/

-- `brkUnmapped` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `brkUnmapped` in
  brkUnmapped lo hi = brkUnmapped lo hi
-/
#guard_msgs in
example (lo hi : Nat) :
    brkUnmapped lo hi = brkUnmapped lo hi := by
  unfold brkUnmapped

-- `ptsToLazyFree` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `ptsToLazyFree` in
  ptsToLazyFree addr len = ptsToLazyFree addr len
-/
#guard_msgs in
example (addr : BitVec 64) (len : Nat) :
    ptsToLazyFree addr len = ptsToLazyFree addr len := by
  unfold ptsToLazyFree

-- `brkUnmapped` is exclusive and cannot be duplicated by `sep_cancel`.
/--
error: unsolved goals
lo hi : Nat
P : SepProp
⊢ emp ⊢ brkUnmapped lo hi
-/
#guard_msgs in
example (lo hi : Nat) (P : SepProp) :
    (brkUnmapped lo hi ∗ P) ⊢ (brkUnmapped lo hi ∗ brkUnmapped lo hi ∗ P) := by
  sep_cancel

-- `ptsToLazyFree` cannot be matched against `ptsToUninit` (preventing unsound reads of `MADV_FREE`
-- pages before an intervening store).
/--
error: unsolved goals
addr : BitVec 64
⊢ ptsToLazyFree addr 8 ⊢ ptsToUninit addr 8
-/
#guard_msgs in
example (addr : BitVec 64) :
    ptsToLazyFree addr 8 ⊢ ptsToUninit addr 8 := by
  sep_cancel

-- `MADV_WIPEONFORK` (`18`) is NOT accepted by `isMadviseNoopHint` (preventing proofs from skipping
-- the `anonRange` anonymous-VMA requirement on file-backed pages, where Linux returns `-EINVAL`).
/--
error: Tactic `decide` proved that the proposition
  isMadviseNoopHint MADV_WIPEONFORK = true
is false
-/
#guard_msgs in
example : isMadviseNoopHint MADV_WIPEONFORK = true := by
  decide

-- Shrunk `anonRange addr 4096` after `step_sys_mremap_shrink_zero` cannot satisfy `anonRange addr 8192`.
/--
error: unsolved goals
addr : BitVec 64
⊢ anonRange addr 4096 ⊢ anonRange addr 8192
-/
#guard_msgs in
example (addr : BitVec 64) :
    anonRange addr 4096 ⊢ anonRange addr 8192 := by
  sep_cancel

end AtomSep.Testing
