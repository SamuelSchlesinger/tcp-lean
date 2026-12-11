/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# `MADV_FREE`, `MADV_WIPEONFORK`, `MADV_KEEPONFORK`, & Invalid-Advice `madvise` Regression Tests

Symbolic theorems and `#guard_msgs` / `decide +kernel` conformance checks for Linux `7.3`
`execMadvise` (`Arm64/Trusted/Syscalls/Mm/Madvise.lean`, `mm/madvise.c`):
1. Upfront `madvise_behavior_valid` validation (`-EINVAL` before alignment, `len == 0`, or VMA checks,
   over sign-extended 32-bit `W2`),
2. `MADV_FREE` (`8`) lazy-reclaim marking (`isLazyFree = true`, `canRead = false`) and `MADV_DONTNEED`
   (`4`) synchronous zeroing on anonymous VMAs,
3. `MADV_WIPEONFORK` (`18`, `0` on anonymous VMAs, `-EINVAL` on non-anonymous / mixed file-backed VMAs)
   and `MADV_KEEPONFORK` (`19`, `0` on both anonymous and file-backed VMAs), and
4. `ElfImage.loadState` `nonAnonLen` provenance (`isAnon = false` on file-backed `.data` prefix vs
   `isAnon = true` on `.bss` tail, stack, `brk`, and `mmap`).
-/

public section

set_option autoImplicit false

namespace Testing.MadvFree

open Arm64

/-- Upfront `!madvise_behavior_valid` check: any `advice` whose sign-extended 32-bit `W2` value lies
    outside `0..4`, `8..25`, `100..103` returns `-EINVAL` immediately without checking alignment,
    `len`, or mapping permissions. -/
theorem execMadvise_invalid_behavior_einval (s : State)
    (hinv :
      let adv := (s.readReg32 .x2).signExtend 64
      (BitVec.ult adv 5#64 ||
       (!BitVec.ult adv 8#64 && BitVec.ult adv 26#64) ||
       (!BitVec.ult adv 100#64 && BitVec.ult adv 104#64)) = false) :
    execMadvise s = (s.writeReg64 .x0 (-EINVAL)).advancePC := by
  unfold execMadvise
  dsimp only at hinv ⊢
  rw [hinv]
  rfl

/-- `MADV_WIPEONFORK` (`18`) returns `0` on mapped, non-frozen anonymous memory and `-EINVAL` when
    any byte in `[addr, addr + pageAlignUp len)` is non-anonymous (`allAnon = false`), while
    `MADV_KEEPONFORK` (`19`) returns `0` on any mapped, non-frozen range regardless of `isAnon`. -/
theorem execMadvise_wipeonfork_and_keeponfork (s : State)
    (hal : (s.readReg64 .x0).toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < (s.readReg64 .x1).toNat)
    (hfit : (s.readReg64 .x0).toNat + pageAlignUp (s.readReg64 .x1).toNat ≤ 2 ^ 48)
    (hfrz : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true)
    (hmap : s.mem.allPerm (·.mapped) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true) :
    let size := pageAlignUp (s.readReg64 .x1).toNat
    (s.readReg64 .x2 = MADV_WIPEONFORK →
      s.mem.allAnon (s.readReg64 .x0) size = true →
      execMadvise s = (s.writeReg64 .x0 0#64).advancePC) ∧
    (s.readReg64 .x2 = MADV_WIPEONFORK →
      s.mem.allAnon (s.readReg64 .x0) size = false →
      execMadvise s = (s.writeReg64 .x0 (-EINVAL)).advancePC) ∧
    (s.readReg64 .x2 = MADV_KEEPONFORK →
      execMadvise s = (s.writeReg64 .x0 0#64).advancePC) := by
  intro size
  have h1 : (s.readReg64 .x0).toNat < 2 ^ 55 := by omega
  have hunt : untaggedAddr (s.readReg64 .x0) = s.readReg64 .x0 := by
    have hlt56 : (s.readReg64 .x0).toNat < 2 ^ 56 := by omega
    have hbit55 : (s.readReg64 .x0).getLsbD 55 = false := by
      rw [BitVec.getLsbD_eq_getElem (by decide)]
      simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow h1]
    unfold untaggedAddr
    simp only [hbit55, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (s.readReg64 .x0).toNat &&& (2 ^ 56 - 1) = (s.readReg64 .x0).toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]
  have hle_pg : (s.readReg64 .x1).toNat ≤ size := by
    dsimp only [size, pageAlignUp, PAGE_SIZE]; omega
  have hps : PAGE_SIZE = 4096 := rfl
  have hlen_bound : (s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE := by omega
  have hsum_lt64 : (s.readReg64 .x0).toNat + size < 2 ^ 64 := by omega
  have heinval_f :
      ((s.readReg64 .x0).toNat % PAGE_SIZE != 0 ||
        !decide ((s.readReg64 .x1).toNat ≤ 2 ^ 64 - PAGE_SIZE) ||
        !decide ((s.readReg64 .x0).toNat + size < 2 ^ 64)) = false := by
    rw [decide_eq_true hlen_bound, decide_eq_true hsum_lt64]
    simp [hal]
  have hlen_beq : ((s.readReg64 .x1).toNat == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hlim48_f : (!decide ((s.readReg64 .x0).toNat + size ≤ 2 ^ 48)) = false := by
    rw [decide_eq_true hfit]; rfl
  refine ⟨fun hw han => ?_, fun hw hna => ?_, fun hk => ?_⟩
  · unfold execMadvise
    have hr32 : (s.readReg32 .x2).signExtend 64 = MADV_WIPEONFORK := by
      change ((s.readReg64 .x2).truncate 32).signExtend 64 = _; rw [hw]; decide
    dsimp only [size] at heinval_f hlim48_f han ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_WIPEONFORK 5#64 ||
      (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
      (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
    have hm : (MADV_WIPEONFORK != MADV_DONTNEED && MADV_WIPEONFORK != MADV_FREE &&
      MADV_WIPEONFORK != MADV_WIPEONFORK &&
      !(MADV_WIPEONFORK == MADV_NORMAL || MADV_WIPEONFORK == MADV_RANDOM ||
        MADV_WIPEONFORK == MADV_SEQUENTIAL || MADV_WIPEONFORK == MADV_WILLNEED ||
        MADV_WIPEONFORK == MADV_HUGEPAGE || MADV_WIPEONFORK == MADV_NOHUGEPAGE ||
        MADV_WIPEONFORK == MADV_DONTDUMP || MADV_WIPEONFORK == MADV_DODUMP ||
        MADV_WIPEONFORK == MADV_KEEPONFORK)) = false := by decide
    have hdn : (MADV_WIPEONFORK == MADV_DONTNEED) = false := by decide
    have hfr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
    simp only [hv, hm, heinval_f, hlen_beq, hlim48_f, hfrz, hmap, han, hdn, hfr, hwf,
      Bool.not_true, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  · unfold execMadvise
    have hr32 : (s.readReg32 .x2).signExtend 64 = MADV_WIPEONFORK := by
      change ((s.readReg64 .x2).truncate 32).signExtend 64 = _; rw [hw]; decide
    dsimp only [size] at heinval_f hlim48_f hna ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_WIPEONFORK 5#64 ||
      (!BitVec.ult MADV_WIPEONFORK 8#64 && BitVec.ult MADV_WIPEONFORK 26#64) ||
      (!BitVec.ult MADV_WIPEONFORK 100#64 && BitVec.ult MADV_WIPEONFORK 104#64)) = true := by decide
    have hm : (MADV_WIPEONFORK != MADV_DONTNEED && MADV_WIPEONFORK != MADV_FREE &&
      MADV_WIPEONFORK != MADV_WIPEONFORK &&
      !(MADV_WIPEONFORK == MADV_NORMAL || MADV_WIPEONFORK == MADV_RANDOM ||
        MADV_WIPEONFORK == MADV_SEQUENTIAL || MADV_WIPEONFORK == MADV_WILLNEED ||
        MADV_WIPEONFORK == MADV_HUGEPAGE || MADV_WIPEONFORK == MADV_NOHUGEPAGE ||
        MADV_WIPEONFORK == MADV_DONTDUMP || MADV_WIPEONFORK == MADV_DODUMP ||
        MADV_WIPEONFORK == MADV_KEEPONFORK)) = false := by decide
    have hdn : (MADV_WIPEONFORK == MADV_DONTNEED) = false := by decide
    have hfr : (MADV_WIPEONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_WIPEONFORK == MADV_WIPEONFORK) = true := by decide
    simp only [hv, hm, heinval_f, hlen_beq, hlim48_f, hfrz, hmap, hna, hdn, hfr, hwf,
      Bool.not_true, Bool.not_false, Bool.and_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte]
  · unfold execMadvise
    have hr32 : (s.readReg32 .x2).signExtend 64 = MADV_KEEPONFORK := by
      change ((s.readReg64 .x2).truncate 32).signExtend 64 = _; rw [hk]; decide
    dsimp only [size] at heinval_f hlim48_f ⊢
    rw [hunt, hr32]
    have hv : (BitVec.ult MADV_KEEPONFORK 5#64 ||
      (!BitVec.ult MADV_KEEPONFORK 8#64 && BitVec.ult MADV_KEEPONFORK 26#64) ||
      (!BitVec.ult MADV_KEEPONFORK 100#64 && BitVec.ult MADV_KEEPONFORK 104#64)) = true := by decide
    have hm : (MADV_KEEPONFORK != MADV_DONTNEED && MADV_KEEPONFORK != MADV_FREE &&
      MADV_KEEPONFORK != MADV_WIPEONFORK &&
      !(MADV_KEEPONFORK == MADV_NORMAL || MADV_KEEPONFORK == MADV_RANDOM ||
        MADV_KEEPONFORK == MADV_SEQUENTIAL || MADV_KEEPONFORK == MADV_WILLNEED ||
        MADV_KEEPONFORK == MADV_HUGEPAGE || MADV_KEEPONFORK == MADV_NOHUGEPAGE ||
        MADV_KEEPONFORK == MADV_DONTDUMP || MADV_KEEPONFORK == MADV_DODUMP ||
        MADV_KEEPONFORK == MADV_KEEPONFORK)) = false := by decide
    have hdn : (MADV_KEEPONFORK == MADV_DONTNEED) = false := by decide
    have hfr : (MADV_KEEPONFORK == MADV_FREE) = false := by decide
    have hwf : (MADV_KEEPONFORK == MADV_WIPEONFORK) = false := by decide
    simp only [hv, hm, heinval_f, hlen_beq, hlim48_f, hfrz, hmap, hdn, hfr, hwf,
      Bool.not_true, Bool.or_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Executable check of `execMadvise`, `execBrk`, and `execMmapAt` across file-backed `.data`
    (`nonAnonLen = 4096`), `.bss` tail, stack, `brk`, and anonymous `mmap` pages, including upfront
    invalid-advice `-EINVAL` ordering, `MADV_FREE`, `MADV_DONTNEED`, `MADV_WIPEONFORK`, and
    `MADV_KEEPONFORK`. -/
def checkMadvAnonVsFileBacked : Bool :=
  let dataSeg : Snapshot.Region :=
    { start := 0x20000#64
      perm := Perm.rw
      bytes := 0x42#8 :: List.replicate 4095 0#8 ++ (0x55#8 :: List.replicate 4095 0#8)
      nonAnonLen := 4096 }
  let textSeg : Snapshot.Region :=
    { start := 0x10000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
  let img : Process.ElfImage :=
    { entry := 0x10000#64
      phdrVaddr := 0x10040#64
      phent := 56
      phnum := 2
      segments := [textSeg, dataSeg]
      brkStart := 0x22000#64 }
  let inputs : Process.ProcessInputs :=
    { argv := [[0x74#8]]
      init := { stackTop := 0x400000#64, stackSize := 4 * 4096, physMemAvail := 2 ^ 30 } }
  match img.loadState inputs with
  | .error _ => false
  | .ok sInit =>
    let callMadv (s : State) (addr len adv : BitVec 64) : State :=
      execMadvise (((s.writeReg64 .x0 addr).writeReg64 .x1 len).writeReg64 .x2 adv)
    let dataVa  := 0x20000#64
    let bssVa   := 0x21000#64
    let stackVa := 0x3ff000#64
    let brkVa   := 0x22000#64
    let sDataFree  := callMadv sInit dataVa 4096#64 MADV_FREE
    let sDataDont  := callMadv sInit dataVa 4096#64 MADV_DONTNEED
    let sDataNorm  := callMadv sInit dataVa 4096#64 MADV_NORMAL
    let sDataWipe  := callMadv sInit dataVa 4096#64 MADV_WIPEONFORK
    let sMixedWipe := callMadv sInit dataVa 8192#64 MADV_WIPEONFORK
    let sDataKeep  := callMadv sInit dataVa 4096#64 MADV_KEEPONFORK
    let sBssFree   := callMadv sInit bssVa 4096#64 MADV_FREE
    let sBssDont   := callMadv sBssFree bssVa 4096#64 MADV_DONTNEED
    let sBssWipe   := callMadv sInit bssVa 4096#64 MADV_WIPEONFORK
    let sStkWipe   := callMadv sInit stackVa 4096#64 MADV_WIPEONFORK
    let sBrk       := execBrk (sInit.writeReg64 .x0 0x23000#64)
    let sBrkWipe   := callMadv sBrk brkVa 4096#64 MADV_WIPEONFORK
    let sMm        := execMmapAt sInit 0x600000000000#64 4096 MMAP_PROT_RW
    let mmVa       := sMm.readReg64 .x0
    let sMmSeed    := { sMm with mem := sMm.mem.write8 mmVa 0x77#8 }
    let sMmBad1         := callMadv sMmSeed mmVa 4096#64 (-1#64)
    let sMmBadUnaligned := callMadv sMmSeed (mmVa + 1#64) 4096#64 (-1#64)
    let sMmBadLen0      := callMadv sMmSeed mmVa 0#64 (-1#64)
    let sMmBadUnmap     := callMadv sMmSeed 0x90000#64 4096#64 (-1#64)
    let sMmBadFrozen    := callMadv sMmSeed 0x10000#64 4096#64 (-1#64)
    let sMmWipe         := callMadv sMmSeed mmVa 4096#64 MADV_WIPEONFORK
    let sMmKeep         := callMadv sMmWipe mmVa 4096#64 MADV_KEEPONFORK
    sInit.mem.isAnon dataVa == false &&
    sDataFree.status == .Exception "madvise on non-anonymous memory" &&
    sDataDont.status == .Exception "madvise on non-anonymous memory" &&
    sDataNorm.status == .Running && sDataNorm.readReg64 .x0 == 0#64 &&
    sDataWipe.status == .Running && sDataWipe.readReg64 .x0 == -22#64 &&
    sMixedWipe.status == .Running && sMixedWipe.readReg64 .x0 == -22#64 &&
    sDataKeep.status == .Running && sDataKeep.readReg64 .x0 == 0#64 &&
    sDataKeep.mem.read8 dataVa == 0x42#8 &&
    sInit.mem.isAnon bssVa == true &&
    sBssFree.status == .Running && sBssFree.mem.isLazyFree bssVa == true &&
    sBssDont.status == .Running && sBssDont.mem.isLazyFree bssVa == false &&
    sBssWipe.status == .Running && sBssWipe.readReg64 .x0 == 0#64 &&
    sStkWipe.status == .Running && sStkWipe.readReg64 .x0 == 0#64 &&
    sBrkWipe.status == .Running && sBrkWipe.readReg64 .x0 == 0#64 &&
    sMmBad1.status == .Running && sMmBad1.readReg64 .x0 == -22#64 &&
    sMmBadUnaligned.status == .Running && sMmBadUnaligned.readReg64 .x0 == -22#64 &&
    sMmBadLen0.status == .Running && sMmBadLen0.readReg64 .x0 == -22#64 &&
    sMmBadUnmap.status == .Running && sMmBadUnmap.readReg64 .x0 == -22#64 &&
    sMmBadFrozen.status == .Running && sMmBadFrozen.readReg64 .x0 == -22#64 &&
    sMmWipe.status == .Running && sMmWipe.readReg64 .x0 == 0#64 &&
    sMmWipe.mem.read8 mmVa == 0x77#8 &&
    sMmKeep.status == .Running && sMmKeep.readReg64 .x0 == 0#64 &&
    sMmKeep.mem.read8 mmVa == 0x77#8

/-- info: true -/
#guard_msgs in
#eval checkMadvAnonVsFileBacked

end Testing.MadvFree
