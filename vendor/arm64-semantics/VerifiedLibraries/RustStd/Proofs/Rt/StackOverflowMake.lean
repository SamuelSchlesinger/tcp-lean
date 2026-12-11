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
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaltstack
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Getauxval
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mmap
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Mprotect

/-!
# Rust `std::sys::pal::unix::stack_overflow::imp::make_handler` Proofs (`StackOverflowMake`)

Verifies `make_handler` (`main_thread = true`) in `VerifiedLibraries.RustStd`:
allocates an alternate signal stack via `sigaltstack` query, `getauxval(AT_MINSIGSTKSZ = 51)`,
`mmap`, `mprotect` guard page, and `sigaltstack` install, returning `base + 4096#64`.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-- Base address of the merged `std::sys::pal::unix` `.bss` globals atom (`124` B, `8`-byte aligned). -/
abbrev unixGlobalsAddr (pl : LinkPlacement) : BitVec 64 :=
  pl.atomAddr rNvNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix19ON_BROKEN_PIPE_USED_0AtomId

/-- Usable alternate-signal-stack size `max(getauxval(51), 0x3000)` computed by `make_handler`
    and `drop_handler`. -/
def altStackDataSize (auxPairs : List (BitVec 64 × BitVec 64)) : BitVec 64 :=
  let v := lookupAuxvFirst auxPairs 51#64
  if 0x3000#64 < v then v else 0x3000#64

/-- Total `mmap`/`munmap` page-aligned byte length `pageAlignUp (altStackDataSize + 4096)`. -/
abbrev altStackTotalPgLen (auxPairs : List (BitVec 64 × BitVec 64)) : Nat :=
  Arm64.pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat

/-- Granularity-indexed upper bound on `AT_MINSIGSTKSZ` (`lookupAuxvFirst auxPairs 51#64`)
    ensuring `altStackTotalPgLen auxPairs ≤ vg.slotBytes`. -/
def altStackAuxBound : VaGranularity → Nat
  | .gib64  => 2 ^ 35
  | .gib2   => 2 ^ 30
  | .gib1   => 2 ^ 29
  | .mib512 => 2 ^ 28
  | .mib256 => 2 ^ 27
  | .mib64  => 2 ^ 25

/-- Contract for `make_handler(main_thread = true)` (`stackNeed := 208` = `144` local + `64` `mmap`). -/
def makeHandlerMainSpecAt (vg : VaGranularity) (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlotsAt vg 2
  post := fun _ rb' =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = base + 4096#64 ∧
        rb'.x0 ≠ 0#64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
      protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      anonRange base pgLen

def makeHandlerMainSpec (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = 1#32 ∧
      (unixGlobalsAddr pl).toNat % 8 = 0 ∧
      (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
      (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35 ∧
      (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
      auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
    ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
    ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    sigAltStackOwn {} ∗
    physMem (altStackTotalPgLen auxPairs) ∗
    vaSlots 2
  post := fun _ rb' =>
    let stackSz := altStackDataSize auxPairs
    let pgLen := altStackTotalPgLen auxPairs
    ∃ₛ base : BitVec 64,
      ⌜rb'.x0 = base + 4096#64 ∧
        rb'.x0 ≠ 0#64 ∧
        MMAP_MIN_ADDR ≤ base.toNat ∧
        base.toNat % PAGE_SIZE = 0 ∧
        base.toNat + pgLen ≤ USER_VA_LIMIT⌝ ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (libcAddr + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      sigAltStackOwn { sp := base + 4096#64, size := stackSz, ssFlags := 0#32 } ∗
      protNoneRange base 4096 ∗
      ptsToUninit (base + 4096#64) (pgLen - 4096) ∗
      anonRange base pgLen

theorem makeHandlerMainSpecAt_gib64 (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64)) :
    makeHandlerMainSpecAt .gib64 pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs =
      makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs := by
  unfold makeHandlerMainSpecAt makeHandlerMainSpec
  simp only [altStackAuxBound, vaSlotsAt_gib64]

#derive_abi_frames makeHandlerMainSpecAt

#derive_abi_frames makeHandlerMainSpec

theorem altStackDataSize_bounds_at {vg : VaGranularity} {auxPairs : List (BitVec 64 × BitVec 64)}
    (haux : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg) :
    0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
    (altStackDataSize auxPairs).toNat ≤ altStackAuxBound vg ∧
    (altStackDataSize auxPairs + 4096#64).toNat = (altStackDataSize auxPairs).toNat + 4096 ∧
    0 < (altStackDataSize auxPairs + 4096#64).toNat ∧
    4096 ≤ altStackTotalPgLen auxPairs ∧
    altStackTotalPgLen auxPairs ≤ vg.slotBytes := by
  have hbnd_le : altStackAuxBound vg ≤ 2 ^ 35 := by cases vg <;> decide
  have hbounds : 0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
      (altStackDataSize auxPairs).toNat ≤ altStackAuxBound vg := by
    unfold altStackDataSize
    dsimp only
    split
    · next hlt =>
      rw [BitVec.lt_def] at hlt
      have h3000 : (0x3000#64 : BitVec 64).toNat = 0x3000 := by decide
      omega
    · refine ⟨by decide, by cases vg <;> decide⟩
  obtain ⟨hlo, hhi⟩ := hbounds
  have hadd : (altStackDataSize auxPairs + 4096#64).toNat =
      (altStackDataSize auxPairs).toNat + 4096 := by
    rw [BitVec.toNat_add]
    have h4096 : (4096#64 : BitVec 64).toNat = 4096 := by decide
    rw [h4096, Nat.mod_eq_of_lt (by omega)]
  have hle_pg := AtomSep.le_pageAlignUp (altStackDataSize auxPairs + 4096#64).toNat
  have hpg_hi : altStackTotalPgLen auxPairs ≤ vg.slotBytes := by
    unfold altStackTotalPgLen
    cases vg
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 36) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 36) = 2 ^ 36 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 31) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 31) = 2 ^ 31 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 30) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 30) = 2 ^ 30 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 29) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 29) = 2 ^ 29 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 28) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 28) = 2 ^ 28 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
    · have hmono := AtomSep.pageAlignUp_mono (m := (altStackDataSize auxPairs + 4096#64).toNat)
        (n := 2 ^ 26) (by dsimp [altStackAuxBound] at hhi; omega)
      have heq : Arm64.pageAlignUp (2 ^ 26) = 2 ^ 26 := AtomSep.pageAlignUp_eq_self (by decide)
      dsimp [VaGranularity.slotBytes]; exact Nat.le_trans hmono (by rw [heq]; decide)
  exact ⟨hlo, hhi, hadd, by omega, by unfold altStackTotalPgLen; omega, hpg_hi⟩

theorem altStackDataSize_bounds {auxPairs : List (BitVec 64 × BitVec 64)}
    (haux : (lookupAuxvFirst auxPairs 51#64).toNat ≤ 2 ^ 35) :
    0x3000 ≤ (altStackDataSize auxPairs).toNat ∧
    (altStackDataSize auxPairs).toNat ≤ 2 ^ 35 ∧
    (altStackDataSize auxPairs + 4096#64).toNat = (altStackDataSize auxPairs).toNat + 4096 ∧
    0 < (altStackDataSize auxPairs + 4096#64).toNat ∧
    4096 ≤ altStackTotalPgLen auxPairs ∧
    altStackTotalPgLen auxPairs ≤ 2 ^ 36 :=
  altStackDataSize_bounds_at (vg := .gib64) haux

private theorem sp_sub144_bounds {sp : BitVec 64} (hcap : 208 ≤ sp.toNat) :
    sp - 144#64 ≠ 0#64 ∧ (sp - 144#64).toNat + 24 ≤ 2 ^ 64 := by
  have hlt := sp.isLt
  have hsub : (sp - 144#64).toNat = sp.toNat - 144 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 144 ≤ sp.toNat; omega)]
    rfl
  refine ⟨?_, by omega⟩
  intro heq
  have h0 : (sp - 144#64).toNat = 0 := by rw [heq]; rfl
  omega

private theorem mmap_base_facts {base : BitVec 64} {pgLen : Nat}
    (hmin : MMAP_MIN_ADDR ≤ base.toNat)
    (hlim : base.toNat + pgLen ≤ USER_VA_LIMIT)
    (hpg4096 : 4096 ≤ pgLen) :
    base ≠ -1#64 ∧
    base + 4096#64 ≠ 0#64 ∧
    (base + 1#64 == 0#64) = false := by
  have hmin_val : MMAP_MIN_ADDR = 65536 := rfl
  have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl
  have h4096 : (4096#64 : BitVec 64).toNat = 4096 := by decide
  have h1 : (1#64 : BitVec 64).toNat = 1 := by decide
  have hm1 : (-1#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  have hne_m1 : base ≠ -1#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    omega
  have hadd4096 : (base + 4096#64).toNat = base.toNat + 4096 := by
    rw [BitVec.toNat_add, h4096, Nat.mod_eq_of_lt (by omega)]
  have hne0 : base + 4096#64 ≠ 0#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    change (base + 4096#64).toNat = 0 at ht
    omega
  have hadd1 : (base + 1#64).toNat = base.toNat + 1 := by
    rw [BitVec.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hne_add1 : base + 1#64 ≠ 0#64 := by
    intro heq
    have ht := congrArg BitVec.toNat heq
    change (base + 1#64).toNat = 0 at ht
    omega
  exact ⟨hne_m1, hne0, beq_false_of_ne hne_add1⟩

private theorem default_sigAltStack_toBytes (sp : BitVec 64) :
    ({} : SigAltStack).toBytes sp =
      leBytes64 0#64 ++ leBytes32 2#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 0#64 := rfl

private theorem uninit24_of_zero_stores (sp1 : BitVec 64) :
    (ptsTo sp1 .full (leBytes64 0#64 ++ leBytes64 0#64) ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 0#64)) ⊢
      |==> ptsToUninit sp1 24 := by
  have h1 := ptsTo_uninit_of_full sp1 (leBytes64 0#64 ++ leBytes64 0#64)
  have h2 := ptsTo_uninit_of_full (sp1 + 16#64) (leBytes64 0#64)
  have hl1 : (leBytes64 0#64 ++ leBytes64 0#64).length = 16 := rfl
  have hl2 : (leBytes64 0#64).length = 8 := rfl
  rw [hl1] at h1
  rw [hl2] at h2
  refine Entails.trans (sepConj_mono h1 h2) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [← ptsToUninit_add (addr := sp1) (m := 16) (n := 8) (by decide)]
  exact Entails.rfl

private theorem merge_install_uss (sp1 addr sz : BitVec 64) :
    (ptsTo sp1 .full (leBytes64 addr) ∗
      ptsTo (sp1 + 8#64) .full (leBytes32 0#32) ∗
      ptsTo (sp1 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 sz)) =
      ptsTo sp1 .full
        (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) := by
  symm
  have h8 : (leBytes64 addr).length = 8 := rfl
  have h4 : (leBytes32 0#32).length = 4 := rfl
  have hp4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 := rfl
  have hs8 : (leBytes64 sz).length = 8 := rfl
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp only [List.length_append, h8, h4, hp4, hs8]; decide), h8]
  rw [ptsTo_append (by simp only [List.length_append, h4, hp4, hs8]; decide), h4]
  rw [ptsTo_append (by simp only [hp4, hs8]; decide), hp4]
  simp only [BitVec.add_assoc]
  rfl

private theorem split_default_uoss (sp1 : BitVec 64) :
    ptsTo sp1 .full
      (leBytes64 0#64 ++ leBytes32 2#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 0#64) =
    (ptsTo sp1 .full (leBytes64 0#64) ∗
      ptsTo (sp1 + 8#64) .full (leBytes32 2#32) ∗
      ptsTo (sp1 + 12#64) .full [0#8, 0#8, 0#8, 0#8] ∗
      ptsTo (sp1 + 16#64) .full (leBytes64 0#64)) := by
  have h8 : (leBytes64 0#64).length = 8 := rfl
  have h4 : (leBytes32 2#32).length = 4 := rfl
  have hp4 : ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 := rfl
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp only [List.length_append, h8, h4, hp4]; decide), h8]
  rw [ptsTo_append (by simp only [List.length_append, h4, hp4]; decide), h4]
  rw [ptsTo_append (by simp only [hp4, h8]; decide), hp4]
  simp only [BitVec.add_assoc]
  rfl

private theorem install_uss_words (addr sz : BitVec 64) :
    word64OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 0 = addr ∧
    word32OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 8 = 0#32 ∧
    word64OfBytesLE
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) 16 = sz := by
  have heq : leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz =
      leBytes64 addr ++ (leBytes32 0#32 ++ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)) := by
    simp only [List.append_assoc]
  have heq64 : leBytes32 0#32 ++ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) =
      leBytes64 0#64 ++ leBytes64 sz := rfl
  have hl8 : (leBytes64 addr).length = 8 := rfl
  have hl16 : (leBytes64 addr ++ leBytes64 0#64).length = 16 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [heq, word64OfBytesLE_append_leBytes64_zero]
  · rw [heq, ← word32OfBytesLE_drop _ 8 0,
      List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      word32OfBytesLE_append_leBytes32_zero]
  · rw [heq, heq64]
    change (word32OfBytesLE (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)) 20) ++
        (word32OfBytesLE (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)) 16) = sz
    have hd16 : (leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz)).drop 16 = leBytes64 sz := by
      have h16 : leBytes64 addr ++ (leBytes64 0#64 ++ leBytes64 sz) =
          (leBytes64 addr ++ leBytes64 0#64) ++ leBytes64 sz := by simp only [List.append_assoc]
      rw [h16, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append]
    rw [← word32OfBytesLE_drop _ 16 4, ← word32OfBytesLE_drop _ 16 0, hd16]
    exact word64OfBytesLE_leBytes64 sz

private theorem default_onSigStack_false (x : BitVec 64) :
    ({} : SigAltStack).onSigStack x = false := by
  unfold SigAltStack.onSigStack SigAltStack.autodisarm
  dsimp only
  by_cases hx : x = 0#64
  · subst hx; decide
  · have hne : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq h)
    have hule : BitVec.ule (x - 0#64) 0#64 = false := by
      rw [BitVec.sub_zero]
      change decide (x.toNat ≤ 0) = false
      simp [hne]
    rw [hule, Bool.and_false]

private theorem evalSigAltStackUpdate_install (addr sz : BitVec 64) :
    evalSigAltStackUpdate
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) =
      { sp := addr, size := sz, ssFlags := 0#32 } := by
  obtain ⟨hw0, hw8, hw16⟩ := install_uss_words addr sz
  unfold evalSigAltStackUpdate
  rw [hw0, hw8, hw16]
  rfl

private theorem validMuslSigAltStackSet_install (spCall addr sz : BitVec 64)
    (hsz : 0x3000 ≤ sz.toNat) :
    ValidMuslSigAltStackSet {} spCall
      (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz) := by
  obtain ⟨_, hw8, hw16⟩ := install_uss_words addr sz
  refine ⟨rfl, default_onSigStack_false _, Or.inr ⟨?_, ?_⟩⟩
  · rw [hw8]; decide
  · rw [hw16]; omega

abbrev makeHandlerAtom : CodeAtom :=
  rNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handlerAtom

set_option maxHeartbeats 400000 in
/-- Granularity-parameterized `CodeAtom` proof of `make_handler` (`main_thread = true`). -/
theorem make_handler_main_at_ok_of_deps (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg))
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id)
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpecAt vg pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  have hmmap16 := mmapAnonRwSpecAt_frameX16 vg
  have hmmap30 := mmapAnonRwSpecAt_frameX30 vg
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [makeHandlerMainSpecAt]
  apply Reaches.assert_pure (φ :=
    rb.x0.truncate 32 = 1#32 ∧
    (unixGlobalsAddr pl).toNat % 8 = 0 ∧
    (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
    (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
    (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
    auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx0_1, hunix_align, hunix_bnd, haux_hi, haux_keys, haux_ptr⟩
  apply Reaches.assert_pure (φ := 208 ≤ rb.sp.toNat) (by
    dsimp only [StackBelow]; sep_frame)
  intro hsp_cap
  obtain ⟨hsp1_ne, hsp1_24⟩ := sp_sub144_bounds hsp_cap
  have hsp1_le : (rb.sp - 144#64).toNat ≤ 18446744073709551592 := by omega
  obtain ⟨hsz_lo, _hsz_hi, hsz_add, hsz_pos, hpg_lo, hpg_hi⟩ := altStackDataSize_bounds_at haux_hi
  sym_stack_alloc 144
  sym_steps 8
  sym_branch htbnz_main
  · sym_steps 4
    sep_rw [uninit24_of_zero_stores (rb.sp - 144#64)]
    sym_call hsas_query
    rw [default_sigAltStack_toBytes, split_default_uoss]
    sym_steps 4
    rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 51#64) = 51#64 from rfl]
    sym_call hgetauxval
    apply Reaches.assert_pure (φ := rb_ret.x0 = lookupAuxvFirst auxPairs 51#64) (by sep_frame)
    intro hx0_aux
    rw [hx0_aux]
    sym_steps 12
    norm_regs
    have hcsel : (if decide (12288#64 < lookupAuxvFirst auxPairs 51#64) = true
        then lookupAuxvFirst auxPairs 51#64
        else BitVec.zeroExtend 64 (BitVec.truncate 32 12288#64)) = altStackDataSize auxPairs := by
      unfold altStackDataSize
      dsimp only
      by_cases h : 12288#64 < lookupAuxvFirst auxPairs 51#64
      · simp [h]
      · simp [h]
    rw [hcsel]
    sym_call hmmap
    obtain ⟨base, hbase_eq⟩ : ∃ base, rb_ret.x0 = base := ⟨_, rfl⟩
    rw [hbase_eq]
    apply Reaches.assert_pure (φ :=
      MMAP_MIN_ADDR ≤ base.toNat ∧
      base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT) (by sep_frame)
    rintro ⟨hbase_min, hbase_pg, hbase_lim⟩
    obtain ⟨hbase_ne_m1, hbase_add_ne0, hbase_cmn_false⟩ :=
      mmap_base_facts hbase_min hbase_lim hpg_lo
    sym_steps 1
    sym_branch hbeq_mmap
    sym_steps 3
    norm_regs
    have hsplit_pg : ptsToUninit base (altStackTotalPgLen auxPairs) =
        (ptsToUninit base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096)) := by
      have heq_len : 4096 + (altStackTotalPgLen auxPairs - 4096) =
          altStackTotalPgLen auxPairs := by omega
      conv => lhs; rw [← heq_len]
      exact ptsToUninit_add (by
        have hlim_val : USER_VA_LIMIT = 2 ^ 48 := rfl
        omega)
    rw [hsplit_pg]
    have hbase_pg4096 : base.toNat % 4096 = 0 := hbase_pg
    have hbase_4096_lim : base.toNat + 4096 ≤ USER_VA_LIMIT := by omega
    have hbase_4096_sub : base.toNat ≤ 281474976706560 := by
      have hlim_val : USER_VA_LIMIT = 281474976710656 := rfl
      omega
    sym_call hmprotect
    apply Reaches.assert_pure (φ := rb_ret.x0 = 0#64) (by sep_frame)
    intro hx0_mprot
    rw [hx0_mprot]
    sym_steps 7
    norm_regs
    sep_rw [merge_install_uss (rb.sp - 144#64) (base + 4096#64) (altStackDataSize auxPairs)]
    have hvalid_set := validMuslSigAltStackSet_install (rb.sp - 144#64)
      (base + 4096#64) (altStackDataSize auxPairs) hsz_lo
    sym_call (hsas_set (base + 4096#64) (altStackDataSize auxPairs))
    rw [evalSigAltStackUpdate_install]
    sym_steps 6
    sym_stack_free
    apply Reaches.mono_post (post' := fun pc' =>
      ⌜pc' = rb.x30⌝ ∗
        sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
              StackBelow rb.sp 208 ∗
                (⌜rb'.x0 = base + 4096#64 ∧
                  rb'.x0 ≠ 0#64 ∧
                  MMAP_MIN_ADDR ≤ base.toNat ∧
                  base.toNat % PAGE_SIZE = 0 ∧
                  base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
                  ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
                  ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
                  ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
                  ptsToU64 (libcAddr + 48#64) dqLibc 4096#64 ∗
                  ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
                  ErrnoOwn ∗
                  sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs } ∗
                  protNoneRange base 4096 ∗
                  ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
                  anonRange base (altStackTotalPgLen auxPairs)))
    · intro pc'
      refine sepConj_mono_right _ (sepExists_mono fun rb' => ?_)
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      exact sepExists_intro (fun base =>
        ⌜rb'.x0 = base + 4096#64 ∧
          rb'.x0 ≠ 0#64 ∧
          MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧
          base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) dqNeed 1#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) dqPage 4096#64 ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (libcAddr + 48#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn ∗
          sigAltStackOwn { sp := base + 4096#64, size := altStackDataSize auxPairs } ∗
          protNoneRange base 4096 ∗
          ptsToUninit (base + 4096#64) (altStackTotalPgLen auxPairs - 4096) ∗
          anonRange base (altStackTotalPgLen auxPairs)) base
    · sym_ret
  · exfalso
    have h0 := BitVec.getElem_setWidth 32 rb.x0 0 (by decide)
    change (BitVec.truncate 32 rb.x0)[0]'(by decide) = rb.x0.getLsbD 0 at h0
    rw [hx0_1] at h0
    rw [← h0] at htbnz_main
    revert htbnz_main; decide

/-- Parameterized `CodeAtom` proof of `make_handler` (`main_thread = true`) at `.gib64`. -/
theorem make_handler_main_ok_of_deps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec)
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id)
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  have hmmap_eq : mmapAnonRwSpecAt .gib64 = mmapAnonRwSpec := by
    unfold mmapAnonRwSpecAt mmapAnonRwSpec
    simp only [VaGranularity.slotBytes, vaSlotsAt_gib64]
  rw [← makeHandlerMainSpecAt_gib64]
  exact make_handler_main_at_ok_of_deps .gib64 onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval (hmmap_eq.symm ▸ hmmap) hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

theorem make_handler_main_at_sym_ok (vg : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler" =
      pl.atomAddr makeHandlerAtom.id)
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx (mmapAnonRwSpecAt vg))
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler")
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpecAt vg pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  rw [hsym]
  exact make_handler_main_at_ok_of_deps vg onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval hmmap hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

@[fn_spec "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler"]
theorem make_handler_main_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (calleeCtx : SepProp) [SepPersistent calleeCtx]
    (libcAddr auxvPtr : BitVec 64)
    (dqNeed dqPage dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hsym : pl.symAddr
      "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler" =
      pl.atomAddr makeHandlerAtom.id)
    (hsas_query : AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
      (sigaltstackQueryUossSpec {}))
    (hgetauxval : AbiCallOk onExit (pl.symAddr "getauxval") calleeCtx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs))
    (hmmap : AbiCallOk onExit (pl.symAddr "mmap") calleeCtx mmapAnonRwSpec)
    (hmprotect : AbiCallOk onExit (pl.symAddr "mprotect") calleeCtx
      (mprotectUninitToProtNoneSpec libcAddr dqLibc))
    (hsas_set : ∀ (addr sz : BitVec 64),
      AbiCallOk onExit (pl.symAddr "sigaltstack") calleeCtx
        (sigaltstackSetNullSpec {} .full
          (leBytes64 addr ++ leBytes32 0#32 ++ [0#8, 0#8, 0#8, 0#8] ++ leBytes64 sz)))
    (hven_c8 : pl.veneerAt makeHandlerAtom.id 0xc8 = none)
    (hven_dc : pl.veneerAt makeHandlerAtom.id 0xdc = none)
    (hven_110 : pl.veneerAt makeHandlerAtom.id 0x110 = none)
    (hven_128 : pl.veneerAt makeHandlerAtom.id 0x128 = none)
    (hven_148 : pl.veneerAt makeHandlerAtom.id 0x148 = none) :
    AbiCallOk onExit
      (pl.symAddr "_RNvNtNtNtNtNtCsiKaSbYLw9fL_3std3sys3pal4unix14stack_overflow3imp12make_handler")
      (CodeAtomLoaded makeHandlerAtom pl ∗ calleeCtx)
      (makeHandlerMainSpec pl libcAddr auxvPtr dqNeed dqPage dqLibc dqAuxv auxPairs) := by
  rw [hsym]
  exact make_handler_main_ok_of_deps onExit pl calleeCtx libcAddr auxvPtr
    dqNeed dqPage dqLibc dqAuxv auxPairs
    hsas_query hgetauxval hmmap hmprotect hsas_set
    hven_c8 hven_dc hven_110 hven_128 hven_148

end VerifiedLibraries.RustStd

end
