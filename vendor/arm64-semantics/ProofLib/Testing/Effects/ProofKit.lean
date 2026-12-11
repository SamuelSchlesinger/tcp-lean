/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Effects
public import ProofLib.Process.ElfInit
public import ProofLib.Process.StaticCarve

/-!
# Shared ELF Fixture World-Carving Helpers (`ProofLib.Testing.Effects.ProofKit`)

Carves `.text` plus either a 64-byte stack buffer (`elf_world_init_stack64`) or a 64-byte static
`.bss` buffer (`elf_world_init_bss64`) from `fullStateWorld s0` for the effect-trace demo proofs.
All instruction stepping, effect-channel resources, and adequacy bridges live in `ProofLib.Effects`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.Effects

/-- Carve `.text` (`codeAt`) and a 64-byte uninitialized stack buffer `[sp - 64, sp)`
    (`ptsToUninit`), plus registers, stdio streams, and filesystem entries from `fullStateWorld s0`. -/
theorem elf_world_init_stack64 {elfBytes hdrBytes textSlice : List (BitVec 8)}
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {ePhnum textFileOff textLen : Nat} {textVaddr : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (htext_slice : textSlice = (elfBytes.drop textFileOff).take textLen)
    (htext_check : phdrMapsFileSlice hdrBytes ePhnum textFileOff textVaddr textLen 5 2 = true)
    (htext_below : textVaddr.toNat + textLen ≤ STACK_BASE_MIN) :
    fullStateWorld s0 ⊢
      |==> (codeAt textVaddr textSlice ∗
            regsOwn (initMachineRegs s0.sp) ∗
            ptsToUninit (s0.sp - 64#64) 64 ∗
            stdinStream inputs.stdin ∗
            stdoutStream [] ∗
            stderrStream [] ∗
            fsEntries .full (initFsState inputs).entries) := by
  have hprops := loadState_state_props hvalid hbrk hload
  have hfs := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hregs := hprops.2.2.2.2.2.2.2.1
  have hcap64 : 64 ≤ s0.sp.toNat - execveStackBaseNat inputs := by
    have h64k := hprops.2.2.2.2.2.1; omega
  have hsplit_mem :
      memPool s0.mem (fun _ => true) =
        (memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ∗
         memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat))) :=
    memPool_split_at_bound s0.mem STACK_BASE_MIN
  have htext_sub : ∀ a, addrRangeDom textVaddr textLen a = true →
      decide (a.toNat < STACK_BASE_MIN) = true := by
    intro a ha
    have hlt : (a - textVaddr).toNat < textLen := by
      simpa [addrRangeDom] using ha
    have hsum : textVaddr.toNat + textLen < 2 ^ 64 := by
      have : STACK_BASE_MIN < 2 ^ 64 := by decide
      omega
    have ha_lt : a.toNat < STACK_BASE_MIN := by
      by_cases hge : textVaddr.toNat ≤ a.toNat
      · have hsub : (a - textVaddr).toNat = a.toNat - textVaddr.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
      · have hsub : (a - textVaddr).toNat = 2 ^ 64 - textVaddr.toNat + a.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
    exact decide_eq_true ha_lt
  have hcarve_text :
      memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        codeAt textVaddr textSlice := by
    rw [memPool_carve s0.mem htext_sub]
    rw [memPool_of_phdrMapsFileSlice_rx hparse hload hhdr htext_slice htext_check]
    exact Entails.trans (sepConj_elim_left _ _) (sepConj_elim_left _ _)
  have hstack_carve :
      memPool s0.mem (fun a => decide (STACK_BASE_MIN ≤ a.toNat)) ⊢
        |==> ptsToUninit (s0.sp - 64#64) 64 := by
    refine Entails.trans (loadState_stack_extract hvalid hbrk hload) (bupd_mono ?_)
    refine Entails.trans (sepConj_elim_left _ _) ?_
    rw [stackBelow_split_bottom hcap64]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    unfold StackBelow
    exact sepConj_elim_right _ _
  have hmem_upd :
      memPool s0.mem (fun _ => true) ⊢
        |==> (codeAt textVaddr textSlice ∗ ptsToUninit (s0.sp - 64#64) 64) := by
    rw [hsplit_mem]
    refine Entails.trans (sepConj_mono hcarve_text hstack_carve) ?_
    exact bupd_frame_l _ _
  rw [fullStateWorld_eq, stateBaseWorld_eq, hregs, hfs, htr]
  have hstdin_eq : (initFsState inputs).stdin = inputs.stdin := rfl
  have hstdout_eq : ProcessOutcome.traceStreamBytes .stdout [] = [] := rfl
  have hstderr_eq : ProcessOutcome.traceStreamBytes .stderr [] = [] := rfl
  rw [hstdin_eq, hstdout_eq, hstderr_eq]
  refine Entails.trans (by
    sep_cancel :
      (stdinStream inputs.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
          (regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full s0.tpidrEl0 ∗
           brkOwn s0.brkStart s0.brk ∗ physMem s0.physMemAvail ∗
           fdCredit (countFreeDynamicFds (initFsState inputs)) ∗
           vaSlots (countFreeVaSlots s0.mem) ∗ sigActionsOwn s0.sigActions ∗
           sigAltStackOwn s0.sigAltStack ∗ sigMaskOwn s0.sigMask ∗ sigPendingOwn s0.sigPending ∗
           stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries ∗
           memPool s0.mem (fun _ => true))) ⊢
      (memPool s0.mem (fun _ => true) ∗
        (regsOwn (initMachineRegs s0.sp) ∗
         stdinStream inputs.stdin ∗ stdoutStream [] ∗ stderrStream [] ∗
         fsEntries .full (initFsState inputs).entries))) ?_
  refine Entails.trans (sepConj_mono_left _ hmem_upd) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  sep_perm

/-- Carve `.text` (`codeAt`) and a disjoint 64-byte zero-initialized `.bss` buffer (`ptsTo`),
    plus registers, stdio streams, and filesystem entries from `fullStateWorld s0`. -/
theorem elf_world_init_bss64 {elfBytes hdrBytes textSlice : List (BitVec 8)}
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {ePhnum textFileOff textLen : Nat} {textVaddr bssVaddr : BitVec 64}
    {bssAtom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hvalid : inputs.Valid)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (htext_slice : textSlice = (elfBytes.drop textFileOff).take textLen)
    (htext_check : phdrMapsFileSlice hdrBytes ePhnum textFileOff textVaddr textLen 5 2 = true)
    (hbss_addr : pl.atomAddr bssAtom.id = bssVaddr)
    (hbss_size : bssAtom.size = 64)
    (hbss_check : checkPhdrBssDataAtom hdrBytes bssAtom pl = true)
    (hdisj : textVaddr.toNat + textLen ≤ bssVaddr.toNat)
    (hbss_below : bssVaddr.toNat + 64 ≤ STACK_BASE_MIN) :
    fullStateWorld s0 ⊢
      (codeAt textVaddr textSlice ∗
       regsOwn (initMachineRegs s0.sp) ∗
       ptsTo bssVaddr .full (List.replicate 64 0#8) ∗
       stdinStream inputs.stdin ∗
       stdoutStream [] ∗
       stderrStream [] ∗
       fsEntries .full (initFsState inputs).entries) := by
  have hprops := loadState_state_props hvalid hbrk hload
  have hfs := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htr := hprops.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hregs := hprops.2.2.2.2.2.2.2.1
  have hstack_lt : STACK_BASE_MIN < 2 ^ 64 := by decide
  have hdisj_dom : ∀ a, ¬ (addrRangeDom textVaddr textLen a = true ∧ addrRangeDom bssVaddr 64 a = true) := by
    intro a ⟨ht, hb⟩
    have hlt1 : (a - textVaddr).toNat < textLen := by simpa [addrRangeDom] using ht
    have hlt2 : (a - bssVaddr).toNat < 64 := by simpa [addrRangeDom] using hb
    have h1 : textVaddr.toNat ≤ a.toNat ∧ a.toNat < textVaddr.toNat + textLen := by
      by_cases hge : textVaddr.toNat ≤ a.toNat
      · have hsub : (a - textVaddr).toNat = a.toNat - textVaddr.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
      · have hsub : (a - textVaddr).toNat = 2 ^ 64 - textVaddr.toNat + a.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
    have h2 : bssVaddr.toNat ≤ a.toNat ∧ a.toNat < bssVaddr.toNat + 64 := by
      by_cases hge : bssVaddr.toNat ≤ a.toNat
      · have hsub : (a - bssVaddr).toNat = a.toNat - bssVaddr.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
      · have hsub : (a - bssVaddr).toNat = 2 ^ 64 - bssVaddr.toNat + a.toNat := by
          rw [BitVec.toNat_sub]; omega
        omega
    omega
  have hsub_all : ∀ a,
      (addrRangeDom textVaddr textLen a || addrRangeDom bssVaddr 64 a) = true → true = true :=
    fun _ _ => rfl
  have hmem_carve :
      memPool s0.mem (fun _ => true) ⊢
        (codeAt textVaddr textSlice ∗ ptsTo bssVaddr .full (List.replicate 64 0#8)) := by
    rw [memPool_carve s0.mem (sub := fun a => addrRangeDom textVaddr textLen a || addrRangeDom bssVaddr 64 a) hsub_all]
    refine Entails.trans (sepConj_elim_left _ _) ?_
    rw [memPool_disjoint s0.mem (fun a => by
      by_cases h1 : addrRangeDom textVaddr textLen a = true
      · by_cases h2 : addrRangeDom bssVaddr 64 a = true
        · exact False.elim (hdisj_dom a ⟨h1, h2⟩)
        · simp [h1, h2]
      · simp [h1])]
    rw [memPool_of_phdrMapsFileSlice_rx hparse hload hhdr htext_slice htext_check]
    have hbss_eq := memPool_of_checkPhdrBssDataAtom hparse hload hhdr hbss_check
    rw [hbss_addr, hbss_size] at hbss_eq
    rw [hbss_eq]
    exact sepConj_mono_left _ (sepConj_elim_left _ _)
  rw [fullStateWorld_eq, stateBaseWorld_eq, hregs, hfs, htr]
  have hstdin_eq : (initFsState inputs).stdin = inputs.stdin := rfl
  have hstdout_eq : ProcessOutcome.traceStreamBytes .stdout [] = [] := rfl
  have hstderr_eq : ProcessOutcome.traceStreamBytes .stderr [] = [] := rfl
  rw [hstdin_eq, hstdout_eq, hstderr_eq]
  refine Entails.trans (by
    sep_cancel :
      (stdinStream inputs.stdin ∗ fdOwn 1#64 .full stdioOutFdEntry ∗ fdOwn 2#64 .full stdioOutFdEntry ∗
          (regsOwn (initMachineRegs s0.sp) ∗ tpidrOwn .full s0.tpidrEl0 ∗
           brkOwn s0.brkStart s0.brk ∗ physMem s0.physMemAvail ∗
           fdCredit (countFreeDynamicFds (initFsState inputs)) ∗
           vaSlots (countFreeVaSlots s0.mem) ∗ sigActionsOwn s0.sigActions ∗
           sigAltStackOwn s0.sigAltStack ∗ sigMaskOwn s0.sigMask ∗ sigPendingOwn s0.sigPending ∗
           stdoutStream [] ∗ stderrStream [] ∗ fsEntries .full (initFsState inputs).entries ∗
           memPool s0.mem (fun _ => true))) ⊢
      (memPool s0.mem (fun _ => true) ∗
        (regsOwn (initMachineRegs s0.sp) ∗
         stdinStream inputs.stdin ∗ stdoutStream [] ∗ stderrStream [] ∗
         fsEntries .full (initFsState inputs).entries))) ?_
  refine Entails.trans (sepConj_mono_left _ hmem_carve) ?_
  sep_perm

end ProofLib.Testing.Effects

end
