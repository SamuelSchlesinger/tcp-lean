/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Wave 0 ISA, Relocation, Atomic, & Syscall Regression Tests (`ProofLib.Testing.Wave0Tests`)

- **Layer / Role**: Regression test suite (`ProofLib:Testing`).
- **Purpose**: End-to-end positive smoke tests for:
  1. `sym_step` / `sym_steps` on `DMB ISH` and `MRS X0, DCZID_EL0`.
  2. `sym_step` / `sym_steps` on LSE atomic RMW (`CAS` exact `ptsTo` and `SWP` subslice `ptsTo`).
  3. `sym_step` / `sym_steps` on `DC ZVA` 64-byte cache-line zeroing over 64-byte-aligned `ptsToUninit`.
  4. `LDAXR` + `STLXR` (`sym_stxr` + `Reaches.intro_exclFuel`) unbounded `ll/sc` atomic increment loop.
  5. `TLSDESC -> LE` single-word relocations (`.tlsdescAdrPage21`, `.tlsdescLd64Lo12`,
     `.tlsdescAddLo12`, `.tlsdescCall`) composed with `MRS TPIDR_EL0`.
  6. Persistent-code-context Linux VM, signal, and poll syscall rules (`SYS_mmap` + `SYS_mprotect` +
     `SYS_munmap`, `SYS_sigaltstack` query, `SYS_rt_sigaction` set + query over `sigActionsOwn`,
     and `SYS_ppoll`).
-/

set_option autoImplicit false

public section

namespace AtomSep.Testing

open Arm64
open Arm64.Obj
open Arm64.Process
open AtomSep.ObjLink

@[expose] def wordsToBytes (ws : List (BitVec 32)) : List (BitVec 8) :=
  ws.flatMap Arm64.leBytes32

/-! ## 1. `DMB ISH` and `MRS X0, DCZID_EL0` -/

@[expose] def wave0BarrierDczidId : AtomId := { unit := "wave0_test.o", idx := 0 }

@[expose] def wave0BarrierDczidAtom : CodeAtom :=
  { id := wave0BarrierDczidId
    align := 4
    bytes := wordsToBytes [
      0xd5033bbf#32, -- 0x00: dmb ish
      0xd53b00e0#32, -- 0x04: mrs x0, dczid_el0
      0xd65f03c0#32  -- 0x08: ret
    ] }

theorem wave0_dmb_and_mrs_dczid
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr wave0BarrierDczidAtom.id)
      (CodeAtomLoaded wave0BarrierDczidAtom pl ∗ regsOwn rb0)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ⌜rb'.x0 = 4#64⌝) := by
  sym_steps
  sym_ret

/-! ## 2. LSE Atomic RMW (`CAS` Exact `ptsTo` & `SWP` Subslice `ptsTo`) -/

@[expose] def wave0AtomicRmwId : AtomId := { unit := "wave0_test.o", idx := 1 }

@[expose] def wave0AtomicRmwAtom : CodeAtom :=
  { id := wave0AtomicRmwId
    align := 4
    bytes := wordsToBytes [
      0xc8a27c03#32, -- 0x00: cas x2, x3, [x0]
      0x91002021#32, -- 0x04: add x1, x1, #8
      0xf8248025#32, -- 0x08: swp x4, x5, [x1]
      0xd65f03c0#32  -- 0x0c: ret
    ] }

theorem wave0_cas_exact_and_swp_slice
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (old0 f0 f1 : BitVec 64)
    (hal0 : rb0.x0.toNat % 8 = 0)
    (hal1 : rb0.x1.toNat % 8 = 0) :
    Reaches onExit (pl.atomAddr wave0AtomicRmwAtom.id)
      (CodeAtomLoaded wave0AtomicRmwAtom pl ∗
        regsOwn rb0 ∗
        ptsTo rb0.x0 .full (Arm64.leBytes64 old0) ∗
        ptsTo rb0.x1 .full (Arm64.leBytes64 f0 ++ Arm64.leBytes64 f1))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsTo rb0.x0 .full
            (if old0 == rb0.x2 then Arm64.leBytes64 rb0.x3 else Arm64.leBytes64 old0) ∗
          ptsTo rb0.x1 .full (Arm64.leBytes64 f0 ++ Arm64.leBytes64 rb0.x4) ∗
          ⌜rb'.x2 = old0 ∧ rb'.x5 = f1⌝) := by
  sym_steps
  sym_ret

/-! ## 3. `DC ZVA` 64-Byte Cache-Line Zeroing -/

@[expose] def wave0DcZvaId : AtomId := { unit := "wave0_test.o", idx := 2 }

@[expose] def wave0DcZvaAtom : CodeAtom :=
  { id := wave0DcZvaId
    align := 4
    bytes := wordsToBytes [
      0xd50b7420#32, -- 0x00: dc zva, x0
      0xd65f03c0#32  -- 0x04: ret
    ] }

theorem wave0_dc_zva_64bytes
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (h64 : rb0.x0.toNat % 64 = 0) :
    Reaches onExit (pl.atomAddr wave0DcZvaAtom.id)
      (CodeAtomLoaded wave0DcZvaAtom pl ∗
        regsOwn rb0 ∗
        ptsToUninit rb0.x0 64)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsTo rb0.x0 .full
            (Arm64.leBytes128 0#128 ++
              (Arm64.leBytes128 0#128 ++
                (Arm64.leBytes128 0#128 ++ Arm64.leBytes128 0#128)))) := by
  sym_steps
  sym_ret

/-! ## 4. `LDAXR` + `STLXR` (`sym_stxr` + `Reaches.intro_exclFuel`) `LL/SC` Loop -/

@[expose] def wave0LlscId : AtomId := { unit := "wave0_test.o", idx := 3 }

@[expose] def wave0LlscAtom : CodeAtom :=
  { id := wave0LlscId
    align := 4
    bytes := wordsToBytes [
      0x885ffc02#32, -- 0x00: ldaxr w2, [x0]
      0x11000442#32, -- 0x04: add   w2, w2, #1
      0x8803fc02#32, -- 0x08: stlxr w3, w2, [x0]
      0x35ffffa3#32, -- 0x0c: cbnz  w3, .-12 (-> 0x00)
      0xd65f03c0#32  -- 0x10: ret
    ] }

private theorem wave0_llsc_loop_aux
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (v : BitVec 32) :
    ∀ (k : Nat) (rb : MachineRegs),
      rb.x0.toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr wave0LlscAtom.id)
        (CodeAtomLoaded wave0LlscAtom pl ∗
          regsOwn rb ∗
          ptsTo rb.x0 .full (Arm64.leBytes32 v) ∗
          exclFuel k)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗
          ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
            regsOwn rb' ∗
            ptsTo rb.x0 .full (Arm64.leBytes32 (v + 1#32))) := by
  intro k
  induction k with
  | zero =>
    intro rb halign
    sym_steps
    sym_stxr hk
    · sym_steps
      sym_ret
    · omega
  | succ k ih =>
    intro rb halign
    sym_steps
    sym_stxr _hk
    · sym_steps
      sym_ret
    · sym_step
      rw [atomAddr_add_zero, Nat.add_sub_cancel]
      refine Reaches.mono_post (fun _ => ?_) (ih _ halign)
      exact sepConj_mono_right _ (sepExists_mono fun rb' =>
        pure_sepConj_elim_left fun hcs' =>
          pure_sepConj_intro_left
            (CalleeSavedPreserved.trans (by constructor <;> rfl) hcs')
            (Entails.refl _))

theorem wave0_llsc_atomic_inc_u32
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) (v : BitVec 32)
    (halign : rb0.x0.toNat % 4 = 0) :
    Reaches onExit (pl.atomAddr wave0LlscAtom.id)
      (CodeAtomLoaded wave0LlscAtom pl ∗
        regsOwn rb0 ∗
        ptsTo rb0.x0 .full (Arm64.leBytes32 v))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          ptsTo rb0.x0 .full (Arm64.leBytes32 (v + 1#32))) := by
  refine Reaches.intro_exclFuel fun k => ?_
  refine Reaches.mono_pre
    (P' := CodeAtomLoaded wave0LlscAtom pl ∗ regsOwn rb0 ∗ ptsTo rb0.x0 .full (Arm64.leBytes32 v) ∗ exclFuel k)
    (Entails.of_eq (by ac_rfl)) ?_
  exact wave0_llsc_loop_aux onExit pl v k rb0 halign

/-! ## 5. `TLSDESC -> LE` Relocations (`.tlsdescAdrPage21`, `.tlsdescLd64Lo12`, `.tlsdescAddLo12`, `.tlsdescCall`) -/

@[expose] def wave0TlsdescId : AtomId := { unit := "wave0_test.o", idx := 4 }

@[expose] def wave0TlsTarget : TargetRef := .sym "tls_slot" false

@[expose] def wave0TlsdescAtom : CodeAtom :=
  { id := wave0TlsdescId
    align := 4
    bytes := wordsToBytes [
      0x90000000#32, -- 0x00: adrp x0, tls_slot      (relaxed to movz x0, #:tprel_g1:tls_slot, lsl #16)
      0xf9400001#32, -- 0x04: ldr  x1, [x0, #0]      (relaxed to movk x0, #:tprel_g0_nc:tls_slot)
      0x91000000#32, -- 0x08: add  x0, x0, #0        (relaxed to nop)
      0xd63f0020#32, -- 0x0c: blr  x1                (relaxed to nop)
      0xd53bd041#32, -- 0x10: mrs  x1, tpidr_el0
      0x8b000020#32, -- 0x14: add  x0, x1, x0
      0xd65f03c0#32  -- 0x18: ret
    ]
    relocs := [
      { offset := 0,  kind := .tlsdescAdrPage21, target := wave0TlsTarget, addend := 0 },
      { offset := 4,  kind := .tlsdescLd64Lo12,  target := wave0TlsTarget, addend := 0 },
      { offset := 8,  kind := .tlsdescAddLo12,   target := wave0TlsTarget, addend := 0 },
      { offset := 12, kind := .tlsdescCall,      target := wave0TlsTarget, addend := 0 }
    ] }

theorem wave0_tlsdesc_to_le
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (dq : Dfrac) (tp : BitVec 64) :
    Reaches onExit (pl.atomAddr wave0TlsdescAtom.id)
      (CodeAtomLoaded wave0TlsdescAtom pl ∗
        regsOwn rb0 ∗
        tpidrOwn dq tp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          tpidrOwn dq tp ∗
          ⌜rb'.x0 = tp + (pl.resolveTarget wave0TlsTarget 0 &&& 0xffffffff#64)⌝) := by
  sym_steps
  sym_ret

/-! ## 5b. `TLSIE -> LE` Relocations (`relaxableTlsIePairAt`, `CodeAtomRangeLoaded`, & Split `TLSIE`) -/

@[expose] def wave0TlsIePairId : AtomId := { unit := "wave0_test.o", idx := 40 }

@[expose] def wave0TlsIePairAtom : CodeAtom :=
  { id := wave0TlsIePairId
    align := 4
    bytes := wordsToBytes [
      0x90000008#32, -- 0x00: adrp x8, :gottprel:tls_slot   (relaxed to movz x8, #:tprel_g1, lsl #16)
      0xf9400108#32, -- 0x04: ldr  x8, [x8, :gottprel_lo12] (relaxed to movk x8, #:tprel_g0_nc)
      0xd53bd049#32, -- 0x08: mrs  x9, tpidr_el0
      0x8b080120#32, -- 0x0c: add  x0, x9, x8
      0xd65f03c0#32  -- 0x10: ret
    ]
    relocs := [
      { offset := 0, kind := .tlsieAdrGottprelPage21, target := wave0TlsTarget, addend := 0 },
      { offset := 4, kind := .tlsieLd64GottprelLo12Nc, target := wave0TlsTarget, addend := 0 }
    ] }

theorem wave0_tlsie_pair_relaxed
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (hgot0 : pl.gotSlot wave0TlsTarget = 0#64)
    (rb0 : MachineRegs) (dq : Dfrac) (tp : BitVec 64) :
    Reaches onExit (pl.atomAddr wave0TlsIePairAtom.id)
      (CodeAtomLoaded wave0TlsIePairAtom pl ∗
        regsOwn rb0 ∗
        tpidrOwn dq tp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          tpidrOwn dq tp ∗
          ⌜rb'.x0 = tp + pl.symAddr "tls_slot"⌝) := by
  sym_steps
  sym_ret

theorem wave0_tlsie_pair_unrelaxed_got
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (dq : Dfrac) (tp : BitVec 64) :
    Reaches onExit (pl.atomAddr wave0TlsIePairAtom.id)
      ((CodeAtomLoaded wave0TlsIePairAtom pl ∗ GotSlotFrozen pl wave0TlsTarget) ∗
        regsOwn rb0 ∗
        tpidrOwn dq tp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          tpidrOwn dq tp ∗
          ⌜rb'.x0 = tp + pl.symAddr "tls_slot"⌝) := by
  sym_steps
  sym_ret

theorem wave0_tlsie_pair_range
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (hgot0 : pl.gotSlot wave0TlsTarget = 0#64)
    (rb0 : MachineRegs) (dq : Dfrac) (tp : BitVec 64) :
    Reaches onExit (pl.atomAddr wave0TlsIePairAtom.id)
      (CodeAtomRangeLoaded wave0TlsIePairAtom pl 0 20 ∗
        regsOwn rb0 ∗
        tpidrOwn dq tp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          tpidrOwn dq tp ∗
          ⌜rb'.x0 = tp + pl.symAddr "tls_slot"⌝) := by
  sym_steps
  sym_ret

@[expose] def wave0TlsIeSplitId : AtomId := { unit := "wave0_test.o", idx := 41 }

@[expose] def wave0TlsIeSplitAtom : CodeAtom :=
  { id := wave0TlsIeSplitId
    align := 4
    bytes := wordsToBytes [
      0x90000008#32, -- 0x00: adrp x8, :gottprel:tls_slot   (movz x8, #:tprel_g1, lsl #16)
      0xd53bd049#32, -- 0x04: mrs  x9, tpidr_el0            (scheduled between ADRP and LDR!)
      0xf9400108#32, -- 0x08: ldr  x8, [x8, :gottprel_lo12] (movk x8, #:tprel_g0_nc)
      0x8b080120#32, -- 0x0c: add  x0, x9, x8
      0xd65f03c0#32  -- 0x10: ret
    ]
    relocs := [
      { offset := 0, kind := .tlsieAdrGottprelPage21, target := wave0TlsTarget, addend := 0 },
      { offset := 8, kind := .tlsieLd64GottprelLo12Nc, target := wave0TlsTarget, addend := 0 }
    ] }

theorem wave0_tlsie_split_scheduled
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (hgot0 : pl.gotSlot wave0TlsTarget = 0#64)
    (rb0 : MachineRegs) (dq : Dfrac) (tp : BitVec 64) :
    Reaches onExit (pl.atomAddr wave0TlsIeSplitAtom.id)
      (CodeAtomLoaded wave0TlsIeSplitAtom pl ∗
        regsOwn rb0 ∗
        tpidrOwn dq tp)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          tpidrOwn dq tp ∗
          ⌜rb'.x0 = tp + pl.symAddr "tls_slot"⌝) := by
  sym_steps
  sym_ret

/-! ## 6. VM (`mmap` + `mprotect` + `munmap`), `sigaltstack`, & `ppoll` Syscall Rules -/

private theorem with_atom_svc_word {onExit : ProcessOutcome → Prop}
    (atom : CodeAtom) {pl : LinkPlacement} (off : Nat) {Q : SepProp}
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

@[expose] def wave0VmLifecycleId : AtomId := { unit := "wave0_test.o", idx := 5 }

@[expose] def wave0VmLifecycleAtom : CodeAtom :=
  { id := wave0VmLifecycleId
    align := 4
    bytes := wordsToBytes [
      0xd2800000#32, -- 0x00: mov x0, #0
      0xd2820001#32, -- 0x04: mov x1, #4096
      0xd2800002#32, -- 0x08: mov x2, #0        (PROT_NONE)
      0xd2800443#32, -- 0x0c: mov x3, #0x22     (MAP_PRIVATE | MAP_ANONYMOUS)
      0xd2800005#32, -- 0x10: mov x5, #0
      0xd2801bc8#32, -- 0x14: mov x8, #222      (SYS_MMAP)
      0xd4000001#32, -- 0x18: svc #0            (offset 24)
      0xaa0003e9#32, -- 0x1c: mov x9, x0
      0xd2800062#32, -- 0x20: mov x2, #3        (PROT_READ | PROT_WRITE)
      0xd2801c48#32, -- 0x24: mov x8, #226      (SYS_MPROTECT)
      0xd4000001#32, -- 0x28: svc #0            (offset 40)
      0xaa0903e0#32, -- 0x2c: mov x0, x9
      0xd2801ae8#32, -- 0x30: mov x8, #215      (SYS_MUNMAP)
      0xd4000001#32, -- 0x34: svc #0            (offset 52)
      0xd65f03c0#32  -- 0x38: ret               (offset 56)
    ] }

theorem wave0_mmap_mprotect_munmap_lifecycle
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr wave0VmLifecycleAtom.id)
      (CodeAtomLoaded wave0VmLifecycleAtom pl ∗
        regsOwn rb0 ∗
        physMem 4096 ∗
        vaSlots 2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          physMem 4096 ∗
          ∃ₛ base : BitVec 64, anonRange base 4096 ∗ ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  -- At offset 24 (`svc #0` for `SYS_MMAP`)
  refine with_atom_svc_word wave0VmLifecycleAtom 24 fun hcode1 halign1 => ?_
  rw [show (CodeAtomLoaded wave0VmLifecycleAtom pl ∗
        (regsOwn _ ∗ physMem 4096 ∗ vaSlots 2)) =
      (CodeAtomLoaded wave0VmLifecycleAtom pl ∗
        regsOwn _ ∗ vaSlots 2 ∗ physMem 4096) by ac_rfl]
  refine Reaches.step_sys_mmap_anon_protNone_in_ctx
    hcode1 halign1 rfl (by dsimp; decide) (by dsimp; decide) rfl (Or.inl rfl) rfl ?_
  intro base _hmin hpg hlim
  have hpage : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  dsimp only at hlim ⊢
  rw [atomAddr_add_off_add4]
  sym_steps
  -- At offset 40 (`svc #0` for `SYS_MPROTECT` `PROT_NONE -> PROT_RW`)
  refine with_atom_svc_word wave0VmLifecycleAtom 40 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded wave0VmLifecycleAtom pl ∗
        (regsOwn _ ∗ protNoneRange base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
          anonRange base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗ physMem 4096)) =
      (CodeAtomLoaded wave0VmLifecycleAtom pl ∗
        regsOwn _ ∗ protNoneRange base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
          physMem (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
          anonRange base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat)) by
      rw [hpage]; ac_rfl]
  apply Reaches.step_sys_mprotect_protNone_to_uninit_in_ctx hcode2 halign2
  · rfl
  · rfl
  · exact hpg
  · dsimp; decide
  · dsimp only; exact hlim
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  -- At offset 52 (`svc #0` for `SYS_MUNMAP`)
  refine with_atom_svc_word wave0VmLifecycleAtom 52 fun hcode3 halign3 => ?_
  apply Reaches.step_sys_munmap_in_ctx
    (P := ptsToUninit base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat))
    (refund := 4096) hcode3 halign3
  · rfl
  · exact hpg
  · dsimp; decide
  · dsimp only; exact hlim
  · dsimp only; rw [hpage]; exact MunmapRegion.uninit base 4096 (by decide)
  rw [hpage, atomAddr_add_off_add4]
  sym_steps
  refine Reaches.ret (rb := ?rbRet) rfl ?hcsRet ?hframeRet
  case hframeRet =>
    refine Entails.trans (sepConj_elim_right _ _) ?_
    refine Entails.trans ?_ (bupd_intro _)
    apply sepConj_mono
    · exact Entails.refl _
    · apply sepConj_mono
      · exact Entails.refl _
      · refine Entails.trans ?_ (sepExists_intro _ base)
        exact pure_sepConj_intro_right rfl (Entails.refl _)
  case hcsRet =>
    constructor <;> rfl

@[expose] def wave0SigPollId : AtomId := { unit := "wave0_test.o", idx := 6 }

@[expose] def wave0SigPollAtom : CodeAtom :=
  { id := wave0SigPollId
    align := 4
    bytes := wordsToBytes [
      0xaa0003e1#32, -- 0x00: mov x1, x0
      0xd2800000#32, -- 0x04: mov x0, #0
      0xd2801088#32, -- 0x08: mov x8, #132      (SYS_SIGALTSTACK)
      0xd4000001#32, -- 0x0c: svc #0            (offset 12)
      0xd2800000#32, -- 0x10: mov x0, #0
      0xd2800001#32, -- 0x14: mov x1, #0        (nfds = 0)
      0xd2800003#32, -- 0x18: mov x3, #0        (sigmask = NULL; x2 preserved as tmo_p)
      0xd2800104#32, -- 0x1c: mov x4, #8        (sigsetsize = 8)
      0xd2800928#32, -- 0x20: mov x8, #73       (SYS_PPOLL)
      0xd4000001#32, -- 0x24: svc #0            (offset 36)
      0xd65f03c0#32  -- 0x28: ret               (offset 40)
    ] }

theorem wave0_sigaltstack_query_and_ppoll_zero
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (sas : SigAltStack) (dqTsp : Dfrac)
    (huoss_ne : rb0.x0 ≠ 0#64)
    (huoss_nowrap : rb0.x0.toNat + 24 ≤ 2 ^ 64)
    (htsp_ne : rb0.x2 ≠ 0#64)
    (htsp_nowrap : rb0.x2.toNat + 16 ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr wave0SigPollAtom.id)
      (CodeAtomLoaded wave0SigPollAtom pl ∗
        regsOwn rb0 ∗
        sigAltStackOwn sas ∗
        ptsToUninit rb0.x0 24 ∗
        ptsTo rb0.x2 dqTsp (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          sigAltStackOwn sas ∗
          ptsTo rb0.x0 .full (sas.toBytes rb0.sp) ∗
          ptsTo rb0.x2 dqTsp (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
          ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  -- At offset 12 (`svc #0` for `SYS_SIGALTSTACK`)
  refine with_atom_svc_word wave0SigPollAtom 12 fun hcode1 halign1 => ?_
  apply Reaches.step_sys_sigaltstack_query_uoss_in_ctx hcode1 halign1
  · rfl
  · rfl
  · exact huoss_ne
  · exact huoss_nowrap
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  -- At offset 36 (`svc #0` for `SYS_PPOLL` with `nfds = 0`, zero `timespec` at `rb0.x2`)
  refine with_atom_svc_word wave0SigPollAtom 36 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded wave0SigPollAtom pl ∗
        (regsOwn _ ∗ sigAltStackOwn sas ∗ ptsTo rb0.x0 .full (sas.toBytes rb0.sp) ∗
          ptsTo rb0.x2 dqTsp (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64))) =
      (CodeAtomLoaded wave0SigPollAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x2 dqTsp (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) ∗
          (sigAltStackOwn sas ∗ ptsTo rb0.x0 .full (sas.toBytes rb0.sp))) by ac_rfl]
  apply Reaches.step_sys_ppoll_zero_in_ctx hcode2 halign2 (hufds_va := Nat.zero_le _)
  · rfl
  · rfl
  · exact htsp_ne
  · exact htsp_nowrap
  · decide
  · decide
  · decide
  · rfl
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

/-! ## A21 Regression Tests: MVar Unification to `emp` / `X ∗ Y` Without Re-Flattening Panic -/

/-- Positive test: `sep_cancel` handles an existential metavariable unifying to `emp` (`ptsTo p .full []`)
    followed by remaining spatial atoms without `Array.get!InternalBorrowed` index shifts. -/
theorem a21_mvar_emp_regression (p q : BitVec 64) (b : BitVec 8) :
    (ptsTo p .full [] ∗ ptsTo q .full [b]) ⊢ ∃ₛ R : SepProp, R ∗ ptsTo q .full [b] := by
  refine Entails.trans ?_ (sepExists_intro _ emp)
  sep_cancel

/-- Positive test: `sep_frame` handles an existential metavariable unifying to a compound `X ∗ Y`
    during Pass B/C unification without `Array.get!InternalBorrowed` index shifts. -/
theorem a21_mvar_compound_regression (p q r : BitVec 64) (b1 b2 b3 : BitVec 8) :
    (ptsTo p .full [b1] ∗ (ptsTo q .full [b2] ∗ ptsTo r .full [b3])) ⊢
      ∃ₛ R : SepProp, ptsTo p .full [b1] ∗ R := by
  exact Entails.trans (by sep_cancel; exact Entails.refl _) (sepExists_intro _ _)

-- Negative test (`#guard_msgs`): `sep_cancel` leaves a clean residual subgoal rather than panicking
-- even when an existential metavariable unifies to `emp`.
/--
error: unsolved goals
p q r : BitVec 64
b : BitVec 8
⊢ emp ⊢ ptsTo r Dfrac.full [b]
-/
#guard_msgs in
example (p q r : BitVec 64) (b : BitVec 8) :
    (emp ∗ ptsTo q .full [b]) ⊢
      ∃ₛ R : SepProp, R ∗ ptsTo q .full [b] ∗ ptsTo r .full [b] := by
  exact Entails.trans (by sep_cancel) (sepExists_intro _ emp)

/-! ## A20 & A21 Regression Tests: Uninit Materialization, Zero-Mmap, & Budgeted Adequacy -/

-- Negative sealing test (`#guard_msgs`): `ptsToUninit` remains module-sealed after `A20.1`.
/--
error: Tactic `unfold` failed to unfold `ptsToUninit` in
  ptsToUninit addr n = ptsToUninit addr n
-/
#guard_msgs in
example (addr : BitVec 64) (n : Nat) :
    ptsToUninit addr n = ptsToUninit addr n := by
  unfold ptsToUninit

/-- Positive test (`A20.1`): `ptsToUninit_disjoint_ptsTo` derives non-overlap of non-empty ranges. -/
theorem a20_ptsToUninit_disjoint_ptsTo_test (a1 a2 : BitVec 64) (b : BitVec 8) :
    (ptsToUninit a1 4 ∗ ptsTo a2 .full [b]) ⊢
      ⌜a1.toNat + 4 ≤ a2.toNat ∨ a2.toNat + 1 ≤ a1.toNat⌝ := by
  refine Entails.trans ptsToUninit_disjoint_ptsTo ?_
  refine pure_elim fun h => pure_intro ?_
  rcases h with h0 | h0 | hdisj | hdisj
  · omega
  · simp at h0
  · exact Or.inl hdisj
  · exact Or.inr hdisj

/-- Positive test (`A20.1`): `Reaches.materialize_uninit` witnesses physical byte lists without
    a wraparound side condition. -/
theorem a20_materialize_uninit_test (onExit : ProcessOutcome → Prop)
    (pc addr : BitVec 64) (len : Nat) (R : SepProp) (post : BitVec 64 → SepProp)
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ R) post :=
  Reaches.materialize_uninit addr len h

/-- Positive test (`A20.2` & `A20.3`): `step_mem_read_uninit_in_ctx` and
    `step_sys_mmap_anon_rw_zero_in_ctx` type-check at the public `ProofLib` surface. -/
theorem a20_mmap_zero_and_read_uninit_surface
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen : rb.x1 = 4096#64)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON)
    (hoff0 : rb.x5 = 0#64)
    (hcont : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat →
      base.toNat % PAGE_SIZE = 0 →
      base.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT →
      Reaches onExit (pc + 4#64)
        (ctx ∗ regsOwn { rb with x0 := base } ∗
         ptsTo base .full (List.replicate (Arm64.pageAlignUp rb.x1.toNat) 0#8) ∗
         anonRange base (Arm64.pageAlignUp rb.x1.toNat) ∗ R) post) :
    Reaches onExit pc
      (ctx ∗ regsOwn rb ∗ physMem (Arm64.pageAlignUp rb.x1.toNat) ∗ vaSlots 2 ∗ R) post :=
  Reaches.step_sys_mmap_anon_rw_zero_in_ctx hcode halign hnr
    (by rw [hlen]; decide) (by rw [hlen]; decide) hprot (Or.inl hflags) hoff0 hcont

/-- Positive test (`A21`): `elfRunsTo_oomTrue_of_budgeted` lifts a budgeted `oom = False`
    `ElfRunsTo` theorem to universal `oom = True` with zero explicit `physMemAvail`-invariance proofs. -/
theorem a21_elfRunsTo_oomTrue_of_budgeted_test
    (elfBytes : List (BitVec 8))
    (hbud : ElfRunsTo elfBytes
      (fun inputs => inputs.Valid ∧ 8192 + 4 * inputs.stdin.length ≤ inputs.init.physMemAvail)
      (fun inputs out => out.exitCode = 0#64 ∧ out.stdout = inputs.stdin)
      (fun _ _ => False) Program.pureMem) :
    ElfRunsTo elfBytes (fun inputs => inputs.Valid)
      (fun inputs out => out.exitCode = 0#64 ∧ out.stdout = inputs.stdin)
      (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfRunsTo_oomTrue_of_budgeted (fun inputs => 8192 + 4 * inputs.stdin.length) hbud

-- Negative test (`A21`, `#guard_msgs`): `elfRunsTo_oomTrue_of_budgeted`'s default `hpre_shift`
-- rightly rejects a precondition `pre` that smuggles in a `physMemAvail` dependence.
/--
error: could not synthesize default value for parameter 'hpre_shift' using tactics
---
error: Type mismatch: After simplification, term
  h
 has type
  inputs.init.physMemAvail = 0
but is expected to have type
  m = 0
-/
#guard_msgs in
example (elfBytes : List (BitVec 8))
    (hbud : ElfRunsTo elfBytes
      (fun inputs => inputs.init.physMemAvail = 0 ∧ 4096 ≤ inputs.init.physMemAvail)
      (fun inputs out => out.exitCode = 0#64 ∧ out.stdout = inputs.stdin)
      (fun _ _ => False) Program.pureMem) :
    ElfRunsTo elfBytes (fun inputs => inputs.init.physMemAvail = 0)
      (fun inputs out => out.exitCode = 0#64 ∧ out.stdout = inputs.stdin)
      (fun _ _ => True) Program.pureMem :=
  AtomSep.Process.elfRunsTo_oomTrue_of_budgeted (fun _ => 4096) hbud

/-! ## Signal Disposition Ownership (`sigActionsOwn`) Regression Tests -/

@[expose] def wave0RtSigactionId : AtomId := { unit := "wave0_test.o", idx := 7 }

@[expose] def wave0RtSigactionAtom : CodeAtom :=
  { id := wave0RtSigactionId
    align := 4
    bytes := wordsToBytes [
      0xd2800040#32, -- 0x00: mov x0, #2         (SIGINT = 2)
      0xd2800103#32, -- 0x04: mov x3, #8         (sigsetsize = 8)
      0xd28010c8#32, -- 0x08: mov x8, #134       (SYS_RT_SIGACTION)
      0xd4000001#32, -- 0x0c: svc #0             (offset 12: set + save old at x2)
      0xd2800040#32, -- 0x10: mov x0, #2         (SIGINT = 2)
      0xd2800001#32, -- 0x14: mov x1, #0         (act = NULL)
      0xaa0403e2#32, -- 0x18: mov x2, x4         (oldact = rb0.x4)
      0xd4000001#32, -- 0x1c: svc #0             (offset 28: query new action into x4)
      0xd65f03c0#32  -- 0x20: ret                (offset 32)
    ] }

/-- Positive test: `step_sys_rt_sigaction_set_old_in_ctx` followed by
    `step_sys_rt_sigaction_query_old_own_in_ctx` updates `sigActionsOwn`, writes the prior
    disposition bytes to `rb0.x2`, and reads back the installed `evalRtSigactionUpdate actBs`
    disposition bytes into `rb0.x4`. -/
theorem wave0_rt_sigaction_set_and_query_own
    (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (rb0 : MachineRegs)
    (acts : BitVec 32 → SigAction) (dq : Dfrac) (actBs : List (BitVec 8))
    (hact_ne : rb0.x1 ≠ 0#64)
    (hact_nowrap : rb0.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet 2#32 actBs)
    (hold1_ne : rb0.x2 ≠ 0#64)
    (hold1_nowrap : rb0.x2.toNat + 32 ≤ 2 ^ 64)
    (hold2_ne : rb0.x4 ≠ 0#64)
    (hold2_nowrap : rb0.x4.toNat + 32 ≤ 2 ^ 64) :
    Reaches onExit (pl.atomAddr wave0RtSigactionAtom.id)
      (CodeAtomLoaded wave0RtSigactionAtom pl ∗
        regsOwn rb0 ∗
        sigActionsOwn acts ∗
        ptsTo rb0.x1 dq actBs ∗
        ptsToUninit rb0.x2 32 ∗
        ptsToUninit rb0.x4 32)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          sigActionsOwn (updateSigActions acts 2#32 (evalRtSigactionUpdate actBs)) ∗
          ptsTo rb0.x1 dq actBs ∗
          ptsTo rb0.x2 .full (SigAction.toBytes (acts 2#32)) ∗
          ptsTo rb0.x4 .full (SigAction.toBytes (evalRtSigactionUpdate actBs)) ∗
          ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  -- At offset 12 (`svc #0` for `SYS_RT_SIGACTION` set + save old at `rb0.x2`)
  refine with_atom_svc_word wave0RtSigactionAtom 12 fun hcode1 halign1 => ?_
  apply Reaches.step_sys_rt_sigaction_set_old_in_ctx hcode1 halign1
  · rfl
  · exact hact_ne
  · exact hact_nowrap
  · exact hvalid
  · exact hold1_ne
  · exact hold1_nowrap
  · rfl
  dsimp only
  rw [show BitVec.truncate 32 2#64 = 2#32 from rfl, atomAddr_add_off_add4]
  sym_steps
  -- At offset 28 (`svc #0` for `SYS_RT_SIGACTION` query into `rb0.x4`)
  refine with_atom_svc_word wave0RtSigactionAtom 28 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded wave0RtSigactionAtom pl ∗
        regsOwn _ ∗ sigActionsOwn (updateSigActions acts 2#32 (evalRtSigactionUpdate actBs)) ∗
          ptsTo rb0.x1 dq actBs ∗ ptsTo rb0.x2 .full (SigAction.toBytes (acts 2#32)) ∗
          ptsToUninit rb0.x4 32) =
      (CodeAtomLoaded wave0RtSigactionAtom pl ∗
        regsOwn _ ∗ sigActionsOwn (updateSigActions acts 2#32 (evalRtSigactionUpdate actBs)) ∗
          ptsToUninit rb0.x4 32 ∗
          (ptsTo rb0.x1 dq actBs ∗ ptsTo rb0.x2 .full (SigAction.toBytes (acts 2#32)))) by ac_rfl]
  apply Reaches.step_sys_rt_sigaction_query_old_own_in_ctx hcode2 halign2
  · rfl
  · rfl
  · dsimp; decide
  · rfl
  · exact hold2_ne
  · exact hold2_nowrap
  · rfl
  dsimp only
  rw [show BitVec.truncate 32 2#64 = 2#32 from rfl, updateSigActions_self, atomAddr_add_off_add4]
  sym_steps
  sym_ret

/-- Positive test: `sigActionsOwn` is exclusive (`sigActionsOwn_disjoint`). -/
theorem sigActionsOwn_disjoint_test (a1 a2 : BitVec 32 → SigAction) :
    (sigActionsOwn a1 ∗ sigActionsOwn a2) ⊢ ⌜False⌝ :=
  sigActionsOwn_disjoint

-- Negative sealing test (`#guard_msgs`): `sigActionsOwn` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `sigActionsOwn` in
  sigActionsOwn acts = sigActionsOwn acts
-/
#guard_msgs in
example (acts : BitVec 32 → SigAction) :
    sigActionsOwn acts = sigActionsOwn acts := by
  unfold sigActionsOwn

-- Negative exclusivity test (`#guard_msgs`): `sigActionsOwn` cannot be duplicated by `sep_cancel`.
/--
error: unsolved goals
acts : BitVec 32 → SigAction
P : SepProp
⊢ emp ⊢ sigActionsOwn acts
-/
#guard_msgs in
example (acts : BitVec 32 → SigAction) (P : SepProp) :
    (sigActionsOwn acts ∗ P) ⊢ (sigActionsOwn acts ∗ sigActionsOwn acts ∗ P) := by
  sep_cancel

-- Negative missing-ownership test (`#guard_msgs`): `step_sys_rt_sigaction_set_null_in_ctx`
-- cannot frame its spatial precondition when `sigActionsOwn` is missing from context.
/--
error: unsolved goals
ctx : SepProp
inst✝ : SepPersistent ctx
rb : MachineRegs
acts : BitVec 32 → SigAction
dq : Dfrac
actBs : List (BitVec 8)
⊢ ctx ⊢ sigActionsOwn acts
-/
#guard_msgs in
example (ctx : SepProp) [SepPersistent ctx] (rb : MachineRegs)
    (acts : BitVec 32 → SigAction) (dq : Dfrac) (actBs : List (BitVec 8)) :
    (ctx ∗ regsOwn rb ∗ ptsTo rb.x1 dq actBs) ⊢
      (ctx ∗ regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo rb.x1 dq actBs) := by
  sep_cancel

/-! ## 5. `vmaToken` `mmap` -> `munmap` VA-Slot Replenishment Tests -/

/-- Positive test: `vmaToken addr 0` simplifies to `emp` (used for nested `mapPages = 0` groups). -/
theorem wave0_vmaToken_zero_eq_emp (addr : BitVec 64) : vmaToken addr 0 = emp := by
  simp

@[expose] def wave0VmaReplenishId : AtomId := { unit := "wave0_test.o", idx := 8 }

@[expose] def wave0VmaReplenishAtom : CodeAtom :=
  { id := wave0VmaReplenishId
    align := 4
    bytes := wordsToBytes [
      0xd2800000#32, -- 0x00: mov x0, #0
      0xd2820001#32, -- 0x04: mov x1, #4096
      0xd2800062#32, -- 0x08: mov x2, #3          (PROT_READ | PROT_WRITE)
      0xd2800443#32, -- 0x0c: mov x3, #0x22       (MAP_PRIVATE | MAP_ANONYMOUS)
      0xd2800005#32, -- 0x10: mov x5, #0
      0xd2801bc8#32, -- 0x14: mov x8, #222        (SYS_mmap)
      0xd4000001#32, -- 0x18: svc #0              (offset 24: mints vmaToken base 4096)
      0xd2820001#32, -- 0x1c: mov x1, #4096
      0xd2801ae8#32, -- 0x20: mov x8, #215        (SYS_munmap)
      0xd4000001#32, -- 0x24: svc #0              (offset 36: redeems vmaToken -> vaSlots 2)
      0xd65f03c0#32  -- 0x28: ret
    ] }

/-- Positive test: `step_sys_mmap_anon_rw_vma_in_ctx` followed by `step_sys_munmap_vma_in_ctx`
    executes an anonymous `mmap` + `munmap` cycle starting with **only** `vaSlots 2` and ending
    with `physMem 4096 ∗ vaSlots 2` completely replenished (`0` net `vaSlots` consumed). -/
theorem wave0_vmaToken_mmap_munmap_replenish
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) :
    Reaches onExit (pl.atomAddr wave0VmaReplenishAtom.id)
      (CodeAtomLoaded wave0VmaReplenishAtom pl ∗
        regsOwn rb0 ∗
        physMem 4096 ∗
        vaSlots 2)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          physMem 4096 ∗
          vaSlots 2 ∗
          ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  refine with_atom_svc_word wave0VmaReplenishAtom 24 fun hcode1 halign1 => ?_
  rw [show (CodeAtomLoaded wave0VmaReplenishAtom pl ∗ regsOwn _ ∗ physMem 4096 ∗ vaSlots 2) =
      (CodeAtomLoaded wave0VmaReplenishAtom pl ∗ regsOwn _ ∗
        physMem (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗ vaSlots 2 ∗ emp) by
    have hp : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
    rw [hp, sepConj_emp]]
  apply Reaches.step_sys_mmap_anon_rw_vma_in_ctx hcode1 halign1
  · rfl
  · dsimp; decide
  · dsimp; decide
  · rfl
  · exact Or.inl rfl
  · rfl
  intro base _ hpg hlim
  have hp4096 : Arm64.pageAlignUp (4096#64 : BitVec 64).toNat = 4096 := by decide
  dsimp only at hlim ⊢
  rw [hp4096] at hlim
  rw [hp4096, sepConj_emp, atomAddr_add_off_add4]
  sym_steps
  refine with_atom_svc_word wave0VmaReplenishAtom 36 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded wave0VmaReplenishAtom pl ∗ regsOwn _ ∗
        ptsToUninit base 4096 ∗ anonRange base 4096 ∗ vmaToken base 4096) =
      (CodeAtomLoaded wave0VmaReplenishAtom pl ∗ regsOwn _ ∗
        ptsToUninit base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
        vmaToken base (Arm64.pageAlignUp (4096#64 : BitVec 64).toNat) ∗
        anonRange base 4096) by
    rw [hp4096]; ac_rfl]
  apply Reaches.step_sys_munmap_vma_in_ctx hcode2 halign2
  · rfl
  · exact hpg
  · dsimp; decide
  · dsimp only; rw [hp4096]; exact hlim
  · dsimp only; rw [hp4096]; exact MunmapRegion.uninit base 4096 (by decide)
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

-- Negative sealing test (`#guard_msgs`): `vmaToken` is module-sealed.
/--
error: Tactic `unfold` failed to unfold `vmaToken` in
  vmaToken addr 4096 = vmaToken addr 4096
-/
#guard_msgs in
example (addr : BitVec 64) :
    vmaToken addr 4096 = vmaToken addr 4096 := by
  unfold vmaToken

-- Negative missing-ownership test (`#guard_msgs`): `vmaToken` cannot be synthesized out of thin air.
/--
error: unsolved goals
ctx : SepProp
inst✝ : SepPersistent ctx
rb : MachineRegs
⊢ ctx ⊢ vmaToken rb.x0 4096
-/
#guard_msgs in
example (ctx : SepProp) [SepPersistent ctx] (rb : MachineRegs) :
    (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x0 4096) ⊢
      (ctx ∗ regsOwn rb ∗ ptsToUninit rb.x0 4096 ∗ vmaToken rb.x0 4096) := by
  sep_cancel

/-! ## 7. `sigMaskOwn`, `sigPendingOwn`, and Blocked `SIGABRT` Queue + Delivery (`D1.A`) -/

theorem wave0_sigMaskOwn_disjoint (m1 m2 : BitVec 64) :
    (sigMaskOwn m1 ∗ sigMaskOwn m2) ⊢ ⌜False⌝ :=
  sigMaskOwn_disjoint

theorem wave0_sigPendingOwn_disjoint (p1 p2 : BitVec 64) :
    (sigPendingOwn p1 ∗ sigPendingOwn p2) ⊢ ⌜False⌝ :=
  sigPendingOwn_disjoint

@[expose] def wave0RaiseSigabrtId : AtomId := { unit := "wave0_test.o", idx := 9 }

@[expose] def wave0RaiseSigabrtAtom : CodeAtom :=
  { id := wave0RaiseSigabrtId
    align := 4
    bytes := wordsToBytes [
      0xd2800000#32, -- 0x00: mov x0, #0           (SIG_BLOCK)
      0xd2800103#32, -- 0x04: mov x3, #8           (sigsetsize = 8)
      0xd28010e8#32, -- 0x08: mov x8, #135         (SYS_rt_sigprocmask)
      0xd4000001#32, -- 0x0c: svc #0               (offset 12: block SIGABRT, save old mask to x2)
      0xd2800020#32, -- 0x10: mov x0, #1           (tid = 1)
      0xd28000c1#32, -- 0x14: mov x1, #6           (LINUX_SIGABRT)
      0xd2801048#32, -- 0x18: mov x8, #130         (SYS_tkill)
      0xd4000001#32, -- 0x1c: svc #0               (offset 28: queue pending SIGABRT)
      0xd2800040#32, -- 0x20: mov x0, #2           (SIG_SETMASK)
      0x91000041#32, -- 0x24: add x1, x2, #0       (set = oldPtr)
      0xd2800002#32, -- 0x28: mov x2, #0           (oldset = NULL)
      0xd2800103#32, -- 0x2c: mov x3, #8           (sigsetsize = 8)
      0xd28010e8#32, -- 0x30: mov x8, #135         (SYS_rt_sigprocmask)
      0xd4000001#32  -- 0x34: svc #0               (offset 52: unblock & deliver .Signaled 6#7)
    ] }

/-- Positive test: musl `raise(SIGABRT)` sequence (`rt_sigprocmask(SIG_BLOCK, &SIGABRT_BIT, oldPtr, 8)`
    -> `tkill(1, SIGABRT)` blocked -> `rt_sigprocmask(SIG_SETMASK, oldPtr, 0, 8)`) terminates with
    `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`) and postcondition `fun _ => ⌜False⌝`. -/
theorem wave0_blocked_sigabrt_queue_and_deliver
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs)
    (acts : BitVec 32 → SigAction) (dqSet dqFs : Dfrac)
    (outBytes errBytes : List (BitVec 8)) (entries : FsPath → Option FsEntry)
    (hset_ne : rb0.x1 ≠ 0#64) (hold_ne : rb0.x2 ≠ 0#64)
    (hdfl : (acts Arm64.LINUX_SIGABRT).handler = Arm64.SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit (pl.atomAddr wave0RaiseSigabrtAtom.id)
      (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn rb0 ∗
        sigActionsOwn acts ∗
        sigMaskOwn 0#64 ∗
        sigPendingOwn 0#64 ∗
        ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗
        ptsToUninit rb0.x2 8 ∗
        stdoutStream outBytes ∗
        stderrStream errBytes ∗
        fsEntries dqFs entries)
      (fun _ => ⌜False⌝) := by
  sym_steps
  refine with_atom_svc_word wave0RaiseSigabrtAtom 12 fun hcode1 halign1 => ?_
  rw [show (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
        ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗ ptsToUninit rb0.x2 8 ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries) =
      (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ sigMaskOwn 0#64 ∗ sigPendingOwn 0#64 ∗
        ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗ ptsToUninit rb0.x2 8 ∗
        (sigActionsOwn acts ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) by ac_rfl]
  apply Reaches.step_sys_rt_sigprocmask_set_mask_old_zero_in_ctx hcode1 halign1
  · rfl
  · exact Or.inl rfl
  · exact hset_ne
  · decide
  · exact hold_ne
  · rfl
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  refine with_atom_svc_word wave0RaiseSigabrtAtom 28 fun hcode2 halign2 => ?_
  rw [show (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ sigMaskOwn _ ∗ sigPendingOwn 0#64 ∗
        ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗
        ptsTo rb0.x2 .full (Arm64.leBytes64 0#64) ∗
        (sigActionsOwn acts ∗ stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) =
      (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ sigActionsOwn acts ∗ sigMaskOwn _ ∗ sigPendingOwn 0#64 ∗
        (ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗
         ptsTo rb0.x2 .full (Arm64.leBytes64 0#64) ∗
         stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) by ac_rfl]
  apply Reaches.step_sys_tkill_sigabrt_blocked_in_ctx hcode2 halign2
  · rfl
  · rfl
  · rfl
  · exact hdfl
  · decide
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  refine with_atom_svc_word wave0RaiseSigabrtAtom 52 fun hcode3 halign3 => ?_
  rw [show (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ sigActionsOwn acts ∗ sigMaskOwn _ ∗ sigPendingOwn _ ∗
        (ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT) ∗
         ptsTo rb0.x2 .full (Arm64.leBytes64 0#64) ∗
         stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries)) =
      (CodeAtomLoaded wave0RaiseSigabrtAtom pl ∗
        regsOwn _ ∗ ptsTo rb0.x2 .full (Arm64.leBytes64 0#64) ∗ sigActionsOwn acts ∗
        sigMaskOwn _ ∗ sigPendingOwn _ ∗
        stdoutStream outBytes ∗ stderrStream errBytes ∗ fsEntries dqFs entries ∗
        ptsTo rb0.x1 dqSet (Arm64.leBytes64 Arm64.SIGABRT_BIT)) by ac_rfl]
  apply Reaches.step_sys_rt_sigprocmask_deliver_sigabrt_in_ctx (fun _ => ⌜False⌝) hcode3 halign3
  · rfl
  · exact Or.inr (Or.inr rfl)
  · exact hold_ne
  · decide
  · rfl
  · rfl
  · dsimp only; decide
  · exact hdfl
  · exact hexit

-- Negative sealing tests (`#guard_msgs`): `sigMaskOwn` and `sigPendingOwn` are module-sealed.
/--
error: Tactic `unfold` failed to unfold `sigMaskOwn` in
  sigMaskOwn 0#64 = sigMaskOwn 0#64
-/
#guard_msgs in
example : sigMaskOwn 0#64 = sigMaskOwn 0#64 := by
  unfold sigMaskOwn

/--
error: Tactic `unfold` failed to unfold `sigPendingOwn` in
  sigPendingOwn 0#64 = sigPendingOwn 0#64
-/
#guard_msgs in
example : sigPendingOwn 0#64 = sigPendingOwn 0#64 := by
  unfold sigPendingOwn

-- Negative missing-ownership / non-duplicability tests (`#guard_msgs`).
/--
error: unsolved goals
ctx : SepProp
inst✝ : SepPersistent ctx
rb : MachineRegs
⊢ ctx ⊢ sigMaskOwn 0#64
-/
#guard_msgs in
example (ctx : SepProp) [SepPersistent ctx] (rb : MachineRegs) :
    (ctx ∗ regsOwn rb) ⊢ (ctx ∗ regsOwn rb ∗ sigMaskOwn 0#64) := by
  sep_cancel

/--
error: unsolved goals
m : BitVec 64
⊢ emp ⊢ sigPendingOwn m
-/
#guard_msgs in
example (m : BitVec 64) :
    sigPendingOwn m ⊢ (sigPendingOwn m ∗ sigPendingOwn m) := by
  sep_cancel

/-! ## 8. Zero-Length `SYS_getrandom` (`count = 0`) Probe Regression Tests -/

@[expose] def wave0GetrandomZeroId : AtomId := { unit := "wave0_test.o", idx := 10 }

@[expose] def wave0GetrandomZeroAtom : CodeAtom :=
  { id := wave0GetrandomZeroId
    align := 4
    bytes := wordsToBytes [
      0xd2800020#32, -- 0x00: mov x0, #1           (non-null sentinel <= USER_VA_LIMIT)
      0xd2800001#32, -- 0x04: mov x1, #0           (count = 0)
      0xd2800002#32, -- 0x08: mov x2, #0           (flags = 0)
      0xd28022c8#32, -- 0x0c: mov x8, #278         (SYS_getrandom)
      0xd4000001#32, -- 0x10: svc #0               (offset 16: returns 0 without memory/oracle)
      0xd65f03c0#32  -- 0x14: ret
    ] }

/-- Positive test: `step_sys_getrandom_zero_in_ctx` steps `syscall(SYS_getrandom, 1, 0, 0)` using
    only `regsOwn` (without `ptsTo`/`ptsToUninit`), returning `0#64` in `x0` and preserving any
    framed separation-logic assertion `R` untouched. -/
theorem wave0_getrandom_zero_probe
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (rb0 : MachineRegs) (R : SepProp) :
    Reaches onExit (pl.atomAddr wave0GetrandomZeroAtom.id)
      (CodeAtomLoaded wave0GetrandomZeroAtom pl ∗
        regsOwn rb0 ∗
        R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗
        ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗
          R ∗
          ⌜rb'.x0 = 0#64⌝) := by
  sym_steps
  refine with_atom_svc_word wave0GetrandomZeroAtom 16 fun hcode halign => ?_
  apply Reaches.step_sys_getrandom_zero_in_ctx hcode halign (hva := by dsimp only; decide)
  · rfl
  · dsimp only; decide
  · dsimp only; decide
  · rfl
  dsimp only
  rw [atomAddr_add_off_add4]
  sym_steps
  sym_ret

/-- Positive test: direct `Reaches.step_sys_getrandom_zero` surface with `GRND_NONBLOCK` and
    zero memory/oracle ownership. -/
theorem wave0_step_sys_getrandom_zero_surface
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb : MachineRegs)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags : rb.x2.truncate 32 = GRND_NONBLOCK)
    (hcnt0 : rb.x1 = 0#64)
    (hva : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit pc
      (codeAt pc (Arm64.leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  Reaches.step_sys_getrandom_zero halign hnr
    (by rw [hflags]; decide) (by rw [hflags]; decide) hcnt0 hva

-- Negative test (`#guard_msgs`): `step_sys_getrandom_zero` enforces `rb.x0.toNat ≤ USER_VA_LIMIT`
-- (`import_ubuf` / `access_ok` check even when `count = 0`) and refuses unconstrained `rb.x0`.
/--
error: could not synthesize default value for parameter 'hva' using tactics
---
error: omega could not prove the goal:
a possible counterexample may satisfy the constraints
  c ≥ 0
  0 ≤ b ≤ 18446744073709551615
  b - c ≥ 1
  0 ≤ a ≤ 4611686018427387903
where
 a := ↑pc.toNat / 4
 b := ↑rb.x0.toNat
 c := ↑USER_VA_LIMIT
-/
#guard_msgs in
example (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (rb : MachineRegs)
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_GETRANDOM)
    (hmask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hexcl : rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcnt0 : rb.x1 = 0#64) :
    Reaches onExit pc
      (codeAt pc (Arm64.leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  Reaches.step_sys_getrandom_zero halign hnr hmask hexcl hcnt0

/-- Positive test: `Reaches.step_sys_mprotect_rx_in_ctx` succeeds on persistent `codeAt` with
    `MMAP_PROT_RX` (`PROT_READ | PROT_EXEC`) without consuming `physMem`. -/
theorem wave0_step_sys_mprotect_rx_in_ctx_surface
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (ctx R : SepProp) [SepPersistent ctx]
    (rb : MachineRegs) (bs : List (BitVec 8)) (post : BitVec 64 → SepProp)
    (hcode : ctx ⊢ codeAt pc (Arm64.leBytes32 svc0InstrWord))
    (hrx : ctx ⊢ codeAt rb.x0 bs)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = Arm64.pageAlignUp rb.x1.toNat)
    (hcont : Reaches onExit (pc + 4#64) (ctx ∗ regsOwn { rb with x0 := 0#64 } ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ R) post :=
  Reaches.step_sys_mprotect_rx_in_ctx hcode hrx halign hnr hprot hpg hlim hbs_len hcont

end AtomSep.Testing
