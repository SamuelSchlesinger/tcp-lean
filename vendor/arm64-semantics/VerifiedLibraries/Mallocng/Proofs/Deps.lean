/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.VmaContracts

/-!
# `Mallocng` External Dependency Interface (`VerifiedLibraries.Mallocng.Proofs.Deps`)

Extends `VerifiedLibraries.MuslRust.MuslAllocDepsIface` with:
1. Zero-initialized anonymous `PROT_READ | PROT_WRITE` `mmap` (`mmapAnonRwZeroSpec`), matching Linux
   `MAP_ANONYMOUS` semantics relied upon by `mallocng` (`g->active_idx == 0` and `[slot - 4] == 0`
   canaries on newly mapped group pages).
2. Read-without-initializing over `ptsToUninit` (`read_uninit_in_ctx`), needed for C bitfield
   read-modify-write sequences (`ldr + bfi/and/orr + str`) on `m->flags` and `g->active_idx` and
   cycling-offset seed reads on newly carved nested-group slots.
3. Persistent `AuxvRandomCtx` capturing post-init `__libc` (`LibcPostInitCtx`), the auxiliary vector
   `encodeAuxvPairs pairs`, and the persistent 16-byte `AT_RANDOM` (`25`) buffer when present.
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`),
    producing Linux's zero-filled `ptsTo rb'.x0 .full (List.replicate pgLen 0#8)` pages. -/
abbrev mmapAnonRwZeroSpec : AbiSpec := VerifiedLibraries.MuslRust.mmapAnonRwZeroSpec

#derive_abi_frames mmapAnonRwZeroSpec

/-- Anonymous `PROT_READ | PROT_WRITE` `mmap(NULL, len, 3, 0x22 | 0x20022, -1, 0)` (`stackNeed := 64`),
    producing Linux's zero-filled `ptsTo rb'.x0 .full (List.replicate pgLen 0#8)` pages together
    with `vmaToken rb'.x0 pgLen`. -/
abbrev mmapAnonRwZeroVmaSpec : AbiSpec := VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpec

#derive_abi_frames mmapAnonRwZeroVmaSpec

/-- Persistent post-`__init_libc` context required by `mallocng`:
    - `LibcPostInitCtx libcAddr auxvPtr secureByte` (`need_locks = 0`, `auxv = auxvPtr`, `page_size = 4096`),
    - `ptsTo auxvPtr .discarded (encodeAuxvPairs pairs)` with non-zero tags,
    - `ptsTo randPtr .discarded rand16` (`rand16.length = 16`, `randPtr.toNat + 16 ≤ 2 ^ 64`)
      backing any `(25#64, randPtr)` (`AT_RANDOM`) entry in `pairs`. -/
def MallocngLibcAuxvCtx (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8 := 0#8) : SepProp :=
  ⌜(∀ p ∈ pairs, p.1 ≠ 0#64) ∧
    (∀ p ∈ pairs, p.1 = 25#64 → p.2 = randPtr) ∧
    auxvPtr.toNat + (pairs.length + 1) * 16 ≤ 2 ^ 64 ∧
    rand16.length = 16 ∧
    randPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  LibcPostInitCtx libcAddr auxvPtr secureByte ∗
  ptsTo auxvPtr .discarded (encodeAuxvPairs pairs) ∗
  ptsTo randPtr .discarded rand16

instance instSepPersistentMallocngLibcAuxvCtx
    (libcAddr auxvPtr : BitVec 64)
    (pairs : List (BitVec 64 × BitVec 64))
    (randPtr : BitVec 64) (rand16 : List (BitVec 8))
    (secureByte : BitVec 8) :
    SepPersistent (MallocngLibcAuxvCtx libcAddr auxvPtr pairs randPtr rand16 secureByte) := by
  unfold MallocngLibcAuxvCtx
  infer_instance

/-- External `MuslRust` + memory-model dependency bundle consumed by `VerifiedLibraries.Mallocng`. -/
structure MallocngDepsIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) extends
    MuslAllocVmaDepsIface onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

/-- Upgrade any `MuslAllocVmaDepsIface onExit pl` directly into a `MallocngDepsIface onExit pl`
    using `ProofLib`'s `AtomSep.Reaches.step_mem_read_uninit_in_ctx`. -/
def MallocngDepsIface.ofMuslAllocVmaDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIface onExit pl) : MallocngDepsIface onExit pl where
  toMuslAllocVmaDepsIface := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngDepsIface.ofMuslAllocVmaDeps_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocVmaDepsIface onExit pl) :
    (MallocngDepsIface.ofMuslAllocVmaDeps d).Ctx = d.Ctx := rfl

abbrev MallocngDepsIface.ofMuslAllocDeps := @MallocngDepsIface.ofMuslAllocVmaDeps

@[simp] theorem MallocngDepsIface.ofMuslAllocDeps_ctx {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (d : MuslAllocVmaDepsIface onExit pl) :
    (MallocngDepsIface.ofMuslAllocDeps d).Ctx = d.Ctx := rfl

abbrev mmapAnonRwZeroSpecAt (vg : VaGranularity) : AbiSpec :=
  VerifiedLibraries.MuslRust.mmapAnonRwZeroSpecAt vg

#derive_abi_frames mmapAnonRwZeroSpecAt

abbrev mmapAnonRwZeroVmaSpecAt (vg : VaGranularity) : AbiSpec :=
  VerifiedLibraries.MuslRust.mmapAnonRwZeroVmaSpecAt vg

#derive_abi_frames mmapAnonRwZeroVmaSpecAt

/-- Granularity-parameterized `MallocngDepsIface`. -/
structure MallocngDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends MuslAllocVmaDepsIfaceAt vg onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

def MallocngDepsIfaceAt.ofMuslAllocVmaDeps {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) : MallocngDepsIfaceAt vg onExit pl where
  toMuslAllocVmaDepsIfaceAt := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngDepsIfaceAt.ofMuslAllocVmaDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) :
    (MallocngDepsIfaceAt.ofMuslAllocVmaDeps d).Ctx = d.Ctx := rfl

abbrev MallocngDepsIfaceAt.ofMuslAllocDeps := @MallocngDepsIfaceAt.ofMuslAllocVmaDeps

@[simp] theorem MallocngDepsIfaceAt.ofMuslAllocDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocVmaDepsIfaceAt vg onExit pl) :
    (MallocngDepsIfaceAt.ofMuslAllocDeps d).Ctx = d.Ctx := rfl

/-- Non-`mremap` core subset of `MallocngDepsIfaceAt`, for binaries that omit `realloc`/`mremap`. -/
structure MallocngCoreDepsIfaceAt (vg : VaGranularity) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) extends MuslAllocCoreVmaDepsIfaceAt vg onExit pl where
  read_uninit_in_ctx :
    ∀ {pc nextPc : BitVec 64} {ctx R : SepProp} [SepPersistent ctx]
      {word : BitVec 32} {inst : Instr} {rb : MachineRegs}
      {addr : BitVec 64} (len : Nat) {post : BitVec 64 → SepProp},
      (ctx ⊢ codeAt pc (leBytes32 word)) →
      pc.toNat % 4 = 0 →
      Arm64.decode word = some inst →
      (∀ bs : List (BitVec 8), bs.length = len →
        ∃ rb' : MachineRegs,
          (∀ s : State,
            s.status = .Running →
            s.pc = pc →
            MachineRegs.ofState s = rb →
            s.mem.canRead addr len = true →
            s.mem.readBytes addr len = bs →
            (∀ (i : Nat) (hi : i < bs.length),
              s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) →
            let s' := execInstPure inst s
            s'.status = .Running ∧
            s'.pc = nextPc ∧
            MachineRegs.ofState s' = rb' ∧
            s'.mem = s.mem ∧
            s'.tpidrEl0 = s.tpidrEl0 ∧
            s'.brkStart = s.brkStart ∧
            s'.brk = s.brk ∧
            s'.physMemAvail = s.physMemAvail ∧
            s'.fs = s.fs ∧
            s'.trace = s.trace ∧
            s'.sigActions = s.sigActions ∧
            s'.sigAltStack = s.sigAltStack ∧
            s'.sigMask = s.sigMask ∧
            s'.sigPending = s.sigPending ∧
            s'.exclFails = s.exclFails) ∧
          Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsToUninit addr len ∗ R) post) →
      (inst ≠ .system false 0#16) →
      Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsToUninit addr len ∗ R) post

/-- Upgrade any `MuslAllocCoreVmaDepsIfaceAt vg onExit pl` into a `MallocngCoreDepsIfaceAt`. -/
def MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocCoreVmaDepsIfaceAt vg onExit pl) : MallocngCoreDepsIfaceAt vg onExit pl where
  toMuslAllocCoreVmaDepsIfaceAt := d
  read_uninit_in_ctx := @AtomSep.Reaches.step_mem_read_uninit_in_ctx onExit

@[simp] theorem MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MuslAllocCoreVmaDepsIfaceAt vg onExit pl) :
    (MallocngCoreDepsIfaceAt.ofMuslAllocCoreVmaDeps d).Ctx = d.Ctx := rfl

/-- Forget the `mremap` contracts to view any `MallocngDepsIfaceAt` as a `MallocngCoreDepsIfaceAt`. -/
def MallocngDepsIfaceAt.toCore {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MallocngDepsIfaceAt vg onExit pl) : MallocngCoreDepsIfaceAt vg onExit pl where
  toMuslAllocCoreVmaDepsIfaceAt := d.toMuslAllocVmaDepsIfaceAt.toCore
  read_uninit_in_ctx := d.read_uninit_in_ctx

@[simp] theorem MallocngDepsIfaceAt.toCore_ctx {vg : VaGranularity}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (d : MallocngDepsIfaceAt vg onExit pl) :
    d.toCore.Ctx = d.Ctx := rfl

end VerifiedLibraries.Mallocng
end
