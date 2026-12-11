/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.FrcCli.Proofs.Pure
public import VerifiedLibraries.Mallocng

/-!
# Reusable `frc_codec` Interface (`VerifiedLibraries.FrcCli.Proofs.Iface`)

Defines the reusable separation-logic contract `frcCodecSpec` and typeclass/structure bundle
`FrcCCodecIface` for C library adapters linked against `VerifiedLibraries/FrcCli`:

```c
extern const size_t frc_max_out;
int frc_codec(int mode, const uint8_t *in, size_t in_len, size_t max_out,
              uint8_t **out, size_t *out_len);
```

## Design Notes
1. **Input buffer returned as `ptsToUninit inPtr inCap ∗ m.Block inPtr inCap`**:
   `main` immediately calls `free(in)` after `frc_codec` returns (before inspecting `rc`).
   Returning `ptsToUninit inPtr inCap` directly in `frcCodecSpec.post` avoids a redundant
   update in `main` while allowing both read-only adapters (via `m.reclaim_vec_prefix`) and
   scratch-mutating adapters.
2. **Output buffer cases on success (`rc == 0`)**:
   - Either `out_len = 0` and `*out = NULL` (`0#64`): `frc_write_all(NULL, 0)` is a no-op and
     `free(NULL)` is a no-op (`freeNullSpec`), emitting `[]` to `stdout`.
   - Or `*out = outPtr ≠ 0#64` backed by `m.Block outPtr outCap` (`outBytes.length ≤ outCap`,
     `outBytes.length ≤ maxOut < 2 ^ 63`): `frc_write_all(outPtr, out_len)` writes `outBytes`
     to `stdout`, and `main` reclaims `outPtr` via `m.reclaim_vec_prefix` + `free(outPtr)`.
3. **Rejection (`rc ≠ 0`)**:
   Allowed iff `rejectAllowed` holds (`¬ ValidEnc stdin` for decode, `¬ ValidMsg stdin` for encode),
   leaving `*out` and `*out_len` as `ptsToUninit` (`main` immediately returns `1` after `free(in)`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng

/-- Spatial postcondition on `*out` (`outSlot`) and `*out_len` (`outLenSlot`) when `frc_codec`
    succeeds (`w0 == 0#32`). Covers both `(*out = NULL, *out_len = 0)` and heap-allocated
    `*out = outPtr ≠ 0` (`0 ≤ outBytes.length ≤ outCap`, `outBytes.length ≤ maxOut`). -/
def FrcCodecSuccessPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (maxOut : Nat)
    (outSlot outLenSlot : BitVec 64)
    (acceptPred : List (BitVec 8) → Prop) : SepProp :=
  (⌜acceptPred []⌝ ∗
    ptsToU64 outSlot .full 0#64 ∗
    ptsToU64 outLenSlot .full 0#64) ∨ₛ
  (∃ₛ (outPtr : BitVec 64) (outBytes : List (BitVec 8)) (outCap : Nat),
    ⌜outPtr ≠ 0#64 ∧
      outBytes.length ≤ maxOut ∧
      maxOut < 2 ^ 63 ∧
      outBytes.length ≤ outCap ∧
      outPtr.toNat + outCap ≤ 2 ^ 64 ∧
      acceptPred outBytes⌝ ∗
    ptsToU64 outSlot .full outPtr ∗
    ptsToU64 outLenSlot .full (BitVec.ofNat 64 outBytes.length) ∗
    ptsTo outPtr .full outBytes ∗
    ptsToUninit (outPtr + BitVec.ofNat 64 outBytes.length) (outCap - outBytes.length) ∗
    m.Block outPtr outCap)

/-- AAPCS64 contract for `frc_codec(mode, in, in_len, max_out, &out, &out_len)`. -/
def frcCodecSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (mode : BitVec 32)
    (inPtr : BitVec 64) (inBytes : List (BitVec 8))
    (inCap maxOut codecPhys codecSlots sCodec : Nat)
    (acceptPred : List (BitVec 8) → Prop)
    (rejectAllowed : Prop) : AbiSpec where
  stackNeed := sCodec
  pre := fun rb =>
    ⌜rb.x0.truncate 32 = mode ∧
      rb.x1 = inPtr ∧
      rb.x2 = BitVec.ofNat 64 inBytes.length ∧
      rb.x3 = BitVec.ofNat 64 maxOut ∧
      inPtr ≠ 0#64 ∧
      inPtr.toNat % 16 = 0 ∧
      inBytes.length ≤ inCap ∧
      1 ≤ inCap ∧
      inCap ≤ Mallocng.Pure.MAX_MALLOC_REQ ∧
      inPtr.toNat + inCap ≤ 2 ^ 64 ∧
      rb.x4.toNat % 8 = 0 ∧ rb.x4.toNat + 8 ≤ 2 ^ 64 ∧
      rb.x5.toNat % 8 = 0 ∧ rb.x5.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsTo inPtr .full inBytes ∗
    ptsToUninit (inPtr + BitVec.ofNat 64 inBytes.length) (inCap - inBytes.length) ∗
    m.Block inPtr inCap ∗
    ptsToU64 rb.x4 .full 0#64 ∗
    ptsToU64 rb.x5 .full 0#64 ∗
    m.Heap codecPhys codecSlots
  post := fun rb rb' =>
    ∃ₛ (endPhys endSlots : Nat),
      ptsToUninit inPtr inCap ∗
      m.Block inPtr inCap ∗
      m.Heap endPhys endSlots ∗
      ((⌜rb'.x0.truncate 32 = 0#32⌝ ∗
          FrcCodecSuccessPost m maxOut rb.x4 rb.x5 acceptPred) ∨ₛ
        (⌜rb'.x0.truncate 32 ≠ 0#32 ∧ rejectAllowed⌝ ∗
          ptsToUninit rb.x4 8 ∗
          ptsToUninit rb.x5 8))

#derive_abi_frames frcCodecSpec

/-- Per-library verification obligation for a C `frc_codec` + `frc_max_out` adapter linked with
    `VerifiedLibraries/FrcCli`. Once discharged for a library (`miniz`, `c_timestamp`),
    `VerifiedLibraries.FrcCli` lifts it automatically to `Specs.Codec.CodecSpec.CodecStmt`. -/
structure FrcCCodecIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (maxIn maxOut : Nat) where
  /-- Persistent loaded code + rodata context for `frc_codec` and `frc_max_out`. -/
  Ctx : SepProp
  [ctx_persistent : SepPersistent Ctx]
  /-- `frc_max_out` holds `BitVec.ofNat 64 maxOut` in `.rodata` (8-byte aligned). -/
  maxOut_aligned : (pl.symAddr "frc_max_out").toNat % 8 = 0
  maxOut_bound : (pl.symAddr "frc_max_out").toNat + 8 ≤ 2 ^ 64
  maxOut_lt : maxOut < 2 ^ 63
  maxOut_loaded : Ctx ⊢ ptsToU64 (pl.symAddr "frc_max_out") .discarded (BitVec.ofNat 64 maxOut)
  /-- Worst-case stack bytes required by `frc_codec` (`≤ 1 MiB`, well inside Linux's `6 MiB` runtime floor). -/
  codecStackNeed : Nat
  codecStackNeed_le : codecStackNeed ≤ 1048576
  /-- Heap physical-byte and `mmap`-slot reserves required by `frc_codec` after `frc_read_all`. -/
  codecPhysNeed : Nat
  codecSlotsNeed : Nat
  /-- Relational output/rejection predicates for `mode = FRC_MODE_DECODE (0)` and `FRC_MODE_ENCODE (1)`. -/
  decodeAccept : List (BitVec 8) → List (BitVec 8) → Prop
  decodeReject : List (BitVec 8) → Prop
  encodeAccept : List (BitVec 8) → List (BitVec 8) → Prop
  encodeReject : List (BitVec 8) → Prop
  /-- Decode (`mode = 0#32`) contract for `frc_codec`. -/
  decode_ok : ∀ (m : MallocngIface onExit pl),
    HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
    ∀ (inPtr : BitVec 64) (inBytes : List (BitVec 8)) (inCap : Nat),
      inBytes.length ≤ maxIn →
      AbiCallOk onExit (pl.symAddr "frc_codec") (Ctx ∗ m.Ctx)
        (frcCodecSpec m 0#32 inPtr inBytes inCap maxOut codecPhysNeed codecSlotsNeed
          codecStackNeed (decodeAccept inBytes) (decodeReject inBytes))
  /-- Encode (`mode = 1#32`) contract for `frc_codec`. -/
  encode_ok : ∀ (m : MallocngIface onExit pl),
    HasBlockVaLimit m → m.reallocStackNeed ≤ 4960 →
    ∀ (inPtr : BitVec 64) (inBytes : List (BitVec 8)) (inCap : Nat),
      inBytes.length ≤ maxIn →
      AbiCallOk onExit (pl.symAddr "frc_codec") (Ctx ∗ m.Ctx)
        (frcCodecSpec m 1#32 inPtr inBytes inCap maxOut codecPhysNeed codecSlotsNeed
          codecStackNeed (encodeAccept inBytes) (encodeReject inBytes))

attribute [instance] FrcCCodecIface.ctx_persistent

end VerifiedLibraries.FrcCli

end
