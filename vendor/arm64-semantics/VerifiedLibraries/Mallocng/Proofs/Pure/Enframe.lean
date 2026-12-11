/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure
public import VerifiedLibraries.Mallocng.Proofs.Pure.Constants
public import VerifiedLibraries.Mallocng.Proofs.Pure.SizeClass

/-!
# Pure `enframe` In-Band Header/Footer & Budget Arithmetic (`VerifiedLibraries.Mallocng.Proofs.Pure.Enframe`)

Pure byte-layout definitions and round-trip lemmas for `mallocng`'s in-band slot framing (`enframe`),
canary bytes (`[p - 4] = 0`, `[p + reqSize] = 0`, `[slotEnd] = 0`), cycling-offset masking, and
physical-memory / `vaSlots` budget accounting across `malloc`, `realloc`, and `free`.

Imports **only** `ProofLib.Pure` and `VerifiedLibraries.Mallocng.Proofs.Pure.*`
(`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Pure

/-- Upper 3-bit tag (`hdr >>> 5`) stored in `[p - 3]` for remaining slack `remSlack = slotEnd - (p + reqSize)`:
    - `0` when `remSlack = 0`,
    - `remSlack` (`1..4`) when `1 ≤ remSlack ≤ 4`,
    - `5` (`0xa0 >>> 5`) when `5 ≤ remSlack`. -/
def ibHdrTag5 (remSlack : Nat) : Nat :=
  if remSlack == 0 then 0
  else if remSlack ≤ 4 then remSlack
  else 5

/-- Exact `[p - 3]` byte for an active user allocation at slot `idx < 32` with `remSlack` slack bytes. -/
def ibHdrByte (idx remSlack : Nat) : BitVec 8 :=
  BitVec.ofNat 8 ((idx % 32) ||| (ibHdrTag5 remSlack <<< 5))

/-- Exact 4-byte IB header `[p - 4 .. p)` immediately preceding user pointer `p`:
    `[0#8, ibHdrByte idx remSlack, lo(offset16), hi(offset16)]`. -/
def ibHeaderBytes (idx remSlack offset16 : Nat) : List (BitVec 8) :=
  [0#8, ibHdrByte idx remSlack] ++ Arm64.leBytes16 (BitVec.ofNat 16 offset16)

@[simp] theorem ibHeaderBytes_length (idx remSlack offset16 : Nat) :
    (ibHeaderBytes idx remSlack offset16).length = 4 := rfl

theorem ibHdrByte_idx {idx remSlack : Nat} (hidx : idx < 32) :
    (ibHdrByte idx remSlack &&& 0x1f#8).toNat = idx := by
  have htag : ibHdrTag5 remSlack < 8 := by
    unfold ibHdrTag5
    by_cases h0 : remSlack == 0
    · simp [h0]
    · by_cases h4 : remSlack ≤ 4
      · simp [h0, h4]; omega
      · simp [h0, h4]
  unfold ibHdrByte
  revert hidx htag
  generalize ibHdrTag5 remSlack = t
  intro hidx ht
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      ((BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5))) &&& 0x1f#8).toNat = i.val := by
    decide
  exact hfin ⟨idx, hidx⟩ ⟨t, ht⟩

theorem ibHdrByte_shr5 {idx remSlack : Nat} (hidx : idx < 32) :
    (ibHdrByte idx remSlack >>> 5).toNat = ibHdrTag5 remSlack := by
  have htag : ibHdrTag5 remSlack < 8 := by
    unfold ibHdrTag5
    by_cases h0 : remSlack == 0
    · simp [h0]
    · by_cases h4 : remSlack ≤ 4
      · simp [h0, h4]; omega
      · simp [h0, h4]
  unfold ibHdrByte
  revert hidx htag
  generalize ibHdrTag5 remSlack = t
  intro hidx ht
  have hfin : ∀ (i : Fin 32) (j : Fin 8),
      ((BitVec.ofNat 8 ((i.val % 32) ||| (j.val <<< 5))) >>> 5).toNat = j.val := by
    decide
  exact hfin ⟨idx, hidx⟩ ⟨t, ht⟩

/-- Page length `((n + 0x1013) &&& ~0xfff)` allocated by `__libc_malloc_impl` and `__libc_realloc`
    for an individual `mmap` (`sc = 63`) request of size `n` (with `offBytes = 16 * off` prefix). -/
def mmapAllocPageBytes (n : Nat) (offBytes : Nat := 0) : Nat :=
  Arm64.Process.pageAlignUp (n + offBytes + 20)

theorem mmapAllocPageBytes_mod_page (n offBytes : Nat) :
    mmapAllocPageBytes n offBytes % 4096 = 0 := by
  unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

theorem mmapAllocPageBytes_ge (n offBytes : Nat) :
    n + offBytes + 20 ≤ mmapAllocPageBytes n offBytes := by
  unfold mmapAllocPageBytes
  exact AtomSep.Pure.le_pageAlignUp (n + offBytes + 20)

theorem mmapAllocPageBytes_slack_lt_page (n offBytes : Nat) :
    mmapAllocPageBytes n offBytes - (n + offBytes + 20) < 4096 := by
  unfold mmapAllocPageBytes Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

/-- Pure model of the power-of-two mask reduction on `off` (`0 ≤ off < 256`) in `enframe`
    when `maxOff < off` (`__libc_malloc_impl+0x398..+0x3b8`):
    ```
    m := maxOff ||| (maxSlack >>> 5)
    m := m ||| (m >>> 2)
    m := m ||| (m >>> 4)
    off1 := off &&& m
    off' := if maxOff < off1 then off1 + ~~~maxOff else off1   -- i.e. `off1 - maxOff - 1` in 32-bit
    ``` -/
def reduceCyclingOff (maxSlack : Nat) (off : BitVec 8) : Nat :=
  let maxOff := maxSlack / 16
  if off.toNat ≤ maxOff then
    off.toNat
  else
    let m : Nat := (maxOff ||| (maxSlack / 32)) % 256
    let m := m ||| (m / 4)
    let m := m ||| (m / 16)
    let off1 := off.toNat &&& m
    if maxOff < off1 then off1 - (maxOff + 1) else off1

private def cyclingMask8 (maxOff : Nat) : Nat :=
  let m : Nat := (maxOff ||| (maxOff / 2)) % 256
  let m := m ||| (m / 4)
  m ||| (m / 16)

private theorem cyclingMask8_bound_16x16 (hi lo : Fin 16) :
    cyclingMask8 (hi.val * 16 + lo.val) < 2 * (hi.val * 16 + lo.val + 1) := by
  revert hi lo; decide

private theorem cyclingMask8_bound {k : Nat} (hk : k < 256) :
    cyclingMask8 k < 2 * (k + 1) := by
  have h := cyclingMask8_bound_16x16 ⟨k / 16, by omega⟩ ⟨k % 16, by omega⟩
  dsimp only at h
  have heq : (k / 16) * 16 + k % 16 = k := by omega
  rwa [heq] at h

theorem reduceCyclingOff_le_maxOff (maxSlack : Nat) (off : BitVec 8) :
    reduceCyclingOff maxSlack off ≤ maxSlack / 16 := by
  unfold reduceCyclingOff
  have hoff : off.toNat < 256 := off.isLt
  by_cases hle : off.toNat ≤ maxSlack / 16
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    have hlt256 : maxSlack / 16 < 256 := by omega
    have hdiv32 : maxSlack / 32 = (maxSlack / 16) / 2 := by omega
    rw [hdiv32]
    change (let off1 := off.toNat &&& cyclingMask8 (maxSlack / 16)
      if maxSlack / 16 < off1 then off1 - (maxSlack / 16 + 1) else off1) ≤ maxSlack / 16
    dsimp only
    have hm := cyclingMask8_bound hlt256
    have hand : off.toNat &&& cyclingMask8 (maxSlack / 16) ≤ cyclingMask8 (maxSlack / 16) :=
      Nat.and_le_right
    split <;> omega

end VerifiedLibraries.Mallocng.Pure
end
