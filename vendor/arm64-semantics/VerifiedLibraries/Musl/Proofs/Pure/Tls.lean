/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure TLS Layout & Syscall-Return Arithmetic (`VerifiedLibraries.Musl.Proofs.Pure.Tls`)

Pure 64-bit arithmetic lemmas for musl's `static_init_tls`, `__copy_tls`, and `__syscall_ret`:
1. `builtin_tls` layout bounds when `tls_size = 0xf0#64`, `tls_align = 8#64`, `tls_cnt = 0#64`
   (the zero-`PT_TLS` static C binary path): `td = mem + ((-0xc8#64 - mem) &&& 7#64)` and
   `dtv = mem + 0xe8#64` both lie strictly inside `[mem, mem + 0x150)` (`336` bytes) with
   non-overlapping `[td, td + 0xc8)` (`200`-byte `struct pthread`) and `[dtv, dtv + 8)`.
2. Linux negative-errno range check in `__syscall_ret` (`cmn x0, #0xfff; b.lo`), reduced to
   `BitVec` inequalities without expanding `2 ^ 64` in `omega`.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

@[expose] public section

namespace VerifiedLibraries.Musl.Pure

/-- Byte size of musl's `builtin_tls` array on AArch64 (`sizeof(builtin_tls) = 0x150 = 336`). -/
def builtinTlsBytes : Nat := 0x150

/-- Byte size of musl's AArch64 `struct __pthread` prefix (`sizeof(struct pthread) = 0xc8 = 200`). -/
def pthreadPrefixBytes : Nat := 0xc8

/-- Negative byte offset from `TPIDR_EL0` (`tp = td + 0xc8`) to `td->errno_val` (`tp - 0xa4 = td + 0x24`). -/
def errnoNegOffsetFromTp : BitVec 64 := 0xa4#64

/-- Alignment padding `(-0xc8#64 - mem) &&& 7#64` computed by `__copy_tls` for `tls_align = 8`. -/
def copyTlsPad8 (mem : BitVec 64) : BitVec 64 :=
  (-0xc8#64 - mem) &&& 7#64

/-- Thread-descriptor pointer `td` returned by `__copy_tls(mem)` when `tls_head = 0, tls_align = 8`. -/
def copyTlsTd8 (mem : BitVec 64) : BitVec 64 :=
  mem + copyTlsPad8 mem

/-- DTV slot address `mem + 0xf0 - 8 = mem + 0xe8` computed by `__copy_tls(mem)` when
    `tls_size = 0xf0, tls_cnt = 0`. -/
def copyTlsDtv8 (mem : BitVec 64) : BitVec 64 :=
  mem + 0xe8#64

theorem copyTlsPad8_toNat_lt (mem : BitVec 64) :
    (copyTlsPad8 mem).toNat < 8 := by
  unfold copyTlsPad8
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat < 2 ^ 3 := by decide
  exact Nat.lt_of_le_of_lt Nat.and_le_right h7

/-- Exact algebraic identity computed by `__copy_tls` on the zero-`PT_TLS` path:
    `(mem + 0xf0#64) + ((~~~0#64) <<< 3) = mem + 0xe8#64`. -/
theorem copyTls_dtv_addr_eq (mem : BitVec 64) :
    (mem + 0xf0#64) + ((~~~(0#64)) <<< 3) = copyTlsDtv8 mem := by
  unfold copyTlsDtv8
  rw [BitVec.add_assoc]
  have hconst : (0xf0#64 : BitVec 64) + ((~~~(0#64)) <<< 3) = 0xe8#64 := by decide
  rw [hconst]

/-- `td = copyTlsTd8 mem` and `dtv = copyTlsDtv8 mem` fit inside `[mem, mem + 0x150)` and
    `[td, td + 0xc8)` is strictly below `dtv` (`pad + 200 ≤ 207 < 232`). -/
theorem copyTls_builtin_bounds {mem : BitVec 64}
    (hnoWrap : mem.toNat + builtinTlsBytes ≤ 2 ^ 64) :
    let pad := (copyTlsPad8 mem).toNat
    pad < 8 ∧
    (copyTlsTd8 mem).toNat = mem.toNat + pad ∧
    pad + pthreadPrefixBytes ≤ 0xe8 ∧
    (copyTlsDtv8 mem).toNat = mem.toNat + 0xe8 ∧
    0xe8 + 8 ≤ builtinTlsBytes := by
  have hpad : (copyTlsPad8 mem).toNat < 8 := copyTlsPad8_toNat_lt mem
  have h1 : builtinTlsBytes = 0x150 := rfl
  have h2 : pthreadPrefixBytes = 0xc8 := rfl
  refine ⟨hpad, ?_, by omega, ?_, by omega⟩
  · unfold copyTlsTd8
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  · unfold copyTlsDtv8
    have h0xe8 : (0xe8#64 : BitVec 64).toNat = 0xe8 := by decide
    rw [BitVec.toNat_add, h0xe8, Nat.mod_eq_of_lt (by omega)]

/-- `tp = td + 0xc8` satisfies `tp - 0xa4 = td + 0x24` (`__errno_location`). -/
@[simp] theorem tp_sub_0xa4_eq_td_add_0x24 (td : BitVec 64) :
    (td + 0xc8#64) - 0xa4#64 = td + 0x24#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h : (0xc8#64 : BitVec 64) + -0xa4#64 = 0x24#64 := by decide
  rw [h]

/-! ## `__syscall_ret` Unsigned `CMN x0, #0xfff` (`b.lo` / `.CC`) Equivalence -/

/-- Threshold `0xfffffffffffff001#64` (`-4095` mod `2^64`) separating non-error syscall returns
    (`r < -4095 unsigned`) from negative Linux errnos (`[-4095, -1]`). -/
def syscallErrThreshold : BitVec 64 := 0xfffffffffffff001#64

/-- `r.toNat + 0xfff < 2 ^ 64` iff `r < 0xfffffffffffff001#64` (`!syscallErr`). -/
theorem cmn_0xfff_no_carry_iff (r : BitVec 64) :
    (r.toNat + (0xfff#64 : BitVec 64).toNat < 2 ^ 64) ↔ r < syscallErrThreshold := by
  have h0xfff : (0xfff#64 : BitVec 64).toNat = 4095 := by decide
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  rw [BitVec.lt_def, h0xfff, hthresh]
  omega

/-- Non-negative 64-bit signed values (`r.msb = false`, e.g. byte counts `≤ 2^63 - 1`) always take
    the fast success branch of `__syscall_ret`. -/
theorem lt_syscallErrThreshold_of_toNat_le {r : BitVec 64}
    (hr : r.toNat ≤ 2 ^ 63) :
    r < syscallErrThreshold := by
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hpow : (2 : Nat) ^ 63 < 2 ^ 64 - 4095 := by decide
  rw [BitVec.lt_def, hthresh]
  omega

/-- Negative Linux errno `-err` (`1 ≤ err ≤ 4095`) takes the errno-storing branch of
    `__syscall_ret`, and `-(r.setWidth 32) = BitVec.ofNat 32 err`. -/
theorem ge_syscallErrThreshold_of_neg_errno {err : Nat}
    (h1 : 1 ≤ err) (h2 : err ≤ 4095) :
    let r : BitVec 64 := -BitVec.ofNat 64 err
    syscallErrThreshold ≤ r ∧ -r.setWidth 32 = BitVec.ofNat 32 err := by
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hpow64 : 4095 < 2 ^ 64 := by decide
  have herr_lt : err < 2 ^ 64 := Nat.lt_of_le_of_lt h2 hpow64
  have hofNat : (BitVec.ofNat 64 err).toNat = err := Nat.mod_eq_of_lt herr_lt
  refine ⟨?_, ?_⟩
  · rw [BitVec.le_def, hthresh, BitVec.toNat_neg, hofNat]
    have hmod : (2 ^ 64 - err) % 2 ^ 64 = 2 ^ 64 - err :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    omega
  · apply BitVec.eq_of_toNat_eq
    have hpow32 : 4095 < 2 ^ 32 := by decide
    have herr32 : err < 2 ^ 32 := Nat.lt_of_le_of_lt h2 hpow32
    rw [BitVec.toNat_neg, BitVec.toNat_setWidth, BitVec.toNat_neg, hofNat, BitVec.toNat_ofNat]
    have hmod64 : (2 ^ 64 - err) % 2 ^ 64 = 2 ^ 64 - err := Nat.mod_eq_of_lt (by omega)
    rw [hmod64]
    have hsplit : 2 ^ 64 - err = (2 ^ 32 - err) + (2 ^ 32 - 1) * 2 ^ 32 := by
      have hc : (2 : Nat) ^ 64 = 2 ^ 32 + (2 ^ 32 - 1) * 2 ^ 32 := by decide
      omega
    rw [hsplit, Nat.add_mul_mod_self_right]
    omega

end VerifiedLibraries.Musl.Pure
end
