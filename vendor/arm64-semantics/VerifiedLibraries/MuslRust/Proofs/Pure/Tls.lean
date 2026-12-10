/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure TLS Layout Arithmetic (`VerifiedLibraries.MuslRust.Proofs.Pure.Tls`)

Pure 64-bit arithmetic lemmas for `MuslRust`'s `static_init_tls` and `__copy_tls` on AArch64
Variant I TLS (`TLS_ABOVE_TP`, `GAP_ABOVE_TP = 16`) with `PT_TLS` (`filesz = 48`, `memsz = 80`,
`align = 8`) fitting inside static `builtin_tls` (`0x140 = 320 ≤ 0x150 = 336` bytes):
1. `static_init_tls` alignment and size calculation when `tdataVaddr` is 8-byte aligned:
   `main_tls.size = 0x50#64`, `main_tls.offset = 0x10#64`, `tls_size = 0x140#64 ≤ 0x150#64`.
2. `__copy_tls` non-overlapping region layout inside `[mem, mem + 0x150)`:
   - `[td, td + 0xc8)`: `struct __pthread` (`200` bytes)
   - `[tp, tp + 0x10)`: `GAP_ABOVE_TP` (`16` bytes, where `tp = td + 0xc8#64`)
   - `[tp + 0x10, tp + 0x60)`: `80`-byte module-1 TLS block (`48` B `.tdata` + `32` B `.tbss`)
   - `[mem + 0x130, mem + 0x140)`: `2`-word DTV (`[1#64, tp + 0x10#64]`), since
     `pad + 0xd8 + 0x50 ≤ 7 + 216 + 80 = 303 < 304 = 0x130`.
3. Universal 8-byte alignment of `tp = copyTlsTp8 mem` (`(copyTlsTp8 mem).toNat % 8 = 0`), proved
   via modular reduction mod `8` (`8 ∣ 2 ^ 64`) without `2 ^ 64` `omega` blowup.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

/-- Byte size of musl's `builtin_tls` array on AArch64 (`sizeof(builtin_tls) = 0x150 = 336`). -/
def builtinTlsBytes : Nat := 0x150

/-- Byte size of musl's AArch64 `struct __pthread` prefix (`sizeof(struct pthread) = 0xc8 = 200`). -/
def pthreadPrefixBytes : Nat := 0xc8

/-- AArch64 Variant I gap above `TPIDR_EL0` (`GAP_ABOVE_TP = 16`). -/
def tlsGapAboveTp : Nat := 0x10

/-- `PT_TLS` `.tdata` initialized byte length (`p_filesz = 48`). -/
def rustTlsFilesz : Nat := 0x30

/-- `PT_TLS` `.tbss` zero-initialized byte length (`p_memsz - p_filesz = 32`). -/
def rustTlsTbssBytes : Nat := 0x20

/-- `PT_TLS` total thread-local byte length (`p_memsz = 80`). -/
def rustTlsMemsz : Nat := 0x50

/-- Alignment padding `7#64 &&& (-0xc8#64 - mem)` computed by GCC `__copy_tls` for `tls_align = 8`. -/
def copyTlsPad8 (mem : BitVec 64) : BitVec 64 :=
  7#64 &&& (-0xc8#64 - mem)

/-- Thread-descriptor pointer `td = mem + copyTlsPad8 mem` returned by `__copy_tls(mem)`. -/
def copyTlsTd8 (mem : BitVec 64) : BitVec 64 :=
  mem + copyTlsPad8 mem

/-- Thread pointer `tp = td + 0xc8#64` installed in `TPIDR_EL0` by `__init_tp`. -/
def copyTlsTp8 (mem : BitVec 64) : BitVec 64 :=
  copyTlsTd8 mem + 0xc8#64

/-- DTV base address `mem + 0x130#64` computed by `__copy_tls(mem)` for
    `tls_size = 0x140#64`, `tls_cnt = 1#64`. -/
def copyTlsDtv1 (mem : BitVec 64) : BitVec 64 :=
  mem + 0x130#64

theorem copyTlsPad8_toNat_lt (mem : BitVec 64) :
    (copyTlsPad8 mem).toNat < 8 := by
  unfold copyTlsPad8
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat < 2 ^ 3 := by decide
  exact Nat.lt_of_le_of_lt Nat.and_le_left h7

private theorem bv64_add_mod8 (a b : BitVec 64) :
    (a + b).toNat % 8 = (a.toNat % 8 + b.toNat % 8) % 8 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]

private theorem bv64_sub_mod8 (a b : BitVec 64) :
    (a - b).toNat % 8 = (a.toNat % 8 + 8 - b.toNat % 8) % 8 := by
  have hsum : ((a - b).toNat % 8 + b.toNat % 8) % 8 = a.toNat % 8 := by
    rw [← bv64_add_mod8, BitVec.sub_add_cancel]
  have h1 : (a - b).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have h3 : b.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

private theorem bv64_neg_mod8 (a : BitVec 64) :
    (-a).toNat % 8 = (8 - a.toNat % 8) % 8 := by
  have h0 : -a = 0#64 - a := (BitVec.zero_sub a).symm
  rw [h0, bv64_sub_mod8]
  simp

private theorem bv64_and7_toNat (x : BitVec 64) :
    (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 3 - 1) = x.toNat % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem bv64_7_and_toNat (x : BitVec 64) :
    (7#64 &&& x).toNat = x.toNat % 8 := by
  rw [BitVec.and_comm]
  exact bv64_and7_toNat x

/-- `tp = copyTlsTp8 mem` is always 8-byte aligned for every `mem : BitVec 64`. -/
theorem copyTlsTp8_mod8 (mem : BitVec 64) :
    (copyTlsTp8 mem).toNat % 8 = 0 := by
  unfold copyTlsTp8 copyTlsTd8 copyTlsPad8
  rw [bv64_add_mod8, bv64_add_mod8, bv64_7_and_toNat, bv64_sub_mod8]
  have hc8 : (0xc8#64 : BitVec 64).toNat % 8 = 0 := by decide
  have hnc8 : (-0xc8#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [hc8, hnc8]
  have hr : mem.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

theorem copyTlsTp8_and7 (mem : BitVec 64) :
    copyTlsTp8 mem &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, copyTlsTp8_mod8]
  rfl

/-- `static_init_tls` padding calculation when `tdataVaddr` is 8-byte aligned:
    `(-(0x50#64 + tdataVaddr)) &&& (8#64 - 1#64) = 0#64`. -/
theorem staticInitTls_size_pad_zero {tdataVaddr : BitVec 64}
    (halign : tdataVaddr.toNat % 8 = 0) :
    (-(0x50#64 + tdataVaddr)) &&& (8#64 - 1#64) = 0#64 := by
  have h7 : (8#64 : BitVec 64) - 1#64 = 7#64 := by decide
  rw [h7]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, bv64_neg_mod8, bv64_add_mod8, halign]
  have h50 : (0x50#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [h50]
  decide

/-- `static_init_tls` offset mask calculation when `tdataVaddr` is 8-byte aligned:
    `(tdataVaddr - 0x10#64) &&& (8#64 - 1#64) = 0#64`. -/
theorem staticInitTls_offset_mask_zero {tdataVaddr : BitVec 64}
    (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& (8#64 - 1#64) = 0#64 := by
  have h7 : (8#64 : BitVec 64) - 1#64 = 7#64 := by decide
  rw [h7]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, bv64_sub_mod8, halign]
  have h10 : (0x10#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [h10]
  decide

/-- `static_init_tls` total `tls_size` calculation for `(memsz = 0x50, offset = 0x10, align = 8)`:
    `0x140#64 = 320 ≤ 0x150#64 = 336`. -/
theorem staticInitTls_total_size_eq :
    (((0x50#64 : BitVec 64) + 0x10#64) + (8#64 + 0xdf#64)) &&& 0xfffffffffffffff8#64 = 0x140#64 := by
  decide

/-- `__copy_tls` DTV offset calculation `(0x140#64 - 8#64) - (1#64 <<< 3) = 0x130#64`. -/
theorem copyTls_dtv_off_eq :
    ((0x140#64 : BitVec 64) - 8#64) - (1#64 <<< 3) = 0x130#64 := by
  decide

/-- Non-overlapping region bounds inside `[mem, mem + 0x150)` (`336` bytes) for `__copy_tls(mem)`
    with `PT_TLS` (`filesz = 48`, `memsz = 80`, `align = 8`, `tls_size = 0x140`, `tls_cnt = 1`). -/
theorem copyTls_rust_builtin_bounds {mem : BitVec 64}
    (hnoWrap : mem.toNat + builtinTlsBytes ≤ 2 ^ 64) :
    let pad := (copyTlsPad8 mem).toNat
    pad < 8 ∧
    (copyTlsTd8 mem).toNat = mem.toNat + pad ∧
    (copyTlsTp8 mem).toNat = mem.toNat + pad + 0xc8 ∧
    (copyTlsTp8 mem + 0x10#64).toNat = mem.toNat + pad + 0xd8 ∧
    (copyTlsTp8 mem + 0x40#64).toNat = mem.toNat + pad + 0x108 ∧
    pad + 0xd8 + rustTlsMemsz ≤ 0x130 ∧
    (copyTlsDtv1 mem).toNat = mem.toNat + 0x130 ∧
    (copyTlsDtv1 mem + 8#64).toNat = mem.toNat + 0x138 ∧
    0x130 + 16 ≤ builtinTlsBytes := by
  have hpad : (copyTlsPad8 mem).toNat < 8 := copyTlsPad8_toNat_lt mem
  have hb : builtinTlsBytes = 0x150 := rfl
  have hm : rustTlsMemsz = 0x50 := rfl
  have htd : (copyTlsTd8 mem).toNat = mem.toNat + (copyTlsPad8 mem).toNat := by
    unfold copyTlsTd8
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have htp : (copyTlsTp8 mem).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0xc8 := by
    unfold copyTlsTp8
    have hc8 : (0xc8#64 : BitVec 64).toNat = 0xc8 := by decide
    rw [BitVec.toNat_add, htd, hc8, Nat.mod_eq_of_lt (by omega)]
  have htp10 : (copyTlsTp8 mem + 0x10#64).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0xd8 := by
    have h10 : (0x10#64 : BitVec 64).toNat = 0x10 := by decide
    rw [BitVec.toNat_add, htp, h10, Nat.mod_eq_of_lt (by omega)]
  have htp40 : (copyTlsTp8 mem + 0x40#64).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0x108 := by
    have h40 : (0x40#64 : BitVec 64).toNat = 0x40 := by decide
    rw [BitVec.toNat_add, htp, h40, Nat.mod_eq_of_lt (by omega)]
  have hdtv : (copyTlsDtv1 mem).toNat = mem.toNat + 0x130 := by
    unfold copyTlsDtv1
    have h130 : (0x130#64 : BitVec 64).toNat = 0x130 := by decide
    rw [BitVec.toNat_add, h130, Nat.mod_eq_of_lt (by omega)]
  have hdtv8 : (copyTlsDtv1 mem + 8#64).toNat = mem.toNat + 0x138 := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
    rw [BitVec.toNat_add, hdtv, h8, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpad, htd, htp, htp10, htp40, by omega, hdtv, hdtv8, by omega⟩

/-- `tp = td + 0xc8` satisfies `tp - 0xa4 = td + 0x24` (`__errno_location`). -/
@[simp] theorem tp_sub_0xa4_eq_td_add_0x24 (td : BitVec 64) :
    (td + 0xc8#64) - 0xa4#64 = td + 0x24#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h : (0xc8#64 : BitVec 64) + -0xa4#64 = 0x24#64 := by decide
  rw [h]

end VerifiedLibraries.MuslRust.Pure
end
