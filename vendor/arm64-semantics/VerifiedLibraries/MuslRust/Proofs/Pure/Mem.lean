/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure Arithmetic & Memory Layout Lemmas (`VerifiedLibraries.MuslRust.Proofs.Pure.Mem`)

- **Layer / Role**: Pure mathematical helpers (`VerifiedLibraries.MuslRust.Proofs.Pure`).
- **Purpose**: Kernel-checked 64-bit arithmetic and byte-list lemmas for GCC-compiled musl
  leaf routines (`__syscall_ret`, `read`/`write`, `mprotect`, `mmap`, `mremap`, `getauxval`,
  `memset`, `memmove`), avoiding `2 ^ 64` `omega` blowups.
  Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

set_option autoImplicit false
set_option maxRecDepth 8192

@[expose] public section

namespace VerifiedLibraries.MuslRust.Pure

/-- Threshold `0xfffffffffffff001#64` (`-4095` mod `2^64`) separating non-error Linux syscall
    returns (`r < -4095 unsigned`) from negative Linux errnos (`[-4095, -1]`). -/
def syscallErrThreshold : BitVec 64 := 0xfffffffffffff001#64

/-- GCC's `cmn x0, #0x1000; b.hi` condition:
    `2 ^ 64 ≤ r.toNat + 4096 ∧ r + 0x1000#64 ≠ 0#64` holds iff `¬ r < 0xfffffffffffff001#64`. -/
theorem cmn_0x1000_hi_iff (r : BitVec 64) :
    (2 ^ 64 ≤ r.toNat + (0x1000#64 : BitVec 64).toNat ∧ r + 0x1000#64 ≠ 0#64) ↔
      ¬ r < syscallErrThreshold := by
  have h1000 : (0x1000#64 : BitVec 64).toNat = 4096 := by decide
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hr_lt : r.toNat < 2 ^ 64 := r.isLt
  have hzero_iff : r + 0x1000#64 = 0#64 ↔ r.toNat = 2 ^ 64 - 4096 := by
    have hneg_nat : (-0x1000#64 : BitVec 64).toNat = 2 ^ 64 - 4096 := by decide
    constructor
    · intro hz
      have hsub := congrArg (fun x => x - 0x1000#64) hz
      simp only [BitVec.add_sub_cancel, BitVec.zero_sub] at hsub
      rw [hsub, hneg_nat]
    · intro hEq
      have hr_eq : r = -0x1000#64 := BitVec.eq_of_toNat_eq (by rw [hEq, hneg_nat])
      rw [hr_eq]
      decide
  rw [BitVec.lt_def, h1000, hthresh, ne_eq, hzero_iff]
  omega

/-- Non-negative 64-bit values (`r.toNat ≤ 2 ^ 63`) satisfy `r < syscallErrThreshold`. -/
theorem lt_syscallErrThreshold_of_toNat_le {r : BitVec 64}
    (hr : r.toNat ≤ 2 ^ 63) :
    r < syscallErrThreshold := by
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hpow : (2 : Nat) ^ 63 < 2 ^ 64 - 4095 := by decide
  rw [BitVec.lt_def, hthresh]
  omega

/-- Negative Linux errno `-err` (`1 ≤ err ≤ 4095`) is `≥ syscallErrThreshold` (not `<`). -/
theorem not_lt_syscallErrThreshold_of_neg_errno {err : Nat}
    (h1 : 1 ≤ err) (h2 : err ≤ 4095) :
    ¬ (-BitVec.ofNat 64 err) < syscallErrThreshold := by
  have hthresh : syscallErrThreshold.toNat = 2 ^ 64 - 4095 := by decide
  have hpow64 : 4095 < 2 ^ 64 := by decide
  have herr_lt : err < 2 ^ 64 := Nat.lt_of_le_of_lt h2 hpow64
  have hofNat : (BitVec.ofNat 64 err).toNat = err := Nat.mod_eq_of_lt herr_lt
  rw [BitVec.lt_def, hthresh, BitVec.toNat_neg, hofNat]
  have hmod : (2 ^ 64 - err) % 2 ^ 64 = 2 ^ 64 - err := Nat.mod_eq_of_lt (by omega)
  rw [hmod]
  omega

/-- Truncating `rem.take cnt.toNat` length preserves `< syscallErrThreshold`. -/
theorem take_len_lt_syscallErrThreshold (rem : List (BitVec 8)) {cnt : BitVec 64}
    (hcnt : cnt < syscallErrThreshold) :
    BitVec.ofNat 64 (rem.take cnt.toNat).length < syscallErrThreshold := by
  have hle : (rem.take cnt.toNat).length ≤ cnt.toNat := by
    rw [List.length_take]; omega
  have hlt_nat : cnt.toNat < syscallErrThreshold.toNat := BitVec.lt_def.mp hcnt
  have hlt_pow : (rem.take cnt.toNat).length < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt hle hlt_nat) syscallErrThreshold.isLt
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_pow]
  omega

/-- `(y &&& (-4096#64)).toNat = (y.toNat / 4096) * 4096`. -/
theorem toNat_and_neg_pageSize (y : BitVec 64) :
    (y &&& (-4096#64)).toNat = (y.toNat / 4096) * 4096 := by
  have hm : (-4096#64 : BitVec 64) = BitVec.allOnes 64 <<< 12 := by decide
  rw [hm, ← AtomSep.Pure.ushiftRight_shiftLeft_eq_and_allOnes y 12]
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have h12 : (2 : Nat) ^ 12 = 4096 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, h12]
  have hle : (y.toNat / 4096) * 4096 ≤ y.toNat := Nat.div_mul_le_self y.toNat 4096
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hy)

/-- Page-aligned `addr` (`addr.toNat % 4096 = 0`) satisfies `addr &&& (-4096#64) = addr`. -/
theorem and_neg_pageSize_eq_self {addr : BitVec 64}
    (hpg : addr.toNat % 4096 = 0) :
    addr &&& (-4096#64) = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_neg_pageSize]
  omega

/-- Musl `mprotect` length alignment: when `addr.toNat % 4096 = 0` and
    `addr.toNat + Arm64.Process.pageAlignUp len.toNat ≤ 2 ^ 48`,
    `((addr + (4095#64 + len)) &&& (-4096#64)) - (addr &&& (-4096#64))` equals
    `BitVec.ofNat 64 (Arm64.Process.pageAlignUp len.toNat)`. -/
theorem mprotect_aligned_len_eq {addr len : BitVec 64}
    (hpg : addr.toNat % 4096 = 0)
    (hlim : addr.toNat + Arm64.Process.pageAlignUp len.toNat ≤ 2 ^ 48) :
    ((addr + (4095#64 + len)) &&& (-4096#64)) - (addr &&& (-4096#64)) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp len.toNat) := by
  have hle_pg : len.toNat ≤ Arm64.Process.pageAlignUp len.toNat :=
    AtomSep.Pure.le_pageAlignUp len.toNat
  have hpow48 : (2 : Nat) ^ 48 + 4095 < 2 ^ 64 := by decide
  have h4095 : (4095#64 : BitVec 64).toNat = 4095 := by decide
  have hadd1 : (4095#64 + len).toNat = 4095 + len.toNat := by
    rw [BitVec.toNat_add, h4095, Nat.mod_eq_of_lt (by omega)]
  have hadd2 : (addr + (4095#64 + len)).toNat = addr.toNat + (4095 + len.toNat) := by
    rw [BitVec.toNat_add, hadd1, Nat.mod_eq_of_lt (by omega)]
  have hdiv :
      ((addr.toNat + (4095 + len.toNat)) / 4096) * 4096 =
        addr.toNat + Arm64.Process.pageAlignUp len.toNat := by
    unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
    have hmul : addr.toNat = 4096 * (addr.toNat / 4096) := by omega
    have hsum : addr.toNat + (4095 + len.toNat) =
        (len.toNat + 4095) + 4096 * (addr.toNat / 4096) := by omega
    rw [hsum, Nat.add_mul_div_left _ _ (by decide : 0 < 4096)]
    omega
  rw [and_neg_pageSize_eq_self hpg]
  apply BitVec.eq_of_toNat_eq
  have hend : ((addr + (4095#64 + len)) &&& (-4096#64)).toNat =
      addr.toNat + Arm64.Process.pageAlignUp len.toNat := by
    rw [toNat_and_neg_pageSize, hadd2, hdiv]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hend]; omega), hend,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- User-space VA bounds (`0x10000 ≤ base.toNat ≤ 2 ^ 48`) imply `base ≤ 0x7ffffffffffffffe`,
    `base < syscallErrThreshold`, `base ≠ 0#64`, and `base + 1#64 ≠ 0#64` (`base ≠ -1#64`). -/
theorem user_va_mmap_facts {base : BitVec 64}
    (hmin : 0x10000 ≤ base.toNat) (hlim : base.toNat ≤ 2 ^ 48) :
    base < syscallErrThreshold ∧ base ≠ 0#64 ∧ base + 1#64 ≠ 0#64 := by
  have hpow : (2 : Nat) ^ 48 ≤ 2 ^ 63 := by decide
  have hlt : base < syscallErrThreshold :=
    lt_syscallErrThreshold_of_toNat_le (Nat.le_trans hlim hpow)
  have hne0 : base ≠ 0#64 := by
    intro hz; rw [hz] at hmin; exact absurd hmin (by decide)
  have hne_neg1 : base + 1#64 ≠ 0#64 := by
    intro hz
    have hpow64 : (2 : Nat) ^ 48 + 1 < 2 ^ 64 := by decide
    have h1 : (base + 1#64).toNat = base.toNat + 1 := by
      rw [BitVec.toNat_add]
      change (base.toNat + 1) % 2 ^ 64 = base.toNat + 1
      exact Nat.mod_eq_of_lt (by omega)
    have h0 : (base + 1#64).toNat = 0 := by rw [hz]; rfl
    omega
  exact ⟨hlt, hne0, hne_neg1⟩

/-- Length bounded by `2 ^ 48` (e.g. `pageAlignUp len ≤ 2 ^ 36` or `addr + pageAlignUp len ≤ 2 ^ 48`)
    satisfies `len ≤ 0x7ffffffffffffffe#64` (so `cmp len, #0x7ffffffffffffffe; b.hi` is not taken). -/
theorem le_off_max_of_le_user_va {len : BitVec 64}
    (hle : len.toNat ≤ 2 ^ 48) :
    len.toNat ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by
  have hc : (2 : Nat) ^ 48 ≤ (0x7ffffffffffffffe#64 : BitVec 64).toNat := by decide
  omega

/-- `Arm64.Process.pageAlignUp` is idempotent. -/
theorem pageAlignUp_idem (n : Nat) :
    Arm64.Process.pageAlignUp (Arm64.Process.pageAlignUp n) = Arm64.Process.pageAlignUp n := by
  unfold Arm64.Process.pageAlignUp Arm64.Obj.pageSize
  omega

/-- Normalized `neg x4, 4096#64` mask (`BitVec.ofNat 64 (2 ^ 64 - 4096)`) equals `-4096#64`. -/
theorem negPageMask_eq : BitVec.ofNat 64 (2 ^ 64 - 4096) = (-4096#64 : BitVec 64) := by decide

/-- Page-aligned `addr` under normalized `BitVec.ofNat 64 (2 ^ 64 - 4096)` mask. -/
theorem and_negPageMask_eq_self {addr : BitVec 64}
    (hpg : addr.toNat % 4096 = 0) :
    addr &&& BitVec.ofNat 64 (2 ^ 64 - 4096) = addr := by
  rw [negPageMask_eq]
  exact and_neg_pageSize_eq_self hpg

/-- Musl `mprotect` length alignment under normalized `BitVec.ofNat 64 (2 ^ 64 - 4096)` mask. -/
theorem mprotect_aligned_len_eq' {addr len : BitVec 64}
    (hpg : addr.toNat % 4096 = 0)
    (hlim : addr.toNat + Arm64.Process.pageAlignUp len.toNat ≤ 2 ^ 48) :
    ((addr + (4095#64 + len)) &&& BitVec.ofNat 64 (2 ^ 64 - 4096)) -
      (addr &&& BitVec.ofNat 64 (2 ^ 64 - 4096)) =
      BitVec.ofNat 64 (Arm64.Process.pageAlignUp len.toNat) := by
  rw [negPageMask_eq]
  exact mprotect_aligned_len_eq hpg hlim

/-- Lower-32-bit mask `r &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)` equals
    `BitVec.zeroExtend 64 (r.truncate 32)`. -/
theorem and_mask32_eq_zeroExtend_truncate (r : BitVec 64) :
    r &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) = BitVec.zeroExtend 64 (r.truncate 32) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)).toNat = 2 ^ 32 - 1 := by decide
  have hpow : 2 ^ 32 ≤ 2 ^ 64 := by decide
  rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) hpow)]

/-- ARM64 `sxtw` (`SBFM Rd, Rn, #0, #31`) bitfield expression reduces to ground `BitVec 64`
    when `r.truncate 32 = c`. -/
theorem sbfm_sxtw32_of_truncate {r : BitVec 64} {c : BitVec 32}
    (hc : r.truncate 32 = c) :
    (r &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) |||
      ((if r.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
    BitVec.zeroExtend 64 c |||
      ((if c.getLsbD 31 = true then BitVec.ofNat 64 (2 ^ 64 - 1) else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) := by
  have hbit : r.getLsbD 31 = c.getLsbD 31 := by
    rw [← hc]
    simp only [BitVec.getLsbD, BitVec.toNat_setWidth]
    rw [Nat.testBit_mod_two_pow]
    simp
  rw [and_mask32_eq_zeroExtend_truncate, hc, hbit]

/-- `(x &&& 15#64).toNat = x.toNat % 16`. -/
theorem and_15_toNat_eq_mod (x : BitVec 64) : (x &&& 15#64).toNat = x.toNat % 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) = x.toNat % 16
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 4

/-- `(x &&& 63#64).toNat = x.toNat % 64`. -/
theorem and_63_toNat_eq_mod (x : BitVec 64) : (x &&& 63#64).toNat = x.toNat % 64 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 6 - 1) = x.toNat % 64
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 6

/-- `(y &&& 0xfffffffffffffff0#64).toNat = (y.toNat / 16) * 16`. -/
theorem toNat_and_not15 (y : BitVec 64) :
    (y &&& 0xfffffffffffffff0#64).toNat = (y.toNat / 16) * 16 := by
  have hm : (0xfffffffffffffff0#64 : BitVec 64) = BitVec.allOnes 64 <<< 4 := by decide
  rw [hm, ← AtomSep.Pure.ushiftRight_shiftLeft_eq_and_allOnes y 4]
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have h4 : (2 : Nat) ^ 4 = 16 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, h4]
  have hle : (y.toNat / 16) * 16 ≤ y.toNat := Nat.div_mul_le_self y.toNat 16
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hy)

/-- `x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64)`. -/
theorem and_not15_eq_sub_and15 (x : BitVec 64) :
    x &&& 0xfffffffffffffff0#64 = x - (x &&& 15#64) := by
  have hsum : (x &&& 0xfffffffffffffff0#64) + (x &&& 15#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_and_not15, and_15_toNat_eq_mod]
    have hlt : (x.toNat / 16) * 16 + x.toNat % 16 < 2 ^ 64 := by
      have heq : (x.toNat / 16) * 16 + x.toNat % 16 = x.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod x.toNat 16
      rw [heq]; exact x.isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm, Nat.div_add_mod]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

/-- `(y &&& 0xffffffffffffffc0#64).toNat = (y.toNat / 64) * 64`. -/
theorem toNat_and_not63 (y : BitVec 64) :
    (y &&& 0xffffffffffffffc0#64).toNat = (y.toNat / 64) * 64 := by
  have hm : (0xffffffffffffffc0#64 : BitVec 64) = BitVec.allOnes 64 <<< 6 := by decide
  rw [hm, ← AtomSep.Pure.ushiftRight_shiftLeft_eq_and_allOnes y 6]
  have hy : y.toNat < 2 ^ 64 := y.isLt
  have h6 : (2 : Nat) ^ 6 = 64 := by decide
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, h6]
  have hle : (y.toNat / 64) * 64 ≤ y.toNat := Nat.div_mul_le_self y.toNat 64
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle hy)

/-- `64`-byte-aligned `addr` satisfies `addr &&& 0xffffffffffffffc0#64 = addr`. -/
theorem and_not63_eq_self {addr : BitVec 64} (h64 : addr.toNat % 64 = 0) :
    addr &&& 0xffffffffffffffc0#64 = addr := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_and_not63]
  omega

/-- `x &&& 0xffffffffffffffc0#64 = x - (x &&& 63#64)`. -/
theorem and_not63_eq_sub_and63 (x : BitVec 64) :
    x &&& 0xffffffffffffffc0#64 = x - (x &&& 63#64) := by
  have hsum : (x &&& 0xffffffffffffffc0#64) + (x &&& 63#64) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_and_not63, and_63_toNat_eq_mod]
    have hlt : (x.toNat / 64) * 64 + x.toNat % 64 < 2 ^ 64 := by
      have heq : (x.toNat / 64) * 64 + x.toNat % 64 = x.toNat := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod x.toNat 64
      rw [heq]; exact x.isLt
    rw [Nat.mod_eq_of_lt hlt, Nat.mul_comm, Nat.div_add_mod]
  conv => rhs; arg 1; rw [← hsum]
  rw [BitVec.add_sub_cancel]

/-- `(x &&& ~15) &&& ~63 = x &&& ~63`. -/
theorem and_not15_and_not63 (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64) &&& 0xffffffffffffffc0#64 = x &&& 0xffffffffffffffc0#64 := by
  rw [BitVec.and_assoc]
  rfl

/-- `x.toNat + n ≤ 2 ^ 64` implies `n + x.toNat % 16 ≤ 2 ^ 64`. -/
theorem len_add_mod16_le_two_pow_64 {x : BitVec 64} {n : Nat}
    (hbnd : x.toNat + n ≤ 2 ^ 64) : n + x.toNat % 16 ≤ 2 ^ 64 := by
  by_cases hx : x.toNat < 16
  · rw [Nat.mod_eq_of_lt hx]; omega
  · have hlt : x.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
    omega

/-- `x.toNat + n ≤ 2 ^ 64` implies `n + x.toNat % 64 ≤ 2 ^ 64`. -/
theorem len_add_mod64_le_two_pow_64 {x : BitVec 64} {n : Nat}
    (hbnd : x.toNat + n ≤ 2 ^ 64) : n + x.toNat % 64 ≤ 2 ^ 64 := by
  by_cases hx : x.toNat < 64
  · rw [Nat.mod_eq_of_lt hx]; omega
  · have hlt : x.toNat % 64 < 64 := Nat.mod_lt _ (by decide)
    omega

/-- `(x + BitVec.ofNat 64 n) - (x - BitVec.ofNat 64 low) - BitVec.ofNat 64 c =
     BitVec.ofNat 64 (n + low - c)` whenever `c ≤ n + low`. -/
theorem end_sub_aligned_sub_const (x : BitVec 64) {n low c : Nat} (hc : c ≤ n + low) :
    (x + BitVec.ofNat 64 n) - (x - BitVec.ofNat 64 low) - BitVec.ofNat 64 c =
      BitVec.ofNat 64 (n + low - c) := by
  have h1 : (x + BitVec.ofNat 64 n) - (x - BitVec.ofNat 64 low) =
      BitVec.ofNat 64 (n + low) := by
    have hadd : (x - BitVec.ofNat 64 low) + BitVec.ofNat 64 (n + low) =
        x + BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 n),
          ← BitVec.add_assoc, BitVec.sub_add_cancel]
    rw [← hadd, BitVec.add_comm (x - BitVec.ofNat 64 low), BitVec.add_sub_cancel]
  have h2 : BitVec.ofNat 64 (n + low) = BitVec.ofNat 64 (n + low - c) + BitVec.ofNat 64 c := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hc]
  rw [h1, h2, BitVec.add_sub_cancel]

/-- `(x - BitVec.ofNat 64 low) - 16#64 = x + BitVec.ofNat 64 (16 - low) - 32#64` for `low ≤ 16`. -/
theorem sub_low16_sub16_eq (x : BitVec 64) {low : Nat} (hlow : low ≤ 16) :
    x - BitVec.ofNat 64 low - 16#64 = x + BitVec.ofNat 64 (16 - low) - 32#64 := by
  have h32 : (32#64 : BitVec 64) =
      BitVec.ofNat 64 (16 - low) + (BitVec.ofNat 64 low + 16#64) := by
    change 32#64 = BitVec.ofNat 64 (16 - low) + (BitVec.ofNat 64 low + BitVec.ofNat 64 16)
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, show (16 - low) + (low + 16) = 32 by omega]
  rw [h32, ← BitVec.sub_sub (x + _), BitVec.add_sub_cancel, BitVec.sub_sub]

/-- `x - BitVec.ofNat 64 low = x + BitVec.ofNat 64 (64 - low) - 64#64` for `low ≤ 64`. -/
theorem sub_low64_eq_add_sub64 (x : BitVec 64) {low : Nat} (hlow : low ≤ 64) :
    x - BitVec.ofNat 64 low = x + BitVec.ofNat 64 (64 - low) - 64#64 := by
  have h64 : (64#64 : BitVec 64) = BitVec.ofNat 64 (64 - low) + BitVec.ofNat 64 low := by
    rw [← BitVec.ofNat_add, show (64 - low) + low = 64 by omega]
  rw [h64, ← BitVec.sub_sub, BitVec.add_sub_cancel]

/-- `(base + BitVec.ofNat 64 curOff - 32#64) + 64#64 = base + BitVec.ofNat 64 (curOff + 64) - 32#64`. -/
theorem x3_step_64_sub32 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff - 32#64 + 64#64 =
      base + BitVec.ofNat 64 (curOff + 64) - 32#64 := by
  have h1 : (64#64 : BitVec 64) = 32#64 + 32#64 := rfl
  have hsum :
      (base + BitVec.ofNat 64 curOff - 32#64 + 64#64) + 32#64 =
        base + BitVec.ofNat 64 (curOff + 64) := by
    rw [h1, ← BitVec.add_assoc (base + BitVec.ofNat 64 curOff - 32#64), BitVec.sub_add_cancel,
        BitVec.add_assoc (base + _), show (32#64 : BitVec 64) + 32#64 = 64#64 from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← hsum, BitVec.add_sub_cancel]

/-- `base + BitVec.ofNat 64 curOff = base + BitVec.ofNat 64 (curOff + 64) - 64#64`. -/
theorem add_curOff_eq_add64_sub64 (base : BitVec 64) (curOff : Nat) :
    base + BitVec.ofNat 64 curOff = base + BitVec.ofNat 64 (curOff + 64) - 64#64 := by
  have h64 : (64#64 : BitVec 64) = BitVec.ofNat 64 64 := rfl
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← h64, BitVec.add_sub_cancel]

/-- `64`-byte alignment of `base + BitVec.ofNat 64 curOff` when `(base.toNat + curOff) % 64 = 0`
    and `base.toNat + curOff < 2 ^ 64`. -/
theorem mod64_add_ofNat_of_lt {base : BitVec 64} {curOff : Nat}
    (hmod : (base.toNat + curOff) % 64 = 0)
    (hlt : base.toNat + curOff < 2 ^ 64) :
    (base + BitVec.ofNat 64 curOff).toNat % 64 = 0 := by
  have hcur : curOff < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcur, Nat.mod_eq_of_lt hlt]
  exact hmod

theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  have ha : BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [ha, BitVec.add_sub_cancel]

theorem add_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 n + negLit = base + BitVec.ofNat 64 offSlice := by
  subst heq
  subst hm
  have hn : BitVec.ofNat 64 n =
      BitVec.ofNat 64 (n - (0#64 - negLit).toNat) + BitVec.ofNat 64 (0#64 - negLit).toNat := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hn, BitVec.add_assoc base, BitVec.add_assoc (BitVec.ofNat 64 (n - (0#64 - negLit).toNat)),
      hneg, BitVec.add_zero]

theorem add_assoc_len_neg_lit {base : BitVec 64} {n offSlice m : Nat} {negLit : BitVec 64}
    (hm : (0#64 - negLit).toNat = m)
    (hneg : BitVec.ofNat 64 m + negLit = 0#64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + (BitVec.ofNat 64 n + negLit) = base + BitVec.ofNat 64 offSlice := by
  rw [← BitVec.add_assoc]
  exact add_len_neg_lit hm hneg hle heq

theorem add_folded_neg_lit {base : BitVec 64} {n negNat offSlice m : Nat}
    (_hm : 2 ^ 64 - negNat = m)
    (hsum : m + negNat = 2 ^ 64)
    (hle : m ≤ n) (heq : n - m = offSlice) :
    base + BitVec.ofNat 64 (n + negNat) = base + BitVec.ofNat 64 offSlice := by
  subst heq
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hn : n + negNat = (n - m) + 2 ^ 64 := by omega
  rw [hn, Nat.add_mod_right]

theorem sub_low_add_lit {base : BitVec 64} {low k offSlice : Nat}
    (hlow : low ≤ k) (heq : k - low = offSlice) :
    base - BitVec.ofNat 64 low + BitVec.ofNat 64 k = base + BitVec.ofNat 64 offSlice := by
  subst heq
  have hk : BitVec.ofNat 64 k = BitVec.ofNat 64 low + BitVec.ofNat 64 (k - low) := by
    rw [← BitVec.ofNat_add, Nat.add_comm, Nat.sub_add_cancel hlow]
  rw [hk, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem add_sub32_add_lit {base : BitVec 64} {curOff k offSlice : Nat}
    (hk : 32 ≤ k) (heq : curOff + (k - 32) = offSlice) :
    base + BitVec.ofNat 64 curOff - 32#64 + BitVec.ofNat 64 k =
      base + BitVec.ofNat 64 offSlice := by
  subst heq
  have hk' : BitVec.ofNat 64 k = 32#64 + BitVec.ofNat 64 (k - 32) := by
    change BitVec.ofNat 64 k = BitVec.ofNat 64 32 + BitVec.ofNat 64 (k - 32)
    rw [← BitVec.ofNat_add, Nat.add_comm, Nat.sub_add_cancel hk]
  rw [hk', ← BitVec.add_assoc, BitVec.sub_add_cancel, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem add_off_add_lit {base : BitVec 64} {a b offSlice : Nat}
    (heq : a + b = offSlice) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 offSlice := by
  subst heq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem hi_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = true) : c + 1 ≤ len := by
  have hlt : BitVec.ofNat 64 c < x := of_decide_eq_true h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hlt
  exact hlt

theorem hi_false_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c < x) = false) : len ≤ c := by
  have hnlt : ¬ (BitVec.ofNat 64 c < x) := of_decide_eq_false h
  rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnlt
  exact Nat.not_lt.mp hnlt

theorem hs_true_to_le {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c ≤ x) = true) : c ≤ len := by
  have hle : BitVec.ofNat 64 c ≤ x := of_decide_eq_true h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hle
  exact hle

theorem hs_false_to_lt {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat)
    (h : decide (BitVec.ofNat 64 c ≤ x) = false) : len + 1 ≤ c := by
  have hnle : ¬ (BitVec.ofNat 64 c ≤ x) := of_decide_eq_false h
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, ← hlen] at hnle
  omega

/-- Replicate a byte `b : BitVec 8` across all 8 lanes of a `BitVec 64`. -/
def dupByte64 (b : BitVec 8) : BitVec 64 :=
  let u := b.zeroExtend 64
  u ||| (u <<< 8) ||| (u <<< 16) ||| (u <<< 24) |||
    (u <<< 32) ||| (u <<< 40) ||| (u <<< 48) ||| (u <<< 56)

/-- Replicate a byte `b : BitVec 8` across all 16 lanes of a `BitVec 128`. -/
def dupByte128 (b : BitVec 8) : BitVec 128 :=
  let u := (dupByte64 b).zeroExtend 128
  u ||| (u <<< 64)

theorem forall_bv8 (P : BitVec 8 → Prop) [∀ b, Decidable (P b)]
    (h : ∀ k : Fin 256, P (BitVec.ofFin k)) (b : BitVec 8) : P b :=
  h b.toFin

theorem zeroExtend128_and_255_eq (w : BitVec 64) :
    BitVec.zeroExtend 128 w &&& 255#128 = (w.truncate 8).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  have hm : (255#128 : BitVec 128).toNat = 2 ^ 8 - 1 := by decide
  have hpow64 : w.toNat < 2 ^ 128 := Nat.lt_trans w.isLt (by decide)
  have hpow8 : (w.toNat % 256) < 2 ^ 128 := Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_and, BitVec.toNat_setWidth, hm, Nat.mod_eq_of_lt hpow64,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  exact (Nat.mod_eq_of_lt hpow8).symm

theorem and_w_255_eq_zext8 (w : BitVec 64) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 w) &&& 0xff000000ff#64)) =
      (w.truncate 8).zeroExtend 64 := by
  have h255 : ∀ k : Fin 64, (255#64 : BitVec 64)[k.val] = decide (k.val < 8) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (255#64 : BitVec 64)[i] = decide (i < 8) := h255 ⟨i, hi⟩
  by_cases h32 : i < 32
  · by_cases h8 : i < 8 <;> simp [hi, h32, h8, hm]
  · have hnot8 : ¬ (i < 8) := by omega
    simp [hi, h32, hnot8]

theorem truncate64_dupByte128 (b : BitVec 8) :
    (dupByte128 b).truncate 64 = dupByte64 b :=
  forall_bv8 (fun x => (dupByte128 x).truncate 64 = dupByte64 x) (by decide) b

theorem encode_fill_b8 (b : BitVec 8) :
    [(dupByte64 b).truncate 8] = List.replicate 1 b :=
  forall_bv8 (fun x => [(dupByte64 x).truncate 8] = List.replicate 1 x) (by decide) b

theorem encode_fill_h16 (b : BitVec 8) :
    Arm64.leBytes16 ((dupByte64 b).truncate 16) = List.replicate 2 b :=
  forall_bv8 (fun x => Arm64.leBytes16 ((dupByte64 x).truncate 16) = List.replicate 2 x) (by decide) b

theorem encode_fill_w32 (b : BitVec 8) :
    Arm64.leBytes32 ((dupByte64 b).truncate 32) = List.replicate 4 b :=
  forall_bv8 (fun x => Arm64.leBytes32 ((dupByte64 x).truncate 32) = List.replicate 4 x) (by decide) b

theorem encode_fill_x64 (b : BitVec 8) :
    Arm64.leBytes64 (dupByte64 b) = List.replicate 8 b :=
  forall_bv8 (fun x => Arm64.leBytes64 (dupByte64 x) = List.replicate 8 x) (by decide) b

theorem encode_fill_q128 (b : BitVec 8) :
    Arm64.leBytes128 (dupByte128 b) = List.replicate 16 b :=
  forall_bv8 (fun x => Arm64.leBytes128 (dupByte128 x) = List.replicate 16 x) (by decide) b

theorem encode_fill_pair_q128 (b : BitVec 8) :
    Arm64.leBytes128 (dupByte128 b) ++ Arm64.leBytes128 (dupByte128 b) = List.replicate 32 b := by
  rw [encode_fill_q128, List.replicate_append_replicate]

theorem encode_fill_dc_zva {b : BitVec 8} (hb : b = 0#8) :
    Arm64.leBytes128 0#128 ++ (Arm64.leBytes128 0#128 ++ (Arm64.leBytes128 0#128 ++ Arm64.leBytes128 0#128)) =
      List.replicate 64 b := by
  subst hb
  decide

theorem writeSlice_replicate_eq (b : BitVec 8) {k off w : Nat} (hkw : off + w ≤ k) :
    AtomSep.Pure.writeSlice (List.replicate k b) off (List.replicate w b) = List.replicate k b := by
  unfold AtomSep.Pure.writeSlice
  simp only [List.length_replicate, List.take_replicate, List.drop_replicate,
    Nat.min_eq_left (show off ≤ k by omega)]
  rw [List.replicate_append_replicate, List.replicate_append_replicate]
  congr 1; omega

theorem tbz1_true_eq1 {n : Nat} (hn_lo : 1 ≤ n) (hn_hi : n ≤ 3)
    (h : (!(BitVec.ofNat 64 n).getLsbD 1) = true) : n = 1 := by
  have hor := (show ∀ k : Fin 4, (!(BitVec.ofNat 64 k.val).getLsbD 1) = true →
      k.val = 0 ∨ k.val = 1 by decide) ⟨n, by omega⟩ h
  dsimp only at hor; omega

theorem tbz1_false_ge2 {n : Nat} (_hn_lo : 1 ≤ n) (hn_hi : n ≤ 3)
    (h : (!(BitVec.ofNat 64 n).getLsbD 1) = false) : 2 ≤ n :=
  (show ∀ k : Fin 4, (!(BitVec.ofNat 64 k.val).getLsbD 1) = false → 2 ≤ k.val by decide)
    ⟨n, by omega⟩ h

theorem tbnz6_true_ge64 {n : Nat} (hn_hi : n ≤ 96)
    (h : (BitVec.ofNat 64 n).getLsbD 6 = true) : 64 ≤ n :=
  (show ∀ k : Fin 97, (BitVec.ofNat 64 k.val).getLsbD 6 = true → 64 ≤ k.val by decide)
    ⟨n, by omega⟩ h

theorem tbnz6_false_le63 {n : Nat} (hn_hi : n ≤ 96)
    (h : (BitVec.ofNat 64 n).getLsbD 6 = false) : n ≤ 63 :=
  (show ∀ k : Fin 97, (BitVec.ofNat 64 k.val).getLsbD 6 = false → k.val ≤ 63 by decide)
    ⟨n, by omega⟩ h

theorem tbz5_true_le31 {n : Nat} (hn_hi : n ≤ 63)
    (h : (!(BitVec.ofNat 64 n).getLsbD 5) = true) : n ≤ 31 :=
  (show ∀ k : Fin 64, (!(BitVec.ofNat 64 k.val).getLsbD 5) = true → k.val ≤ 31 by decide)
    ⟨n, by omega⟩ h

theorem tbz5_false_ge32 {n : Nat} (hn_hi : n ≤ 63)
    (h : (!(BitVec.ofNat 64 n).getLsbD 5) = false) : 32 ≤ n :=
  (show ∀ k : Fin 64, (!(BitVec.ofNat 64 k.val).getLsbD 5) = false → 32 ≤ k.val by decide)
    ⟨n, by omega⟩ h

theorem tbz3_true_le7 {n : Nat} (hn : n ≤ 15)
    (h : (!(BitVec.ofNat 64 n).getLsbD 3) = true) : n ≤ 7 :=
  (show ∀ k : Fin 16, (!(BitVec.ofNat 64 k.val).getLsbD 3) = true → k.val ≤ 7 by decide)
    ⟨n, by omega⟩ h

theorem tbz3_false_ge8 {n : Nat} (hn : n ≤ 15)
    (h : (!(BitVec.ofNat 64 n).getLsbD 3) = false) : 8 ≤ n :=
  (show ∀ k : Fin 16, (!(BitVec.ofNat 64 k.val).getLsbD 3) = false → 8 ≤ k.val by decide)
    ⟨n, by omega⟩ h

theorem tbz2_true_le3 {n : Nat} (hn : n ≤ 7)
    (h : (!(BitVec.ofNat 64 n).getLsbD 2) = true) : n ≤ 3 :=
  (show ∀ k : Fin 8, (!(BitVec.ofNat 64 k.val).getLsbD 2) = true → k.val ≤ 3 by decide)
    ⟨n, by omega⟩ h

theorem tbz2_false_ge4 {n : Nat} (hn : n ≤ 7)
    (h : (!(BitVec.ofNat 64 n).getLsbD 2) = false) : 4 ≤ n :=
  (show ∀ k : Fin 8, (!(BitVec.ofNat 64 k.val).getLsbD 2) = false → 4 ≤ k.val by decide)
    ⟨n, by omega⟩ h

theorem cbz_true_eq0 {n : Nat} (hn : n ≤ 3)
    (h : (BitVec.ofNat 64 n == 0#64) = true) : n = 0 :=
  (show ∀ k : Fin 4, (BitVec.ofNat 64 k.val == 0#64) = true → k.val = 0 by decide)
    ⟨n, by omega⟩ h

theorem cbz_false_ge1 {n : Nat} (hn : n ≤ 3)
    (h : (BitVec.ofNat 64 n == 0#64) = false) : 1 ≤ n :=
  (show ∀ k : Fin 4, (BitVec.ofNat 64 k.val == 0#64) = false → 1 ≤ k.val by decide)
    ⟨n, by omega⟩ h

/-! ## `memmove` Pure Slice & Modular Arithmetic Lemmas -/

theorem readSlice_zero (bs : List (BitVec 8)) (off : Nat) :
    AtomSep.Pure.readSlice bs off 0 = [] := by
  simp [AtomSep.Pure.readSlice]

theorem writeSlice_nil (bs : List (BitVec 8)) (off : Nat) :
    AtomSep.Pure.writeSlice bs off [] = bs := by
  simp [AtomSep.Pure.writeSlice, List.take_append_drop]

theorem writeSlice_readSlice_self {bs : List (BitVec 8)} {off len : Nat}
    (h : off + len ≤ bs.length) :
    AtomSep.Pure.writeSlice bs off (AtomSep.Pure.readSlice bs off len) = bs := by
  unfold AtomSep.Pure.writeSlice
  rw [AtomSep.Pure.readSlice_length h]
  exact (AtomSep.Pure.split_slice_three h).symm

theorem readSlice_append_step (bs : List (BitVec 8)) (off k w : Nat) :
    AtomSep.Pure.readSlice bs off k ++ AtomSep.Pure.readSlice bs (off + k) w =
      AtomSep.Pure.readSlice bs off (k + w) := by
  unfold AtomSep.Pure.readSlice
  have hd : bs.drop (off + k) = (bs.drop off).drop k := by rw [List.drop_drop]
  rw [hd]
  exact (List.take_add (l := bs.drop off) (i := k) (j := w)).symm

theorem readSlice_append_drop (bs : List (BitVec 8)) {rem w : Nat} (hw : w ≤ rem) :
    AtomSep.Pure.readSlice bs (rem - w) w ++ bs.drop rem = bs.drop (rem - w) := by
  unfold AtomSep.Pure.readSlice
  have hd : bs.drop rem = (bs.drop (rem - w)).drop w := by
    rw [List.drop_drop, show (rem - w) + w = rem by omega]
  rw [hd, List.take_append_drop]

theorem writeSlice_append_right {bs p1 p2 : List (BitVec 8)} {off : Nat}
    (hb : off + p1.length + p2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs off p1) (off + p1.length) p2 =
      AtomSep.Pure.writeSlice bs off (p1 ++ p2) := by
  unfold AtomSep.Pure.writeSlice
  have hpref : (bs.take off ++ p1).length = off + p1.length := by simp; omega
  have htake : (bs.take off ++ p1 ++ bs.drop (off + p1.length)).take (off + p1.length) =
      bs.take off ++ p1 := by
    have ht := List.take_append_length (l₁ := bs.take off ++ p1) (l₂ := bs.drop (off + p1.length))
    rwa [hpref] at ht
  have hdrop : (bs.take off ++ p1 ++ bs.drop (off + p1.length)).drop (off + p1.length + p2.length) =
      bs.drop (off + (p1 ++ p2).length) := by
    rw [List.drop_append]
    have hd0 : (bs.take off ++ p1).drop (off + p1.length + p2.length) = [] :=
      List.drop_eq_nil_of_le (by omega)
    rw [hd0, List.nil_append, hpref,
        show off + p1.length + p2.length - (off + p1.length) = p2.length by omega,
        List.drop_drop, List.length_append, Nat.add_assoc]
  rw [htake, hdrop]; simp only [List.append_assoc]

theorem writeSlice_append_left {bs p1 p2 : List (BitVec 8)} {off : Nat}
    (hb : off + p1.length + p2.length ≤ bs.length) :
    AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice bs (off + p1.length) p2) off p1 =
      AtomSep.Pure.writeSlice bs off (p1 ++ p2) := by
  unfold AtomSep.Pure.writeSlice
  have htake1_len : (bs.take (off + p1.length)).length = off + p1.length := by simp; omega
  have htake : (bs.take (off + p1.length) ++ p2 ++ bs.drop (off + p1.length + p2.length)).take off =
      bs.take off := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_take, Nat.min_eq_left (by omega)]
  have hdrop :
      (bs.take (off + p1.length) ++ p2 ++ bs.drop (off + p1.length + p2.length)).drop (off + p1.length) =
        p2 ++ bs.drop (off + (p1 ++ p2).length) := by
    rw [List.append_assoc]
    have hd := List.drop_append_length (l₁ := bs.take (off + p1.length))
      (l₂ := p2 ++ bs.drop (off + p1.length + p2.length))
    rw [htake1_len] at hd
    rw [hd, List.length_append, Nat.add_assoc]
  rw [htake, hdrop]; simp only [List.append_assoc]

theorem fwd_read_eq {bufBs : List (BitVec 8)} {dstOff srcOff k w n : Nat}
    (hle : dstOff ≤ srcOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hkw : k + w ≤ n) :
    AtomSep.Pure.readSlice
        (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k))
        (srcOff + k) w =
      AtomSep.Pure.readSlice bufBs (srcOff + k) w := by
  have hk_len : (AtomSep.Pure.readSlice bufBs srcOff k).length = k :=
    AtomSep.Pure.readSlice_length (by omega)
  exact AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hk_len]; omega) (Or.inr (by rw [hk_len]; omega))

theorem fwd_write_step {bufBs : List (BitVec 8)} {dstOff srcOff k w n : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length) (hkw : k + w ≤ n) :
    AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff k))
        (dstOff + k) (AtomSep.Pure.readSlice bufBs (srcOff + k) w) =
      AtomSep.Pure.writeSlice bufBs dstOff (AtomSep.Pure.readSlice bufBs srcOff (k + w)) := by
  have hk_len : (AtomSep.Pure.readSlice bufBs srcOff k).length = k :=
    AtomSep.Pure.readSlice_length (by omega)
  have hw_len : (AtomSep.Pure.readSlice bufBs (srcOff + k) w).length = w :=
    AtomSep.Pure.readSlice_length (by omega)
  conv => lhs; arg 2; rw [← hk_len]
  rw [writeSlice_append_right (by rw [hk_len, hw_len]; omega), readSlice_append_step]

theorem bwd_read_eq {bufBs : List (BitVec 8)} {dstOff srcOff rem w n : Nat}
    (hle : srcOff ≤ dstOff) (hdst : dstOff + n ≤ bufBs.length)
    (hsrc : srcOff + n ≤ bufBs.length) (hrem : rem ≤ n) (hw : w ≤ rem) :
    AtomSep.Pure.readSlice
        (AtomSep.Pure.writeSlice bufBs (dstOff + rem)
          (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem)))
        (srcOff + (rem - w)) w =
      AtomSep.Pure.readSlice bufBs (srcOff + (rem - w)) w := by
  have hr_len : (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem)).length = n - rem :=
    AtomSep.Pure.readSlice_length (by omega)
  exact AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [hr_len]; omega) (Or.inl (by omega))

theorem bwd_write_step {bufBs : List (BitVec 8)} {dstOff srcOff rem w n : Nat}
    (hdst : dstOff + n ≤ bufBs.length) (hsrc : srcOff + n ≤ bufBs.length)
    (hrem : rem ≤ n) (hw : w ≤ rem) :
    AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice bufBs (dstOff + rem)
          (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem)))
        (dstOff + (rem - w)) (AtomSep.Pure.readSlice bufBs (srcOff + (rem - w)) w) =
      AtomSep.Pure.writeSlice bufBs (dstOff + (rem - w))
        (AtomSep.Pure.readSlice bufBs (srcOff + (rem - w)) (n - (rem - w))) := by
  have hw_len : (AtomSep.Pure.readSlice bufBs (srcOff + (rem - w)) w).length = w :=
    AtomSep.Pure.readSlice_length (by omega)
  have hr_len : (AtomSep.Pure.readSlice bufBs (srcOff + rem) (n - rem)).length = n - rem :=
    AtomSep.Pure.readSlice_length (by omega)
  have hoff_eq : dstOff + rem = (dstOff + (rem - w)) +
      (AtomSep.Pure.readSlice bufBs (srcOff + (rem - w)) w).length := by rw [hw_len]; omega
  conv => lhs; arg 1; arg 2; rw [hoff_eq]
  rw [writeSlice_append_left (by rw [hw_len, hr_len]; omega)]
  have hsrc_eq : srcOff + rem = (srcOff + (rem - w)) + w := by omega
  rw [hsrc_eq, readSlice_append_step, show w + (n - rem) = n - (rem - w) by omega]

theorem drop_split_slice {bs : List (BitVec 8)} {a b : Nat} (len : Nat)
    (hab : a ≤ b) :
    bs.drop a = AtomSep.Pure.readSlice bs a (b - a) ++
      AtomSep.Pure.readSlice bs b len ++ bs.drop (b + len) := by
  unfold AtomSep.Pure.readSlice
  have h1 : bs.drop b = (bs.drop a).drop (b - a) := by
    rw [List.drop_drop, show a + (b - a) = b by omega]
  have h2 : bs.drop (b + len) = ((bs.drop a).drop (b - a)).drop len := by
    rw [List.drop_drop, List.drop_drop, show a + (b - a + len) = b + len by omega]
  rw [h1, h2, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem take_split_slice {bs : List (BitVec 8)} {a len b : Nat}
    (hab : a + len ≤ b) (hb : b ≤ bs.length) :
    bs.take b = bs.take a ++ AtomSep.Pure.readSlice bs a len ++
      AtomSep.Pure.readSlice bs (a + len) (b - (a + len)) := by
  have _ := hb
  unfold AtomSep.Pure.readSlice
  have h1 := List.take_add (l := bs) (i := a) (j := len)
  have h2 := List.take_add (l := bs) (i := a + len) (j := b - (a + len))
  rw [show a + len + (b - (a + len)) = b by omega] at h2
  rw [h2, h1]

private theorem bv_cancel_base (b x y z : BitVec 64) :
    ((b + x) - z) - (b + y) = (x - z) - y := by
  have h1 : ((((b + x) - z) - (b + y)) + (b + y)) + z = b + x := by
    rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
  have h2 : ((((x - z) - y) + (b + y)) + z) = b + x := by
    rw [show ((x - z) - y) + (b + y) = b + (((x - z) - y) + y) by
          rw [BitVec.add_comm b y, ← BitVec.add_assoc, BitVec.add_comm _ b],
        BitVec.sub_add_cancel, BitVec.add_assoc, BitVec.sub_add_cancel]
  have h3 : (((b + x) - z) - (b + y)) + (b + y) = ((x - z) - y) + (b + y) := by
    have := congrArg (· - z) (h1.trans h2.symm)
    simpa only [BitVec.add_sub_cancel] using this
  have := congrArg (· - (b + y)) h3
  simpa only [BitVec.add_sub_cancel] using this

theorem memmove_overlap_not_ls (base : BitVec 64) {dstOff srcOff n : Nat}
    (hn_lt : n < 2 ^ 63) (hov1 : dstOff < srcOff + n) (hov2 : srcOff < dstOff + n) :
    ¬ (((base + BitVec.ofNat 64 srcOff - BitVec.ofNat 64 n) -
        (base + BitVec.ofNat 64 dstOff)) ≤
       (0#64 - (BitVec.ofNat 64 n <<< 1))) := by
  rw [bv_cancel_base]
  let k := (dstOff + n) - srcOff
  have hk_pos : 1 ≤ k := by omega
  have hk_lt : k < 2 * n := by omega
  have heq_k : (BitVec.ofNat 64 srcOff - BitVec.ofNat 64 n) - BitVec.ofNat 64 dstOff =
      0#64 - BitVec.ofNat 64 k := by
    have hsum : BitVec.ofNat 64 srcOff + BitVec.ofNat 64 k =
        BitVec.ofNat 64 dstOff + BitVec.ofNat 64 n := by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, show srcOff + k = dstOff + n by omega]
    have hsub1 : (BitVec.ofNat 64 srcOff - BitVec.ofNat 64 n - BitVec.ofNat 64 dstOff) +
        BitVec.ofNat 64 dstOff + BitVec.ofNat 64 n + BitVec.ofNat 64 k =
        BitVec.ofNat 64 dstOff + BitVec.ofNat 64 n := by
      rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel, hsum]
    have hsub2 : (0#64 - BitVec.ofNat 64 k) + BitVec.ofNat 64 dstOff +
        BitVec.ofNat 64 n + BitVec.ofNat 64 k =
        BitVec.ofNat 64 dstOff + BitVec.ofNat 64 n := by
      rw [BitVec.add_assoc (0#64 - BitVec.ofNat 64 k), BitVec.add_assoc,
          BitVec.add_comm (BitVec.ofNat 64 dstOff + BitVec.ofNat 64 n) (BitVec.ofNat 64 k),
          ← BitVec.add_assoc (0#64 - BitVec.ofNat 64 k), BitVec.sub_add_cancel, BitVec.zero_add]
    have ha := congrArg (· - BitVec.ofNat 64 k) (hsub1.trans hsub2.symm)
    simp only [BitVec.add_sub_cancel] at ha
    have hb := congrArg (· - BitVec.ofNat 64 n) ha
    simp only [BitVec.add_sub_cancel] at hb
    have hc := congrArg (· - BitVec.ofNat 64 dstOff) hb
    simpa only [BitVec.add_sub_cancel] using hc
  have hshl : (BitVec.ofNat 64 n <<< 1) = BitVec.ofNat 64 (2 * n) := by
    apply BitVec.eq_of_toNat_eq
    let M := 2 ^ 64
    have hM : 2 * 2 ^ 63 = M := rfl
    have hnM : n < M := by omega
    have h2nM : n * 2 < M := by omega
    have h2nM' : 2 * n < M := by omega
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change ((n % M) <<< 1) % M = (2 * n) % M
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt hnM,
        Nat.mod_eq_of_lt h2nM, Nat.mod_eq_of_lt h2nM', Nat.mul_comm]
  rw [heq_k, hshl, BitVec.le_def]
  let M := 2 ^ 64
  have hM : 2 * 2 ^ 63 = M := rfl
  have hk_neg : (0#64 - BitVec.ofNat 64 k).toNat = M - k := by
    rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < M by omega),
        Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hn_neg : (0#64 - BitVec.ofNat 64 (2 * n)).toNat = M - 2 * n := by
    rw [BitVec.toNat_sub, show (0#64 : BitVec 64).toNat = 0 from rfl,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 * n < M by omega),
        Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [hk_neg, hn_neg]
  omega

theorem memmove_src_end (src x2 : BitVec 64) :
    (src - x2) + (x2 <<< 1) = src + x2 := by
  have h2 : x2 <<< 1 = x2 + x2 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_two]
  rw [h2, ← BitVec.add_assoc, BitVec.sub_add_cancel]

theorem sub_add_ofNat_eq (base : BitVec 64) {n k : Nat} (hk : k ≤ n) :
    (base + BitVec.ofNat 64 n) - (base + BitVec.ofNat 64 k) = BitVec.ofNat 64 (n - k) := by
  have hc := bv_cancel_base base (BitVec.ofNat 64 n) (BitVec.ofNat 64 k) 0#64
  simp only [BitVec.sub_zero] at hc
  rw [hc, bv64_ofNat_sub hk]

theorem add_ofNat_eq_iff (base : BitVec 64) {k n : Nat} (hk : k < 2 ^ 64) (hn : n < 2 ^ 64) :
    (base + BitVec.ofNat 64 k = base + BitVec.ofNat 64 n) ↔ k = n := by
  constructor
  · intro h
    have hsub : (base + BitVec.ofNat 64 k) - base = (base + BitVec.ofNat 64 n) - base :=
      congrArg (· - base) h
    rw [BitVec.add_comm base, BitVec.add_sub_cancel,
        BitVec.add_comm base, BitVec.add_sub_cancel] at hsub
    have ht := congrArg BitVec.toNat hsub
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hn] using ht
  · intro h; subst h; rfl

theorem lsr3_ofNat_eq {rem : Nat} (hrem : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem) >>> 3 = BitVec.ofNat 64 (rem / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem, Nat.shiftRight_eq_div_pow]
  change rem / 8 = (rem / 8) % 2 ^ 64
  rw [Nat.mod_eq_of_lt (by omega)]

theorem and_not7_ofNat_eq {rem : Nat} (hrem : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem) &&& 0xfffffffffffffff8#64 = BitVec.ofNat 64 ((rem / 8) * 8) := by
  apply BitVec.eq_of_toNat_eq
  have hm : (0xfffffffffffffff8#64 : BitVec 64) = BitVec.allOnes 64 <<< 3 := by decide
  rw [hm, ← AtomSep.Pure.ushiftRight_shiftLeft_eq_and_allOnes (BitVec.ofNat 64 rem) 3]
  have h3 : (2 : Nat) ^ 3 = 8 := by decide
  have hlt : (rem / 8) * 8 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_mul_le_self rem 8) hrem
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hrem, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, h3,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem sub_lsl3_div8_eq {rem : Nat} (hrem : rem < 2 ^ 64) :
    BitVec.ofNat 64 rem - ((BitVec.ofNat 64 (rem / 8)) <<< 3) = BitVec.ofNat 64 (rem % 8) := by
  have hshl : (BitVec.ofNat 64 (rem / 8)) <<< 3 = BitVec.ofNat 64 ((rem / 8) * 8) := by
    apply BitVec.eq_of_toNat_eq
    let M := 2 ^ 64
    have hM : rem < M := hrem
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    change (((rem / 8) % M) <<< 3) % M = ((rem / 8) * 8) % M
    rw [Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl,
        Nat.mod_eq_of_lt (show rem / 8 < M by omega)]
  rw [hshl, bv64_ofNat_sub (Nat.div_mul_le_self rem 8),
      show rem - (rem / 8) * 8 = rem % 8 by omega]

theorem and_7_ofNat_eq (rem : Nat) :
    (BitVec.ofNat 64 rem) &&& 7#64 = BitVec.ofNat 64 (rem % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show rem % 8 < 2 ^ 64 by omega)]
  exact Nat.mod_mod_of_dvd rem (by decide)

theorem add_ofNat_le_iff {base : BitVec 64} {a b : Nat}
    (ha : base.toNat + a < 2 ^ 64) (hb : base.toNat + b < 2 ^ 64) :
    (base + BitVec.ofNat 64 a ≤ base + BitVec.ofNat 64 b) ↔ a ≤ b := by
  let M := 2 ^ 64
  have haM : base.toNat + a < M := ha
  have hbM : base.toNat + b < M := hb
  have ha0 : a < M := by omega
  have hb0 : b < M := by omega
  rw [BitVec.le_def, BitVec.toNat_add, BitVec.toNat_add,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (base.toNat + a % M) % M ≤ (base.toNat + b % M) % M ↔ a ≤ b
  rw [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0,
      Nat.mod_eq_of_lt haM, Nat.mod_eq_of_lt hbM]
  omega

end VerifiedLibraries.MuslRust.Pure
end
