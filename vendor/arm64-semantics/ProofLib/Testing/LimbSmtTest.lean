/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.BV.Flags
import ProofLib.BV.LimbSmt

/-!
# End-to-End Proof-Producing `limb_smt` Test Suite (`ProofLib.Testing.LimbSmtTest`)

Exercises the full `limb_smt` → Rust `bv-smt --solve-limb` → zero-TCB `ProofLib.BV.LimbCert`
reflective verification pipeline across real-world multi-limb cryptographic patterns:
1. 64×64→128 `MUL`+`UMULH` widening product and 2-product column MAC,
2. 128-bit `ADDS`+`ADC` carry-chain and 4-limb 64-bit squaring carry-chain (`L + H * 2^256 = x^2`),
3. 128-bit `ADDS`+`CINC` conditional-increment carry step,
4. Radix-`2^51` 5-limb carry propagation and Solinas reduction modulo `2^255 - 19`,
5. Radix-`2^52` 5-limb CIOS Montgomery multiplication (`R = 2^260`, `u * R ≡ a * b (mod L)`),
6. Radix-`2^64` 6-limb CIOS Montgomery step (`R = 2^384`, `p = P_384`),
7. Radix-`2^26` 5-limb carry propagation and fold modulo `2^130 - 5`,
8. 32-bit Barrett reduction (`q = 3329`) and 16-bit Montgomery reduction (`R = 2^16`, `q = 3329`),
9. `limb_smt [id1, ...]` definition-unfolding syntax, `Int` and `BitVec` goal shapes,
10. Negative `#guard_msgs` tests on false polynomial identities and false modular congruences,
11. Strict `#print axioms` `#guard_msgs` checks confirming `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.LimbSmtTest

/-! ## Helper Definitions -/

/-- Value of a 128-bit `(hi, lo)` pair of 64-bit limbs. -/
def pair128 (hi lo : BitVec 64) : Nat :=
  hi.toNat * 2 ^ 64 + lo.toNat

/-- Value of a 5-limb radix-`2^51` integer. -/
def limbVal51 (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + l1 * 2 ^ 51 + l2 * 2 ^ 102 + l3 * 2 ^ 153 + l4 * 2 ^ 204

/-- Value of a 5-limb radix-`2^52` integer. -/
def limbVal52 (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + l1 * 2 ^ 52 + l2 * 2 ^ 104 + l3 * 2 ^ 156 + l4 * 2 ^ 208

/-- Value of a 6-limb radix-`2^64` integer. -/
def limbVal64_6 (l0 l1 l2 l3 l4 l5 : Nat) : Nat :=
  l0 + l1 * 2 ^ 64 + l2 * 2 ^ 128 + l3 * 2 ^ 192 + l4 * 2 ^ 256 + l5 * 2 ^ 320

/-- Value of a 5-limb radix-`2^26` integer. -/
def limbVal26 (l0 l1 l2 l3 l4 : Nat) : Nat :=
  l0 + l1 * 2 ^ 26 + l2 * 2 ^ 52 + l3 * 2 ^ 78 + l4 * 2 ^ 104

/-- 32-bit Barrett partial reduction for modulus `3329` (`floor(2^32 / 3329) = 0x13afb7`). -/
def barrettPartialNat (x : BitVec 32) : Nat :=
  (((x.zeroExtend 64 * 0x13afb7#64) >>> 32).truncate 32 * 0xfffff2ff#32 + x).toNat

/-- Standard 253-bit prime group order `L = 2^252 + 27742317777372353535851937790883648493`. -/
def modL : Nat :=
  7237005577332262213973186563042994240857116359379907606001950938285454250989

/-- Standard 384-bit prime `P_384 = 2^384 - 2^128 - 2^96 + 2^32 - 1`. -/
def modP384 : Nat :=
  2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1

/-! ## 1. 64×64→128 `MUL`+`UMULH` Widening Product & 2-Product Column MAC -/

theorem umulh_mul_pair128 (x y : BitVec 64) :
    let umulh : BitVec 64 := ((x.zeroExtend 128 * y.zeroExtend 128) >>> 64).truncate 64
    pair128 umulh (x * y) = x.toNat * y.toNat := by
  limb_smt [pair128]

theorem two_prod_column_mac (hIn y a z b : BitVec 64) :
    let lo1 := y * a
    let hi1 : BitVec 64 := ((y.zeroExtend 128 * a.zeroExtend 128) >>> 64).truncate 64
    let lo2 := z * b
    let hi2 : BitVec 64 := ((z.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64
    let s1 := hIn + lo1
    let c1 := (AtomSep.addPState hIn lo1).c
    let s2 := s1 + lo2
    let c2 := (AtomSep.addPState s1 lo2).c
    let hOut : Nat := hi1.toNat + hi2.toNat + c1.toNat + c2.toNat
    hIn.toNat + y.toNat * a.toNat + z.toNat * b.toNat = s2.toNat + hOut * 2 ^ 64 := by
  limb_smt

/-! ## 2. 128-Bit `ADDS`+`ADC` Carry-Chain & 4-Limb 64-Bit Squaring Carry-Chain -/

theorem adds_adc_128_no_overflow (hi1 lo1 hi2 lo2 : BitVec 64)
    (hnoov : hi1.toNat + hi2.toNat + 1 < 2 ^ 64) :
    pair128 (AtomSep.AddWithCarry hi1 hi2 (AtomSep.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi1 lo1 + pair128 hi2 lo2 := by
  limb_smt [pair128]

theorem adds_adc64_128_exact (hi1 lo1 hi2 lo2 : BitVec 64)
    (hnoov : pair128 hi1 lo1 + pair128 hi2 lo2 < 2 ^ 128) :
    pair128 (Arm64.AddWithCarry64 hi1 hi2 (AtomSep.addPState lo1 lo2).c).1 (lo1 + lo2) =
      pair128 hi1 lo1 + pair128 hi2 lo2 := by
  limb_smt [pair128]

theorem four_limb_64_square_carry_chain (x0 x1 x2 x3 : Nat) :
    let d0 := x0 * x0
    let d1 := 2 * x0 * x1
    let d2 := 2 * x0 * x2 + x1 * x1
    let d3 := 2 * x0 * x3 + 2 * x1 * x2
    let d4 := 2 * x1 * x3 + x2 * x2
    let d5 := 2 * x2 * x3
    let d6 := x3 * x3
    let r0 := d0 % 2 ^ 64; let c0 := d0 / 2 ^ 64
    let s1 := d1 + c0;     let r1 := s1 % 2 ^ 64; let c1 := s1 / 2 ^ 64
    let s2 := d2 + c1;     let r2 := s2 % 2 ^ 64; let c2 := s2 / 2 ^ 64
    let s3 := d3 + c2;     let r3 := s3 % 2 ^ 64; let c3 := s3 / 2 ^ 64
    let s4 := d4 + c3;     let r4 := s4 % 2 ^ 64; let c4 := s4 / 2 ^ 64
    let s5 := d5 + c4;     let r5 := s5 % 2 ^ 64; let c5 := s5 / 2 ^ 64
    let s6 := d6 + c5;     let r6 := s6 % 2 ^ 64; let r7 := s6 / 2 ^ 64
    let low := r0 + r1 * 2 ^ 64 + r2 * 2 ^ 128 + r3 * 2 ^ 192
    let high := r4 + r5 * 2 ^ 64 + r6 * 2 ^ 128 + r7 * 2 ^ 192
    let x := x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192
    low + high * 2 ^ 256 = x ^ 2 := by
  limb_smt

/-! ## 3. 128-Bit `ADDS`+`CINC` Carry Step -/

theorem adds_cinc_128_step (hi lo1 c : BitVec 64)
    (hhi : hi.toNat + 1 < 2 ^ 64) :
    let hi' := if decide (lo1.toNat + c.toNat < 2 ^ 64) then hi else hi + 1#64
    pair128 hi' (lo1 + c) = pair128 hi lo1 + c.toNat := by
  limb_smt [pair128]

theorem adds_cinc_128_mod (hi lo1 c : BitVec 64) :
    let hi' := if decide (lo1.toNat + c.toNat < 2 ^ 64) then hi else hi + 1#64
    pair128 hi' (lo1 + c) % 2 ^ 128 = (pair128 hi lo1 + c.toNat) % 2 ^ 128 := by
  limb_smt [pair128]

/-! ## 4. Radix-`2^51` 5-Limb Carry & Solinas Reduction mod `(2^255 - 19)` -/

theorem radix51_carry_solinas_nat (a0 a1 a2 a3 a4 : Nat) :
    let c0 := a0 / 2 ^ 51; let b0 := a0 % 2 ^ 51
    let s1 := a1 + c0;     let c1 := s1 / 2 ^ 51; let b1 := s1 % 2 ^ 51
    let s2 := a2 + c1;     let c2 := s2 / 2 ^ 51; let b2 := s2 % 2 ^ 51
    let s3 := a3 + c2;     let c3 := s3 / 2 ^ 51; let b3 := s3 % 2 ^ 51
    let s4 := a4 + c3;     let c4 := s4 / 2 ^ 51; let b4 := s4 % 2 ^ 51
    let r0 := b0 + 19 * c4
    limbVal51 r0 b1 b2 b3 b4 % (2 ^ 255 - 19) =
      limbVal51 a0 a1 a2 a3 a4 % (2 ^ 255 - 19) := by
  limb_smt [limbVal51]

theorem radix51_bv64_shift_mask_carry (a0 a1 a2 a3 a4 : BitVec 64)
    (ha1 : a1.toNat < 2 ^ 63) (ha2 : a2.toNat < 2 ^ 63)
    (ha3 : a3.toNat < 2 ^ 63) (ha4 : a4.toNat < 2 ^ 63) :
    let mask : BitVec 64 := 0x7ffffffffffff#64
    let c0 := a0 >>> 51; let b0 := a0 &&& mask
    let s1 := a1 + c0;   let c1 := s1 >>> 51; let b1 := s1 &&& mask
    let s2 := a2 + c1;   let c2 := s2 >>> 51; let b2 := s2 &&& mask
    let s3 := a3 + c2;   let c3 := s3 >>> 51; let b3 := s3 &&& mask
    let s4 := a4 + c3;   let c4 := s4 >>> 51; let b4 := s4 &&& mask
    let r0 := b0.toNat + 19 * c4.toNat
    limbVal51 r0 b1.toNat b2.toNat b3.toNat b4.toNat % (2 ^ 255 - 19) =
      limbVal51 a0.toNat a1.toNat a2.toNat a3.toNat a4.toNat % (2 ^ 255 - 19) := by
  limb_smt [limbVal51]

/-! ## 5. Radix-`2^52` 5-Limb CIOS Montgomery Multiplication (`R = 2^260`, `p = L`) -/

theorem radix52_cios_mont_step (t0 t1 t2 t3 t4 a0 a1 a2 a3 a4 bi : Nat) :
    let l0 : Nat := 671914833335277
    let l1 : Nat := 3916664325105025
    let l2 : Nat := 1367801
    let l3 : Nat := 0
    let l4 : Nat := 17592186044416
    let pinv : Nat := 1439961107955227
    -- Multiply-accumulate `t + a * bi` in radix `2^52`
    let p0 := t0 + a0 * bi;            let s0 := p0 % 2 ^ 52; let mc0 := p0 / 2 ^ 52
    let p1 := t1 + a1 * bi + mc0;      let s1 := p1 % 2 ^ 52; let mc1 := p1 / 2 ^ 52
    let p2 := t2 + a2 * bi + mc1;      let s2 := p2 % 2 ^ 52; let mc2 := p2 / 2 ^ 52
    let p3 := t3 + a3 * bi + mc2;      let s3 := p3 % 2 ^ 52; let mc3 := p3 / 2 ^ 52
    let p4 := t4 + a4 * bi + mc3;      let s4 := p4 % 2 ^ 52; let s5 := p4 / 2 ^ 52
    -- Montgomery reduction step `m = (s0 * pinv) % 2^52`, divide by `2^52`
    let m := (s0 * pinv) % 2 ^ 52
    let q0 := (s0 + m * l0) / 2 ^ 52
    let q1 := s1 + m * l1 + q0;        let u0 := q1 % 2 ^ 52; let rc1 := q1 / 2 ^ 52
    let q2 := s2 + m * l2 + rc1;       let u1 := q2 % 2 ^ 52; let rc2 := q2 / 2 ^ 52
    let q3 := s3 + m * l3 + rc2;       let u2 := q3 % 2 ^ 52; let rc3 := q3 / 2 ^ 52
    let q4 := s4 + m * l4 + rc3;       let u3 := q4 % 2 ^ 52; let rc4 := q4 / 2 ^ 52
    let u4 := s5 + rc4
    (limbVal52 u0 u1 u2 u3 u4 * 2 ^ 52) % modL =
      (limbVal52 t0 t1 t2 t3 t4 + limbVal52 a0 a1 a2 a3 a4 * bi) % modL := by
  limb_smt [limbVal52]

theorem radix52_cios_mont_mul_5round (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Nat) :
    let pinv : Nat := 1439961107955227
    let aVal := limbVal52 a0 a1 a2 a3 a4
    let s0 := aVal * b0
    let m0 := (s0 * pinv) % 2 ^ 52
    let t1 := (s0 + m0 * modL) / 2 ^ 52
    let s1 := t1 + aVal * b1
    let m1 := (s1 * pinv) % 2 ^ 52
    let t2 := (s1 + m1 * modL) / 2 ^ 52
    let s2 := t2 + aVal * b2
    let m2 := (s2 * pinv) % 2 ^ 52
    let t3 := (s2 + m2 * modL) / 2 ^ 52
    let s3 := t3 + aVal * b3
    let m3 := (s3 * pinv) % 2 ^ 52
    let t4 := (s3 + m3 * modL) / 2 ^ 52
    let s4 := t4 + aVal * b4
    let m4 := (s4 * pinv) % 2 ^ 52
    let u := (s4 + m4 * modL) / 2 ^ 52
    (u * 2 ^ 260) % modL = (limbVal52 a0 a1 a2 a3 a4 * limbVal52 b0 b1 b2 b3 b4) % modL := by
  limb_smt [limbVal52]

/-! ## 6. Radix-`2^64` 6-Limb CIOS Montgomery Step (`R = 2^384`, `p = P_384`) -/

theorem radix64_6limb_cios_step (t0 t1 t2 t3 t4 t5 a0 a1 a2 a3 a4 a5 bi : Nat) :
    let p0 : Nat := 0xffffffff
    let p1 : Nat := 0xffffffff00000000
    let p2 : Nat := 0xfffffffffffffffe
    let p3 : Nat := 0xffffffffffffffff
    let p4 : Nat := 0xffffffffffffffff
    let p5 : Nat := 0xffffffffffffffff
    let pinv : Nat := 0x100000001
    let w0 := t0 + a0 * bi;          let s0 := w0 % 2 ^ 64; let mc0 := w0 / 2 ^ 64
    let w1 := t1 + a1 * bi + mc0;    let s1 := w1 % 2 ^ 64; let mc1 := w1 / 2 ^ 64
    let w2 := t2 + a2 * bi + mc1;    let s2 := w2 % 2 ^ 64; let mc2 := w2 / 2 ^ 64
    let w3 := t3 + a3 * bi + mc2;    let s3 := w3 % 2 ^ 64; let mc3 := w3 / 2 ^ 64
    let w4 := t4 + a4 * bi + mc3;    let s4 := w4 % 2 ^ 64; let mc4 := w4 / 2 ^ 64
    let w5 := t5 + a5 * bi + mc4;    let s5 := w5 % 2 ^ 64; let s6 := w5 / 2 ^ 64
    let m := (s0 * pinv) % 2 ^ 64
    let q0 := (s0 + m * p0) / 2 ^ 64
    let q1 := s1 + m * p1 + q0;      let u0 := q1 % 2 ^ 64; let rc1 := q1 / 2 ^ 64
    let q2 := s2 + m * p2 + rc1;     let u1 := q2 % 2 ^ 64; let rc2 := q2 / 2 ^ 64
    let q3 := s3 + m * p3 + rc2;     let u2 := q3 % 2 ^ 64; let rc3 := q3 / 2 ^ 64
    let q4 := s4 + m * p4 + rc3;     let u3 := q4 % 2 ^ 64; let rc4 := q4 / 2 ^ 64
    let q5 := s5 + m * p5 + rc4;     let u4 := q5 % 2 ^ 64; let rc5 := q5 / 2 ^ 64
    let q6 := s6 + rc5;              let u5 := q6 % 2 ^ 64; let u6 := q6 / 2 ^ 64
    ((limbVal64_6 u0 u1 u2 u3 u4 u5 + u6 * 2 ^ 384) * 2 ^ 64) % modP384 =
      (limbVal64_6 t0 t1 t2 t3 t4 t5 + limbVal64_6 a0 a1 a2 a3 a4 a5 * bi) % modP384 := by
  limb_smt [limbVal64_6]

/-! ## 7. Radix-`2^26` 5-Limb Carry & Fold mod `(2^130 - 5)` -/

theorem radix26_carry_fold_mod130 (d0 d1 d2 d3 d4 : Nat) :
    let h0 := d0 % 2 ^ 26; let c0 := d0 / 2 ^ 26
    let s1 := d1 + c0;     let h1 := s1 % 2 ^ 26; let c1 := s1 / 2 ^ 26
    let s2 := d2 + c1;     let h2 := s2 % 2 ^ 26; let c2 := s2 / 2 ^ 26
    let s3 := d3 + c2;     let h3 := s3 % 2 ^ 26; let c3 := s3 / 2 ^ 26
    let s4 := d4 + c3;     let h4 := s4 % 2 ^ 26; let c4 := s4 / 2 ^ 26
    let h0' := h0 + 5 * c4
    let h0'' := h0' % 2 ^ 26; let c0' := h0' / 2 ^ 26
    let h1' := h1 + c0'
    limbVal26 h0'' h1' h2 h3 h4 % (2 ^ 130 - 5) =
      limbVal26 d0 d1 d2 d3 d4 % (2 ^ 130 - 5) := by
  limb_smt [limbVal26]

/-! ## 8. 32-Bit Barrett Reduction & 16-Bit Montgomery Reduction (`q = 3329`) -/

theorem barrett32_mod_3329 (x : BitVec 32) :
    (((x.zeroExtend 64 * 0x13afb7#64) >>> 32).truncate 32 * 0xfffff2ff#32 + x).toNat % 3329 =
      x.toNat % 3329 := by
  limb_smt

theorem barrett32_partial_unfold (x : BitVec 32) :
    barrettPartialNat x % 3329 = x.toNat % 3329 := by
  limb_smt [barrettPartialNat]

theorem mont16_red_nat (a : Nat) :
    let m := (a * 3327) % 2 ^ 16
    let t := (a + m * 3329) / 2 ^ 16
    (t * 2 ^ 16) % 3329 = a % 3329 := by
  limb_smt

theorem mont16_red_bv32 (a : BitVec 32) (ha : a.toNat < 3329 * 2 ^ 16) :
    let m : BitVec 16 := a.truncate 16 * 3327#16
    let s : BitVec 32 := a + m.zeroExtend 32 * 3329#32
    let t : BitVec 16 := (s >>> 16).truncate 16
    (t.toNat * 2 ^ 16) % 3329 = a.toNat % 3329 := by
  limb_smt

/-! ## 9. `Int` / `BitVec` Goal Shapes & `limb_smt [id1, ...]` Unfolding Syntax -/

theorem barrett32_bv_eq (x t : BitVec 32) :
    t * 0xfffff2ff#32 + x = x - t * 3329#32 := by
  limb_smt

theorem int_exact_poly_eq (a b c : Int) (hc : c = a + b) :
    c ^ 2 - a ^ 2 - b ^ 2 = 2 * a * b := by
  limb_smt

theorem int_mod_congruence (a b : Int) :
    ((a + 2 ^ 16 * b) * 3329 + a) % 3329 = a % 3329 := by
  limb_smt

theorem unfold_pair128_syntax (hi1 lo1 hi2 lo2 : BitVec 64)
    (h1 : hi1 = hi2) (h2 : lo1 = lo2) :
    pair128 hi1 lo1 = pair128 hi2 lo2 := by
  limb_smt [pair128]

/-- 3-limb `ADDS` + `ADCS` + `ADC` chain verifying canonical carry-flag sharing across
    `AtomSep.addPState`, `AtomSep.adcVal`, and `AtomSep.adcPState`. -/
theorem adds_adcs_adc_192_chain (a0 a1 a2 b0 b1 b2 : BitVec 64)
    (hnoov : a2.toNat + b2.toNat + 1 < 2 ^ 64) :
    let s0 := a0 + b0
    let c0 := (AtomSep.addPState a0 b0).c
    let s1 := AtomSep.adcVal a1 b1 c0
    let c1 := (AtomSep.adcPState a1 b1 c0).c
    let s2 := AtomSep.adcVal a2 b2 c1
    s0.toNat + s1.toNat * 2 ^ 64 + s2.toNat * 2 ^ 128 =
      (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128) +
      (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128) := by
  limb_smt

/-- Left-hand constant Barrett reduction (`0xfffff2ff#32 * q + x`) exercises `constOnLeft = true`. -/
theorem barrett32_mod_3329_const_left (x : BitVec 32) :
    (0xfffff2ff#32 * ((x.zeroExtend 64 * 0x13afb7#64) >>> 32).truncate 32 + x).toNat % 3329 =
      x.toNat % 3329 := by
  limb_smt

/-- Wide-exponent `Int` modular congruence (`2^384`, exceeding `exponentiation.threshold = 256`). -/
theorem int_mod_p384_wide_pow (x k : Int) :
    (x + k * ((2 : Int) ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1)) %
        ((2 : Int) ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) =
      x % ((2 : Int) ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1) := by
  limb_smt

/-- Wide-exponent `Int` Euclidean division (`2^260`, exceeding `exponentiation.threshold = 256`). -/
theorem int_ediv_emod_wide_pow (x : Int) :
    (x / (2 : Int) ^ 260) * (2 : Int) ^ 260 + x % (2 : Int) ^ 260 = x := by
  limb_smt

/-! ## 10. Negative `#guard_msgs` Tests (Clean Rejection of False Goals) -/

/--
error: limb_smt: unable to eliminate remainder (3 nonzero term(s))
-/
#guard_msgs in
theorem false_poly_identity_rejected (a b : Int) : a + b = a * b := by
  limb_smt

/--
error: limb_smt: unable to eliminate remainder (1 nonzero term(s))
-/
#guard_msgs in
theorem false_mod_p_congruence_rejected (a : Nat) : (a + 1) % 3329 = a % 3329 := by
  limb_smt

/--
error: limb_smt: expected an equality on `Int`, `Nat`, or `BitVec w`, got type:
  Bool
-/
#guard_msgs in
theorem non_arith_goal_rejected (b : Bool) : b = b := by
  limb_smt

/-! ## 11. Strict Axiom Hygiene (`[propext, Classical.choice, Quot.sound]` Only) -/

/--
info: 'ProofLib.Testing.LimbSmtTest.umulh_mul_pair128' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms umulh_mul_pair128

/--
info: 'ProofLib.Testing.LimbSmtTest.two_prod_column_mac' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_prod_column_mac

/--
info: 'ProofLib.Testing.LimbSmtTest.adds_adc_128_no_overflow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms adds_adc_128_no_overflow

/--
info: 'ProofLib.Testing.LimbSmtTest.four_limb_64_square_carry_chain' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms four_limb_64_square_carry_chain

/--
info: 'ProofLib.Testing.LimbSmtTest.adds_cinc_128_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms adds_cinc_128_step

/--
info: 'ProofLib.Testing.LimbSmtTest.radix51_carry_solinas_nat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms radix51_carry_solinas_nat

/--
info: 'ProofLib.Testing.LimbSmtTest.radix52_cios_mont_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms radix52_cios_mont_step

/--
info: 'ProofLib.Testing.LimbSmtTest.radix52_cios_mont_mul_5round' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms radix52_cios_mont_mul_5round

/--
info: 'ProofLib.Testing.LimbSmtTest.radix64_6limb_cios_step' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms radix64_6limb_cios_step

/--
info: 'ProofLib.Testing.LimbSmtTest.radix26_carry_fold_mod130' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms radix26_carry_fold_mod130

/--
info: 'ProofLib.Testing.LimbSmtTest.barrett32_mod_3329' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms barrett32_mod_3329

/--
info: 'ProofLib.Testing.LimbSmtTest.mont16_red_nat' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms mont16_red_nat

/--
info: 'ProofLib.Testing.LimbSmtTest.mont16_red_bv32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms mont16_red_bv32

/--
info: 'ProofLib.Testing.LimbSmtTest.barrett32_bv_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms barrett32_bv_eq

end ProofLib.Testing.LimbSmtTest
