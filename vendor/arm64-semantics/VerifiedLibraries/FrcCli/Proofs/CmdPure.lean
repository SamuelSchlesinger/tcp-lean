/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Codec.CmdCli

/-!
# Pure Wire Model for `frc_cmd` Helpers (`VerifiedLibraries.FrcCli.Proofs.CmdPure`)

Defines the pure wire encoders/decoders and count-prefixed script parser matching
`Implementation/frc_cmd_helpers.{h,c}`:
- `u32leBytes`, `frameBytes`, and the 8 single-call response frame encodings
  (`respEmptyBytes`, `respU8Bytes`, `respBoolBytes`, `respU32leBytes`, `respI32leBytes`,
  `respOptU32leBytes`, `respBytesFrame`, `respOptCstrBytes`).
- Typed argument decoders (`decodeArgI32le`, `decodeArgOptU32le`, `decodeArgCstr`).
- Count-prefixed script parser (`parseCmdOne`, `parseCmdCount`, `parseCountedScript`) matching
  `frc_cmd_parse_next` and `frc_cmd_dispatch` (`[n_cmds: u32le]` + `n_cmds` commands + trailing-byte
  check).
-/

set_option autoImplicit false

namespace VerifiedLibraries.FrcCli.CmdPure

open Specs.Codec.CmdCli

/-- 4-byte little-endian encoding of `v : BitVec 32`. -/
@[expose] public def u32leBytes (v : BitVec 32) : List (BitVec 8) :=
  [v.truncate 8, (v >>> 8).truncate 8, (v >>> 16).truncate 8, (v >>> 24).truncate 8]

/-- `u32le(payload.length) ++ payload` matching `frc_cmd_buf_frame` (`payload.length < 2 ^ 32`). -/
@[expose] public def frameBytes (payload : List (BitVec 8)) : List (BitVec 8) :=
  u32leBytes (BitVec.ofNat 32 payload.length) ++ payload

@[expose] public def respEmptyBytes : List (BitVec 8) := frameBytes []
@[expose] public def respU8Bytes (v : BitVec 8) : List (BitVec 8) := frameBytes [v]
@[expose] public def respBoolBytes (v : Bool) : List (BitVec 8) :=
  frameBytes [if v then 1#8 else 0#8]
@[expose] public def respU32leBytes (v : BitVec 32) : List (BitVec 8) :=
  frameBytes (u32leBytes v)
@[expose] public def respI32leBytes (v : BitVec 32) : List (BitVec 8) :=
  frameBytes (u32leBytes v)
@[expose] public def respOptU32leBytes : Option (BitVec 32) → List (BitVec 8)
  | none => frameBytes [0#8]
  | some v => frameBytes (1#8 :: u32leBytes v)
@[expose] public def respBytesFrame (bs : List (BitVec 8)) : List (BitVec 8) :=
  frameBytes bs
@[expose] public def respOptCstrBytes : Option (List (BitVec 8)) → List (BitVec 8)
  | none => frameBytes [0#8]
  | some bs => frameBytes (1#8 :: bs)

/-- Decode 4 little-endian bytes into `BitVec 32`. -/
@[expose] public def decodeU32le (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
    (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)

/-- Decode a 4-byte `i32le` argument slice (`frc_cmd_arg_i32le`). -/
@[expose] public def decodeArgI32le : List (BitVec 8) → Option (BitVec 32)
  | [b0, b1, b2, b3] => some (decodeU32le b0 b1 b2 b3)
  | _ => none

/-- Decode a tagged optional `u32le` argument slice (`frc_cmd_arg_opt_u32le`). -/
@[expose] public def decodeArgOptU32le : List (BitVec 8) → Option (Option (BitVec 32))
  | [0#8] => some none
  | [1#8, b0, b1, b2, b3] => some (some (decodeU32le b0 b1 b2 b3))
  | _ => none

/-- Decode a NUL-free byte argument (`frc_cmd_arg_cstr`). -/
@[expose] public def decodeArgCstr (bs : List (BitVec 8)) : Option (List (BitVec 8)) :=
  if bs.contains 0#8 then none else some bs

/-- Parse one command (`op:u8, nargs:u8, nargs x (len:u32le, bytes)`) from `bs`, returning the
    command and remaining bytes (`frc_cmd_parse_next`). -/
@[expose] public def parseCmdOne : List (BitVec 8) → Option (Cmd × List (BitVec 8))
  | op :: nargs :: rest => do
    let (args, rem) ← readArgs nargs.toNat rest
    pure (⟨op, args⟩, rem)
  | _ => none

/-- Parse exactly `k` commands from `bs`, returning the commands and remaining bytes. -/
@[expose] public def parseCmdCount : Nat → List (BitVec 8) → Option (List Cmd × List (BitVec 8))
  | 0, bs => some ([], bs)
  | k + 1, bs => do
    let (c, rest) ← parseCmdOne bs
    let (cs, rem) ← parseCmdCount k rest
    pure (c :: cs, rem)

/-- Parse a `[n_cmds: u32le]`-prefixed command script with zero trailing bytes (`frc_cmd_dispatch`). -/
@[expose] public def parseCountedScript : List (BitVec 8) → Option (List Cmd)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n := (decodeU32le b0 b1 b2 b3).toNat
    match parseCmdCount n rest with
    | some (cmds, []) => some cmds
    | _ => none
  | _ => none

public theorem u32leBytes_eq_cmdCli (n : Nat) :
    u32leBytes (BitVec.ofNat 32 n) = Specs.Codec.CmdCli.u32le n := by
  unfold u32leBytes Specs.Codec.CmdCli.u32le
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply BitVec.eq_of_toNat_eq <;>
    simp [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat] <;>
    omega

public theorem frameBytes_eq_cmdCli (payload : List (BitVec 8)) :
    frameBytes payload = Specs.Codec.CmdCli.frame payload := by
  unfold frameBytes Specs.Codec.CmdCli.frame
  rw [u32leBytes_eq_cmdCli]

public theorem u32leBytes_length (v : BitVec 32) : (u32leBytes v).length = 4 := rfl

public theorem frameBytes_length (payload : List (BitVec 8)) :
    (frameBytes payload).length = 4 + payload.length := by
  simp [frameBytes, u32leBytes_length]

public theorem decodeU32le_toNat (b0 b1 b2 b3 : BitVec 8) :
    (decodeU32le b0 b1 b2 b3).toNat =
      b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat + 2 ^ 24 * b3.toNat := by
  have heq : decodeU32le b0 b1 b2 b3 = ((b3 ++ b2) ++ (b1 ++ b0)).cast (by decide) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    unfold decodeU32le
    have hge8 : ∀ (x : BitVec 8) (k : Nat), 8 ≤ k → x.getLsbD k = false := by
      intro x k hk
      simp only [BitVec.getLsbD]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.zeroExtend,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, decide_true,
      Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show i < 24 by omega]
    · by_cases h16 : i < 16
      · simp [h8, h16, show i < 24 by omega, show i - 8 < 32 by omega, hge8 b0 i (by omega)]
      · by_cases h24 : i < 24
        · simp [h8, h16, h24, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
            show i - 16 < 8 by omega, hge8 b0 i (by omega), hge8 b1 (i - 8) (by omega)]
        · simp [h8, h16, h24, show i - 8 < 32 by omega, show i - 16 < 32 by omega,
            show i - 24 < 32 by omega, show ¬ (i - 16 < 8) by omega,
            show i - 16 - 8 = i - 24 by omega,
            hge8 b0 i (by omega), hge8 b1 (i - 8) (by omega), hge8 b2 (i - 16) (by omega)]
  rw [heq, BitVec.toNat_cast, BitVec.toNat_append, BitVec.toNat_append, BitVec.toNat_append]
  have hlor : ∀ (a b k : Nat), b < 2 ^ k → (a <<< k ||| b) = a * 2 ^ k + b := by
    intro a b k hlt
    rw [Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or, Nat.testBit_mul_two_pow, Nat.mul_comm a (2 ^ k),
      Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hi : k ≤ i
    · have hbf : b.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))
      simp [hi, hbf]
    · simp [hi]
  have h0 := b0.isLt; have h1 := b1.isLt; have h2 := b2.isLt; have h3 := b3.isLt
  rw [hlor _ _ 8 h2, hlor _ _ 8 h0, hlor _ _ (8 + 8) (by omega)]
  omega

public theorem decodeArgCstr_eq_some_iff (bs : List (BitVec 8)) :
    decodeArgCstr bs = some bs ↔ 0#8 ∉ bs := by
  unfold decodeArgCstr
  simp

end VerifiedLibraries.FrcCli.CmdPure
