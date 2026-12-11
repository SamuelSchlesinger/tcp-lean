import Tcp.Types

/-!
# TCP Wire Codec and Checksum

Serialization and deserialization of `Segment` as an IPv4 TCP header + data
(RFC 9293 §3.1, §3.2), including the 16-bit ones' complement Internet checksum
over the pseudo-header (MUST-2/3) and mandatory option parsing for EOL/NOP/MSS
with unknown-option skipping and illegal-length handling (MUST-4/5/6/7/68/69).
-/

set_option autoImplicit false

namespace Tcp

namespace Codec

/-- Big-endian byte encoders/decoders (network byte order). -/
def be16 (x : UInt16) : List UInt8 :=
  [UInt8.ofNat (x.toNat / 256), UInt8.ofNat (x.toNat % 256)]

def be32 (x : UInt32) : List UInt8 :=
  [UInt8.ofNat (x.toNat / 16777216),
   UInt8.ofNat ((x.toNat / 65536) % 256),
   UInt8.ofNat ((x.toNat / 256) % 256),
   UInt8.ofNat (x.toNat % 256)]

def rd16 (b0 b1 : UInt8) : UInt16 :=
  UInt16.ofNat (b0.toNat * 256 + b1.toNat)

def rd32 (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat * 16777216 + b1.toNat * 65536 + b2.toNat * 256 + b3.toNat)

@[simp] theorem rd16_be16 (x : UInt16) :
    rd16 (UInt8.ofNat (x.toNat / 256)) (UInt8.ofNat (x.toNat % 256)) = x := by
  have hx : x.toNat < 65536 := x.toNat_lt_size
  apply UInt16.toNat_inj.mp; simp [rd16]; omega

@[simp] theorem rd32_be32 (x : UInt32) :
    rd32 (UInt8.ofNat (x.toNat / 16777216)) (UInt8.ofNat ((x.toNat / 65536) % 256))
         (UInt8.ofNat ((x.toNat / 256) % 256)) (UInt8.ofNat (x.toNat % 256)) = x := by
  have hx : x.toNat < 4294967296 := x.toNat_lt_size
  apply UInt32.toNat_inj.mp; simp [rd32]; omega

/-- Pack 8 control flags into the flags octet (CWR in MSB through FIN in LSB). -/
def encodeFlags (c : ControlBits) : UInt8 :=
  let bit (b : Bool) (w : Nat) : Nat := if b then w else 0
  UInt8.ofNat (bit c.cwr 128 + bit c.ece 64 + bit c.urg 32 + bit c.ack 16 +
               bit c.psh 8 + bit c.rst 4 + bit c.syn 2 + bit c.fin 1)

def decodeFlags (b : UInt8) : ControlBits :=
  let n := b.toNat
  { cwr := decide (n / 128 % 2 = 1)
    ece := decide (n / 64 % 2 = 1)
    urg := decide (n / 32 % 2 = 1)
    ack := decide (n / 16 % 2 = 1)
    psh := decide (n / 8 % 2 = 1)
    rst := decide (n / 4 % 2 = 1)
    syn := decide (n / 2 % 2 = 1)
    fin := decide (n % 2 = 1) }

@[simp] theorem decodeFlags_encodeFlags (c : ControlBits) : decodeFlags (encodeFlags c) = c := by
  rcases c with ⟨a, b, c, d, e, f, g, h⟩
  revert a b c d e f g h; decide

-- ============================================================================
-- Ones' complement checksum (RFC 9293 §3.1, RFC 1071)
-- ============================================================================

/-- Sum of 16-bit big-endian words; trailing odd byte padded right with zero. -/
def wordSum : List UInt8 → Nat
  | [] => 0
  | [b] => b.toNat * 256
  | b0 :: b1 :: rest => b0.toNat * 256 + b1.toNat + wordSum rest

/-- Ones'-complement end-around-carry fold of an unsigned sum into 16 bits. -/
def foldCarry (s : Nat) : UInt16 :=
  if s = 0 then 0 else UInt16.ofNat (((s - 1) % 65535) + 1)

/-- Standard fold-once step as `Nat` (for relating bounded implementations). -/
def foldStep (s : Nat) : Nat := (s % 65536) + (s / 65536)

theorem foldCarry_foldStep (s : Nat) : foldCarry (foldStep s) = foldCarry s := by
  by_cases hs : s = 0
  · subst hs; rfl
  · have hfs : foldStep s ≠ 0 := by unfold foldStep; omega
    simp only [foldCarry, hs, hfs, ↓reduceIte]
    have : (foldStep s - 1) % 65535 = (s - 1) % 65535 := by unfold foldStep; omega
    rw [this]

theorem foldCarry_of_lt (s : Nat) (h : s < 65536) : foldCarry s = UInt16.ofNat s := by
  by_cases hs : s = 0
  · subst hs; rfl
  · simp only [foldCarry, hs, ↓reduceIte]
    have : (s - 1) % 65535 + 1 = s := by omega
    rw [this]

/-- 16-bit ones' complement of folded sum. -/
def checksum (bytes : List UInt8) : UInt16 := ~~~(foldCarry (wordSum bytes))

/-- Standard verification property: adding the checksum word to `wordSum bytes`
    always folds to `0xFFFF` (including for empty or all-zero inputs). -/
theorem checksum_add_fold (bytes : List UInt8) :
    foldCarry (wordSum bytes + (checksum bytes).toNat) = 0xFFFF := by
  unfold checksum
  have hc : (~~~(foldCarry (wordSum bytes))).toNat = 65535 - (foldCarry (wordSum bytes)).toNat := by
    generalize foldCarry (wordSum bytes) = fc
    have hsum : fc.toNat + (~~~fc).toNat = 65535 := by
      have hu : (~~~fc) + fc = 0xFFFF := by grind
      have hle : fc ≤ 0xFFFF := by grind
      have := congrArg UInt16.toNat hu
      rw [UInt16.toNat_add] at this
      have ha : fc.toNat < 2 ^ 16 := fc.toNat_lt_size
      have hb : (~~~fc).toNat < 2 ^ 16 := (~~~fc).toNat_lt_size
      have hc : (0xFFFF : UInt16).toNat = 65535 := rfl
      rw [hc] at this
      have : ((~~~fc).toNat + fc.toNat) % 2 ^ 16 = 65535 := this
      omega
    omega
  rw [hc]
  generalize wordSum bytes = s
  by_cases hs : s = 0
  · subst hs; decide
  · have hfc : (foldCarry s).toNat = (s - 1) % 65535 + 1 := by
      simp [foldCarry, hs]; omega
    rw [hfc]
    have hnz : s + (65535 - ((s - 1) % 65535 + 1)) ≠ 0 := by omega
    simp only [foldCarry, hnz, ↓reduceIte]
    have : (s + (65535 - ((s - 1) % 65535 + 1)) - 1) % 65535 + 1 = 65535 := by omega
    rw [this]; rfl

/-- IPv4 pseudo-header bytes (PTCL = 6 for TCP). -/
def pseudoHeader (src dst : Ipv4Addr) (tcpLen : UInt16) : List UInt8 :=
  be32 src ++ be32 dst ++ [0, 6] ++ be16 tcpLen

/-- Compute TCP checksum given a TCP segment with checksum bytes zeroed. -/
def tcpChecksum (src dst : Ipv4Addr) (tcpBytes : List UInt8) : UInt16 :=
  checksum (pseudoHeader src dst (UInt16.ofNat tcpBytes.length) ++ tcpBytes)

-- ============================================================================
-- Encoding
-- ============================================================================

def encodeOptions (mss : Option UInt16) : List UInt8 :=
  match mss with
  | none => []
  | some m => [2, 4] ++ be16 m

def doffOf (mss : Option UInt16) : Nat := if mss.isSome then 6 else 5

/-- Build header + data with supplied checksum word. -/
def encodeWithCksum (seg : Segment) (ck : UInt16) : List UInt8 :=
  be16 seg.srcPort ++ be16 seg.dstPort ++
  be32 seg.seq.val ++ be32 seg.ackNum.val ++
  [UInt8.ofNat (doffOf seg.mss * 16), encodeFlags seg.ctl] ++
  be16 seg.window ++ be16 ck ++ be16 seg.urgPtr ++
  encodeOptions seg.mss ++ seg.data

/-- Full encode computing checksum (requires `WellSized` for unclipped pseudo-length). -/
def encode (seg : Segment) : List UInt8 :=
  let zeroed := encodeWithCksum seg 0
  encodeWithCksum seg (tcpChecksum seg.srcAddr seg.dstAddr zeroed)

-- ============================================================================
-- Decoding
-- ============================================================================

/-- Parse options; fails on illegal/truncated lengths or duplicate MSS. -/
def parseOptions : Nat → List UInt8 → Option UInt16 → Option (Option UInt16)
  | 0, [], acc => some acc
  | 0, _ :: _, _ => none
  | _ + 1, [], acc => some acc
  | _ + 1, 0 :: rest, acc =>
    -- EOL: remainder MUST be zero padding (MUST-69).
    if rest.all (· == 0) then some acc else none
  | fuel + 1, 1 :: rest, acc => parseOptions fuel rest acc
  | fuel + 1, k :: len :: rest, acc =>
    let ln := len.toNat
    if ln < 2 || ln - 2 > rest.length then none
    else if k == 2 then
      if ln != 4 || acc.isSome then none
      else match rest with
        | b0 :: b1 :: tail => parseOptions fuel tail (some (rd16 b0 b1))
        | _ => none
    else parseOptions fuel (rest.drop (ln - 2)) acc
  | _ + 1, [_], _ => none  -- k >= 2 but missing length

/-- Zero out bytes 16 and 17 (checksum position). -/
def zeroCksum (bs : List UInt8) : List UInt8 :=
  bs.take 16 ++ [0, 0] ++ bs.drop 18

/-- Decode TCP payload handed up by IPv4 together with its source/dest addresses.
    Verifies data offset, MSS-only-on-SYN (MUST-65 receiver strictness: ignored
    on non-SYN), payload bound, option structure, and checksum. -/
def decode (src dst : Ipv4Addr) (bs : List UInt8) : Option Segment := do
  guard (bs.length ≥ 20 && bs.length ≤ 65515)
  let b12 ← bs[12]?
  let doff := b12.toNat / 16
  guard (doff ≥ 5 && doff * 4 ≤ bs.length)
  let sp := rd16 (← bs[0]?) (← bs[1]?)
  let dp := rd16 (← bs[2]?) (← bs[3]?)
  let sq := rd32 (← bs[4]?) (← bs[5]?) (← bs[6]?) (← bs[7]?)
  let ak := rd32 (← bs[8]?) (← bs[9]?) (← bs[10]?) (← bs[11]?)
  let ctl := decodeFlags (← bs[13]?)
  let wn := rd16 (← bs[14]?) (← bs[15]?)
  let ck := rd16 (← bs[16]?) (← bs[17]?)
  let ur := rd16 (← bs[18]?) (← bs[19]?)
  guard (ck == tcpChecksum src dst (zeroCksum bs))
  let optBytes := (bs.drop 20).take (doff * 4 - 20)
  let omss ← parseOptions (optBytes.length + 1) optBytes none
  let data := bs.drop (doff * 4)
  guard (data.length ≤ maxPayload)
  some {
    srcAddr := src, dstAddr := dst, srcPort := sp, dstPort := dp,
    seq := ⟨sq⟩, ackNum := ⟨ak⟩, ctl := ctl, window := wn, urgPtr := ur,
    mss := if ctl.syn then omss else none, data := data }

end Codec
end Tcp

namespace Tcp.Codec

/-- Precondition for round-trippable encoding: fits in IPv4 payload and respects
    MUST-65 (MSS only on SYN segments). -/
def Encodable (seg : Segment) : Prop :=
  seg.data.length + doffOf seg.mss * 4 ≤ 65515 ∧
  (seg.mss.isSome → seg.ctl.syn = true)

theorem encodable_wellSized {seg : Segment} (h : Encodable seg) : seg.WellSized := by
  have := h.1
  unfold Segment.WellSized maxPayload
  cases hm : seg.mss <;> simp [doffOf, hm] at this <;> omega

theorem zeroCksum_enc (seg : Segment) (ck : UInt16) :
    zeroCksum (encodeWithCksum seg ck) = encodeWithCksum seg 0 := by
  simp [zeroCksum, encodeWithCksum, be16, be32]

/-- Wire-format round-trip: every `Encodable` segment decodes back to itself,
    including checksum verification and MSS option reconstruction. -/
theorem decode_encode (seg : Segment) (h : Encodable seg) :
    decode seg.srcAddr seg.dstAddr (encode seg) = some seg := by
  rcases seg with ⟨sa, da, sp, dp, ⟨sq⟩, ⟨ak⟩, ctl, wn, ur, mss, data⟩
  rcases h with ⟨hlen, hmss⟩
  unfold encode decode
  generalize hck : tcpChecksum sa da (encodeWithCksum ⟨sa, da, sp, dp, ⟨sq⟩, ⟨ak⟩, ctl, wn, ur, mss, data⟩ 0) = ck
  have hz : zeroCksum (encodeWithCksum ⟨sa, da, sp, dp, ⟨sq⟩, ⟨ak⟩, ctl, wn, ur, mss, data⟩ ck) =
      encodeWithCksum ⟨sa, da, sp, dp, ⟨sq⟩, ⟨ak⟩, ctl, wn, ur, mss, data⟩ 0 := zeroCksum_enc _ _
  cases mss with
  | none =>
    simp [doffOf] at hlen
    have hmp : data.length ≤ maxPayload := by unfold maxPayload; omega
    simp only [hz, hck]
    simp [encodeWithCksum, be16, be32, encodeOptions, doffOf, hlen, hmp, parseOptions]
    rfl
  | some m =>
    have hsyn : ctl.syn = true := hmss rfl
    simp [doffOf] at hlen
    have hmp : data.length ≤ maxPayload := by unfold maxPayload; omega
    simp only [hz, hck]
    simp [encodeWithCksum, be16, be32, encodeOptions, doffOf, hlen, hmp, hsyn, parseOptions]
    rfl

private theorem ite_some_unit {P : Prop} [Decidable P] {u : Unit} :
    (if P then some () else none) = some u ↔ P := by
  by_cases hp : P <;> cases u <;> simp [hp]

/-- Any segment produced by `decode` is well-sized and MUST-65 compliant. -/
theorem decode_wellFormed {src dst : Ipv4Addr} {bs : List UInt8} {seg : Segment}
    (h : decode src dst bs = some seg) :
    seg.WellSized ∧ seg.srcAddr = src ∧ seg.dstAddr = dst ∧
      (seg.mss.isSome → seg.ctl.syn = true) := by
  unfold decode at h
  simp only [bind, Option.bind_eq_some_iff, guard, pure, failure,
    ite_some_unit, exists_const, Option.some.injEq] at h
  repeat rcases h with ⟨_, h⟩
  refine ⟨by unfold Segment.WellSized; assumption, rfl, rfl, ?_⟩
  intro hm; dsimp at hm ⊢; split at hm <;> simp_all

end Tcp.Codec
