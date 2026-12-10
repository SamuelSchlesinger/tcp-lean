import Tcp
import TcpImpl.Compile.WrapSeg

/-!
# TcpImpl Top-Level Adequacy and Axiom Checks

Re-exports all eight AArch64 binary refinement theorems (`tcp_*_subroutine_ok`)
for the 71-instruction frameless `no_std` Rust kernel `tcp_exec` in `impl/rust/`,
together with:

* **Non-vacuity** (`closed_encodes`, `closed_init_encodes`): the concrete
  initial workspace state (all zeros except `regs[22] = 1460`, `regs[23] = 536`,
  `regs[24] = 1`, matching `TcpEndpoint::init_closed` in `api.rs`) satisfies
  `EncodesEp _ closedEndpoint`.
* **Encoding adequacy / injectivity** (`encodesEp_unique`, `encodesRes_unique`,
  `encodesCRes_unique`, `encodesRRes_unique`): the 73,728 physical bytes
  `wsBytes st` in the separation-logic postcondition uniquely determine the
  abstract `Endpoint`, `ProcessResult`, and `TcpResult` values — no field is
  dropped or stored outside the serialized workspace.
* **Kernel axiom guards**: `#guard_msgs in #print axioms` verifying every
  `tcp_*_subroutine_ok` depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace TcpImpl
open Tcp

/-- Concrete register initialization matching `TcpEndpoint::init_closed` in `impl/rust/src/api.rs`. -/
def closedInitRegs (k : Nat) : BV :=
  if k = 22 then 1460#32 else if k = 23 then 536#32 else if k = 24 then 1#32 else 0#32

/-- Non-vacuity: the concrete zeroed workspace with `rcvMss=1460, sndMss=536, nagle=1`
    satisfies `EncodesEp _ closedEndpoint`. -/
theorem closed_init_encodes :
    EncodesEp ⟨closedInitRegs, fun _ => 0#8⟩ closedEndpoint := by
  refine ⟨?_, ?_, memHas_nil, memHas_nil⟩
  · have h : ∀ i : Fin 34, closedInitRegs i.val = (epVals closedEndpoint)[i.val] := by decide
    intro i hi
    rw [Nat.zero_add]
    exact h ⟨i, hi⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Non-vacuity via `epVals closedEndpoint`. -/
theorem closed_encodes :
    EncodesEp ⟨fun k => (epVals closedEndpoint).getD k 0#32, fun _ => 0#8⟩ closedEndpoint := by
  refine ⟨?_, ?_, memHas_nil, memHas_nil⟩
  · intro i hi
    show (epVals closedEndpoint).getD (0 + i) 0#32 = _
    simp [hi]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- Encoding adequacy: `wsBytes st` uniquely determines encoded abstract values
-- ============================================================================

theorem wsBytes_eq_reg {st1 st2 : VState} (hw : wsBytes st1 = wsBytes st2)
    {k : Nat} (hk : k < nregs) : st1.regs k = st2.regs k := by
  have hle : Arm64.leBytes32 (st1.regs k) = Arm64.leBytes32 (st2.regs k) := by
    rw [leBytes32_eq_ofFn (st1.regs k), leBytes32_eq_ofFn (st2.regs k)]
    congr 1; funext ⟨j, hj⟩
    have hlt65 : k * 4 + j < 65536 := by unfold nregs at hk; omega
    have hlt1 : k * 4 + j < (wsBytes st1).length := by rw [wsBytes_length]; unfold wsSz; omega
    have hlt2 : k * 4 + j < (wsBytes st2).length := by rw [wsBytes_length]; unfold wsSz; omega
    have hb : (wsBytes st1)[k * 4 + j]'hlt1 = (wsBytes st2)[k * 4 + j]'hlt2 := by
      simp only [hw]
    rw [wsBytes_getElem, wsBytes_getElem] at hb
    simp only [wsByte, hlt65, ↓reduceIte] at hb
    have hdiv : (k * 4 + j) / 4 = k := by omega
    have hmod : (k * 4 + j) % 4 = j := by omega
    rwa [hdiv, hmod] at hb
  have h := congrArg (fun bs => Arm64.word32OfBytesLE bs 0) hle
  simpa [AtomSep.Pure.word32OfBytesLE_leBytes32] using h

theorem wsBytes_eq_mem {st1 st2 : VState} (hw : wsBytes st1 = wsBytes st2)
    {i : Nat} (hi : i < memSz) : st1.mem i = st2.mem i := by
  have hlt1 : 65536 + i < (wsBytes st1).length := by
    rw [wsBytes_length]; unfold wsSz memSz at *; omega
  have hlt2 : 65536 + i < (wsBytes st2).length := by
    rw [wsBytes_length]; unfold wsSz memSz at *; omega
  have hb : (wsBytes st1)[65536 + i]'hlt1 = (wsBytes st2)[65536 + i]'hlt2 := by
    simp only [hw]
  rw [wsBytes_getElem, wsBytes_getElem] at hb
  have hge : ¬ (65536 + i < 65536) := by omega
  simp only [wsByte, hge, ↓reduceIte, Nat.add_sub_cancel_left] at hb
  exact hb

private theorem holdsIdx_eq_of_wsBytes {st1 st2 : VState} {base : Nat} {v1 v2 : List BV}
    (hw : wsBytes st1 = wsBytes st2) (hlen : v1.length = v2.length)
    (hbnd : base + v1.length ≤ nregs)
    (h1 : HoldsIdx st1.regs base v1) (h2 : HoldsIdx st2.regs base v2) : v1 = v2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  rw [← h1 i hi1, ← h2 i hi2]
  exact wsBytes_eq_reg hw (by omega)

private theorem memHas_eq_of_wsBytes {st1 st2 : VState} {base : Nat} {b1 b2 : List UInt8}
    (hw : wsBytes st1 = wsBytes st2) (hlen : b1.length = b2.length)
    (hbnd : base + b1.length ≤ memSz)
    (h1 : MemHas st1.mem base b1) (h2 : MemHas st2.mem base b2) : b1 = b2 := by
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have he : u8bv b1[i] = u8bv b2[i] := by
    rw [← h1 i hi1, ← h2 i hi2]
    exact wsBytes_eq_mem hw (by omega)
  exact UInt8.toBitVec_inj.mp he

private theorem boolBv_inj {a b : Bool} (h : boolBv a = boolBv b) : a = b := by
  cases a <;> cases b <;> simp [boolBv] at h ⊢

private theorem encState_inj {a b : TcpState} (h : encState a = encState b) : a = b := by
  cases a <;> cases b <;> simp [encState] at h ⊢

private theorem encErr_inj {a b : TcpError} (h : encErr a = encErr b) : a = b := by
  cases a <;> cases b <;> simp [encErr] at h ⊢

private theorem encErr_ne_zero (e : TcpError) : encErr e ≠ 0#32 := by
  cases e <;> decide

private theorem encU32_inj {a b : UInt32} (h : encU32 a = encU32 b) : a = b :=
  UInt32.toBitVec_inj.mp h

private theorem encSeq_inj {a b : SeqNum} (h : encSeq a = encSeq b) : a = b := by
  ext; exact UInt32.toBitVec_inj.mp h

private theorem encU16_inj {a b : UInt16} (h : encU16 a = encU16 b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simp only [encU16, BitVec.toNat_ofNat] at ht
  have ha : a.toNat < 2 ^ 16 := a.toNat_lt_size
  have hb : b.toNat < 2 ^ 16 := b.toNat_lt_size
  apply UInt16.toNat_inj.mp; omega

private theorem encNat_inj {a b : Nat} (ha : a ≤ bufCap) (hb : b ≤ bufCap)
    (h : encNat a = encNat b) : a = b := by
  have ht := congrArg BitVec.toNat h
  simp only [encNat, BitVec.toNat_ofNat] at ht
  unfold bufCap at ha hb; omega

/-- The serialized workspace bytes uniquely determine any encoded `Endpoint`. -/
theorem encodesEp_unique {st1 st2 : VState} {e1 e2 : Endpoint}
    (hw : wsBytes st1 = wsBytes st2) (h1 : EncodesEp st1 e1) (h2 : EncodesEp st2 e2) :
    e1 = e2 := by
  have hv : epVals e1 = epVals e2 :=
    holdsIdx_eq_of_wsBytes hw rfl (by rw [epVals_len]; decide) h1.1 h2.1
  have hs1 := h1.2.1; have hs2 := h2.2.1
  have hm1 := h1.2.2; have hm2 := h2.2.2
  cases e1; cases e2
  simp only [epVals, List.cons.injEq, and_true] at hv
  rcases hv with ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16,
    f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29, f30, f31, f32, f33⟩
  have hsl : _ = _ := encNat_inj hs1.sendLen_le hs2.sendLen_le f27
  have hrl : _ = _ := encNat_inj hs1.recvLen_le hs2.recvLen_le f28
  have hsb := memHas_eq_of_wsBytes hw hsl
    (by have := hs1.sendLen_le; unfold bufCap memSz at *; omega) hm1.1 hm2.1
  have hrb := memHas_eq_of_wsBytes hw hrl
    (by have := hs1.recvLen_le; unfold bufCap memSz at *; omega) hm1.2 hm2.2
  congr 1
  · exact encState_inj f0
  · exact encU32_inj f1
  · exact encU16_inj f2
  · exact encU32_inj f3
  · exact encU16_inj f4
  · exact boolBv_inj f5
  · exact boolBv_inj f6
  · exact boolBv_inj f7
  · exact encSeq_inj f8
  · exact encSeq_inj f9
  · exact encSeq_inj f10
  · exact encU16_inj f11
  · exact encSeq_inj f12
  · exact encSeq_inj f13
  · exact encU16_inj f14
  · exact boolBv_inj f15
  · exact encSeq_inj f16
  · exact encSeq_inj f17
  · exact encSeq_inj f18
  · exact encU16_inj f19
  · exact boolBv_inj f20
  · exact encSeq_inj f21
  · exact encU16_inj f22
  · exact encU16_inj f23
  · exact boolBv_inj f24
  · exact encNat_inj hs1.sndBufCap_le hs2.sndBufCap_le f25
  · exact encU16_inj f26
  · exact boolBv_inj f29
  · exact boolBv_inj f30
  · exact boolBv_inj f31
  · exact boolBv_inj f32
  · exact boolBv_inj f33

private theorem seg_eq_of_vals {st1 st2 : VState} {s1 s2 : Segment}
    (hw : wsBytes st1 = wsBytes st2) (hv : segVals s1 = segVals s2)
    (hl1 : s1.data.length ≤ bufCap) (hl2 : s2.data.length ≤ bufCap)
    (hm1 : MemHas st1.mem 6144 s1.data) (hm2 : MemHas st2.mem 6144 s2.data) :
    s1 = s2 := by
  rcases s1 with ⟨sa1, da1, sp1, dp1, sq1, ak1, ⟨c1, e1, u1, a1, p1, r1, sy1, fi1⟩, w1, up1, m1, d1⟩
  rcases s2 with ⟨sa2, da2, sp2, dp2, sq2, ak2, ⟨c2, e2, u2, a2, p2, r2, sy2, fi2⟩, w2, up2, m2, d2⟩
  simp only [segVals, List.cons.injEq, and_true] at hv
  rcases hv with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩
  have hdl := encNat_inj hl1 hl2 g18
  have hd := memHas_eq_of_wsBytes hw hdl (by unfold bufCap memSz at *; omega) hm1 hm2
  have hms : m1 = m2 := by
    have his := boolBv_inj g16
    have hmv := encU16_inj g17
    cases m1 <;> cases m2 <;> simp_all
  have hctl : ControlBits.mk c1 e1 u1 a1 p1 r1 sy1 fi1 = ⟨c2, e2, u2, a2, p2, r2, sy2, fi2⟩ := by
    congr 1
    · exact boolBv_inj g6
    · exact boolBv_inj g7
    · exact boolBv_inj g8
    · exact boolBv_inj g9
    · exact boolBv_inj g10
    · exact boolBv_inj g11
    · exact boolBv_inj g12
    · exact boolBv_inj g13
  congr 1
  · exact encU32_inj g0
  · exact encU32_inj g1
  · exact encU16_inj g2
  · exact encU16_inj g3
  · exact encSeq_inj g4
  · exact encSeq_inj g5
  · exact encU16_inj g14
  · exact encU16_inj g15

/-- The serialized workspace bytes uniquely determine any encoded `ProcessResult`. -/
theorem encodesRes_unique {st1 st2 : VState} {r1 r2 : ProcessResult}
    (hw : wsBytes st1 = wsBytes st2) (h1 : EncodesRes st1 r1) (h2 : EncodesRes st2 r2) :
    r1 = r2 := by
  rcases h1 with ⟨he1, hsg1, hsi1, hmd1, ⟨_, hso1, hko1⟩⟩
  rcases h2 with ⟨he2, hsg2, hsi2, hmd2, ⟨_, hso2, hko2⟩⟩
  have hep : r1.ep = r2.ep := encodesEp_unique hw he1 he2
  have hsgv : segsVals r1.segs = segsVals r2.segs :=
    holdsIdx_eq_of_wsBytes hw (by rw [segsVals_len, segsVals_len])
      (by rw [segsVals_len]; decide) hsg1 hsg2
  have hsegs : r1.segs = r2.segs := by
    rcases hso1 with ⟨hlen1, hcap1⟩; rcases hso2 with ⟨hlen2, hcap2⟩
    match hs1 : r1.segs, hs2 : r2.segs with
    | [], [] => rfl
    | [], [s2] => simp [hs1, hs2, segsVals, boolBv] at hsgv
    | [s1], [] => simp [hs1, hs2, segsVals, boolBv] at hsgv
    | [s1], [s2] =>
      simp only [hs1, hs2, segsVals, List.cons.injEq, true_and] at hsgv
      congr 1
      exact seg_eq_of_vals hw hsgv (hcap1 s1 (by simp [hs1])) (hcap2 s2 (by simp [hs2]))
        (hmd1 s1 (by simp [hs1])) (hmd2 s2 (by simp [hs2]))
    | _ :: _ :: _, _ => rw [hs1] at hlen1; simp at hlen1
    | _, _ :: _ :: _ => rw [hs2] at hlen2; simp at hlen2
  have hsiv : sigsVals r1.signals = sigsVals r2.signals :=
    holdsIdx_eq_of_wsBytes hw rfl (by rw [sigsVals_len]; decide) hsi1 hsi2
  have hsigs : r1.signals = r2.signals := by
    rcases hko1 with ⟨a1, b1, c1, d1, e1, f1, eq1⟩
    rcases hko2 with ⟨a2, b2, c2, d2, e2, f2, eq2⟩
    rw [eq1, eq2] at hsiv ⊢
    simp only [sigsVals, decode_mem_est, decode_mem_ref, decode_mem_rst,
      decode_mem_tim, decode_mem_urg, decode_mem_cls, List.cons.injEq, and_true] at hsiv
    rcases hsiv with ⟨ha, hb, hc, hd, he, hf⟩
    rw [boolBv_inj ha, boolBv_inj hb, boolBv_inj hc, boolBv_inj hd, boolBv_inj he, boolBv_inj hf]
  cases r1; cases r2; simp_all

/-- The serialized workspace bytes uniquely determine any encoded user-call result. -/
theorem encodesCRes_unique {st1 st2 : VState} {r1 r2 : ProcessResult × TcpResult Unit}
    (hw : wsBytes st1 = wsBytes st2) (h1 : EncodesCRes st1 r1) (h2 : EncodesCRes st2 r2) :
    r1 = r2 := by
  have hp : r1.1 = r2.1 := encodesRes_unique hw h1.1 h2.1
  have he : encRU r1.2 = encRU r2.2 := by
    rw [← h1.2, ← h2.2]; exact wsBytes_eq_reg hw (by decide)
  have hr : r1.2 = r2.2 := by
    cases x1 : r1.2 with
    | ok u1 =>
      cases u1; cases x2 : r2.2 with
      | ok u2 => cases u2; rfl
      | err e2 => rw [x1, x2] at he; exact absurd he.symm (encErr_ne_zero e2)
    | err e1 =>
      cases x2 : r2.2 with
      | ok _ => rw [x1, x2] at he; exact absurd he (encErr_ne_zero e1)
      | err e2 => rw [x1, x2] at he; exact congrArg TcpResult.err (encErr_inj he)
  cases r1; cases r2; simp_all

/-- The serialized workspace bytes uniquely determine any encoded `handleReceive` result. -/
theorem encodesRRes_unique {st1 st2 : VState}
    {r1 r2 : Endpoint × TcpResult (List UInt8 × Bool)}
    (hw : wsBytes st1 = wsBytes st2) (h1 : EncodesRRes st1 r1) (h2 : EncodesRRes st2 r2) :
    r1 = r2 := by
  rcases h1 with ⟨he1, hx1, hm1, hl1⟩
  rcases h2 with ⟨he2, hx2, hm2, hl2⟩
  have hep : r1.1 = r2.1 := encodesEp_unique hw he1 he2
  have hxv : recvExtra r1 = recvExtra r2 :=
    holdsIdx_eq_of_wsBytes hw rfl (show 60 + 3 ≤ nregs by decide) hx1 hx2
  simp only [recvExtra, List.cons.injEq, and_true] at hxv
  rcases hxv with ⟨her, hol, hub⟩
  have hr : r1.2 = r2.2 := by
    match x1 : r1.2, x2 : r2.2 with
    | .ok (bs1, u1), .ok (bs2, u2) =>
      simp only [x1, x2, encRR, recvChunk] at her hol hub hm1 hm2 hl1 hl2
      have hlen := encNat_inj hl1 hl2 hol
      have hbs := memHas_eq_of_wsBytes hw hlen (by unfold bufCap memSz at *; omega) hm1 hm2
      rw [hbs, boolBv_inj hub]
    | .ok _, .err e2 =>
      simp only [x1, x2, encRR] at her; exact absurd her.symm (encErr_ne_zero e2)
    | .err e1, .ok _ =>
      simp only [x1, x2, encRR] at her; exact absurd her (encErr_ne_zero e1)
    | .err e1, .err e2 =>
      simp only [x1, x2, encRR] at her; exact congrArg TcpResult.err (encErr_inj her)
  cases r1; cases r2; simp_all

-- ============================================================================
-- Standard-axiom verification guards
-- ============================================================================

/-- info: 'TcpImpl.tcp_handle_segment_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_handle_segment_subroutine_ok

/-- info: 'TcpImpl.tcp_open_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_open_subroutine_ok

/-- info: 'TcpImpl.tcp_send_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_send_subroutine_ok

/-- info: 'TcpImpl.tcp_recv_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_recv_subroutine_ok

/-- info: 'TcpImpl.tcp_poll_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_poll_subroutine_ok

/-- info: 'TcpImpl.tcp_close_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_close_subroutine_ok

/-- info: 'TcpImpl.tcp_abort_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_abort_subroutine_ok

/-- info: 'TcpImpl.tcp_timeout_subroutine_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tcp_timeout_subroutine_ok

/-- info: 'TcpImpl.encodesRes_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encodesRes_unique

/-- info: 'TcpImpl.encodesCRes_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encodesCRes_unique

/-- info: 'TcpImpl.encodesRRes_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encodesRRes_unique

end TcpImpl
