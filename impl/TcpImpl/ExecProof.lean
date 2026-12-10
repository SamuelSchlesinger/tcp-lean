import ProofLib.VDec.Extract.StateBridge
import TcpImpl.Vm
import TcpImpl.Generated.Exec
import ProofLib.VDec.Extract.RWArray
import ProofLib.BV.BvSmt

set_option autoImplicit false

namespace TcpImpl

open Arm64 VDec.Extract TcpImpl.Generated.Exec

def wsSz : Nat := 73728

def wsByte (st : VState) (i : Nat) : BitVec 8 :=
  if i < 65536 then (leBytes32 (st.regs (i / 4))).getD (i % 4) 0#8
  else st.mem (i - 65536)

def wsBytesRaw (st : VState) : List (BitVec 8) :=
  List.ofFn (fun i : Fin wsSz => wsByte st i.val)

opaque wsBytesAux (st : VState) : { l : List (BitVec 8) // l = wsBytesRaw st } :=
  ⟨wsBytesRaw st, rfl⟩

def wsBytes (st : VState) : List (BitVec 8) := (wsBytesAux st).val

theorem wsBytes_eq_raw (st : VState) : wsBytes st = wsBytesRaw st := (wsBytesAux st).property

@[simp] theorem wsBytes_length (st : VState) : (wsBytes st).length = wsSz := by
  rw [wsBytes_eq_raw]; simp [wsBytesRaw]

theorem wsBytes_getElem (st : VState) (i : Nat) (hi : i < (wsBytes st).length) :
    (wsBytes st)[i] = wsByte st i := by
  generalize hbs : wsBytes st = bs at hi ⊢
  rw [wsBytes_eq_raw] at hbs; unfold wsBytesRaw at hbs
  subst hbs; rw [List.getElem_ofFn]

def wsRW (base : BitVec 64) (st : VState) : List RWRegion :=
  [RWRegion.init base (wsBytes st)]

theorem readSlice_eq_ofFn {bs : List (BitVec 8)} {off len : Nat} (hb : off + len ≤ bs.length) :
    AtomSep.Pure.readSlice bs off len =
      List.ofFn (fun j : Fin len => bs[off + j.val]'(by omega)) := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 hi2
    rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn]

theorem readStateMem_ws_off {ro : List ReadRegion} {base addr : BitVec 64} {st : VState}
    {w : MemWidth} {off : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + w.bytes ≤ wsSz) :
    readStateMem ro (wsRW base st) addr w =
      some (List.ofFn (fun j : Fin w.bytes => wsByte st (off + j.val))) := by
  have hlt : off < 2 ^ 64 := by unfold wsSz at hbnd; omega
  have hsub : (addr - base).toNat = off := by
    subst haddr; exact RWArray.add_sub_cancel_toNat hlt
  have hrw := readRWRegions_init_hit (base := base) (bs := wsBytes st) (rest := [])
    (addr := addr) (w := w) (by rw [hsub, wsBytes_length]; exact hbnd)
  unfold readStateMem wsRW
  rw [hrw, hsub, readSlice_eq_ofFn (by rw [wsBytes_length]; exact hbnd)]
  refine congrArg some (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
  rw [List.getElem_ofFn, List.getElem_ofFn, wsBytes_getElem]

theorem leBytes32_eq_ofFn (v : BitVec 32) :
    leBytes32 v = List.ofFn (fun j : Fin 4 => (leBytes32 v).getD j.val 0#8) := by
  have hlen : (leBytes32 v).length = 4 := by simp [leBytes32]
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ => ?_
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl

theorem readStateMem_ws_reg {ro : List ReadRegion} {base addr : BitVec 64} {st : VState}
    {k : Nat} (hk : k < nregs) (haddr : addr = base + BitVec.ofNat 64 (k * 4)) :
    readStateMem ro (wsRW base st) addr .W32 = some (leBytes32 (st.regs k)) := by
  have hbnd : k * 4 + MemWidth.W32.bytes ≤ wsSz := by
    change k * 4 + 4 ≤ 73728; unfold nregs at hk; omega
  rw [readStateMem_ws_off haddr hbnd, leBytes32_eq_ofFn]
  refine congrArg some (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
  rw [List.getElem_ofFn, List.getElem_ofFn]
  have hi : i < 4 := by simpa using hi2
  have hlt65 : k * 4 + i < 65536 := by unfold nregs at hk; omega
  have hdiv : (k * 4 + i) / 4 = k := by omega
  have hmod : (k * 4 + i) % 4 = i := by omega
  simp [wsByte, hlt65, hdiv, hmod]


theorem writeSlice_getElem {bs patch : List (BitVec 8)} {off i : Nat}
    (hb : off + patch.length ≤ bs.length) (hi : i < (AtomSep.Pure.writeSlice bs off patch).length) :
    (AtomSep.Pure.writeSlice bs off patch)[i] =
      if hp : off ≤ i ∧ i < off + patch.length then patch[i - off]'(by omega)
      else bs[i]'(by
        have : (AtomSep.Pure.writeSlice bs off patch).length = bs.length := by
          unfold AtomSep.Pure.writeSlice; simp; omega
        omega) := by
  unfold AtomSep.Pure.writeSlice at hi ⊢
  have h1 : (bs.take off).length = off := by simp; omega
  by_cases hlt : i < off
  · rw [List.getElem_append_left (by simp [h1]; omega),
        List.getElem_append_left (by simp [h1]; omega), List.getElem_take]
    rw [dite_eq_right (by omega)]
  · by_cases hmid : i < off + patch.length
    · rw [List.getElem_append_left (by simp [h1]; omega),
          List.getElem_append_right (by simp [h1]; omega)]
      simp only [h1]
      rw [dite_eq_left ⟨by omega, hmid⟩]
    · rw [List.getElem_append_right (by simp [h1]; omega)]
      simp only [List.length_append, h1, List.getElem_drop]
      rw [dite_eq_right (by omega)]
      congr 1; omega

theorem writeRWRegions_ws_off {base addr : BitVec 64} {st st' : VState}
    {patch : List (BitVec 8)} {off : Nat} (haddr : addr = base + BitVec.ofNat 64 off)
    (hbnd : off + patch.length ≤ wsSz)
    (hpt : ∀ i < wsSz, wsByte st' i =
      if hp : off ≤ i ∧ i < off + patch.length then patch[i - off]'(by omega)
      else wsByte st i) :
    writeRWRegions (wsRW base st) addr patch = some (wsRW base st') := by
  have hlt : off < 2 ^ 64 := by unfold wsSz at hbnd; omega
  have hsub : (addr - base).toNat = off := by
    subst haddr; exact RWArray.add_sub_cancel_toNat hlt
  have hb' : off + patch.length ≤ (wsBytes st).length := by rw [wsBytes_length]; exact hbnd
  have hrw := writeRWRegions_init_hit (base := base) (bs := wsBytes st) (rest := [])
    (addr := addr) (patch := patch) (by rw [hsub]; exact hb')
  unfold wsRW; rw [hrw, hsub]
  refine congrArg (fun l => some [RWRegion.init base l]) ?_
  have hwlen : (AtomSep.Pure.writeSlice (wsBytes st) off patch).length = wsSz := by
    unfold AtomSep.Pure.writeSlice; rw [wsBytes_length] at hb'; simp [wsBytes_length]; omega
  refine List.ext_getElem (by rw [hwlen, wsBytes_length]) fun i hi1 hi2 => ?_
  rw [writeSlice_getElem hb' hi1, wsBytes_getElem st', hpt i (hwlen ▸ hi1)]
  split
  · rfl
  · rw [wsBytes_getElem]

theorem writeRWRegions_ws_reg {base addr : BitVec 64} {st : VState}
    {k : Nat} {v : BitVec 32} (hk : k < nregs)
    (haddr : addr = base + BitVec.ofNat 64 (k * 4)) :
    writeRWRegions (wsRW base st) addr (leBytes32 v) =
      some (wsRW base ⟨upd st.regs k v, st.mem⟩) := by
  have hpl : (leBytes32 v).length = 4 := by simp [leBytes32]
  have hbnd : k * 4 + (leBytes32 v).length ≤ wsSz := by rw [hpl]; unfold nregs wsSz at *; omega
  refine writeRWRegions_ws_off haddr hbnd fun i hi => ?_
  by_cases hp : k * 4 ≤ i ∧ i < k * 4 + (leBytes32 v).length
  · rw [dite_eq_left hp]
    rw [hpl] at hp
    have hlt65 : i < 65536 := by unfold nregs at hk; omega
    have hdiv : i / 4 = k := by omega
    have hmod : i % 4 = i - k * 4 := by omega
    simp only [wsByte, hlt65, ↓reduceIte, upd, hdiv, hmod]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hpl]; omega)]
    rfl
  · rw [dite_eq_right hp]
    rw [hpl] at hp
    unfold wsByte
    by_cases hlt65 : i < 65536
    · have hne : i / 4 ≠ k := by omega
      simp [hlt65, upd, hne]
    · simp [hlt65]

theorem wsByte_mem (st : VState) (j : Nat) : wsByte st (65536 + j) = st.mem j := by
  have hn : ¬ (65536 + j < 65536) := by omega
  have he : 65536 + j - 65536 = j := by omega
  simp only [wsByte, hn, ↓reduceIte, he]

theorem readStateMem_ws_mem {ro : List ReadRegion} {base addr : BitVec 64} {st : VState}
    {j : Nat} (hj : j < memSz) (haddr : addr = base + BitVec.ofNat 64 (65536 + j)) :
    readStateMem ro (wsRW base st) addr .B8 = some [st.mem j] := by
  have hbnd : (65536 + j) + MemWidth.B8.bytes ≤ wsSz := by
    change 65536 + j + 1 ≤ 73728; unfold memSz at hj; omega
  rw [readStateMem_ws_off haddr hbnd]
  refine congrArg some (List.ext_getElem (by simp) fun i hi1 hi2 => ?_)
  have hi0 : i = 0 := by simp at hi2; omega
  subst hi0
  rw [List.getElem_ofFn, Nat.add_zero, wsByte_mem]; rfl

theorem writeRWRegions_ws_mem {base addr : BitVec 64} {st : VState}
    {j : Nat} {b : BitVec 8} (hj : j < memSz)
    (haddr : addr = base + BitVec.ofNat 64 (65536 + j)) :
    writeRWRegions (wsRW base st) addr [b] =
      some (wsRW base ⟨st.regs, fun x => if x = j then b else st.mem x⟩) := by
  have hbnd : (65536 + j) + [b].length ≤ wsSz := by
    change 65536 + j + 1 ≤ 73728; unfold memSz at hj; omega
  refine writeRWRegions_ws_off haddr hbnd fun i _hi => ?_
  by_cases heq : i = 65536 + j
  · subst heq
    have hp : 65536 + j ≤ 65536 + j ∧ 65536 + j < 65536 + j + [b].length := by simp
    rw [dite_eq_left hp, wsByte_mem]
    simp
  · have hp : ¬ (65536 + j ≤ i ∧ i < 65536 + j + [b].length) := by
      change ¬ (_ ∧ i < 65536 + j + 1); omega
    rw [dite_eq_right hp]
    unfold wsByte
    by_cases hlt65 : i < 65536
    · simp [hlt65]
    · have hne : i - 65536 ≠ j := by omega
      simp [hlt65, hne]


theorem ofNat64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.add_mod]

theorem addr_add_off (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ofNat64_add]

theorem ofNat64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a < BitVec.ofNat 64 b ↔ a < b := by
  simp [BitVec.lt_def, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat64_one : (0x1#64 : BitVec 64) = BitVec.ofNat 64 1 := rfl

theorem zext_trunc_8 (b : BitVec 8) : (b.zeroExtend 32).truncate 8 = b := by
  apply BitVec.eq_of_toNat_eq; simp

theorem blk10Step_rw {ro : List ReadRegion} {base : BitVec 64} {so dn ln j : Nat} {st : VState}
    {kt kf} (hj : so + j < memSz) (hdj : dn + j < memSz) :
    tcpExecHighBlk10Step ro kt kf (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 j)
      (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) (wsRW base st) =
      let rw' := wsRW base ⟨st.regs, fun x => if x = dn + j then st.mem (so + j) else st.mem x⟩
      if BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln then
        kt (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 (j + 1))
           (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) rw'
      else kf rw' := by
  have ha1 : base + BitVec.ofNat 64 (65536 + so) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (65536 + (so + j)) := by rw [addr_add_off, Nat.add_assoc]
  have ha2 : base + BitVec.ofNat 64 (65536 + dn) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (65536 + (dn + j)) := by rw [addr_add_off, Nat.add_assoc]
  have hj1 : BitVec.ofNat 64 j + 0x1#64 = BitVec.ofNat 64 (j + 1) := ofNat64_add j 1
  unfold tcpExecHighBlk10Step
  simp only [Bind.bind, Option.bind, ha1, ha2, readStateMem_ws_mem hj rfl,
    List.headD_cons, zext_trunc_8, writeRWRegions_ws_mem hdj rfl, hj1]

theorem blk10_ok {ro : List ReadRegion} {base : BitVec 64} {so dn ln : Nat}
    (hso : so + ln ≤ memSz) (hdn : dn + ln ≤ memSz) (rem : Nat) :
    ∀ {j fuel : Nat} {st : VState}, ln = j + 1 + rem → rem + 2 ≤ fuel →
    tcpExecHighFuelBlk10 ro fuel (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 j)
      (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) (wsRW base st) =
      some (wsRW base ⟨st.regs, doCopy (so + j) (dn + j) (rem + 1) st.mem⟩) := by
  induction rem with
  | zero =>
    intro j fuel st hln hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    rw [tcpExecHighFuelBlk10.eq_2, blk10Step_rw (by omega) (by omega)]
    have hnlt : ¬ (BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln) := by
      rw [ofNat64_lt_iff (by unfold memSz at hso; omega) (by unfold memSz at hso; omega)]; omega
    rw [ite_eq_right hnlt, tcpExecHighFuelBlk11.eq_2]
    simp only [doCopy]
  | succ rem ih =>
    intro j fuel st hln hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [tcpExecHighFuelBlk10.eq_2, blk10Step_rw (by omega) (by omega)]
    have hlt : BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln := by
      rw [ofNat64_lt_iff (by unfold memSz at hso; omega) (by unfold memSz at hso; omega)]; omega
    rw [ite_eq_left hlt, ih (j := j + 1) (by omega) (by omega)]
    have he1 : so + (j + 1) = so + j + 1 := by omega
    have he2 : dn + (j + 1) = dn + j + 1 := by omega
    rw [he1, he2]
    conv => rhs; rw [doCopy.eq_2]


theorem zext64_eq_ofNat (v : BitVec 32) : v.zeroExtend 64 = BitVec.ofNat 64 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)]

theorem zext64_beq_zero (v : BitVec 32) : (v.zeroExtend 64 == 0#64) = decide (v.toNat = 0) := by
  rw [zext64_eq_ofNat]
  have hv := v.isLt
  cases hd : decide (v.toNat = 0)
  · rw [decide_eq_false_iff_not] at hd
    rw [beq_eq_false_iff_ne]
    intro heq
    have := congrArg BitVec.toNat heq
    simp [Nat.mod_eq_of_lt (by omega : v.toNat < 2 ^ 64)] at this
    exact hd this
  · rw [decide_eq_true_eq] at hd
    simp [hd]

def CopyOk (so dn ln : Nat) : Prop := so + ln ≤ memSz ∧ dn + ln ≤ memSz

theorem blk8_ok {ro : List ReadRegion} {base : BitVec 64} {st : VState} {fuel : Nat}
    (hok : CopyOk (st.regs 123).toNat (st.regs 124).toNat (st.regs 125).toNat)
    (hf : (st.regs 125).toNat + 3 ≤ fuel) :
    tcpExecHighFuelBlk8 ro fuel base (base + 0x10000#64) (wsRW base st) =
      some (wsRW base ⟨st.regs,
        doCopy (st.regs 123).toNat (st.regs 124).toNat (st.regs 125).toNat st.mem⟩) := by
  obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have ha3 : base + 0x1ec#64 = base + BitVec.ofNat 64 (123 * 4) := rfl
  have ha4 : base + 0x1f0#64 = base + BitVec.ofNat 64 (124 * 4) := rfl
  have ha5 : base + 0x1f4#64 = base + BitVec.ofNat 64 (125 * 4) := rfl
  rw [tcpExecHighFuelBlk8.eq_2]
  simp only [Bind.bind, Option.bind,
    readStateMem_ws_reg (by decide : 123 < nregs) ha3,
    readStateMem_ws_reg (by decide : 124 < nregs) ha4,
    readStateMem_ws_reg (by decide : 125 < nregs) ha5,
    AtomSep.Pure.word32OfBytesLE_leBytes32, zext64_beq_zero, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos (st.regs 125).toNat with hz | hpos
  · rw [ite_eq_left hz]
    obtain ⟨f'', rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rw [tcpExecHighFuelBlk11.eq_2, hz]
    rfl
  · have hnz : ¬ (st.regs 125).toNat = 0 := by omega
    rw [ite_eq_right hnz]
    obtain ⟨f'', rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rw [tcpExecHighFuelBlk9.eq_2]
    simp only [zext64_eq_ofNat]
    simp only [addr_add_off]
    obtain ⟨rem, hrem⟩ : ∃ r, (st.regs 125).toNat = 0 + 1 + r :=
      ⟨(st.regs 125).toNat - 1, by omega⟩
    rw [blk10_ok hok.1 hok.2 rem hrem (by omega)]
    simp only [Nat.add_zero]
    rw [hrem]; simp only [Nat.zero_add, Nat.add_comm 1 rem]



theorem blk7Step_rw {ro : List ReadRegion} {base p4 p5 : BitVec 64} {so dn ln j : Nat} {st : VState}
    {kt kf} (hj : so + j < memSz) (hdj : dn + j < memSz) :
    tcpExecHighBlk7Step ro kt kf (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 j)
      (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) p4 p5 (wsRW base st) =
      let rw' := wsRW base ⟨st.regs, fun x => if x = dn + j then st.mem (so + j) else st.mem x⟩
      if BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln then
        kt (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 (j + 1))
           (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) p4 p5 rw'
      else kf p4 p5 rw' := by
  have ha1 : base + BitVec.ofNat 64 (65536 + so) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (65536 + (so + j)) := by rw [addr_add_off, Nat.add_assoc]
  have ha2 : base + BitVec.ofNat 64 (65536 + dn) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (65536 + (dn + j)) := by rw [addr_add_off, Nat.add_assoc]
  have hj1 : BitVec.ofNat 64 j + 0x1#64 = BitVec.ofNat 64 (j + 1) := ofNat64_add j 1
  unfold tcpExecHighBlk7Step
  simp only [Bind.bind, Option.bind, ha1, ha2, readStateMem_ws_mem hj rfl,
    List.headD_cons, zext_trunc_8, writeRWRegions_ws_mem hdj rfl, hj1]

theorem blk7_ok {ro : List ReadRegion} {base p4 p5 : BitVec 64} {so dn ln : Nat}
    (hso : so + ln ≤ memSz) (hdn : dn + ln ≤ memSz) (rem : Nat) :
    ∀ {j fuel : Nat} {st : VState}, ln = j + 1 + rem → rem + 1 ≤ fuel →
    tcpExecHighFuelBlk7 ro fuel (base + BitVec.ofNat 64 (65536 + so)) (BitVec.ofNat 64 j)
      (base + BitVec.ofNat 64 (65536 + dn)) (BitVec.ofNat 64 ln) p4 p5 (wsRW base st) =
      tcpExecHighFuelBlk8 ro (fuel - (rem + 1)) p4 p5
        (wsRW base ⟨st.regs, doCopy (so + j) (dn + j) (rem + 1) st.mem⟩) := by
  induction rem with
  | zero =>
    intro j fuel st hln hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [tcpExecHighFuelBlk7.eq_2, blk7Step_rw (by omega) (by omega)]
    have hnlt : ¬ (BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln) := by
      rw [ofNat64_lt_iff (by unfold memSz at hso; omega) (by unfold memSz at hso; omega)]; omega
    rw [ite_eq_right hnlt]
    have hsub : fuel' + 1 - (0 + 1) = fuel' := by omega
    rw [hsub]; rfl
  | succ rem ih =>
    intro j fuel st hln hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [tcpExecHighFuelBlk7.eq_2, blk7Step_rw (by omega) (by omega)]
    have hlt : BitVec.ofNat 64 (j + 1) < BitVec.ofNat 64 ln := by
      rw [ofNat64_lt_iff (by unfold memSz at hso; omega) (by unfold memSz at hso; omega)]; omega
    rw [ite_eq_left hlt, ih (j := j + 1) (by omega) (by omega)]
    have hsub : fuel' - (rem + 1) = fuel' + 1 - (rem + 1 + 1) := by omega
    have he1 : so + (j + 1) = so + j + 1 := by omega
    have he2 : dn + (j + 1) = dn + j + 1 := by omega
    rw [hsub, he1, he2]; rfl

def CopiesOk (regs : Nat → BV) : Prop :=
  CopyOk (regs 120).toNat (regs 121).toNat (regs 122).toNat ∧
  CopyOk (regs 123).toNat (regs 124).toNat (regs 125).toNat

def applyCopies (st : VState) : VState :=
  let m1 := doCopy (st.regs 120).toNat (st.regs 121).toNat (st.regs 122).toNat st.mem
  let m2 := doCopy (st.regs 123).toNat (st.regs 124).toNat (st.regs 125).toNat m1
  ⟨st.regs, m2⟩

theorem blk5_ok {ro : List ReadRegion} {base : BitVec 64} {st : VState} {fuel : Nat}
    (hok : CopiesOk st.regs)
    (hf : (st.regs 122).toNat + (st.regs 125).toNat + 6 ≤ fuel) :
    tcpExecHighFuelBlk5 ro fuel base (wsRW base st) = some (wsRW base (applyCopies st)) := by
  obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have ha0 : base + 0x1e0#64 = base + BitVec.ofNat 64 (120 * 4) := rfl
  have ha1 : base + 0x1e4#64 = base + BitVec.ofNat 64 (121 * 4) := rfl
  have ha2 : base + 0x1e8#64 = base + BitVec.ofNat 64 (122 * 4) := rfl
  rw [tcpExecHighFuelBlk5.eq_2]
  simp only [Bind.bind, Option.bind,
    readStateMem_ws_reg (by decide : 120 < nregs) ha0,
    readStateMem_ws_reg (by decide : 121 < nregs) ha1,
    readStateMem_ws_reg (by decide : 122 < nregs) ha2,
    AtomSep.Pure.word32OfBytesLE_leBytes32, zext64_beq_zero, decide_eq_true_eq]
  rcases Nat.eq_zero_or_pos (st.regs 122).toNat with hz | hpos
  · rw [ite_eq_left hz, blk8_ok hok.2 (by omega)]
    unfold applyCopies; rw [hz]; rfl
  · have hnz : ¬ (st.regs 122).toNat = 0 := by omega
    rw [ite_eq_right hnz]
    obtain ⟨f'', rfl⟩ : ∃ f, fuel' = f + 1 := ⟨fuel' - 1, by omega⟩
    rw [tcpExecHighFuelBlk6.eq_2]
    simp only [zext64_eq_ofNat, addr_add_off]
    obtain ⟨rem, hrem⟩ : ∃ r, (st.regs 122).toNat = 0 + 1 + r :=
      ⟨(st.regs 122).toNat - 1, by omega⟩
    rw [blk7_ok hok.1.1 hok.1.2 rem hrem (by omega)]
    refine Eq.trans (blk8_ok ?_ ?_) ?_
    · exact hok.2
    · show (st.regs 125).toNat + 3 ≤ f'' - (rem + 1); omega
    unfold applyCopies
    simp only [Nat.add_zero]
    rw [hrem]; simp only [Nat.zero_add, Nat.add_comm 1 rem]


theorem ofNat64_shl2 (k : Nat) : (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (k * 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft]
  omega

-- Partial writeback view after kk steps:
def wbPartial (n kk : Nat) (env : Nat → BV) : Nat → BV :=
  fun x => if x < kk then env (n + x) else env x

theorem upd_wbPartial {n kk : Nat} {env : Nat → BV} (_hle : nin ≤ n) (hkk : kk < nin) :
    upd (wbPartial n kk env) kk (wbPartial n kk env (n + kk)) = wbPartial n (kk + 1) env := by
  funext x
  have hn : ¬ (n + kk < kk) := by omega
  by_cases hxk : x = kk
  · subst hxk; simp [upd, wbPartial, hn]
  · by_cases hlt : x < kk
    · have hlt' : x < kk + 1 := by omega
      simp [upd, wbPartial, hxk, hlt, hlt']
    · have hn' : ¬ x < kk + 1 := by omega
      simp [upd, wbPartial, hxk, hlt, hn']

theorem blk4_ok {ro : List ReadRegion} {base : BitVec 64} {n : Nat} {st : VState}
    (hn1 : nin ≤ n) (hn2 : n + nin ≤ nregs) (rem : Nat) :
    ∀ {kk fuel : Nat}, nin = kk + 1 + rem → rem + 1 ≤ fuel →
    tcpExecHighFuelBlk4 ro fuel (base + BitVec.ofNat 64 (n * 4)) (BitVec.ofNat 64 kk) base
      (wsRW base ⟨wbPartial n kk st.regs, st.mem⟩) =
      tcpExecHighFuelBlk5 ro (fuel - (rem + 1)) base
        (wsRW base ⟨writeback n st.regs, st.mem⟩) := by
  have hstep : ∀ (kk : Nat) {kt kf}, kk < nin →
      tcpExecHighBlk4Step ro kt kf (base + BitVec.ofNat 64 (n * 4)) (BitVec.ofNat 64 kk) base
        (wsRW base ⟨wbPartial n kk st.regs, st.mem⟩) =
        let rw' := wsRW base ⟨wbPartial n (kk + 1) st.regs, st.mem⟩
        if BitVec.ofNat 64 (kk + 1) < 0x80#64 then
          kt (base + BitVec.ofNat 64 (n * 4)) (BitVec.ofNat 64 (kk + 1)) base rw'
        else kf base rw' := by
    intro kk kt kf hkk
    have ha : base + BitVec.ofNat 64 (n * 4) + BitVec.ofNat 64 (kk * 4) =
        base + BitVec.ofNat 64 ((n + kk) * 4) := by
      rw [addr_add_off]; congr 2; omega
    have hk1 : BitVec.ofNat 64 kk + 0x1#64 = BitVec.ofNat 64 (kk + 1) := ofNat64_add kk 1
    unfold tcpExecHighBlk4Step
    simp only [Bind.bind, Option.bind, ofNat64_shl2,
      readStateMem_ws_reg (by omega : n + kk < nregs) ha,
      AtomSep.Pure.word32OfBytesLE_leBytes32,
      writeRWRegions_ws_reg (by unfold nin nregs at *; omega : kk < nregs) rfl,
      upd_wbPartial hn1 hkk, hk1]
  induction rem with
  | zero =>
    intro kk fuel hnin hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [tcpExecHighFuelBlk4.eq_2, hstep kk (by omega)]
    have hnlt : ¬ (BitVec.ofNat 64 (kk + 1) < 0x80#64) := by
      change ¬ (BitVec.ofNat 64 (kk + 1) < BitVec.ofNat 64 128)
      rw [ofNat64_lt_iff (by unfold nin at hnin; omega) (by omega)]
      unfold nin at hnin; omega
    rw [ite_eq_right hnlt]
    have hsub : fuel' + 1 - (0 + 1) = fuel' := by omega
    have hke : kk + 1 = nin := by omega
    rw [hsub, hke]; rfl
  | succ rem ih =>
    intro kk fuel hnin hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    rw [tcpExecHighFuelBlk4.eq_2, hstep kk (by omega)]
    have hlt : BitVec.ofNat 64 (kk + 1) < 0x80#64 := by
      change BitVec.ofNat 64 (kk + 1) < BitVec.ofNat 64 128
      rw [ofNat64_lt_iff (by unfold nin at hnin; omega) (by omega)]
      unfold nin at hnin; omega
    rw [ite_eq_left hlt, ih (by omega) (by omega)]
    have hsub : fuel' - (rem + 1) = fuel' + 1 - (rem + 1 + 1) := by omega
    rw [hsub]

theorem blk3_ok {ro : List ReadRegion} {base : BitVec 64} {n : Nat} {st : VState} {fuel : Nat}
    (hn1 : nin ≤ n) (hn2 : n + nin ≤ nregs) (hf : nin + 1 ≤ fuel) :
    tcpExecHighFuelBlk3 ro fuel base (BitVec.ofNat 64 n) (wsRW base st) =
      tcpExecHighFuelBlk5 ro (fuel - (nin + 1)) base
        (wsRW base ⟨writeback n st.regs, st.mem⟩) := by
  obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  rw [tcpExecHighFuelBlk3.eq_2]
  simp only [ofNat64_shl2]
  have hst : st = ⟨wbPartial n 0 st.regs, st.mem⟩ := by
    have hr : wbPartial n 0 st.regs = st.regs := by funext x; simp [wbPartial]
    rw [hr]
  conv => lhs; rw [hst]
  rw [blk4_ok (st := st) hn1 hn2 127 (kk := 0) (by decide) (by unfold nin at hf; omega)]
  have hsub : fuel' - (127 + 1) = fuel' + 1 - (nin + 1) := by unfold nin; omega
  rw [hsub]


def u64sToBytes : List (BitVec 64) → List (BitVec 8)
  | [] => []
  | w :: rest => leBytes64 w ++ u64sToBytes rest

theorem leBytes64_length (w : BitVec 64) : (leBytes64 w).length = 8 := by simp [leBytes64]

@[simp] theorem u64sToBytes_length (ws : List (BitVec 64)) :
    (u64sToBytes ws).length = ws.length * 8 := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [u64sToBytes, List.length_append, leBytes64_length, ih, List.length_cons]
    omega

theorem readSlice_u64s (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length) :
    AtomSep.Pure.readSlice (u64sToBytes ws) (i * 8) 8 = leBytes64 ws[i] := by
  induction ws generalizing i with
  | nil => cases hi
  | cons w rest ih =>
    cases i with
    | zero =>
      unfold AtomSep.Pure.readSlice u64sToBytes
      simp only [Nat.zero_mul, List.drop_zero, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by rw [leBytes64_length]; omega)]
      exact List.take_of_length_le (by rw [leBytes64_length]; omega)
    | succ i =>
      have hi' : i < rest.length := by simp at hi; omega
      unfold AtomSep.Pure.readSlice u64sToBytes
      have hmul : (i + 1) * 8 = 8 + i * 8 := by omega
      rw [hmul, List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; omega), List.nil_append]
      have hsub : 8 + i * 8 - (leBytes64 w).length = i * 8 := by rw [leBytes64_length]; omega
      rw [hsub]
      exact ih i hi'

def codeWords (cs : List UOp) : List (BitVec 64) :=
  BitVec.ofNat 64 cs.length :: cs.map encOp

def codeBytes (cs : List UOp) : List (BitVec 8) := u64sToBytes (codeWords cs)

def codeRO (cbase : BitVec 64) (cs : List UOp) : List ReadRegion :=
  [(cbase, codeBytes cs)]

theorem readStateMem_code {cbase base addr : BitVec 64} {cs : List UOp} {st : VState}
    (hno : RWArray.NoOvl base wsSz cbase (codeBytes cs).length)
    {i : Nat} (hi : i < (codeWords cs).length)
    (haddr : addr = cbase + BitVec.ofNat 64 (i * 8)) :
    readStateMem (codeRO cbase cs) (wsRW base st) addr .X64 =
      some (leBytes64 (codeWords cs)[i]) := by
  have hbnd : i * 8 + 8 ≤ (codeBytes cs).length := by
    unfold codeBytes; rw [u64sToBytes_length]; omega
  have hmiss : ¬ ((addr - base).toNat + MemWidth.X64.bytes ≤ (wsBytes st).length) := by
    rw [wsBytes_length]
    exact RWArray.NoOvl.not_in_region hno haddr (by decide) hbnd
  have hrw : readRWRegions (wsRW base st) addr .X64 = .miss := by
    unfold wsRW
    rw [readRWRegions_init, decide_eq_false hmiss]; rfl
  have hlt : i * 8 < 2 ^ 64 := by have := hno.2.1; omega
  have hsub : (addr - cbase).toNat = i * 8 := by
    subst haddr; exact RWArray.add_sub_cancel_toNat hlt
  unfold readStateMem codeRO
  rw [hrw]
  unfold readMemRegions
  have hx8 : MemWidth.X64.bytes = 8 := rfl
  simp only [hsub, hx8, decide_eq_true hbnd, ↓reduceIte]
  exact congrArg some (readSlice_u64s _ i hi)


def opTag (ins : BitVec 64) : BitVec 32 := ins.truncate 32 &&& 7#32
def fldA (ins : BitVec 64) : BitVec 64 := (ins >>> 16) &&& 0x3fff#64
def fldB (ins : BitVec 64) : BitVec 64 := (ins >>> 32) &&& 0x3fff#64
def fldC (ins : BitVec 64) : BitVec 64 := (ins >>> 48) &&& 0x3fff#64
def fldImm (ins : BitVec 64) : BitVec 32 := (ins >>> 32).truncate 32

theorem ubfx_a (v : BitVec 64) : evalBitfield .W64 .UBFM 0#64 v 16 29 = fldA v := by
  unfold evalBitfield fldA; simp
theorem ubfx_b (v : BitVec 64) : evalBitfield .W64 .UBFM 0#64 v 32 45 = fldB v := by
  unfold evalBitfield fldB; simp
theorem ubfx_c (v : BitVec 64) : evalBitfield .W64 .UBFM 0#64 v 48 61 = fldC v := by
  unfold evalBitfield fldC; simp

theorem fldA_lt (ins : BitVec 64) : (fldA ins).toNat < nregs := by
  unfold fldA nregs; bv_smt
theorem fldB_lt (ins : BitVec 64) : (fldB ins).toNat < nregs := by
  unfold fldB nregs; bv_smt
theorem fldC_lt (ins : BitVec 64) : (fldC ins).toNat < nregs := by
  unfold fldC nregs; bv_smt

theorem bv_shl2 (x : BitVec 64) : x <<< 2 = BitVec.ofNat 64 (x.toNat * 4) := by
  have hx : x = BitVec.ofNat 64 x.toNat := by simp
  conv => lhs; rw [hx]
  exact ofNat64_shl2 x.toNat

def stepAlu (ins : BitVec 64) (env : Nat → BV) : BV :=
  let va := env (fldA ins).toNat
  let vb := env (fldB ins).toNat
  let vc := env (fldC ins).toNat
  let v23 := if va == 0#32 then vc else vb
  let t := opTag ins
  let v29 := if t == 0#32 then fldImm ins else v23
  let v34 := if t == 1#32 then vb + va else v29
  let v46 := if t == 2#32 then va - vb else v34
  let v52 := if t == 3#32 then vb &&& va else v46
  let v56 := if t == 4#32 then vb ||| va else v52
  let v60 := if t == 5#32 then (if vb ≤ va then 0#32 else 1#32) else v56
  if t == 6#32 then (if va != vb then 0#32 else 1#32) else v60

theorem ofNat64_shl3 (k : Nat) : (BitVec.ofNat 64 k <<< 3) = BitVec.ofNat 64 (k * 8) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_shiftLeft]; omega

theorem blk2Step_rw {cbase base p3 : BitVec 64} {cs : List UOp} {st : VState} {i : Nat} {kt kf}
    (hno : RWArray.NoOvl base wsSz cbase (codeBytes cs).length)
    (hi : i < cs.length) (hin : nin + i < nregs) :
    tcpExecHighBlk2Step (codeRO cbase cs) kt kf (cbase + 8#64) (BitVec.ofNat 64 i) base p3 (wsRW base st) =
      let rw' := wsRW base ⟨upd st.regs (nin + i) (stepAlu (encOp cs[i]) st.regs), st.mem⟩
      if BitVec.ofNat 64 (i + 1) < p3 then
        kt (cbase + 8#64) (BitVec.ofNat 64 (i + 1)) base p3 rw'
      else kf base p3 rw' := by
  have hac : cbase + 8#64 + BitVec.ofNat 64 (i * 8) = cbase + BitVec.ofNat 64 ((i + 1) * 8) := by
    rw [addr_add_off]; congr 2; omega
  have hicw : i + 1 < (codeWords cs).length := by simp [codeWords, hi]
  have hcw : (codeWords cs)[i + 1] = encOp cs[i] := by simp [codeWords]
  have hrc := readStateMem_code (st := st) hno hicw hac
  rw [hcw] at hrc
  have haw : base + BitVec.ofNat 64 i <<< 2 + 0x200#64 = base + BitVec.ofNat 64 ((nin + i) * 4) := by
    rw [ofNat64_shl2, addr_add_off]; congr 2; unfold nin; omega
  have hi1 : BitVec.ofNat 64 i + 0x1#64 = BitVec.ofNat 64 (i + 1) := ofNat64_add i 1
  unfold tcpExecHighBlk2Step
  simp only [Bind.bind, Option.bind, ofNat64_shl3, hrc,
    AtomSep.Pure.word64OfBytesLE_leBytes64, ubfx_a, ubfx_b, ubfx_c, bv_shl2,
    readStateMem_ws_reg (fldA_lt _) rfl, readStateMem_ws_reg (fldB_lt _) rfl,
    readStateMem_ws_reg (fldC_lt _) rfl, AtomSep.Pure.word32OfBytesLE_leBytes32,
    hi1]
  rw [← bv_shl2]
  simp only [writeRWRegions_ws_reg hin haw]
  rfl


theorem and7_of_lt {t : BitVec 64} (ht : t < 8#64) : t &&& 7#64 = t := by bv_smt
theorem and3fff_of_lt {a : BitVec 64} (ha : a < 16384#64) : a &&& 0x3fff#64 = a := by bv_smt

def mkIns (t a b c : BitVec 64) : BitVec 64 :=
  (t &&& 7#64) ||| ((a &&& 0x3fff#64) <<< 16) ||| ((b &&& 0x3fff#64) <<< 32) ||| ((c &&& 0x3fff#64) <<< 48)

theorem mkIns_op (t a b c : BitVec 64) : opTag (mkIns t a b c) = (t &&& 7#64).truncate 32 := by
  unfold opTag mkIns; bv_smt
theorem mkIns_a (t a b c : BitVec 64) : fldA (mkIns t a b c) = a &&& 0x3fff#64 := by
  unfold fldA mkIns; bv_smt
theorem mkIns_b (t a b c : BitVec 64) : fldB (mkIns t a b c) = b &&& 0x3fff#64 := by
  unfold fldB mkIns; bv_smt
theorem mkIns_c (t a b c : BitVec 64) : fldC (mkIns t a b c) = c &&& 0x3fff#64 := by
  unfold fldC mkIns; bv_smt

theorem pack_abc_bv (t a b c : BitVec 64) (ht : t < 8#64)
    (ha : a < 16384#64) (hb : b < 16384#64) (hc : c < 16384#64) :
    let ins := t ||| (a <<< 16) ||| (b <<< 32) ||| (c <<< 48)
    opTag ins = t.truncate 32 ∧ fldA ins = a ∧ fldB ins = b ∧ fldC ins = c := by
  have heq : t ||| (a <<< 16) ||| (b <<< 32) ||| (c <<< 48) = mkIns t a b c := by
    unfold mkIns; rw [and7_of_lt ht, and3fff_of_lt ha, and3fff_of_lt hb, and3fff_of_lt hc]
  dsimp only
  rw [heq, mkIns_op, mkIns_a, mkIns_b, mkIns_c,
    and7_of_lt ht, and3fff_of_lt ha, and3fff_of_lt hb, and3fff_of_lt hc]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem pack_ab_bv (t a b : BitVec 64) (ht : t < 8#64) (ha : a < 16384#64) (hb : b < 16384#64) :
    let ins := t ||| (a <<< 16) ||| (b <<< 32)
    opTag ins = t.truncate 32 ∧ fldA ins = a ∧ fldB ins = b := by
  have h := pack_abc_bv t a b 0#64 ht ha hb (by decide)
  have heq : t ||| (a <<< 16) ||| (b <<< 32) ||| (0#64 <<< 48) =
    t ||| (a <<< 16) ||| (b <<< 32) := by simp
  dsimp only at h ⊢; rw [heq] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem pack_cnst_bv (v : BitVec 32) :
    opTag (v.zeroExtend 64 <<< 32) = 0#32 ∧ fldImm (v.zeroExtend 64 <<< 32) = v := by
  refine ⟨?_, ?_⟩
  · ext i hi; simp [opTag]
  · ext i hi; simp [fldImm, show 32 + i < 64 from by omega, show ¬ 32 + i < 32 from by omega,
      show i < 64 from by omega, BitVec.getLsbD_eq_getElem hi]

theorem ofNat64_lt_nregs {a : Nat} (ha : a < nregs) : BitVec.ofNat 64 a < 16384#64 := by
  change BitVec.ofNat 64 a < BitVec.ofNat 64 16384
  rw [ofNat64_lt_iff (by unfold nregs at ha; omega) (by omega)]
  exact ha

theorem ofNat64_toNat_nregs {a : Nat} (ha : a < nregs) : (BitVec.ofNat 64 a).toNat = a := by
  simp [Nat.mod_eq_of_lt (by unfold nregs at ha; omega : a < 2 ^ 64)]

theorem stepAlu_encOp {env : Nat → BV} {op : UOp} (hw : wfOp nregs op) :
    stepAlu (encOp op) env = evalOp env op := by
  cases op with
  | cnst v =>
    have hp := pack_cnst_bv v
    simp [stepAlu, encOp, evalOp, hp.1, hp.2]
  | add a b =>
    have hp := pack_ab_bv 1#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (1#64 : BitVec 64).truncate 32 = 1#32 := rfl
    rw [ht] at hp
    simp [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2, BitVec.add_comm]
  | sub a b =>
    have hp := pack_ab_bv 2#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (2#64 : BitVec 64).truncate 32 = 2#32 := rfl
    rw [ht] at hp
    simp [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2]
  | band a b =>
    have hp := pack_ab_bv 3#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (3#64 : BitVec 64).truncate 32 = 3#32 := rfl
    rw [ht] at hp
    simp [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2, BitVec.and_comm]
  | bor a b =>
    have hp := pack_ab_bv 4#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (4#64 : BitVec 64).truncate 32 = 4#32 := rfl
    rw [ht] at hp
    simp [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2, BitVec.or_comm]
  | ult a b =>
    have hp := pack_ab_bv 5#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (5#64 : BitVec 64).truncate 32 = 5#32 := rfl
    rw [ht] at hp
    simp only [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2]
    have hle : (env b ≤ env a) ↔ ¬ (env a < env b) := by
      simp [BitVec.le_def, BitVec.lt_def]
    by_cases hlt : env a < env b
    · have hn : ¬ env b ≤ env a := fun hc => hle.mp hc hlt
      simp [hlt, hn]
    · have hp' : env b ≤ env a := hle.mpr hlt
      simp [hlt, hp']
  | beq a b =>
    have hp := pack_ab_bv 6#64 _ _ (by decide) (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2)
    have ht : (6#64 : BitVec 64).truncate 32 = 6#32 := rfl
    rw [ht] at hp
    simp only [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2, bne]
    cases env a == env b <;> simp
  | ite c t f =>
    have hp := pack_abc_bv 7#64 _ _ _ (by decide)
      (ofNat64_lt_nregs hw.1) (ofNat64_lt_nregs hw.2.1) (ofNat64_lt_nregs hw.2.2)
    have ht : (7#64 : BitVec 64).truncate 32 = 7#32 := rfl
    rw [ht] at hp
    simp only [stepAlu, encOp, evalOp, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
      ofNat64_toNat_nregs hw.1, ofNat64_toNat_nregs hw.2.1, ofNat64_toNat_nregs hw.2.2, bne]
    by_cases hcz : env c = 0#32 <;> simp [hcz]


theorem wfOp_mono {o1 o2 : Nat} {op : UOp} (hw : wfOp o1 op) (hle : o1 ≤ o2) : wfOp o2 op := by
  cases op <;> simp only [wfOp] at hw ⊢ <;>
    first | refine ⟨by omega, by omega⟩ | exact ⟨by omega, by omega, by omega⟩

theorem wf_getElem {o : Nat} {cs : List UOp} (hw : Wf o cs) (i : Nat) (hi : i < cs.length) :
    wfOp (o + i) cs[i] := by
  induction cs generalizing o i with
  | nil => cases hi
  | cons hd tl ih =>
    cases i with
    | zero => simpa using hw.1
    | succ i =>
      have : o + (i + 1) = o + 1 + i := by omega
      rw [this]; exact ih hw.2 i (by simp at hi; omega)

theorem execCode_drop {env : Nat → BV} {cs : List UOp} {i : Nat} (hi : i < cs.length) :
    execCode env (nin + i) (cs.drop i) =
      execCode (upd env (nin + i) (evalOp env cs[i])) (nin + (i + 1)) (cs.drop (i + 1)) := by
  have hd : cs.drop i = cs[i] :: cs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hd]
  have ha : nin + i + 1 = nin + (i + 1) := by omega
  conv => lhs; unfold execCode
  rw [ha]

theorem blk2_ok {cbase base : BitVec 64} {cs : List UOp}
    (hno : RWArray.NoOvl base wsSz cbase (codeBytes cs).length)
    (hwf : Wf nin cs) (hn2 : cs.length + nin ≤ nregs) (rem : Nat) :
    ∀ {i fuel : Nat} {st : VState}, cs.length = i + 1 + rem → rem + 1 ≤ fuel →
    tcpExecHighFuelBlk2 (codeRO cbase cs) fuel (cbase + 8#64) (BitVec.ofNat 64 i) base
      (BitVec.ofNat 64 cs.length) (wsRW base st) =
      tcpExecHighFuelBlk3 (codeRO cbase cs) (fuel - (rem + 1)) base (BitVec.ofNat 64 cs.length)
        (wsRW base ⟨execCode st.regs (nin + i) (cs.drop i), st.mem⟩) := by
  have hnlt_bnd : cs.length < 2 ^ 64 := by unfold nin nregs at hn2; omega
  have halu : ∀ (i : Nat) (hi : i < cs.length) env, stepAlu (encOp cs[i]) env = evalOp env cs[i] :=
    fun i hi env => stepAlu_encOp (wfOp_mono (wf_getElem hwf i hi) (by omega))
  induction rem with
  | zero =>
    intro i fuel st hlen hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hi : i < cs.length := by omega
    rw [tcpExecHighFuelBlk2.eq_2, blk2Step_rw hno hi (by omega), halu i hi]
    have hnlt : ¬ (BitVec.ofNat 64 (i + 1) < BitVec.ofNat 64 cs.length) := by
      rw [ofNat64_lt_iff (by omega) hnlt_bnd]; omega
    rw [ite_eq_right hnlt, execCode_drop hi]
    have hdrop : cs.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
    have hsub : fuel' + 1 - (0 + 1) = fuel' := by omega
    rw [hdrop, hsub]; rfl
  | succ rem ih =>
    intro i fuel st hlen hf
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hi : i < cs.length := by omega
    rw [tcpExecHighFuelBlk2.eq_2, blk2Step_rw hno hi (by omega), halu i hi]
    have hlt : BitVec.ofNat 64 (i + 1) < BitVec.ofNat 64 cs.length := by
      rw [ofNat64_lt_iff (by omega) hnlt_bnd]; omega
    rw [ite_eq_left hlt, ih (i := i + 1) (by omega) (by omega), execCode_drop hi]
    have hsub : fuel' - (rem + 1) = fuel' + 1 - (rem + 1 + 1) := by omega
    rw [hsub]

theorem tcpExec_high_ok {cbase base : BitVec 64} {cs : List UOp} {st : VState} {fuel : Nat}
    (hno : RWArray.NoOvl base wsSz cbase (codeBytes cs).length)
    (hwf : Wf nin cs) (hn1 : nin ≤ cs.length) (hn2 : cs.length + nin ≤ nregs)
    (hcp : CopiesOk (writeback cs.length (execCode st.regs nin cs)))
    (hf : cs.length + nin + memSz + memSz + 10 ≤ fuel) :
    tcpExecHighFuel (codeRO cbase cs) fuel base cbase (wsRW base st) =
      some (wsRW base (execVm cs st)) := by
  unfold tcpExecHighFuel
  obtain ⟨f1, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
  rw [tcpExecHighFuelBlk0.eq_2]
  have hrc : readStateMem (codeRO cbase cs) (wsRW base st) cbase .X64 =
      some (leBytes64 (BitVec.ofNat 64 cs.length)) := by
    have hi : 0 < (codeWords cs).length := by simp [codeWords]
    have := readStateMem_code (addr := cbase) (st := st) hno hi (by simp)
    simpa [codeWords] using this
  have hpos : 0 < cs.length := by unfold nin at hn1; omega
  have hnz : (BitVec.ofNat 64 cs.length == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro heq
    have hc := congrArg BitVec.toNat heq
    have hlt64 : cs.length < 2 ^ 64 := by unfold nin nregs at hn2; omega
    have hzt : cs.length = 0 := by simpa [Nat.mod_eq_of_lt hlt64] using hc
    omega
  simp only [Bind.bind, Option.bind, hrc, AtomSep.Pure.word64OfBytesLE_leBytes64,
    hnz, Bool.false_eq_true, ↓reduceIte]
  rw [tcpExecHighFuelBlk1.eq_2]
  obtain ⟨rem, hrem⟩ : ∃ r, cs.length = 0 + 1 + r := ⟨cs.length - 1, by omega⟩
  rw [blk2_ok hno hwf hn2 rem hrem (by omega)]
  simp only [Nat.add_zero, List.drop_zero]
  rw [blk3_ok hn1 hn2 (by omega)]
  have hbnd1 : ((writeback cs.length (execCode st.regs nin cs)) 122).toNat ≤ memSz := by
    have := hcp.1.1; omega
  have hbnd2 : ((writeback cs.length (execCode st.regs nin cs)) 125).toNat ≤ memSz := by
    have := hcp.2.1; omega
  refine Eq.trans (blk5_ok ?_ ?_) ?_
  · exact hcp
  · show ((writeback cs.length (execCode st.regs nin cs)) 122).toNat +
      ((writeback cs.length (execCode st.regs nin cs)) 125).toNat + 6 ≤
      f1 - (rem + 1) - (nin + 1)
    omega
  · rfl


open AtomSep AtomSep.ObjLink Arm64.Process

def tcpExecSpec (cs : List UOp) (st : VState) (cbase : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x1 = cbase ∧ RWArray.NoOvl rb.x0 wsSz cbase (codeBytes cs).length⌝ ∗
      ptsTo rb.x0 .full (wsBytes st)
  post := fun rb _ => ptsTo rb.x0 .full (wsBytes (execVm cs st))

theorem tcp_exec_abi_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (cs : List UOp) (st : VState) (cbase : BitVec 64)
    (hwf : Wf nin cs) (hn1 : nin ≤ cs.length) (hn2 : cs.length + nin ≤ nregs)
    (hcp : CopiesOk (writeback cs.length (execCode st.regs nin cs)))
    (hctx : ctx ⊢ CodeAtomLoaded tcp_execAtom pl)
    (hro_ctx : ctx ⊢ ptsTo cbase .discarded (codeBytes cs)) :
    AbiCallOk onExit (pl.atomAddr tcp_execAtom.id) ctx (tcpExecSpec cs st cbase) := by
  refine abiCallOk_of_stateVoid_spec_conseq_ctx
    (preP := fun rb => rb.x1 = cbase ∧ RWArray.NoOvl rb.x0 wsSz cbase (codeBytes cs).length)
    (roOf := fun _ => [(cbase, .discarded, codeBytes cs)])
    (rwIn := fun rb => wsRW rb.x0 st)
    (rwOut := fun rb => wsRW rb.x0 (execVm cs st))
    (Nat.le_refl 0)
    (fun rb => by
      refine Entails.trans (sepConj_mono_left _ hro_ctx) ?_
      dsimp only [tcpExecSpec, wsRW, RWRegion.init, rwRegionsOwn, regionsOwn]
      sep_rw [ptsTo_to_rwBytesOwn rb.x0 (wsBytes st)]
      sep_perm)
    (fun rb _ => by
      refine Entails.trans (sepConj_elim_left _ _) ?_
      dsimp only [tcpExecSpec, wsRW, RWRegion.init, rwRegionsOwn]
      sep_rw [rwBytesOwn_to_ptsTo rb.x0 (wsBytes (execVm cs st))]
      sep_perm)
    ?_
  refine liftFnAtom_state_void_sound
    tcp_execAtom tcpExecMachCFG tcpExecHints tcpExecIR 2
    (fun rb => rb.x1 = cbase ∧ RWArray.NoOvl rb.x0 wsSz cbase (codeBytes cs).length)
    (fun _ => [(cbase, .discarded, codeBytes cs)])
    (fun rb => wsRW rb.x0 st)
    (fun rb => wsRW rb.x0 (execVm cs st))
    (fun _ => cs.length + nin + memSz + memSz + 10)
    hctx tcpExec_decompiled tcpExec_all64 rfl rfl rfl {}
    ?_
  intro rb ⟨hx1, hno⟩
  have hspec := tcpExec_high_ok (st := st) hno hwf hn1 hn2 hcp (Nat.le_refl _)
  rw [tcpExecHigh_eq_pure] at hspec
  have hro : sepRegionsToMem [(cbase, Dfrac.discarded, codeBytes cs)] = codeRO cbase cs := rfl
  rw [hro]
  refine tcpExecPureFuel_eq_some _ _ _ _ _ _ ?_
  change tcpExecPureFuel (codeRO cbase cs) _ rb.x0 rb.x1 _ = _
  rw [hx1]; exact hspec



theorem relocSiteAt_nil (off : Nat) : relocSiteAt [] off = none := rfl

theorem realizesWords_noRelocs {atom : CodeAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hr : atom.relocs = []) : ∀ k off bs, codeAtomRealizesWords atom pl base k off bs bs = true := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro off bs
    match k with
    | 0 => rfl
    | 1 => simp [codeAtomRealizesWords, hr, relocSiteAt_nil]
    | k' + 2 =>
      have h1 : relaxableAdrpAddAt atom off = none := by simp [relaxableAdrpAddAt, hr, relocSiteAt_nil]
      have h2 : relaxableGotPairAt atom off = none := by simp [relaxableGotPairAt, hr, relocSiteAt_nil]
      have h3 : relaxableTlsIePairAt atom off = none := by simp [relaxableTlsIePairAt, hr, relocSiteAt_nil]
      simp only [codeAtomRealizesWords, h1, h2, h3, hr, relocSiteAt_nil, beq_self_eq_true, Bool.true_and]
      exact ih (k' + 1) (by omega) _ _

def entryPl (entry : BitVec 64) : LinkPlacement := { atomAddr := fun _ => entry }

theorem tcp_exec_realizes (entry : BitVec 64) (hal : entry.toNat % 4 = 0)
    (hbnd : entry.toNat + tcp_execAtom.bytes.length ≤ 2 ^ 48) :
    codeAtomRealizesSlice tcp_execAtom (entryPl entry) tcp_execAtom.bytes = true := by
  have hmod4 : tcp_execAtom.bytes.length % 4 = 0 := by decide +kernel
  have hr : tcp_execAtom.relocs = [] := rfl
  have ha : Nat.max tcp_execAtom.align 4 = 4 := rfl
  have hpl : (entryPl entry).atomAddr tcp_execAtom.id = entry := rfl
  unfold codeAtomRealizesSlice
  simp only [hpl, ha, hmod4, beq_self_eq_true, Bool.true_and, hal, decide_eq_true hbnd, hr,
    List.all_nil]
  exact realizesWords_noRelocs hr _ _ _

end TcpImpl
