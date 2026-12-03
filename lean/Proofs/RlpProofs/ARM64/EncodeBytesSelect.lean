import RlpProofs.ARM64.EncodeDispatch
import RlpProofs.ARM64.EncodeLiteral
import RlpProofs.ARM64.EncodeCopyState

namespace Rlp.ARM64
open Crypto.ARM64.Imported

inductive EncodeByteRoute where | literal | short | long

def EncodeByteRoute.offset : EncodeByteRoute → Nat
  | .literal => 0x42c
  | .short => 0x43c
  | .long => 0x448

def encodeByteRoute (n : Nat) (byte : UInt8) : EncodeByteRoute :=
  if n = 1 ∧ byte < 0x80 then .literal else if n < 56 then .short else .long

def encodeByteSelectionEvents (base sp source : Addr) (n : Nat) (byte : UInt8) :
    List Rlp.Baseline.Event :=
  [measureEvent (base+0x418#64) sp, measureEvent (base+0x41c#64) sp] ++
    (if n = 1 then
      [measureEvent (base+0x420#64) sp [source], measureEvent (base+0x424#64) sp,
        measureEvent (base+0x428#64) sp]
     else []) ++
    (if n = 1 ∧ byte < 0x80 then [] else
      [measureEvent (base+0x434#64) sp, measureEvent (base+0x438#64) sp])

private theorem cmp_fields (s : Arm64.State) (r : BitVec 5) (rhs : CompareOperand) (target : Addr) :
    let t := (comparedState s r rhs).setPC target
    t.mem = s.mem ∧ t.status = s.status ∧
    (∀ i, t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧ CopyKeepsLoop s t := by
  have fields (flags : Arm64.PState) :
      ((s.setPState flags).setPC target).mem = s.mem ∧ ((s.setPState flags).setPC target).status = s.status ∧
      (∀ i, ((s.setPState flags).setPC target).readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
    cases s
    exact ⟨rfl, rfl, fun _ => rfl⟩
  obtain ⟨mem, live, regs⟩ := fields ((Arm64.AddWithCarry64 (s.readReg64 (.gpr r)) (~~~rhs.value s) true).2)
  exact ⟨mem, live, regs, (copy_loop_flags_kept s _).trans (copy_loop_pc_kept _ _)⟩

set_option maxRecDepth 16384 in
private theorem select_prefixed {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {n : Nat}
    (pc : s.pc = base + 0x434#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (length : s.readReg64 .x4 = BitVec.ofNat 64 n) (fits : n < 2^64) :
    let target := if n < 56 then base + 0x43c#64 else base + 0x448#64
    let next := (comparedState s 4 (.imm 56)).setPC target
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4#64) s.sp] next := by
  have actual := EncodeDispatch.longBytes.retire (ret := ret) pc mapped live code
  have measured : (s.readReg64 .x4).toNat = n := by
    rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have actualNat : (s.readReg64 (.gpr (4#5))).toNat = n := measured
  by_cases short : n < 56
  · have other : ¬56 ≤ n := by omega
    simpa [EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
      UnsignedTest.test, actualNat, pc, BitVec.add_assoc, short, other] using actual
  · have other : 56 ≤ n := by omega
    simpa [EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
      UnsignedTest.test, actualNat, pc, BitVec.add_assoc, short, other] using actual

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- The real singleton test reads the input octet only for one-byte rows.
The native branches select the literal, short-prefix or long-prefix route. -/
theorem encode_bytes_select {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {n : Nat}
    (byte : UInt8) (pc : s.pc = base + 0x418#64)
    (loaded : (program base).CodeLoaded s.mem) (running : s.status = .Running) (code : CodeProtected P base)
    (extent : s.readReg64 .x4 = BitVec.ofNat 64 n) (fits : n < 2^64)
    (firstByte : n = 1 → s.mem.read8 (s.readReg64 .x3) = byte.toBitVec)
    (read : n = 1 → s.mem.canRead (s.readReg64 .x3) 1 = true)
    (own : n = 1 → P (s.readReg64 .x3)) :
    let route := encodeByteRoute n byte
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 7 ∧
      after.pc = base + BitVec.ofNat 64 route.offset ∧ after.status = .Running ∧
      after.mem = s.mem ∧ after.readReg64 .x3 = s.readReg64 .x3 ∧
      after.readReg64 .x4 = s.readReg64 .x4 ∧ after.readReg64 .x11 = s.readReg64 .x11 ∧
      (route = .literal → (after.readReg64 .x5).truncate 8 = byte.toBitVec) ∧ CopyKeepsLoop s after ∧
      trace = encodeByteSelectionEvents base s.sp (s.readReg64 .x3) n byte := by
  have atByte := EncodeDispatch.single.retire (ret := ret) pc loaded running code
  have unitEq : (s.readReg64 (.gpr (4#5)) = 1#64) ↔ n = 1 := by
    rw [show s.readReg64 (.gpr (4#5)) = BitVec.ofNat 64 n from extent,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rfl
  have nonunit := not_congr unitEq
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4#64) s.sp]
      ((comparedState s 4 (.imm 1)).setPC (if n = 1 then base+0x420#64 else base+0x434#64)) := by
    simpa [EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
      UnsignedTest.test, Arm64.Reg.x4, nonunit, pc, BitVec.add_assoc, ite_not] using atByte
  by_cases unit : n = 1
  · rw [if_pos unit] at first
    let atLoad := (comparedState s 4 (.imm 1)).setPC (base+0x420#64)
    obtain ⟨m, active, regs, keeps⟩ := cmp_fields s 4 (.imm 1) (base+0x420#64)
    have atSource : atLoad.readReg64 .x3 = s.readReg64 .x3 := regs 3
    have load := encode_literal_load (s := atLoad) (ret := ret) rfl (m.symm ▸ loaded)
      (active.trans running) code (by rw [m,atSource]; exact read unit) (by rw [atSource]; exact own unit)
    have literal : atLoad.mem.read8 (atLoad.readReg64 .x3) = byte.toBitVec := by
      rw [m,atSource]
      exact firstByte unit
    change ProtectedPrefix _ _ _ _ _
      (atLoad.writeReg64 .x5 ((atLoad.mem.read8 (atLoad.readReg64 .x3)).zeroExtend 64)).advancePC at load
    rw [literal] at load
    let sampled := (atLoad.writeReg64 .x5 (byte.toBitVec.zeroExtend 64)).advancePC
    have source : sampled.readReg64 .x3 = s.readReg64 .x3 := by
      simpa [sampled, Arm64.Reg.x3, Arm64.Reg.x5] using regs 3
    have length : sampled.readReg64 .x4 = s.readReg64 .x4 := by
      simpa [sampled, Arm64.Reg.x4, Arm64.Reg.x5] using regs 4
    have cursor : sampled.readReg64 .x11 = s.readReg64 .x11 := by
      simpa [sampled, Arm64.Reg.x11, Arm64.Reg.x5] using regs 11
    have sample : sampled.readReg64 .x5 = byte.toBitVec.zeroExtend 64 := by simp [sampled, Arm64.Reg.x5]
    have sampleKeeps : CopyKeepsLoop s sampled :=
      (keeps.trans (copy_loop_write_kept _ 5 _ (by decide))).trans (copy_loop_advance_kept _)
    have samplePC : sampled.pc = base+0x424#64 := by simp [sampled, atLoad, Arm64.State.setPC, BitVec.add_assoc]
    have test := EncodeDispatch.literal.retire (s := sampled) (ret := ret) samplePC (m.symm ▸ loaded)
      (active.trans running) code
    have sampledNat : (sampled.readReg64 .x5).toNat = byte.toNat := by
      rw [sample]
      rfl
    have branch : ProtectedPrefix P base ret sampled
        [measureEvent sampled.pc sampled.sp, measureEvent (sampled.pc+4#64) sampled.sp]
        ((comparedState sampled 5 (.imm 128)).setPC
          (if byte < 0x80 then base+0x42c#64 else base+0x434#64)) := by
      by_cases low : byte < 0x80
      · have lowNat : byte.toNat < 128 := low
        have notHigh : ¬128 ≤ byte.toNat := by omega
        simpa [EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
          UnsignedTest.test, Arm64.Reg.x5, sampledNat, samplePC, BitVec.add_assoc, low, notHigh] using test
      · have notLow : ¬byte.toNat < 128 := low
        have high : 128 ≤ byte.toNat := by omega
        simpa [EncodeDispatch.test, EncodeDispatch.reg, EncodeDispatch.threshold, EncodeDispatch.displacement,
          UnsignedTest.test, Arm64.Reg.x5, sampledNat, samplePC, BitVec.add_assoc, low, high] using test
    by_cases low : byte < 0x80
    · rw [if_pos low] at branch
      let after := (comparedState sampled 5 (.imm 128)).setPC (base+0x42c#64)
      obtain ⟨am, al, ar, ak⟩ := cmp_fields sampled 5 (.imm 128) (base+0x42c#64)
      have sampledMem : sampled.mem = s.mem := m
      have sampledLive : sampled.status = s.status := active
      refine ⟨after, _, (first.append load).append branch, by simp, ?_, al.trans (sampledLive.trans running),
        am.trans sampledMem, (ar 3).trans source, (ar 4).trans length, (ar 11).trans cursor, ?_, sampleKeeps.trans ak, ?_⟩
      · simp [encodeByteRoute, unit, low, EncodeByteRoute.offset, after, Arm64.State.setPC]
      · intro _
        rw [show after.readReg64 .x5 = sampled.readReg64 .x5 from ar 5, sample]
        simp
      · simp only [encodeByteSelectionEvents, pc, atSource, samplePC, unit, low, and_self, if_true, List.append_nil, BitVec.add_assoc] <;> rfl
    · rw [if_neg low] at branch
      let ready := (comparedState sampled 5 (.imm 128)).setPC (base+0x434#64)
      obtain ⟨rm, rl, rr, rk⟩ := cmp_fields sampled 5 (.imm 128) (base+0x434#64)
      have readyMem : ready.mem = s.mem := rm.trans m
      have readyLive : ready.status = .Running := rl.trans (active.trans running)
      have pre := select_prefixed (s := ready) (ret := ret) rfl (readyMem.symm ▸ loaded) readyLive code
        ((rr 4).trans (length.trans extent)) fits
      have small : n < 56 := by omega
      rw [if_pos small] at pre
      let after := (comparedState ready 4 (.imm 56)).setPC (base+0x43c#64)
      obtain ⟨am, al, ar, ak⟩ := cmp_fields ready 4 (.imm 56) (base+0x43c#64)
      refine ⟨after, _, ((first.append load).append branch).append pre, by simp, ?_, al.trans readyLive,
        am.trans readyMem, (ar 3).trans ((rr 3).trans source), (ar 4).trans ((rr 4).trans length),
        (ar 11).trans ((rr 11).trans cursor), ?_, (sampleKeeps.trans rk).trans ak, ?_⟩
      · simp [encodeByteRoute, unit, low, small, EncodeByteRoute.offset, after, Arm64.State.setPC]
      · simp [encodeByteRoute, unit, low, small]
      · have atReady : ready.pc = base+0x434#64 := rfl
        have readySP : ready.sp = s.sp := rfl
        simp only [encodeByteSelectionEvents, pc, atSource, samplePC, atReady, readySP, unit, low,
          and_false, if_true, if_false, BitVec.add_assoc] <;> rfl
  · rw [if_neg unit] at first
    let ready := (comparedState s 4 (.imm 1)).setPC (base+0x434#64)
    obtain ⟨rm, rl, rr, rk⟩ := cmp_fields s 4 (.imm 1) (base+0x434#64)
    have pre := select_prefixed (s := ready) (ret := ret) rfl (rm.symm ▸ loaded) (rl.trans running) code
      ((rr 4).trans extent) fits
    let dest := if n < 56 then base+0x43c#64 else base+0x448#64
    let after := (comparedState ready 4 (.imm 56)).setPC dest
    obtain ⟨am, al, ar, ak⟩ := cmp_fields ready 4 (.imm 56) dest
    refine ⟨after, _, first.append pre, by simp, ?_, al.trans (rl.trans running),
      am.trans rm, (ar 3).trans (rr 3), (ar 4).trans (rr 4), (ar 11).trans (rr 11), ?_, rk.trans ak, ?_⟩
    · by_cases short : n < 56 <;> simp [after, dest, Arm64.State.setPC, encodeByteRoute, unit, short, EncodeByteRoute.offset]
    · by_cases short : n < 56 <;> simp [encodeByteRoute, unit, short]
    · have atReady : ready.pc = base+0x434#64 := rfl
      have readySP : ready.sp = s.sp := rfl
      simp only [encodeByteSelectionEvents, pc, atReady, readySP, unit, false_and, if_false,
        List.append_nil, BitVec.add_assoc] <;> rfl

end Rlp.ARM64
