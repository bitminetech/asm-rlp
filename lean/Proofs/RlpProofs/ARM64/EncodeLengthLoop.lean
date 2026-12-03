import RlpProofs.ARM64.EncodeLengthState
import Proofs.ARM64.ImportedMemory

namespace Rlp.ARM64
open Crypto.ARM64.Imported

def EncodeLengthSite.digitEvents (site : EncodeLengthSite) (base sp cursor value : Addr) :
    Nat → List Rlp.Baseline.Event
  | 0 => []
  | remaining+1 =>
    let pc := base + BitVec.ofNat 64 site.head
    [measureEvent pc sp,
      { measureEvent (pc+4#64) sp with timingInputs := [value, BitVec.ofNat 64 (8*remaining)] },
      encodeByteEvent (pc+8#64) sp cursor, measureEvent (pc+12#64) sp] ++
        site.digitEvents base sp (cursor+1#64) value remaining

private theorem digit_lane_inj (addr : Addr) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (same : addr + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 j) : i = j := by
  have equality := congrArg BitVec.toNat ((BitVec.add_right_inj addr).mp same)
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using equality

/-- The real long-length loop writes the bounded big-endian vector exactly
and leaves every byte beyond the digit block untouched. -/
theorem EncodeLengthSite.emit_digits (site : EncodeLengthSite)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {width : Nat}
    (positive : 0 < width) (fits : width ≤ 8)
    (bits : s.readReg64 (.gpr site.counter) = BitVec.ofNat 64 (8*width))
    (pc : s.pc = base + BitVec.ofNat 64 site.head)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base)
    (writable : ∀ i, i < width → s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true)
    (owned : ∀ i, i < width → P (s.readReg64 .x11 + BitVec.ofNat 64 i)) :
    let value := s.readReg64 (.gpr site.value)
    let cursor := s.readReg64 .x11
    ∃ final trace, ProtectedPrefix P base ret s trace final ∧ trace.length = 4*width ∧
      final.pc = base + BitVec.ofNat 64 (site.head + 16) ∧ final.status = .Running ∧
      (program base).CodeLoaded final.mem ∧
      final.readReg64 .x11 = cursor + BitVec.ofNat 64 width ∧
      final.readReg64 (.gpr site.value) = value ∧ final.sp = s.sp ∧
      final.vregs = s.vregs ∧ nonvolatile final = nonvolatile s ∧
      (∀ i : Fin width, final.mem.read8 (cursor + BitVec.ofNat 64 i.val) =
        (EthLib.Base.ByteOrder.toBE width value.toNat)[i.val].toBitVec) ∧
      (∀ addr, (∀ lane < width, addr ≠ cursor + BitVec.ofNat 64 lane) →
        final.mem.read8 addr = s.mem.read8 addr) ∧
      final.readReg64 .x3 = s.readReg64 .x3 ∧ final.readReg64 .x4 = s.readReg64 .x4 ∧
      (∀ a n, final.mem.canWrite a n = s.mem.canWrite a n) ∧
      (∀ a n, s.mem.canRead a n = true → final.mem.canRead a n = true) ∧
      CopyKeepsLoop s final ∧ trace = site.digitEvents base s.sp cursor value width := by
  induction width generalizing s with
  | zero => omega
  | succ n ih =>
    let cursor := s.readReg64 .x11
    let value := s.readReg64 (.gpr site.value)
    let after := site.resumedState s (n+1) base
    have w0 : s.mem.canWrite cursor 1 = true := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using writable 0 positive
    have own0 : P cursor := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using owned 0 positive
    obtain ⟨step, mappedAfter, stored⟩ := site.iteration bits positive fits pc mapped live code w0 own0
    obtain ⟨cursorAfter, count, valueAfter, pcAfter, active, stack, simd, regs, leavesSource, leavesCount, memory⟩ :=
      site.state_facts s (n+1) base
    change after.mem.read8 cursor = _ at stored
    have cap : n < 8 := by omega
    have activeAfter : after.status = .Running := active.trans live
    have writableAfter (a : Addr) (bytes : Nat) : after.mem.canWrite a bytes = s.mem.canWrite a bytes := by
      rw [memory]
      exact canWrite_writeSized s.mem .B8 cursor (value >>> (8*(n+1-1))) a bytes
    have readableAfter (a : Addr) (count : Nat) (read : s.mem.canRead a count = true) :
        after.mem.canRead a count = true := by
      rw [memory]
      exact canRead_write8 _ _ _ _ _ read
    have exactDigit :
        after.mem.read8 cursor = (EthLib.Base.ByteOrder.toBE (n+1) value.toNat)[0].toBitVec := by
      rw [stored]
      exact encode_length_iteration_be value (width := n+1) (index := 0) (by omega)
    let shifted := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 (8*n))).advancePC
    let computed := (shifted.writeReg64 (.gpr site.digit) (value >>> (8*n))).advancePC
    let stored := ((computed.setMem (s.mem.write8 cursor ((value >>> (8*n)).truncate 8))).writeReg64 .x11
      (cursor+1#64)).advancePC
    have storePC : shifted.pc+4#64 = s.pc+8#64 := by
      change s.pc+4#64+4#64 = s.pc+8#64
      rw [BitVec.add_assoc]
      rfl
    have branchPC : stored.pc = s.pc+12#64 := by
      change s.pc+4#64+4#64+4#64 = s.pc+12#64
      simp only [BitVec.add_assoc] <;> rfl
    have turn :
        [measureEvent s.pc s.sp,
          observation (.dataProc2 .W64 .LSRV (.gpr site.digit) (.gpr site.value) (.gpr site.counter))
            shifted,
          encodeByteEvent (shifted.pc+4#64) s.sp cursor, measureEvent stored.pc s.sp] =
        [measureEvent (base+BitVec.ofNat 64 site.head) s.sp,
          { measureEvent (base+BitVec.ofNat 64 site.head+4#64) s.sp with
            timingInputs := [value, BitVec.ofNat 64 (8*n)] },
          encodeByteEvent (base+BitVec.ofNat 64 site.head+8#64) s.sp cursor,
          measureEvent (base+BitVec.ofNat 64 site.head+12#64) s.sp] := by
      rw [storePC, branchPC]
      cases site <;>
        simp [shifted, pc, observation, timingInputs, Arm64.State.readReg, EncodeLengthSite.counter,
          EncodeLengthSite.value, EncodeLengthSite.digit, value, dataAccesses, measureEvent, BitVec.add_assoc] <;> rfl
    by_cases done : n = 0
    · subst n
      refine ⟨after, _, step, rfl, pcAfter, activeAfter, mappedAfter, cursorAfter, valueAfter, stack,
        simd, regs, ?_, ?_, leavesSource, leavesCount, writableAfter, readableAfter, site.keeps_loop s _ _, ?_⟩
      · intro i
        have equal : i.val = 0 := by have := i.isLt; omega
        have unique : i = ⟨0, by decide⟩ := Fin.ext equal
        subst i
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using exactDigit
      · intro a outside
        rw [memory, read8_write8, if_neg]
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by decide)
      · simpa only [EncodeLengthSite.digitEvents, List.append_nil, Nat.add_sub_cancel] using turn
    · have nextPC : after.pc = base + BitVec.ofNat 64 site.head := by
        rw [pcAfter, if_neg (by omega)]
      have nextCount : after.readReg64 (.gpr site.counter) = BitVec.ofNat 64 (8*n) := by
        simpa only [Nat.add_sub_cancel] using count
      have address (i : Nat) : after.readReg64 .x11 + BitVec.ofNat 64 i =
          cursor + BitVec.ofNat 64 (i+1) := by
        rw [cursorAfter, BitVec.add_assoc, BitVec.ofNat_add]
        change cursor + (1#64 + BitVec.ofNat 64 i) = cursor + (BitVec.ofNat 64 i + 1#64)
        rw [BitVec.add_comm (1#64)]
      have nextWrite (i : Nat) (hi : i < n) :
          after.mem.canWrite (after.readReg64 .x11 + BitVec.ofNat 64 i) 1 = true := by
        rw [address i, memory]
        exact (canWrite_writeSized s.mem .B8 cursor
          (value >>> (8*(n+1-1))) _ 1).trans (writable (i+1) (by omega))
      have nextOwn (i : Nat) (hi : i < n) :
          P (after.readReg64 .x11 + BitVec.ofNat 64 i) := address i ▸ owned (i+1) (by omega)
      obtain ⟨final, trace, more, len, atEnd, running, codeLoaded, progressed, sameValue,
        sameSP, sameSIMD, sameGPR, digits, unchanged, sameSource, sameCount, finalWrite, finalRead, keptLoop, tailEvents⟩ :=
        ih (s := after) (by omega) (by omega) nextCount nextPC mappedAfter activeAfter nextWrite nextOwn
      refine ⟨final, _, step.append more, by simp [len]; omega, atEnd, running, codeLoaded,
        ?_, sameValue.trans valueAfter, sameSP.trans stack, sameSIMD.trans simd, sameGPR.trans regs, ?_, ?_,
        sameSource.trans leavesSource, sameCount.trans leavesCount,
        (fun a n => (finalWrite a n).trans (writableAfter a n)),
        (fun a n read => finalRead a n (readableAfter a n read)),
        (site.keeps_loop s _ _).trans keptLoop, ?_⟩
      · exact progressed.trans (by simpa [BitVec.add_assoc, Nat.add_comm n] using address n)
      · intro i
        have inside := i.isLt
        by_cases first : i.val = 0
        · have unique : i = ⟨0, by omega⟩ := Fin.ext first
          subst i
          change final.mem.read8 (cursor + BitVec.ofNat 64 0) = _
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
          exact (unchanged cursor (by
            intro lane hi same
            rw [address] at same
            have eq := digit_lane_inj cursor (i := 0) (j := lane+1) (by decide) (by omega)
              (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same)
            omega)).trans exactDigit
        · let k := i.val - 1
          have below : k < n := by dsimp [k]; omega
          have addrEq : k + 1 = i.val := by dsimp [k]; omega
          have actual := digits ⟨k, below⟩
          change final.mem.read8 (after.readReg64 .x11 + BitVec.ofNat 64 k) =
            (EthLib.Base.ByteOrder.toBE n (after.readReg64 (.gpr site.value)).toNat)[k].toBitVec at actual
          rw [address, addrEq, valueAfter] at actual
          rw [actual]
          congr 1
          rw [EthLib.Base.ByteOrder.getElem_toBE below, EthLib.Base.ByteOrder.getElem_toBE inside]
          have exp : n - 1 - k = n+1-1-i.val := by omega
          rw [exp]
      · intro addr outside
        exact (unchanged addr (fun k h => by rw [address]; exact outside (k+1) (by omega))).trans
          (by
            rw [memory, read8_write8, if_neg]
            simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 positive)
      · rw [tailEvents, stack, cursorAfter, valueAfter]
        simp only [EncodeLengthSite.digitEvents]
        apply congrArg (· ++ site.digitEvents base s.sp (cursor+1#64) value n)
        simpa only [Nat.add_sub_cancel] using turn

end Rlp.ARM64
