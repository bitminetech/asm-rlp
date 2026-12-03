import RlpProofs.RISCV64.EncodeBodySites
import RlpProofs.RISCV64.EncodeDispatch
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 18000
set_option maxHeartbeats 950000

def encoderGuardTraceSites : List MeasureEventSite := bareSites [0x58]

def encoderSelectTraceSites (record : Addr) : List MeasureEventSite :=
  bareSites [0x5c, 0x60] ++ [readSite 0x62 record] ++ bareSites [0x66, 0x68]

def encoderAdvanceTraceSites : List MeasureEventSite := bareSites [0x138, 0x13a]

def encoderFinishTraceSites : List MeasureEventSite := bareSites [0x13c, 0x13e]

def encoderTerminalTraceSites : List MeasureEventSite :=
  encoderGuardTraceSites ++ encoderFinishTraceSites

theorem encode_guard_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x58#64) :
    blockObservations [(s, encodeRecordGuard)] =
      encoderGuardTraceSites.map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations, encoderGuardTraceSites, encodeRecordGuard, stripEvent, observation,
    MeasureEventSite.atBase, bareSites, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, pc]

theorem encode_select_trace (s : CPU) {base items : Addr} {i : Nat}
    (pc : s.pc = Routine.encode.address base + 0x5c#64)
    (table : s.reg 9#5 = items) (cursor : s.reg 12#5 = BitVec.ofNat 64 i) :
    let recordAddr : Addr := items + BitVec.ofNat 64 (32 * i)
    blockObservations (positionRows s encodeRecordSelect) =
      (encoderSelectTraceSites recordAddr).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  have offset : (BitVec.ofNat 64 i <<< 5) + items = items + BitVec.ofNat 64 (32 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + items = _
    rw [BitVec.add_comm _ items, ← BitVec.ofNat_mul, Nat.mul_comm i]
  have tableReg : s.regs[9] = items := table
  have cursorReg : s.regs[12] = BitVec.ofNat 64 i := cursor
  simp [blockObservations, encoderSelectTraceSites, encodeRecordSelect, positionRows, stripEvent,
    observation, MeasureEventSite.atBase, bareSites, readSite, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes,
    CPU.put, CPU.advance, CPU.reg, pc, tableReg, cursorReg, offset, BitVec.add_assoc]

theorem encode_advance_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x138#64) :
    blockObservations (positionRows s encodeRecordAdvance) =
      encoderAdvanceTraceSites.map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations, encoderAdvanceTraceSites, encodeRecordAdvance, positionRows, stripEvent,
    observation, MeasureEventSite.atBase, bareSites, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, pc, BitVec.add_assoc]

theorem encode_finish_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x13c#64) :
    blockObservations (positionRows s encodeRecordFinish) =
      encoderFinishTraceSites.map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations, encoderFinishTraceSites, encodeRecordFinish, positionRows, stripEvent,
    observation, MeasureEventSite.atBase, bareSites, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, pc, BitVec.add_assoc]

theorem encode_terminal_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x58#64)
    (last : s.reg 12#5 = s.reg 11#5) :
    blockObservations ([(s, encodeRecordGuard)] ++ positionRows (encodeRecordGuard.step s) encodeRecordFinish) =
      encoderTerminalTraceSites.map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  have finished := (encode_record_guard_terminal s pc last).2.1
  have split (first tail : List (CPU × Op)) :
      blockObservations (first ++ tail) = blockObservations first ++ blockObservations tail :=
    List.map_append
  rw [split, encode_guard_trace s pc, encode_finish_trace _ finished]
  simp only [encoderTerminalTraceSites, List.map_append]

def encoderDispatchTraceSites (recordAddr : Addr) : List MeasureEventSite :=
  encoderGuardTraceSites ++ encoderSelectTraceSites recordAddr

theorem encode_dispatch_trace (s : CPU) {base items : Addr} {i : Nat}
    (pc : s.pc = Routine.encode.address base + 0x58#64)
    (inside : (s.reg 12#5).ult (s.reg 11#5) = true)
    (table : s.reg 9#5 = items) (cursor : s.reg 12#5 = BitVec.ofNat 64 i) :
    let recordAddr : Addr := items + BitVec.ofNat 64 (32 * i)
    blockObservations ([(s, encodeRecordGuard)] ++ positionRows (encodeRecordGuard.step s) encodeRecordSelect) =
      (encoderDispatchTraceSites recordAddr).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  have next : encodeRecordGuard.step s = s.advance 4 := by
    simp [encodeRecordGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, inside]
  have nextPC : (s.advance 4).pc = Routine.encode.address base + 0x5c#64 := by
    rw [Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc]
    rfl
  have split (first tail : List (CPU × Op)) :
      blockObservations (first ++ tail) = blockObservations first ++ blockObservations tail := List.map_append
  rw [split, next, encode_guard_trace s pc, encode_select_trace _ nextPC table cursor]
  simp only [encoderDispatchTraceSites, List.map_append]

theorem encoder_terminal_no_reads : encoderTerminalTraceSites.flatMap MeasureEventSite.reads = [] := rfl

theorem encoder_advance_no_reads : encoderAdvanceTraceSites.flatMap MeasureEventSite.reads = [] := rfl

theorem encoder_dispatch_reads (recordAddr : Addr) :
    (encoderDispatchTraceSites recordAddr).flatMap MeasureEventSite.reads = addressSpan recordAddr 8 := by
  simp [encoderDispatchTraceSites, encoderGuardTraceSites, encoderSelectTraceSites, bareSites, readSite]

#print axioms encode_select_trace
#print axioms encode_dispatch_trace
#print axioms encode_advance_trace
#print axioms encode_terminal_trace

end Rlp.RISCV64
