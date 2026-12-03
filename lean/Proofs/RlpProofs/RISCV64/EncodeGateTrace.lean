import RlpProofs.RISCV64.EncodeAdmissionFrame
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

def encoderAdmissionEvents (scratch output : Addr) (root capacity : Nat) : List MeasureEventSite :=
  bareSites [0x18] ++ ([readSite 0x1c (scratch + 8#64)] ++ bareSites [0x20,0x22,0x26]) ++
  if wordLimit ≤ root + 24 then bareSites [0x144] else
    [readSite 0x2a output] ++ bareSites [0x2e] ++
    if capacity < 24 then bareSites [0x140,0x142] else
      bareSites [0x32,0x36] ++
      if capacity < 24 + root then bareSites [0x140,0x142] else []

private theorem root_block (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x1c#64) :
    blockObservations (positionRows s encodeRootCheck) =
      ([readSite 0x1c (s.reg 19#5 + 8#64)] ++ bareSites [0x20,0x22,0x26]).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,positionRows,encodeRootCheck,observation,stripEvent,readSite,bareSites,MeasureEventSite.atBase,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,pc,BitVec.add_assoc]

private theorem capacity_block (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x2a#64) :
    blockObservations (positionRows s encodeReadCapacity) =
      ([readSite 0x2a (s.reg 20#5)] ++ bareSites [0x2e]).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,positionRows,encodeReadCapacity,observation,stripEvent,readSite,bareSites,MeasureEventSite.atBase,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,pc,BitVec.add_assoc]

private theorem payload_block (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x32#64) :
    blockObservations (positionRows s encodeCheckPayloadCapacity) =
      (bareSites [0x32,0x36]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,positionRows,encodeCheckPayloadCapacity,observation,stripEvent,bareSites,
    MeasureEventSite.atBase,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,pc,BitVec.add_assoc]

private theorem capacity_refusal_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x140#64) :
    blockObservations [(s,encodeShortStatus),(encodeShortStatus.step s,encodeShortJoin)] =
      (bareSites [0x140,0x142]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,encodeShortStatus,encodeShortJoin,observation,stripEvent,bareSites,
    MeasureEventSite.atBase,Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,pc,BitVec.add_assoc]

theorem encode_gate_forward_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x18#64) :
    blockObservations [(s,encodeNestedGuard)] =
      (bareSites [0x18]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,encodeNestedGuard,observation,stripEvent,bareSites,MeasureEventSite.atBase,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

private theorem wraps_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x144#64) :
    blockObservations [(s,encodeOverflowStatus)] =
      (bareSites [0x144]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,encodeOverflowStatus,observation,stripEvent,bareSites,MeasureEventSite.atBase,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,pc]

theorem encode_gate_trace (s : CPU) {base : Addr} {root capacity : Nat}
    (pc : s.pc = Routine.encode.address base + 0x18#64) (ok : s.reg 10#5 = 0#64)
    (rootWord : WordAt s.mem.read8 (s.reg 19#5) 8 root)
    (capWord : WordAt s.mem.read8 (s.reg 20#5) 0 capacity) :
    blockObservations (encodeAdmissionTrace s root capacity) =
      (encoderAdmissionEvents (s.reg 19#5) (s.reg 20#5) root capacity).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  let start := encodeNestedGuard.step s
  have effects := encode_nested_guard_effect s
  have onRoot : start.pc = Routine.encode.address base + 0x1c#64 := by
    change (encodeNestedGuard.step s).pc = _
    rw [effects.1,if_pos ok,pc,BitVec.add_assoc] <;> rfl
  have regGuard (r : Reg) : start.reg r = s.reg r := by
    change (encodeNestedGuard.step s).reg r = _
    simp only [CPU.reg,effects.2.1]
  have readyWord : WordAt start.mem.read8 (start.reg 19#5) 8 root := by
    have unchanged : start.mem = s.mem := effects.2.2
    rwa [unchanged,regGuard]
  let tested := applySites start encodeRootCheck
  obtain ⟨decideRoot,rootReg,offset,testMem⟩ := encode_root_check_effect start readyWord
  have observedRoot := root_block start onRoot
  rw [regGuard] at observedRoot
  have observedGuard := encode_gate_forward_trace s pc
  by_cases wrap : wordLimit ≤ root + 24
  · have refuses : tested.pc = Routine.encode.address base + 0x144#64 := by
      rw [decideRoot,if_pos wrap,onRoot,BitVec.add_assoc] <;> rfl
    have observedFailure := wraps_trace tested refuses
    simp only [encodeAdmissionTrace,encoderAdmissionEvents,if_pos wrap,blockObservations,List.map_append]
      at observedRoot observedGuard observedFailure ⊢
    rw [observedGuard,observedRoot,observedFailure]
  have onCap : tested.pc = Routine.encode.address base + 0x2a#64 := by
    rw [decideRoot,if_neg wrap,onRoot,BitVec.add_assoc] <;> rfl
  have outReg : tested.reg 20#5 = s.reg 20#5 := by
    refine (encode_frame_rows _ _ _ ?_).trans (regGuard _)
    have checked : encodeRootCheck.all (fun row =>
      decide ((20#5 : Reg) ∉ encodeWrites row.2)) = true := by decide
    exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)
  have readySize : WordAt tested.mem.read8 (tested.reg 20#5) 0 capacity := by
    have noWrite : tested.mem = s.mem := testMem.trans effects.2.2
    rwa [noWrite,outReg]
  let checked := applySites tested encodeReadCapacity
  obtain ⟨decideCap,capacityReg,_⟩ := encode_capacity_read_effect tested readySize offset
  have observedCap := capacity_block tested onCap
  rw [outReg] at observedCap
  by_cases tiny : capacity < 24
  · have refuses : checked.pc = Routine.encode.address base + 0x140#64 := by
      rw [decideCap,if_pos tiny,onCap,BitVec.add_assoc] <;> rfl
    have observedFailure := capacity_refusal_trace checked refuses
    simp only [encodeAdmissionTrace,encoderAdmissionEvents,if_neg wrap,if_pos tiny,blockObservations,List.map_append]
      at observedRoot observedGuard observedCap observedFailure ⊢
    rw [observedGuard,observedRoot,observedCap,observedFailure]
    simp only [List.append_assoc]
  have testPayload : checked.pc = Routine.encode.address base + 0x32#64 := by
    rw [decideCap,if_neg tiny,onCap,BitVec.add_assoc] <;> rfl
  have stable (r : Reg) (elsewhere : r ≠ 6#5) : checked.reg r = tested.reg r := by
    apply encode_frame_rows
    have check : encodeReadCapacity.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j = 6#5))) = true := by decide
    intro row member wrote
    exact elsewhere (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row member) r wrote))
  obtain ⟨selected,_⟩ := encode_payload_capacity_effect checked capWord.1 rootWord.1
    (by omega) capacityReg ((stable _ (by decide)).trans rootReg) ((stable _ (by decide)).trans offset)
  let done := applySites checked encodeCheckPayloadCapacity
  have observedPayload := payload_block checked testPayload
  by_cases short : capacity < 24 + root
  · have refused : done.pc = Routine.encode.address base + 0x140#64 := by
      rw [selected,if_pos short,testPayload,BitVec.add_assoc] <;> rfl
    have observedFailure := capacity_refusal_trace done refused
    simp only [encodeAdmissionTrace,encoderAdmissionEvents,if_neg wrap,if_neg tiny,if_pos short,
      if_pos (show capacity < root + 24 by omega),blockObservations,List.map_append]
      at observedRoot observedGuard observedCap observedPayload observedFailure ⊢
    rw [observedGuard,observedRoot,observedCap,observedPayload,observedFailure]
    simp only [List.append_assoc]
  · simp only [encodeAdmissionTrace,encoderAdmissionEvents,if_neg wrap,if_neg tiny,if_neg short,
      if_neg (show ¬capacity < root + 24 by omega),blockObservations,List.map_append,List.append_nil]
      at observedRoot observedGuard observedCap observedPayload ⊢
    rw [observedGuard,observedRoot,observedCap,observedPayload]
    simp only [List.append_assoc]

#print axioms encode_gate_trace
#print axioms encode_gate_forward_trace

end Rlp.RISCV64
