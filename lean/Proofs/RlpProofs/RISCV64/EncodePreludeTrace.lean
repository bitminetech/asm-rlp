import RlpProofs.RISCV64.EncodeLongLead
import RlpProofs.RISCV64.EncodeWidthPrepare
import RlpProofs.RISCV64.EncodeLeafLoad
import RlpProofs.RISCV64.EncodeLeafChoice
import RlpProofs.RISCV64.EncodeListLoad
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 1250000

macro "encoder_trace_simp" : tactic =>
  `(tactic| simp [blockObservations,positionRows,stripEvent,observation,MeasureEventSite.atBase,bareSites,
    readSite,encodeByteWidthEnter,encodeListWidthEnter,encodeLeafHeaderChoice,encodeLeafLoad,encodeListLoad,
    Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.bytes,BitVec.add_assoc, *])

theorem encode_byte_width_enter_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x9e#64) :
    blockObservations (positionRows s encodeByteWidthEnter) =
      (bareSites [0x9e,0xa0]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  encoder_trace_simp

theorem encode_list_width_enter_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xfc#64) :
    blockObservations (positionRows s encodeListWidthEnter) =
      (bareSites [0xfc]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  encoder_trace_simp

theorem encode_leaf_header_choice_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x8a#64) :
    blockObservations (positionRows s encodeLeafHeaderChoice) =
      (bareSites [0x8a,0x8e]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  encoder_trace_simp

def encodeLeafLoadTraceSites (record : Addr) : List MeasureEventSite :=
  [readSite 0x6c (record + 16#64) 8,readSite 0x6e (record + 8#64) 8] ++ bareSites [0x70,0x72]

theorem encode_leaf_load_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x6c#64) :
    blockObservations (positionRows s encodeLeafLoad) =
      (encodeLeafLoadTraceSites (s.reg 13#5)).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  unfold encodeLeafLoadTraceSites
  encoder_trace_simp
  all_goals simp [CPU.reg]

def encodeListLoadTraceSites (length : Addr) : List MeasureEventSite :=
  bareSites [0xde,0xe2] ++ [readSite 0xe4 length 8] ++ bareSites [0xe8,0xec]

theorem encode_list_load_trace (s : CPU) {base : Addr} {i : Nat}
    (pc : s.pc = Routine.encode.address base + 0xde#64)
    (index : s.reg 12#5 = BitVec.ofNat 64 i) :
    blockObservations (positionRows s encodeListLoad) =
      (encodeListLoadTraceSites (s.reg 19#5 + BitVec.ofNat 64 (8 * i))).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  unfold encodeListLoadTraceSites
  encoder_trace_simp
  have times : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change BitVec.ofNat 64 i * BitVec.ofNat 64 8 = _
    rw [← BitVec.ofNat_mul, Nat.mul_comm i]
  simp [CPU.reg,times,Nat.mul_comm,BitVec.add_comm]

#print axioms encode_leaf_load_trace
#print axioms encode_list_load_trace

end Rlp.RISCV64
