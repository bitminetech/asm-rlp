import RlpProofs.RISCV64.EncodeShortPrefix
import RlpProofs.RISCV64.EncodeDigitTrace
import RlpProofs.RISCV64.EncodeSingleton

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

def EncodeShortPrefix.traceSites (mode : EncodeShortPrefix) (dest : Addr) : List MeasureEventSite :=
  let start := mode.offset
  bareSites [start] ++ [⟨start+4,[],addressSpan dest 1⟩] ++ bareSites [start+8,start+10]

theorem EncodeShortPrefix.trace (mode : EncodeShortPrefix) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 mode.offset) :
    blockObservations (positionRows s mode.sites) =
      (mode.traceSites (s.reg 10#5)).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  cases mode <;> simp [blockObservations,EncodeShortPrefix.traceSites,EncodeShortPrefix.sites,
    EncodeShortPrefix.offset,EncodeShortPrefix.tag,EncodeShortPrefix.join,positionRows,stripEvent,
    observation,MeasureEventSite.atBase,bareSites,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    pc,BitVec.add_assoc]

def EncodeDigitStream.markerTraceSites (stream : EncodeDigitStream) (dest : Addr) : List MeasureEventSite :=
  let start := stream.offset - 14
  bareSites [start] ++ [⟨start+4,[],addressSpan dest 1⟩] ++ bareSites [start+8,start+10]

theorem EncodeDigitStream.marker_trace (stream : EncodeDigitStream) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 (stream.offset-14)) :
    blockObservations (positionRows s stream.markerSites) =
      (stream.markerTraceSites (s.reg 10#5)).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  cases stream <;> simp [blockObservations,EncodeDigitStream.markerTraceSites,EncodeDigitStream.markerSites,
    EncodeDigitStream.offset,EncodeDigitStream.marker,EncodeDigitStream.shiftRegister,positionRows,
    stripEvent,observation,MeasureEventSite.atBase,bareSites,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    pc,BitVec.add_assoc]

def encoderSingletonCheckSites (src : Addr) : List MeasureEventSite :=
  [readSite 0x76 src 1] ++ bareSites [0x7a,0x7e]

theorem encode_singleton_check_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x76#64) :
    blockObservations (positionRows s encodeSingletonCheck) =
      (encoderSingletonCheckSites (s.reg 15#5)).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,encoderSingletonCheckSites,encodeSingletonCheck,positionRows,stripEvent,
    observation,MeasureEventSite.atBase,bareSites,readSite,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    pc,BitVec.add_assoc]

def encoderSingletonEmitSites (dst : Addr) : List MeasureEventSite :=
  [⟨0x82,[],addressSpan dst 1⟩] ++ bareSites [0x86,0x88]

theorem encode_singleton_emit_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x82#64) :
    blockObservations (positionRows s encodeSingletonEmit) =
      (encoderSingletonEmitSites (s.reg 10#5)).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,encoderSingletonEmitSites,encodeSingletonEmit,positionRows,stripEvent,
    observation,MeasureEventSite.atBase,bareSites,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.RISCV64.Width.bytes,
    pc,BitVec.add_assoc]

#print axioms EncodeShortPrefix.trace
#print axioms EncodeDigitStream.marker_trace
#print axioms encode_singleton_check_trace
#print axioms encode_singleton_emit_trace

end Rlp.RISCV64
