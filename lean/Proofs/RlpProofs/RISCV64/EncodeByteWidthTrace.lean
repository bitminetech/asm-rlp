import RlpProofs.RISCV64.EncodeByteWidth
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open EthLib.Base.ByteOrder (byteLength byteLength_pos)

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

def encodeByteWidthTraceSites (count : Nat) : List MeasureEventSite :=
  (List.replicate count (bareSites [0xa2,0xa6,0xa8])).flatten

private theorem width_unit_trace (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xa2#64) :
    blockObservations (positionRows s encodeWidthUnit) =
      (bareSites [0xa2,0xa6,0xa8]).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  simp [blockObservations,positionRows,encodeWidthUnit,stripEvent,observation,MeasureEventSite.atBase,bareSites,
    Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,pc,BitVec.add_assoc]

theorem encode_byte_width_trace (s : CPU) {base : Addr} {value : Nat}
    (pc : s.pc = Routine.encode.address base + 0xa2#64)
    (word : s.reg 5#5 = BitVec.ofNat 64 value) (fits : value < 2^64)
    (nonzero : value ≠ 0) :
    blockObservations (encodeWidthSteps (byteLength value) s) =
      (encodeByteWidthTraceSites (byteLength value)).map
        (MeasureEventSite.atBase (Routine.encode.address base)) := by
  generalize eq : byteLength value = count
  induction count generalizing value s with
  | zero => exact False.elim (by have := byteLength_pos nonzero; omega)
  | succ n ih =>
    let next := applySites s encodeWidthUnit
    obtain ⟨nextPC, quotient,_,_⟩ := encode_width_unit_effect s word fits
    have widthQ : byteLength (value/256) = n := by
      have step := byte_length_after_division value nonzero
      omega
    have head := width_unit_trace s pc
    have rest : blockObservations (encodeWidthSteps n next) =
        (encodeByteWidthTraceSites n).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
      by_cases done : value/256 = 0
      · have zero : n = 0 := by rw [done] at widthQ; exact widthQ.symm
        rw [zero]
        rfl
      · have continued : next.pc = Routine.encode.address base + 0xa2#64 := by
          change (applySites s encodeWidthUnit).pc = _
          rw [nextPC,if_neg done,BitVec.add_zero,pc]
        exact ih next continued quotient (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) fits) done widthQ
    change blockObservations (positionRows s encodeWidthUnit ++ encodeWidthSteps n next) = _
    simp only [encodeByteWidthTraceSites,List.replicate_succ,List.flatten_cons, List.map_append]
    simpa only [blockObservations, List.map_append, head, rest] using congrArg₂ List.append head rest

#print axioms encode_byte_width_trace

end Rlp.RISCV64
