import RlpProofs.RISCV64.EncodeFrameOperands
import RlpProofs.RISCV64.MeasurePrelude

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

def beforeEncodeReturn (s : CPU) : CPU := applySites s encodeFrameExitPrefix

theorem encode_return_site : Routine.encode.opAt 0x152 = some measureRet := by decide +kernel

theorem encode_restore_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x146#64) :
    ControlPath .encode base s (positionRows s encodeFrameExitPrefix) (beforeEncodeReturn s) ∧
      (beforeEncodeReturn s).pc = Routine.encode.address base + 0x152#64 ∧
      measureRet.step (beforeEncodeReturn s) = applySites s encodeFrameExit := by
  refine ⟨?_, ?_, rfl⟩
  · apply linked_halfword_prefix .encode encodeFrameExitPrefix s (offset := 0x146) pc
    · intro row seen
      exact encode_frame_sites row (List.mem_append_right _ (List.mem_of_mem_take seen))
    · intro row seen state
      change row ∈ encodeFrameExit.take 5 at seen
      simp only [encodeFrameExit, List.take_succ_cons, List.take_zero,
        List.mem_cons, List.not_mem_nil, or_false] at seen
      rcases seen with rfl | rfl | rfl | rfl | rfl <;> rfl
    · intro j bound
      change j < 6 at bound
      interval_cases j <;> rfl
  · simp only [beforeEncodeReturn, encodeFrameExitPrefix, encodeFrameExit, applySites,
      List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

#print axioms encode_restore_control

end Rlp.RISCV64
