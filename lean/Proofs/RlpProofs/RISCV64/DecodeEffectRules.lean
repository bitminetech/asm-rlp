import RlpProofs.RISCV64.DecodeSummary

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Instruction)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

def decodePC (s : CPU) (pc : Addr) : CPU := {s with pc := pc}

theorem decode_branch_step (kind : Crypto.RISCV64.Branch) (x y : Crypto.RISCV64.Reg)
    (d : Addr) (n : Nat) (s : CPU) :
    (Instruction.mk (.branch kind x y d) n).step s =
      decodePC s (if kind.taken (s.reg x) (s.reg y) then s.pc+d else s.pc+BitVec.ofNat 64 n) := by
  cases h : kind.taken (s.reg x) (s.reg y) <;> simp [Instruction.step,h,CPU.advance,decodePC]

theorem decode_jump_step (d : Addr) (n : Nat) (s : CPU) :
    (Instruction.mk (.jump d) n).step s = decodePC s (s.pc+d) := rfl

theorem decodePC_reg (s : CPU) (pc : Addr) (r : Crypto.RISCV64.Reg) :
    (decodePC s pc).reg r = s.reg r := rfl

theorem decodePC_pc (s : CPU) (pc : Addr) : (decodePC s pc).pc = pc := rfl
theorem decodePC_mem (s : CPU) (pc : Addr) : (decodePC s pc).mem = s.mem := rfl
theorem decode_zero_reg (s : CPU) : s.reg 0#5 = 0#64 := rfl

macro "check_decode_field" : tactic =>
  `(tactic|
    (try intro r
     all_goals simp only [DecodePart.rows, DecodePart.instructions, DecodePart.offset, DecodeBlock.sites,
       applySites, positionRows, blockObservations, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil,
       DecodeBlock.liftOp, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
       Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.width, decode_branch_step, decode_jump_step]
     all_goals simp [DecodePart.summary,decodeRegister,Instruction.step,Crypto.RISCV64.Width.load,
       Crypto.RISCV64.Width.store,BitVec.add_assoc,stripEvent,MeasureEventSite.atBase,observation,
       Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
       Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Instruction.observations,
       readSite,writeSite,decodePC_reg,decodePC_pc,decodePC_mem,decode_zero_reg,Crypto.RISCV64.Width.bytes]
     all_goals first
       | (by_cases zero : r = 0#5 <;> simp_all [decode_zero_reg])
       | rfl))

macro "check_decode_block" : tactic =>
  `(tactic| (constructor <;> check_decode_field))

end Rlp.RISCV64
