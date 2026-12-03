import RlpProofs.RISCV64.DecodeBlock
import RlpProofs.RISCV64.DecodePrepare
import RlpProofs.RISCV64.DecodeHeaderState

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Baseline (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

inductive DecodeSetupBlock where | input | capacity | subtract | initialize

def DecodeSetupBlock.ops : DecodeSetupBlock → List DecodeBlock.WordOp
  | .input => [.scalar ⟨.load .double 12 10 8,2⟩,.scalar ⟨.add 12 12 10,2⟩,
      .scalar ⟨.load .double 5 10 16,4⟩,.scalar ⟨.branch .eq 5 0 0x1ae,4⟩]
  | .capacity => [.scalar ⟨.addi 14 11 24,4⟩,.scalar ⟨.load .double 30 11 0,4⟩,.scalar ⟨.addi 29 0 24,2⟩,
      .scalar ⟨.addi 15 0 0,2⟩,.scalar ⟨.branch .ltu 30 29 0xc,4⟩]
  | .subtract => [.sub 30 30 29,.scalar ⟨.srli 15 30 5,4⟩]
  | .initialize => [.scalar ⟨.addi 16 0 0,2⟩,.scalar ⟨.addi 17 0 0,2⟩,.scalar ⟨.addi 6 0 (-1#64),2⟩,.scalar ⟨.addi 7 0 1,2⟩]

def DecodeSetupBlock.offset : DecodeSetupBlock → Nat
  | .input => 0 | .capacity => 0xc | .subtract => 0x1c | .initialize => 0x24

def DecodeSetupBlock.rows (b : DecodeSetupBlock) := DecodeBlock.sites b.offset b.ops

theorem DecodeSetupBlock.control (b : DecodeSetupBlock) {s : CPU} {base : Addr} (pc : s.pc = decodeAt base b.offset) :
    ControlPath .decode base s (positionRows s b.rows) (applySites s b.rows) := by
  apply DecodeBlock.control _ _ _ pc
  · have known : b.rows.all (fun row => decide (Routine.decode.opAt row.1 = some row.2)) = true := by cases b <;> decide +kernel
    intro row seen
    exact of_decide_eq_true (List.all_eq_true.mp known row seen)
  · cases b <;> decide

theorem decode_prepare_fixed (s : CPU) :
    (∀ r : Reg, r ∉ [14,30,29,15] → (applySites s decodeBufferTest).reg r = s.reg r) ∧
    (∀ r : Reg, r ∉ [30,15] → (applySites s decodeBufferCount).reg r = s.reg r) ∧
    (∀ r : Reg, r ∉ [16,17,6,7] → (applySites s decodeInitialize).reg r = s.reg r) := by
  refine ⟨?_,?_,?_⟩ <;> intro r kept
  all_goals simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kept
  all_goals simp [decodeBufferTest,decodeBufferCount,decodeInitialize,applySites,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Width.load,Crypto.RISCV64.Branch.taken] <;>
    by_cases zero : r = 0#5 <;> simp_all [CPU.reg,CPU.put,CPU.advance]

  split <;> simp [Vector.getElem_set] <;> split_ifs <;> simp_all [← BitVec.toNat_inj]

theorem decode_initialize (s : CPU) :
    let t := applySites s decodeInitialize
    t.pc = s.pc+8#64 ∧ t.mem = s.mem ∧ t.reg 16#5 = 0#64 ∧ t.reg 17#5 = 0#64 ∧ t.reg 6#5 = -1#64 ∧ t.reg 7#5 = 1#64 := by
  simp [decodeInitialize,applySites,Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc,CPU.reg,CPU.put,CPU.advance]

theorem decode_empty_open (s : CPU) (empty : s.mem.read64 (s.reg 10#5+16#64) = 0#64) :
    (applySites s decodeOpen).pc = s.pc+0x1b6#64 ∧ (applySites s decodeOpen).mem = s.mem := by
  change s.mem.read64 (s.regs[10]+16#64) = 0#64 at empty
  simp [decodeOpen,decodeEmptyPrefix,applySites,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Crypto.RISCV64.Width.load,Crypto.RISCV64.Branch.taken,empty,BitVec.add_assoc,CPU.reg,CPU.put,CPU.advance]

end Rlp.RISCV64
