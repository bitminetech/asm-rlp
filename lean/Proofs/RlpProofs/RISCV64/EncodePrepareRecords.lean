import RlpProofs.RISCV64.EncodeOutputHeader
import RlpProofs.RISCV64.EncodeSizeStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell)
open Rlp.Layout

theorem encode_output_header_frame (s : CPU) {base : Addr} {out : Region}
    (pc : s.pc = Routine.encode.address base + 0x3a#64) (offset : s.reg 7#5 = 24#64)
    (ptr : s.reg 20#5 = out.base) (valid : out.Valid) (room : 24 ≤ out.bytes) :
    ∀ addr, ¬out.Contains addr → (applySites s encodeOutputHeader).mem.cells addr = s.mem.cells addr := by
  have write := (encode_output_header_effect s pc offset).2.2.2
  intro addr outside
  have after8 : 8 ≤ (addr - (out.base + 8#64)).toNat :=
    slot_byte_outside valid (off := 8) (by omega) outside
  have after16 : 8 ≤ (addr - (out.base + 16#64)).toNat :=
    slot_byte_outside valid (off := 16) (by omega) outside
  rw [write, ptr]
  exact (write64_cells_outside _ _ _ _ after16).trans (write64_cells_outside _ _ _ _ after8)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 850000 in
theorem encode_prepare_records_effect (s : CPU) {base : Addr} {n itemsOffset dataOffset : Nat}
    (pc : s.pc = Routine.encode.address base + 0x42#64)
    (itemsCount : WordAt s.mem.read8 (s.reg 9#5) 16 n)
    (itemsAt : WordAt s.mem.read8 (s.reg 9#5) 8 itemsOffset)
    (dataAt : WordAt s.mem.read8 (s.reg 18#5) 8 dataOffset) :
    let next := applySites s encodePrepareRecords
    next.pc = Routine.encode.address base + 0x58#64 ∧ next.mem = s.mem ∧
      next.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 itemsOffset ∧
      next.reg 18#5 = s.reg 18#5 + BitVec.ofNat 64 dataOffset ∧
      next.reg 19#5 = s.reg 19#5 + 8#64 ∧
      next.reg 10#5 = s.reg 20#5 + 24#64 ∧
      next.reg 11#5 = BitVec.ofNat 64 n ∧ next.reg 12#5 = 0#64 := by
  have records := read_word_at itemsCount
  have left := read_word_at itemsAt
  have right := read_word_at dataAt
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp only [applySites, encodePrepareRecords, List.foldl_cons, List.foldl_nil,
    Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  simp [Crypto.RISCV64.Width.load, records, left, right, zero, pc, BitVec.add_assoc]
  all_goals simp [CPU.reg, CPU.put, CPU.advance]

#print axioms encode_output_header_frame
#print axioms encode_prepare_records_effect

end Rlp.RISCV64
