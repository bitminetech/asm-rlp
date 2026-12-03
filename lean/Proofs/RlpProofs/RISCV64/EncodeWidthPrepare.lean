import RlpProofs.RISCV64.EncodeListWidthLoop
import RlpProofs.RISCV64.EncodeByteWidth

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open EthLib.Base.ByteOrder
open Rlp.Reference

theorem encode_list_width_enter (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xfc#64) :
    let out := applySites s encodeListWidthEnter
    ControlPath .encode base s (positionRows s encodeListWidthEnter) out ∧
      out.pc = Routine.encode.address base + 0xfe#64 ∧ out.reg 7#5 = 1#64 ∧ out.mem = s.mem := by
  have linked : ∀ row ∈ encodeListWidthEnter, Routine.encode.opAt row.1 = some row.2 := by
    intro row seen
    apply encode_list_width_sites
    simp only [List.mem_append]
    tauto
  refine ⟨ControlPath.of_rows _ linked ?_, ?_, ?_, rfl⟩
  · intro j fits
    change j < 1 at fits
    interval_cases j
    exact pc
  · change s.pc + 2#64 = _
    rw [pc,BitVec.add_assoc] <;> rfl
  · simp [applySites,encodeListWidthEnter,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]
    exact Crypto.RISCV64.reg_zero s

theorem encode_byte_width_sites (n : Nat) (s : CPU) :
    ∀ row ∈ encodeWidthSteps n s, row.2 ∈ encodeWidthUnit.map Prod.snd := by
  induction n generalizing s with
  | zero =>
    intro row absent
    cases absent
  | succ n ih =>
    intro row seen
    rcases List.mem_append.mp seen with current | rest
    · exact position_row_sites current
    · exact ih (applySites s encodeWidthUnit) row rest

#print axioms encode_list_width_enter
#print axioms encode_byte_width_sites

end Rlp.RISCV64
