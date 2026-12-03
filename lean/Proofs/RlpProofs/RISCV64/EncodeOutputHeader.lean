import RlpProofs.RISCV64.MeasurePreserves
import RlpProofs.Word

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Layout

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeOutputHeader : List (Nat × Op) :=
  [ (0x3a, scalar ⟨.store .double 7 20 8,4⟩)
  , (0x3e, scalar ⟨.store .double 5 20 16,4⟩) ]

def encodePrepareRecords : List (Nat × Op) :=
  [ (0x42, scalar ⟨.addi 10 20 24,4⟩)
  , (0x46, scalar ⟨.load .double 11 9 16,2⟩)
  , (0x48, scalar ⟨.load .double 6 9 8,4⟩)
  , (0x4c, scalar ⟨.add 9 9 6,2⟩)
  , (0x4e, scalar ⟨.load .double 6 18 8,4⟩)
  , (0x52, scalar ⟨.add 18 18 6,2⟩)
  , (0x54, scalar ⟨.addi 19 19 8,2⟩)
  , (0x56, scalar ⟨.addi 12 0 0,2⟩) ]

theorem encode_output_header_sites :
    ∀ row ∈ encodeOutputHeader ++ encodePrepareRecords, Routine.encode.opAt row.1 = some row.2 := by
  have checked : (encodeOutputHeader ++ encodePrepareRecords).all (fun row =>
      decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row seen => of_decide_eq_true (List.all_eq_true.mp checked row seen)

theorem encode_output_header_effect (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x3a#64) (offsetWord : s.reg 7#5 = 24#64) :
    let out := applySites s encodeOutputHeader
    ControlPath .encode base s (positionRows s encodeOutputHeader) out ∧
      out.pc = Routine.encode.address base + 0x42#64 ∧ out.regs = s.regs ∧
      out.mem = (s.mem.write64 (s.reg 20#5 + 8#64) 24#64).write64
        (s.reg 20#5 + 16#64) (s.reg 5#5) := by
  have code : ControlPath .encode base s (positionRows s encodeOutputHeader) (applySites s encodeOutputHeader) := by
    apply ControlPath.of_rows _ (fun row seen => encode_output_header_sites row (List.mem_append_left _ seen))
    intro i inRange
    change i < 2 at inRange
    interval_cases i
    · simpa only [show BitVec.ofNat 64 0x3a = 0x3a#64 from rfl] using pc
    · change s.pc + 4#64 = Routine.encode.address base + 0x3e#64
      rw [pc, BitVec.add_assoc] <;> rfl
  refine ⟨code, ?_, rfl, ?_⟩
  · change s.pc + 4#64 + 4#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  · change (s.mem.write64 (s.reg 20#5 + 8#64) (s.reg 7#5)).write64
      (s.reg 20#5 + 16#64) (s.reg 5#5) = _
    rw [offsetWord]

theorem encode_prepare_records_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x42#64) :
    ControlPath .encode base s (positionRows s encodePrepareRecords) (applySites s encodePrepareRecords) := by
  apply ControlPath.of_rows _ (fun row seen => encode_output_header_sites row (List.mem_append_right _ seen))
  intro i within
  change i < 8 at within
  interval_cases i <;>
    simp only [encodePrepareRecords, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

#print axioms encode_output_header_effect
#print axioms encode_prepare_records_control

end Rlp.RISCV64
