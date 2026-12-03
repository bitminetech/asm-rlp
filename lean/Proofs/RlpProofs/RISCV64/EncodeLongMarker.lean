import RlpProofs.RISCV64.EncodeDigitsValue

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

private abbrev scalar (i : Instruction) : Op := .core (.core (.core (.scalar i)))

def EncodeDigitStream.marker (stream : EncodeDigitStream) : Nat :=
  match stream with
  | .bytes => 183
  | .list => 247

def EncodeDigitStream.markerSites (stream : EncodeDigitStream) : List (Nat × Op) :=
  let offset := stream.offset - 14
  [ (offset, scalar ⟨.addi 5 7 (BitVec.ofNat 64 stream.marker),4⟩)
  , (offset + 4, scalar ⟨.store .byte 5 10 0,4⟩)
  , (offset + 8, scalar ⟨.addi 10 10 1,2⟩)
  , (offset + 10, scalar ⟨.slli stream.shiftRegister 7 3,4⟩) ]

theorem EncodeDigitStream.marker_linked (stream : EncodeDigitStream) :
    ∀ row ∈ stream.markerSites, Routine.encode.opAt row.1 = some row.2 := by
  have checked : stream.markerSites.all (fun row =>
      decide (Routine.encode.opAt row.1 = some row.2)) = true := by
    cases stream <;> decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem EncodeDigitStream.marker_control (stream : EncodeDigitStream) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 (stream.offset - 14)) :
    ControlPath .encode base s (positionRows s stream.markerSites) (applySites s stream.markerSites) := by
  apply ControlPath.of_rows _ stream.marker_linked
  intro j bound
  change j < 4 at bound
  interval_cases j <;> cases stream <;>
    simp only [EncodeDigitStream.markerSites, EncodeDigitStream.offset,
      List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
      pc, BitVec.add_assoc] <;> rfl

#print axioms EncodeDigitStream.marker_linked
#print axioms EncodeDigitStream.marker_control

end Rlp.RISCV64
