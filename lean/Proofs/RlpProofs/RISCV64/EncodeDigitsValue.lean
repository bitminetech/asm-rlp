import RlpProofs.RISCV64.MeasurePreserves
import RlpProofs.RISCV64.EncodeDigitsCPU

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Instruction)

inductive EncodeDigitStream where
  | bytes | list

def EncodeDigitStream.offset : EncodeDigitStream → Nat
  | .bytes => 0xba
  | .list => 0x128

def EncodeDigitStream.valueRegister : EncodeDigitStream → Reg
  | .bytes => 14
  | .list => 28

def EncodeDigitStream.shiftRegister : EncodeDigitStream → Reg
  | .bytes => 28
  | .list => 29

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def EncodeDigitStream.sites (stream : EncodeDigitStream) : List (Nat × Op) :=
  let i := stream.offset
  let value := stream.valueRegister
  let shift := stream.shiftRegister
  [ (i, scalar ⟨.addi shift shift (-8#64),2⟩)
  , (i+2, .shiftRight 5 value shift)
  , (i+6, scalar ⟨.store .byte 5 10 0,4⟩)
  , (i+10, scalar ⟨.addi 10 10 1,2⟩)
  , (i+12, scalar ⟨.branch .ne shift 0 (-12#64),4⟩) ]

theorem EncodeDigitStream.linked (stream : EncodeDigitStream) :
    ∀ row ∈ stream.sites, Routine.encode.opAt row.1 = some row.2 := by
  have checked : stream.sites.all (fun row => decide
      (Routine.encode.opAt row.1 = some row.2)) = true := by
    cases stream <;> decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

#print axioms encode_srl_byte
#print axioms EncodeDigitStream.linked

end Rlp.RISCV64
