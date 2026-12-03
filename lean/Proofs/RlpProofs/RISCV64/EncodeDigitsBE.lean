import RlpProofs.RISCV64.EncodeDigitsLoop
import EthLib.Base.Proofs.ByteOrder

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU)
open EthLib.Base.ByteOrder (toBE getElem_toBE)

/-- The bytes written at the linked SRL/store loop agree pointwise with the
pinned upstream big-endian representation used in RLP length prefixes. -/
theorem EncodeDigitStream.emitted_toBE (stream : EncodeDigitStream) (width : Nat) (s : CPU)
    {value : Nat} (countFits : width ≤ 8) (valueFits : value < 2^64)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8*width)) :
    ∀ i (within : i < width),
      (stream.run width s).mem.read8 (s.reg 10#5 + BitVec.ofNat 64 i) =
        ((toBE width value)[i]).toBitVec := by
  intro i within
  rw [(stream.loop_memory width s countFits valueFits input amount).2.2.2.1 i within,
    getElem_toBE within, UInt8.ofNat_mod_size]
  rfl

#print axioms EncodeDigitStream.emitted_toBE

end Rlp.RISCV64
