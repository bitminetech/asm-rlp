import RlpProofs.RISCV64.EncodePieceMemory

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr Memory)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside)

theorem encode_single_piece (m : Memory) (dst : Addr) (byte : BitVec 8) :
    EncodePieceMemory dst m (m.write8 dst byte) ⟨#[UInt8.ofBitVec byte]⟩ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, bounded⟩
    change i < 1 at bounded
    have zero : i = 0 := by omega
    subst i
    change (m.write8 dst byte).read8 (dst + 0#64) = byte
    rw [BitVec.add_zero]
    simp only [read8_write8, if_true]
  · intro a apart
    apply cells_write8_outside
    have first := apart 0 (by change 0 < 1; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first

#print axioms encode_single_piece

end Rlp.RISCV64
