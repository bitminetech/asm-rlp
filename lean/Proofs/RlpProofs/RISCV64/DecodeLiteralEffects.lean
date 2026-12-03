import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.literalRoot_effect (s : CPU) : DecodePart.Realizes .literalRoot s := by check_decode_block
instance : DecodePart.Checked .literalRoot := ⟨DecodePart.literalRoot_effect⟩

theorem DecodePart.literalLength_effect (s : CPU) : DecodePart.Realizes .literalLength s := by check_decode_block
instance : DecodePart.Checked .literalLength := ⟨DecodePart.literalLength_effect⟩

theorem DecodePart.literal_effect (s : CPU) : DecodePart.Realizes .literal s := by check_decode_block
instance : DecodePart.Checked .literal := ⟨DecodePart.literal_effect⟩

end Rlp.RISCV64
