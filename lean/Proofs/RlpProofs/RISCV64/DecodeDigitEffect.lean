import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.lengthDigit_effect (s : CPU) : DecodePart.Realizes .lengthDigit s := by check_decode_block
instance : DecodePart.Checked .lengthDigit := ⟨DecodePart.lengthDigit_effect⟩

end Rlp.RISCV64
