import RlpProofs.RISCV64.DecodeSignedEffects
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.longBytes_effect (s : CPU) : DecodePart.Realizes .longBytes s := by check_decode_signed (-0xb7#64)
instance : DecodePart.Checked .longBytes := ⟨DecodePart.longBytes_effect⟩

theorem DecodePart.longList_effect (s : CPU) : DecodePart.Realizes .longList s := by check_decode_signed (-0xf7#64)
instance : DecodePart.Checked .longList := ⟨DecodePart.longList_effect⟩

theorem DecodePart.widthGuard_effect (s : CPU) : DecodePart.Realizes .widthGuard s := by check_decode_block
instance : DecodePart.Checked .widthGuard := ⟨DecodePart.widthGuard_effect⟩

theorem DecodePart.leadingLengthByte_effect (s : CPU) : DecodePart.Realizes .leadingLengthByte s := by check_decode_block
instance : DecodePart.Checked .leadingLengthByte := ⟨DecodePart.leadingLengthByte_effect⟩

theorem DecodePart.lengthStart_effect (s : CPU) : DecodePart.Realizes .lengthStart s := by check_decode_block
instance : DecodePart.Checked .lengthStart := ⟨DecodePart.lengthStart_effect⟩

end Rlp.RISCV64
