import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.tag_effect (s : CPU) : DecodePart.Realizes .tag s := by check_decode_block
instance : DecodePart.Checked .tag := ⟨DecodePart.tag_effect⟩

theorem DecodePart.byteTag_effect (s : CPU) : DecodePart.Realizes .byteTag s := by check_decode_block
instance : DecodePart.Checked .byteTag := ⟨DecodePart.byteTag_effect⟩

theorem DecodePart.longBytesTag_effect (s : CPU) : DecodePart.Realizes .longBytesTag s := by check_decode_block
instance : DecodePart.Checked .longBytesTag := ⟨DecodePart.longBytesTag_effect⟩

theorem DecodePart.listTag_effect (s : CPU) : DecodePart.Realizes .listTag s := by check_decode_block
instance : DecodePart.Checked .listTag := ⟨DecodePart.listTag_effect⟩

end Rlp.RISCV64
