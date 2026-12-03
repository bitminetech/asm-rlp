import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.longRoot_effect (s : CPU) : DecodePart.Realizes .longRoot s := by check_decode_block
instance : DecodePart.Checked .longRoot := ⟨DecodePart.longRoot_effect⟩

theorem DecodePart.rootCanonical_effect (s : CPU) : DecodePart.Realizes .rootCanonical s := by check_decode_block
instance : DecodePart.Checked .rootCanonical := ⟨DecodePart.rootCanonical_effect⟩

theorem DecodePart.payloadExtent_effect (s : CPU) : DecodePart.Realizes .payloadExtent s := by check_decode_block
instance : DecodePart.Checked .payloadExtent := ⟨DecodePart.payloadExtent_effect⟩

theorem DecodePart.exactExtent_effect (s : CPU) : DecodePart.Realizes .exactExtent s := by check_decode_block
instance : DecodePart.Checked .exactExtent := ⟨DecodePart.exactExtent_effect⟩

theorem DecodePart.longTrailing_effect (s : CPU) : DecodePart.Realizes .longTrailing s := by check_decode_block
instance : DecodePart.Checked .longTrailing := ⟨DecodePart.longTrailing_effect⟩

theorem DecodePart.longCanonical_effect (s : CPU) : DecodePart.Realizes .longCanonical s := by check_decode_block
instance : DecodePart.Checked .longCanonical := ⟨DecodePart.longCanonical_effect⟩

theorem DecodePart.longKind_effect (s : CPU) : DecodePart.Realizes .longKind s := by check_decode_block
instance : DecodePart.Checked .longKind := ⟨DecodePart.longKind_effect⟩

theorem DecodePart.longBytePayload_effect (s : CPU) : DecodePart.Realizes .longBytePayload s := by check_decode_block
instance : DecodePart.Checked .longBytePayload := ⟨DecodePart.longBytePayload_effect⟩

end Rlp.RISCV64
