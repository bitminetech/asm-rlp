import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 4096
set_option maxHeartbeats 700000

theorem DecodePart.shortBytes_effect (s : CPU) : DecodePart.Realizes .shortBytes s := by check_decode_block
instance : DecodePart.Checked .shortBytes := ⟨DecodePart.shortBytes_effect⟩

theorem DecodePart.shortBytesRoot_effect (s : CPU) : DecodePart.Realizes .shortBytesRoot s := by check_decode_block
instance : DecodePart.Checked .shortBytesRoot := ⟨DecodePart.shortBytesRoot_effect⟩

theorem DecodePart.shortBytesTrailing_effect (s : CPU) : DecodePart.Realizes .shortBytesTrailing s := by check_decode_block
instance : DecodePart.Checked .shortBytesTrailing := ⟨DecodePart.shortBytesTrailing_effect⟩

theorem DecodePart.singletonLength_effect (s : CPU) : DecodePart.Realizes .singletonLength s := by check_decode_block
instance : DecodePart.Checked .singletonLength := ⟨DecodePart.singletonLength_effect⟩

theorem DecodePart.singletonByte_effect (s : CPU) : DecodePart.Realizes .singletonByte s := by check_decode_block
instance : DecodePart.Checked .singletonByte := ⟨DecodePart.singletonByte_effect⟩

theorem DecodePart.bytePayload_effect (s : CPU) : DecodePart.Realizes .bytePayload s := by check_decode_block
instance : DecodePart.Checked .bytePayload := ⟨DecodePart.bytePayload_effect⟩

theorem DecodePart.shortList_effect (s : CPU) : DecodePart.Realizes .shortList s := by check_decode_block
instance : DecodePart.Checked .shortList := ⟨DecodePart.shortList_effect⟩

theorem DecodePart.shortListRoot_effect (s : CPU) : DecodePart.Realizes .shortListRoot s := by check_decode_block
instance : DecodePart.Checked .shortListRoot := ⟨DecodePart.shortListRoot_effect⟩

theorem DecodePart.shortListTrailing_effect (s : CPU) : DecodePart.Realizes .shortListTrailing s := by check_decode_block
instance : DecodePart.Checked .shortListTrailing := ⟨DecodePart.shortListTrailing_effect⟩

theorem DecodePart.listPayload_effect (s : CPU) : DecodePart.Realizes .listPayload s := by check_decode_block
instance : DecodePart.Checked .listPayload := ⟨DecodePart.listPayload_effect⟩

end Rlp.RISCV64
