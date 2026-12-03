import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem DecodePart.tag_effect (s : CPU) : DecodePart.Realizes .tag s := by check_decode_block

theorem DecodePart.literalRoot_effect (s : CPU) : DecodePart.Realizes .literalRoot s := by check_decode_block

theorem DecodePart.literalLength_effect (s : CPU) : DecodePart.Realizes .literalLength s := by check_decode_block

theorem DecodePart.literal_effect (s : CPU) : DecodePart.Realizes .literal s := by check_decode_block

theorem DecodePart.byteTag_effect (s : CPU) : DecodePart.Realizes .byteTag s := by check_decode_block

theorem DecodePart.shortBytes_effect (s : CPU) : DecodePart.Realizes .shortBytes s := by check_decode_block

theorem DecodePart.shortBytesRoot_effect (s : CPU) : DecodePart.Realizes .shortBytesRoot s := by check_decode_block

theorem DecodePart.shortBytesTrailing_effect (s : CPU) : DecodePart.Realizes .shortBytesTrailing s := by check_decode_block

theorem DecodePart.singletonLength_effect (s : CPU) : DecodePart.Realizes .singletonLength s := by check_decode_block

theorem DecodePart.singletonByte_effect (s : CPU) : DecodePart.Realizes .singletonByte s := by check_decode_block

theorem DecodePart.bytePayload_effect (s : CPU) : DecodePart.Realizes .bytePayload s := by check_decode_block

theorem DecodePart.longBytesTag_effect (s : CPU) : DecodePart.Realizes .longBytesTag s := by check_decode_block

theorem DecodePart.longBytes_effect (s : CPU) : DecodePart.Realizes .longBytes s := by check_decode_block

theorem DecodePart.listTag_effect (s : CPU) : DecodePart.Realizes .listTag s := by check_decode_block

theorem DecodePart.shortList_effect (s : CPU) : DecodePart.Realizes .shortList s := by check_decode_block

theorem DecodePart.shortListRoot_effect (s : CPU) : DecodePart.Realizes .shortListRoot s := by check_decode_block

theorem DecodePart.shortListTrailing_effect (s : CPU) : DecodePart.Realizes .shortListTrailing s := by check_decode_block

theorem DecodePart.listPayload_effect (s : CPU) : DecodePart.Realizes .listPayload s := by check_decode_block

theorem DecodePart.longList_effect (s : CPU) : DecodePart.Realizes .longList s := by check_decode_block

theorem DecodePart.widthGuard_effect (s : CPU) : DecodePart.Realizes .widthGuard s := by check_decode_block

theorem DecodePart.leadingLengthByte_effect (s : CPU) : DecodePart.Realizes .leadingLengthByte s := by check_decode_block

theorem DecodePart.lengthStart_effect (s : CPU) : DecodePart.Realizes .lengthStart s := by check_decode_block

theorem DecodePart.lengthDigit_effect (s : CPU) : DecodePart.Realizes .lengthDigit s := by check_decode_block

theorem DecodePart.longRoot_effect (s : CPU) : DecodePart.Realizes .longRoot s := by check_decode_block

theorem DecodePart.rootCanonical_effect (s : CPU) : DecodePart.Realizes .rootCanonical s := by check_decode_block

theorem DecodePart.payloadExtent_effect (s : CPU) : DecodePart.Realizes .payloadExtent s := by check_decode_block

theorem DecodePart.exactExtent_effect (s : CPU) : DecodePart.Realizes .exactExtent s := by check_decode_block

theorem DecodePart.longTrailing_effect (s : CPU) : DecodePart.Realizes .longTrailing s := by check_decode_block

theorem DecodePart.longCanonical_effect (s : CPU) : DecodePart.Realizes .longCanonical s := by check_decode_block

theorem DecodePart.longKind_effect (s : CPU) : DecodePart.Realizes .longKind s := by check_decode_block

end Rlp.RISCV64
