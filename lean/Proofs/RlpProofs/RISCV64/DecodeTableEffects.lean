import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem DecodePart.longBytePayload_effect (s : CPU) : DecodePart.Realizes .longBytePayload s := by check_decode_block

theorem DecodePart.bytesCapacity_effect (s : CPU) : DecodePart.Realizes .bytesCapacity s := by check_decode_block

theorem DecodePart.byteSlot_effect (s : CPU) : DecodePart.Realizes .byteSlot s := by check_decode_block

theorem DecodePart.byteStores_effect (s : CPU) : DecodePart.Realizes .byteStores s := by check_decode_block

theorem DecodePart.byteNext_effect (s : CPU) : DecodePart.Realizes .byteNext s := by check_decode_block

theorem DecodePart.listCapacity_effect (s : CPU) : DecodePart.Realizes .listCapacity s := by check_decode_block

theorem DecodePart.listSlot_effect (s : CPU) : DecodePart.Realizes .listSlot s := by check_decode_block

theorem DecodePart.listStores_effect (s : CPU) : DecodePart.Realizes .listStores s := by check_decode_block

theorem DecodePart.listNext_effect (s : CPU) : DecodePart.Realizes .listNext s := by check_decode_block

theorem DecodePart.clearRoot_effect (s : CPU) : DecodePart.Realizes .clearRoot s := by check_decode_block

theorem DecodePart.nextOrClose_effect (s : CPU) : DecodePart.Realizes .nextOrClose s := by check_decode_block

theorem DecodePart.parentCheck_effect (s : CPU) : DecodePart.Realizes .parentCheck s := by check_decode_block

theorem DecodePart.loadParent_effect (s : CPU) : DecodePart.Realizes .loadParent s := by check_decode_block

theorem DecodePart.closeParent_effect (s : CPU) : DecodePart.Realizes .closeParent s := by check_decode_block

theorem DecodePart.outerCheck_effect (s : CPU) : DecodePart.Realizes .outerCheck s := by check_decode_block

theorem DecodePart.restoreParent_effect (s : CPU) : DecodePart.Realizes .restoreParent s := by check_decode_block

theorem DecodePart.publish_effect (s : CPU) : DecodePart.Realizes .publish s := by check_decode_block

end Rlp.RISCV64
