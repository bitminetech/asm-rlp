import RlpProofs.RISCV64.DecodeEffectRules
import RlpProofs.RISCV64.DecodeWalkCore

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem DecodePart.bytesCapacity_effect (s : CPU) : DecodePart.Realizes .bytesCapacity s := by check_decode_block
instance : DecodePart.Checked .bytesCapacity := ⟨DecodePart.bytesCapacity_effect⟩

theorem DecodePart.byteSlot_effect (s : CPU) : DecodePart.Realizes .byteSlot s := by check_decode_block
instance : DecodePart.Checked .byteSlot := ⟨DecodePart.byteSlot_effect⟩

theorem DecodePart.byteStores_effect (s : CPU) : DecodePart.Realizes .byteStores s := by check_decode_block
instance : DecodePart.Checked .byteStores := ⟨DecodePart.byteStores_effect⟩

theorem DecodePart.byteNext_effect (s : CPU) : DecodePart.Realizes .byteNext s := by check_decode_block
instance : DecodePart.Checked .byteNext := ⟨DecodePart.byteNext_effect⟩

theorem DecodePart.listCapacity_effect (s : CPU) : DecodePart.Realizes .listCapacity s := by check_decode_block
instance : DecodePart.Checked .listCapacity := ⟨DecodePart.listCapacity_effect⟩

theorem DecodePart.listSlot_effect (s : CPU) : DecodePart.Realizes .listSlot s := by check_decode_block
instance : DecodePart.Checked .listSlot := ⟨DecodePart.listSlot_effect⟩

theorem DecodePart.listStores_effect (s : CPU) : DecodePart.Realizes .listStores s := by check_decode_block
instance : DecodePart.Checked .listStores := ⟨DecodePart.listStores_effect⟩

theorem DecodePart.listNext_effect (s : CPU) : DecodePart.Realizes .listNext s := by check_decode_block
instance : DecodePart.Checked .listNext := ⟨DecodePart.listNext_effect⟩

theorem DecodePart.clearRoot_effect (s : CPU) : DecodePart.Realizes .clearRoot s := by check_decode_block
instance : DecodePart.Checked .clearRoot := ⟨DecodePart.clearRoot_effect⟩

theorem DecodePart.nextOrClose_effect (s : CPU) : DecodePart.Realizes .nextOrClose s := by check_decode_block
instance : DecodePart.Checked .nextOrClose := ⟨DecodePart.nextOrClose_effect⟩

end Rlp.RISCV64
