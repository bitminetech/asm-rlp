import RlpProofs.RISCV64.DecodeRecordEffects
import RlpProofs.RISCV64.DecodePublishEffect
import RlpProofs.RISCV64.DecodeRestoreParentEffect
import RlpProofs.RISCV64.DecodeEffectRules

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem DecodePart.parentCheck_effect (s : CPU) : DecodePart.Realizes .parentCheck s := by check_decode_block

theorem DecodePart.loadParent_effect (s : CPU) : DecodePart.Realizes .loadParent s := by check_decode_block

theorem DecodePart.closeParent_effect (s : CPU) : DecodePart.Realizes .closeParent s := by check_decode_block

theorem DecodePart.outerCheck_effect (s : CPU) : DecodePart.Realizes .outerCheck s := by check_decode_block



instance : DecodePart.Checked .parentCheck := ⟨DecodePart.parentCheck_effect⟩

instance : DecodePart.Checked .loadParent := ⟨DecodePart.loadParent_effect⟩

instance : DecodePart.Checked .closeParent := ⟨DecodePart.closeParent_effect⟩

instance : DecodePart.Checked .outerCheck := ⟨DecodePart.outerCheck_effect⟩

instance : DecodePart.Checked .restoreParent := ⟨DecodePart.restoreParent_effect⟩

instance : DecodePart.Checked .publish := ⟨DecodePart.publish_effect⟩

end Rlp.RISCV64
