import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_closeParent_block (s : Cpu) : DecoderRealizes .closeParent s := by decode_check_block
theorem decoder_outerCheck_block (s : Cpu) : DecoderRealizes .outerCheck s := by decode_check_block
theorem decoder_restoreParent_block (s : Cpu) : DecoderRealizes .restoreParent s := by decode_check_block
theorem decoder_publish_block (s : Cpu) : DecoderRealizes .publish s := by decode_check_block

end Rlp.X86_64
