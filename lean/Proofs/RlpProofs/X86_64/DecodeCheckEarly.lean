import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_tag_block (s : Cpu) : DecoderRealizes .tag s := by decode_check_block
theorem decoder_literal_root_block (s : Cpu) : DecoderRealizes .literalRoot s := by decode_check_block
theorem decoder_literal_length_block (s : Cpu) : DecoderRealizes .literalLength s := by decode_check_block
theorem decoder_literal_block (s : Cpu) : DecoderRealizes .literal s := by decode_check_block

end Rlp.X86_64
