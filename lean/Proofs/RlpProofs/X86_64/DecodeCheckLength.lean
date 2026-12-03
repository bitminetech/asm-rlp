import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_leadingLengthByte_block (s : Cpu) : DecoderRealizes .leadingLengthByte s := by decode_check_block
theorem decoder_lengthStart_block (s : Cpu) : DecoderRealizes .lengthStart s := by decode_check_block
theorem decoder_lengthDigit_block (s : Cpu) : DecoderRealizes .lengthDigit s := by decode_check_block
theorem decoder_longRoot_block (s : Cpu) : DecoderRealizes .longRoot s := by decode_check_block
theorem decoder_rootCanonical_block (s : Cpu) : DecoderRealizes .rootCanonical s := by decode_check_block
theorem decoder_payloadExtent_block (s : Cpu) : DecoderRealizes .payloadExtent s := by decode_check_block
theorem decoder_exactExtent_block (s : Cpu) : DecoderRealizes .exactExtent s := by decode_check_block
theorem decoder_longTrailing_block (s : Cpu) : DecoderRealizes .longTrailing s := by decode_check_block

end Rlp.X86_64
