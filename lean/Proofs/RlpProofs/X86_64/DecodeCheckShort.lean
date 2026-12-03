import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_byteTag_block (s : Cpu) : DecoderRealizes .byteTag s := by decode_check_block
theorem decoder_shortBytes_block (s : Cpu) : DecoderRealizes .shortBytes s := by
  constructor
  case' registers => intro q; cases q
  case carry => intro b impossible; simp [decoderEffect] at impossible
  all_goals simp only [decoderEffect,decoderBlock]
  all_goals try generalize (-(128#64) : Val) = displacement
  all_goals decode_block_simp
theorem decoder_shortBytesRoot_block (s : Cpu) : DecoderRealizes .shortBytesRoot s := by decode_check_block
theorem decoder_shortBytesTrailing_block (s : Cpu) : DecoderRealizes .shortBytesTrailing s := by decode_check_block
theorem decoder_singletonLength_block (s : Cpu) : DecoderRealizes .singletonLength s := by decode_check_block
theorem decoder_singletonByte_block (s : Cpu) : DecoderRealizes .singletonByte s := by decode_check_block
theorem decoder_bytePayload_block (s : Cpu) : DecoderRealizes .bytePayload s := by decode_check_block
theorem decoder_longBytesTag_block (s : Cpu) : DecoderRealizes .longBytesTag s := by decode_check_block

end Rlp.X86_64
