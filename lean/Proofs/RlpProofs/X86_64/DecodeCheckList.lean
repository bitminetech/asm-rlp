import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_longBytes_block (s : Cpu) : DecoderRealizes .longBytes s := by decode_check_block
theorem decoder_listTag_block (s : Cpu) : DecoderRealizes .listTag s := by decode_check_block
theorem decoder_shortList_block (s : Cpu) : DecoderRealizes .shortList s := by
  constructor
  case' registers => intro q; cases q
  case carry => intro b impossible; simp [decoderEffect] at impossible
  all_goals simp only [decoderEffect,decoderBlock]
  all_goals try generalize (-(192#64) : Val) = displacement
  all_goals decode_block_simp
theorem decoder_shortListRoot_block (s : Cpu) : DecoderRealizes .shortListRoot s := by decode_check_block
theorem decoder_shortListTrailing_block (s : Cpu) : DecoderRealizes .shortListTrailing s := by decode_check_block
theorem decoder_listPayload_block (s : Cpu) : DecoderRealizes .listPayload s := by decode_check_block
theorem decoder_longList_block (s : Cpu) : DecoderRealizes .longList s := by decode_check_block
theorem decoder_widthGuard_block (s : Cpu) : DecoderRealizes .widthGuard s := by decode_check_block

end Rlp.X86_64
