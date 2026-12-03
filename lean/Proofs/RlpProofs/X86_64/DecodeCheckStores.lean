import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_listSlot_block (s : Cpu) : DecoderRealizes .listSlot s := by decode_check_block
theorem decoder_listStores_block (s : Cpu) : DecoderRealizes .listStores s := by decode_check_block
theorem decoder_listNext_block (s : Cpu) : DecoderRealizes .listNext s := by decode_check_block
theorem decoder_clearRoot_block (s : Cpu) : DecoderRealizes .clearRoot s := by decode_check_block
theorem decoder_nextOrClose_block (s : Cpu) : DecoderRealizes .nextOrClose s := by decode_check_block
theorem decoder_parentCheck_block (s : Cpu) : DecoderRealizes .parentCheck s := by decode_check_block
theorem decoder_loadParent_block (s : Cpu) : DecoderRealizes .loadParent s := by decode_check_block

end Rlp.X86_64
