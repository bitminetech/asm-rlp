import RlpProofs.X86_64.DecodeBlockCheck

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_longCanonical_block (s : Cpu) : DecoderRealizes .longCanonical s := by decode_check_block
theorem decoder_longKind_block (s : Cpu) : DecoderRealizes .longKind s := by decode_check_block
theorem decoder_longBytePayload_block (s : Cpu) : DecoderRealizes .longBytePayload s := by decode_check_block
theorem decoder_bytesCapacity_block (s : Cpu) : DecoderRealizes .bytesCapacity s := by decode_check_block
theorem decoder_byteSlot_block (s : Cpu) : DecoderRealizes .byteSlot s := by decode_check_block
theorem decoder_byteStores_block (s : Cpu) : DecoderRealizes .byteStores s := by decode_check_block
theorem decoder_byteNext_block (s : Cpu) : DecoderRealizes .byteNext s := by decode_check_block
theorem decoder_listCapacity_block (s : Cpu) : DecoderRealizes .listCapacity s := by decode_check_block

end Rlp.X86_64
