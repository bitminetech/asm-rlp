import RlpProofs.X86_64.DecodeShortExtent

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_byteTag_block (s : Cpu) : DecoderRealizes .byteTag s := by decode_check_block
theorem decoder_shortBytes_block (s : Cpu) : DecoderRealizes .shortBytes s := by
  let displacement : Val := -0x80
  let rows := decodeShortRows 0x83 4 displacement 0x1c2
  have linked : decoderBlock .shortBytes = rows := rfl
  obtain ⟨pc, memory, registers, observed⟩ := decode_short_effect s 0x83 4 displacement 0x1c2
  constructor
  · rw [linked]
    exact pc.trans (by
      change (if s.regs.get .r13 ≤ s.regs.get .rax + displacement then
        s.rip + 0xd + 0x1c2 else s.rip + 0xd) = _
      rw [BitVec.add_assoc]
      rfl)
  · exact linked.symm ▸ memory
  · intro q
    rw [linked]
    exact registers q
  · rw [linked]
    exact observed
  · intro b impossible
    cases impossible

theorem decoder_shortBytesRoot_block (s : Cpu) : DecoderRealizes .shortBytesRoot s := by decode_check_block
theorem decoder_shortBytesTrailing_block (s : Cpu) : DecoderRealizes .shortBytesTrailing s := by decode_check_block
theorem decoder_singletonLength_block (s : Cpu) : DecoderRealizes .singletonLength s := by decode_check_block
theorem decoder_singletonByte_block (s : Cpu) : DecoderRealizes .singletonByte s := by decode_check_block
theorem decoder_bytePayload_block (s : Cpu) : DecoderRealizes .bytePayload s := by decode_check_block
theorem decoder_longBytesTag_block (s : Cpu) : DecoderRealizes .longBytesTag s := by decode_check_block

end Rlp.X86_64
