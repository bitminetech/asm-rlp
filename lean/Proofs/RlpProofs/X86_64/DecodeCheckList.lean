import RlpProofs.X86_64.DecodeShortExtent

namespace Rlp.X86_64
open X86
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

theorem decoder_longBytes_block (s : Cpu) : DecoderRealizes .longBytes s := by
  let displacement : Val := -0xb7
  let rows := decodeLongRows 0xcf displacement 1 (some 0x3e)
  have linked : decoderBlock .longBytes = rows := rfl
  obtain ⟨pc, memory, registers, observed⟩ := decode_long_effect s 0xcf displacement 1 (some 0x3e)
  constructor
  · rw [linked]
    exact pc.trans (by
      change s.rip + (14 : Val) + 0x3e = s.rip + 0x4c#64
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

theorem decoder_listTag_block (s : Cpu) : DecoderRealizes .listTag s := by decode_check_block
theorem decoder_shortList_block (s : Cpu) : DecoderRealizes .shortList s := by
  let displacement : Val := -0xc0
  let rows := decodeShortRows 0xe4 7 displacement 0x15e
  have linked : decoderBlock .shortList = rows := rfl
  obtain ⟨pc, memory, registers, observed⟩ := decode_short_effect s 0xe4 7 displacement 0x15e
  constructor
  · rw [linked]
    exact pc.trans (by
      change (if s.regs.get .r13 ≤ s.regs.get .rax + displacement then
        s.rip + 0x10 + 0x15e else s.rip + 0x10) = _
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

theorem decoder_shortListRoot_block (s : Cpu) : DecoderRealizes .shortListRoot s := by decode_check_block
theorem decoder_shortListTrailing_block (s : Cpu) : DecoderRealizes .shortListTrailing s := by decode_check_block
theorem decoder_listPayload_block (s : Cpu) : DecoderRealizes .listPayload s := by decode_check_block
theorem decoder_longList_block (s : Cpu) : DecoderRealizes .longList s := by
  let displacement : Val := -0xf7
  let rows := decodeLongRows 0x10f displacement 2 (none)
  have linked : decoderBlock .longList = rows := rfl
  obtain ⟨pc, memory, registers, observed⟩ := decode_long_effect s 0x10f displacement 2 (none)
  constructor
  · rw [linked]
    exact pc.trans (by first | rfl | (rw [BitVec.add_assoc]; rfl))
  · exact linked.symm ▸ memory
  · intro q
    rw [linked]
    exact registers q
  · rw [linked]
    exact observed
  · intro b impossible
    cases impossible

theorem decoder_widthGuard_block (s : Cpu) : DecoderRealizes .widthGuard s := by decode_check_block

end Rlp.X86_64
