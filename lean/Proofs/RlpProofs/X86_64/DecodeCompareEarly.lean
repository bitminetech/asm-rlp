import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_tag : DecodeSimulates .tag := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (0x80#64) ≤ ((t.mem.read8 (((t.reg 12#5) + (t.reg 17#5)))).zeroExtend 64)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .byteTag, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .literalRoot, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_literalRoot : DecodeSimulates .literalRoot := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 7#5) = 0#64
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .literal, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .literalLength, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_literalLength : DecodeSimulates .literalLength := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 28#5) ≠ (0x1#64)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .negative, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .literal, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_literal : DecodeSimulates .literal := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .bytesCapacity, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

end Rlp.X86_64
