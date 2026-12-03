import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_longBytes : DecodeSimulates .longBytes := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  have narrow_rax : Value.trunc .d (t.reg 29#5) = t.reg 29#5 := by simpa only [ex0] using ex1
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .widthGuard, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_listTag : DecodeSimulates .listTag := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  have narrow_rax : Value.trunc .d (t.reg 29#5) = t.reg 29#5 := by simpa only [ex0] using ex1
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (0xf7#64) < (t.reg 29#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longList, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .shortList, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_shortList : DecodeSimulates .shortList := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  have narrow_rax : Value.trunc .d (t.reg 29#5) = t.reg 29#5 := by simpa only [ex0] using ex1
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 28#5) ≤ (((t.reg 29#5) + (-0xc0#64)))
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .truncated, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .shortListRoot, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_shortListRoot : DecodeSimulates .shortListRoot := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  have ex0 := live
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 7#5) = 0#64
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .listPayload, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .shortListTrailing, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_shortListTrailing : DecodeSimulates .shortListTrailing := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  have ex0 := live
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (((t.reg 30#5) + 0x1#64)) < (t.reg 28#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .trailing, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .listPayload, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_listPayload : DecodeSimulates .listPayload := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  have ex0 := live
  clear live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .listCapacity, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_longList : DecodeSimulates .longList := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  have narrow_rax : Value.trunc .d (t.reg 29#5) = t.reg 29#5 := by simpa only [ex0] using ex1
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .widthGuard, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_widthGuard : DecodeSimulates .widthGuard := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 28#5) ≤ (t.reg 31#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .truncated, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .leadingLengthByte, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

end Rlp.X86_64
