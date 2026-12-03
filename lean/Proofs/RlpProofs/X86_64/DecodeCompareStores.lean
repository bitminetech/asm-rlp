import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_listSlot : DecodeSimulates .listSlot := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .listStores, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_listStores : DecodeSimulates .listStores := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
  have storeKind : t.reg 31#5 = 2#64 := ex3
  constructor
  · constructor
    · decode_sim_memory
      simp only [BitVec.ofNat_eq_ofNat] <;> rfl
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .listNext, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_listNext : DecodeSimulates .listNext := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .clearRoot, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_clearRoot : DecodeSimulates .clearRoot := by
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
  · refine ⟨.part .nextOrClose, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_nextOrClose : DecodeSimulates .nextOrClose := by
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
  · by_cases h : (t.reg 17#5) ≠ (t.reg 5#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .tag, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .parentCheck, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_parentCheck : DecodeSimulates .parentCheck := by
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
  · by_cases h : (t.reg 6#5) = ((-0x1#64))
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .publish, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .loadParent, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_loadParent : DecodeSimulates .loadParent := by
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
  · refine ⟨.part .closeParent, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

end Rlp.X86_64
