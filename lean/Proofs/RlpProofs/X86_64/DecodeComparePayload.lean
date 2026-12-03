import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_longCanonical : DecodeSimulates .longCanonical := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 30#5) < (0x38#64)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .nonCanonical, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longKind, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_longKind : DecodeSimulates .longKind := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 11#5) = (0x2#64)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .listCapacity, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longBytePayload, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_longBytePayload : DecodeSimulates .longBytePayload := by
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
  · refine ⟨.part .bytesCapacity, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_bytesCapacity : DecodeSimulates .bytesCapacity := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2⟩ := live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 15#5) ≤ (t.reg 16#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .short, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .byteSlot, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_byteSlot : DecodeSimulates .byteSlot := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2⟩ := live
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .byteStores, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_byteStores : DecodeSimulates .byteStores := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3,ex4⟩ := live
  have storeKind : t.reg 31#5 = 1#64 := ex4
  constructor
  · constructor
    · decode_sim_memory
      simp only [BitVec.ofNat_eq_ofNat] <;> rfl
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .byteNext, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_byteNext : DecodeSimulates .byteNext := by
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
  · refine ⟨.part .clearRoot, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_listCapacity : DecodeSimulates .listCapacity := by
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
  · by_cases h : (t.reg 15#5) ≤ (t.reg 16#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .short, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .listSlot, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

end Rlp.X86_64
