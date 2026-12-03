import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_leadingLengthByte : DecodeSimulates .leadingLengthByte := by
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
  · by_cases h : ((t.mem.read8 (((((t.reg 12#5) + (t.reg 17#5)) + 0x1#64)))).zeroExtend 64) = 0#64
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .nonCanonical, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .lengthStart, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_lengthStart : DecodeSimulates .lengthStart := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  have startDigits : t.reg 12#5 + (t.reg 17#5 + 1#64) = t.reg 10#5 := by simpa only [f_wire,ex2] using ex3
  have endDigits := congrArg (fun z => z+t.reg 31#5) startDigits
  simp only [BitVec.add_assoc] at endDigits
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .lengthDigit, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_lengthDigit : DecodeSimulates .lengthDigit := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3,ex4,ex5⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex1
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (((t.reg 10#5) + 0x1#64)) ≠ (t.reg 29#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .lengthDigit, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longRoot, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_longRoot : DecodeSimulates .longRoot := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 7#5) = 0#64
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .payloadExtent, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .rootCanonical, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_rootCanonical : DecodeSimulates .rootCanonical := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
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
      refine ⟨.part .payloadExtent, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_payloadExtent : DecodeSimulates .payloadExtent := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : ((((t.reg 28#5) - (t.reg 31#5)) + (-0x1#64))) < (t.reg 30#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .truncated, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .exactExtent, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        have value : cf = decide (t.reg 30#5 < t.reg 28#5 - t.reg 31#5 + (-1#64)) := by
          have bound : (decoderEffect .payloadExtent s).below = some (decide (s.regs.get .r14 < s.regs.get .r13-1#64-s.regs.get .r15)) := rfl
          simpa only [ex1,f_remaining,ex2,decode_sub_width] using carry _ bound
        have extent : (!cf) = decide (t.reg 30#5 = t.reg 28#5 - t.reg 31#5 + (-1#64)) := by
          rw [value]
          exact decode_extent_eq (by simpa using h)
        clear value
        clear carry
        decode_sim_to

theorem decoder_sim_exactExtent : DecodeSimulates .exactExtent := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1,ex2,ex3⟩ := live
  have narrow_rsi : Value.trunc .d (t.reg 11#5) = t.reg 11#5 := by simpa only [f_kind] using ex0
  constructor
  · constructor
    · decode_sim_memory
    · decode_sim_common
    · constructor <;> decode_sim_common
  · by_cases h : (t.reg 30#5) = (t.reg 10#5)
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longCanonical, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longTrailing, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_longTrailing : DecodeSimulates .longTrailing := by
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
  · by_cases h : (t.reg 7#5) ≠ 0#64
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.exit .trailing, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to
    · simp [hm,BitVec.add_assoc] at h
      refine ⟨.part .longCanonical, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

end Rlp.X86_64
