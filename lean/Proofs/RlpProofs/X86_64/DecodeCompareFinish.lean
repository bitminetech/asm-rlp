import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeSimRules

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

theorem decoder_sim_closeParent : DecodeSimulates .closeParent := by
  intro base s t rel
  obtain ⟨xpc,rpc,mem,fixed,live⟩ := rel
  have hm := mem.symm
  clear mem
  obtain ⟨f_endPos,f_parent,f_root,f_wire,f_table,f_capacity,f_count,f_pos,f_remaining,f_kind⟩ := fixed
  simp only [decodeLive] at live
  obtain ⟨ex0,ex1⟩ := live
  constructor
  · constructor
    · decode_sim_memory <;> simp only [BitVec.ofNat_eq_ofNat] <;> rfl
    · decode_sim_common
    · constructor <;> decode_sim_common
  · refine ⟨.part .outerCheck, ?_, ?_, ?_⟩
    · decode_sim_to
    · decode_sim_to
    · intro cf carry
      clear carry
      decode_sim_to

theorem decoder_sim_outerCheck : DecodeSimulates .outerCheck := by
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
      refine ⟨.part .restoreParent, ?_, ?_, ?_⟩
      · decode_sim_to
      · decode_sim_to
      · intro cf carry
        clear carry
        decode_sim_to

theorem decoder_sim_restoreParent : DecodeSimulates .restoreParent := by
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

theorem decoder_sim_publish : DecodeSimulates .publish := by
  intro base s t rel
  constructor
  · constructor
    · change decodeBytes ((s.mem.writeSize .q (s.regs.get .r9 + (-16#64)) 24#64).writeSize .q
          (s.regs.get .r9 + (-8#64)) (s.regs.get .r11)) =
        (t.mem.write64 (t.reg 14#5 + (-16#64)) 24#64).write64 (t.reg 14#5 + (-8#64)) (t.reg 16#5)
      rw [decodeBytes_writeWord,decodeBytes_writeWord,rel.fixed.table,rel.fixed.count,rel.memory]
    · change [([],RISCV64.addressSpan (s.regs.get .r9 + (-16#64)) 8),
          ([],RISCV64.addressSpan (s.regs.get .r9 + (-8#64)) 8)] =
        [([],RISCV64.addressSpan (t.reg 14#5 + (-16#64)) 8),
          ([],RISCV64.addressSpan (t.reg 14#5 + (-8#64)) 8)]
      rw [rel.fixed.table]
    · exact ⟨rel.fixed.endPos,rel.fixed.parent,rel.fixed.root,rel.fixed.wire,rel.fixed.table,
        rel.fixed.capacity,rel.fixed.count,rel.fixed.pos,rel.fixed.remaining,rel.fixed.kind⟩
  · refine ⟨.exit .ok,?_,?_,fun _ _ => trivial⟩
    · change s.rip+12#64 = base+0x247#64
      rw [rel.atX86,BitVec.add_assoc]; rfl
    · change t.pc+10#64 = 0x1b2#64
      rw [rel.atRV]; rfl

end Rlp.X86_64
