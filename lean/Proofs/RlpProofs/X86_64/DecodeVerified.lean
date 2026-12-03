import RlpProofs.X86_64.DecodeCheckedBlocks
import RlpProofs.X86_64.DecodeRunBody
import RlpProofs.X86_64.DecodeEqual

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem decode_native_body : DecodeBodyProof decoderBodyTrace := by
  intro encoded items off input p a initial prepared entry facts nonempty
  obtain ⟨pc,wire,table,cap,count,cursor,stop,parent,root⟩ := facts.nonempty nonempty
  have tag : DecoderTag prepared p.code.base (encoded.base+BitVec.ofNat 64 off) input items :=
    ⟨pc,wire,table,cap,count,cursor,stop,parent,root⟩
  have stack : prepared.regs.get .rsp = p.stack.base := by
    rw [facts.cursor,decode_stack_pointer entry,BitVec.add_sub_cancel]
  obtain ⟨body,exit,ticks,run⟩ := decoder_scan_execution decoder_all_blocks decoder_all_transitions
    entry facts.wire facts.size tag stack facts.image facts.live nonempty
  exact ⟨body,exit,ticks,⟨run.location,run.image,run.live,run.df,run.sp,
    fun impossible => False.elim (run.exitPath impossible),run.memory,run.answer,run.execute⟩,
    run.initialized,run.traceStack,run.cost⟩

theorem rlp_decode.equal : Expected.rlp_decode := decoder_equal_of_body decode_native_body

end Rlp.X86_64
