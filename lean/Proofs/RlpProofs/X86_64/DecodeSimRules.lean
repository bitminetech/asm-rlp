import RlpProofs.X86_64.DecodeBlockCheck
import RlpProofs.X86_64.DecodeComparison

namespace Rlp.X86_64
open X86
open Rlp.RISCV64 (DecodePart DecodeExit)
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

macro "decode_sim_memory" : tactic => `(tactic|
  (simp only [decoderEffect,DecodePart.summary]
   all_goals simp only [decodeBytes_writeWord,decodeBytes_readWord,decodeBytes_read,BitVec.add_assoc, *]))

macro "decode_sim_common" : tactic => `(tactic|
  (simp [decoderEffect,DecodePart.summary,DecodeMark.transfers,decode_read_transfer,decode_write_transfer,
    decodeSiteTransfers,decodeRegValue,RISCV64.decodeRegister,decodeBytes_writeWord,decodeBytes_readWord,
    decode_put_digit,decode_byte_trunc32,Value.writeView,BitVec.add_assoc, *] <;> try rfl))

macro "decode_sim_to" : tactic => `(tactic|
  (simp [decoderEffect,DecodePart.summary,decodeLive,DecodePoint.x86Offset,DecodePoint.rvOffset,
     DecodePart.offset,DecodeExit.offset,decodeRegValue,RISCV64.decodeRegister,decodeBytes_readWord,
     decode_rv_ge,decode_rv_lt,decode_rv_eq,decode_rv_ne,decode_put_digit,decode_byte_trunc32,
     decode_carry_above,decode_sub_width,decode_leading_width,BitVec.add_assoc, *] <;> first | rfl | ac_rfl | skip))

end Rlp.X86_64
