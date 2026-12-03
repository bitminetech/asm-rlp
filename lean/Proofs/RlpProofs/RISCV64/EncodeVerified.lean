import RlpProofs.RISCV64.EncodeTraceProof

namespace Rlp.RISCV64

theorem rlp_encode.equal : Expected.rlp_encode :=
  encode_equal_from_trace encode_trace_proof

#print axioms rlp_encode.equal

end Rlp.RISCV64
