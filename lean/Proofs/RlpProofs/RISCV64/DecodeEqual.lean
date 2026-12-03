import RlpProofs.RISCV64.DecodeScheduled
import RlpProofs.RISCV64.DecodeEqualFields

namespace Rlp.RISCV64

/-- The linked RV64 RLP decoder satisfies the shared baseline for every
    admitted input, output capacity and preserving schedule. -/
theorem rlp_decode.equal : Expected.rlp_decode := decode_equal_fields decode_scheduled

#print axioms rlp_decode.equal
end Rlp.RISCV64
