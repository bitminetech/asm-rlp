import RlpProofs.RISCV64.Target

namespace Rlp.RISCV64.Expected

abbrev rlp_decode := Rlp.Baseline.Equal Rlp.RISCV64.target .decode
abbrev rlp_measure := Rlp.Baseline.Equal Rlp.RISCV64.target .measure
abbrev rlp_encode_size := Rlp.Baseline.Equal Rlp.RISCV64.target .encodeSize
abbrev rlp_encode := Rlp.Baseline.Equal Rlp.RISCV64.target .encode

end Rlp.RISCV64.Expected
