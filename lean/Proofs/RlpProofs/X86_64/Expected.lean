import RlpProofs.X86_64.Target

namespace Rlp.X86_64.Expected

abbrev rlp_decode := Rlp.Baseline.Equal Rlp.X86_64.target .decode
abbrev rlp_measure := Rlp.Baseline.Equal Rlp.X86_64.target .measure
abbrev rlp_encode_size := Rlp.Baseline.Equal Rlp.X86_64.target .encodeSize
abbrev rlp_encode := Rlp.Baseline.Equal Rlp.X86_64.target .encode

end Rlp.X86_64.Expected
