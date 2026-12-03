import RlpProofs.ARM64.Native

namespace Rlp.ARM64.Expected

abbrev rlp_decode := Rlp.Baseline.Equal Rlp.ARM64.target .decode
abbrev rlp_measure := Rlp.Baseline.Equal Rlp.ARM64.target .measure
abbrev rlp_encode_size := Rlp.Baseline.Equal Rlp.ARM64.target .encodeSize
abbrev rlp_encode := Rlp.Baseline.Equal Rlp.ARM64.target .encode

end Rlp.ARM64.Expected
