import RlpProofs.RISCV64.Execution
import RlpModels.RISCV64.Generated.Decode
import RlpModels.RISCV64.Generated.Measure
import RlpModels.RISCV64.Generated.EncodeSize
import RlpModels.RISCV64.Generated.Encode

namespace Rlp.RISCV64

open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

theorem Routine.certified (r : Routine) : r.Certified := by
  cases r
  · intro m i profile; exact decodeCertified m profile i
  · intro m i profile; exact measureCertified m profile i
  · intro m i profile; exact encodeSizeCertified m profile i
  · intro m i profile; exact encodeCertified m profile i

#print axioms Routine.certified

end Rlp.RISCV64
