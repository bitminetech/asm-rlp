import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The encoder uses these unsigned tests to select the RLP header shape. -/
inductive EncodeDispatch where
  | kind | single | literal | longBytes | longList

def EncodeDispatch.offset : EncodeDispatch → Nat
  | .kind => 0x408
  | .single => 0x418
  | .literal => 0x424
  | .longBytes => 0x434
  | .longList => 0x4a4

def EncodeDispatch.reg : EncodeDispatch → BitVec 5
  | .kind => 2
  | .literal => 5
  | _ => 4

def EncodeDispatch.threshold : EncodeDispatch → BitVec 12
  | .kind | .single => 1
  | .literal => 128
  | .longBytes | .longList => 56

def EncodeDispatch.test : EncodeDispatch → UnsignedTest
  | .kind | .single => .ne
  | .literal | .longBytes => .ge
  | .longList => .gt

def EncodeDispatch.displacement : EncodeDispatch → Addr
  | .kind => 0x94
  | .single => 0x18
  | .literal => 0xc
  | .longBytes => 0x10
  | .longList => 0x10

/-- Each dispatch retires the linked CMP and conditional branch with the
comparison on the live record value. -/
theorem EncodeDispatch.retire (site : EncodeDispatch)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) :
    let next := if site.test.test (s.readReg64 (.gpr site.reg)) (site.threshold.zeroExtend 64)
      then s.pc + 4#64 + site.displacement else s.pc + 8#64
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp]
      ((comparedState s site.reg (.imm site.threshold)).setPC next) := by
  exact compare_branch site.reg (.imm site.threshold) site.test site.displacement
    (by rw [imageBytes_eq]; cases site <;> decide)
    (by cases site <;> decide +kernel) (by cases site <;> decide +kernel)
    pc mapped live code

end Rlp.ARM64
