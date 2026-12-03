import RlpProofs.ARM64.EncodeEmitByte
import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The four sites that form a prefix byte in a GPR immediately before
writing it through the output cursor. -/
inductive EncodePrefixSite where
  | shortBytes | longBytes | shortList | longList

def EncodePrefixSite.offset : EncodePrefixSite → Nat
  | .shortBytes => 0x43c
  | .longBytes => 0x458
  | .shortList => 0x4ac
  | .longList => 0x4e0

def EncodePrefixSite.source : EncodePrefixSite → BitVec 5
  | .shortBytes | .shortList => 4
  | .longBytes | .longList => 5

def EncodePrefixSite.dest : EncodePrefixSite → BitVec 5
  | .shortBytes | .shortList => 5
  | .longBytes => 6
  | .longList => 7

def EncodePrefixSite.bias : EncodePrefixSite → BitVec 12
  | .shortBytes => 0x80
  | .longBytes => 0xb7
  | .shortList => 0xbf
  | .longList => 0xf7

/-- Retire the native ADD and post-index STRB with the exact prefix value.
For short lists the source is the measured length, including its one-byte header. -/
theorem EncodePrefixSite.retire (site : EncodePrefixSite)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (write : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (grant : P (s.readReg64 .x11)) :
    let value := s.readReg64 (.gpr site.source) + site.bias.zeroExtend 64
    let formed := (s.writeReg64 (.gpr site.dest) value).advancePC
    let cursor := s.readReg64 .x11
    let after := ((formed.setMem (s.mem.write8 cursor (value.truncate 8))).writeReg64 .x11
      (cursor + 1#64)).advancePC
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp, encodeByteEvent (s.pc + 4#64) s.sp cursor] after ∧
      (program base).CodeLoaded after.mem ∧ after.mem.read8 cursor = value.truncate 8 := by
  let value := s.readReg64 (.gpr site.source) + site.bias.zeroExtend 64
  let formed := (s.writeReg64 (.gpr site.dest) value).advancePC
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] formed :=
    scalar_imm false site.dest site.source site.bias
      (by rw [imageBytes_eq]; cases site <;> decide) (by cases site <;> decide +kernel)
      pc mapped live code
  have atStore : formed.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    simp [formed, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have cursor : formed.readReg64 .x11 = s.readReg64 .x11 := by
    cases site <;> simp [formed, dest, Arm64.Reg.x11]
  have generated : formed.readReg64 (.gpr site.dest) = value := by
    cases site <;> simp [formed, dest]
  obtain ⟨store, stillLoaded, byte⟩ := encode_emit_byte (s := formed) (ret := ret) site.dest
    (by rw [imageBytes_eq]; cases site <;> decide) (by cases site <;> decide +kernel)
    atStore (by exact mapped) (by exact live) code (by rwa [cursor]) (by rwa [cursor])
  simp only [cursor, generated] at store stillLoaded byte
  exact ⟨head.append store, stillLoaded, byte⟩

end Rlp.ARM64
