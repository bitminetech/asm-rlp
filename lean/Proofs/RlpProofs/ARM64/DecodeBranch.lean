import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- A fetched CBZ observes only the instruction address and stack pointer.
The decoded displacement selects the destination in the original image. -/
theorem zero_branch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (r : BitVec 5) (delta : Addr) (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.cbz .W64 false (.gpr r) delta))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp]
      (s.setPC (if s.readReg64 (.gpr r) = 0 then s.pc+delta else s.pc+4)) := by
  have bound : imageBytes < 2^64 := by decide
  let out := s.setPC (if s.readReg64 (.gpr r) = 0 then s.pc+delta else s.pc+4)
  have step : Arm64.Step (program base) s out := by
    have h := step_loaded (by omega) site pc mapped live
    change Arm64.Step _ s (if (s.readReg64 (.gpr r) == 0) then s.setPC (s.pc+delta) else s.advancePC) at h
    by_cases zero : s.readReg64 (.gpr r) = 0#64
    · simpa [out,zero] using h
    · simpa [out,zero,beq_eq_false_iff_ne.mpr zero] using h
  have check := ProtectedRetirement.of_step (s := s) (t := out) (by omega) site pc mapped live live
    step rfl (fetch_protected code inside pc) (by simp [ProtectedAccesses,dataAccesses])
  exact .next check rfl (.empty _)

theorem unconditional_branch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (delta : Addr) (inside : off+4 ≤ imageBytes) (site : imageInstruction off = some (.b delta))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (s.setPC (s.pc+delta)) := by
  have bound : imageBytes < 2^64 := by decide
  have step : Arm64.Step (program base) s (s.setPC (s.pc+delta)) := step_loaded (by omega) site pc mapped live
  have check := ProtectedRetirement.of_step (s := s) (t := s.setPC (s.pc+delta)) (by omega)
    site pc mapped live live step rfl (fetch_protected code inside pc) (by simp [ProtectedAccesses,dataAccesses])
  exact .next check rfl (.empty _)

end Rlp.ARM64
