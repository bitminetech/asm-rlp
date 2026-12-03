import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The back edge advances exactly one preorder record and leaves the
payload cursor and memory available for the next iteration. -/
theorem encode_record_next {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x4fc#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp]
      ((s.writeReg64 .x16 (s.readReg64 .x16 + 1#64)).setPC (base + 0x3f8#64)) := by
  let bumped := s.writeReg64 .x16 (s.readReg64 .x16 + 1#64)
  let before := bumped.advancePC
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] before :=
    scalar_imm false 16 16 1#12 (by rw [imageBytes_eq]; decide)
      (by decide +kernel) pc mapped live code
  have here : before.pc = base + 0x500#64 := by
    simp [before, bumped, pc, BitVec.add_assoc]
  have second := unconditional_branch (s := before) (ret := ret) (-264#64)
    (by rw [imageBytes_eq]; decide) (by decide +kernel) here (by exact mapped) (by exact live) code
  have target : before.pc + (-264#64) = base + 0x3f8#64 := by
    rw [here, BitVec.add_assoc]
    rfl
  rw [target] at second
  exact first.append second

end Rlp.ARM64
