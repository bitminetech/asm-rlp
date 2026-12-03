import RlpProofs.ARM64.EncodeListSearch

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 8192 in
/-- The failed candidate test increases the live candidate width by one
and jumps back to the native width-inference loop head. -/
theorem encode_list_advance {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x4d8#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let grew := s.writeReg64 .x5 (s.readReg64 .x5 + 1#64)
    let after := grew.setPC (base + 0x4bc#64)
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp] after ∧
      after.readReg64 .x5 = s.readReg64 .x5 + 1#64 ∧ after.readReg64 .x4 = s.readReg64 .x4 := by
  let grew := s.writeReg64 .x5 (s.readReg64 .x5 + 1#64)
  let next := grew.advancePC
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] next :=
    scalar_imm false 5 5 1#12 (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped live code
  have here : next.pc = base + 0x4dc#64 := by simp [next, grew, pc, BitVec.add_assoc]
  have second := unconditional_branch (s := next) (ret := ret) (-32#64)
    (by rw [imageBytes_eq]; decide) (by decide +kernel) here (by exact mapped) (by exact live) code
  have target : next.pc + (-32#64) = base + 0x4bc#64 := by rw [here, BitVec.add_assoc]; rfl
  rw [target] at second
  refine ⟨first.append second, ?_, ?_⟩
  · change grew.readReg64 .x5 = _
    simp [grew, Arm64.Reg.x5]
  · change grew.readReg64 .x4 = _
    simp [grew, Arm64.Reg.x4, Arm64.Reg.x5]

end Rlp.ARM64
