import RlpProofs.ARM64.DecodeCloseGuard

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- Inner close-loop test reached both from a record store and after recovering
a containing list. It returns to the header parser exactly at unequal offsets. -/
theorem decode_close_test {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x1b8) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t, ProtectedPrefix P base ret s [measureEvent s.pc s.sp,measureEvent (s.pc+4) s.sp] t ∧
      t.pc = (if s.readReg64 .x7 = s.readReg64 .x8 then base+0x1c0 else base+0x38) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  have branch := compare_branch (ret := ret) (off := 0x1b8) 7 (.reg 8) .ne (-0x184)
    (by decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  refine ⟨_,branch,?_,rfl,rfl,rfl,rfl,rfl⟩
  change (if !(s.readReg64 .x7 == s.readReg64 .x8) then s.pc+4+(-0x184) else s.pc+8) = _
  by_cases eq : s.readReg64 .x7 = s.readReg64 .x8
  · simp [eq,pc,BitVec.add_assoc]
  · simp [eq,pc,BitVec.add_assoc]

/-- After the first record, every subsequent wire header is parsed as nested.
Closing the last open list jumps directly to the publishing epilogue. -/
theorem decode_clear_root {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x1b4) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let t := (s.writeReg64 .x10 0).advancePC
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] t ∧ t.pc = base+0x1b8 ∧
      t.readReg64 .x10 = 0 ∧ ∀ r : BitVec 5, r ≠ 10 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  let i := Arm64.Instr.moveWide .W64 .MOVZ .x10 0 0
  let t := (s.writeReg64 .x10 0).advancePC
  have site : imageInstruction 0x1b4 = some i := by decide +kernel
  have h := step_loaded (by decide) site pc mapped live
  have step : Arm64.Step (program base) s t := by
    simpa [i,t,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.State.writeReg] using h
  have check := ProtectedRetirement.of_step (s := s) (t := t) (by decide) site pc mapped live live step rfl
    (fetch_protected code (by decide) pc) (by simp [ProtectedAccesses,dataAccesses,i])
  refine ⟨.next check rfl (.empty _),by simp [pc,BitVec.add_assoc],by simp [Arm64.Reg.x10],?_⟩
  intro r diff
  have neq : r ≠ 10#5 := diff
  by_cases zr : r = 31#5
  · subst r; simp [Arm64.State.readReg64]
  · simp [Arm64.Reg.x10,reg_write_gpr,neq,zr]

end Rlp.ARM64
