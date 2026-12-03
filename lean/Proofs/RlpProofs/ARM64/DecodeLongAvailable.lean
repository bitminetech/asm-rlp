import RlpProofs.ARM64.DecodeScalar

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- The two subtractions after the header checks compute a nonwrapping
natural-number payload budget. -/
theorem decode_long_available {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x138) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (room : (s.readReg64 .x14).toNat+1 ≤ (s.readReg64 .x11).toNat) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 2 ∧ trace = decodeStraight (base+0x138) s.sp 2 ∧ t.pc = base+0x140 ∧
      (t.readReg64 .x16).toNat = (s.readReg64 .x11).toNat-1-(s.readReg64 .x14).toNat ∧
      (∀ r : BitVec 5, r ≠ 16#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  have a := scalar_imm (s := s) (ret := ret) (off := 0x138) true 16 11 1
    (by decide) (by decide +kernel) pc mapped live code
  let u := (s.writeReg64 .x16 (s.readReg64 .x11-1)).advancePC
  change ProtectedPrefix P base ret s _ u at a
  have uPC : u.pc = base+0x13c := by simp [u,pc,BitVec.add_assoc]
  let op := Arm64.Instr.addSubShift .W64 .SUB .x16 .x16 .x14 .LSL 0
  have site : imageInstruction 0x13c = some op := by decide +kernel
  let v := (u.writeReg64 .x16 (u.readReg64 .x16-u.readReg64 .x14)).advancePC
  have step : Arm64.Step (program base) u v := by
    have fetched := step_loaded (by decide) site uPC mapped live
    simpa [v,op,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.evalAddSub,Arm64.State.readReg,
      Arm64.State.writeReg,Arm64.shiftVal,Arm64.shift64,addWithCarry64_sub] using fetched
  have last := ProtectedRetirement.of_step (s := u) (t := v) (by decide) site uPC mapped live live step rfl
    (fetch_protected code (by decide) uPC) (by simp [ProtectedAccesses,dataAccesses,op])
  have b : ProtectedPrefix P base ret u [measureEvent u.pc u.sp] v := .next last rfl (.empty _)
  refine ⟨v,_,a.append b,rfl,by simp [pc,uPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,by simp [v,uPC,BitVec.add_assoc],?_,?_,rfl,rfl,rfl,rfl⟩
  · have mathSub (x y : Addr) (hy : y.toNat ≤ x.toNat) : (x-y).toNat = x.toNat-y.toNat := by
      rw [BitVec.toNat_sub]
      have xl := x.isLt
      have yl := y.isLt
      rw [show 2^64-y.toNat+x.toNat = 2^64+(x.toNat-y.toNat) by omega]
      simp <;> omega
    have one : (s.readReg64 .x11-1).toNat = (s.readReg64 .x11).toNat-1 := mathSub _ _ (by change 1 ≤ _; omega)
    have val : v.readReg64 .x16 = s.readReg64 .x11-1-s.readReg64 .x14 := by
      simp [v,u,Arm64.Reg.x14,Arm64.Reg.x16]
    rw [val,mathSub _ _ (by rw [one]; omega),one]
  · intro r h
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [v,u,Arm64.Reg.x16,reg_write_gpr,h,zr]

end Rlp.ARM64
