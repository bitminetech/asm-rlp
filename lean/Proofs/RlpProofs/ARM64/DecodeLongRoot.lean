import RlpProofs.ARM64.DecodeScalar

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- At the root a short payload in long form is rejected before checking its
declared extent. Nested items continue to the extent check first. -/
theorem decode_long_root {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x128) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 4 ∧ trace = decodeStraight (base+0x128) s.sp (if s.readReg64 .x10 = 0#64 then 2 else 4) ∧
      t.pc = (if s.readReg64 .x10 ≠ 0 ∧ (s.readReg64 .x13).toNat < 56 then base+0x22c else base+0x138) ∧
      t.readReg64 .x15 = s.readReg64 .x15+s.readReg64 .x14 ∧
      (∀ r : BitVec 5, r ≠ 15#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  have a := scalar_add (s := s) (ret := ret) (off := 0x128) 15 15 14
    (by decide) (by decide +kernel) pc mapped live code
  let u := addWordResult s 15 15 14
  have uPC : u.pc = base+0x12c := by simp [u,addWordResult,pc,BitVec.add_assoc]
  have b := zero_branch (s := u) (ret := ret) (off := 0x12c) 10 12 (by decide) (by decide +kernel) uPC mapped live code
  have saved (r : BitVec 5) (h : r ≠ 15#5) : u.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [u,addWordResult,reg_write_gpr,zr,h]
  have value : u.readReg64 .x15 = s.readReg64 .x15+s.readReg64 .x14 := by simp [u,addWordResult,Arm64.Reg.x15,Arm64.Reg.x14]
  rw [saved 10 (by decide)] at b
  by_cases nested : s.readReg64 .x10 = 0
  · rw [if_pos (show s.readReg64 (.gpr 10) = 0 from nested)] at b
    refine ⟨_,_,a.append b,by change (2:Nat) ≤ 4; decide,by simp [show s.readReg64 .x10 = 0#64 from nested,pc,uPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,value,saved,rfl,rfl,rfl,rfl⟩
    change u.pc+12 = _
    have h : s.readReg64 .x10 = 0#64 := nested
    simp [uPC,h,BitVec.add_assoc]
  rw [if_neg (show s.readReg64 (.gpr 10) ≠ 0 from nested)] at b
  let v := u.setPC (u.pc+4)
  have vPC : v.pc = base+0x130 := by simp [v,uPC,BitVec.add_assoc]
  have c := compare_branch (s := v) (ret := ret) (off := 0x130) 13 (.imm 56) .lt 0xf8
    (by decide) (by decide +kernel) (by decide +kernel) vPC mapped live code
  refine ⟨_,_,(a.append b).append c,by change (4:Nat) ≤ 4; decide,by simp [show s.readReg64 .x10 ≠ 0#64 from nested,pc,uPC,vPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,value,saved,rfl,rfl,rfl,rfl⟩
  change (if decide ((v.readReg64 .x13).toNat < 56) then v.pc+4+0xf8 else v.pc+8) = _
  have v13 : v.readReg64 .x13 = s.readReg64 .x13 := saved 13 (by decide)
  rw [v13,vPC]
  by_cases small : (s.readReg64 .x13).toNat < 56
  all_goals simp [nested,show s.readReg64 .x10 ≠ 0#64 from nested,small,BitVec.add_assoc]

end Rlp.ARM64
