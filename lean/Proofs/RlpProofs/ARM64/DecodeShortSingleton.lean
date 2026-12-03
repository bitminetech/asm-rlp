import RlpProofs.ARM64.DecodeScalar

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- Only a one-byte short string inspects its payload. A prefixed byte below
0x80 is noncanonical. Other short strings reach the shared payload path. -/
theorem decode_short_singleton {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x88) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (access : s.readReg64 .x13 = 1 →
      s.mem.canRead (s.readReg64 .x2+(s.readReg64 .x7+1)) 1 = true ∧ P (s.readReg64 .x2+(s.readReg64 .x7+1))) :
    let address := s.readReg64 .x2+(s.readReg64 .x7+1)
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 6 ∧ trace = singletonEvents base s.sp address (s.readReg64 .x13 == 1) ∧
      t.pc = (if s.readReg64 .x13 = 1 ∧ (s.mem.read8 address).toNat < 128 then base+0x22c else base+0xa0) ∧
      (∀ r : BitVec 5, r ≠ 14#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  let addr := s.readReg64 .x2+(s.readReg64 .x7+1)
  have a := compare_branch (s := s) (ret := ret) (off := 0x88) 13 (.imm 1) .ne 0x14
    (by decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  let u := (comparedState s 13 (.imm 1)).setPC
    (if UnsignedTest.ne.test (s.readReg64 .x13) (1#64) then s.pc+4+0x14 else s.pc+8)
  change ProtectedPrefix P base ret s _ u at a
  by_cases one : s.readReg64 .x13 = 1#64
  case neg =>
    refine ⟨u,_,a,by change (2:Nat) ≤ 6; decide,by simp [singletonEvents,one,decodeStraight,pc],?_,fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
    simp [u,UnsignedTest.test,one,pc,BitVec.add_assoc]
  have uPC : u.pc = base+0x90 := by simp [u,UnsignedTest.test,one,pc,BitVec.add_assoc]
  have b := scalar_imm (s := u) (ret := ret) (off := 0x90) false 14 7 1
    (by decide) (by decide +kernel) uPC mapped live code
  let v := (u.writeReg64 .x14 (s.readReg64 .x7+1)).advancePC
  change ProtectedPrefix P base ret u _ v at b
  have vPC : v.pc = base+0x94 := by simp [v,uPC,BitVec.add_assoc]
  have v14 : v.readReg64 .x14 = s.readReg64 .x7+1 := by simp [v,Arm64.Reg.x14]
  have pointer : v.readReg64 .x2 = s.readReg64 .x2 := by simp [v,u,comparedState,Arm64.Reg.x14,Arm64.Reg.x2]
  have addrV : v.readReg64 (.gpr 2)+v.readReg64 (.gpr 14) = addr := by change v.readReg64 .x2+v.readReg64 .x14 = _; rw [v14,pointer]
  have grants := access one
  have loader := scalar_byte (s := v) (ret := ret) (off := 0x94) 14 2 14 (by decide)
    (by decide +kernel) vPC mapped live code (addrV ▸ grants.1) (addrV ▸ grants.2)
  let w := (v.writeReg64 .x14 ((s.mem.read8 addr).zeroExtend 64)).advancePC
  dsimp only at loader
  rw [addrV] at loader
  change ProtectedPrefix P base ret v _ w at loader
  have wPC : w.pc = base+0x98 := by simp [w,vPC,BitVec.add_assoc]
  have d := compare_branch (s := w) (ret := ret) (off := 0x98) 14 (.imm 128) .lt 0x190
    (by decide) (by decide +kernel) (by decide +kernel) wPC mapped live code
  have value : (w.readReg64 .x14).toNat = (s.mem.read8 addr).toNat := by
    have small := (s.mem.read8 addr).isLt
    simp [w,Arm64.Reg.x14,BitVec.toNat_setWidth] <;> omega
  refine ⟨_,_,((a.append b).append loader).append d,by change (6:Nat) ≤ 6; decide,by simp [singletonEvents,one,decodeStraight,pc,uPC,vPC,wPC,addr,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,?_,rfl,rfl,rfl,rfl⟩
  · change (if decide ((w.readReg64 .x14).toNat < 128) then w.pc+4+0x190 else w.pc+8) = _
    change (if decide ((w.readReg64 .x14).toNat < 128) then w.pc+4+0x190 else w.pc+8) =
      (if s.readReg64 .x13 = 1 ∧ (s.mem.read8 addr).toNat < 128 then _ else _)
    rw [value,wPC]
    by_cases low : (s.mem.read8 addr).toNat < 128
    all_goals simp [low,one,BitVec.add_assoc]
  · intro r h
    change (v.writeReg64 (.gpr 14) _).readReg64 (.gpr r) = _
    by_cases zr : r = 31#5
    · subst r; rfl
    have intact (q : Arm64.State) (value : Addr) :
        (q.writeReg64 (.gpr 14) value).readReg64 (.gpr r) = q.readReg64 (.gpr r) := by
      simp [reg_write_gpr,zr,h]
    exact (intact v _).trans (intact u _)

end Rlp.ARM64
