import RlpProofs.ARM64.DecodeScalar

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- The common long decoder first checks room for the entire length field.
It reads the first length byte only after that check and rejects leading zero. -/
theorem decode_long_guard {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0xf4) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base)
    (grant : (s.readReg64 .x14).toNat < (s.readReg64 .x11).toNat →
      s.mem.canRead (s.readReg64 .x2+(s.readReg64 .x7+1)) 1 = true ∧ P (s.readReg64 .x2+(s.readReg64 .x7+1))) :
    let width := (s.readReg64 .x14).toNat
    let remain := (s.readReg64 .x11).toNat
    let addr := s.readReg64 .x2+(s.readReg64 .x7+1)
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 5 ∧ trace = longGuardEvents base s.sp addr width remain ∧
      t.pc = (if remain ≤ width then base+0x214 else if s.mem.read8 addr = 0 then base+0x22c else base+0x108) ∧
      (width < remain → t.readReg64 .x15 = s.readReg64 .x7+1) ∧
      (∀ r : BitVec 5, r ≠ 15#5 → r ≠ 16#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  let addr := s.readReg64 .x2+(s.readReg64 .x7+1)
  have a := compare_branch (s := s) (ret := ret) (off := 0xf4) 14 (.reg 11) .ge 0x11c
    (by decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  let u := (comparedState s 14 (.reg 11)).setPC (if decide ((s.readReg64 .x11).toNat ≤ (s.readReg64 .x14).toNat)
    then s.pc+4+0x11c else s.pc+8)
  change ProtectedPrefix P base ret s _ u at a
  by_cases chopped : (s.readReg64 .x11).toNat ≤ (s.readReg64 .x14).toNat
  · exact ⟨u,_,a,by change (2:Nat) ≤ 5; decide,by simp [longGuardEvents,chopped,pc,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,by simp [u,chopped,pc,BitVec.add_assoc],by intro h; omega,
      fun _ _ _ => rfl,rfl,rfl,rfl,rfl⟩
  have uPC : u.pc = base+0xfc := by simp [u,chopped,pc,BitVec.add_assoc]
  have b := scalar_imm (s := u) (ret := ret) (off := 0xfc) false 15 7 1
    (by decide) (by decide +kernel) uPC mapped live code
  let v := (u.writeReg64 .x15 (s.readReg64 .x7+1)).advancePC
  change ProtectedPrefix P base ret u _ v at b
  have vPC : v.pc = base+0x100 := by simp [v,uPC,BitVec.add_assoc]
  have v15 : v.readReg64 .x15 = s.readReg64 .x7+1 := by simp [v,Arm64.Reg.x15]
  have v2 : v.readReg64 .x2 = s.readReg64 .x2 := by simp [v,u,comparedState,Arm64.Reg.x15,Arm64.Reg.x2]
  have atByte : v.readReg64 (.gpr 2)+v.readReg64 (.gpr 15) = addr := by
    change v.readReg64 .x2+v.readReg64 .x15 = _
    rw [v15,v2]
  have acc := grant (Nat.lt_of_not_ge chopped)
  have c := scalar_byte (s := v) (ret := ret) (off := 0x100) 16 2 15 (by decide)
    (by decide +kernel) vPC mapped live code (atByte ▸ acc.1) (atByte ▸ acc.2)
  dsimp only at c
  rw [atByte] at c
  let w := (v.writeReg64 .x16 ((s.mem.read8 addr).zeroExtend 64)).advancePC
  change ProtectedPrefix P base ret v _ w at c
  have wPC : w.pc = base+0x104 := by simp [w,vPC,BitVec.add_assoc]
  have d := zero_branch (s := w) (ret := ret) (off := 0x104) 16 0x128 (by decide)
    (by decide +kernel) wPC mapped live code
  have w16 : w.readReg64 (.gpr 16) = (s.mem.read8 addr).zeroExtend 64 := by simp [w,Arm64.Reg.x16]
  have z : w.readReg64 (.gpr 16) = 0 ↔ s.mem.read8 addr = 0 := by
    rw [w16]
    constructor
    · intro zero; exact BitVec.eq_of_toNat_eq (by
        have eq := congrArg BitVec.toNat zero
        have small := (s.mem.read8 addr).isLt
        simpa [BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show (s.mem.read8 addr).toNat < 18446744073709551616 by omega)] using eq)
    · rintro h; rw [h]; rfl
  have saved (r dst : BitVec 5) (q : Arm64.State) (x : Addr) (different : r ≠ dst) :
      (q.writeReg64 (.gpr dst) x).readReg64 (.gpr r) = q.readReg64 (.gpr r) := by
    by_cases zr : r = 31#5
    · subst r; rfl
    by_cases sink : dst = 31#5
    · subst dst; rfl
    simp [reg_write_gpr,zr,sink,different]
  refine ⟨_,_,((a.append b).append c).append d,by change (5:Nat) ≤ 5; decide,by simp [longGuardEvents,chopped,pc,uPC,vPC,wPC,addr,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,
    fun _ => (saved 15 16 v _ (by decide)).trans v15,
    fun r h1 h2 => (saved r 16 v _ h2).trans (saved r 15 u _ h1),rfl,rfl,rfl,rfl⟩
  change (if w.readReg64 (.gpr 16) = 0 then w.pc+0x128 else w.pc+4) =
    (if (s.readReg64 .x11).toNat ≤ (s.readReg64 .x14).toNat then _ else if s.mem.read8 addr = 0 then _ else _)
  simp only [z,if_neg chopped,wPC]
  split <;> simp [BitVec.add_assoc]

end Rlp.ARM64
