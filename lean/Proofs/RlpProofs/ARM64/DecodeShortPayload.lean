import RlpProofs.ARM64.DecodeScalar
import RlpProofs.ARM64.DecodeSlot

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

set_option maxRecDepth 16384

def shortDataAt : Kind → Nat | .bytes => 0xa0 | .list => 0xe4

/-- Short payloads start directly after their prefix. For byte strings the
machine also computes the next item position before entering the record store. -/
theorem decode_short_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind)
    (pc : s.pc = base+BitVec.ofNat 64 (shortDataAt k)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 3 ∧ trace = decodeStraight s.pc s.sp (if k = .bytes then 3 else 2) ∧
      t.pc = base+BitVec.ofNat 64 (slotGuardAt k) ∧ t.readReg64 .x15 = s.readReg64 .x7+1 ∧
      (k = .bytes → t.readReg64 .x16 = s.readReg64 .x7+1+s.readReg64 .x13) ∧
      (∀ r : BitVec 5, r ≠ 15#5 → r ≠ 16#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs := by
  have first := scalar_imm (s := s) (ret := ret) (off := shortDataAt k) false 15 7 1
    (by cases k <;> decide) (by cases k <;> decide +kernel) pc mapped live code
  let u := (s.writeReg64 .x15 (s.readReg64 .x7+1)).advancePC
  change ProtectedPrefix P base ret s _ u at first
  have uPC : u.pc = base+BitVec.ofNat 64 (shortDataAt k+4) := by simp [u,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have start : u.readReg64 .x15 = s.readReg64 .x7+1 := by simp [u,Arm64.Reg.x15]
  have saved (r : BitVec 5) (h : r ≠ 15#5) : u.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    change (s.writeReg64 (.gpr 15) _).readReg64 (.gpr r) = _
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [reg_write_gpr,zr,h]
  cases k with
  | list =>
    have atB : u.pc = base+0xe8 := uPC
    have last := unconditional_branch (s := u) (ret := ret) (off := 0xe8) 0xa4
      (by decide) (by decide +kernel) atB mapped live code
    refine ⟨_,_,first.append last,by change (2:Nat) ≤ 3; decide,by simp [pc,shortDataAt,atB,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,start,by simp,fun r h _ => saved r h,rfl,rfl,rfl,rfl⟩
    change u.pc+0xa4 = base+0x18c
    simp [atB,BitVec.add_assoc]
  | bytes =>
    have atAdd : u.pc = base+0xa4 := uPC
    have b := scalar_add (s := u) (ret := ret) (off := 0xa4) 16 15 13
      (by decide) (by decide +kernel) atAdd mapped live code
    let v := addWordResult u 16 15 13
    have vPC : v.pc = base+0xa8 := by simp [v,addWordResult,atAdd,BitVec.add_assoc]
    have last := unconditional_branch (s := v) (ret := ret) (off := 0xa8) 0xbc
      (by decide) (by decide +kernel) vPC mapped live code
    have remains (r : BitVec 5) (h : r ≠ 16#5) : v.readReg64 (.gpr r) = u.readReg64 (.gpr r) := by
      change (u.writeReg64 (.gpr 16) _).readReg64 (.gpr r) = _
      by_cases zr : r = 31#5
      · subst r; rfl
      simp [reg_write_gpr,zr,h]
    refine ⟨_,_,(first.append b).append last,by change (3:Nat) ≤ 3; decide,by simp [pc,shortDataAt,atAdd,vPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,(remains 15 (by decide)).trans start,
      ?_,fun r h j => (remains r j).trans (saved r h),rfl,rfl,rfl,rfl⟩
    · change v.pc+0xbc = base+0x164
      simp [vPC,BitVec.add_assoc]
    · intro _
      change v.readReg64 .x16 = _
      have length : u.readReg64 .x13 = s.readReg64 .x13 := saved 13 (by decide)
      simpa [v,addWordResult,Arm64.Reg.x16] using congrArg₂ (· + ·) start length

end Rlp.ARM64
