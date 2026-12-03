import RlpProofs.ARM64.DecodeScalar
import RlpReference.Decode

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

set_option maxRecDepth 16384

def shortEntry : Kind → Nat | .bytes => 0x6c | .list => 0xc8
def shortBias : Kind → Nat | .bytes => 128 | .list => 192
private def truncDelta : Kind → Addr | .bytes => 0x1a0 | .list => 0x144
private def trailingDelta : Kind → Addr | .bytes => 0x198 | .list => 0x13c

/-- The short-string and short-list checks leave the decoded payload length
in x13. Both detect truncation before testing for excess top-level input. -/
theorem decode_short_extent {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (k : Kind) {n : Nat} (small : n ≤ 55)
    (tag : s.readReg64 .x12 = BitVec.ofNat 64 (shortBias k + n))
    (pc : s.pc = base+BitVec.ofNat 64 (shortEntry k)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 7 ∧
      trace = shortGuardEvents s.pc s.sp (s.readReg64 .x10 != 0) n (s.readReg64 .x11).toNat ∧
      t.pc = (if (s.readReg64 .x11).toNat ≤ n then base+0x214
        else if s.readReg64 .x10 ≠ 0 ∧ n+1 < (s.readReg64 .x11).toNat then base+0x21c
        else base+BitVec.ofNat 64 (shortEntry k+28)) ∧
      t.readReg64 .x13 = BitVec.ofNat 64 n ∧
      (∀ r : BitVec 5, r ≠ 13#5 → r ≠ 14#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs := by
  let imm := BitVec.ofNat 12 (shortBias k)
  have a := scalar_imm (s := s) (ret := ret) (off := shortEntry k) true 13 12 imm
    (by cases k <;> decide) (by cases k <;> decide +kernel) pc mapped live code
  let u := (s.writeReg64 .x13 (s.readReg64 .x12-imm.zeroExtend 64)).advancePC
  change ProtectedPrefix P base ret s _ u at a
  have sub : s.readReg64 .x12-imm.zeroExtend 64 = BitVec.ofNat 64 n := by
    rw [tag, BitVec.ofNat_add]
    have ext : imm.zeroExtend 64 = BitVec.ofNat 64 (shortBias k) := by cases k <;> rfl
    rw [ext,BitVec.add_comm,BitVec.add_sub_cancel]
  have val : u.readReg64 .x13 = BitVec.ofNat 64 n := by simp [u,reg_write_gpr,Arm64.Reg.x13,sub]
  have sn : n < 2^64 := by omega
  have valNat : (u.readReg64 .x13).toNat = n := by rw [val]; simpa using Nat.mod_eq_of_lt sn
  have unchanged (r : BitVec 5) (h : r ≠ 13#5) : u.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    change (s.writeReg64 (.gpr 13) _).readReg64 (.gpr r) = _
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [reg_write_gpr,zr,h]
  have uPC : u.pc = base+BitVec.ofNat 64 (shortEntry k+4) := by simp [u,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have b := compare_branch (s := u) (ret := ret) (off := shortEntry k+4) 13 (.reg 11) .ge (truncDelta k)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) uPC mapped live code
  let vpc := if (s.readReg64 .x11).toNat ≤ n then base+0x214 else base+BitVec.ofNat 64 (shortEntry k+12)
  let v := (comparedState u 13 (.reg 11)).setPC vpc
  have ve : vpc = (if decide ((u.readReg64 .x11).toNat ≤ (u.readReg64 .x13).toNat)
      then u.pc+4+truncDelta k else u.pc+8) := by
    have unchanged11 : u.readReg64 .x11 = s.readReg64 .x11 := unchanged 11 (by decide)
    rw [valNat,unchanged11,uPC]
    by_cases trunc : (s.readReg64 .x11).toNat ≤ n
    all_goals simp only [vpc,trunc,decide_true,decide_false,ite_true,ite_false]
    all_goals cases k <;> simp [shortEntry,truncDelta,BitVec.add_assoc]
  have vb : ProtectedPrefix P base ret u [measureEvent u.pc u.sp,measureEvent (u.pc+4) u.sp] v := by
    dsimp only [v]
    rw [ve]
    exact b
  by_cases trunc : (s.readReg64 .x11).toNat ≤ n
  · exact ⟨v,_,a.append vb,by change (3:Nat) ≤ 7; decide,by simp [shortGuardEvents,trunc,decodeStraight,u],by simp [v,vpc,trunc], val,
      fun r h _ => unchanged r h,rfl,rfl,rfl,rfl⟩
  have vPC : v.pc = base+BitVec.ofNat 64 (shortEntry k+12) := by simp [v,vpc,trunc]
  have c := zero_branch (s := v) (ret := ret) (off := shortEntry k+12) 10 16
    (by cases k <;> decide) (by cases k <;> decide +kernel) vPC mapped live code
  have rootVal : v.readReg64 (.gpr 10) = s.readReg64 .x10 := unchanged 10 (by decide)
  rw [rootVal] at c
  by_cases nested : s.readReg64 .x10 = 0#64
  · rw [if_pos (show s.readReg64 .x10 = 0 from nested)] at c
    refine ⟨_,_,(a.append vb).append c,by change (4:Nat) ≤ 7; decide,by cases k <;> simp [shortGuardEvents,trunc,nested,decodeStraight,pc,u,vPC,shortEntry,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,val,fun r h _ => unchanged r h,rfl,rfl,rfl,rfl⟩
    change v.pc+16 = _
    cases k <;> simp [vPC,shortEntry,trunc,nested,BitVec.ofNat_add,BitVec.add_assoc]
  rw [if_neg (show s.readReg64 .x10 ≠ 0 from nested)] at c
  let w := v.setPC (v.pc+4)
  have wPC : w.pc = base+BitVec.ofNat 64 (shortEntry k+16) := by
    simp [w,vPC,BitVec.ofNat_add,BitVec.add_assoc]
  have d := scalar_imm (s := w) (ret := ret) (off := shortEntry k+16) false 14 13 1
    (by cases k <;> decide) (by cases k <;> decide +kernel) wPC mapped live code
  let x := (w.writeReg64 .x14 (w.readReg64 .x13+1)).advancePC
  change ProtectedPrefix P base ret w _ x at d
  have xPC : x.pc = base+BitVec.ofNat 64 (shortEntry k+20) := by
    simp [x,wPC,BitVec.ofNat_add,BitVec.add_assoc]
  have e := compare_branch (s := x) (ret := ret) (off := shortEntry k+20) 14 (.reg 11) .lt (trailingDelta k)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) xPC mapped live code
  have len : w.readReg64 .x13 = BitVec.ofNat 64 n := val
  have total : (x.readReg64 .x14).toNat = n+1 := by
    change ((w.writeReg64 .x14 _).readReg64 .x14).toNat = _
    simp [reg_write_gpr,Arm64.Reg.x14,len,BitVec.toNat_add,Nat.mod_eq_of_lt sn,Nat.mod_eq_of_lt (show n+1 < 2^64 by omega)] <;> omega
  have kept (r : BitVec 5) (h : r ≠ 14#5) : x.readReg64 (.gpr r) = w.readReg64 (.gpr r) := by
    change (w.writeReg64 (.gpr 14) _).readReg64 (.gpr r) = _
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [reg_write_gpr,zr,h]
  have remain : x.readReg64 .x11 = s.readReg64 .x11 := (kept 11 (by decide)).trans (unchanged 11 (by decide))
  refine ⟨_,_,((((a.append vb).append c).append d).append e),by change (7:Nat) ≤ 7; decide,by cases k <;> simp [shortGuardEvents,trunc,nested,decodeStraight,u,uPC,vPC,wPC,xPC,pc,shortEntry,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,(kept 13 (by decide)).trans len,
    fun r h h' => (kept r h').trans (unchanged r h),rfl,rfl,rfl,rfl⟩
  change (if decide ((x.readReg64 .x14).toNat < (x.readReg64 .x11).toNat) then
    x.pc+4+trailingDelta k else x.pc+8) = _
  rw [total,remain,xPC]
  by_cases trailing : n+1 < (s.readReg64 .x11).toNat
  all_goals simp only [trunc,nested,trailing,not_false_eq_true,true_and,decide_true,decide_false,ite_true,ite_false]
  all_goals cases k <;> simp [shortEntry,trailingDelta,BitVec.add_assoc,nested]

end Rlp.ARM64
