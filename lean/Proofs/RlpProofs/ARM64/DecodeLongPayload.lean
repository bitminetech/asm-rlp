import RlpProofs.ARM64.DecodeShortHeader

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384

/-- The final canonicality check applies to nested and root items alike.
It dispatches both kinds into their real record writers. -/
theorem decode_long_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind) (start n : Nat)
    (pc : s.pc = base+0x150) (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) (kind : s.readReg64 .x17 = if k = .bytes then 1 else 2)
    (offset : s.readReg64 .x15 = BitVec.ofNat 64 start) (length : (s.readReg64 .x13).toNat = n) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 5 ∧ trace = longPayloadEvents base s.sp k n ∧
      DecodedHead base t (if n < 56 then .error .nonCanonical else .item k start n) ∧ HeaderPreserved s t := by
  have a := compare_branch (s := s) (ret := ret) (off := 0x150) 13 (.imm 56) .lt 0xd8
    (by decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  let u := (comparedState s 13 (.imm 56)).setPC (if decide ((s.readReg64 .x13).toNat < 56)
    then s.pc+4+0xd8 else s.pc+8)
  change ProtectedPrefix P base ret s _ u at a
  by_cases short : n < 56
  · rw [if_pos short]
    refine ⟨u,_,a,by change (2:Nat) ≤ 5; decide,by simp [longPayloadEvents,short,pc,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩⟩
    change u.pc = base+0x22c
    simp [u,length,short,pc,BitVec.add_assoc]
  rw [if_neg short]
  have uPC : u.pc = base+0x158 := by simp [u,length,short,pc,BitVec.add_assoc]
  have b := compare_branch (s := u) (ret := ret) (off := 0x158) 17 (.imm 2) .eq 0x30
    (by decide) (by decide +kernel) (by decide +kernel) uPC mapped live code
  let v := (comparedState u 17 (.imm 2)).setPC (if u.readReg64 .x17 == 2 then u.pc+4+0x30 else u.pc+8)
  change ProtectedPrefix P base ret u _ v at b
  have u17 : u.readReg64 .x17 = s.readReg64 .x17 := rfl
  have val : s.readReg64 .x13 = BitVec.ofNat 64 n := by rw [←length]; simp
  cases k with
  | list =>
    have branch : v.pc = base+0x18c := by simp [v,uPC,u17,kind,BitVec.add_assoc]
    exact ⟨v,_,a.append b,by change (4:Nat) ≤ 5; decide,by simp [longPayloadEvents,short,pc,uPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,
      ⟨branch,val,offset,by simp⟩,⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩⟩
  | bytes =>
    have vPC : v.pc = base+0x160 := by simp [v,uPC,u17,kind,BitVec.add_assoc]
    have c := scalar_add (s := v) (ret := ret) (off := 0x160) 16 15 13
      (by decide) (by decide +kernel) vPC mapped live code
    let w := addWordResult v 16 15 13
    have saved (r : BitVec 5) (unused : r ≠ 16#5) : w.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
      by_cases zr : r = 31#5
      · subst r; rfl
      change (v.writeReg64 (.gpr 16) _).readReg64 (.gpr r) = _
      simp [reg_write_gpr,zr,unused]
      rfl
    refine ⟨_,_,(a.append b).append c,by change (5:Nat) ≤ 5; decide,by simp [longPayloadEvents,short,pc,uPC,vPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,
      ⟨?_,(saved 13 (by decide)).trans val,(saved 15 (by decide)).trans offset,?_⟩,
      ⟨fun r h => saved r (by simp at h; tauto),rfl,rfl,rfl,rfl⟩⟩
    · change w.pc = base+0x164
      simp [w,addWordResult,vPC,BitVec.add_assoc]
    · intro _
      have vs : v.readReg64 .x15 = BitVec.ofNat 64 start := offset
      have vl : v.readReg64 .x13 = BitVec.ofNat 64 n := val
      change w.readReg64 .x16 = _
      simp only [w,addWordResult,BitVec.ofNat_add]
      change ((v.writeReg64 (.gpr 16) _).readReg64 (.gpr 16)) = _
      simp
      exact congrArg₂ (· + ·) vs vl

end Rlp.ARM64
