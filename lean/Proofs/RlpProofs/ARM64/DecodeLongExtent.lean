import RlpProofs.ARM64.DecodeBranch

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

private theorem flag_branch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (cc : Arm64.CondCode) (delta : Addr) (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.bCond cc delta)) (pc : s.pc = base+BitVec.ofNat 64 off)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base) :
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp]
      (s.setPC (if Arm64.ConditionHolds cc s.pstate then s.pc+delta else s.pc+4)) := by
  have bound : imageBytes < 2^64 := by decide
  let out := s.setPC (if Arm64.ConditionHolds cc s.pstate then s.pc+delta else s.pc+4)
  have step : Arm64.Step (program base) s out := by
    have h := step_loaded (by omega) site pc mapped live
    change Arm64.Step _ s (if Arm64.ConditionHolds cc s.pstate then s.setPC (s.pc+delta) else s.advancePC) at h
    dsimp only [out]
    by_cases taken : Arm64.ConditionHolds cc s.pstate = true
    · rw [if_pos taken] at h ⊢; exact h
    · rw [if_neg taken] at h ⊢; exact h
  have checked := ProtectedRetirement.of_step (s := s) (t := out) (by omega) site pc mapped live live step rfl
    (fetch_protected code inside pc) (by simp [ProtectedAccesses,dataAccesses])
  exact .next checked rfl (.empty _)

/-- Bounds and root trailing tests share the flags from the same unsigned
comparison. CBZ preserves those flags. Nested items may leave room for a sibling. -/
theorem decode_long_extent {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x140) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let length := (s.readReg64 .x13).toNat
    let capacity := (s.readReg64 .x16).toNat
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 4 ∧ trace = longExtentEvents base s.sp (s.readReg64 .x10 != 0) length capacity ∧
      t.pc = (if capacity < length then base+0x214
              else if s.readReg64 .x10 ≠ 0 ∧ length < capacity then base+0x21c else base+0x150) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧ t.status = s.status := by
  let len := (s.readReg64 .x13).toNat
  let cap := (s.readReg64 .x16).toNat
  have a := compare_branch (s := s) (ret := ret) (off := 0x140) 13 (.reg 16) .gt 0xd0
    (by decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  let u := (comparedState s 13 (.reg 16)).setPC (if decide (cap < len) then s.pc+4+0xd0 else s.pc+8)
  change ProtectedPrefix P base ret s _ u at a
  change ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 4 ∧ trace = longExtentEvents base s.sp (s.readReg64 .x10 != 0) len cap ∧
    t.pc = (if cap < len then base+0x214 else if s.readReg64 .x10 ≠ 0 ∧ len < cap then base+0x21c else base+0x150) ∧ _
  by_cases chopped : cap < len
  · exact ⟨u,_,a,by change (2:Nat) ≤ 4; decide,by simp [longExtentEvents,chopped,pc,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,by simp [u,chopped,pc,BitVec.add_assoc],rfl,rfl,rfl,rfl,rfl⟩
  have uPC : u.pc = base+0x148 := by simp [u,chopped,pc,BitVec.add_assoc]
  have b := zero_branch (s := u) (ret := ret) (off := 0x148) 10 8 (by decide)
    (by decide +kernel) uPC mapped live code
  by_cases nested : s.readReg64 .x10 = 0
  · rw [if_pos (show u.readReg64 (.gpr 10) = 0 from nested)] at b
    refine ⟨_,_,a.append b,by change (3:Nat) ≤ 4; decide,by simp [longExtentEvents,chopped,show s.readReg64 .x10 = 0#64 from nested,pc,uPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
    change u.pc+8 = _
    simp [uPC,chopped,show s.readReg64 .x10 = 0#64 from nested,BitVec.add_assoc]
  rw [if_neg (show u.readReg64 (.gpr 10) ≠ 0 from nested)] at b
  let v := u.setPC (u.pc+4)
  have vPC : v.pc = base+0x14c := by simp [v,uPC,BitVec.add_assoc]
  have c := flag_branch (s := v) (ret := ret) (off := 0x14c) .CC 0xd0 (by decide)
    (by decide +kernel) vPC mapped live code
  have flags : Arm64.ConditionHolds .CC v.pstate = decide (len < cap) :=
    UnsignedTest.flags .lt (s.readReg64 .x13) (s.readReg64 .x16)
  refine ⟨_,_,(a.append b).append c,by change (4:Nat) ≤ 4; decide,by simp [longExtentEvents,chopped,show s.readReg64 .x10 ≠ 0#64 from nested,pc,uPC,vPC,decodeStraight,BitVec.add_assoc] <;> repeat' first | apply And.intro | rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  change (if Arm64.ConditionHolds .CC v.pstate then v.pc+0xd0 else v.pc+4) = _
  rw [flags,vPC]
  by_cases trailing : len < cap
  all_goals simp [chopped,nested,show s.readReg64 .x10 ≠ 0#64 from nested,trailing,BitVec.add_assoc]

end Rlp.ARM64
