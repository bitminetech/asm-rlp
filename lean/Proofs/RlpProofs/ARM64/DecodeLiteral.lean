import RlpProofs.ARM64.DecodeBranch

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

private def literalOps : List Arm64.Instr := [
  .moveWide .W64 .MOVZ .x13 1 0,
  .logicalShift .W64 .ORR .x15 .xzr .x7 .LSL 0,
  .addSubImm .W64 .ADD .x16 .x7 1 false]

private theorem literal_checked : CheckedFragment 0x54 literalOps := by
  unfold literalOps
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

structure LiteralHead (s t : Arm64.State) : Prop where
  length : t.readReg64 .x13 = 1
  start : t.readReg64 .x15 = s.readReg64 .x7
  finish : t.readReg64 .x16 = s.readReg64 .x7+1
  saved : ∀ r : BitVec 5, r ∉ [13,15,16] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memory : t.mem = s.mem
  running : t.status = s.status
  stack : t.sp = s.sp
  vectors : t.vregs = s.vregs

private theorem literal_values (base : Addr) (s : Arm64.State) :
    LiteralHead s (executeFragment (program base) s literalOps) := by
  constructor
  all_goals first | rfl | skip
  · simp (config := {decide := true}) [executeFragment,literalOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.writeReg,Arm64.State.readReg,Arm64.Reg.x13,
      Arm64.Reg.x15,Arm64.Reg.x16]
  · simp (config := {decide := true}) [executeFragment,literalOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.writeReg,Arm64.State.readReg,Arm64.Reg.x7,
      Arm64.Reg.x13,Arm64.Reg.x15,Arm64.Reg.x16,unsigned_add_result]
  · intro r unused
    simp at unused
    by_cases zr : r = 31#5
    · subst r; simp [Arm64.State.readReg64]
    simp (config := {decide := true}) [executeFragment,literalOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execMoveWide,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.writeReg,Arm64.State.readReg,Arm64.Reg.x13,
      Arm64.Reg.x15,Arm64.Reg.x16,reg_write_gpr,zr,unused.1,unused.2.1,unused.2.2]

/-- A root literal must consume its entire enclosing extent. A literal nested in
a list can be followed by siblings. The original error path returns code five. -/
theorem literal_guard {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x48) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 3 ∧ trace = literalGuardEvents base s.sp (s.readReg64 .x10 != 0) ∧
      t.pc = (if s.readReg64 .x10 ≠ 0 ∧ s.readReg64 .x11 ≠ 1 then base+0x224 else base+0x54) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs := by
  have first := zero_branch (s := s) (ret := ret) (off := 0x48) 10 0xc (by decide)
    (by decide +kernel) pc mapped live code
  by_cases nested : s.readReg64 .x10 = 0
  · change s.readReg64 (.gpr 10) = 0 at nested
    rw [if_pos nested] at first
    have z : s.readReg64 .x10 = 0#64 := nested
    exact ⟨_,_,first,by change (1:Nat) ≤ 3; decide,by simp [literalGuardEvents,z,decodeStraight,pc,BitVec.add_assoc],by simp [z,pc,BitVec.add_assoc],
      rfl,rfl,rfl,rfl,rfl⟩
  · change s.readReg64 (.gpr 10) ≠ 0 at nested
    rw [if_neg nested] at first
    let mid := s.setPC (s.pc+4)
    have atCmp : mid.pc = base+0x4c := by simp [mid,pc,BitVec.add_assoc]
    have next := compare_branch (s := mid) (ret := ret) (off := 0x4c) 11 (.imm 1) .ne 0x1d4
      (by decide) (by decide +kernel) (by decide +kernel) atCmp mapped live code
    refine ⟨_,_,first.append next,by change (3:Nat) ≤ 3; decide,by have nz : s.readReg64 .x10 ≠ 0#64 := nested; simp [literalGuardEvents,decodeStraight,nz,pc,mid,BitVec.add_assoc],?_,rfl,rfl,rfl,rfl,rfl⟩
    change (if UnsignedTest.ne.test (s.readReg64 .x11) (1#64) then mid.pc+4+0x1d4 else mid.pc+8) = _
    have root : s.readReg64 .x10 ≠ 0#64 := nested
    by_cases one : s.readReg64 .x11 = 1#64
    · simp [UnsignedTest.test,one,root,atCmp,BitVec.add_assoc]
    · have different : s.readReg64 .x11 ≠ 1 := one
      simp [UnsignedTest.test,one,different,root,atCmp,BitVec.add_assoc]

/-- A validated literal enters the shared byte-record store with its original
wire position and a one-byte payload. -/
theorem literal_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base+0x54) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 4 ∧ trace = decodeStraight (base+0x54) s.sp 4 ∧
      t.pc = base+0x164 ∧ LiteralHead s t := by
  have admitted : ∀ inst ∈ literalOps, instructionClass inst = true ∧
      (∀ q, dataAccesses inst q = []) ∧ (∀ q, returnsTo inst q ret = false) := by
    intro inst member
    simp only [literalOps,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  let mid := executeFragment (program base) s literalOps
  have ⟨events,headPath,length,_,shape⟩ := literal_checked.trace (by decide) admitted pc mapped live code
  have ⟨_,mem,status,after⟩ := literal_checked.executes pc mapped live
  have atBranch : mid.pc = base+0x60 := after
  have last := unconditional_branch (s := mid) (ret := ret) (off := 0x60) 0x104 (by decide)
    (by decide +kernel) atBranch (mem.symm ▸ mapped) status code
  refine ⟨_,_,headPath.append last,by simp [length,literalOps],?_,?_,?_⟩
  · rw [shape,←pc]
    rfl
  · change mid.pc+0x104 = _
    simp [atBranch,BitVec.add_assoc]
  · have h := literal_values base s
    exact ⟨h.length,h.start,h.finish,h.saved,h.memory,h.running,h.stack,h.vectors⟩

end Rlp.ARM64
