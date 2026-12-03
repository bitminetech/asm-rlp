import RlpProofs.ARM64.DecodeSlot
import RlpProofs.ARM64.DecodeBranch

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

private def advanceOps : Kind → List Arm64.Instr
  | .bytes => [.addSubImm .W64 .ADD .x6 .x6 1 false,
    .logicalShift .W64 .ORR .x7 .xzr .x16 .LSL 0]
  | .list => [.logicalShift .W64 .ORR .x9 .xzr .x6 .LSL 0,
    .addSubImm .W64 .ADD .x6 .x6 1 false,.logicalShift .W64 .ORR .x7 .xzr .x15 .LSL 0,
    .addSubShift .W64 .ADD .x8 .x15 .x13 .LSL 0]

private theorem advance_checked (k : Kind) : CheckedFragment (recordStoresAt k+8) (advanceOps k) := by
  cases k <;> unfold recordStoresAt advanceOps
  all_goals repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

structure Advanced (k : Kind) (s t : Arm64.State) : Prop where
  records : t.readReg64 .x6 = s.readReg64 .x6+1
  cursor : t.readReg64 .x7 = if k = .bytes then s.readReg64 .x16 else s.readReg64 .x15
  limit : t.readReg64 .x8 = if k = .bytes then s.readReg64 .x8 else s.readReg64 .x15+s.readReg64 .x13
  parent : t.readReg64 .x9 = if k = .bytes then s.readReg64 .x9 else s.readReg64 .x6
  saved : ∀ r : BitVec 5, r ∉ [6,7,8,9] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  stack : t.sp = s.sp
  vectors : t.vregs = s.vregs

private theorem advance_values (base : Addr) (s : Arm64.State) (k : Kind) :
    Advanced k s (executeFragment (program base) s (advanceOps k)) := by
  cases k <;> constructor
  all_goals first
    | rfl
    | intro r unused; simp at unused
      by_cases zr : r = 31#5
      · subst r; simp [Arm64.State.readReg64]
      simp (config := {decide := true}) [executeFragment,advanceOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
        Arm64.execAddSubImm,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.evalAddSub,Arm64.State.readReg,
        Arm64.State.writeReg,Arm64.Reg.x6,Arm64.Reg.x7,Arm64.Reg.x8,Arm64.Reg.x9,
        reg_write_gpr,zr,unused.1,unused.2.1,unused.2.2.1,unused.2.2.2]
    | simp (config := {decide := true}) [executeFragment,advanceOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
        Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
        Arm64.State.readReg,Arm64.State.writeReg,Arm64.Reg.x6,Arm64.Reg.x7,Arm64.Reg.x8,Arm64.Reg.x9,
        Arm64.Reg.x13,Arm64.Reg.x15,Arm64.Reg.x16,unsigned_add_result]

/-- Retired instructions advance the record count and byte cursor; for a
list the new slot becomes the active parent and sets the nested extent. -/
theorem decode_after_store {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind)
    (pc : s.pc = base+BitVec.ofNat 64 (recordStoresAt k+8)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 4 ∧ trace = decodeStraight s.pc s.sp (if k = .bytes then 3 else 4) ∧
      t.pc = base+0x1b4 ∧ Advanced k s t ∧ t.mem = s.mem ∧ t.status = .Running := by
  have permitted : ∀ i ∈ advanceOps k, instructionClass i = true ∧
      (∀ a, dataAccesses i a = []) ∧ (∀ a, returnsTo i a ret = false) := by
    intro i member
    cases k <;> simp only [advanceOps,List.mem_cons,List.not_mem_nil,or_false] at member
    · rcases member with rfl|rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
    · rcases member with rfl|rfl|rfl|rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨trace,path,length,_,shape⟩ := (advance_checked k).trace (by cases k <;> decide) permitted pc mapped live code
  obtain ⟨_,mem,running,after⟩ := (advance_checked k).executes pc mapped live
  have values := advance_values base s k
  cases k with
  | list => exact ⟨_,_,path,by rw [length]; decide,by rw [shape]; rfl,after,values,mem,running⟩
  | bytes =>
    let mid := executeFragment (program base) s (advanceOps .bytes)
    have branchPC : mid.pc = base+0x188 := after
    have jump := unconditional_branch (off := 0x188) (ret := ret) 0x2c (by decide) (by decide +kernel)
      branchPC (mem.symm ▸ mapped) running code
    refine ⟨_,_,path.append jump,by simp [length,advanceOps],by rw [shape]; rfl,?_,?_,mem,running⟩
    · change mid.pc+0x2c = _
      simp [branchPC,BitVec.add_assoc]
    · exact ⟨values.records,values.cursor,values.limit,values.parent,values.saved,values.stack,values.vectors⟩

end Rlp.ARM64
