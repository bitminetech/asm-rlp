import RlpProofs.ARM64.DecodeStores
import RlpProofs.ARM64.DecodeCompare

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

set_option maxRecDepth 16384

def slotGuardAt : Kind → Nat | .bytes => 0x164 | .list => 0x18c
private def skip : Kind → Addr | .bytes => 0xa4 | .list => 0x7c

/-- The byte and list paths accept precisely the available slots. Failure
branches to the buffer-too-small epilogue before either record pair is written. -/
theorem decode_slot_guard {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind)
    (pc : s.pc = base+BitVec.ofNat 64 (slotGuardAt k)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length = 2 ∧ trace = decodeStraight s.pc s.sp 2 ∧
      t.pc = (if (s.readReg64 .x6).toNat < (s.readReg64 .x5).toNat
        then base+BitVec.ofNat 64 (slotGuardAt k+8) else base+0x20c) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.vregs = s.vregs := by
  have h := compare_branch (ret := ret) (off := slotGuardAt k) 6 (.reg 5) .ge (skip k)
    (by cases k <;> decide) (by cases k <;> decide +kernel) (by cases k <;> decide +kernel) pc mapped live code
  refine ⟨_,_,h,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  change (if decide ((s.readReg64 .x5).toNat ≤ (s.readReg64 .x6).toNat) then
    s.pc+4+skip k else s.pc+8) = _
  by_cases fits : (s.readReg64 .x6).toNat < (s.readReg64 .x5).toNat
  · simp only [decide_eq_true_eq,if_neg (Nat.not_le_of_lt fits),if_pos fits,pc]
    cases k <;> simp [slotGuardAt,BitVec.add_assoc]
  · simp only [decide_eq_true_eq,if_pos (Nat.le_of_not_gt fits),if_neg fits,pc]
    cases k <;> simp [slotGuardAt,skip,BitVec.add_assoc]

private def slotOps : Kind → List Arm64.Instr
  | .bytes => [.addSubShift .W64 .ADD .x17 .x4 .x6 .LSL 5,
    .moveWide .W64 .MOVZ .x12 1 0,.moveWide .W64 .MOVZ .x14 1 0]
  | .list => [.addSubShift .W64 .ADD .x17 .x4 .x6 .LSL 5,.moveWide .W64 .MOVZ .x12 2 0]

private theorem slot_checked (k : Kind) : CheckedFragment (slotGuardAt k+8) (slotOps k) := by
  cases k <;> unfold slotGuardAt slotOps
  all_goals repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

structure SlotRegisters (k : Kind) (s t : Arm64.State) : Prop where
  address : t.readReg64 .x17 = s.readReg64 .x4 + (s.readReg64 .x6 <<< 5)
  kind : t.readReg64 .x12 = if k = .bytes then 1 else 2
  count : t.readReg64 (.gpr (recordCountReg k)) = if k = .bytes then 1 else s.readReg64 .x9
  start : t.readReg64 .x15 = s.readReg64 .x15
  length : t.readReg64 .x13 = s.readReg64 .x13
  saved : ∀ r : BitVec 5, r ∉ [12,14,17] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

private theorem slot_values (base : Addr) (s : Arm64.State) (k : Kind) :
    SlotRegisters k s (executeFragment (program base) s (slotOps k)) := by
  cases k <;> constructor
  all_goals first
    | rfl
    | intro r unused; simp at unused
      by_cases zr : r = 31#5
      · subst r; simp [Arm64.State.readReg64]
      simp (config := {decide := true}) [executeFragment,slotOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
        Arm64.execMoveWide,Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,Arm64.Reg.x12,
        Arm64.Reg.x14,Arm64.Reg.x17,reg_write_gpr,zr,unused.1,unused.2.1,unused.2.2]
    | simp (config := {decide := true}) [executeFragment,slotOps,recordCountReg,Arm64.Program.evalInst,
        Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,
        Arm64.State.readReg,Arm64.State.writeReg,Arm64.Reg.x4,Arm64.Reg.x6,Arm64.Reg.x9,Arm64.Reg.x12,
        Arm64.Reg.x13,Arm64.Reg.x14,Arm64.Reg.x15,Arm64.Reg.x17,unsigned_add_result]

theorem decode_slot_address {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind)
    (pc : s.pc = base+BitVec.ofNat 64 (slotGuardAt k+8)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 3 ∧ trace = decodeStraight s.pc s.sp (if k = .bytes then 3 else 2) ∧
      t.pc = base+BitVec.ofNat 64 (recordStoresAt k) ∧ SlotRegisters k s t ∧
      t.mem = s.mem ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.vregs = s.vregs := by
  have admitted : ∀ inst ∈ slotOps k, instructionClass inst = true ∧
      (∀ q, dataAccesses inst q = []) ∧ (∀ q, returnsTo inst q ret = false) := by
    intro inst member
    cases k <;> simp only [slotOps,List.mem_cons,List.not_mem_nil,or_false] at member
    · rcases member with rfl | rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
    · rcases member with rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  have ⟨events,path,len,_,shape⟩ := (slot_checked k).trace (by cases k <;> decide) admitted pc mapped live code
  obtain ⟨_,mem,running,atSite⟩ := (slot_checked k).executes pc mapped live
  refine ⟨_,_,path,by rw [len]; cases k <;> decide,by rw [shape]; cases k <;> rfl,?_,slot_values base s k,mem,running,?_,?_⟩
  · convert atSite using 3 <;> cases k <;> rfl
  all_goals cases k <;> rfl

end Rlp.ARM64
