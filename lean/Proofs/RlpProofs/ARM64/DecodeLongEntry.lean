import RlpProofs.ARM64.DecodeLiteral
import RlpReference.Decode

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

set_option maxRecDepth 16384

def longEntry : Kind → Nat | .bytes => 0xb4 | .list => 0xec
def longBias : Kind → Nat | .bytes => 183 | .list => 247
private def longOps (k : Kind) : List Arm64.Instr := [
  .addSubImm .W64 .SUB .x14 .x12 (BitVec.ofNat 12 (longBias k)) false,
  .moveWide .W64 .MOVZ .x17 (if k = .bytes then 1 else 2) 0]

private theorem long_checked (k : Kind) : CheckedFragment (longEntry k) (longOps k) := by
  cases k <;> unfold longEntry longOps longBias
  all_goals repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog s; cases s; exact ⟨rfl,rfl,rfl⟩)
    | decide +kernel

structure LongPrefixRegs (s t : Arm64.State) (w : Nat) (k : Kind) : Prop where
  width : t.readReg64 .x14 = BitVec.ofNat 64 w
  kind : t.readReg64 .x17 = if k = .bytes then 1 else 2
  unchanged : ∀ r : BitVec 5, r ∉ [14,17] → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  vectors : t.vregs = s.vregs
  live : t.status = s.status

private theorem long_regs (s : Arm64.State) (base : Addr) (k : Kind) (w : Nat)
    (tag : s.readReg64 .x12 = BitVec.ofNat 64 (longBias k + w)) :
    LongPrefixRegs s (executeFragment (program base) s (longOps k)) w k := by
  have arithmetic : s.readReg64 .x12-(BitVec.ofNat 12 (longBias k)).zeroExtend 64 = BitVec.ofNat 64 w := by
    rw [tag,BitVec.ofNat_add,BitVec.add_comm]
    have z : (BitVec.ofNat 12 (longBias k)).zeroExtend 64 = BitVec.ofNat 64 (longBias k) := by cases k <;> rfl
    rw [z,BitVec.add_sub_cancel]
  have simple : executeFragment (program base) s (longOps k) =
      (((s.writeReg64 .x14 (BitVec.ofNat 64 w)).advancePC).writeReg64 .x17 (if k = .bytes then 1 else 2)).advancePC := by
    cases k <;> simp (config := {decide := true}) [executeFragment,longOps,Arm64.Program.evalInst,Arm64.execInstWithSvc,
      Arm64.execAddSubImm,Arm64.execMoveWide,Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,addWithCarry64_sub]
    all_goals simp only [tag,BitVec.ofNat_add,BitVec.add_comm (BitVec.ofNat 64 (longBias _)),BitVec.add_sub_cancel]
  rw [simple]
  constructor
  · simp [Arm64.Reg.x14,Arm64.Reg.x17]
  · simp [Arm64.Reg.x17]
  · intro r untouched
    simp at untouched
    by_cases zr : r = 31#5
    · subst r; rfl
    simp [Arm64.Reg.x14,Arm64.Reg.x17,reg_write_gpr,zr,untouched.1,untouched.2]
  all_goals rfl

/-- Both long prefixes compute the number of big-endian length bytes and
preserve the literal kind until they reach the common length decoder. -/
theorem decode_long_entry {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} (k : Kind) (w : Nat)
    (tag : s.readReg64 .x12 = BitVec.ofNat 64 (longBias k + w))
    (pc : s.pc = base+BitVec.ofNat 64 (longEntry k)) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t trace, ProtectedPrefix P base ret s trace t ∧ trace.length ≤ 3 ∧ trace = decodeStraight s.pc s.sp (if k = .bytes then 3 else 2) ∧ t.pc = base+0xf4 ∧ LongPrefixRegs s t w k := by
  have admitted : ∀ op ∈ longOps k, instructionClass op = true ∧
      (∀ q, dataAccesses op q = []) ∧ (∀ q, returnsTo op q ret = false) := by
    intro op member
    simp only [longOps,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨events,path,n,_,shape⟩ := (long_checked k).trace (by cases k <;> decide) admitted pc mapped live code
  obtain ⟨_,mem,running,next⟩ := (long_checked k).executes pc mapped live
  have regs := long_regs s base k w tag
  cases k with
  | list =>
    exact ⟨_,_,path,by simp [n,longOps],by rw [shape]; rfl,next,regs⟩
  | bytes =>
    let m := executeFragment (program base) s (longOps .bytes)
    have atB : m.pc = base+0xbc := next
    have last := unconditional_branch (s := m) (ret := ret) (off := 0xbc) 0x38
      (by decide) (by decide +kernel) atB (mem.symm ▸ mapped) running code
    refine ⟨_,_,path.append last,by simp [n,longOps],by rw [shape]; rfl,?_,?_⟩
    · change m.pc+0x38 = _
      simp [atB,BitVec.add_assoc]
    · exact ⟨regs.width,regs.kind,regs.unchanged,regs.memory,regs.stack,regs.vectors,regs.live⟩

end Rlp.ARM64
