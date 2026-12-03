import RlpProofs.ARM64.MeasurePath

set_option maxRecDepth 16384

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- Unsigned conditions used to dispatch RLP headers and check bounds. -/
inductive UnsignedTest where | eq | ne | lt | ge | gt

def UnsignedTest.flag : UnsignedTest → Arm64.CondCode
  | .eq => .EQ | .ne => .NE | .lt => .CC | .ge => .CS | .gt => .HI

def UnsignedTest.test (op : UnsignedTest) (x y : Addr) : Bool :=
  match op with
  | .eq => x == y
  | .ne => !(x == y)
  | .lt => decide (x.toNat < y.toNat)
  | .ge => decide (y.toNat ≤ x.toNat)
  | .gt => decide (y.toNat < x.toNat)

theorem UnsignedTest.flags (op : UnsignedTest) (x y : Addr) :
    Arm64.ConditionHolds op.flag (Arm64.AddWithCarry64 x (~~~y) true).2 = op.test x y := by
  have carry := carry64_sub_ge x y
  have zero : (Arm64.AddWithCarry64 x (~~~y) true).2.z = (x == y) := by
    change ((Arm64.AddWithCarry64 x (~~~y) true).1 == 0) = _
    rw [addWithCarry64_sub]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun z => by
      change x-y = 0#64 at z
      simpa only [BitVec.sub_add_cancel,BitVec.zero_add] using congrArg (· + y) z,
      fun e => by simp [e]⟩
  by_cases same : x = y
  · subst x
    cases op <;> simp [flag,test,Arm64.ConditionHolds,carry,zero]
  · have diff : x.toNat ≠ y.toNat := fun h => same (BitVec.eq_of_toNat_eq h)
    by_cases le : y.toNat ≤ x.toNat
    · have gt : y.toNat < x.toNat := by omega
      have nlt : ¬x.toNat < y.toNat := by omega
      cases op <;> simp [flag,test,Arm64.ConditionHolds,carry,zero,same,le,gt,nlt]
    · have lt : x.toNat < y.toNat := by omega
      have ngt : ¬y.toNat < x.toNat := by omega
      cases op <;> simp [flag,test,Arm64.ConditionHolds,carry,zero,le,lt,ngt]

inductive CompareOperand where | reg (r : BitVec 5) | imm (n : BitVec 12)

def CompareOperand.value (s : Arm64.State) : CompareOperand → Addr
  | .reg r => s.readReg64 (.gpr r)
  | .imm n => n.zeroExtend 64

def CompareOperand.cmp (left : BitVec 5) : CompareOperand → Arm64.Instr
  | .reg r => .addSubShift .W64 .SUBS .xzr (.gpr left) (.gpr r) .LSL 0
  | .imm n => .addSubImm .W64 .SUBS .xzr (.gpr left) n false

def comparedState (s : Arm64.State) (left : BitVec 5) (rhs : CompareOperand) :=
  s.setPState (Arm64.AddWithCarry64 (s.readReg64 (.gpr left)) (~~~rhs.value s) true).2

/-- These two real instructions leave the data registers and memory unchanged.
Their trace records both fetches and the conditional destination determines the next PC. -/
theorem compare_branch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (left : BitVec 5) (rhs : CompareOperand) (test : UnsignedTest) (delta : Addr)
    (inside : off+8 ≤ imageBytes) (cmp : imageInstruction off = some (rhs.cmp left))
    (branch : imageInstruction (off+4) = some (.bCond test.flag delta))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let finalPC := if test.test (s.readReg64 (.gpr left)) (rhs.value s)
      then s.pc+4+delta else s.pc+8
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc+4) s.sp]
      ((comparedState s left rhs).setPC finalPC) := by
  let mid := (comparedState s left rhs).advancePC
  have small : imageBytes < 2^64 := by decide
  have step1 : Arm64.Step (program base) s mid := by
    have h := step_loaded (by omega) cmp pc mapped live
    cases rhs <;>
      simpa [mid,comparedState,CompareOperand.cmp,CompareOperand.value,Arm64.Program.evalInst,
        Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,Arm64.State.readReg,
        Arm64.State.writeReg,Arm64.State.writeReg64,Arm64.shiftVal,Arm64.shift64] using h
  have midPC : mid.pc = base+BitVec.ofNat 64 (off+4) := by
    simp [mid,comparedState,Arm64.State.setPState,pc,BitVec.ofNat_add,BitVec.add_assoc]
  have step2 := step_loaded (state := mid) (by omega) branch midPC mapped live
  let finalPC := if test.test (s.readReg64 (.gpr left)) (rhs.value s) then s.pc+4+delta else s.pc+8
  let out := (comparedState s left rhs).setPC finalPC
  have taken : Arm64.ConditionHolds test.flag mid.pstate = test.test (s.readReg64 (.gpr left)) (rhs.value s) :=
    test.flags _ _
  have stepped : Arm64.Step (program base) mid out := by
    change Arm64.Step _ mid (if Arm64.ConditionHolds test.flag mid.pstate then
      mid.setPC (mid.pc+delta) else mid.advancePC) at step2
    rw [taken] at step2
    dsimp only [out,finalPC]
    split
    next yes => rw [if_pos yes] at step2; exact step2
    next no =>
      rw [if_neg no] at step2
      simpa [mid,Arm64.State.advancePC,Arm64.State.setPC,comparedState,Arm64.State.setPState,
        BitVec.add_assoc] using step2
  have one := ProtectedRetirement.of_step (s := s) (t := mid) (by omega) cmp pc mapped live live
    step1 (by cases rhs <;> rfl) (fetch_protected code (by omega) pc)
    (by cases rhs <;> simp [ProtectedAccesses,CompareOperand.cmp,dataAccesses])
  have two := ProtectedRetirement.of_step (s := mid) (t := out) (by omega) branch midPC mapped live live
    stepped rfl (fetch_protected code (by omega) midPC) (by simp [ProtectedAccesses,dataAccesses])
  have ev1 : observation (rhs.cmp left) s = measureEvent s.pc s.sp := by cases rhs <;> rfl
  have ev2 : observation (.bCond test.flag delta) mid = measureEvent (s.pc+4) s.sp := rfl
  rw [← ev1,← ev2]
  exact .next one (by cases rhs <;> rfl) (.next two rfl (.empty _))

end Rlp.ARM64
