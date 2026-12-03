import RlpProofs.ARM64.DecodeCompare
import RlpProofs.ARM64.DecodeScalar
import RlpProofs.ListHeader

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

private def candidateSub : Arm64.Instr :=
  .addSubShift .W64 .SUB .x6 .x6 .x5 .LSL 0

def encodeListCandidateEvents (base sp : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x4bc#64) sp, measureEvent (base+0x4c0#64) sp,
    measureEvent (base+0x4c4#64) sp, measureEvent (base+0x4c8#64) sp]

/-- The native long-list loop first subtracts the candidate header width
from the measured list total, and bypasses the test shift at width eight. -/
theorem encode_list_candidate {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x4bc#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let one := (s.writeReg64 .x6 (s.readReg64 .x4 - 1#64)).advancePC
    let candidate := (one.writeReg64 .x6 (s.readReg64 .x4 - 1#64 - s.readReg64 .x5)).advancePC
    let next := if s.readReg64 .x5 = 8#64 then base + 0x4e0#64 else base + 0x4cc#64
    let final := (comparedState candidate 5 (.imm 8)).setPC next
    ∃ trace, ProtectedPrefix P base ret s trace final ∧ trace.length = 4 ∧
      final.pc = next ∧ final.mem = s.mem ∧ final.status = .Running ∧
      final.readReg64 .x6 = s.readReg64 .x4 - 1#64 - s.readReg64 .x5 ∧
      trace = encodeListCandidateEvents base s.sp := by
  let one := (s.writeReg64 .x6 (s.readReg64 .x4 - 1#64)).advancePC
  let candidate := (one.writeReg64 .x6 (s.readReg64 .x4 - 1#64 - s.readReg64 .x5)).advancePC
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] one :=
    scalar_imm true 6 4 1#12 (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped live code
  have next : one.pc = base + 0x4c0#64 := by simp [one, pc, BitVec.add_assoc]
  have decoded : imageInstruction 0x4c0 = some candidateSub := by decide +kernel
  have sub : Arm64.Step (program base) one candidate := by
    have actual := step_loaded (by decide) decoded next (by exact mapped) (by exact live)
    simpa [candidateSub, one, candidate, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64,
      addWithCarry64_sub, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x6] using actual
  have retire := ProtectedRetirement.of_step (s := one) (t := candidate) (by decide) decoded next
    (by exact mapped) (by exact live) (by exact live) sub rfl
    (fetch_protected code (by rw [imageBytes_eq]; decide) next)
    (by simp [ProtectedAccesses, candidateSub, dataAccesses])
  have center : ProtectedPrefix P base ret one [measureEvent one.pc one.sp] candidate := .next retire rfl (.empty _)
  have atCompare : candidate.pc = base + 0x4c4#64 := by
    simp [candidate, one, pc, BitVec.add_assoc]
  have tested := compare_branch (s := candidate) (ret := ret) 5 (.imm 8) .eq 0x18#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) (by decide +kernel)
    atCompare (by exact mapped) (by exact live) code
  have guess : candidate.readReg64 (.gpr 5) = s.readReg64 .x5 := by
    simp [candidate, one, Arm64.Reg.x5, Arm64.Reg.x6]
  let nextPC := if s.readReg64 .x5 = 8#64 then base + 0x4e0#64 else base + 0x4cc#64
  have tail : ProtectedPrefix P base ret candidate
      [measureEvent candidate.pc candidate.sp, measureEvent (candidate.pc + 4#64) candidate.sp]
      ((comparedState candidate 5 (.imm 8)).setPC nextPC) := by
    simpa [nextPC, UnsignedTest.test, CompareOperand.value, guess, atCompare, BitVec.add_assoc] using tested
  refine ⟨_, (head.append center).append tail, by simp, rfl, rfl, live, ?_, ?_⟩
  · change candidate.readReg64 .x6 = _
    simp [candidate, Arm64.Reg.x6]
  · have sameOne : one.sp = s.sp := rfl
    have sameCandidate : candidate.sp = s.sp := rfl
    simp only [encodeListCandidateEvents, pc, next, atCompare, sameOne, sameCandidate,
      BitVec.add_assoc, List.cons_append, List.nil_append] <;> rfl

end Rlp.ARM64
