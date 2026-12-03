import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64
open Crypto.ARM64.Imported

set_option maxRecDepth 16384

/-- At either list-close test, CMN/BEQ recognizes the exact all-ones parent
sentinel. Every real list index proceeds to its saved record. -/
theorem decode_parent_guard {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (afterPop : Bool)
    (pc : s.pc = base + (if afterPop then 0x1dc else 0x1c0))
    (loaded : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base) :
    ∃ t, ProtectedPrefix P base ret s [measureEvent s.pc s.sp,measureEvent (s.pc+4) s.sp] t ∧
      t.pc = (if s.readReg64 .x9 = -1 then base+0x1f4
              else base+(if afterPop then 0x1e4 else 0x1c8)) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.vregs = s.vregs := by
  let off : Nat := if afterPop then 0x1dc else 0x1c0
  let delta : Addr := if afterPop then 0x14 else 0x30
  let cmp := Arm64.Instr.addSubImm .W64 .ADDS .xzr .x9 1 false
  let flags := (Arm64.AddWithCarry64 (s.readReg64 .x9) 1 false).2
  let mid := (s.setPState flags).advancePC
  have place : s.pc = base+BitVec.ofNat 64 off := by cases afterPop <;> exact pc
  have site : imageInstruction off = some cmp := by cases afterPop <;> decide +kernel
  have test : imageInstruction (off+4) = some (.bCond .EQ delta) := by cases afterPop <;> decide +kernel
  have small : off+8 ≤ imageBytes := by cases afterPop <;> decide
  have limit : imageBytes < 2^64 := by decide
  have first : Arm64.Step (program base) s mid := by
    have h := step_loaded (by omega) site place loaded live
    simpa [mid,cmp,flags,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.writeReg64] using h
  have atBr : mid.pc = base+BitVec.ofNat 64 (off+4) := by
    simp [mid,Arm64.State.setPState,place,BitVec.ofNat_add,BitVec.add_assoc]
  have zero : flags.z = (s.readReg64 .x9 == -1) := by
    change ((Arm64.AddWithCarry64 _ 1 false).1 == 0#64) = _
    rw [addWithCarry64_add]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      change s.readReg64 .x9 + 1#64 = 0#64 at h
      have back := congrArg (fun x : Addr => x-1#64) h
      simpa only [BitVec.add_sub_cancel] using back
    · intro eq
      rw [eq]; decide
  let out := mid.setPC (if s.readReg64 .x9 = -1 then mid.pc+delta else mid.pc+4)
  have branch := step_loaded (state := mid) (by omega) test atBr loaded live
  have second : Arm64.Step (program base) mid out := by
    change Arm64.Step _ mid (if flags.z then mid.setPC (mid.pc+delta) else mid.advancePC) at branch
    rw [zero] at branch
    by_cases noParent : s.readReg64 .x9 = 18446744073709551615#64
    · simpa [out,noParent] using branch
    · have nz : (s.readReg64 .x9 == 18446744073709551615#64) = false := beq_eq_false_iff_ne.mpr noParent
      simpa [out,noParent,nz] using branch
  have a := ProtectedRetirement.of_step (s := s) (t := mid) (by omega) site place loaded live live first rfl
    (fetch_protected code (by omega) place) (by simp [ProtectedAccesses,dataAccesses,cmp])
  have b := ProtectedRetirement.of_step (s := mid) (t := out) (by omega) test atBr loaded live live second rfl
    (fetch_protected code (by omega) atBr) (by simp [ProtectedAccesses,dataAccesses])
  refine ⟨out,ProtectedPrefix.next a rfl (.next b rfl (.empty _)),?_,rfl,rfl,rfl,rfl,rfl⟩
  change (if _ then mid.pc+delta else mid.pc+4) = _
  rw [atBr]
  cases afterPop <;> by_cases none : s.readReg64 .x9 = -1 <;>
    simp [off,delta,none,BitVec.add_assoc]

end Rlp.ARM64
