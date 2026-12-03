import RlpProofs.ARM64.DecodeBranch

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference

inductive EncodeExitGate where | success | capacity | overflow

def EncodeExitGate.offset : EncodeExitGate → Nat
  | .success => 0x504
  | .capacity => 0x50c
  | .overflow => 0x514

def EncodeExitGate.status : EncodeExitGate → Status
  | .success => .ok
  | .capacity => .bufferTooSmall
  | .overflow => .lengthOverflow

def EncodeExitGate.load (site : EncodeExitGate) : Arm64.Instr :=
  .moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 site.status.code) 0

def EncodeExitGate.events (site : EncodeExitGate) (base sp : Addr) : List Rlp.Baseline.Event :=
  let pc := base + BitVec.ofNat 64 site.offset
  match site with
  | .overflow => [measureEvent pc sp]
  | _ => [measureEvent pc sp, measureEvent (pc+4#64) sp]

set_option maxRecDepth 16384 in
/-- The linked success, insufficient capacity and unrepresentable length
gates all publish the native status and proceed to the same frame restore. -/
theorem EncodeExitGate.retire (site : EncodeExitGate)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) :
    let final := (s.writeReg64 .x0 (BitVec.ofNat 64 site.status.code)).setPC (base + 0x518#64)
    ∃ trace, ProtectedPrefix P base ret s trace final ∧ trace.length =
      (match site with | .overflow => 1 | _ => 2) ∧
      final.readReg64 .x0 = BitVec.ofNat 64 site.status.code ∧ final.mem = s.mem ∧
      final.status = .Running ∧ final.pc = base + 0x518#64 ∧ trace = site.events base s.sp := by
  let written := (s.writeReg64 .x0 (BitVec.ofNat 64 site.status.code)).advancePC
  let final := (s.writeReg64 .x0 (BitVec.ofNat 64 site.status.code)).setPC (base + 0x518#64)
  have decoded : imageInstruction site.offset = some site.load := by cases site <;> decide +kernel
  have inside : site.offset < 2^64 := by cases site <;> decide
  have step : Arm64.Step (program base) s written := by
    have actual := step_loaded inside decoded pc mapped live
    cases site <;> exact actual
  have moved := ProtectedRetirement.of_step (s := s) (t := written) inside decoded pc mapped live
    (by exact live) step (by cases site <;> rfl)
    (fetch_protected code (by rw [imageBytes_eq]; cases site <;> decide) pc)
    (by simp [EncodeExitGate.load, ProtectedAccesses, dataAccesses])
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] written := by
    cases site <;> exact .next moved rfl (.empty _)
  have status : final.readReg64 .x0 = BitVec.ofNat 64 site.status.code := by
    simp [final, Arm64.Reg.x0]
  have writtenPC : written.pc = base + BitVec.ofNat 64 (site.offset + 4) := by
    simp [written, pc, BitVec.ofNat_add, BitVec.add_assoc]
  cases site with
  | overflow =>
    have endPC : written.pc = base + 0x518#64 := writtenPC
    have done : written = final := by
      have eq : s.pc + 4#64 = base + 0x518#64 := endPC
      simp [written, final, Arm64.State.advancePC, Arm64.State.setPC, eq]
    exact ⟨_, done ▸ head, rfl, status, rfl, live, rfl, by rw [pc]; rfl⟩
  | success =>
    have later := unconditional_branch (s := written) (ret := ret) 0x10#64
      (by rw [imageBytes_eq]; decide) (by decide +kernel) writtenPC (by exact mapped) (by exact live) code
    have atEnd : written.setPC (written.pc + 0x10#64) = final := by
      simp [written, final, Arm64.State.advancePC, Arm64.State.setPC, pc, EncodeExitGate.offset, BitVec.add_assoc] <;> rfl
    rw [atEnd] at later
    refine ⟨_, head.append later, rfl, status, rfl, live, rfl, ?_⟩
    have sameSP : written.sp = s.sp := rfl
    rw [pc, writtenPC, sameSP, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  | capacity =>
    have later := unconditional_branch (s := written) (ret := ret) 8#64
      (by rw [imageBytes_eq]; decide) (by decide +kernel) writtenPC (by exact mapped) (by exact live) code
    have atEnd : written.setPC (written.pc + 8#64) = final := by
      simp [written, final, Arm64.State.advancePC, Arm64.State.setPC, pc, EncodeExitGate.offset, BitVec.add_assoc] <;> rfl
    rw [atEnd] at later
    refine ⟨_, head.append later, rfl, status, rfl, live, rfl, ?_⟩
    have sameSP : written.sp = s.sp := rfl
    rw [pc, writtenPC, sameSP, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

end Rlp.ARM64
