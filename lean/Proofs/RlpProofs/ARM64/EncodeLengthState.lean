import RlpProofs.ARM64.EncodeLengthIteration
import RlpProofs.ARM64.EncodeCopyState

namespace Rlp.ARM64
open Crypto.ARM64.Imported

def EncodeLengthSite.emittedState (site : EncodeLengthSite) (s : Arm64.State) (remaining : Nat) : Arm64.State :=
  let shift := 8 * (remaining - 1)
  let counter := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 shift)).advancePC
  let cursor := s.readReg64 .x11
  let value := s.readReg64 (.gpr site.value) >>> shift
  let computed := (counter.writeReg64 (.gpr site.digit) value).advancePC
  ((computed.setMem (s.mem.write8 cursor (value.truncate 8))).writeReg64 .x11 (cursor + 1#64)).advancePC

def EncodeLengthSite.resumedState (site : EncodeLengthSite) (s : Arm64.State) (remaining : Nat) (base : Addr) :
    Arm64.State :=
  (site.emittedState s remaining).setPC (base + BitVec.ofNat 64
    (if remaining = 1 then site.head + 16 else site.head))

theorem EncodeLengthSite.keeps_loop (site : EncodeLengthSite) (s : Arm64.State)
    (remaining : Nat) (base : Addr) :
    CopyKeepsLoop s (site.resumedState s remaining base) := by
  let shift := 8 * (remaining - 1)
  let counter := s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 shift)
  let cursor := s.readReg64 .x11
  let value := s.readReg64 (.gpr site.value) >>> shift
  let digit := counter.advancePC.writeReg64 (.gpr site.digit) value
  let stored := digit.advancePC.setMem (s.mem.write8 cursor (value.truncate 8))
  let next := stored.writeReg64 .x11 (cursor+1#64)
  have r1 : CopyKeepsLoop s counter :=
    copy_loop_write_kept s site.counter _ (by cases site <;> decide)
  have r2 : CopyKeepsLoop counter.advancePC digit :=
    copy_loop_write_kept _ site.digit _ (by cases site <;> decide)
  have r3 : CopyKeepsLoop digit.advancePC stored := copy_loop_mem_kept _ _
  have r4 : CopyKeepsLoop stored next := copy_loop_write_kept _ 11 _ (by decide)
  exact (((((r1.trans (copy_loop_advance_kept _)).trans r2).trans
    (copy_loop_advance_kept _)).trans r3).trans r4).trans
    ((copy_loop_advance_kept _).trans (copy_loop_pc_kept _ _))

/-- These native state projections carry the output cursor and input length
through repeated length-digit emission. -/
theorem EncodeLengthSite.state_facts (site : EncodeLengthSite) (s : Arm64.State) (remaining : Nat)
    (base : Addr) :
    let t := site.resumedState s remaining base
    let shift := 8 * (remaining - 1)
    t.readReg64 .x11 = s.readReg64 .x11 + 1#64 ∧
    t.readReg64 (.gpr site.counter) = BitVec.ofNat 64 shift ∧
    t.readReg64 (.gpr site.value) = s.readReg64 (.gpr site.value) ∧
    t.pc = base + BitVec.ofNat 64 (if remaining = 1 then site.head + 16 else site.head) ∧
    t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    nonvolatile t = nonvolatile s ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
    t.readReg64 .x4 = s.readReg64 .x4 ∧ t.mem = s.mem.write8 (s.readReg64 .x11) ((s.readReg64 (.gpr site.value) >>> shift).truncate 8) := by
  have regMem (q : Arm64.State) (m : Arm64.Memory) (p : Addr) (i : BitVec 5) :
      ((q.setMem m).setPC p).readReg64 (.gpr i) = q.readReg64 (.gpr i) := by cases q; rfl
  have nvMem (q : Arm64.State) (m : Arm64.Memory) (p : Addr) :
      nonvolatile ((q.setMem m).setPC p) = nonvolatile q := by cases q; rfl
  cases site <;>
    simp (config := {decide := true}) [EncodeLengthSite.resumedState, EncodeLengthSite.emittedState,
      EncodeLengthSite.counter, EncodeLengthSite.digit, EncodeLengthSite.value, Arm64.Reg.x11, Arm64.Reg.x3, Arm64.Reg.x4,
      regMem, nvMem] <;> rfl

end Rlp.ARM64
