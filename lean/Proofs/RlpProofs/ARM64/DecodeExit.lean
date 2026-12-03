import RlpProofs.ARM64.Schedule
import RlpProofs.ARM64.MeasureEntry

import RlpProofs.ARM64.DecodeEvents

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Reference
open Rlp.Baseline (Event)

inductive DecodeExit where
  | ok | empty | short | truncated | trailing | negative | nonCanonical

def DecodeExit.status : DecodeExit → Status
  | .ok => .ok
  | .empty => .empty
  | .short => .bufferTooSmall
  | .truncated => .truncated
  | .trailing => .trailingBytes
  | .negative => .negativeLength
  | .nonCanonical => .nonCanonical

def DecodeExit.offset : DecodeExit → Nat
  | .ok => 0x1fc
  | .empty => 0x204
  | .short => 0x20c
  | .truncated => 0x214
  | .trailing => 0x21c
  | .negative => 0x224
  | .nonCanonical => 0x22c

private def DecodeExit.mov (exit : DecodeExit) : Arm64.Instr :=
  .moveWide .W64 .MOVZ .x0 (BitVec.ofNat 16 exit.status.code) 0

set_option maxRecDepth 16384 in
private theorem DecodeExit.sites (exit : DecodeExit) :
    imageInstruction exit.offset = some exit.mov ∧ imageInstruction (exit.offset+4) = some (.ret .x30) ∧
    exit.offset+8 ≤ imageBytes := by cases exit <;> decide +kernel

abbrev CodeProtected (P : Addr → Prop) (base : Addr) :=
  ∀ off, off < imageBytes → P (base + BitVec.ofNat 64 off)

theorem fetch_protected {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (code : CodeProtected P base) {off : Nat} (endBound : off+4 ≤ imageBytes)
    (pc : s.pc = base + BitVec.ofNat 64 off) : ∀ i, i < 4 → P (s.pc + BitVec.ofNat 64 i) := by
  intro i inside
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact code (off+i) (by omega)

structure DecodeReturn (P : Addr → Prop) (base : Addr) (exit : DecodeExit) (s out : Arm64.State)
    (trace : List Event) : Prop where
  path : ProtectedPath P base (s.readReg64 .x30) s trace out
  steps : trace.length = 2
  status : out.status = .Running
  pc : out.pc = s.readReg64 .x30
  code : out.readReg64 .x0 = BitVec.ofNat 64 exit.status.code
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  saved : nonvolatile out = nonvolatile s
  vectors : out.vregs = s.vregs
  events : trace = decodeStraight (base+BitVec.ofNat 64 exit.offset) s.sp 2

/-- All seven linked decoder status tails retire the actual MOVZ and RET.
Their register, memory and trace postconditions apply to each incoming error path. -/
theorem DecodeExit.returns (exit : DecodeExit) {P : Addr → Prop} {base : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 exit.offset) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    ∃ out trace, DecodeReturn P base exit s out trace := by
  let value := (BitVec.ofNat 16 exit.status.code).zeroExtend 64
  let one := (s.writeReg64 .x0 value).advancePC
  let out := one.setPC (s.readReg64 .x30)
  have first := step_loaded (state := s) (base := base) (offset := exit.offset)
    (by cases exit <;> decide) exit.sites.1 pc mapped running
  have mov : Arm64.Step (program base) s one := by
    simpa (config := {decide := true}) [one, value, DecodeExit.mov, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.writeReg] using first
  have next : one.pc = base + BitVec.ofNat 64 (exit.offset+4) := by
    simp [one, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have linkage : one.readReg64 .x30 = s.readReg64 .x30 := by simp [one,Arm64.Reg.x0,Arm64.Reg.x30]
  have last := step_loaded (state := one) (base := base) (offset := exit.offset+4)
    (by cases exit <;> decide) exit.sites.2.1 next (by exact mapped) (by exact running)
  have ret : Arm64.Step (program base) one out := by
    simpa [out,Arm64.Program.evalInst,Arm64.execInstWithSvc,linkage] using last
  have limit := exit.sites.2.2
  have checkedMov := ProtectedRetirement.of_step (by cases exit <;> decide : exit.offset < 2^64)
    exit.sites.1 pc mapped running (by exact running) mov (by rfl) (fetch_protected code (by omega) pc)
    (by simp [ProtectedAccesses,DecodeExit.mov,dataAccesses])
  have checkedRet := ProtectedRetirement.of_step (by cases exit <;> decide : exit.offset+4 < 2^64)
    exit.sites.2.1 next (by exact mapped) (by exact running) (by exact running) ret (by rfl)
    (fetch_protected code (by omega) next) (by simp [ProtectedAccesses,dataAccesses])
  have path := ProtectedPath.more checkedMov (by rfl)
    (ProtectedPath.finish (ret := s.readReg64 .x30) checkedRet (by simp [returnsTo,out]))
  refine ⟨out,_,⟨path,rfl,running,rfl,?_,rfl,rfl,?_,rfl,?_⟩⟩
  · change one.readReg64 .x0 = _
    simp (config := {decide := true}) [one,value,Arm64.Reg.x0]
    cases exit <;> decide
  · change nonvolatile one = nonvolatile s
    simp (config := {decide := true}) [one,Arm64.Reg.x0]

  · rw [←pc]; cases exit <;> rfl

end Rlp.ARM64
