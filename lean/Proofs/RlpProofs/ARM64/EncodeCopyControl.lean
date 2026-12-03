import RlpProofs.ARM64.EncodeCopyPair
import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- Dispatch the word loop using the actual unsigned length test. -/
theorem encode_copy_word_check {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x474#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let next := if (s.readReg64 .x4).toNat < 8 then base + 0x48c#64 else base + 0x47c#64
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp]
      ((comparedState s 4 (.imm 8)).setPC next) := by
  have physical := compare_branch (ret := ret) (off := 0x474) 4 (.imm 8) .lt 0x14#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  rw [pc] at physical ⊢
  simpa [UnsignedTest.test, CompareOperand.value, Arm64.Reg.x4, BitVec.add_assoc] using physical

/-- In the tail loop, a zero length goes directly to the next table record. -/
theorem encode_copy_tail_check {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x48c#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let next := if s.readReg64 .x4 = 0#64 then base + 0x4fc#64 else base + 0x490#64
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (s.setPC next) := by
  have physical := zero_branch (ret := ret) (off := 0x48c) 4 0x70#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) pc mapped live code
  rw [pc] at physical ⊢
  simpa [Arm64.Reg.x4, BitVec.add_assoc] using physical

def EncodeCopyWidth.counterDelta : EncodeCopyWidth → BitVec 12
  | .word => 8 | .byte => 1

def EncodeCopyWidth.loopHead : EncodeCopyWidth → Nat
  | .word => 0x474 | .byte => 0x48c

private def EncodeCopyWidth.loopDisplacement : EncodeCopyWidth → Addr
  | .word => -20#64 | .byte => -16#64

private theorem EncodeCopyWidth.back_edges (kind : EncodeCopyWidth) :
    imageInstruction (kind.offset + 8) =
      some (.addSubImm .W64 .SUB .x4 .x4 kind.counterDelta false) ∧
    imageInstruction (kind.offset + 12) = some (.b kind.loopDisplacement) := by
  cases kind <;> decide +kernel

/-- The two native instructions after each copy decrement the live byte
count by the copied width and jump back to their own loop header. -/
theorem EncodeCopyWidth.repeat_pair (kind : EncodeCopyWidth)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + BitVec.ofNat 64 (kind.offset + 8))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running)
    (code : CodeProtected P base) :
    let reduced := s.writeReg64 .x4 (s.readReg64 .x4 - kind.counterDelta.zeroExtend 64)
    let next := reduced.setPC (base + BitVec.ofNat 64 kind.loopHead)
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp] next := by
  let reduced := s.writeReg64 .x4 (s.readReg64 .x4 - kind.counterDelta.zeroExtend 64)
  let before := reduced.advancePC
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] before :=
    scalar_imm true 4 4 kind.counterDelta (by rw [imageBytes_eq]; cases kind <;> decide)
      kind.back_edges.1 pc mapped live code
  have next : before.pc = base + BitVec.ofNat 64 (kind.offset + 12) := by
    simp [before, reduced, pc, BitVec.ofNat_add, BitVec.add_assoc]
    cases kind <;> rfl
  have second := unconditional_branch (s := before) (ret := ret) kind.loopDisplacement
    (by rw [imageBytes_eq]; cases kind <;> decide) kind.back_edges.2 next (by exact mapped) (by exact live) code
  have dest : before.pc + kind.loopDisplacement = base + BitVec.ofNat 64 kind.loopHead := by
    rw [next, BitVec.add_assoc]
    cases kind <;> rfl
  rw [dest] at second
  exact first.append second

end Rlp.ARM64
