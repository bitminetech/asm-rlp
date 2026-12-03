import RlpProofs.RISCV64.ControlPath

namespace Rlp.RISCV64
open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference

inductive DecodeExit where
  | ok | empty | short | truncated | trailing | negative | nonCanonical

def DecodeExit.status : DecodeExit → Status
  | .ok => .ok
  | .short => .bufferTooSmall
  | .empty => .empty
  | .truncated => .truncated
  | .trailing => .trailingBytes
  | .negative => .negativeLength
  | .nonCanonical => .nonCanonical

def DecodeExit.offset : DecodeExit → Nat
  | .ok => 0x1b2 | .empty => 0x1b6 | .short => 0x1ba | .truncated => 0x1be
  | .trailing => 0x1c2 | .negative => 0x1c6 | .nonCanonical => 0x1ca

def DecodeExit.resultInstruction (e : DecodeExit) : Op :=
  .core (.core (.core (.scalar ⟨.addi 10 0 (BitVec.ofNat 64 e.status.code),2⟩)))

theorem DecodeExit.sites (e : DecodeExit) :
    Routine.decode.opAt e.offset = some e.resultInstruction ∧ Routine.decode.opAt (e.offset+2) = some measureRet := by
  cases e <;> decide +kernel

/-- Each two-instruction compressed epilogue loads the documented status into
a0, preserves all other registers and memory, and returns to the caller. -/
theorem DecodeExit.effect (e : DecodeExit) (s : CPU) :
    let out := measureRet.step (e.resultInstruction.step s)
    out.reg 10 = BitVec.ofNat 64 e.status.code ∧ out.pc = s.reg 1 &&& ~~~(1#64) ∧
      out.mem = s.mem ∧ ∀ r, r ≠ 10 → out.reg r = s.reg r := by
  let t := (s.advance 2).put 10#5 (s.reg 0#5 + BitVec.ofNat 64 e.status.code)
  change t.reg 10#5 = _ ∧ (t.reg 1#5 &&& ~~~(1#64)) = _ ∧ t.mem = s.mem ∧ ∀ r, r ≠ 10 → t.reg r = s.reg r
  refine ⟨?_,by simp [t],rfl,?_⟩
  · dsimp only [t]
    rw [Crypto.RISCV64.reg_put]
    simp [CPU.reg]
  · intro r hr
    have ne : r ≠ 10#5 := hr
    by_cases zero : r = 0#5
    · simp [zero,CPU.reg]
    · simp [t,zero,ne]

theorem DecodeExit.control (e : DecodeExit) {base : Addr} (s : CPU) (pc : s.pc = Routine.decode.address base+BitVec.ofNat 64 e.offset) :
    let mid := e.resultInstruction.step s
    ControlPath .decode base s [(s,e.resultInstruction),(mid,measureRet)] (measureRet.step mid) := by
  dsimp only
  refine .cons (by exact pc) e.sites.1 (.cons ?_ e.sites.2 (.nil _))
  change s.pc+2#64 = Routine.decode.address base+BitVec.ofNat 64 (e.offset+2)
  rw [pc,BitVec.ofNat_add,BitVec.add_assoc]

end Rlp.RISCV64
