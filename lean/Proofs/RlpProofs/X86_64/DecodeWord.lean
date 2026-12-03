import Std.Tactic.BVDecide
import RlpProofs.X86_64.Layout
import Arm64.Trusted.ISA.Memory

namespace Rlp.X86_64
open X86

/-- Pointwise byte representation used to compare the decoder's output
    edits. Access authority on the actual x86-64 CPU is checked separately. -/
def decodeBytes (m : Mem) : Arm64.Memory := Arm64.Memory.ofFn m.read (fun _ => some Arm64.Perm.rw)

@[simp] theorem decodeBytes_read (m : Mem) (a : Val) : (decodeBytes m).read8 a = m.read a := rfl

theorem decodeBytes_write (m : Mem) (a : Val) (v : BitVec 8) :
    decodeBytes (m.write a v) = (decodeBytes m).write8 a v := by
  apply Arm64.Memory.ext
  funext b
  by_cases h : b = a
  · subst b
    simp [decodeBytes,Arm64.Memory.ofFn,Arm64.Memory.write8,Arm64.Memory.rawPerm,Arm64.Perm.rw]
  · simp [decodeBytes,Arm64.Memory.ofFn,Arm64.Memory.write8,h]

private theorem byte_lanes (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    let w := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0
    b0 = (w >>> (0:Nat)).setWidth 8 ∧
    b1 = (w >>> (8:Nat)).setWidth 8 ∧
    b2 = (w >>> (16:Nat)).setWidth 8 ∧
    b3 = (w >>> (24:Nat)).setWidth 8 ∧
    b4 = (w >>> (32:Nat)).setWidth 8 ∧
    b5 = (w >>> (40:Nat)).setWidth 8 ∧
    b6 = (w >>> (48:Nat)).setWidth 8 ∧
    b7 = (w >>> (56:Nat)).setWidth 8 := by
  dsimp only
  repeat' apply And.intro
  all_goals bv_decide

theorem decodeBytes_readWord (m : Mem) (a : Val) :
    (decodeBytes m).read64 a = m.readSize .q a := by
  let word := (decodeBytes m).read64 a
  have lane (j : Nat) (small : j < 8) : m.read (a+BitVec.ofNat 64 j) = (word >>> (8*j)).setWidth 8 := by
    have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
    have lanes := byte_lanes (m.read (a+0)) (m.read (a+1)) (m.read (a+2)) (m.read (a+3))
      (m.read (a+4)) (m.read (a+5)) (m.read (a+6)) (m.read (a+7))
    obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := lanes
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  symm
  apply BitVec.eq_of_getLsbD_eq
  intro i bounded
  change (m.readN a 8).getLsbD i = word.getLsbD i
  rw [readN_bytes m 8 a word lane i]
  simp [show i < 8*8 by omega]

theorem decodeBytes_writeWord (m : Mem) (a v : Val) :
    decodeBytes (m.writeSize .q a v) = (decodeBytes m).write64 a v := by
  simp only [Mem.writeSize,Size.bytes,Mem.writeN,decodeBytes_write,Arm64.Memory.write64,BitVec.add_assoc,BitVec.add_zero]
  congr 2 <;> first | rfl | bv_decide

#print axioms decodeBytes_readWord
#print axioms decodeBytes_writeWord
end Rlp.X86_64
