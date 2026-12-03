import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)

inductive EncodeShortPrefix where
  | bytes | list

def EncodeShortPrefix.offset : EncodeShortPrefix → Nat
  | .bytes => 0x92
  | .list => 0xf0

def EncodeShortPrefix.tag : EncodeShortPrefix → Nat
  | .bytes => 0x80
  | .list => 0xbf

def EncodeShortPrefix.join : EncodeShortPrefix → Nat
  | .bytes => 0xca
  | .list => 0x138

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def EncodeShortPrefix.sites (mode : EncodeShortPrefix) : List (Nat × Op) :=
  let start := mode.offset
  [ (start, scalar ⟨.addi 5 14 (BitVec.ofNat 64 mode.tag),4⟩)
  , (start+4, scalar ⟨.store .byte 5 10 0,4⟩)
  , (start+8, scalar ⟨.addi 10 10 1,2⟩)
  , (start+10, scalar ⟨.jump (BitVec.ofNat 64 (mode.join - (start+10))),2⟩) ]

theorem EncodeShortPrefix.linked (mode : EncodeShortPrefix) :
    ∀ row ∈ mode.sites, Routine.encode.opAt row.1 = some row.2 := by
  have checked : mode.sites.all (fun row =>
      decide (Routine.encode.opAt row.1 = some row.2)) = true := by cases mode <;> decide +kernel
  exact fun row here => of_decide_eq_true (List.all_eq_true.mp checked row here)

theorem EncodeShortPrefix.control (mode : EncodeShortPrefix) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 mode.offset) :
    ControlPath .encode base s (positionRows s mode.sites) (applySites s mode.sites) := by
  apply ControlPath.of_rows mode.sites mode.linked
  intro i within
  change i < 4 at within
  interval_cases i <;> cases mode <;>
    simp only [EncodeShortPrefix.sites, EncodeShortPrefix.offset, EncodeShortPrefix.tag,
      EncodeShortPrefix.join, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, pc, BitVec.add_assoc] <;> rfl

private def shortTag (mode : EncodeShortPrefix) (s : CPU) : CPU :=
  (s.advance 4).put 5 (s.reg 14 + BitVec.ofNat 64 mode.tag)

private def shortStore (mode : EncodeShortPrefix) (s : CPU) : CPU :=
  let tagged := shortTag mode s
  (tagged.advance 4).write (tagged.mem.write8 (tagged.reg 10 + 0) ((tagged.reg 5).setWidth 8))

private def shortAdvance (mode : EncodeShortPrefix) (s : CPU) : CPU :=
  let stored := shortStore mode s
  (stored.advance 2).put 10 (stored.reg 10 + 1)

private theorem short_as (mode : EncodeShortPrefix) (s : CPU) :
    let q := shortAdvance mode s
    applySites s mode.sites =
      ⟨q.pc + BitVec.ofNat 64 (mode.join - (mode.offset + 10)), q.regs, q.mem⟩ := rfl

theorem EncodeShortPrefix.effects (mode : EncodeShortPrefix) (s : CPU) {base : Addr} {value : Nat}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 mode.offset)
    (word : s.reg 14#5 = BitVec.ofNat 64 value) :
    let out := applySites s mode.sites
    out.pc = Routine.encode.address base + BitVec.ofNat 64 mode.join ∧
      out.reg 10#5 = s.reg 10#5 + 1#64 ∧
      out.mem = s.mem.write8 (s.reg 10#5) (BitVec.ofNat 8 (value + mode.tag)) := by
  let tagged := shortTag mode s
  let stored := shortStore mode s
  let next := shortAdvance mode s
  have beforePC : next.pc = s.pc + 10#64 := by
    change s.pc + 4#64 + 4#64 + 2#64 = _
    rw [BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have taggedByte : tagged.reg 5#5 = BitVec.ofNat 64 (value + mode.tag) := by
    change ((s.advance 4).put 5 (s.reg 14 + BitVec.ofNat 64 mode.tag)).reg 5#5 = _
    rw [Crypto.RISCV64.reg_put]
    change s.reg 14#5 + BitVec.ofNat 64 mode.tag = _
    rw [word, BitVec.ofNat_add]
  have original : tagged.reg 10#5 = s.reg 10#5 := by
    change ((s.advance 4).put 5 (s.reg 14 + BitVec.ofNat 64 mode.tag)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]
    rfl
  have stepDest : next.reg 10#5 = s.reg 10#5 + 1#64 := by
    change ((stored.advance 2).put 10 (stored.reg 10 + 1)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]
    change tagged.reg 10#5 + 1#64 = _
    rw [original]
  have stepMem : next.mem = s.mem.write8 (s.reg 10#5) (BitVec.ofNat 8 (value + mode.tag)) := by
    have simple : tagged.mem = s.mem := rfl
    change tagged.mem.write8 (tagged.reg 10#5 + 0#64) ((tagged.reg 5#5).setWidth 8) = _
    rw [simple, original, BitVec.add_zero, taggedByte, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64)]
  dsimp only
  rw [short_as]
  change next.pc + BitVec.ofNat 64 (mode.join - (mode.offset + 10)) = _ ∧
    next.reg 10#5 = _ ∧ next.mem = _
  refine ⟨?_, stepDest, stepMem⟩
  rw [beforePC, pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  cases mode <;> rfl

theorem EncodeShortPrefix.keeps (mode : EncodeShortPrefix) (s : CPU) (r : Reg)
    (stable : r ∉ [5#5, 10#5]) : (applySites s mode.sites).reg r = s.reg r := by
  apply measure_frame_rows
  have check : mode.sites.all (fun row => (measureWrites row.2).all (fun dst =>
      decide (dst ∈ ([5#5,10#5] : List Reg)))) = true := by cases mode <;> decide +kernel
  intro row seen changed
  exact stable (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row seen) r changed))

#print axioms EncodeShortPrefix.control
#print axioms EncodeShortPrefix.effects

end Rlp.RISCV64
