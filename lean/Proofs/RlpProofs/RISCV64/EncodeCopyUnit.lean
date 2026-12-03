import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)

private abbrev scalar (instruction : Instruction) : Op :=
  .core (.core (.core (.scalar instruction)))

/-- Linked payload-copy body, from the byte load through the loop branch.
The final zero-count jump is a separate site. -/
def encodeCopyUnit : List (Nat × Op) :=
  [ (0xcc, scalar ⟨.load .byte 5 15 0,4⟩)
  , (0xd0, scalar ⟨.store .byte 5 10 0,4⟩)
  , (0xd4, scalar ⟨.addi 15 15 1,2⟩)
  , (0xd6, scalar ⟨.addi 10 10 1,2⟩)
  , (0xd8, scalar ⟨.addi 14 14 (-1#64),2⟩)
  , (0xda, scalar ⟨.branch .ne 14 0 (-14#64),2⟩) ]

def runEncodeCopyUnit (s : CPU) : CPU := applySites s encodeCopyUnit

theorem encode_copy_unit_sites :
    ∀ row ∈ encodeCopyUnit, Routine.encode.opAt row.1 = some row.2 := by
  have checked : encodeCopyUnit.all (fun row => decide
      (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row member => of_decide_eq_true (List.all_eq_true.mp checked row member)

theorem encode_copy_unit_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0xcc#64) :
    ControlPath .encode base s (positionRows s encodeCopyUnit) (runEncodeCopyUnit s) := by
  apply ControlPath.of_rows encodeCopyUnit encode_copy_unit_sites
  intro j bound
  change j < 6 at bound
  interval_cases j <;>
    simp only [encodeCopyUnit, List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil,
      Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, pc, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance, BitVec.add_assoc] <;> rfl

theorem encode_copy_unit_preserves (s : CPU) (r : Reg) (kept : r ∉ [5#5,10#5,14#5,15#5]) :
    (runEncodeCopyUnit s).reg r = s.reg r := by
  apply measure_frame_rows
  have checked : encodeCopyUnit.all (fun row =>
      (measureWrites row.2).all (fun dst => decide (dst ∈ ([5#5,10#5,14#5,15#5] : List Reg)))) = true := by
    decide +kernel
  intro row whereAt changed
  exact kept (of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp checked row whereAt) r changed))

private def copyRead (s : CPU) := encodeCopyUnit[0].2.step s
private def copyWrite (s : CPU) := encodeCopyUnit[1].2.step (copyRead s)
private def copySource (s : CPU) := encodeCopyUnit[2].2.step (copyWrite s)
private def copyDest (s : CPU) := encodeCopyUnit[3].2.step (copySource s)
private def copyCount (s : CPU) := encodeCopyUnit[4].2.step (copyDest s)

private theorem copy_read_reg (s : CPU) : (copyRead s).reg 5#5 =
    (s.mem.read8 (s.reg 15#5)).zeroExtend 64 := by
  change ((s.advance 4).put 5 ((s.mem.read8 (s.reg 15 + 0)).zeroExtend 64)).reg (5 : Reg) = _
  have nz : (5 : Reg) ≠ 0 := by decide
  have zeroAdd (a : Addr) : a + (0 : Addr) = a := BitVec.add_zero a
  simp only [Crypto.RISCV64.reg_put, if_neg nz, if_true, zeroAdd] <;> rfl

private theorem copy_write_mem (s : CPU) : (copyWrite s).mem =
    s.mem.write8 (s.reg 10#5) (s.mem.read8 (s.reg 15#5)) := by
  have source : (copyRead s).reg 5#5 = _ := copy_read_reg s
  have dest : (copyRead s).reg 10#5 = s.reg 10#5 :=
    measure_frame_op _ _ _ (by decide)
  have mem : (copyRead s).mem = s.mem := rfl
  change (copyRead s).mem.write8 ((copyRead s).reg 10#5 + 0#64)
    (((copyRead s).reg 5#5).setWidth 8) = _
  rw [source, dest, mem, BitVec.add_zero, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]

set_option maxHeartbeats 1500000 in
theorem encode_copy_unit_effect (s : CPU) :
    let out := runEncodeCopyUnit s
    out.pc = s.pc + (if s.reg 14#5 = 1#64 then 16#64 else 0#64) ∧
      out.reg 10#5 = s.reg 10#5 + 1#64 ∧ out.reg 14#5 = s.reg 14#5 - 1#64 ∧
      out.reg 15#5 = s.reg 15#5 + 1#64 ∧
      out.mem = s.mem.write8 (s.reg 10#5) (s.mem.read8 (s.reg 15#5)) := by
  let q := copyCount s
  have readFixed (r : Reg) (away : r ∉ [5#5]) : (copyRead s).reg r = s.reg r :=
    measure_frame_op _ _ _ away
  have storeKept (r : Reg) (away : r ∉ [5#5]) : (copyWrite s).reg r = s.reg r :=
    (show (copyWrite s).reg r = (copyRead s).reg r from rfl).trans (readFixed r away)
  have sourceFixed (r : Reg) (away : r ≠ 15#5) : (copySource s).reg r = (copyWrite s).reg r := by
    exact measure_frame_op encodeCopyUnit[2].2 _ _ (by
      change r ∉ [15#5]
      simpa only [List.mem_singleton] using away)
  have destFixed (r : Reg) (away : r ≠ 10#5) : (copyDest s).reg r = (copySource s).reg r := by
    exact measure_frame_op encodeCopyUnit[3].2 _ _ (by
      change r ∉ [10#5]
      simpa only [List.mem_singleton] using away)
  have sourcePlus : (copySource s).reg 15#5 = s.reg 15#5 + 1#64 := by
    have pre : (copyWrite s).reg 15#5 = s.reg 15#5 := storeKept _ (by decide)
    change (((copyWrite s).advance 2).put 15#5 ((copyWrite s).reg 15#5 + 1#64)).reg 15#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (show (15#5 : Reg) ≠ 0 by decide), if_pos rfl, pre]
  have destPlus : (copyDest s).reg 10#5 = s.reg 10#5 + 1#64 := by
    have pre : (copySource s).reg 10#5 = s.reg 10#5 :=
      (sourceFixed _ (by decide)).trans (storeKept _ (by decide))
    change (((copySource s).advance 2).put 10#5 ((copySource s).reg 10#5 + 1#64)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (show (10#5 : Reg) ≠ 0 by decide), if_pos rfl, pre]
  have counter : q.reg 14#5 = s.reg 14#5 - 1#64 := by
    have pre : (copyDest s).reg 14#5 = s.reg 14#5 :=
      (destFixed _ (by decide)).trans ((sourceFixed _ (by decide)).trans (storeKept _ (by decide)))
    change (((copyDest s).advance 2).put 14#5 ((copyDest s).reg 14#5 + (-1#64))).reg 14#5 = _
    rw [Crypto.RISCV64.reg_put, if_neg (show (14#5 : Reg) ≠ 0 by decide), if_pos rfl, pre,
      BitVec.sub_eq_add_neg]
  have readPC : (copyRead s).pc = s.pc + 4#64 := rfl
  have writePC : (copyWrite s).pc = (copyRead s).pc + 4#64 := rfl
  have sourcePC : (copySource s).pc = (copyWrite s).pc + 2#64 := rfl
  have destPC : (copyDest s).pc = (copySource s).pc + 2#64 := rfl
  have countPC : q.pc = (copyDest s).pc + 2#64 := rfl
  have headPC : q.pc = s.pc + 14#64 := by
    rw [countPC, destPC, sourcePC, writePC, readPC, BitVec.add_assoc, BitVec.add_assoc,
      BitVec.add_assoc, BitVec.add_assoc] <;> rfl
  have keepBranch (r : Reg) : (runEncodeCopyUnit s).reg r = q.reg r := by
    change (encodeCopyUnit[5].2.step q).reg r = q.reg r
    exact measure_frame_op _ _ _ (by change r ∉ ([] : List Reg); simp)
  have keepSource : q.reg 15#5 = (copySource s).reg 15#5 :=
    (measure_frame_op encodeCopyUnit[4].2 _ _ (by decide)).trans
      (measure_frame_op encodeCopyUnit[3].2 _ _ (by decide))
  have keepDest : q.reg 10#5 = (copyDest s).reg 10#5 := measure_frame_op encodeCopyUnit[4].2 _ _ (by decide)
  have branchMem (before : CPU) : (encodeCopyUnit[5].2.step before).mem = before.mem := by
    simp [encodeCopyUnit, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
    split <;> rfl
  refine ⟨?_, (keepBranch _).trans (keepDest.trans destPlus), (keepBranch _).trans counter,
    (keepBranch _).trans (keepSource.trans sourcePlus), ?_⟩
  · change (encodeCopyUnit[5].2.step q).pc = _
    have zeroReg : q.reg 0 = 0 := Crypto.RISCV64.reg_zero q
    have fall :
        (encodeCopyUnit[5].2.step q).pc = q.pc +
          (if q.reg 14#5 = 0#64 then 2#64 else -14#64) := by
      simp [encodeCopyUnit, Op.step, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
        Crypto.RISCV64.Branch.taken, zeroReg, CPU.advance]
      split <;> simp_all
    have isLast : s.reg 14#5 - 1#64 = 0#64 ↔ s.reg 14#5 = 1#64 := by
      constructor
      · intro h
        have same := congrArg (fun v : Addr => v + 1#64) h
        change s.reg 14#5 - 1#64 + 1#64 = 0#64 + 1#64 at same
        rwa [BitVec.sub_add_cancel, BitVec.zero_add] at same
      · intro h
        rw [h, BitVec.sub_self]
    rw [fall, headPC, counter, BitVec.add_assoc]
    simp only [isLast]
    split <;> simp
  · change (encodeCopyUnit[5].2.step q).mem = _
    rw [branchMem]
    change (copyWrite s).mem = _
    exact copy_write_mem s

#print axioms encode_copy_unit_control
#print axioms encode_copy_unit_effect

end Rlp.RISCV64
