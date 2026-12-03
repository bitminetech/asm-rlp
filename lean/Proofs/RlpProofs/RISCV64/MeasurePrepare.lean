import RlpProofs.RISCV64.MeasureReverse

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Rlp.Reference Rlp.Layout

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def scratchBaseOp : Op := scalar ⟨.addi 16 12 8, 4⟩

theorem scratchBaseSite : Routine.measure.opAt 0x18 = some scratchBaseOp := by decide +kernel

def measurePrepared (s : CPU) : CPU := scratchBaseOp.step (runMeasurePrelude s)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
/-- The measured routine's linked prelude prepares the reverse loop as long
    as the four header reads describe a sufficient scratch extent. -/
theorem measure_prepare {items bytes scratch base : Addr}
    {itemsOffset dataOffset count extent capacity : Nat} (s : CPU)
    (entry : s.pc = Routine.measure.address base)
    (itemBase : s.reg 10#5 = items) (dataBase : s.reg 11#5 = bytes) (scratchBase : s.reg 12#5 = scratch)
    (itemOff : WordAt s.mem.read8 items 8 itemsOffset)
    (itemCount : WordAt s.mem.read8 items 16 count)
    (dataOff : WordAt s.mem.read8 bytes 8 dataOffset)
    (scratchCap : WordAt s.mem.read8 scratch 0 capacity)
    (header : 24 ≤ itemsOffset) (fits : itemsOffset + 32 * count ≤ extent) (limit : extent < wordLimit)
    (enough : scratchSize count ≤ capacity) :
    let out := measurePrepared s
    ReverseEntry base (items + BitVec.ofNat 64 itemsOffset) (bytes + BitVec.ofNat 64 dataOffset) scratch count out ∧
      out.mem = s.mem ∧ out.reg 1#5 = s.reg 1#5 := by
  have head := measure_prelude_effect s
    (by simpa [itemBase] using itemOff) (by simpa [itemBase] using itemCount)
    (by simpa [dataBase] using dataOff) (by simpa [scratchBase] using scratchCap)
    header fits limit
  obtain ⟨itemAddr, size, dataAddr, _, _, pc, unchanged⟩ := head
  let prepared := runMeasurePrelude s
  have concretePC : prepared.pc = Routine.measure.address base + 0x18#64 := by
    rw [pc, if_neg (Nat.not_lt_of_ge enough), entry]
  have keep (r : Crypto.RISCV64.Reg) (stored : r ∈ ([1,12] : List Crypto.RISCV64.Reg)) :
      prepared.reg r = s.reg r := by
    have checked : ([1,12] : List Crypto.RISCV64.Reg).all
        (fun r => measurePrelude.all (fun row => decide (r ∉ measureWrites row.2))) = true := by decide +kernel
    apply measure_frame_rows
    intro row site
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r stored) row site)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, unchanged, ?_⟩
  · change prepared.pc + 4#64 = _
    rw [concretePC, BitVec.add_assoc]
    rfl
  · have unchanged13 : (measurePrepared s).reg 13#5 = prepared.reg 13#5 := measure_frame_op scratchBaseOp _ _ (by decide)
    exact unchanged13.trans (by simpa [itemBase] using itemAddr)
  · have unchanged15 : (measurePrepared s).reg 15#5 = prepared.reg 15#5 := measure_frame_op scratchBaseOp _ _ (by decide)
    exact unchanged15.trans (by simpa [dataBase] using dataAddr)
  · have unchanged12 := (keep 12#5 (by decide)).trans scratchBase
    change ((prepared.advance 4).put 16#5 (prepared.reg 12#5 + 8#64)).reg 16#5 = _
    simp [unchanged12]
  · exact (measure_frame_op scratchBaseOp prepared 14#5 (by decide)).trans size
  · exact (measure_frame_op scratchBaseOp prepared 1#5 (by decide)).trans (keep 1#5 (by decide))

#print axioms measure_prepare

end Rlp.RISCV64
