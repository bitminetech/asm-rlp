import RlpProofs.RISCV64.MeasureReverse
import RlpProofs.RISCV64.MeasureRecordScope
import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureHeaderScope
import RlpProofs.RISCV64.MeasureControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- Run the entire mathematical reverse induction over the linked record bodies.
    On success every scratch length is exact. On overflow the highest failing
    record is identified and every later slot already contains its final word. -/
theorem measure_reverse_scoped {items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {p : Rlp.Baseline.Placement} {itemRegion dataRegion scratchRegion : Crypto.Baseline.Region}
    {itemsOff dataOff : Nat} {frozen : Crypto.Baseline.Memory}
    (rootItems : ItemsAt frozen itemRegion itemsOff rs)
    (rootData : ByteListAt frozen dataRegion dataOff data)
    (itemAddrEq : items = itemRegion.base + BitVec.ofNat 64 itemsOff)
    (dataAddrEq : bytes = dataRegion.base + BitVec.ofNat 64 dataOff)
    (scratchAddrEq : scratch = scratchRegion.base)
    (scratchFits : scratchSize rs.size ≤ scratchRegion.bytes)
    (scratchValid : scratchRegion.Valid) (scratchAligned : scratchRegion.base.toNat % 8 = 0)
    {n : Nat} {s : CPU} (wf : WellFormed rs data) (ordered : n ≤ rs.size)
    (spanFits : scratchSize rs.size < 2^64)
    (entry : ReverseEntry p.code.base items bytes scratch n s)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (suffix : MeasuredSuffix s scratch rs data n)
    (frame : MeasureDataFrame items bytes scratch rs data) :
    let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
    ∃ (out : CPU) (count : Nat) (over : Bool), ScopedControl .measure call p s out count ∧
      count ≤ 80 * n + 11 * childIterations rs n + 1 ∧
      MeasureItems out items rs ∧ BytesAt out.mem.read8 bytes 0 data ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → out.reg r = s.reg r) ∧
      (if over then out.pc = Routine.measure.address p.code.base + 0xca#64 ∧
          ∃ j < n, wordLimit ≤ subtreeLength rs data j ∧ MeasuredSuffix out scratch rs data (j + 1)
        else out.pc = Routine.measure.address p.code.base + 0xc2#64 ∧ MeasuredSuffix out scratch rs data 0) := by
  let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
  induction n generalizing s with
  | zero =>
    have pos : s.reg 14#5 = 0#64 := entry.pos
    let out := measureOuterGuard.step s
    obtain ⟨pc, regs, mem⟩ := measure_outer_done s pos
    have memEq : out.mem = s.mem := mem
    have regsEq : out.regs = s.regs := regs
    have nextPC : out.pc = Routine.measure.address p.code.base + 0xc2#64 := by
      rw [pc, entry.pc, BitVec.add_assoc]
      rfl
    have scopeProof : ScopedControl .measure call p s out 1 :=
      ⟨_, .cons entry.pc (by decide +kernel) (.nil _), by change 1 ≤ 1; decide,
        free_rows [(0, measureOuterGuard)] s (by decide)⟩
    refine ⟨out, 1, false, scopeProof, by simp [childIterations], ?_, ?_, ?_, ?_⟩
    · intro j valid
      simpa only [memEq] using table j valid
    · intro lane
      simpa only [memEq] using payload lane
    · intro r _ _
      simp only [CPU.reg, regsEq]
    · exact ⟨nextPC, fun j lo hi => by simpa only [memEq] using suffix j lo hi⟩
  | succ i ih =>
    have inside : i < rs.size := by omega
    have limit : rs.size < 2^64 := by unfold scratchSize at spanFits; omega
    obtain ⟨value, count, ran, bodyBound, bodyMem, index, scratchReg, regs, result⟩ :=
      measure_record_scoped rootItems rootData itemAddrEq dataAddrEq scratchAddrEq scratchFits scratchValid
        scratchAligned s wf inside limit entry.items entry.bytes entry.scratch entry.pos entry.pc table payload suffix
    by_cases overflow : wordLimit ≤ subtreeLength rs data i
    · rw [if_pos overflow] at result
      refine ⟨value, count, true, ran, ?_, ?_, ?_, regs, ?_⟩
      · rw [childIterations]
        omega
      · intro j valid
        simpa only [bodyMem] using table j valid
      · intro lane
        simpa only [bodyMem] using payload lane
      · exact ⟨result, i, by omega, overflow, fun j lo hi => by simpa only [bodyMem] using suffix j lo hi⟩
    · rw [if_neg overflow] at result
      let next := runMeasureStore value
      have allFits : subtreeLength rs data i < 2^64 := Nat.lt_of_not_ge overflow
      obtain ⟨loop, memAfter, current⟩ :=
        measure_store_effect value result.1 scratchReg index result.2 allFits
      have memEq : next.mem = s.mem.write64 (cellAt scratch i) (BitVec.ofNat 64 (subtreeLength rs data i)) := by
        simpa only [bodyMem] using memAfter
      have kept : FixedMeasureRegs value next := fixed_rows measureStore value (by decide +kernel)
      have keptBase := (kept 13#5 (by decide)).trans ((regs 13#5 (by decide) (by decide)).trans entry.items)
      have keptBytes := (kept 15#5 (by decide)).trans ((regs 15#5 (by decide) (by decide)).trans entry.bytes)
      have updated : ReverseEntry p.code.base items bytes scratch i next :=
        ⟨loop, keptBase, keptBytes, (kept 16#5 (by decide)).trans scratchReg, (kept 14#5 (by decide)).trans index⟩
      have scanned := extend_suffix spanFits suffix current memEq
      obtain ⟨tableSame, payloadSame⟩ := measure_data_kept (value := subtreeLength rs data i) frame inside table payload
      have nowTable : MeasureItems next items rs := by
        intro j valid
        simpa only [memEq] using tableSame j valid
      have nowData : BytesAt next.mem.read8 bytes 0 data := by
        intro lane
        simpa only [memEq] using payloadSame lane
      obtain ⟨out, nextCount, over, tail, budget, outTable, outData, outRegs, finish⟩ :=
        ih (by omega : i ≤ rs.size) updated nowTable nowData scanned
      have stores : ScopedControl .measure call p value next 4 :=
        ⟨_, measure_store_control value result.1, by change 4 ≤ 4; decide,
          measure_store_operands value index (by simpa only [scratchAddrEq] using scratchReg)
            inside scratchFits scratchValid scratchAligned⟩
      refine ⟨out, count + 4 + nextCount, over, (ran.append stores).append tail,
        ?_, outTable, outData, ?_, ?_⟩
      · rw [childIterations]
        omega
      · intro r member different
        exact (outRegs r member different).trans ((kept r member).trans (regs r member different))
      · cases over with
        | false => exact finish
        | true =>
          obtain ⟨finalPC, j, jInside, violated, checked⟩ := finish
          exact ⟨finalPC, j, by omega, violated, checked⟩


#print axioms measure_reverse_scoped

end Rlp.RISCV64
