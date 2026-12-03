import RlpProofs.RISCV64.MeasureReverse
import RlpProofs.RISCV64.MeasureRecordEvents
import RlpProofs.RISCV64.MeasureWrittenSlot
import RlpProofs.RISCV64.MeasureOperands
import RlpProofs.RISCV64.MeasureHeaderScope
import RlpProofs.RISCV64.MeasureControl
import RlpProofs.MeasureWrittenRange

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (write64_cells_outside)
open Rlp.Baseline (Event)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- Run the entire mathematical reverse induction over the linked record bodies.
    On success every scratch length is exact. On overflow the highest failing
    record is identified and every later slot already contains its final word. -/
theorem measure_reverse_events {items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {p : Rlp.Baseline.Placement} {itemRegion dataRegion scratchRegion : Crypto.Baseline.Region}
    {itemsOff dataOff : Nat} {frozen : Crypto.Baseline.Memory}
    (rootItems : ItemsAt frozen itemRegion itemsOff rs)
    (rootData : ByteListAt frozen dataRegion dataOff data)
    (itemAddrEq : items = itemRegion.base + BitVec.ofNat 64 itemsOff)
    (dataAddrEq : bytes = dataRegion.base + BitVec.ofNat 64 dataOff)
    (scratchAddrEq : scratch = scratchRegion.base)
    {n : Nat} {s : CPU} (wf : WellFormed rs data) (ordered : n ≤ rs.size)
    (spanFits : scratchSize rs.size < 2^64)
    (entry : ReverseEntry p.code.base items bytes scratch n s)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (suffix : MeasuredSuffix s scratch rs data n)
    (frame : MeasureDataFrame items bytes scratch rs data) :
    let call := Call.measure itemRegion dataRegion scratchRegion itemsOff dataOff rs data
    ∃ (out : CPU) (rows : List (CPU × Op)) (count : Nat) (over : Bool),
      ControlPath .measure p.code.base s rows out ∧
      blockObservations rows = (measureLoopEvents items bytes scratch rs data n).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ∧
      count ≤ 80 * n + 11 * childIterations rs n + 1 ∧
      MeasureItems out items rs ∧ BytesAt out.mem.read8 bytes 0 data ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → out.reg r = s.reg r) ∧
      (over = false ↔ measureStoreCutoff rs data n = 0) ∧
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
    have path : ControlPath .measure p.code.base s [(s, measureOuterGuard)] out :=
      .cons entry.pc (by decide +kernel) (.nil _)
    have canonical : blockObservations [(s,measureOuterGuard)] =
        (measureLoopEvents items bytes scratch rs data 0).map
          (MeasureEventSite.atBase (Routine.measure.address p.code.base)) := by
      simp [blockObservations, stripEvent, observation, measureLoopEvents, MeasureEventSite.atBase,
        bareSites, measureOuterGuard, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
        Crypto.RISCV64.Op.accesses, entry.pc]
    refine ⟨out, _, 1, false, path, canonical, by simp [childIterations], ?_, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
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
      measure_record_events rootItems rootData itemAddrEq dataAddrEq scratchAddrEq s wf inside limit entry.items entry.bytes entry.scratch entry.pos entry.pc table payload suffix
    obtain ⟨bodyRows, bodyPath, bodyTrace⟩ := ran
    by_cases overflow : wordLimit ≤ subtreeLength rs data i
    · rw [if_pos overflow] at result
      refine ⟨value, bodyRows, count, true, bodyPath, ?_, ?_, ?_, ?_, regs, ?_, ?_⟩
      · simpa only [measureLoopEvents, if_neg (Nat.not_lt_of_ge overflow), List.append_nil] using bodyTrace
      · rw [childIterations]
        omega
      · intro j valid
        simpa only [bodyMem] using table j valid
      · intro lane
        simpa only [bodyMem] using payload lane
      · simp only [measureStoreCutoff, if_pos overflow, Bool.true_eq_false, Nat.succ_ne_zero]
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
      let storeRows := positionRows value measureStore
      have storePath : ControlPath .measure p.code.base value storeRows next :=
        measure_store_control value result.1
      have storeTrace := measure_store_event_blocks value result.1 index scratchReg
      obtain ⟨out, tailRows, nextCount, over, tailPath, tailTrace, budget, outTable, outData, outRegs, exitClass, finish⟩ :=
        ih (by omega : i ≤ rs.size) updated nowTable nowData scanned
      refine ⟨out, bodyRows ++ (storeRows ++ tailRows), count + 4 + nextCount, over,
        bodyPath.append (storePath.append tailPath), ?_, ?_, outTable, outData, ?_, ?_, ?_⟩
      · unfold blockObservations at *
        simp only [measureLoopEvents, if_pos (show subtreeLength rs data i < wordLimit from allFits), List.map_append, bodyTrace, storeRows, storeTrace, tailTrace]
      · rw [childIterations]
        omega
      · intro r member different
        exact (outRegs r member different).trans ((kept r member).trans (regs r member different))
      · simpa only [measureStoreCutoff, if_neg overflow] using exitClass
      · cases over with
        | false => exact finish
        | true =>
          obtain ⟨finalPC, j, jInside, violated, checked⟩ := finish
          exact ⟨finalPC, j, by omega, violated, checked⟩


#print axioms measure_reverse_events

end Rlp.RISCV64
