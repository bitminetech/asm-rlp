import RlpProofs.RISCV64.MeasureMemory
import RlpProofs.RISCV64.MeasureReturn
import RlpProofs.WorkBound

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference Rlp.Layout

structure ReverseEntry (base items bytes scratch : Addr) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = Routine.measure.address base + 0x1c#64
  items : s.reg 13#5 = items
  bytes : s.reg 15#5 = bytes
  scratch : s.reg 16#5 = scratch + 8#64
  pos : s.reg 14#5 = BitVec.ofNat 64 n

/-- A reverse pass consists of selecting a record, its linked scalar body,
    and the four-instruction scratch commit. It stops on the first overflow. -/
inductive ReverseMeasure (base : Addr) (rs : Array Record) (data : ByteArray) :
    CPU → Nat → Nat → Bool → CPU → Prop where
  | done (s : CPU) (zero : s.reg 14#5 = 0#64)
      (pc : s.pc = Routine.measure.address base + 0x1c#64) :
      ReverseMeasure base rs data s 0 1 false (measureOuterGuard.step s)
  | overflow {s out : CPU} {i count : Nat}
      (pc : s.pc = Routine.measure.address base + 0x1c#64)
      (position : s.reg 14#5 = BitVec.ofNat 64 (i + 1))
      (body : MeasureRecordBody base rs data i (runMeasureSelect s) count out)
      (target : out.pc = Routine.measure.address base + 0xca#64) :
      ReverseMeasure base rs data s (i + 1) (7 + count) true out
  | step {s value out : CPU} {i count next : Nat} {overflowed : Bool}
      (pc : s.pc = Routine.measure.address base + 0x1c#64)
      (position : s.reg 14#5 = BitVec.ofNat 64 (i + 1))
      (body : MeasureRecordBody base rs data i (runMeasureSelect s) count value)
      (commit : value.pc = Routine.measure.address base + 0xb6#64)
      (tail : ReverseMeasure base rs data (runMeasureStore value) i next overflowed out) :
      ReverseMeasure base rs data s (i + 1) (7 + count + 4 + next) overflowed out

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- Run the entire mathematical reverse induction over the linked record bodies.
    On success every scratch length is exact. On overflow the highest failing
    record is identified and every later slot already contains its final word. -/
theorem measure_reverse {base items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {n : Nat} {s : CPU} (wf : WellFormed rs data) (ordered : n ≤ rs.size)
    (spanFits : scratchSize rs.size < 2^64)
    (entry : ReverseEntry base items bytes scratch n s)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (suffix : MeasuredSuffix s scratch rs data n)
    (frame : MeasureDataFrame items bytes scratch rs data) :
    ∃ out count over, ReverseMeasure base rs data s n count over out ∧
      count ≤ 80 * n + 11 * childIterations rs n + 1 ∧
      MeasureItems out items rs ∧ BytesAt out.mem.read8 bytes 0 data ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → out.reg r = s.reg r) ∧
      (if over then out.pc = Routine.measure.address base + 0xca#64 ∧
          ∃ j < n, wordLimit ≤ subtreeLength rs data j ∧ MeasuredSuffix out scratch rs data (j + 1)
        else out.pc = Routine.measure.address base + 0xc2#64 ∧ MeasuredSuffix out scratch rs data 0) := by
  induction n generalizing s with
  | zero =>
    have pos : s.reg 14#5 = 0#64 := entry.pos
    let out := measureOuterGuard.step s
    obtain ⟨pc, regs, mem⟩ := measure_outer_done s pos
    have memEq : out.mem = s.mem := mem
    have regsEq : out.regs = s.regs := regs
    have nextPC : out.pc = Routine.measure.address base + 0xc2#64 := by
      rw [pc, entry.pc, BitVec.add_assoc]
      rfl
    refine ⟨out, 1, false, .done s pos entry.pc, by simp [childIterations], ?_, ?_, ?_, ?_⟩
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
      measure_record_value s wf inside limit entry.items entry.bytes entry.scratch entry.pos entry.pc table payload suffix
    by_cases overflow : wordLimit ≤ subtreeLength rs data i
    · rw [if_pos overflow] at result
      refine ⟨value, 7 + count, true, .overflow entry.pc entry.pos ran result, ?_, ?_, ?_, regs, ?_⟩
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
      have updated : ReverseEntry base items bytes scratch i next :=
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
      refine ⟨out, 7 + count + 4 + nextCount, over, .step entry.pc entry.pos ran result.1 tail,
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

#print axioms measure_reverse


set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
/-- The reverse pass and return agree with the reference on success and on
    unrepresentable subtree lengths, when the supplied scratch is sufficient. -/
theorem measure_reverse_result {base items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {scratchCapacity : Nat} {s : CPU}
    (wf : WellFormed rs data) (fits : scratchSize rs.size < 2^64)
    (enough : scratchSize rs.size ≤ scratchCapacity)
    (entry : ReverseEntry base items bytes scratch rs.size s)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (frame : MeasureDataFrame items bytes scratch rs data) :
    ∃ (beforeReturn : CPU) (count : Nat) (over : Bool) (exit : MeasureExit) (out : CPU),
      ReverseMeasure base rs data s rs.size count over beforeReturn ∧
      count + 12 ≤ 2048 * (1 + rs.size) ∧
      beforeReturn.pc = Routine.measure.address base + BitVec.ofNat 64 exit.offset ∧
      Routine.measure.opAt exit.offset = some exit.setStatus ∧
      out = measureRet.step (exit.setStatus.step beforeReturn) ∧
      out.pc = s.reg 1#5 &&& ~~~(1#64) ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → r ≠ 10#5 → out.reg r = s.reg r) ∧
      (match rlp_measure rs data scratchCapacity with
       | .ok expected => out.reg 10#5 = 0#64 ∧
           ∀ i : Fin expected.size, WordAt out.mem.read8 scratch (8 + 8 * i.val) expected[i.val]
       | .error err => out.reg 10#5 = BitVec.ofNat 64 err.code) := by
  have empty : MeasuredSuffix s scratch rs data rs.size := by intro i ge lt; omega
  obtain ⟨beforeReturn, count, over, path, length, _, _, kept, result⟩ :=
    measure_reverse wf (Nat.le_refl _) fits entry table payload empty frame
  have total := total_child_iterations wf
  have budget : count + 12 ≤ 2048 * (1 + rs.size) := by omega
  have link : beforeReturn.reg 1#5 = s.reg 1#5 := kept 1#5 (by decide) (by decide)
  cases over with
  | true =>
    obtain ⟨pc, j, inside, tooBig, _⟩ := result
    have parent := subtree_le_root wf j inside
    change subtreeLength rs data j ≤ subtreeLength rs data 0 at parent
    have overflow : wordLimit ≤ (lengths rs data)[0]?.getD 0 := Nat.le_trans tooBig parent
    let exit := MeasureExit.lengthOverflow
    let out := measureRet.step (exit.setStatus.step beforeReturn)
    have abi := exit.effect beforeReturn
    refine ⟨beforeReturn, count, true, exit, out, path, budget, pc, exit.sites.1, rfl,
      abi.2.1.trans (congrArg (· &&& ~~~(1#64)) link), ?_, ?_⟩
    · exact fun r member index status => (abi.2.2.2 r status).trans (kept r member index)
    · rw [measure_sufficient rs data _ enough, if_pos overflow]
      exact abi.1
  | false =>
    obtain ⟨pc, stored⟩ := result
    have rootWord := stored 0 (Nat.le_refl _) wf.nonempty
    have valid : ¬ wordLimit ≤ (lengths rs data)[0]?.getD 0 := Nat.not_le_of_lt rootWord.1
    let exit := MeasureExit.success
    let out := measureRet.step (exit.setStatus.step beforeReturn)
    have abi := exit.effect beforeReturn
    refine ⟨beforeReturn, count, false, exit, out, path, budget, pc, exit.sites.1, rfl,
      abi.2.1.trans (congrArg (· &&& ~~~(1#64)) link), ?_, ?_⟩
    · exact fun r member index status => (abi.2.2.2 r status).trans (kept r member index)
    · rw [measure_sufficient rs data _ enough, if_neg valid]
      refine ⟨abi.1, fun i => ?_⟩
      have inside : i.val < rs.size := by simpa [lengths_size] using i.isLt
      have w := stored i.val (Nat.zero_le _) inside
      change WordAt out.mem.read8 scratch _ _
      rw [abi.2.2.1]
      simpa [subtreeLength, Array.getElem?_eq_getElem i.isLt] using w

#print axioms measure_reverse_result

end Rlp.RISCV64
