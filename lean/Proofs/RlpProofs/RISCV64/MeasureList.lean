import RlpProofs.RISCV64.MeasureSum
import RlpProofs.RISCV64.MeasurePrefix

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Instruction)
open Rlp.Reference Rlp.Layout

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def measureListSetup : List (Nat × Op) :=
  [ (0x6c, scalar ⟨.load .double 7 17 24, 4⟩)
  , (0x70, scalar ⟨.add 7 7 14, 2⟩)
  , (0x72, scalar ⟨.addi 28 14 1, 4⟩)
  , (0x76, scalar ⟨.addi 30 0 0, 2⟩) ]

theorem measure_list_setup_sites :
    ∀ row ∈ measureListSetup, Routine.measure.opAt row.1 = some row.2 := by
  have checked : measureListSetup.all (fun row => decide
      (Routine.measure.opAt row.1 = some row.2)) = true := by decide +kernel
  intro row member
  exact of_decide_eq_true (List.all_eq_true.mp checked row member)

def runMeasureListSetup (s : CPU) : CPU :=
  measureListSetup.foldl (fun here row => row.2.step here) s

set_option maxRecDepth 32768 in
theorem measure_list_setup_effect {base items scratch : Addr} {i count : Nat} (s : CPU)
    (position : s.reg 14#5 = BitVec.ofNat 64 i)
    (recordWord : WordAt s.mem.read8 (s.reg 17#5) 24 count)
    (pc : s.pc = Routine.measure.address base + 0x6c#64)
    (table : s.reg 13#5 = items) (scratchBase : s.reg 16#5 = scratch + 8#64) :
    let out := runMeasureListSetup s
    ChildRegisters base items scratch (i + 1) (i + count) 0 out ∧ out.mem = s.mem := by
  have word := read_word_at recordWord
  simp only [runMeasureListSetup, measureListSetup, List.foldl_cons, List.foldl_nil, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;>
    simp [pc, table, scratchBase, position, word, Crypto.RISCV64.Width.load,
      BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (Nat.add_comm count i)

/-- Set up and execute the entire child scan of an ABI list record.
    This yields its precise payload length or stops at the first carry. -/
theorem measure_list_payload {base items scratch : Addr} {i : Nat} {rs : Array Record} {data : ByteArray}
    (s : CPU) (wf : WellFormed rs data) (inside : i < rs.size) (kind : (recordAt rs i).kind = .list)
    (position : s.reg 14#5 = BitVec.ofNat 64 i)
    (recordWord : WordAt s.mem.read8 (s.reg 17#5) 24 (recordAt rs i).items)
    (pc : s.pc = Routine.measure.address base + 0x6c#64)
    (table : s.reg 13#5 = items) (scratchBase : s.reg 16#5 = scratch + 8#64)
    (reads : ChildInputs items scratch (i + 1) (i + (recordAt rs i).items) rs data s)
    (limit : rs.size < 2^64) :
    let stop := i + (recordAt rs i).items
    let payload := childSum rs data (i + 1) stop
    ∃ out count overflowed, ChildScan base (runMeasureListSetup s) count overflowed out ∧
      count ≤ 11 * (childrenOf rs i).length + 1 ∧ out.mem = s.mem ∧
      (overflowed = true ↔ wordLimit ≤ payload) ∧
      (if overflowed then out.pc = Routine.measure.address base + 0xca#64 else
        out.pc = Routine.measure.address base + 0x9a#64 ∧ out.reg 30#5 = BitVec.ofNat 64 payload) := by
  have wfRecord := wf.record i inside
  have partition := wfRecord.2.2
  rw [kind] at partition
  have stopFits : i + (recordAt rs i).items < 2^64 := by have := wfRecord.2.1; omega
  obtain ⟨prepared, mem⟩ := measure_list_setup_effect s position recordWord pc table scratchBase
  have readyReads : ChildInputs items scratch (i + 1) (i + (recordAt rs i).items) rs data (runMeasureListSetup s) := by
    intro j lower upper
    simpa [mem] using reads j lower upper
  obtain ⟨out, count, over, scan, fuel, unchanged, overflowed, result⟩ :=
    measure_child_sum partition stopFits (by decide : 0 < wordLimit) prepared readyReads
  exact ⟨out, count, over, scan, fuel, unchanged.trans mem, by simpa using overflowed, by simpa using result⟩

#print axioms measure_list_payload

#print axioms measure_list_setup_sites
#print axioms measure_list_setup_effect

def finishMeasureList (s : CPU) : CPU :=
  HeaderLoop.list.addStep (HeaderLoop.list.calculate s)

set_option maxRecDepth 32768 in
/-- This covers both overflow sites for lists, either on the first
    unrepresentable partial payload or on adding the canonical prefix. -/
theorem measure_list_value {base items scratch : Addr} {i : Nat} {rs : Array Record} {data : ByteArray}
    (s : CPU) (wf : WellFormed rs data) (inside : i < rs.size) (kind : (recordAt rs i).kind = .list)
    (position : s.reg 14#5 = BitVec.ofNat 64 i)
    (recordWord : WordAt s.mem.read8 (s.reg 17#5) 24 (recordAt rs i).items)
    (pc : s.pc = Routine.measure.address base + 0x6c#64)
    (table : s.reg 13#5 = items) (scratchBase : s.reg 16#5 = scratch + 8#64)
    (reads : ChildInputs items scratch (i + 1) (i + (recordAt rs i).items) rs data s)
    (limit : rs.size < 2^64) :
    let expected := subtreeLength rs data i
    ∃ after count carry, ChildScan base (runMeasureListSetup s) count carry after ∧
      count ≤ 11 * (childrenOf rs i).length + 1 ∧
      let out := if carry then after else finishMeasureList after
      out.mem = s.mem ∧
      (if wordLimit ≤ expected then out.pc = Routine.measure.address base + 0xca#64 else
        out.pc = Routine.measure.address base + 0xb6#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  let payload := childSum rs data (i + 1) (i + (recordAt rs i).items)
  have lengthEq : subtreeLength rs data i = prefixSize payload + payload :=
    list_subtree_length inside kind
  obtain ⟨after, count, carry, scan, enough, mem, overflow, result⟩ :=
    measure_list_payload s wf inside kind position recordWord pc table scratchBase reads limit
  refine ⟨after, count, carry, scan, enough, ?_⟩
  cases carry with
  | true =>
    have tooBig : wordLimit ≤ payload := overflow.mp rfl
    have long : wordLimit ≤ subtreeLength rs data i := by rw [lengthEq]; omega
    simp [long, mem] at result ⊢
    exact result
  | false =>
    have small : payload < wordLimit := Nat.lt_of_not_ge (fun big => by cases overflow.mpr big)
    have next : after.pc = Routine.measure.address base + 0x9a#64 := result.1
    have register : after.reg 30#5 = BitVec.ofNat 64 payload := result.2
    obtain ⟨same, word, branch⟩ := HeaderLoop.list.finish_effect after
    have n : (after.reg 30#5).toNat = payload := by
      rw [register]
      exact Nat.mod_eq_of_lt small
    change (finishMeasureList after).mem = _ at same
    change (finishMeasureList after).reg 30#5 = BitVec.ofNat 64 (prefixSize (after.reg 30#5).toNat + (after.reg 30#5).toNat) at word
    change (finishMeasureList after).pc =
      after.pc + (if wordLimit ≤ prefixSize (after.reg 30#5).toNat + (after.reg 30#5).toNat then 0x30#64 else 0x1c#64) at branch
    simp only [Bool.false_eq_true, if_false, lengthEq]
    rw [n] at word branch
    refine ⟨same.trans mem, ?_⟩
    by_cases tooBig : wordLimit ≤ prefixSize payload + payload
    · rw [if_pos tooBig, branch, if_pos tooBig, next, BitVec.add_assoc]
      rfl
    · rw [if_neg tooBig]
      refine ⟨?_, word⟩
      rw [branch, if_neg tooBig, next, BitVec.add_assoc]
      rfl

#print axioms measure_list_value

end Rlp.RISCV64
