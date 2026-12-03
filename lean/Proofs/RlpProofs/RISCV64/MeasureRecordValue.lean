import RlpProofs.RISCV64.MeasureBodyFrame
import RlpProofs.RISCV64.MeasureSelect
import RlpProofs.RISCV64.MeasureListControl

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Rlp.Reference Rlp.Layout

private theorem wordAt_offset {memory : Crypto.Baseline.Memory} {base : Addr}
    {offset delta value : Nat} (word : WordAt memory base (offset + delta) value) :
    WordAt memory (base + BitVec.ofNat 64 offset) delta value := by
  refine ⟨word.1, fun k => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact word.2 k

def MeasureItems (s : CPU) (items : Addr) (rs : Array Record) : Prop :=
  ∀ j < rs.size, RecordAt s.mem.read8 items (32 * j) (recordAt rs j)

def MeasuredSuffix (s : CPU) (scratch : Addr) (rs : Array Record) (data : ByteArray) (first : Nat) : Prop :=
  ∀ j, first ≤ j → j < rs.size →
    WordAt s.mem.read8 scratch (8 + 8 * j) (subtreeLength rs data j)

def finishMeasureLeaf (s : CPU) (rs : Array Record) (data : ByteArray) (i : Nat) : CPU :=
  runMeasureLeaf s (decide ((recordAt rs i).length = 1))
    (decide (data[(recordAt rs i).offset]! < 0x80))

inductive MeasureRecordBody (base : Addr) (rs : Array Record) (data : ByteArray) (i : Nat) : CPU → Nat → CPU → Prop where
  | leaf (s : CPU) (kind : (recordAt rs i).kind = .bytes)
      (rows : List (CPU × Op))
      (code : ControlPath .measure base s rows (finishMeasureLeaf s rs data i))
      (budget : rows.length ≤ 46) :
      MeasureRecordBody base rs data i s 46 (finishMeasureLeaf s rs data i)
  | list {s after : CPU} {n : Nat} {over : Bool}
      (kind : (recordAt rs i).kind = .list)
      (pc : s.pc = Routine.measure.address base + 0x6c#64)
      (scan : ChildScan base (runMeasureListSetup s) n over after) :
      MeasureRecordBody base rs data i s (36 + n) (if over then after else finishMeasureList after)

theorem MeasureRecordBody.control {base : Addr} {rs : Array Record} {data : ByteArray}
    {i budget : Nat} {s out : CPU} (body : MeasureRecordBody base rs data i s budget out) :
    ∃ rows, ControlPath .measure base s rows out ∧ rows.length ≤ budget := by
  cases body with
  | leaf kind rows code enough => exact ⟨rows, code, enough⟩
  | @list after count over kind pc scan => exact measure_list_control s after count over pc scan

private theorem select_fixed (s : CPU) :
    ∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → (runMeasureSelect s).reg r = s.reg r := by
  have checked : (fixedMeasureRegs.filter (· != 14#5)).all
      (fun r => measureSelect.all (fun row => decide (r ∉ measureWrites row.2))) = true := by decide +kernel
  intro r member other
  apply measure_frame_rows
  intro row rowMember
  have included : r ∈ fixedMeasureRegs.filter (· != 14#5) := List.mem_filter.mpr ⟨member, by simp [other]⟩
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r included) row rowMember)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem measure_record_value {base items bytes scratch : Addr} {rs : Array Record} {data : ByteArray}
    {i : Nat} (s : CPU) (wf : WellFormed rs data) (inside : i < rs.size) (limit : rs.size < 2^64)
    (itemBase : s.reg 13#5 = items) (byteBase : s.reg 15#5 = bytes) (scratchBase : s.reg 16#5 = scratch + 8#64)
    (before : s.reg 14#5 = BitVec.ofNat 64 (i + 1))
    (pc : s.pc = Routine.measure.address base + 0x1c#64)
    (table : MeasureItems s items rs) (payload : BytesAt s.mem.read8 bytes 0 data)
    (suffix : MeasuredSuffix s scratch rs data (i + 1)) :
    let expected := subtreeLength rs data i
    ∃ out count, MeasureRecordBody base rs data i (runMeasureSelect s) count out ∧
      count ≤ 46 + 11 * (childrenOf rs i).length ∧ out.mem = s.mem ∧
      out.reg 14#5 = BitVec.ofNat 64 i ∧ out.reg 16#5 = scratch + 8#64 ∧
      (∀ r ∈ fixedMeasureRegs, r ≠ 14#5 → out.reg r = s.reg r) ∧
      (if wordLimit ≤ expected then out.pc = Routine.measure.address base + 0xca#64 else
        out.pc = Routine.measure.address base + 0xb6#64 ∧ out.reg 30#5 = BitVec.ofNat 64 expected) := by
  let r := recordAt rs i
  let next := runMeasureSelect s
  have input := table i inside
  have itemsAtReg : next.reg 13#5 = items := (select_fixed s 13#5 (by decide) (by decide)).trans itemBase
  have bytesAt : next.reg 15#5 = bytes := (select_fixed s 15#5 (by decide) (by decide)).trans byteBase
  have scratchAt : next.reg 16#5 = scratch + 8#64 := (select_fixed s 16#5 (by decide) (by decide)).trans scratchBase
  have select (leaf : Bool) (kind : WordAt s.mem.read8 (s.reg 13#5) (32 * i) (if leaf then 1 else 2)) :=
    measure_select_effect s leaf before (by omega) kind
  cases kind : r.kind with
  | bytes =>
    have kindWord : WordAt s.mem.read8 (s.reg 13#5) (32 * i) (if true then 1 else 2) := by
      rw [itemBase]
      simpa [r, kind] using input.1
    obtain ⟨index, position, one, nextPC, same⟩ := select true kindWord
    have address : next.reg 17#5 = items + BitVec.ofNat 64 (32 * i) := by
      simpa only [itemBase] using position
    have lengthWord : WordAt next.mem.read8 (next.reg 17#5) 16 r.length := by
      change next.mem = s.mem at same
      rw [address, same]
      exact wordAt_offset input.2.2.1
    have offsetWord : WordAt next.mem.read8 (next.reg 17#5) 8 r.offset := by
      rw [address, same]
      exact wordAt_offset input.2.1
    have sample (isSingle : r.length = 1) :
        next.mem.read8 (next.reg 15#5 + BitVec.ofNat 64 r.offset) = data[r.offset]!.toBitVec := by
      have fields := (wf.record i inside).2.2
      rw [show (recordAt rs i).kind = .bytes from kind] at fields
      have selected : r.offset < data.size := by have extent : r.offset + r.length ≤ data.size := fields.2; omega
      rw [same, bytesAt]
      simpa [getElem!_pos data r.offset selected] using payload ⟨r.offset, selected⟩
    have atLeaf : next.pc = Routine.measure.address base + 0x30#64 := by
      rw [nextPC, pc, BitVec.add_assoc]
      rfl
    obtain ⟨rows, code, budget⟩ := measure_leaf_control next data atLeaf one lengthWord offsetWord sample
    let out := finishMeasureLeaf next rs data i
    have result := measure_leaf_value next data one lengthWord offsetWord sample
    have kept := measure_leaf_fixed next (decide (r.length = 1)) (decide (data[r.offset]! < 0x80))
    have exactLen := leaf_subtree_length (data := data) inside kind
    refine ⟨out, 46, .leaf next kind rows code budget, by omega, result.1.trans same, ?_, ?_, ?_, ?_⟩
    · exact (kept 14#5 (by decide)).trans index
    · exact (kept 16#5 (by decide)).trans scratchAt
    · exact fun reg member other => (kept reg member).trans (select_fixed s reg member other)
    · rw [exactLen]
      have finalPC := result.2
      change (if wordLimit ≤ leafLength data r.offset r.length then
        out.pc = next.pc + 0x9a#64 else out.pc = next.pc + 0x86#64 ∧
        out.reg 30#5 = BitVec.ofNat 64 (leafLength data r.offset r.length)) at finalPC
      simpa [atLeaf, BitVec.add_assoc] using finalPC
  | list =>
    have kindWord : WordAt s.mem.read8 (s.reg 13#5) (32 * i) (if false then 1 else 2) := by
      rw [itemBase]
      simpa [r, kind] using input.1
    obtain ⟨index, position, _, nextPC, same⟩ := select false kindWord
    have address : next.reg 17#5 = items + BitVec.ofNat 64 (32 * i) := by
      simpa only [itemBase] using position
    have countWord : WordAt next.mem.read8 (next.reg 17#5) 24 r.items := by
      rw [address, same]
      exact wordAt_offset input.2.2.2
    have reads : ChildInputs items scratch (i + 1) (i + r.items) rs data next := by
      intro j lower upper
      have bound := (wf.record i inside).2.1
      have valid : j < rs.size := by change i + r.items ≤ rs.size at bound; omega
      rw [show next.mem = s.mem from same]
      exact ⟨(table j valid).2.2.2, suffix j lower valid⟩
    have atList : next.pc = Routine.measure.address base + 0x6c#64 := by
      rw [nextPC, pc, BitVec.add_assoc]
      rfl
    obtain ⟨after, count, carry, scan, enough, mem, result⟩ :=
      measure_list_value next wf inside kind index countWord atList itemsAtReg scratchAt reads limit
    have kept := measure_list_fixed next after count carry scan
    exact ⟨_, 36 + count, .list kind atList scan, by omega, mem.trans same,
      (kept 14#5 (by decide)).trans index, (kept 16#5 (by decide)).trans scratchAt,
      fun reg member other => (kept reg member).trans (select_fixed s reg member other), result⟩

#print axioms measure_record_value

end Rlp.RISCV64
