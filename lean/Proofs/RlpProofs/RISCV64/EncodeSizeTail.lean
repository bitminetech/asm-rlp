import RlpProofs.RISCV64.EncodeSizeResult
import RlpProofs.RISCV64.MeasureNested
import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Crypto.Baseline (Region)
open Rlp.Reference Rlp.Layout

private abbrev scalar (i : Instruction) : Op := .core (.core (.core (.scalar i)))

def encodeSizeGuard : Op := scalar ⟨.branch .ne 10 0 0x16, 2⟩

theorem encode_size_guard_site : Routine.encodeSize.opAt 0x10 = some encodeSizeGuard := by
  decide +kernel

theorem encode_size_guard_effect (s : CPU) :
    let out := encodeSizeGuard.step s
    out.pc = s.pc + (if s.reg 10#5 = 0#64 then 2#64 else 0x16#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem := by
  simp [encodeSizeGuard, Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Branch.taken, CPU.advance]
  have zr : s.reg 0#5 = 0#64 := by simp [CPU.reg]
  simp [zr]
  split <;> simp_all

theorem encode_size_capacity_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x12#64) :
    ControlPath .encodeSize base s (positionRows s encodeSizeCapacity) (runEncodeSizeCapacity s) := by
  apply ControlPath.of_rows encodeSizeCapacity encode_size_capacity_sites.1
  intro j bound
  change j < 4 at bound
  interval_cases j <;> simp [encodeSizeCapacity, pc, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, CPU.advance, BitVec.add_assoc]

private theorem size_scratch_written {scratch : Region} {rs : Array Record} {data : ByteArray}
    {after : CPU} (wf : WellFormed rs data) (enough : scratchSize rs.size ≤ scratch.bytes)
    (success : ¬wordLimit ≤ subtreeLength rs data 0)
    (words : MeasuredSuffix after scratch.base rs data (measureCallCutoff rs data scratch.bytes)) :
    WordAt after.mem.read8 scratch.base 8 (subtreeLength rs data 0) := by
  have fits i (inside : i < rs.size) : subtreeLength rs data i < wordLimit :=
    Nat.lt_of_le_of_lt (subtree_le_root wf i inside) (Nat.lt_of_not_ge success)
  have cutoff : measureCallCutoff rs data scratch.bytes = 0 := by
    rw [measureCallCutoff, if_neg (Nat.not_lt_of_ge enough)]
    exact cutoff_zero fits
  have root := words 0 (by rw [cutoff]) wf.nonempty
  exact root

def encodeSizeTailChecked (s : CPU) : CPU := runEncodeSizeCapacity (encodeSizeGuard.step s)

def encodeSizeTailLoadRows (s : CPU) : List (CPU × Op) :=
  [(s,encodeSizeGuard)] ++ positionRows (encodeSizeGuard.step s) encodeSizeCapacity

inductive EncodeSizeMode where
  | declinedMeasurement | overflow | store

def encodeSizeMode (measurement : Result (Array Nat)) (size : Result Nat) : EncodeSizeMode :=
  match measurement with
  | .error _ => .declinedMeasurement
  | .ok _ =>
    match size with
    | .error _ => .overflow
    | .ok _ => .store

/-- The three verified continuations give precise rows and operand selection. -/
inductive EncodeSizeTailForm (s : CPU) (enough : Prop) :
    EncodeSizeMode → List (CPU × Op) → Prop where
  | forward : EncodeSizeTailForm s enough .declinedMeasurement [(s,encodeSizeGuard)]
  | overflow (room : enough) :
      EncodeSizeTailForm s enough .overflow (encodeSizeTailLoadRows s ++
        [(encodeSizeTailChecked s,encodeSizeOverflowStatus),
          (encodeSizeOverflowStatus.step (encodeSizeTailChecked s),encodeSizeOverflowJoin)])
  | store (room : enough) :
      EncodeSizeTailForm s enough .store (encodeSizeTailLoadRows s ++ [(encodeSizeTailChecked s,encodeSizeStore)])

/-- The native continuation either forwards an error from measurement or
checks the root plus the 24-byte encoded-list offset before writing the size. -/
theorem encode_size_tail_control {base : Addr} {scratch out : Region}
    {rs : Array Record} {data : ByteArray} (s : CPU)
    (pc : s.pc = Routine.encodeSize.address base + 0x10#64)
    (scratchPtr : s.reg 9#5 = scratch.base) (resultPtr : s.reg 18#5 = out.base)
    (wf : WellFormed rs data)
    (words : MeasuredSuffix s scratch.base rs data (measureCallCutoff rs data scratch.bytes))
    (status : s.reg 10#5 = BitVec.ofNat 64 (match rlp_measure rs data scratch.bytes with
      | .ok _ => 0 | .error err => err.code)) :
    ∃ rows mid, ControlPath .encodeSize base s rows mid ∧ rows.length ≤ 7 ∧
      EncodeSizeTailForm s (scratchSize rs.size ≤ scratch.bytes)
        (encodeSizeMode (rlp_measure rs data scratch.bytes) (rlp_encode_size rs data scratch.bytes)) rows ∧
      mid.pc = Routine.encodeSize.address base + 0x26#64 ∧
      (∀ r ∈ calleeSaved, mid.reg r = s.reg r) ∧
      (match rlp_encode_size rs data scratch.bytes with
       | .ok value => mid.reg 10#5 = 0#64 ∧ mid.mem = s.mem.write64 out.base (BitVec.ofNat 64 value)
       | .error err => mid.reg 10#5 = BitVec.ofNat 64 err.code ∧ mid.mem = s.mem) := by
  let next := encodeSizeGuard.step s
  have guard := encode_size_guard_effect s
  have guardLink : ControlPath .encodeSize base s [(s,encodeSizeGuard)] next :=
    .cons pc encode_size_guard_site (.nil _)
  have guardKept (r : Reg) : next.reg r = s.reg r := by
    change (encodeSizeGuard.step s).reg r = _
    simp only [CPU.reg, guard.2.1]
  have forward {err : Status} (nonzero : BitVec.ofNat 64 err.code ≠ 0#64) (statusWord : s.reg 10#5 = BitVec.ofNat 64 err.code)
      (measureErr : rlp_measure rs data scratch.bytes = .error err)
      (errEq : rlp_encode_size rs data scratch.bytes = .error err) :
      ∃ rows mid, ControlPath .encodeSize base s rows mid ∧ rows.length ≤ 7 ∧
        EncodeSizeTailForm s (scratchSize rs.size ≤ scratch.bytes)
        (encodeSizeMode (rlp_measure rs data scratch.bytes) (rlp_encode_size rs data scratch.bytes)) rows ∧
        mid.pc = Routine.encodeSize.address base + 0x26#64 ∧
        (∀ r ∈ calleeSaved, mid.reg r = s.reg r) ∧
        (match rlp_encode_size rs data scratch.bytes with
         | .ok value => mid.reg 10#5 = 0#64 ∧ mid.mem = s.mem.write64 out.base (BitVec.ofNat 64 value)
         | .error err => mid.reg 10#5 = BitVec.ofNat 64 err.code ∧ mid.mem = s.mem) := by
    have nz : s.reg 10#5 ≠ 0#64 := by rw [statusWord]; exact nonzero
    have finish : next.pc = Routine.encodeSize.address base + 0x26#64 := by rw [guard.1, if_neg nz, pc, BitVec.add_assoc] <;> rfl
    exact ⟨_, next, guardLink, by change 1 ≤ 7; decide, by rw [measureErr]; exact .forward, finish, fun reg _ => guardKept reg,
      by rw [errEq]; exact ⟨(guardKept 10#5).trans statusWord, guard.2.2⟩⟩
  by_cases short : scratch.bytes < scratchSize rs.size
  · have measured := measure_short rs data scratch.bytes short
    rw [measured] at status
    have err : rlp_encode_size rs data scratch.bytes = .error .bufferTooSmall := by
      simp [rlp_encode_size, measured, bind, Except.bind]
    exact forward (by decide) status measured err
  have capacity := Nat.le_of_not_gt short
  have encoded := encode_size_exact rs data scratch.bytes capacity
  have exactEncode : rlp_encode_size rs data scratch.bytes =
      if wordLimit ≤ 24 + subtreeLength rs data 0 then .error .lengthOverflow
      else .ok (24 + subtreeLength rs data 0) := encoded
  have measureRoot : rlp_measure rs data scratch.bytes =
      if wordLimit ≤ subtreeLength rs data 0 then .error .lengthOverflow
      else .ok (lengths rs data) := measure_sufficient rs data _ capacity
  by_cases overRoot : wordLimit ≤ subtreeLength rs data 0
  · rw [measureRoot, if_pos overRoot] at status
    have wraps : wordLimit ≤ 24 + subtreeLength rs data 0 := by omega
    exact forward (by decide) status (by rw [measureRoot, if_pos overRoot]) (by rw [exactEncode, if_pos wraps])
  rw [measureRoot, if_neg overRoot] at status
  have isZero : s.reg 10#5 = 0#64 := status
  have nextPC : next.pc = Routine.encodeSize.address base + 0x12#64 := by rw [guard.1, if_pos isZero, pc, BitVec.add_assoc] <;> rfl
  have rootWord := size_scratch_written wf capacity overRoot words
  have rootAt : WordAt next.mem.read8 (next.reg 9#5) 8 (subtreeLength rs data 0) := by
    rw [guard.2.2, guardKept, scratchPtr]
    exact rootWord
  let tested := runEncodeSizeCapacity next
  obtain ⟨checked, result, memory⟩ := encode_size_capacity_effect next rootAt
  have midPath := encode_size_capacity_control next nextPC
  have beforeTail := guardLink.append midPath
  have checkedReg (r : Reg) (keep : r ∉ [5#5,6#5]) : tested.reg r = s.reg r := by
    apply Eq.trans _ (guardKept r)
    apply measure_frame_rows
    have only : encodeSizeCapacity.all (fun row => (measureWrites row.2).all (fun r =>
      decide (r ∈ ([5#5,6#5] : List Reg)))) = true := by decide +kernel
    intro row seen changed
    exact keep (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp only row seen) r changed))
  have checkMem : tested.mem = s.mem := memory.trans guard.2.2
  by_cases carry : wordLimit ≤ subtreeLength rs data 0 + 24
  · have testPC : tested.pc = Routine.encodeSize.address base + 0x1e#64 := by
      rw [checked, if_pos carry, nextPC, BitVec.add_assoc] <;> rfl
    have jumpPC : (encodeSizeOverflowStatus.step tested).pc = Routine.encodeSize.address base + 0x20#64 := by
      change tested.pc + 2#64 = _
      rw [testPC, BitVec.add_assoc] <;> rfl
    let mid := encodeSizeOverflowJoin.step (encodeSizeOverflowStatus.step tested)
    have last : ControlPath .encodeSize base tested
        [(tested,encodeSizeOverflowStatus),(encodeSizeOverflowStatus.step tested,encodeSizeOverflowJoin)] mid :=
      .cons testPC encode_size_capacity_sites.2.2.1 (.cons jumpPC encode_size_capacity_sites.2.2.2 (.nil _))
    have effect := encode_size_overflow_status tested
    have finish : mid.pc = Routine.encodeSize.address base + 0x26#64 := by rw [effect.1, testPC, BitVec.add_assoc] <;> rfl
    have wraps : wordLimit ≤ 24 + subtreeLength rs data 0 := by omega
    refine ⟨_, mid, beforeTail.append last, by simp [positionRows, encodeSizeCapacity],
      by rw [measureRoot, if_neg overRoot, exactEncode, if_pos wraps]; exact .overflow capacity, finish, ?_, ?_⟩
    · intro r kept
      have avoids : r ∉ ([5#5,6#5,10#5] : List Reg) := by
        have chk : calleeSaved.all (fun r => decide (r ∉ ([5#5,6#5,10#5] : List Reg))) = true := by decide
        exact of_decide_eq_true (List.all_eq_true.mp chk r kept)
      have nz : r ≠ 10#5 := fun e => avoids (by simp [e])
      have middle : mid.reg r = tested.reg r := by
        have h := measure_frame_op encodeSizeOverflowStatus tested r (by change r ∉ [10#5]; simpa only [List.mem_singleton] using nz)
        exact (measure_frame_op encodeSizeOverflowJoin _ r (by change r ∉ ([] : List Reg); simp)).trans h
      exact middle.trans (checkedReg r (fun h => avoids (by simp_all only [List.mem_cons, List.not_mem_nil, or_false])))
    · rw [exactEncode, if_pos wraps]
      exact ⟨effect.2.2, effect.2.1.trans checkMem⟩
  · have testPC : tested.pc = Routine.encodeSize.address base + 0x22#64 := by
      rw [checked, if_neg carry, nextPC, BitVec.add_assoc] <;> rfl
    let mid := encodeSizeStore.step tested
    have last : ControlPath .encodeSize base tested [(tested,encodeSizeStore)] mid :=
      .cons testPC encode_size_capacity_sites.2.1 (.nil _)
    have fits : subtreeLength rs data 0 + 24 < 2^64 := Nat.lt_of_not_ge carry
    have effect := encode_size_store_effect tested result fits
    have finish : mid.pc = Routine.encodeSize.address base + 0x26#64 := by rw [effect.1, testPC, BitVec.add_assoc] <;> rfl
    have keep r : mid.reg r = tested.reg r := measure_frame_op encodeSizeStore tested r (by change r ∉ ([] : List Reg); simp)
    have wraps : ¬ wordLimit ≤ 24 + subtreeLength rs data 0 := by omega
    refine ⟨_, mid, beforeTail.append last, by simp [positionRows, encodeSizeCapacity],
      by rw [measureRoot, if_neg overRoot, exactEncode, if_neg wraps]; exact .store capacity, finish, ?_, ?_⟩
    · intro r saved
      have chk : calleeSaved.all (fun r => decide (r ∉ ([5#5,6#5] : List Reg))) = true := by decide
      exact (keep r).trans (checkedReg r (of_decide_eq_true (List.all_eq_true.mp chk r saved)))
    · rw [exactEncode, if_neg wraps]
      have pointer := (checkedReg 18#5 (by decide)).trans resultPtr
      refine ⟨(keep 10#5).trans ((checkedReg 10#5 (by decide)).trans isZero), ?_⟩
      rw [effect.2.1, pointer, checkMem, Nat.add_comm (subtreeLength rs data 0)]

#print axioms encode_size_tail_control

end Rlp.RISCV64
