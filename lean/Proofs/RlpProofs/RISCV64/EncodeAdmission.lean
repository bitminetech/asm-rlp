import RlpProofs.RISCV64.EncodeAdmissionEffects
import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Layout Rlp.Reference

def encodeCapacityError (root capacity : Nat) : Option Status :=
  if wordLimit ≤ root + 24 then some .lengthOverflow
  else if capacity < 24 + root then some .bufferTooSmall else none

private theorem admission_status_short (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x140#64) :
    let middle := encodeShortStatus.step s
    let out := encodeShortJoin.step middle
    ControlPath .encode base s [(s,encodeShortStatus),(middle,encodeShortJoin)] out ∧
      out.pc = Routine.encode.address base + 0x146#64 ∧ out.reg 10#5 = 1#64 ∧ out.mem = s.mem := by
  let middle := encodeShortStatus.step s
  have next : middle.pc = Routine.encode.address base + 0x142#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  refine ⟨.cons pc encode_admission_sites.2.2.1
    (.cons next encode_admission_sites.2.2.2.1 (.nil _)), ?_, ?_, rfl⟩
  · change middle.pc + 4#64 = _
    rw [next, BitVec.add_assoc] <;> rfl
  · have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    change ((s.advance 2).put 10 (s.reg 0 + 1)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]
    change s.reg 0#5 + 1#64 = _
    rw [zero, BitVec.zero_add]

private theorem admission_status_overflow (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x144#64) :
    let out := encodeOverflowStatus.step s
    ControlPath .encode base s [(s,encodeOverflowStatus)] out ∧
      out.pc = Routine.encode.address base + 0x146#64 ∧ out.reg 10#5 = 7#64 ∧ out.mem = s.mem := by
  refine ⟨.cons pc encode_admission_sites.2.1 (.nil _), ?_, ?_, rfl⟩
  · change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  · have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
    change ((s.advance 2).put 10 (s.reg 0 + 7)).reg 10#5 = _
    rw [Crypto.RISCV64.reg_put]
    change s.reg 0#5 + 7#64 = _
    rw [zero, BitVec.zero_add]

/-- The encoder propagates a failed measurement before any published output is
written. This branch returns to the wrapper's epilogue. -/
theorem encode_admission_forward (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x18#64) (failure : s.reg 10#5 ≠ 0#64) :
    let out := encodeNestedGuard.step s
    ControlPath .encode base s [(s,encodeNestedGuard)] out ∧
      out.pc = Routine.encode.address base + 0x146#64 ∧ out.regs = s.regs ∧ out.mem = s.mem := by
  have e := encode_nested_guard_effect s
  refine ⟨.cons pc encode_admission_sites.1 (.nil _), ?_, e.2.1, e.2.2⟩
  rw [e.1, if_neg failure, pc, BitVec.add_assoc] <;> rfl

private theorem capacity_sub_preserves (s : CPU) (r : Reg) (other : r ≠ 6#5) :
    (applySites s encodeCheckPayloadCapacity).reg r = s.reg r := by
  let next := (s.advance 4).put 6 (s.reg 6 - s.reg 7)
  have still : next.reg r = s.reg r := by
    change ((s.advance 4).put 6 (s.reg 6 - s.reg 7)).reg r = _
    by_cases zero : r = 0
    · simp only [zero, Crypto.RISCV64.reg_zero]
    · have apart : r ≠ (6 : Reg) := other
      simp only [Crypto.RISCV64.reg_put, if_neg zero, if_neg apart, Crypto.RISCV64.reg_advance]
  let tail := encodeCheckPayloadCapacity[1].2
  have branch : (tail.step next).reg r = next.reg r :=
    measure_frame_op _ _ _ (by change r ∉ ([] : List Reg); simp)
  have form : applySites s encodeCheckPayloadCapacity = tail.step next := rfl
  exact (congrArg (fun st : CPU => st.reg r) form).trans (branch.trans still)

def encodeAdmissionTrace (s : CPU) (root capacity : Nat) : List (CPU × Op) :=
  let initial := [(s,encodeNestedGuard)]
  let next := encodeNestedGuard.step s
  let tested := applySites next encodeRootCheck
  let checks := initial ++ positionRows next encodeRootCheck
  if wordLimit ≤ root + 24 then checks ++ [(tested,encodeOverflowStatus)]
  else
    let next := applySites tested encodeReadCapacity
    let caps := checks ++ positionRows tested encodeReadCapacity
    if capacity < 24 then caps ++ [(next,encodeShortStatus),(encodeShortStatus.step next,encodeShortJoin)]
    else
      let checked := applySites next encodeCheckPayloadCapacity
      let passed := caps ++ positionRows next encodeCheckPayloadCapacity
      if capacity < root + 24 then
        passed ++ [(checked,encodeShortStatus),(encodeShortStatus.step checked,encodeShortJoin)]
      else passed

private theorem encoder_rows_length (s : CPU) (sites : List (Nat × Op)) :
    (positionRows s sites).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons head tail ih => simp only [positionRows, List.length_cons, ih]

set_option maxHeartbeats 750000 in
/-- Architectural overflow and output-capacity checks after a successful
measurement. All three paths precede the linked stores to the output header. -/
theorem encode_admission_control (s : CPU) {base : Addr} {root capacity : Nat}
    (pc : s.pc = Routine.encode.address base + 0x18#64) (ok : s.reg 10#5 = 0#64)
    (rootWord : WordAt s.mem.read8 (s.reg 19#5) 8 root)
    (available : WordAt s.mem.read8 (s.reg 20#5) 0 capacity) :
    let rows := encodeAdmissionTrace s root capacity
    ∃ out, ControlPath .encode base s rows out ∧ rows.length ≤ 11 ∧ out.mem = s.mem ∧
      (match encodeCapacityError root capacity with
       | some err => out.pc = Routine.encode.address base + 0x146#64 ∧
           out.reg 10#5 = BitVec.ofNat 64 err.code
       | none => out.pc = Routine.encode.address base + 0x3a#64 ∧
           out.reg 5#5 = BitVec.ofNat 64 root ∧ out.reg 7#5 = 24#64) := by
  let next := encodeNestedGuard.step s
  have guard := encode_nested_guard_effect s
  have nextPC : next.pc = Routine.encode.address base + 0x1c#64 := by
    change (encodeNestedGuard.step s).pc = _
    rw [guard.1, if_pos ok, pc, BitVec.add_assoc] <;> rfl
  have nextRegs (r : Reg) : next.reg r = s.reg r := by
    change (encodeNestedGuard.step s).reg r = _
    simp only [CPU.reg, guard.2.1]
  have newRoot : WordAt next.mem.read8 (next.reg 19#5) 8 root := by
    rwa [guard.2.2, nextRegs]
  let tested := applySites next encodeRootCheck
  obtain ⟨testedPC, gotRoot, gotOffset, memTested⟩ := encode_root_check_effect next newRoot
  have start : ControlPath .encode base s [(s,encodeNestedGuard)] next :=
    .cons pc encode_admission_sites.1 (.nil _)
  have first := start.append (encode_root_check_control next nextPC)
  have testLen : (positionRows next encodeRootCheck).length = 4 := rfl
  have source : tested.mem = s.mem := memTested.trans guard.2.2
  by_cases wrap : wordLimit ≤ root + 24
  · have over : tested.pc = Routine.encode.address base + 0x144#64 := by
      change (applySites next encodeRootCheck).pc = _
      rw [testedPC, if_pos wrap, nextPC, BitVec.add_assoc] <;> rfl
    obtain ⟨closed, finalPC, finalStatus, finalMem⟩ := admission_status_overflow tested over
    simp only [encodeAdmissionTrace, if_pos wrap]
    refine ⟨_, first.append closed, ?_, finalMem.trans source, ?_⟩
    · simp only [List.length_append, List.length_singleton, encoder_rows_length]
      decide
    · simp only [encodeCapacityError, if_pos wrap]
      exact ⟨finalPC, finalStatus⟩
  have noWrap : tested.pc = Routine.encode.address base + 0x2a#64 := by
    change (applySites next encodeRootCheck).pc = _
    rw [testedPC, if_neg wrap, nextPC, BitVec.add_assoc] <;> rfl
  have outPointer : tested.reg 20#5 = s.reg 20#5 := by
    apply Eq.trans _ (nextRegs _)
    apply measure_frame_rows
    have known : encodeRootCheck.all (fun row => decide ((20#5 : Reg) ∉ measureWrites row.2)) = true := by decide
    exact fun row seen => of_decide_eq_true (List.all_eq_true.mp known row seen)
  have initialSize : WordAt tested.mem.read8 (tested.reg 20#5) 0 capacity := by
    rwa [source, outPointer]
  let checked := applySites tested encodeReadCapacity
  obtain ⟨checkPC, cap, checkMem⟩ := encode_capacity_read_effect tested initialSize gotOffset
  have upto := first.append (encode_capacity_read_control tested noWrap)
  have capLen : (positionRows tested encodeReadCapacity).length = 2 := rfl
  by_cases tight : capacity < 24
  · have refuse : checked.pc = Routine.encode.address base + 0x140#64 := by
      change (applySites tested encodeReadCapacity).pc = _
      rw [checkPC, if_pos tight, noWrap, BitVec.add_assoc] <;> rfl
    obtain ⟨closed, finalPC, finalStatus, finalMem⟩ := admission_status_short checked refuse
    simp only [encodeAdmissionTrace, if_neg wrap, if_pos tight]
    refine ⟨_, upto.append closed, ?_, finalMem.trans (checkMem.trans source), ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, encoder_rows_length]
      decide
    · simp only [encodeCapacityError, if_neg wrap, if_pos (show capacity < 24 + root by omega)]
      exact ⟨finalPC, finalStatus⟩
  have nextBlock : checked.pc = Routine.encode.address base + 0x32#64 := by
    change (applySites tested encodeReadCapacity).pc = _
    rw [checkPC, if_neg tight, noWrap, BitVec.add_assoc] <;> rfl
  have preserved (r : Reg) (none : r ≠ 6#5) : checked.reg r = tested.reg r := by
    apply measure_frame_rows
    have known : encodeReadCapacity.all (fun row =>
        (measureWrites row.2).all (fun j => decide (j = 6#5))) = true := by decide
    intro row seen wrote
    exact none (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp known row seen) r wrote))
  obtain ⟨donePC, doneMem⟩ := encode_payload_capacity_effect checked available.1 rootWord.1
    (by omega) cap ((preserved _ (by decide)).trans gotRoot) ((preserved _ (by decide)).trans gotOffset)
  let done := applySites checked encodeCheckPayloadCapacity
  have considered := upto.append (encode_payload_capacity_control checked nextBlock)
  have checkedLen : (positionRows checked encodeCheckPayloadCapacity).length = 2 := rfl
  by_cases missing : capacity < 24 + root
  · have refuse : done.pc = Routine.encode.address base + 0x140#64 := by
      change (applySites checked encodeCheckPayloadCapacity).pc = _
      rw [donePC, if_pos missing, nextBlock, BitVec.add_assoc] <;> rfl
    obtain ⟨closed, finalPC, finalStatus, finalMem⟩ := admission_status_short done refuse
    simp only [encodeAdmissionTrace, if_neg wrap, if_neg tight, if_pos (show capacity < root + 24 by omega)]
    refine ⟨_, considered.append closed, ?_, finalMem.trans (doneMem.trans (checkMem.trans source)), ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil, encoder_rows_length]
      decide
    · simp only [encodeCapacityError, if_neg wrap, if_pos missing]
      exact ⟨finalPC, finalStatus⟩
  have proceed : done.pc = Routine.encode.address base + 0x3a#64 := by
    change (applySites checked encodeCheckPayloadCapacity).pc = _
    rw [donePC, if_neg missing, nextBlock, BitVec.add_assoc] <;> rfl
  have fixed (r : Reg) (none : r ≠ 6#5) : done.reg r = tested.reg r :=
    (capacity_sub_preserves checked r none).trans (preserved r none)
  simp only [encodeAdmissionTrace, if_neg wrap, if_neg tight, if_neg (show ¬capacity < root + 24 by omega)]
  refine ⟨done, considered, ?_, doneMem.trans (checkMem.trans source), ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, encoder_rows_length]
    decide
  · simp only [encodeCapacityError, if_neg wrap, if_neg missing]
    exact ⟨proceed, (fixed _ (by decide)).trans gotRoot, (fixed _ (by decide)).trans gotOffset⟩

#print axioms encode_admission_control

end Rlp.RISCV64
