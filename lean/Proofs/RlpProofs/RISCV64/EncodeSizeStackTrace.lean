import RlpProofs.RISCV64.EncodeSizeStackEvents
import RlpProofs.RISCV64.EncodeSizeSerialState
import RlpProofs.RISCV64.MeasureStack

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Baseline (Region)
open Rlp.Baseline (Event Placement StackAccess)
open Rlp.Layout

set_option maxHeartbeats 1000000

private theorem event_sp (op : Op) (s : CPU) : (observation op s).sp = s.reg 2#5 := rfl

private theorem map_sp_const {events : List Event} {sp : Addr}
    (always : ∀ e ∈ events, e.sp = sp) : events.map Event.sp = List.replicate events.length sp := by
  induction events with
  | nil => rfl
  | cons e events ih =>
    simp only [List.map_cons, List.length_cons, List.replicate_succ, always e List.mem_cons_self,
      ih (fun x seen => always x (List.mem_cons_of_mem _ seen))]

private theorem prologue_stack_vector (s : CPU) :
    ((positionRows s encodeSizePrologue).map (fun row => observation row.2 row.1)).map Event.sp =
        s.reg 2#5 :: List.replicate 6 (s.reg 2#5 - 32#64) := by
  simp only [encodeSizePrologue, positionRows, List.map_cons, List.map_nil, event_sp]
  simp only [Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
  have q0 : (2#5 : Crypto.RISCV64.Reg) ≠ 0 := by decide
  have q9 : (2#5 : Crypto.RISCV64.Reg) ≠ 9 := by decide
  have q18 : (2#5 : Crypto.RISCV64.Reg) ≠ 18 := by decide
  have q2 : (2#5 : Crypto.RISCV64.Reg) = 2 := by decide
  simp only [q0, q9, q18, q2, if_false, if_true, if_neg, if_pos, List.replicate_succ,
    List.replicate_zero, BitVec.sub_eq_add_neg]

private theorem restore_stack_vector (s : CPU) :
    ((positionRows s encodeSizeEpiloguePrefix).map (fun row => observation row.2 row.1)).map Event.sp =
      List.replicate 4 (s.reg 2#5) := by
  simp only [encodeSizeEpiloguePrefix, encodeSizeEpilogue, List.take_succ_cons, List.take_zero,
    positionRows, List.map_cons, List.map_nil, event_sp, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
  have q0 : (2#5 : Crypto.RISCV64.Reg) ≠ 0 := by decide
  have q1 : (2#5 : Crypto.RISCV64.Reg) ≠ 1 := by decide
  have q9 : (2#5 : Crypto.RISCV64.Reg) ≠ 9 := by decide
  have q18 : (2#5 : Crypto.RISCV64.Reg) ≠ 18 := by decide
  simp only [q0, q1, q9, q18, if_false, List.replicate_succ, List.replicate_zero]

private theorem return_stack_cursor (s : CPU) : (beforeEncodeSizeRet s).reg 2#5 = s.reg 2#5 + 32#64 := by
  have retSP (q : CPU) : (measureRet.step q).reg 2#5 = q.reg 2#5 := rfl
  rw [← retSP (beforeEncodeSizeRet s)]
  change (runEncodeSizeEpilogue s).reg 2#5 = _
  exact (encode_size_epilogue s rfl rfl rfl).2.1

theorem encode_size_sp_split {p : Placement} {c : Call} {s : CPU} (serial : EncodeSizeSerial p c s)
    (start : serial.startRows = positionRows s encodeSizePrologue)
    (finish : serial.restoreRows = positionRows serial.beforeRestore encodeSizeEpiloguePrefix)
    (pop : serial.beforeReturn = beforeEncodeSizeRet serial.beforeRestore)
    (allocated : s.reg 2#5 - 32#64 = p.stack.base)
    (innerSP : serial.beforeMeasure.reg 2#5 = p.stack.base)
    (endingSP : serial.beforeRestore.reg 2#5 = p.stack.base)
    (middleSP : ∀ e ∈ serial.sizeRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base) :
    serial.events.map Event.sp = (s.reg 2#5 :: List.replicate 6 p.stack.base) ++
      (List.replicate serial.measureRows.length p.stack.base ++
        (List.replicate serial.sizeRows.length p.stack.base ++
          (List.replicate 4 p.stack.base ++ [p.stack.base + 32#64]))) := by
  unfold EncodeSizeSerial.events
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [start, prologue_stack_vector, allocated, finish, restore_stack_vector, endingSP,
    map_sp_const (fun e hit => (serial.measurePath.measure_observed_sp e hit).trans innerSP),
    map_sp_const middleSP, List.length_map, List.length_map]
  change _ ++ (_ ++ (_ ++ (_ ++ [(serial.beforeReturn).reg 2#5]))) = _
  rw [pop, return_stack_cursor, endingSP]

private theorem sp_value_of_vector {events : List Event} {sp : Addr} {e : Event} {n : Nat}
    (only : events.map Event.sp = List.replicate n sp) (member : e ∈ events) : e.sp = sp := by
  have h := List.mem_map_of_mem Event.sp member
  rw [only] at h
  exact List.eq_of_mem_replicate h

theorem encode_size_stack_trace {p : Placement} {c : Call} {s : CPU} (serial : EncodeSizeSerial p c s)
    (start : serial.startRows = positionRows s encodeSizePrologue)
    (finish : serial.restoreRows = positionRows serial.beforeRestore encodeSizeEpiloguePrefix)
    (pop : serial.beforeReturn = beforeEncodeSizeRet serial.beforeRestore)
    (allocated : s.reg 2#5 - 32#64 = p.stack.base)
    (entrySP : s.reg 2#5 = p.stack.base + BitVec.ofNat 64 p.stack.bytes)
    (bytes : p.stack.bytes = 32)
    (innerSP : serial.beforeMeasure.reg 2#5 = p.stack.base)
    (endingSP : serial.beforeRestore.reg 2#5 = p.stack.base)
    (middleSP : ∀ e ∈ serial.sizeRows.map (fun row => observation row.2 row.1), e.sp = p.stack.base) :
    ∀ e ∈ serial.events, ∀ rest, StackAccess p.stack e rest := by
  intro e member rest
  have sizeFits : p.stack.bytes < 2^64 := by rw [bytes]; decide
  simp only [EncodeSizeSerial.events, List.mem_append, List.mem_singleton] at member
  rcases member with first | inner | mid | finishStim | rfl
  · rw [start] at first
    have h := prologue_stack_vector s
    rw [allocated] at h
    change e ∈ observation encodeSizePrologue[0].2 s ::
      (positionRows (encodeSizePrologue[0].2.step s) (encodeSizePrologue.drop 1)).map
        (fun row => observation row.2 row.1) at first
    rcases List.mem_cons.mp first with rfl | remaining
    · apply stack_access_no_data entrySP sizeFits _ rest
      rfl
    · have bottom :
          ((positionRows (encodeSizePrologue[0].2.step s) (encodeSizePrologue.drop 1)).map
            (fun row => observation row.2 row.1)).map Event.sp = List.replicate 6 p.stack.base := by
        exact (List.cons.inj h).2
      exact stack_access_live_frame (sp_value_of_vector bottom remaining) rest
  · exact stack_access_live_frame ((serial.measurePath.measure_observed_sp e inner).trans innerSP) rest
  · exact stack_access_live_frame (middleSP e mid) rest
  · rw [finish] at finishStim
    have h := restore_stack_vector serial.beforeRestore
    rw [endingSP] at h
    exact stack_access_live_frame (sp_value_of_vector h finishStim) rest
  · apply stack_access_no_data _ sizeFits _ rest
    · change serial.beforeReturn.reg 2#5 = _
      rw [pop, return_stack_cursor, endingSP, bytes]
      rfl
    · rfl

#print axioms encode_size_sp_split
#print axioms encode_size_stack_trace

end Rlp.RISCV64
