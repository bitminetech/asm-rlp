import RlpProofs.RISCV64.EncodeFrameSites

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64

/-- The saved integer registers and their offsets in the native 48-byte frame. -/
def encodeSavedSlots : List (Reg × Addr) := [(1,0),(9,8),(18,16),(19,24),(20,32)]

def encodeFrameMemory (s : CPU) : Arm64.Memory :=
  encodeSavedSlots.foldl (fun m slot => m.write64 (s.reg 2#5 - 48#64 + slot.2) (s.reg slot.1)) s.mem

private def reserveFrame (s : CPU) : CPU :=
  (s.advance 2).put 2 (s.reg 2 + (-48#64))

private def saveFrameSlot (s : CPU) (slot : Reg × Addr) : CPU :=
  (s.advance 2).write (s.mem.write64 (s.reg 2 + slot.2) (s.reg slot.1))

private def moveArgument (s : CPU) (r : Reg × Reg) : CPU :=
  (s.advance 2).put r.1 (s.reg 0 + s.reg r.2)

private def moves : List (Reg × Reg) := [(9,10),(18,11),(19,12),(20,13)]

private def beforeEncodeJal (s : CPU) : CPU :=
  moves.foldl moveArgument (encodeSavedSlots.foldl saveFrameSlot (reserveFrame s))

private theorem run_enter (s : CPU) :
    applySites s encodeFrameEnter = Crypto.HMACSHA256.RISCV64.Op.step
        (.jal 1 (-0x114#64)) (beforeEncodeJal s) := rfl

private theorem save_slot_reg (s : CPU) (p : Reg × Addr) (r : Reg) :
    (saveFrameSlot s p).reg r = s.reg r := rfl

private theorem save_frame_regs (s : CPU) (slots : List (Reg × Addr)) (r : Reg) :
    (slots.foldl saveFrameSlot s).reg r = s.reg r := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot slots ih =>
    exact (ih (saveFrameSlot s slot)).trans (save_slot_reg s slot r)

private theorem save_frame_mem (s : CPU) (slots : List (Reg × Addr)) :
    (slots.foldl saveFrameSlot s).mem =
      slots.foldl (fun m slot => m.write64 (s.reg 2 + slot.2) (s.reg slot.1)) s.mem := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot slots ih =>
    simp only [List.foldl_cons]
    rw [ih]
    have mem : (saveFrameSlot s slot).mem = s.mem.write64 (s.reg 2 + slot.2) (s.reg slot.1) := rfl
    simp only [save_slot_reg, mem]

private theorem fold_pc_two {α : Type} (step : CPU → α → CPU)
    (pc : ∀ s a, (step s a).pc = s.pc + 2#64) (code : List α) (s : CPU) :
    (code.foldl step s).pc = s.pc + BitVec.ofNat 64 (2*code.length) := by
  induction code generalizing s with
  | nil =>
    change s.pc = s.pc + 0#64
    exact (BitVec.add_zero _).symm
  | cons instruction rest ih =>
    rw [List.foldl_cons, ih, pc, List.length_cons, show 2*(rest.length+1)=2+2*rest.length by omega,
      BitVec.ofNat_add, BitVec.add_assoc]

private theorem reserve_reg (s : CPU) {r : Reg} (nz : r ≠ 0) :
    (reserveFrame s).reg r = if r = 2 then s.reg 2 + (-48#64) else s.reg r := by
  simp only [reserveFrame, reg_put, reg_advance, if_neg nz]

private theorem move_reg (s : CPU) (pair : Reg × Reg) {r : Reg} (nz : r ≠ 0) :
    (moveArgument s pair).reg r = if r = pair.1 then s.reg pair.2 else s.reg r := by
  have zeroAdd (x : Addr) : (0 : Addr) + x = x := BitVec.zero_add x
  simp only [moveArgument, reg_put, reg_advance, reg_zero, zeroAdd, if_neg nz]

private theorem moves_memory (s : CPU) (code : List (Reg × Reg)) :
    (code.foldl moveArgument s).mem = s.mem := by
  induction code generalizing s with
  | nil => rfl
  | cons instruction rest ih =>
    rw [List.foldl_cons, ih]
    rfl

private theorem before_jal_pc (s : CPU) : (beforeEncodeJal s).pc = s.pc + 20#64 := by
  rw [beforeEncodeJal, fold_pc_two moveArgument (fun _ _ => rfl),
    fold_pc_two saveFrameSlot (fun _ _ => rfl)]
  change s.pc + 2#64 + 10#64 + 8#64 = _
  rw [BitVec.add_assoc, BitVec.add_assoc] <;> rfl

private theorem reserve_mem (s : CPU) : (reserveFrame s).mem = s.mem := rfl
private theorem reserve_sp (s : CPU) : (reserveFrame s).reg 2 = s.reg 2 + (-48#64) := by
  have nz : (2 : Reg) ≠ 0 := by decide
  simp only [reserve_reg s nz, if_true]

private theorem reserve_other (s : CPU) {r : Reg} (nz : r ≠ 0) (notSP : r ≠ 2) :
    (reserveFrame s).reg r = s.reg r := by
  rw [reserve_reg s nz, if_neg notSP]

private theorem same_fold {α β : Type} (code : List α) (left right : β → α → β)
    (agree : ∀ m q, q ∈ code → left m q = right m q) (initial : β) :
    code.foldl left initial = code.foldl right initial := by
  induction code generalizing initial with
  | nil => rfl
  | cons operation code ih =>
    change code.foldl left (left initial operation) = code.foldl right (right initial operation)
    rw [agree initial operation List.mem_cons_self]
    exact ih (fun m q seen => agree m q (List.mem_cons_of_mem _ seen)) _

private theorem before_jal_memory (s : CPU) :
    (beforeEncodeJal s).mem = encodeFrameMemory s := by
  rw [beforeEncodeJal, moves_memory, save_frame_mem, reserve_mem, reserve_sp]
  have same (slot : Reg × Addr) (h : slot ∈ encodeSavedSlots) :
      (reserveFrame s).reg slot.1 = s.reg slot.1 := by
    simp only [encodeSavedSlots, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact reserve_other s (by decide) (by decide)
  unfold encodeFrameMemory
  rw [BitVec.sub_eq_add_neg]
  apply same_fold
  intro m slot seen
  rw [same slot seen] <;> rfl

private theorem moved_args (s : CPU) {r : Reg} (nz : r ≠ 0) :
    (moves.foldl moveArgument s).reg r =
      if r = 20 then s.reg 13
      else if r = 19 then s.reg 12
      else if r = 18 then s.reg 11
      else if r = 9 then s.reg 10 else s.reg r := by
  simp only [moves, List.foldl_cons, List.foldl_nil, move_reg _ _ nz,
    move_reg _ _ (show (13 : Reg) ≠ 0 by decide), move_reg _ _ (show (12 : Reg) ≠ 0 by decide),
    move_reg _ _ (show (11 : Reg) ≠ 0 by decide)]
  rfl

private theorem before_jal_reg (s : CPU) {r : Reg} (nz : r ≠ 0) :
    (beforeEncodeJal s).reg r =
      if r = 20 then s.reg 13
      else if r = 19 then s.reg 12
      else if r = 18 then s.reg 11
      else if r = 9 then s.reg 10
      else if r = 2 then s.reg 2 - 48#64 else s.reg r := by
  unfold beforeEncodeJal
  rw [moved_args _ nz]
  simp only [save_frame_regs, reserve_reg _ nz,
    reserve_other _ (show (13 : Reg) ≠ 0 by decide) (by decide),
    reserve_other _ (show (12 : Reg) ≠ 0 by decide) (by decide),
    reserve_other _ (show (11 : Reg) ≠ 0 by decide) (by decide),
    reserve_other _ (show (10 : Reg) ≠ 0 by decide) (by decide),
    BitVec.sub_eq_add_neg]

private theorem jal_reg (s : CPU) (d r : Reg) (relative : Addr) :
    (Crypto.HMACSHA256.RISCV64.Op.step (.jal d relative) s).reg r =
      (s.put d (s.pc + 4#64)).reg r := rfl

private theorem jal_pc (s : CPU) (d : Reg) (relative : Addr) :
    (Crypto.HMACSHA256.RISCV64.Op.step (.jal d relative) s).pc = s.pc + relative := rfl

private theorem jal_mem (s : CPU) (d : Reg) (relative : Addr) :
    (Crypto.HMACSHA256.RISCV64.Op.step (.jal d relative) s).mem = s.mem := rfl

set_option maxRecDepth 32768 in
set_option maxHeartbeats 450000 in
theorem encode_frame_enter_effect (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base) :
    let out := applySites s encodeFrameEnter
    out.pc = Routine.measure.address base ∧ out.mem = encodeFrameMemory s ∧
    ∀ r : Reg, r ≠ 0 → out.reg r =
      if r = 1 then Routine.encode.address base + 24#64
      else if r = 20 then s.reg 13
      else if r = 19 then s.reg 12
      else if r = 18 then s.reg 11
      else if r = 9 then s.reg 10
      else if r = 2 then s.reg 2 - 48#64 else s.reg r := by
  let q := beforeEncodeJal s
  have outPC : (applySites s encodeFrameEnter).pc = q.pc + (-0x114#64) := by
    rw [run_enter, jal_pc]
  have outMem : (applySites s encodeFrameEnter).mem = q.mem := by rw [run_enter, jal_mem]
  refine ⟨?_, outMem.trans (before_jal_memory s), ?_⟩
  · rw [outPC, before_jal_pc, pc]
    unfold Routine.address
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · intro r nz
    rw [run_enter, jal_reg]
    change (q.put 1 (q.pc + 4#64)).reg r = _
    rw [reg_put, if_neg nz]
    have link : q.pc + 4#64 = Routine.encode.address base + 24#64 := by
      have earlier : q.pc = s.pc + 20#64 := before_jal_pc s
      rw [earlier, pc, BitVec.add_assoc] <;> rfl
    have before := before_jal_reg s nz
    change q.reg r = _ at before
    rw [link, before]

#print axioms encode_frame_enter_effect

end Rlp.RISCV64
