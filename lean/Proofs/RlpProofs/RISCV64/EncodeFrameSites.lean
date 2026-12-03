import RlpProofs.RISCV64.MeasurePreserves

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Reg)

private abbrev scalar (i : Instruction) : Op :=
  .core (.core (.core (.scalar i)))

def encodeFrameEnter : List (Nat × Op) :=
  [ (0x0, scalar ⟨.addi 2 2 (-48#64),2⟩)
  , (0x2, scalar ⟨.store .double 1 2 0,2⟩)
  , (0x4, scalar ⟨.store .double 9 2 8,2⟩)
  , (0x6, scalar ⟨.store .double 18 2 16,2⟩)
  , (0x8, scalar ⟨.store .double 19 2 24,2⟩)
  , (0xa, scalar ⟨.store .double 20 2 32,2⟩)
  , (0xc, scalar ⟨.add 9 0 10,2⟩)
  , (0xe, scalar ⟨.add 18 0 11,2⟩)
  , (0x10, scalar ⟨.add 19 0 12,2⟩)
  , (0x12, scalar ⟨.add 20 0 13,2⟩)
  , (0x14, .core (.core (.core (.jal 1 (-0x114#64))))) ]

def encodeFrameExit : List (Nat × Op) :=
  [ (0x146, scalar ⟨.load .double 1 2 0,2⟩)
  , (0x148, scalar ⟨.load .double 9 2 8,2⟩)
  , (0x14a, scalar ⟨.load .double 18 2 16,2⟩)
  , (0x14c, scalar ⟨.load .double 19 2 24,2⟩)
  , (0x14e, scalar ⟨.load .double 20 2 32,2⟩)
  , (0x150, scalar ⟨.addi 2 2 48,2⟩)
  , (0x152, scalar ⟨.ret,2⟩) ]

theorem encode_frame_sites :
    ∀ row ∈ encodeFrameEnter ++ encodeFrameExit, Routine.encode.opAt row.1 = some row.2 := by
  have checked : (encodeFrameEnter ++ encodeFrameExit).all (fun row =>
      decide (Routine.encode.opAt row.1 = some row.2)) = true := by decide +kernel
  exact fun row mem => of_decide_eq_true (List.all_eq_true.mp checked row mem)

private theorem pc_of_steps (sites : List (Nat × Op)) (s : CPU)
    (fixed : ∀ row ∈ sites, ∀ before : CPU, (row.2.step before).pc = before.pc + 2#64) :
    (applySites s sites).pc = s.pc + BitVec.ofNat 64 (2*sites.length) := by
  induction sites generalizing s with
  | nil =>
    change s.pc = s.pc + 0#64
    exact (BitVec.add_zero _).symm
  | cons first sites ih =>
    change (applySites (first.2.step s) sites).pc = s.pc + BitVec.ofNat 64 (2*(sites.length+1))
    rw [ih (first.2.step s) (fun row seen => fixed row (List.mem_cons_of_mem _ seen)),
      fixed first List.mem_cons_self, BitVec.add_assoc,
      show 2*(sites.length+1)=2+2*sites.length by omega, BitVec.ofNat_add]

/-- A list of compressed instructions may end in a call or a return. All
observed PCs in the prefix advance by one halfword. -/
theorem linked_halfword_prefix (routine : Routine) (sites : List (Nat × Op)) (s : CPU)
    {base : Addr} {offset : Nat} (pc : s.pc = routine.address base + BitVec.ofNat 64 offset)
    (decoded : ∀ row ∈ sites, routine.opAt row.1 = some row.2)
    (sequential : ∀ row ∈ sites.take (sites.length - 1), ∀ before : CPU,
      (row.2.step before).pc = before.pc + 2#64)
    (location : ∀ j (within : j < sites.length), sites[j].1 = offset + 2*j) :
    ControlPath routine base s (positionRows s sites) (applySites s sites) := by
  apply ControlPath.of_rows sites decoded
  intro j bound
  have taken : sites.take j = (sites.take (sites.length - 1)).take j := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have len : (sites.take j).length = j := by rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]
  have cursor := pc_of_steps (sites.take j) s (fun row seen =>
    sequential row (List.mem_of_mem_take (taken ▸ seen)))
  change (applySites s (sites.take j)).pc = _
  rw [cursor, len, pc, location j bound, BitVec.ofNat_add, BitVec.add_assoc]

theorem encode_frame_enter_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base) :
    ControlPath .encode base s (positionRows s encodeFrameEnter) (applySites s encodeFrameEnter) := by
  apply linked_halfword_prefix .encode encodeFrameEnter s (offset := 0)
  · simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using pc
  · exact fun row seen => encode_frame_sites row (List.mem_append_left _ seen)
  · intro row seen state
    change row ∈ encodeFrameEnter.take 10 at seen
    simp only [encodeFrameEnter, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j within
    change j < 11 at within
    interval_cases j <;> rfl

theorem encode_frame_exit_control (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + 0x146#64) :
    ControlPath .encode base s (positionRows s encodeFrameExit) (applySites s encodeFrameExit) := by
  apply linked_halfword_prefix .encode encodeFrameExit s (offset := 0x146) pc
  · exact fun row seen => encode_frame_sites row (List.mem_append_right _ seen)
  · intro row seen state
    change row ∈ encodeFrameExit.take 6 at seen
    simp only [encodeFrameExit, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil,
      or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro j within
    change j < 7 at within
    interval_cases j <;> rfl

#print axioms encode_frame_enter_control
#print axioms encode_frame_exit_control

end Rlp.RISCV64
