import RlpProofs.X86_64.EncodeSizeSlots
import RlpProofs.X86_64.EncodeSizeReturn

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private theorem epilogue_address (sp : Val) (delta : Nat) (listed : delta ∈ [8, 16, 24]) :
    sp - (24 : Val) + BitVec.ofNat 64 delta = sp - BitVec.ofNat 64 (24 - delta) := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc sp, BitVec.sub_eq_add_neg]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl <;> apply congrArg (sp + ·) <;> decide +kernel

private theorem epilogue_lane
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encodeSize call place authority before)
    (delta : Nat) (listed : delta ∈ [8, 16, 24]) (lane : Nat) (inside : lane < 8) :
    place.stack.Contains
      (before.regs.get .rsp - 24 + BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  rw [epilogue_address _ _ listed]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl
  · exact encode_size_saved_lane entry 16 (by simp) lane inside
  · exact encode_size_saved_lane entry 8 (by simp) lane inside
  · rw [encode_size_stack_pointer entry]
    have count : place.stack.bytes = 40 := entry.2.2.2.1
    have eq : place.stack.base + 32 - BitVec.ofNat 64 (24 - 24) + BitVec.ofNat 64 lane =
        place.stack.base + BitVec.ofNat 64 (32 + lane) := by
      rw [show BitVec.ofNat 64 (24 - 24) = 0#64 from rfl, BitVec.sub_zero,
        BitVec.add_assoc]
      exact congrArg (place.stack.base + ·) (BitVec.ofNat_add 32 lane).symm
    rw [eq]
    exact code_address entry.2.2.1.2.1 (by omega)

set_option maxRecDepth 12000 in
/-- The actual epilogue restores the outer entry ABI when earlier effects
have preserved the saved stack words. -/
theorem encode_size_return_from_saved
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    (entry : Entry target .encodeSize call place authority before)
    (tick : Nat) (pc : state.rip = place.code.base + 0x38b)
    (loaded : ImageLoaded place.code.base state.mem) (live : state.ms = none)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 24)
    (mem : ∀ a, place.stack.Contains a →
      state.mem.read a = (encodeSizeSavedMemory place before).read a) :
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential 4 0 tick state = some (out, trace) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.regs.get .rbp = before.regs.get .rbp ∧ out.regs.get .rbx = before.regs.get .rbx ∧
      out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧ trace.length = 4 ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → out.regs.get r = state.regs.get r) ∧
      trace = encodeSizeReturnTrace place.code.base (before.regs.get .rsp - 24) := by
  have native := entry.2.2.2.2
  have agree (delta : Nat) (listed : delta ∈ [8, 16, 24]) :
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) =
      (encodeSizeSavedMemory place before).readSize .q
        (before.regs.get .rsp - BitVec.ofNat 64 (24 - delta)) := by
    rw [← epilogue_address _ _ listed, ← stack]
    apply Mem.readN_congr
    intro lane inside
    apply mem
    rw [stack]
    exact epilogue_lane entry delta listed lane inside
  have savedP := (agree 8 (by simp)).trans (encode_size_saved_rbp place before)
  have savedB := (agree 16 (by simp)).trans (encode_size_saved_rbx place before)
  have savedIP : state.mem.readSize .q (state.regs.get .rsp + 24) = place.returnAddress := by
    calc
      _ = (encodeSizeSavedMemory place before).readSize .q
          (before.regs.get .rsp - BitVec.ofNat 64 (24 - 24)) := agree 24 (by simp)
      _ = (encodeSizeSavedMemory place before).readSize .q (before.regs.get .rsp) := by
        rw [show BitVec.ofNat 64 (24 - 24) = 0#64 from rfl, BitVec.sub_zero]
      _ = _ := (encode_size_saved_ip place before).trans native.link
  have fetch : ∀ row ∈ [(0x38b, 4), (0x38f, 1), (0x390, 1), (0x391, 1)],
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply encode_size_fetch entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
  have read : ∀ delta ∈ [8, 16, 24],
      permits authority ⟨.read, state.regs.get .rsp + BitVec.ofNat 64 delta, 8⟩ = true := by
    intro delta listed
    apply permits_of_lanes
    intro lane inside
    rw [stack]
    exact entry.2.2.1.2.2.2.2.2.2.2.1 _
      (.inr (.inr (epilogue_lane entry delta listed lane inside)))
  obtain ⟨out, trace, run, returned, sp, p, b, memory, running, direction, length, same, observed⟩ :=
    encode_size_returns tick pc loaded live native.canonicalReturn savedP savedB savedIP fetch read
  rw [stack, BitVec.sub_eq_add_neg, BitVec.add_assoc] at sp
  have restored : out.regs.get .rsp = before.regs.get .rsp + 8 :=
    sp.trans (congrArg (before.regs.get .rsp + ·) (show -(24 : Val) + 32 = 8 by decide +kernel))
  exact ⟨out, trace, run, returned, restored, p, b, memory, running, direction, length, same, observed.trans (congrArg _ stack)⟩

end Rlp.X86_64
