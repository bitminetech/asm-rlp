import RlpProofs.X86_64.EncodeSavedWords
import RlpProofs.X86_64.EncodeRestore

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private theorem restoration_address (sp : Val) (delta : Nat)
    (listed : delta ∈ [8, 16, 24, 32, 40, 48, 56]) :
    sp - (56 : Val) + BitVec.ofNat 64 delta = sp - BitVec.ofNat 64 (56 - delta) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply congrArg (sp + ·)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem restoration_lane
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode call place authority before) (delta : Nat)
    (listed : delta ∈ [8, 16, 24, 32, 40, 48, 56]) (lane : Nat) (inside : lane < 8) :
    place.stack.Contains
      (before.regs.get .rsp - 56 + BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  rw [restoration_address _ _ listed]
  exact encode_stack_lane entry (56 - delta) (by omega) lane inside

set_option maxRecDepth 12000 in
/-- Reconstruct the actual saved register and link words from the preserved
native frame, and retire the verified encoder epilogue. -/
theorem encode_return_from_frame
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    (entry : Entry target .encode call place authority before)
    (tick : Nat) (pc : state.rip = place.code.base + 0x563)
    (loaded : ImageLoaded place.code.base state.mem) (live : state.ms = none)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 56)
    (frame : ∀ a, place.stack.Contains a →
      state.mem.read a = (encodeMeasureReady place.code.base before).mem.read a) :
    ∃ out trace, trace = encodeRestoreTrace place.code.base (state.regs.get .rsp) ∧
      runUntilReturn place.code.base (permits authority) sequential 8 0 tick state = some (out, trace) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧
      (∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r) ∧ out.regs.get .rax = state.regs.get .rax := by
  have native := entry.2.2.2.2
  have agrees (delta : Nat) (listed : delta ∈ [8, 16, 24, 32, 40, 48, 56]) :
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) =
        (encodeMeasureReady place.code.base before).mem.readSize .q
          (before.regs.get .rsp - BitVec.ofNat 64 (56 - delta)) := by
    rw [← restoration_address _ _ listed, ← stack]
    apply Mem.readN_congr
    intro lane inside
    apply frame
    rw [stack]
    exact restoration_lane entry delta listed lane inside
  have saved (r : GPR) (delta : Nat) (listed : (r, delta) ∈ [(.r15, 8), (.r14, 16),
      (.r13, 24), (.r12, 32), (.rbp, 40), (.rbx, 48)]) :
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) = before.regs.get r := by
    have listedDelta : delta ∈ [8, 16, 24, 32, 40, 48, 56] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have returnSlot : (r, 56 - delta) ∈ [(.rbx, 8), (.rbp, 16), (.r12, 24),
        (.r13, 32), (.r14, 40), (.r15, 48)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    exact (agrees delta listedDelta).trans (encoder_ready_saved_reg place.code.base before returnSlot)
  have link : state.mem.readSize .q (state.regs.get .rsp + 56) = place.returnAddress := by
    calc
      _ = (encodeMeasureReady place.code.base before).mem.readSize .q
          (before.regs.get .rsp - BitVec.ofNat 64 (56 - 56)) := agrees 56 (by simp)
      _ = (encodeMeasureReady place.code.base before).mem.readSize .q (before.regs.get .rsp) := by
        rw [show BitVec.ofNat 64 (56 - 56) = 0#64 from rfl, BitVec.sub_zero]
      _ = _ := (encoder_ready_caller_link place.code.base before).trans native.link
  have fetch : ∀ row ∈ [(0x563, 4), (0x567, 2), (0x569, 2), (0x56b, 2), (0x56d, 2),
      (0x56f, 1), (0x570, 1), (0x571, 1)],
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply encode_grants_fetch entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have read : ∀ delta ∈ [8, 16, 24, 32, 40, 48, 56],
      permits authority ⟨.read, state.regs.get .rsp + BitVec.ofNat 64 delta, 8⟩ = true := by
    intro delta member
    apply permits_of_lanes
    intro lane inside
    rw [stack]
    exact entry.2.2.1.2.2.2.2.2.2.2.1 _ (.inr (.inr (restoration_lane entry delta member lane inside)))
  exact encode_restore tick pc loaded live native.canonicalReturn stack saved link fetch read

end Rlp.X86_64
