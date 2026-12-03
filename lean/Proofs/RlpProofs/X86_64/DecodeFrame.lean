import RlpProofs.X86_64.DecodeFrameWords
import RlpProofs.X86_64.DecodeReturn

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private theorem restoration_address (sp : Val) (delta : Nat)
    (listed : delta ∈ [0, 8, 16, 24, 32, 40, 48]) :
    sp - (48 : Val) + BitVec.ofNat 64 delta = sp - BitVec.ofNat 64 (48 - delta) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  apply congrArg (sp + ·)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem restoration_lane
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .decode call place authority before) (delta : Nat)
    (listed : delta ∈ [0, 8, 16, 24, 32, 40, 48]) (lane : Nat) (inside : lane < 8) :
    place.stack.Contains
      (before.regs.get .rsp - 48 + BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
  rw [restoration_address _ _ listed]
  exact decode_stack_lane entry (48 - delta) (by omega) lane inside

set_option maxRecDepth 12000 in
/-- Reconstruct the actual saved register and link words from the preserved
native frame, and retire the verified decoder epilogue. -/
theorem decode_return_from_frame
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    (entry : Entry target .decode call place authority before)
    (tick : Nat) (pc : state.rip = place.code.base + 0x26c)
    (loaded : ImageLoaded place.code.base state.mem) (live : state.ms = none)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 48)
    (frame : ∀ a, place.stack.Contains a →
      state.mem.read a = (decodePushSix place.code.base before).mem.read a) :
    ∃ out trace, trace = decodeRestoreTrace place.code.base (state.regs.get .rsp) ∧
      runUntilReturn place.code.base (permits authority) sequential 7 0 tick state = some (out, trace) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none ∧ out.flags.df = state.flags.df ∧
      (∀ r ∈ calleeSaved, out.regs.get r = before.regs.get r) ∧ out.regs.get .rax = state.regs.get .rax := by
  have native := entry.2.2.2.2
  have agrees (delta : Nat) (listed : delta ∈ [0, 8, 16, 24, 32, 40, 48]) :
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) =
        (decodePushSix place.code.base before).mem.readSize .q
          (before.regs.get .rsp - BitVec.ofNat 64 (48 - delta)) := by
    rw [← restoration_address _ _ listed, ← stack]
    apply Mem.readN_congr
    intro lane inside
    apply frame
    rw [stack]
    exact restoration_lane entry delta listed lane inside
  have saved (r : GPR) (delta : Nat) (listed : (r, delta) ∈ [(.r15, 0), (.r14, 8),
      (.r13, 16), (.r12, 24), (.rbp, 32), (.rbx, 40)]) :
      state.mem.readSize .q (state.regs.get .rsp + BitVec.ofNat 64 delta) = before.regs.get r := by
    have listedDelta : delta ∈ [0, 8, 16, 24, 32, 40, 48] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    have returnSlot : (r, 48 - delta) ∈ [(.rbx, 8), (.rbp, 16), (.r12, 24),
        (.r13, 32), (.r14, 40), (.r15, 48)] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at listed
      rcases listed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    exact (agrees delta listedDelta).trans (decoder_ready_saved_reg place.code.base before returnSlot)
  have link : state.mem.readSize .q (state.regs.get .rsp + 48) = place.returnAddress := by
    calc
      _ = (decodePushSix place.code.base before).mem.readSize .q
          (before.regs.get .rsp - BitVec.ofNat 64 (48 - 48)) := agrees 48 (by simp)
      _ = (decodePushSix place.code.base before).mem.readSize .q (before.regs.get .rsp) := by
        rw [show BitVec.ofNat 64 (48 - 48) = 0#64 from rfl, BitVec.sub_zero]
      _ = _ := (decoder_ready_caller_link place.code.base before).trans native.link
  have fetch : ∀ row ∈ [(0x26c, 2), (0x26e, 2), (0x270, 2), (0x272, 2),
      (0x274, 1), (0x275, 1), (0x276, 1)],
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply decode_grants_fetch entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have read : ∀ delta ∈ [0, 8, 16, 24, 32, 40, 48],
      permits authority ⟨.read, state.regs.get .rsp + BitVec.ofNat 64 delta, 8⟩ = true := by
    intro delta member
    apply permits_of_lanes
    intro lane inside
    rw [stack]
    exact entry.2.2.1.2.2.2.2.2.2.2.1 _ (.inr (.inr (restoration_lane entry delta member lane inside)))
  exact decode_restore tick pc loaded live native.canonicalReturn stack saved link fetch read

end Rlp.X86_64
