import RlpProofs.X86_64.DecodePrepare
import RlpProofs.X86_64.DecodeRelation

set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout
open Rlp.RISCV64 (DecodeExit)

attribute [local irreducible] X86.step

def decodeExitRows : DecodeExit → List DecodeRow
  | .ok => [⟨0x247, 2, .binary .xor .d (.reg .rax) (.reg .rax)⟩, ⟨0x249, 2, .jump 0x21⟩]
  | .empty => []
  | .short => [⟨0x24b, 5, .move .d (.reg .rax) (.imm 1)⟩, ⟨0x250, 2, .jump 0x1a⟩]
  | .truncated => [⟨0x252, 5, .move .d (.reg .rax) (.imm 3)⟩, ⟨0x257, 2, .jump 0x13⟩]
  | .trailing => [⟨0x259, 5, .move .d (.reg .rax) (.imm 4)⟩, ⟨0x25e, 2, .jump 0xc⟩]
  | .negative => [⟨0x260, 5, .move .d (.reg .rax) (.imm 5)⟩, ⟨0x265, 2, .jump 5⟩]
  | .nonCanonical => [⟨0x267, 5, .move .d (.reg .rax) (.imm 6)⟩]

theorem decode_exit_cert (exit : DecodeExit) :
    (decodeExitRows exit).all (fun row => row.checked && row.validOperands && row.scalar && row.continues) = true := by
  cases exit <;> decide +kernel

theorem decode_exit_state (exit : DecodeExit) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset)
    (empty : exit = .empty → s.regs.get .rax = 2) :
    let out := decodeUpdates s (decodeExitRows exit)
    out.rip = base + 0x26c ∧ out.mem = s.mem ∧ out.ms = s.ms ∧ out.flags.df = s.flags.df ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rax = BitVec.ofNat 64 exit.status.code := by
  cases exit <;>
    simp only [decodeExitRows, decodeUpdates, DecodeRow.update, decode_branch_target, decode_jump_target, pc, DecodePoint.x86Offset,
      Rlp.RISCV64.DecodeExit.status, Rlp.Reference.Status.code, Cpu.getReg, Cpu.setReg,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, Value.writeView, BitVec.xor_self,
      Flags.logic, Flags.fromResult, empty, and_true, Bool.false_eq_true, if_false] <;>
    repeat' apply And.intro
  all_goals first | rfl | exact empty rfl | decide +kernel
set_option maxRecDepth 32000 in
theorem decode_exit_ready
    {call : Call} {place : Placement} {authority : Authority} {before s : Cpu}
    (entry : Entry target .decode call place authority before) (exit : DecodeExit)
    (pc : s.rip = place.code.base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset)
    (loaded : ImageLoaded place.code.base s.mem) :
    decodePrefixReady place.code.base (permits authority) s (decodeExitRows exit) := by
  have fetch (k n : Nat) (inside : k+n ≤ image.size) :
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 k, n⟩ = true :=
    decode_grants_fetch entry inside
  cases exit <;> simp only [decodeExitRows, decodePrefixReady, DecodeRow.event, DecodeRow.update,
    DecodePoint.x86Offset, observation, decode_branch_target, decode_jump_target, pc, Cpu.setRip,
    Cpu.setReg, Cpu.setFlags, Cpu.writeOperand, Cpu.undefBit, BitVec.add_assoc, loaded,
    decode_move_imm_access, decode_binary_regs_access, decode_entry_jump_access, List.all_cons, List.all_nil,
    Bool.and_true, and_true, true_and, Bool.false_eq_true, if_false] <;>
    repeat' apply And.intro
  all_goals first | exact loaded | exact fetch _ _ (by decide +kernel) | rfl

/-- Commit the native return status and retire the six pops plus caller RET. -/
theorem decode_exit_to_caller
    {call : Call} {place : Placement} {authority : Authority} {before s : Cpu}
    (entry : Entry target .decode call place authority before) (exit : DecodeExit) (tick : Nat)
    (pc : s.rip = place.code.base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset)
    (loaded : ImageLoaded place.code.base s.mem) (live : s.ms = none)
    (empty : exit = .empty → s.regs.get .rax = 2)
    (df : s.flags.df = false)
    (stack : s.regs.get .rsp = before.regs.get .rsp - 48)
    (frame : ∀ a, place.stack.Contains a →
      s.mem.read a = (decodePushSix place.code.base before).mem.read a) :
    ∃ out trace,
      runUntilReturn place.code.base (permits authority) sequential
        (7 + (decodeExitRows exit).length) 0 tick s = some (out, trace) ∧
      trace = decodeUpdateEvents s (decodeExitRows exit) ++
        decodeRestoreTrace place.code.base (s.regs.get .rsp) ∧ returned place before out ∧
      out.mem = s.mem ∧ out.regs.get .rax = BitVec.ofNat 64 exit.status.code := by
  let middle := decodeUpdates s (decodeExitRows exit)
  obtain ⟨mpc, mm, ml, md, msp, status⟩ := decode_exit_state exit pc empty
  obtain ⟨out, tail, trace, run, ret, sp, mem, alive, finalDf, regs, rax⟩ :=
    decode_return_from_frame (state := middle) entry (tick + (decodeExitRows exit).length)
      mpc (mm.symm ▸ loaded) (ml.trans live) (msp.trans stack) (by intro addr inside; change (decodeUpdates s (decodeExitRows exit)).mem.read addr = _; rw [mm]; exact frame addr inside)
  have whole := decode_prefix_run entry (decode_exit_cert exit) live (decode_exit_ready entry exit pc loaded) run
  refine ⟨out, _, whole, ?_, ⟨ret, sp, regs, finalDf.trans (md.trans df), alive⟩,
    mem.trans mm, rax.trans status⟩
  rw [trace, msp]

def decodeStatusTrace (base sp : Val) (exit : DecodeExit) : List Event :=
  (decodeExitRows exit).map fun row => stackEvent sp (traceMark base row.offset row.width)

theorem decode_exit_public (exit : DecodeExit) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset) :
    decodeUpdateEvents s (decodeExitRows exit) = decodeStatusTrace base (s.regs.get .rsp) exit := by
  cases exit <;>
    simp only [decodeUpdateEvents, decodeStatusTrace, decodeExitRows, DecodeRow.update, DecodeRow.event,
      observation, stackEvent, traceMark, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.writeOperand, Cpu.undefBit,
      DecodePoint.x86Offset, pc, List.map_cons, List.map_nil, Regs.get_set_ne, BitVec.add_assoc,
      decode_binary_regs_access, decode_move_imm_access, decode_entry_jump_access, List.nil_append] <;> rfl

theorem decode_exit_code_inj {x y : DecodeExit} (same : x.status.code = y.status.code) : x = y := by
  cases x <;> cases y <;> first | rfl | contradiction

end Rlp.X86_64
