import RlpProofs.X86_64.DecodePrepare
import RlpProofs.X86_64.DecodeFlags

set_option maxRecDepth 32000
set_option maxHeartbeats 1400000

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

attribute [local irreducible] X86.step

def decodeHeader (s : Cpu) : Cpu := decodeUpdates s decodeHeaderRows

def decodeBodyStart (s : Cpu) : Cpu := decodeUpdates (decodeHeader s) decodeNonemptyRows

theorem decode_header_regs (s : Cpu) :
    (decodeHeader s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rdi + 8) + s.regs.get .rdi ∧
    (decodeHeader s).regs.get .rbx = s.mem.readSize .q (s.regs.get .rdi + 16) ∧
    (decodeHeader s).regs.get .rax = 2#64 ∧
    (decodeHeader s).regs.get .rsp = s.regs.get .rsp ∧
    (decodeHeader s).regs.get .rsi = s.regs.get .rsi ∧
    (decodeHeader s).mem = s.mem ∧ (decodeHeader s).flags.df = s.flags.df ∧
    (decodeHeader s).ms = s.ms := by
  simp [decodeHeader, decodeHeaderRows, decodeUpdates, DecodeRow.update, decode_branch_target, decode_jump_target,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Cpu.readMem, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
    Flags.addResult, Value.writeView, Value.trunc_q, Bool.false_eq_true, if_false, Option.some.injEq,
    BitVec.add_zero, Flags.logic, Flags.add, Flags.fromResult] <;> rfl

theorem decode_header_pc (s : Cpu) :
    (decodeHeader s).rip = s.rip +
      (if s.mem.readSize .q (s.regs.get .rdi + 16#64) = 0#64 then 0x262#64 else 0x19#64) := by
  simp [decodeHeader, decodeHeaderRows, decodeUpdates, DecodeRow.update, decode_branch_target, decode_jump_target,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Cpu.readMem, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
    Flags.addResult, Value.writeView, Value.trunc_q, decode_test_e, Value.isZero, BitVec.add_assoc,
    BitVec.add_zero, BitVec.and_self, decide_eq_true_eq]
  split <;> simp_all

set_option maxRecDepth 12000 in
theorem decode_header_ready
    {call : Call} {place : Placement} {authority : Authority} {before s : Cpu}
    (entry : Entry target .decode call place authority before)
    (pc : s.rip = place.code.base + 0xa) (loaded : ImageLoaded place.code.base s.mem)
    (off : permits authority ⟨.read, s.regs.get .rdi + 8, 8⟩ = true)
    (len : permits authority ⟨.read, s.regs.get .rdi + 16, 8⟩ = true) :
    decodePrefixReady place.code.base (permits authority) s decodeHeaderRows := by
  have grant (k n : Nat) (inside : k + n ≤ image.size) :
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 k, n⟩ = true :=
    decode_grants_fetch entry inside
  have f0 := grant 0xa 4 (by decide +kernel)
  have f1 := grant 0xe 3 (by decide +kernel)
  have f2 := grant 0x11 4 (by decide +kernel)
  have f3 := grant 0x15 5 (by decide +kernel)
  have f4 := grant 0x1a 3 (by decide +kernel)
  have f5 := grant 0x1d 6 (by decide +kernel)
  simp [decodeHeaderRows, decodePrefixReady, DecodeRow.update, DecodeRow.event, observation,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same, List.all_cons, pc, BitVec.add_assoc, loaded,
    f0, f1, f2, f3, f4, f5]
  exact ⟨off, len⟩

def decodeNonempty (s : Cpu) : Cpu := decodeUpdates s decodeNonemptyRows

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem decode_nonempty_regs (s : Cpu) :
    let out := decodeNonempty s
    let size := s.mem.readSize .q (s.regs.get .rsi)
    out.rip = s.rip + 0x27 ∧
    out.regs.get .r9 = s.regs.get .rsi + 24 ∧
    out.regs.get .r10 = (if size < 24 then 0 else size - 24) >>> (5 : Nat) ∧
    out.regs.get .r11 = 0 ∧ out.regs.get .rcx = 0 ∧
    out.regs.get .rbp = -1 ∧ out.regs.get .r12 = 1 ∧
    out.regs.get .rbx = s.regs.get .rbx ∧ out.regs.get .rdx = s.regs.get .rdx ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.mem = s.mem ∧
    out.flags.df = s.flags.df ∧ out.ms = s.ms := by
  simp [decodeNonempty, decodeNonemptyRows, decodeUpdates, DecodeRow.update,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip,
    Cpu.undefBit, Cpu.readMem, Ea.offset, Regs.get_set_ne, Regs.get_set_same,
    Flags.subResult, Value.writeView, decode_cmp_b, shiftedReg, Flags.shiftCount, BitVec.add_assoc,
    Value.uval, BitVec.lt_def, Flags.logic, Flags.fromResult]
  all_goals repeat' apply And.intro
  all_goals first | rfl | decide +kernel

theorem decode_native_capacity {size : Nat} (fits : size < 2 ^ 64) :
    (if BitVec.ofNat 64 size < (24 : Val) then 0 else BitVec.ofNat 64 size - 24) >>> (5 : Nat) =
      BitVec.ofNat 64 (Rlp.Reference.recordsThatFit size) := by
  have comparison : BitVec.ofNat 64 size < (24 : Val) ↔ size < 24 := by
    rw [BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rfl
  simp only [comparison]
  by_cases small : size < 24
  · simp [small, Rlp.Reference.recordsThatFit, Nat.sub_eq_zero_of_le (by omega : size ≤ 24)]
  · rw [if_neg small]
    apply BitVec.eq_of_toNat_eq
    have enough : (24 : Val) ≤ BitVec.ofNat 64 size := by
      rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
      exact Nat.le_of_not_gt small
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le enough, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
    change (size - 24) / 32 = (size - 24) / 32 % 2 ^ 64
    exact (Nat.mod_eq_of_lt (by omega : (size - 24) / 32 < 2 ^ 64)).symm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem decode_nonempty_ready
    {call : Call} {place : Placement} {authority : Authority} {before s : Cpu}
    (entry : Entry target .decode call place authority before)
    (pc : s.rip = place.code.base + 0x23) (loaded : ImageLoaded place.code.base s.mem)
    (size : permits authority ⟨.read, s.regs.get .rsi, 8⟩ = true) :
    decodePrefixReady place.code.base (permits authority) s decodeNonemptyRows := by
  have grant (k n : Nat) (inside : k + n ≤ image.size) :
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 k, n⟩ = true :=
    decode_grants_fetch entry inside
  have f0 := grant 0x23 4 (by decide +kernel)
  have f1 := grant 0x27 3 (by decide +kernel)
  have f2 := grant 0x2a 2 (by decide +kernel)
  have f3 := grant 0x2c 4 (by decide +kernel)
  have f4 := grant 0x30 4 (by decide +kernel)
  have f5 := grant 0x34 4 (by decide +kernel)
  have f6 := grant 0x38 3 (by decide +kernel)
  have f7 := grant 0x3b 2 (by decide +kernel)
  have f8 := grant 0x3d 7 (by decide +kernel)
  have f9 := grant 0x44 6 (by decide +kernel)
  simp [decodeNonemptyRows, decodePrefixReady, DecodeRow.update, DecodeRow.event, observation,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Cpu.readMem, Ea.addr, Ea.offset,
    Regs.get_set_ne, Regs.get_set_same, shiftedReg, Flags.shiftCount, List.all_cons, pc, BitVec.add_assoc,
    loaded, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, size]

end Rlp.X86_64
