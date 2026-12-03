import RlpProofs.X86_64.MeasureLoop

namespace Rlp.X86_64

open X86

private def byteAddress : Ea := { base := some .rsi, index := some .rax }
private def compareSingleByte : Form := .binary .cmp .b (.mem byteAddress) (.imm (BitVec.ofInt 64 (-128)))
private def longByteBranch : Form := .branch .ae 7

def measureSingleByteAddress (state : Cpu) : Val := state.regs.get .rsi + state.regs.get .rax

set_option maxRecDepth 10000 in
/-- For a one-byte leaf, the actual load and branch distinguish the public
single-byte classes below and above the RLP tag boundary. -/
theorem measure_single_byte_class {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {out : Cpu} {tail : List Event}
    (pc : state.rip = base + 0x2d1) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (branchTarget : canonical (base + 0x2de) = true)
    (cmpGrant : allowed ⟨.fetch, base + 0x2d1, 4⟩ = true)
    (branchGrant : allowed ⟨.fetch, base + 0x2d5, 2⟩ = true)
    (read : allowed ⟨.read, measureSingleByteAddress state, 1⟩ = true)
    (continues :
      let compared := X86.step ⟨compareSingleByte.operation, 4⟩ state
      let nextPC := if (state.mem.read (measureSingleByteAddress state)).toNat < 128 then
        base + 0x2d7 else base + 0x2de
      runUntilReturn base allowed sequential fuel 0 (tick + 2) {compared with rip := nextPC} =
        some (out, tail)) :
    ∃ leading : List Event, leading.length = 2 ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state = some (out, leading ++ tail) := by
  let compared := X86.step ⟨compareSingleByte.operation, 4⟩ state
  have address (next : Val) : byteAddress.addr state next = measureSingleByteAddress state := by
    simp [byteAddress, measureSingleByteAddress, Ea.addr, Ea.offset, Scale.toVal]
  have cmpSem : compared = { state with
      flags := Flags.sub .b (state.mem.readSize .b (measureSingleByteAddress state)) 128 state.flags
      rip := base + 0x2d5 } := by
    simp [compared, compareSingleByte, Form.operation, X86.step, Cpu.stopped, live,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, wellFormed2, Operand.isMem,
      byteAddress, Ea.addr, Ea.offset, Scale.toVal, measureSingleByteAddress,
      pc, BitVec.add_assoc] <;> rfl
  have cmpPC : compared.rip = base + 0x2d5 := by rw [cmpSem]
  have cmpImage : ImageLoaded base compared.mem := by rw [cmpSem]; exact image
  have cmpLive : compared.ms = none := by rw [cmpSem]; exact live
  have granted : (observation compareSingleByte 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, byteAddress.addr state (state.rip + 4), 1⟩ && true)) = true
    rw [pc, address, cmpGrant, read]
    rfl
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2d1 = some (compareSingleByte, 4) by decide +kernel)
    live granted cmpLive
  have safe : Cc.ae.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 7) = true := by
    intro _
    simpa [cmpPC, BitVec.add_assoc] using branchTarget
  have carry : compared.flags.cf = decide ((state.mem.read (measureSingleByteAddress state)).toNat < 128) := by
    rw [cmpSem]
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Mem.readSize, Mem.readN, Size.bytes, Size.mask]
    have byteBound := (state.mem.read (measureSingleByteAddress state)).isLt
    have wide : (state.mem.read (measureSingleByteAddress state)).toNat < 2 ^ 64 := by omega
    change ((state.mem.read (measureSingleByteAddress state)).toNat % (2 ^ 64) &&& (2 ^ 8 - 1) < 128 ↔
      (state.mem.read (measureSingleByteAddress state)).toNat < 128)
    rw [Nat.mod_eq_of_lt wide, Nat.and_two_pow_sub_one_of_lt_two_pow byteBound]
  let nextPC := if (state.mem.read (measureSingleByteAddress state)).toNat < 128 then
    base + 0x2d7 else base + 0x2de
  have sem : X86.step ⟨longByteBranch.operation, 2⟩ compared = {compared with rip := nextPC} := by
    change X86.step ⟨.jcc .ae 7, 2⟩ compared = _
    rw [step_jcc .ae 7 cmpLive safe]
    by_cases small : (state.mem.read (measureSingleByteAddress state)).toNat < 128 <;>
      simp [Cc.eval, carry, small, nextPC, cmpPC, BitVec.add_assoc]
  have second := stepLoaded_of_image cmpImage cmpPC
    (show imageDecode 0x2d5 = some (longByteBranch, 2) by decide +kernel)
    (allowed := allowed) cmpLive (by
      change (allowed ⟨.fetch, compared.rip, 2⟩ && true) = true
      simpa only [cmpPC, Bool.and_true] using branchGrant)
    (by rw [sem]; exact cmpLive)
  rw [sem] at second
  refine ⟨[observation compareSingleByte 4 state, observation longByteBranch 2 compared], rfl, ?_⟩
  exact runUntilReturn_prepend first (.inl (by decide))
    (runUntilReturn_prepend second (.inl (by decide)) continues)

end Rlp.X86_64
