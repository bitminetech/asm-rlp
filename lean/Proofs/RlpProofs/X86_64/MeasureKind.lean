import RlpProofs.X86_64.MeasureLength
import RlpProofs.X86_64.TraceMemory
import RlpProofs.X86_64.MeasureTraceShape

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def recordKindEa : Ea := { base := some .r10 }
private def recordKindComparison : Form := .binary .cmp .q (.mem recordKindEa) (.imm 1)
private def listArm : Form := .branch .ne 0x3e

set_option maxRecDepth 10000 in
/-- The native loop reads the kind from the actual record address, then
dispatches to the byte-string or list accumulator. -/
theorem measure_kind_dispatch (kind : Kind) {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = base + 0x2bd) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (canonicalList : canonical (base + 0x301) = true)
    (f0 : allowed ⟨.fetch, base + 0x2bd, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x2c1, 2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r10, 8⟩ = true)
    (word : WordAt state.mem.read (state.regs.get .r10) 0 (if kind = .bytes then 1 else 2))
    (continues : ∀ next : Cpu,
      next.rip = (if kind = .bytes then base + 0x2c3 else base + 0x301) →
      next.mem = state.mem → next.ms = none → next.regs = state.regs →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧
      traceReads leading = (Access.mk .read (state.regs.get .r10) 8).addresses ∧
      traceShape leading = measureKindShape base (state.regs.get .r10) ∧
      runUntilReturn base allowed sequential (fuel + 2) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let kindWord : Val := BitVec.ofNat 64 (if kind = .bytes then 1 else 2)
  let compared : Cpu := { state with
    flags := Flags.sub .q kindWord 1 state.flags
    rip := base + 0x2c1 }
  have kindAddress (next : Val) : recordKindEa.addr state next = state.regs.get .r10 := by
    simp [recordKindEa, Ea.addr, Ea.offset]
  have kindRead : state.mem.readSize .q (state.regs.get .r10) = kindWord := by
    simpa only [BitVec.add_zero] using read_word_at word
  have cmpSem : X86.step ⟨recordKindComparison.operation, 4⟩ state = compared := by
    simp [recordKindComparison, Form.operation, X86.step, Cpu.stopped, live, Cpu.readOperand,
      Cpu.readMem, Cpu.setFlags, Cpu.setRip, compared, wellFormed2, Operand.isMem,
      recordKindEa, Ea.addr, Ea.offset, pc, BitVec.add_assoc, kindRead]
  have compareGrant : (observation recordKindComparison 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.read, recordKindEa.addr state (state.rip + 4), 8⟩ && true)) = true
    rw [pc, kindAddress, f0, read]
    rfl
  have first := stepLoaded_of_image image pc
    (show imageDecode 0x2bd = some (recordKindComparison, 4) by decide +kernel) live
    compareGrant (by rw [cmpSem]; exact live)
  have condition : Cc.ne.eval compared.flags = decide (kind ≠ .bytes) := by
    cases kind <;> simp [compared, kindWord, Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero]
  let nextPC := if kind = .bytes then base + 0x2c3 else base + 0x301
  have safe : Cc.ne.eval compared.flags = true →
      canonical (compared.rip + BitVec.ofNat 64 2 + 0x3e) = true := by
    intro _
    simpa [compared, BitVec.add_assoc] using canonicalList
  have branchSem : X86.step ⟨listArm.operation, 2⟩ compared = {compared with rip := nextPC} := by
    change X86.step ⟨.jcc .ne 0x3e, 2⟩ compared = _
    rw [step_jcc .ne 0x3e (by exact live) safe, condition]
    cases kind <;> simp [compared, nextPC, BitVec.add_assoc]
  have second := stepLoaded_of_image (state := compared) image rfl
    (show imageDecode 0x2c1 = some (listArm, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x2c1, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [branchSem]; exact live)
  rw [cmpSem] at first
  rw [branchSem] at second
  obtain ⟨out, tail, following, result⟩ := continues { compared with rip := nextPC } rfl rfl live rfl
  refine ⟨out, [observation recordKindComparison 4 state, observation listArm 2 compared], tail, rfl, ?_, ?_, ?_, result⟩
  · change (Access.mk .read (recordKindEa.addr state _) 8).addresses = _
    rw [kindAddress]
  · change ([⟨state.rip, 0, 4, [⟨.fetch, state.rip, 4⟩, ⟨.read, recordKindEa.addr state _, 8⟩], []⟩,
        ⟨compared.rip, 0, 2, [⟨.fetch, compared.rip, 2⟩], []⟩] : List Event) = _
    rw [kindAddress, pc]
    rfl
  · exact runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) following)

end Rlp.X86_64
