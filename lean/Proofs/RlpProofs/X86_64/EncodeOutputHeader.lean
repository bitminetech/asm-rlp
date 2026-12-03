import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeCapacity
import RlpProofs.X86_64.EncodeSizePrologue

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

private def offsetField : Ea := { base := some .r13, disp := 8 }
private def countField : Ea := { base := some .r13, disp := 16 }

@[simp] private theorem headerOffsetAccess (state : Cpu) :
    (Form.move .q (.mem offsetField) (.imm 24)).accesses 8 state =
      [⟨.write, state.regs.get .r13+8,8⟩] := by
  change [Access.mk .write (offsetField.addr state (state.rip+8)) 8] = _
  simp [offsetField, Ea.addr, Ea.offset]

private theorem store_header_offset
    {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x3f0) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, state.rip, 8⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r13 + 8, 8⟩ = true) :
    stepLoaded base allowed state = some (.move .q (.mem offsetField) (.imm 24),
      observation (.move .q (.mem offsetField) (.imm 24)) 8 state,
      {state with mem := state.mem.writeSize .q (state.regs.get .r13 + 8) 24, rip := base + 0x3f8}) := by
  let form := Form.move .q (.mem offsetField) (.imm 24)
  have address : ∀ next, offsetField.addr state next = state.regs.get .r13 + 8 := by
    intro next
    simp [offsetField, Ea.addr, Ea.offset, Cpu.getReg]
  have sem : X86.step ⟨form.operation, 8⟩ state =
      {state with mem := state.mem.writeSize .q (state.regs.get .r13 + 8) 24, rip := base + 0x3f8} := by
    change X86.step ⟨.mov .q (.mem offsetField) (.imm 24), 8⟩ state = _
    simp [X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
      Cpu.writeMem, Cpu.setRip, offsetField, Ea.addr, Ea.offset, Cpu.getReg, pc, BitVec.add_assoc] <;> rfl
  have actual := stepLoaded_of_image image pc
    (show imageDecode 0x3f0 = some (form, 8) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 8⟩ &&
        (allowed ⟨.write, offsetField.addr state (state.rip + 8), 8⟩ && true)) = true
      rw [address, fetch, write]
      rfl)
    (by rw [sem]; exact live)
  rwa [sem] at actual

def encodeHeaderShape (base output : Val) : List Event :=
  [traceMark base 0x3f0 8 [⟨.write,output+8,8⟩], traceMark base 0x3f8 4 [⟨.write,output+16,8⟩]]

set_option maxRecDepth 12000 in
/-- The actual output header consists of two little-endian stores after
capacity and sizing succeeded. The capacity field is not modified. -/
theorem encode_output_header
    {code : Region} {state : Cpu} {allowed : Access → Bool} {fuel tick root : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x3f0) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (codeValid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (value : state.regs.get .r9 = BitVec.ofNat 64 root)
    (f0 : allowed ⟨.fetch, code.base + 0x3f0, 8⟩ = true)
    (f1 : allowed ⟨.fetch, code.base + 0x3f8, 4⟩ = true)
    (w0 : allowed ⟨.write, state.regs.get .r13 + 8, 8⟩ = true)
    (w1 : allowed ⟨.write, state.regs.get .r13 + 16, 8⟩ = true)
    (outside : ∀ delta ∈ [8, 16], ∀ lane < 8,
      ¬ code.Contains (state.regs.get .r13 + BitVec.ofNat 64 delta + BitVec.ofNat 64 lane))
    (continues : ∀ next, next.rip = code.base + 0x3fc → next.ms = none →
      next.mem = (state.mem.writeSize .q (state.regs.get .r13 + 8) 24).writeSize
        .q (state.regs.get .r13 + 16) (BitVec.ofNat 64 root) →
      next.regs = state.regs → next.flags = state.flags → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧
      head = (encodeHeaderShape code.base (state.regs.get .r13)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let firstState : Cpu :=
    {state with mem := state.mem.writeSize .q (state.regs.get .r13 + 8) 24, rip := code.base + 0x3f8}
  let secondState := linkedRegStore code.base 0x3fc .q .r9 (state.regs.get .r13 + 16) firstState
  have first := store_header_offset pc image live (pc.symm ▸ f0) w0
  have imageFirst : ImageLoaded code.base firstState.mem :=
    imagePreserved_word_store codeValid codeFits image (outside 8 (by simp))
  have second := linked_store_reg
    (show imageDecode 0x3f8 = some (.move .q (.mem countField) (.reg .r9), 4) by decide +kernel)
    (state := firstState) rfl imageFirst live rfl (by simp [countField, Ea.addr, Ea.offset, Cpu.getReg, firstState])
    f1 w1
  have patched : secondState.mem =
      (state.mem.writeSize .q (state.regs.get .r13 + 8) 24).writeSize
        .q (state.regs.get .r13 + 16) (BitVec.ofNat 64 root) := by
    simp [secondState, linkedRegStore, firstState, Cpu.getReg, value]
  have imageSecond : ImageLoaded code.base secondState.mem := by
    rw [patched]
    exact imagePreserved_word_store codeValid codeFits imageFirst (outside 16 (by simp))
  obtain ⟨out, tail, run, fields⟩ := continues secondState rfl live patched rfl rfl imageSecond
  exact ⟨out, [observation (.move .q (.mem offsetField) (.imm 24)) 8 state,
      observation (.move .q (.mem countField) (.reg .r9)) 4 firstState], tail, rfl,
    by
      simp only [encodeHeaderShape, traceMark, observation, headerOffsetAccess]
      simp [stackEvent, pc, firstState, countField, Ea.addr, Ea.offset, Size.bytes],
    runUntilReturn_prepend first (.inl (by decide))
      (runUntilReturn_prepend second (.inl (by decide)) run), fields⟩

end Rlp.X86_64
