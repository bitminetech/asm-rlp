import RlpProofs.X86_64.EncodeSizePrologue

namespace Rlp.X86_64

open X86 Crypto.Baseline

def linkedWordLoad (base : Val) (next : Nat) (reg : GPR) (address : Val) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg (state.mem.readSize .q address)
    rip := base + BitVec.ofNat 64 next}

def linkedRegStore (base : Val) (next : Nat) (size : Size) (reg : GPR)
    (address : Val) (state : Cpu) : Cpu :=
  {state with
    mem := state.mem.writeSize size address (state.getReg size reg)
    rip := base + BitVec.ofNat 64 next}

def linkedByteLoad (base : Val) (next : Nat) (reg : GPR) (address : Val) (state : Cpu) : Cpu :=
  {state with
    regs := state.regs.set reg ((state.mem.read address).zeroExtend 64)
    rip := base + BitVec.ofNat 64 next}

private theorem mem_reg_accesses (state : Cpu) (width : Nat) (size : Size) (ea : Ea) (reg : GPR) :
    (Form.move size (.mem ea) (.reg reg)).accesses width state =
      [⟨.write, ea.addr state (state.rip + BitVec.ofNat 64 width), size.bytes⟩] := rfl

private theorem byte_load_accesses (state : Cpu) (width : Nat) (ea : Ea) (reg : GPR) :
    (Form.zeroByte .d reg (.mem ea)).accesses width state =
      [⟨.read, ea.addr state (state.rip + BitVec.ofNat 64 width), 1⟩] := rfl

theorem linked_load_word
    {base addr : Val} {state : Cpu} {allowed : Access → Bool}
    {offset width : Nat} {ea : Ea} {reg : GPR}
    (found : imageDecode offset = some (.move .q (.reg reg) (.mem ea), width))
    (pc : state.rip = base + BitVec.ofNat 64 offset) (image : ImageLoaded base state.mem)
    (alive : state.ms = none) (unlocked : ea.lock = false)
    (address : ea.addr state (state.rip + BitVec.ofNat 64 width) = addr)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (read : allowed ⟨.read, addr, 8⟩ = true) :
    stepLoaded base allowed state = some (.move .q (.reg reg) (.mem ea),
      observation (.move .q (.reg reg) (.mem ea)) width state,
      linkedWordLoad base (offset + width) reg addr state) := by
  have semantic : X86.step ⟨.mov .q (.reg reg) (.mem ea), width⟩ state =
      linkedWordLoad base (offset + width) reg addr state := by
    rw [step_mov_reg_mem .q reg ea alive unlocked, address]
    simp [linkedWordLoad, pc, BitVec.add_assoc, BitVec.ofNat_add] <;> rfl
  have native := stepLoaded_of_image image pc found alive (allowed := allowed)
    (by
      unfold observation
      rw [measure_move_load, address]
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.read, addr, 8⟩ && true)) = true
      simp [fetch, read])
    (by change (X86.step ⟨.mov .q (.reg reg) (.mem ea), width⟩ state).ms = none; rw [semantic]; exact alive)
  change stepLoaded base allowed state = some (_, _, X86.step ⟨.mov .q (.reg reg) (.mem ea), width⟩ state) at native
  rwa [semantic] at native

theorem linked_store_reg
    {base addr : Val} {state : Cpu} {allowed : Access → Bool}
    {offset width : Nat} {ea : Ea} {reg : GPR} {size : Size}
    (found : imageDecode offset = some (.move size (.mem ea) (.reg reg), width))
    (pc : state.rip = base + BitVec.ofNat 64 offset) (image : ImageLoaded base state.mem)
    (alive : state.ms = none) (unlocked : ea.lock = false)
    (address : ea.addr state (state.rip + BitVec.ofNat 64 width) = addr)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (write : allowed ⟨.write, addr, size.bytes⟩ = true) :
    stepLoaded base allowed state = some (.move size (.mem ea) (.reg reg),
      observation (.move size (.mem ea) (.reg reg)) width state,
      linkedRegStore base (offset + width) size reg addr state) := by
  have semantic : X86.step ⟨.mov size (.mem ea) (.reg reg), width⟩ state =
      linkedRegStore base (offset + width) size reg addr state := by
    rw [step_mov_mem_reg size ea reg alive unlocked, address]
    simp [linkedRegStore, pc, BitVec.add_assoc, BitVec.ofNat_add] <;> rfl
  have native := stepLoaded_of_image image pc found alive (allowed := allowed)
    (by
      unfold observation
      rw [mem_reg_accesses, address]
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.write, addr, size.bytes⟩ && true)) = true
      simp [fetch, write])
    (by change (X86.step ⟨.mov size (.mem ea) (.reg reg), width⟩ state).ms = none; rw [semantic]; exact alive)
  change stepLoaded base allowed state = some (_, _, X86.step ⟨.mov size (.mem ea) (.reg reg), width⟩ state) at native
  rwa [semantic] at native

private theorem byte_value_exact (b : BitVec 8) :
    (b.zeroExtend 64) &&& Size.b.mask &&& Size.d.mask = b.zeroExtend 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bounded
  by_cases isByte : i < 8
  · have isDword : i < 32 := by omega
    simp [BitVec.getLsbD_and, Size.mask_getLsbD, Size.bits, isByte, isDword]
  · have zero : (b.zeroExtend 64).getLsbD i = false := by
      simp [BitVec.getLsbD_setWidth, bounded, BitVec.getLsbD_of_ge b i (Nat.le_of_not_gt isByte)]
    simp [BitVec.getLsbD_and, zero]

theorem linked_load_byte
    {base addr : Val} {state : Cpu} {allowed : Access → Bool}
    {offset width : Nat} {ea : Ea} {reg : GPR}
    (found : imageDecode offset = some (.zeroByte .d reg (.mem ea), width))
    (pc : state.rip = base + BitVec.ofNat 64 offset) (image : ImageLoaded base state.mem)
    (alive : state.ms = none) (unlocked : ea.lock = false)
    (address : ea.addr state (state.rip + BitVec.ofNat 64 width) = addr)
    (fetch : allowed ⟨.fetch, state.rip, width⟩ = true)
    (read : allowed ⟨.read, addr, 1⟩ = true) :
    stepLoaded base allowed state = some (.zeroByte .d reg (.mem ea),
      observation (.zeroByte .d reg (.mem ea)) width state,
      linkedByteLoad base (offset + width) reg addr state) := by
  have semantic : X86.step ⟨.movx .zero .d .b reg (.mem ea), width⟩ state =
      linkedByteLoad base (offset + width) reg addr state := by
    rw [step_movx_memsrc .zero .d .b reg ea alive unlocked, address]
    simp [linkedByteLoad, pc, BitVec.add_assoc, BitVec.ofNat_add, Cpu.readMem,
      Mem.readSize, Mem.readN, Value.writeView, Value.zext, Value.trunc, byte_value_exact]
  have native := stepLoaded_of_image image pc found alive (allowed := allowed)
    (by
      unfold observation
      rw [byte_load_accesses, address]
      change (allowed ⟨.fetch, state.rip, width⟩ && (allowed ⟨.read, addr, 1⟩ && true)) = true
      simp [fetch, read])
    (by change (X86.step ⟨.movx .zero .d .b reg (.mem ea), width⟩ state).ms = none; rw [semantic]; exact alive)
  change stepLoaded base allowed state = some (_, _, X86.step ⟨.movx .zero .d .b reg (.mem ea), width⟩ state) at native
  rwa [semantic] at native

end Rlp.X86_64
