import RlpProofs.X86_64.EncodeCopyTrace
import RlpProofs.X86_64.EncodeScalarSteps

namespace Rlp.X86_64

open X86 Crypto.Baseline

theorem imagePreserved_byte_store {code : Region} {mem : Mem} {address : Val} {value : BitVec 8}
    (valid : code.Valid) (size : image.size ≤ code.bytes) (loaded : ImageLoaded code.base mem)
    (away : ¬ code.Contains address) :
    ImageLoaded code.base (mem.write address value) := by
  intro site member
  rw [← loaded site member]
  obtain ⟨routine, _, belongs⟩ := List.mem_flatMap.mp member
  have bounds := (site_checked belongs).1
  unfold Site.next at bounds
  apply Array.ext
  · simp [readBytes]
  · intro i h other
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply Mem.read_write_ne
    intro alias
    apply away
    rw [← alias, BitVec.add_assoc, ← BitVec.ofNat_add]
    have lane : i < site.length := by simpa [readBytes] using h
    exact code_address valid (by omega)

def encodedByteAddress : Ea := { base := some .r14 }

theorem encoder_byte_store
    {code : Region} {state : Cpu} {allowed : Access → Bool} {off : Nat}
    (decoded : imageDecode off = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3))
    (pc : state.rip = code.base + BitVec.ofNat 64 off) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (codeValid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (fetch : allowed ⟨.fetch, state.rip, 3⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14)) :
    let next : Cpu := {state with
      mem := state.mem.write (state.regs.get .r14) ((state.regs.get .rax).setWidth 8)
      rip := code.base + BitVec.ofNat 64 (off + 3)}
    stepLoaded code.base allowed state = some (.move .b (.mem encodedByteAddress) (.reg .rax),
      observation (.move .b (.mem encodedByteAddress) (.reg .rax)) 3 state, next) ∧
      ImageLoaded code.base next.mem := by
  let next := linkedRegStore code.base (off + 3) .b .rax (state.regs.get .r14) state
  have actual := linked_store_reg decoded pc image live rfl
    (show encodedByteAddress.addr state _ = state.regs.get .r14 by simp [encodedByteAddress, Ea.addr, Ea.offset])
    fetch write
  have byte : next.mem = state.mem.write (state.regs.get .r14) ((state.regs.get .rax).setWidth 8) := by
    simp [next, linkedRegStore, Cpu.getReg, Mem.writeSize, Mem.writeN, Value.trunc,
      show Size.b.mask.setWidth 8 = BitVec.allOnes 8 by decide +kernel]
    rw [show (255#8 : BitVec 8) = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]
  have replace : next = {state with
      mem := state.mem.write (state.regs.get .r14) ((state.regs.get .rax).setWidth 8)
      rip := code.base + BitVec.ofNat 64 (off + 3)} := by
    change {state with mem := next.mem, rip := _} = _
    rw [byte]
  refine ⟨?_, imagePreserved_byte_store codeValid codeFits image outside⟩
  change stepLoaded code.base allowed state = some (_, _, _) at actual
  rw [← replace]
  exact actual

def byteEmitShape (base dest : Val) (off : Nat) : List Event :=
  [traceMark base off 3 [⟨.write,dest,1⟩], traceMark base (off+3) 3]

set_option maxRecDepth 12000 in
/-- One native prefix-byte store and increment of the encoder output pointer,
shared by the singleton, short-prefix and long-prefix writers. -/
theorem encoder_emit_byte
    {code : Region} {state : Cpu} {allowed : Access → Bool} {storeOff : Nat}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (decodedStore : imageDecode storeOff = some (.move .b (.mem encodedByteAddress) (.reg .rax), 3))
    (decodedCount : imageDecode (storeOff + 3) = some (.count true .q (.reg .r14), 3))
    (pc : state.rip = code.base + BitVec.ofNat 64 storeOff) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (codeValid : code.Valid) (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (fetchStore : allowed ⟨.fetch, state.rip, 3⟩ = true)
    (fetchCount : allowed ⟨.fetch, code.base + BitVec.ofNat 64 (storeOff + 3), 3⟩ = true)
    (write : allowed ⟨.write, state.regs.get .r14, 1⟩ = true)
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next, next.rip = code.base + BitVec.ofNat 64 (storeOff + 6) →
      next.ms = none → ImageLoaded code.base next.mem →
      next.regs.get .r14 = state.regs.get .r14 + 1 →
      (∀ r, r ≠ .r14 → next.regs.get r = state.regs.get r) →
      next.mem = state.mem.write (state.regs.get .r14) ((state.regs.get .rax).setWidth 8) →
      next.flags.df = state.flags.df →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 2 ∧
      head = (byteEmitShape code.base (state.regs.get .r14) storeOff).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base allowed sequential (fuel + 2) 0 tick state = some (out, head ++ tail) ∧ post out tail := by
  let stored : Cpu := {state with
    mem := state.mem.write (state.regs.get .r14) ((state.regs.get .rax).setWidth 8)
    rip := code.base + BitVec.ofNat 64 (storeOff + 3)}
  let next := countState code.base (storeOff + 6) true .r14 stored
  obtain ⟨a, keptCode⟩ := encoder_byte_store decodedStore pc live image codeValid codeFits fetchStore write outside
  have b := linked_count decodedCount (state := stored) rfl keptCode live fetchCount
  have cursor : next.regs.get .r14 = state.regs.get .r14 + 1 := by
    simp [next, countState, stored, Regs.get_set_same]
  have kept : ∀ r, r ≠ .r14 → next.regs.get r = state.regs.get r := by
    intro r apart
    simp [next, countState, stored, Regs.get_set_ne, apart.symm]
  obtain ⟨out, tail, run, fields⟩ := continues next rfl live keptCode cursor kept rfl rfl
  exact ⟨out, [observation (.move .b (.mem encodedByteAddress) (.reg .rax)) 3 state,
      observation (.count true .q (.reg .r14)) 3 stored], tail, rfl,
    by simp [byteEmitShape, traceMark, stackEvent, observation, pc, stored, encodedByteAddress,
      Ea.addr, Ea.offset, Cpu.getReg, Size.bytes],
    runUntilReturn_prepend a (.inl (by decide))
      (runUntilReturn_prepend b (.inl (by decide)) run), fields⟩

end Rlp.X86_64
