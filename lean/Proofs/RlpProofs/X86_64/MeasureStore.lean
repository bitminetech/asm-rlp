import RlpProofs.X86_64.Layout
import X86.Theorems

namespace Rlp.X86_64

open X86

private def slotAddress : Ea := { base := some .rdx, index := some .r9, scale := .s8 }
private def storeSlot : Form := .move .q (.mem slotAddress) (.reg .rdi)
private def backEdge : Form := .jump (BitVec.ofInt 64 (-167))

def measureSlot (state : Cpu) : Val := state.regs.get .rdx + state.regs.get .r9 * 8

set_option maxRecDepth 8000 in
/-- A measure iteration stores its computed length into the indexed scratch
slot. The only writes reported by the actual fetched instruction are the
eight bytes of that word. -/
theorem measure_store_slot {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x345) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (fetch : allowed ⟨.fetch, base + 0x345, 4⟩ = true)
    (writeGrant : allowed ⟨.write, measureSlot state, 8⟩ = true) :
    stepLoaded base allowed state =
      some (storeSlot, ⟨state.rip, state.regs.get .rsp, 4,
        [⟨.fetch, state.rip, 4⟩, ⟨.write, measureSlot state, 8⟩], []⟩,
        { state with
          rip := base + 0x349
          mem := state.mem.writeSize .q (measureSlot state) (state.regs.get .rdi) }) := by
  have address (next : Val) : slotAddress.addr state next = measureSlot state := by
    simp [slotAddress, Ea.addr, Ea.offset, Scale.toVal, measureSlot]
  have sem : X86.step ⟨storeSlot.operation, 4⟩ state =
      { state with
        rip := base + 0x349
        mem := state.mem.writeSize .q (measureSlot state) (state.regs.get .rdi) } := by
    change X86.step ⟨.mov .q (.mem slotAddress) (.reg .rdi), 4⟩ state = _
    rw [step_mov_mem_reg .q slotAddress .rdi live rfl, address, pc]
    simp [BitVec.add_assoc, Cpu.getReg]
  have grant : (observation storeSlot 4 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 4⟩ &&
      (allowed ⟨.write, slotAddress.addr state (state.rip + 4), 8⟩ && true)) = true
    rw [pc, address, fetch, writeGrant]
    rfl
  have actual := stepLoaded_of_image image pc
    (show imageDecode 0x345 = some (storeSlot, 4) by decide +kernel)
    live grant (by rw [sem]; exact live)
  rw [actual, sem]
  have event : observation storeSlot 4 state =
      ⟨state.rip, state.regs.get .rsp, 4,
        [⟨.fetch, state.rip, 4⟩, ⟨.write, measureSlot state, 8⟩], []⟩ := by
    change Event.mk _ _ _ [_, ⟨.write, slotAddress.addr state (state.rip + 4), 8⟩] [] = _
    rw [address]
  rw [event]

/-- A scratch word store outside the immutable code region preserves every
instruction's loaded bytes. -/
theorem measure_store_preserves_image {code : Crypto.Baseline.Region} {state : Cpu}
    (valid : code.Valid) (imageFits : image.size ≤ code.bytes)
    (loaded : ImageLoaded code.base state.mem)
    (separate : ∀ offset < 8, ¬ code.Contains (measureSlot state + BitVec.ofNat 64 offset)) :
    ImageLoaded code.base (state.mem.writeSize .q (measureSlot state) (state.regs.get .rdi)) := by
  intro site member
  rw [← loaded site member]
  obtain ⟨routine, _, belongs⟩ := List.mem_flatMap.mp member
  have inside := (site_checked belongs).1
  unfold Site.next at inside
  apply Array.ext
  · simp [readBytes]
  · intro index left right
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply writeN_frame
    intro offset within addressEq
    apply separate offset within
    rw [addressEq, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply code_address valid
    have lane : index < site.length := by simpa [readBytes] using left
    omega

set_option maxRecDepth 8000 in
/-- The reverse loop's back edge changes just RIP, returning to the count
test at the start of the next iteration. -/
theorem measure_back_edge {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x349) (image : ImageLoaded base state.mem)
    (live : state.ms = none) (target : canonical (base + 0x2a7) = true)
    (fetch : allowed ⟨.fetch, base + 0x349, 5⟩ = true) :
    stepLoaded base allowed state =
      some (backEdge, observation backEdge 5 state, { state with rip := base + 0x2a7 }) := by
  have offset : state.rip + BitVec.ofNat 64 5 + BitVec.ofInt 64 (-167) = base + 0x2a7 := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have safe : canonical (state.rip + BitVec.ofNat 64 5 + BitVec.ofInt 64 (-167)) = true :=
    by rwa [offset]
  have sem : X86.step ⟨backEdge.operation, 5⟩ state = { state with rip := base + 0x2a7 } := by
    change X86.step ⟨.jmp (.rel (BitVec.ofInt 64 (-167))), 5⟩ state = _
    rw [step_jmp_rel _ live safe, offset]
  have grant : (observation backEdge 5 state).accesses.all allowed = true := by
    change (allowed ⟨.fetch, state.rip, 5⟩ && true) = true
    rw [pc, fetch]
    rfl
  have actual := stepLoaded_of_image image pc (show imageDecode 0x349 = some (backEdge, 5) by decide +kernel)
    live grant (by rw [sem]; exact live)
  rw [actual, sem]

end Rlp.X86_64
