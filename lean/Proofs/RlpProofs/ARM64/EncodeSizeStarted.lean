import RlpProofs.ARM64.EncodeSizePrologue
import RlpProofs.ARM64.EncodeSizeFrame

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

private theorem installed_stack (s : Arm64.State) :
    (s.writeReg64 .x29 s.sp).advancePC.sp = s.sp := rfl

private theorem installed_memory (s : Arm64.State) :
    (s.writeReg64 .x29 s.sp).advancePC.mem = s.mem := rfl

theorem encode_size_linked_memory (s : Arm64.State) (base : Addr) :
    (encodeSizeLinkedState base s).mem =
      encodeSizeFrameWords s.mem (s.sp + (-32#64))
        (s.readReg64 .x29) (s.readReg64 .x30) (s.readReg64 .x19) (s.readReg64 .x20) := by
  obtain ⟨_, _, _, mem, _⟩ := encode_size_entered_state_facts base (framePushed s)
  unfold encodeSizeLinkedState
  rw [mem]
  unfold saveArgumentMemory encodeSizeFrameWords
  rw [installed_stack, installed_memory]
  rw [show ((framePushed s).writeReg64 .x29 (framePushed s).sp).advancePC.readReg64 .x19 =
      (framePushed s).readReg64 .x19 from install_read (framePushed s) 19 (by decide),
      show ((framePushed s).writeReg64 .x29 (framePushed s).sp).advancePC.readReg64 .x20 =
      (framePushed s).readReg64 .x20 from install_read (framePushed s) 20 (by decide)]
  rw [framePushed_sp, framePushed_mem, framePushMemory_words]
  simp only [Arm64.Reg.x19, Arm64.Reg.x20, framePushed_gpr,
    show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Arm64.Memory.writeSized]

/-- The real ARM64 prologue establishes a complete nested measurement entry
and places the caller's four saved registers in the declared stack frame. -/
theorem encode_size_linked_call_of_entry
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {auth : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) p auth state) :
    let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
    let after := encodeSizeLinkedState p.code.base state
    ∃ trace, ProtectedPrefix (p.footprint call) p.code.base p.returnAddress state trace after ∧
      trace.length = 6 ∧
      MeasureCallEntry (p.footprint call) p.code.base (p.code.base + 0x368)
        items data scratch itemsOffset dataOffset records bytes after ∧
      after.readReg64 .x19 = scratch.base ∧ after.readReg64 .x20 = output.base ∧
      after.sp = p.stack.base ∧ trace = encodeSizeEntryEvents p.code.base state.sp p.stack.base := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let after := encodeSizeLinkedState p.code.base state
  have native : NativeEntry call p auth state := entry.2.2.2.2
  obtain ⟨trace, path, length, mapped, canonical⟩ := encode_size_prologue_of_entry entry
  have size : p.stack.bytes = 32 := entry.2.2.2.1
  have stack : state.sp + (-32#64) = p.stack.base := by
    rw [native.stackTop, size, BitVec.add_assoc]
    simpa only [show BitVec.ofNat 64 32 + (-32#64) = 0#64 from rfl, BitVec.add_zero]
  have stackValid := entry.2.2.1.2.1
  have sep := entry.2.2.1.2.2.2.2.2.1
  have apartInput (r : Region) (member : r ∈ [items, data]) : p.stack.Disjoint r :=
    sep.2 p.stack (by simp) r (List.mem_cons_of_mem _ member)
  have apartScratch : p.stack.Disjoint scratch := by
    have pairwise : (p.stack :: scratch :: [output]).Pairwise Region.Disjoint := sep.1
    exact (List.pairwise_cons.mp pairwise).1 scratch (by simp)
  have outsideStack (a : Addr) (outside : ¬p.stack.Contains a) :
      state.mem.read8 a = after.mem.read8 a := by
    rw [encode_size_linked_memory]
    symm
    apply encode_size_frame_outside
    intro lane fits same
    apply outside
    rw [same, stack]
    exact caller_region_contains_offset p.stack stackValid lane (by omega)
  have agree (r : Region) (apart : p.stack.Disjoint r) :
      RegionAgrees r (machineMemory state) (machineMemory after) := by
    intro a contains
    exact outsideStack a fun inside => apart a ⟨inside, contains⟩
  obtain ⟨pc, live, sp, _, _, arg0, arg1, arg2, keep19, keep20, link⟩ :=
    encode_size_entered_state_facts p.code.base (framePushed state)
  have a0 : after.readReg64 .x0 = state.readReg64 .x0 := arg0.trans (framePushed_gpr state 0)
  have a1 : after.readReg64 .x1 = state.readReg64 .x1 := arg1.trans (framePushed_gpr state 1)
  have a2 : after.readReg64 .x2 = state.readReg64 .x2 := arg2.trans (framePushed_gpr state 2)
  have granted := encode_size_measure_entry entry pc mapped (live.trans (framePushed_running native.status))
    link a0 a1 a2 (agree items (apartInput items (by simp))) (agree data (apartInput data (by simp)))
    (agree scratch apartScratch) (fun a read => by
      change after.mem.canRead a 1 = true
      rw [encode_size_linked_memory]
      exact encode_size_frame_readable _ _ _ _ _ _ _ _ read)
    (fun a write => by
      change after.mem.canWrite a 1 = true
      rw [encode_size_linked_memory, encode_size_frame_writable]
      exact write)
  have scratchPtr : after.readReg64 .x19 = scratch.base :=
    keep19.trans ((framePushed_gpr state 2).trans (native.arguments ⟨2, by change 2 < 4; decide⟩))
  have outputPtr : after.readReg64 .x20 = output.base :=
    keep20.trans ((framePushed_gpr state 3).trans (native.arguments ⟨3, by change 3 < 4; decide⟩))
  exact ⟨trace, path, length, granted, scratchPtr, outputPtr, sp.trans ((framePushed_sp state).trans stack), canonical⟩

end Rlp.ARM64
