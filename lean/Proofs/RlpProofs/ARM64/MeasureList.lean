import RlpProofs.ARM64.MeasureEntry
import RlpProofs.ARM64.MeasureSum
import RlpProofs.ARM64.MeasurePrefix

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
/-- The list case reads its subtree count, starts at its first child, and sets
the initial child sum to zero. The list's offset and length fields are unused. -/
theorem measure_list_setup {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset index count : Nat}
    (pc : state.pc = base + 0x2d0) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (scratchBase : state.readReg64 .x6 = scratch + 8)
    (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (record : state.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index))
    (countWord : WordAt (machineMemory state) items (itemsOffset + 32 * index + 24) count)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 24)) 8 = true) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      ChildRegisters base items scratch itemsOffset (index + 1) (index + count) 0 after ∧
      KeepsRegs measureRegs state after := by
  let one := readWordResult state 11 8 24
  let two := addWordResult one 11 11 7
  let three := (two.writeReg64 .x12 (BitVec.ofNat 64 (index + 1))).advancePC
  let after := (three.writeReg64 .x13 0).advancePC
  have address : state.readReg64 .x8 + 24#64 = items + BitVec.ofNat 64 (itemsOffset + 32 * index + 24) := by
    rw [record, BitVec.add_assoc]
    change items + (BitVec.ofNat 64 (itemsOffset + 32 * index) + BitVec.ofNat 64 24) = _
    rw [← BitVec.ofNat_add]
  have first : Arm64.Step (program base) state one :=
    readWord_step (offset := 0x2d0) (by decide) (by decide +kernel) pc loaded running
      (show state.mem.canRead (state.readReg64 .x8 + 24#64) 8 = true by rw [address]; exact readable)
  have onePC : one.pc = base + 0x2d4 := by simp [one, readWordResult, pc, BitVec.add_assoc]
  have second : Arm64.Step (program base) one two :=
    addWord_step (offset := 0x2d4) (by decide) (by decide +kernel) onePC loaded running
  have twoPC : two.pc = base + 0x2d8 := by simp [two, addWordResult, onePC, BitVec.add_assoc]
  have twoIndex : two.readReg64 .x7 = BitVec.ofNat 64 index := by
    simpa (config := {decide := true}) [two, one, addWordResult, readWordResult, Arm64.Reg.x7] using position
  have third : Arm64.Step (program base) two three := by
    have instruction : imageInstruction 0x2d8 = some (.addSubImm .W64 .ADD .x12 .x7 1 false) := by
      decide +kernel
    have actual := step_loaded (offset := 0x2d8) (by decide) instruction twoPC loaded running
    simpa [three, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result, twoIndex, BitVec.ofNat_add] using actual
  have threePC : three.pc = base + 0x2dc := by simp [three, twoPC, BitVec.add_assoc]
  have fourth : Arm64.Step (program base) three after := by
    have instruction : imageInstruction 0x2dc = some (.moveWide .W64 .MOVZ .x13 0 0) := by
      decide +kernel
    have actual := step_loaded (offset := 0x2dc) (by decide) instruction threePC loaded running
    simpa [after, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execMoveWide,
      Arm64.State.writeReg] using actual
  have readCount : state.mem.read64 (state.readReg64 .x8 + 24#64) = BitVec.ofNat 64 count := by
    rw [address]
    exact read_word_at countWord
  refine ⟨after, .step first (.step second (.step third (.step fourth (.refl _)))), rfl, rfl,
    ⟨?_, loaded, running, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [after, threePC, BitVec.add_assoc]
  · simpa (config := {decide := true}) [after, three, two, one, addWordResult, readWordResult,
      Arm64.Reg.x3, Arm64.Reg.x12, Arm64.Reg.x13] using table
  · simpa (config := {decide := true}) [after, three, two, one, addWordResult, readWordResult,
      Arm64.Reg.x6, Arm64.Reg.x12, Arm64.Reg.x13] using scratchBase
  · simp (config := {decide := true}) [after, three, two, one, addWordResult, readWordResult,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13]
    change state.mem.read64 (state.readReg64 .x8 + 24#64) + state.readReg64 .x7 = _
    rw [readCount, position, ← BitVec.ofNat_add, Nat.add_comm count index]
  · simp (config := {decide := true}) [after, three, Arm64.Reg.x12, Arm64.Reg.x13]
  · simp (config := {decide := true}) [after, Arm64.Reg.x13]

  · intro r kept
    simp [measureRegs] at kept
    rcases kept with rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) [after, three, two, one, addWordResult, readWordResult,
        Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13]

/-- Enter and complete the recorded child loop for one well-formed list whose
encoded subtree length fits. The payload sum agrees with the reference. -/
theorem measure_list_payload {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset index : Nat} {records : Array Record} {data : ByteArray}
    (wf : WellFormed records data) (inside : index < records.size) (kind : (recordAt records index).kind = .list)
    (pc : state.pc = base + 0x2d0) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (scratchBase : state.readReg64 .x6 = scratch + 8)
    (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (record : state.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index))
    (countWord : WordAt (machineMemory state) items (itemsOffset + 32 * index + 24) (recordAt records index).items)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 24)) 8 = true)
    (children : ChildInputs items scratch itemsOffset (index + 1) (index + (recordAt records index).items)
      records data state)
    (stopFits : index + (recordAt records index).items < 2 ^ 64)
    (payloadFits : childSum records data (index + 1) (index + (recordAt records index).items) <
      wordLimit) :
    let payload := childSum records data (index + 1) (index + (recordAt records index).items)
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧ after.sp = state.sp ∧
      after.status = .Running ∧ after.pc = base + 0x304 ∧ after.readReg64 .x13 = BitVec.ofNat 64 payload ∧
      KeepsRegs measureRegs state after := by
  have partition := (wf.record index inside).2.2
  rw [kind] at partition
  obtain ⟨prepared, moves, memory, stack, ready, kept⟩ := measure_list_setup pc loaded running table scratchBase
    position record countWord readable
  have preparedReads : ChildInputs items scratch itemsOffset (index + 1) (index + (recordAt records index).items)
      records data prepared := by
    intro i lower upper
    simpa [machineMemory, memory] using children i lower upper
  have fits : 0 + childSum records data (index + 1) (index + (recordAt records index).items) < wordLimit := by
    simpa using payloadFits
  obtain ⟨after, sum, frame, sp, status, next, digest, retained⟩ :=
    measure_child_sum partition stopFits ready preparedReads fits
  exact ⟨after, steps_then moves sum, frame.trans memory, sp.trans stack, status, next, by simpa using digest, kept.trans retained⟩

/-- Follow a list record through its exact child sum and length prefix. When
the payload fits but the encoded length overflows, the machine reaches the
overflow exit instead of the scratch store. -/
theorem measure_list_length {base items scratch : Addr} {state : Arm64.State}
    {itemsOffset index : Nat} {records : Array Record} {data : ByteArray}
    (wf : WellFormed records data) (inside : index < records.size) (kind : (recordAt records index).kind = .list)
    (pc : state.pc = base + 0x2d0) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (table : state.readReg64 .x3 = items + BitVec.ofNat 64 itemsOffset)
    (scratchBase : state.readReg64 .x6 = scratch + 8)
    (position : state.readReg64 .x7 = BitVec.ofNat 64 index)
    (record : state.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index))
    (countWord : WordAt (machineMemory state) items (itemsOffset + 32 * index + 24) (recordAt records index).items)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 24)) 8 = true)
    (children : ChildInputs items scratch itemsOffset (index + 1) (index + (recordAt records index).items)
      records data state)
    (stopFits : index + (recordAt records index).items < 2 ^ 64)
    (payloadFits : childSum records data (index + 1) (index + (recordAt records index).items) <
      wordLimit) :
    let length := subtreeLength records data index
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ KeepsRegs measureRegs state after ∧
      after.readReg64 .x13 = BitVec.ofNat 64 length ∧
      after.pc = (if wordLimit ≤ length then base + 0x340 else base + 0x328) := by
  obtain ⟨payloadState, head, mem, sp, live, atHeader, payloadReg, observed⟩ :=
    measure_list_payload wf inside kind pc loaded running table scratchBase position record
      countWord readable children stopFits payloadFits
  obtain ⟨after, tail, memAfter, liveAfter, stack, kept, result, branch⟩ :=
    measure_prefix_length .list atHeader (mem.symm ▸ loaded) live
  have payload : (payloadState.readReg64 HeaderSite.list.source).toNat =
      childSum records data (index + 1) (index + (recordAt records index).items) := by
    change (payloadState.readReg64 .x13).toNat = _
    rw [payloadReg, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt payloadFits
  rw [payload] at result branch
  have length := list_subtree_length (data := data) inside kind
  rw [length]
  exact ⟨after, steps_then head tail, memAfter.trans mem, liveAfter, stack.trans sp,
    observed.trans kept, result, branch⟩

end Rlp.ARM64
