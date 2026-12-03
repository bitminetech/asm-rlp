import RlpProofs.ARM64.Layout
import RlpProofs.ARM64.Arithmetic
import Proofs.ARM64.ImportedCallerEntry

namespace Rlp.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region Authority)
open Rlp.Layout (Call)

def readWordResult (state : Arm64.State) (dst source : BitVec 5) (displacement : Addr) :
    Arm64.State :=
  (state.writeReg64 (.gpr dst)
    (state.mem.read64 (state.readReg64 (.gpr source) + displacement))).advancePC

theorem readWord_step {state : Arm64.State} {base : Addr} {offset : Nat}
    {dst source : BitVec 5} {displacement : Addr}
    (bound : offset < 2 ^ 64)
    (decoded : imageInstruction offset =
      some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr source) displacement)))
    (pc : state.pc = base + BitVec.ofNat 64 offset) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (readable : state.mem.canRead (state.readReg64 (.gpr source) + displacement) 8 = true) :
    Arm64.Step (program base) state (readWordResult state dst source displacement) := by
  have actual := step_loaded bound decoded pc loaded running
  simpa [readWordResult, Arm64.Program.evalInst, Arm64.execInstWithSvc,
    Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
    Arm64.MemWidth.bytes, Arm64.Memory.readSized, Arm64.State.writeReg, readable] using actual

def addWordResult (state : Arm64.State) (dst left right : BitVec 5) : Arm64.State :=
  (state.writeReg64 (.gpr dst)
    (state.readReg64 (.gpr left) + state.readReg64 (.gpr right))).advancePC

theorem addWord_step {state : Arm64.State} {base : Addr} {offset : Nat}
    {dst left right : BitVec 5}
    (bound : offset < 2 ^ 64)
    (decoded : imageInstruction offset =
      some (.addSubShift .W64 .ADD (.gpr dst) (.gpr left) (.gpr right) .LSL 0))
    (pc : state.pc = base + BitVec.ofNat 64 offset) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running) :
    Arm64.Step (program base) state (addWordResult state dst left right) := by
  have actual := step_loaded bound decoded pc loaded running
  simpa [addWordResult, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, unsigned_add_result] using actual

/-- The loaded pointers, table count and scratch size at the start of the
measure routine's capacity calculation. -/
structure MeasureRegisters (base : Addr) (before after : Arm64.State) : Prop where
  executed : Arm64.Steps (program base) before after
  pc : after.pc = base + 0x258
  status : after.status = .Running
  memory : after.mem = before.mem
  stack : after.sp = before.sp
  preserved : nonvolatile after = nonvolatile before
  records : after.readReg64 .x3 =
    before.readReg64 .x0 + before.mem.read64 (before.readReg64 .x0 + 8)
  count : after.readReg64 .x4 = before.mem.read64 (before.readReg64 .x0 + 16)
  data : after.readReg64 .x5 =
    before.readReg64 .x1 + before.mem.read64 (before.readReg64 .x1 + 8)
  scratch : after.readReg64 .x6 = before.mem.read64 (before.readReg64 .x2)
  scratchPtr : after.readReg64 .x2 = before.readReg64 .x2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4500000 in
theorem measure_loads {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x240) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (itemsOffset : state.mem.canRead (state.readReg64 .x0 + 8) 8 = true)
    (itemsCount : state.mem.canRead (state.readReg64 .x0 + 16) 8 = true)
    (dataOffset : state.mem.canRead (state.readReg64 .x1 + 8) 8 = true)
    (scratchSize : state.mem.canRead (state.readReg64 .x2) 8 = true) :
    ∃ after, MeasureRegisters base state after := by
  let one := readWordResult state 3 0 8
  let two := addWordResult one 3 0 3
  let three := readWordResult two 4 0 16
  let four := readWordResult three 5 1 8
  let five := addWordResult four 5 1 5
  let six := readWordResult five 6 2 0
  have first : Arm64.Step (program base) state one :=
    readWord_step (offset := 0x240) (by decide) (by decide +kernel) pc loaded running itemsOffset
  have second : Arm64.Step (program base) one two :=
    addWord_step (offset := 0x244) (by decide) (by decide +kernel)
      (by simp [one, readWordResult, pc, BitVec.add_assoc]) loaded running
  have third : Arm64.Step (program base) two three :=
    readWord_step (offset := 0x248) (by decide) (by decide +kernel)
      (by simp [two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [two, one, addWordResult, readWordResult] using itemsCount)
  have fourth : Arm64.Step (program base) three four :=
    readWord_step (offset := 0x24c) (by decide) (by decide +kernel)
      (by simp [three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [three, two, one, addWordResult, readWordResult] using dataOffset)
  have fifth : Arm64.Step (program base) four five :=
    addWord_step (offset := 0x250) (by decide) (by decide +kernel)
      (by simp [four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
  have sixth : Arm64.Step (program base) five six :=
    readWord_step (offset := 0x254) (by decide) (by decide +kernel)
      (by simp [five, four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]) loaded running
      (by simpa (config := {decide := true}) [five, four, three, two, one, addWordResult, readWordResult]
        using scratchSize)
  have executed : Arm64.Steps (program base) state six :=
    .step first <|
    .step second <|
    .step third <|
    .step fourth <|
    .step fifth <|
    .step sixth (.refl _)
  refine ⟨six, ⟨executed, ?_, running, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [six, five, four, three, two, one, addWordResult, readWordResult, pc, BitVec.add_assoc]
  all_goals simp (config := {decide := true}) [six, five, four, three, two, one, addWordResult, readWordResult, Arm64.Reg.x2]

/-- The portable caller's region grants and little-endian header layout justify
all six instructions in the native measure preamble. -/
theorem measure_loads_of_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Rlp.Reference.Record} {bytes : ByteArray}
    {placement : Rlp.Baseline.Placement} {authority : Authority} {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) placement authority state) :
    ∃ after, MeasureRegisters placement.code.base state after ∧
      after.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset ∧
      after.readReg64 .x4 = BitVec.ofNat 64 records.size ∧
      after.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset ∧
      after.readReg64 .x6 = BitVec.ofNat 64 scratch.bytes ∧
      (after.readReg64 .x4).toNat < 2 ^ 59 := by
  obtain ⟨_, input, place, _, native⟩ := entry
  obtain ⟨itemsLayout, dataLayout, _, scratchLayout⟩ := input
  obtain ⟨itemsSized, itemsLower, _, itemsSpan, itemsOffsetWord, itemsCountWord⟩ := itemsLayout.1
  obtain ⟨dataSized, dataLower, _, dataSpan, dataOffsetWord, _⟩ := dataLayout.1
  obtain ⟨itemsValid, _, _, itemsSizeWord⟩ := itemsSized
  obtain ⟨dataValid, _, _, _⟩ := dataSized
  obtain ⟨scratchValid, _, scratchLower, scratchWord⟩ := scratchLayout
  obtain ⟨_, _, _, _, _, _, _, readable, _⟩ := place
  have itemsHeader : (Region.mk items.base 24).Valid := by
    unfold Region.Valid at itemsValid ⊢
    change items.base.toNat + 24 ≤ 2 ^ 64
    omega
  have dataHeader : (Region.mk data.base 24).Valid := by
    unfold Region.Valid at dataValid ⊢
    change data.base.toNat + 24 ≤ 2 ^ 64
    omega
  have scratchHeader : (Region.mk scratch.base 8).Valid := by
    unfold Region.Valid at scratchValid ⊢
    change scratch.base.toNat + 8 ≤ 2 ^ 64
    omega
  have itemsRead (off : Nat) (fits : off + 8 ≤ 24) :
      state.mem.canRead (items.base + BitVec.ofNat 64 off) 8 = true := by
    apply caller_region_read _ (Region.mk items.base 24) itemsHeader _ off 8 fits
    intro addr inHeader
    exact native.readable addr (readable addr (.inl (.inl (.inl inHeader))))
  have dataRead : state.mem.canRead (data.base + 8) 8 = true := by
    apply caller_region_read _ (Region.mk data.base 24) dataHeader _ 8 8 (by change 8 + 8 ≤ 24; decide)
    intro addr inHeader
    exact native.readable addr (readable addr (.inl (.inr (.inl inHeader))))
  have scratchRead : state.mem.canRead scratch.base 8 = true := by
    rw [← BitVec.add_zero scratch.base]
    apply caller_region_read _ (Region.mk scratch.base 8) scratchHeader _ 0 8 (by change 0 + 8 ≤ 8; decide)
    intro addr inHeader
    exact native.readable addr (readable addr (.inr (.inl inHeader)))
  have itemsPtr : state.readReg64 .x0 = items.base := native.arguments ⟨0, by change 0 < 3; decide⟩
  have dataPtr : state.readReg64 .x1 = data.base := native.arguments ⟨1, by change 1 < 3; decide⟩
  have scratchPtr : state.readReg64 .x2 = scratch.base := native.arguments ⟨2, by change 2 < 3; decide⟩
  obtain ⟨after, reads⟩ := measure_loads native.pc native.loaded native.status
    (itemsPtr.symm ▸ itemsRead 8 (by decide))
    (itemsPtr.symm ▸ itemsRead 16 (by decide))
    (dataPtr.symm ▸ dataRead) (scratchPtr.symm ▸ scratchRead)
  have recordBase : after.readReg64 .x3 = items.base + BitVec.ofNat 64 itemsOffset := by
    rw [reads.records, itemsPtr]
    exact congrArg (items.base + ·) (read_word_at itemsOffsetWord)
  have recordCount : after.readReg64 .x4 = BitVec.ofNat 64 records.size := by
    rw [reads.count, itemsPtr]
    exact read_word_at itemsCountWord
  have dataBase : after.readReg64 .x5 = data.base + BitVec.ofNat 64 dataOffset := by
    rw [reads.data, dataPtr]
    exact congrArg (data.base + ·) (read_word_at dataOffsetWord)
  have scratchSize : after.readReg64 .x6 = BitVec.ofNat 64 scratch.bytes := by
    rw [reads.scratch, scratchPtr, ← BitVec.add_zero scratch.base]
    exact read_word_at scratchWord
  have itemsLimit : items.bytes < 2 ^ 64 := itemsSizeWord.1
  have countLimit : records.size < 2 ^ 59 := by omega
  refine ⟨after, reads, recordBase, recordCount, dataBase, scratchSize, ?_⟩
  rw [recordCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact countLimit

end Rlp.ARM64
