import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

set_option maxRecDepth 4096 in
def encodeCapacityEvents (base sp out : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3c4#64) sp (measureByteRange out 8),
    measureEvent (base+0x3c8#64) sp, measureEvent (base+0x3cc#64) sp]

/-- The actual output capacity comes from the declared u64 byte-list header.
The comparison reaches either the capacity error route or the first store. -/
theorem encode_capacity_branch {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {out : Region} {required : Nat}
    (pc : s.pc = base + 0x3c4#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (buffer : s.readReg64 .x22 = out.base)
    (size : s.readReg64 .x10 = BitVec.ofNat 64 required) (fits : required < wordLimit)
    (header : Sized (machineMemory s) out)
    (read : s.mem.canRead out.base 8 = true)
    (owned : ∀ lane, lane < 8 → P (out.base + BitVec.ofNat 64 lane)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 ∧
      after.pc = (if out.bytes < required then base + 0x50c#64 else base + 0x3d0#64) ∧
      after.status = .Running ∧ after.mem = s.mem ∧ after.sp = s.sp ∧
      nonvolatile after = nonvolatile s ∧ after.vregs = s.vregs ∧ after.readReg64 .x9 = s.readReg64 .x9 ∧
      trace = encodeCapacityEvents base s.sp out.base := by
  let inst : Arm64.Instr := .ldr .W64 .X64 false .x11 (.Offset .x22 0)
  have site : imageInstruction 0x3c4 = some inst := by decide +kernel
  let found := readWordResult s 11 22 0
  have step : Arm64.Step (program base) s found :=
    readWord_step (offset := 0x3c4) (by decide) site pc loaded running
      (by simpa [Arm64.Reg.x22, buffer] using read)
  have grant : ProtectedAccesses P inst s := by
    simpa [ProtectedAccesses, inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes, buffer] using owned
  have checked := ProtectedRetirement.of_step (by decide) site pc loaded running (by exact running)
    step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc) grant
  have next : found.pc = base + BitVec.ofNat 64 0x3c8 := by
    simp [found, readWordResult, pc, BitVec.add_assoc]
  have comparison := compare_branch (s := found) (off := 0x3c8) (ret := ret)
    11 (.reg 10) .lt 0x140#64 (by rw [imageBytes_eq]; decide)
    (by decide +kernel) (by decide +kernel) next (by exact loaded) (by exact running) code
  let finalPC := if out.bytes < required then base + 0x50c#64 else base + 0x3d0#64
  let after := (comparedState found 11 (.reg 10)).setPC finalPC
  have capValue : found.readReg64 .x11 = BitVec.ofNat 64 out.bytes := by
    have word : s.mem.read64 (s.readReg64 .x22 + 0#64) = BitVec.ofNat 64 out.bytes := by
      rw [buffer]
      exact read_word_at header.2.2.2
    simpa [found, readWordResult, Arm64.Reg.x11, Arm64.Reg.x22] using word
  have retained : found.readReg64 .x10 = BitVec.ofNat 64 required := by
    simpa (config := {decide := true}) [found, readWordResult, Arm64.Reg.x10, Arm64.Reg.x11] using size
  have outFits : out.bytes < 2 ^ 64 := header.2.2.2.1
  have left : out.bytes % 18446744073709551616 = out.bytes := Nat.mod_eq_of_lt outFits
  have right : required % 18446744073709551616 = required := Nat.mod_eq_of_lt fits
  have branch : ProtectedPrefix P base ret found [measureEvent found.pc found.sp, measureEvent (found.pc + 4) found.sp] after := by
    simpa [after, finalPC, UnsignedTest.test, CompareOperand.value, Arm64.Reg.x10, Arm64.Reg.x11,
      capValue, retained, BitVec.toNat_ofNat, Nat.mod_eq_of_lt outFits,
      Nat.mod_eq_of_lt (show required < 2^64 from fits), left, right, next, BitVec.add_assoc] using comparison
  have first : ProtectedPrefix P base ret s [observation inst s] found := .next checked rfl (.empty _)
  refine ⟨after, _, first.append branch, rfl, ?_, running, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · change finalPC = _
    rfl
  · have preserved : nonvolatile found = nonvolatile s := by
      simp [found, readWordResult]
    exact preserved
  · change found.readReg64 .x9 = s.readReg64 .x9
    simp [found, readWordResult, Arm64.Reg.x9, Arm64.Reg.x11]
  · have event : observation inst s =
        measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x22) 8) := by
      simp [inst, observation, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
        timingInputs, measureEvent, BitVec.add_zero]
      exact ⟨rfl, rfl⟩
    have sameSP : found.sp = s.sp := rfl
    rw [event, sameSP, buffer, pc, next, BitVec.add_assoc]
    rfl

end Rlp.ARM64
