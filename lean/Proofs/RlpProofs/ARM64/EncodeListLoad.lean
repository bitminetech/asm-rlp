import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private def listTotal : Arm64.Instr :=
  .ldr .W64 .X64 false .x4 (.RegOffset .x15 .x16 .UXTX 3)

/-- The encoder loads the current list's total directly from its u64
measurement slot, indexed by the actual preorder record counter. -/
theorem encode_list_load {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x4a0#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (total : Addr)
    (word : s.mem.read64 (s.readReg64 .x15 + (s.readReg64 .x16 <<< (3 : Nat))) = total)
    (read : s.mem.canRead (s.readReg64 .x15 + (s.readReg64 .x16 <<< (3 : Nat))) 8 = true)
    (grant : ∀ lane, lane < 8 →
      P (s.readReg64 .x15 + (s.readReg64 .x16 <<< (3 : Nat)) + BitVec.ofNat 64 lane)) :
    let addr := s.readReg64 .x15 + (s.readReg64 .x16 <<< (3 : Nat))
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp (measureByteRange addr 8)]
      (s.writeReg64 .x4 total).advancePC := by
  let addr := s.readReg64 .x15 + (s.readReg64 .x16 <<< (3 : Nat))
  let after := (s.writeReg64 .x4 total).advancePC
  have decoded : imageInstruction 0x4a0 = some listTotal := by decide +kernel
  have step : Arm64.Step (program base) s after := by
    have actual := step_loaded (by decide) decoded pc mapped live
    simpa [listTotal, after, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalAddrMode, Arm64.extendVal, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg,
      Arm64.checkRegSPAligned, Arm64.MemWidth.bytes, Arm64.Memory.readSized,
      Arm64.State.writeReg, read, word] using actual
  have allowed : ProtectedAccesses P listTotal s := by
    simpa [ProtectedAccesses, listTotal, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes] using grant
  have one := ProtectedRetirement.of_step (by decide) decoded pc mapped live
    (by exact live) step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc) allowed
  have event : observation listTotal s = measureEvent s.pc s.sp (measureByteRange addr 8) := by
    simp [listTotal, observation, dataAccesses, Arm64.evalAddrMode, Arm64.extendVal,
      Arm64.MemWidth.bytes, timingInputs, measureEvent, addr]
    exact ⟨rfl, rfl⟩
  change ProtectedPrefix P base ret s [measureEvent s.pc s.sp (measureByteRange addr 8)] after
  rw [← event]
  exact .next one rfl (.empty _)

end Rlp.ARM64
