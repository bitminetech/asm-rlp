import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The header loop obtains a byte string's payload length from the record
and forms its source address by adding the offset to the data base. -/
theorem encode_bytes_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x410#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (length : Addr) (word : s.mem.read64 (s.readReg64 .x17 + 16#64) = length)
    (read : s.mem.canRead (s.readReg64 .x17 + 16#64) 8 = true)
    (grant : ∀ lane, lane < 8 → P (s.readReg64 .x17 + 16#64 + BitVec.ofNat 64 lane)) :
    let loaded := (s.writeReg64 .x4 length).advancePC
    let after := (loaded.writeReg64 .x3 (s.readReg64 .x14 + s.readReg64 .x3)).advancePC
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x17 + 16#64) 8),
        measureEvent (s.pc + 4#64) s.sp] after := by
  let inst : Arm64.Instr := .ldr .W64 .X64 false .x4 (.Offset .x17 16#64)
  let loaded := (s.writeReg64 .x4 length).advancePC
  have decoded : imageInstruction 0x410 = some inst := by decide +kernel
  have step : Arm64.Step (program base) s loaded := by
    have one := readWord_step (offset := 0x410) (by decide) decoded pc mapped live read
    simpa [readWordResult, loaded, Arm64.Reg.x4, Arm64.Reg.x17, word] using one
  have allowed : ProtectedAccesses P inst s := by
    simpa [ProtectedAccesses, inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] using grant
  have retire := ProtectedRetirement.of_step (by decide) decoded pc mapped live (by exact live)
    step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc) allowed
  have event : observation inst s =
      measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x17 + 16#64) 8) := by
    simp [inst, observation, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      timingInputs, measureEvent]
    exact ⟨rfl, rfl⟩
  have first : ProtectedPrefix P base ret s [observation inst s] loaded :=
    .next retire rfl (.empty _)
  have atAdd : loaded.pc = base + 0x414#64 := by
    simp [loaded, pc, BitVec.add_assoc]
  have added := scalar_add (ret := ret) 3 14 3 (by rw [imageBytes_eq]; decide)
    (by decide +kernel) atAdd (by exact mapped) (by exact live) code
  have value : addWordResult loaded 3 14 3 =
      (loaded.writeReg64 .x3 (s.readReg64 .x14 + s.readReg64 .x3)).advancePC := by
    simp [addWordResult, loaded, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x14]
  rw [value] at added
  rw [← event]
  exact first.append added

end Rlp.ARM64
