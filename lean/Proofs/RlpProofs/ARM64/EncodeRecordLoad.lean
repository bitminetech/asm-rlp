import RlpProofs.ARM64.DecodeCompare

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The real forward-loop comparison dispatches to the next record or to
the successful return path. -/
theorem encode_record_check {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x3f8#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let next := if (s.readReg64 .x13).toNat ≤ (s.readReg64 .x16).toNat
      then base + 0x504#64 else base + 0x400#64
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp, measureEvent (s.pc + 4#64) s.sp]
      ((comparedState s 16 (.reg 13)).setPC next) := by
  have actual := compare_branch (ret := ret) (off := 0x3f8) 16 (.reg 13) .ge 0x108#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) (by decide +kernel) pc mapped live code
  rw [pc] at actual ⊢
  simpa [UnsignedTest.test, CompareOperand.value, Arm64.Reg.x13, Arm64.Reg.x16, BitVec.add_assoc] using actual

private def recordAddressInst : Arm64.Instr := .addSubShift .W64 .ADD .x17 .x12 .x16 .LSL 5

/-- The address forming instruction indexes 32-byte records with the real
shifted-add arithmetic. -/
theorem encode_record_address {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x400#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let address := s.readReg64 .x12 + (s.readReg64 .x16 <<< (5 : Nat))
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (s.writeReg64 .x17 address).advancePC := by
  let target := (s.writeReg64 .x17 (s.readReg64 .x12 + (s.readReg64 .x16 <<< (5 : Nat)))).advancePC
  have decoded : imageInstruction 0x400 = some recordAddressInst := by decide +kernel
  have step : Arm64.Step (program base) s target := by
    have actual := step_loaded (by decide) decoded pc mapped live
    simpa [recordAddressInst, target, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.readReg, Arm64.shiftVal,
      Arm64.shift64, unsigned_add_result] using actual
  have checked := ProtectedRetirement.of_step (by decide) decoded pc mapped live (by exact live)
    step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc)
    (by simp [ProtectedAccesses, dataAccesses, recordAddressInst])
  exact .next checked rfl (.empty _)

private def recordPairInst : Arm64.Instr := .ldp .W64 false .x2 .x3 (.Offset .x17 0#64)

/-- The paired record load reads the kind and payload offset fields, without
changing the other ABI headers or the output cursor. -/
theorem encode_record_kind_offset {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x404#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (kind offset : Addr)
    (w0 : s.mem.read64 (s.readReg64 .x17) = kind)
    (w8 : s.mem.read64 (s.readReg64 .x17 + 8#64) = offset)
    (r0 : s.mem.canRead (s.readReg64 .x17) 8 = true)
    (r8 : s.mem.canRead (s.readReg64 .x17 + 8#64) 8 = true)
    (grant : ∀ lane, lane < 16 → P (s.readReg64 .x17 + BitVec.ofNat 64 lane)) :
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x17) 8 ++
        measureByteRange (s.readReg64 .x17 + 8#64) 8)]
      ((s.writeReg64 .x2 kind).writeReg64 .x3 offset).advancePC := by
  let after := ((s.writeReg64 .x2 kind).writeReg64 .x3 offset).advancePC
  have decoded : imageInstruction 0x404 = some recordPairInst := by decide +kernel
  have step : Arm64.Step (program base) s after := by
    have actual := step_loaded (by decide) decoded pc mapped live
    simpa [recordPairInst, after, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.evalAddrMode, Arm64.AddrMode.baseReg, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.Memory.readSized, Arm64.State.writeReg, r0, r8, w0, w8] using actual
  have access : ProtectedAccesses P recordPairInst s := by
    intro access member lane fits
    simp [recordPairInst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] at member
    rcases member with rfl | rfl
    · exact grant lane (by have w : lane < 8 := fits; omega)
    · have w : lane < 8 := fits
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using grant (8+lane) (by omega)
  have checked := ProtectedRetirement.of_step (by decide) decoded pc mapped live (by exact live)
    step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc) access
  have event : observation recordPairInst s =
      measureEvent s.pc s.sp (measureByteRange (s.readReg64 .x17) 8 ++
        measureByteRange (s.readReg64 .x17 + 8#64) 8) := by
    simp [recordPairInst, observation, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      timingInputs, measureEvent]
    exact ⟨rfl, rfl⟩
  rw [← event]
  exact .next checked rfl (.empty _)

end Rlp.ARM64
