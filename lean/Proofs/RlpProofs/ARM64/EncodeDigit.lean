import RlpProofs.ARM64.EncodeEmitByte

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- The register-controlled LSR and following post-index byte store emit a
length digit from the actual length register with no hidden arithmetic. -/
theorem encode_length_digit {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (dst value shift : BitVec 5) (notOutput : dst ≠ 11#5) (register : dst ≠ 31#5)
    (inside : off + 8 ≤ imageBytes)
    (decodedShift : imageInstruction off =
      some (.dataProc2 .W64 .LSRV (.gpr dst) (.gpr value) (.gpr shift)))
    (decodedStore : imageInstruction (off + 4) = some (.str .B8 (.gpr dst) (.PostIndex .x11 1#64)))
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (amount : (s.readReg64 (.gpr shift)).toNat < 64) (write : s.mem.canWrite (s.readReg64 .x11) 1 = true)
    (allow : P (s.readReg64 .x11)) :
    let digit := (s.readReg64 (.gpr value) >>> (s.readReg64 (.gpr shift)).toNat).truncate 8
    let shifted := (s.writeReg64 (.gpr dst)
      (s.readReg64 (.gpr value) >>> (s.readReg64 (.gpr shift)).toNat)).advancePC
    let after := ((shifted.setMem (s.mem.write8 (s.readReg64 .x11) digit)).writeReg64
      .x11 (s.readReg64 .x11 + 1#64)).advancePC
    ProtectedPrefix P base ret s
      [observation (.dataProc2 .W64 .LSRV (.gpr dst) (.gpr value) (.gpr shift)) s,
        encodeByteEvent (s.pc + 4#64) s.sp (s.readReg64 .x11)] after ∧
      (program base).CodeLoaded after.mem ∧ after.mem.read8 (s.readReg64 .x11) = digit := by
  let bits := s.readReg64 (.gpr value) >>> (s.readReg64 (.gpr shift)).toNat
  let shifted := (s.writeReg64 (.gpr dst) bits).advancePC
  have small : off < 2^64 := by rw [imageBytes_eq] at inside; omega
  have computed : Arm64.Step (program base) s shifted := by
    have actual := step_loaded small decodedShift pc loaded live
    change Arm64.Step (program base) s ((s.writeReg64 (.gpr dst)
      (s.readReg64 (.gpr value) >>> ((s.readReg64 (.gpr shift)).toNat % 64))).advancePC) at actual
    rw [Nat.mod_eq_of_lt amount] at actual
    exact actual
  have checked := ProtectedRetirement.of_step small decodedShift pc loaded live (by exact live)
    computed rfl (fetch_protected code (by omega) pc) (by simp [ProtectedAccesses, dataAccesses])
  have lead : ProtectedPrefix P base ret s
      [observation (.dataProc2 .W64 .LSRV (.gpr dst) (.gpr value) (.gpr shift)) s] shifted := .next checked rfl (.empty _)
  have next : shifted.pc = base + BitVec.ofNat 64 (off + 4) := by
    simp [shifted, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have destination : shifted.readReg64 .x11 = s.readReg64 .x11 := by
    have different : (11#5 : BitVec 5) ≠ dst := Ne.symm notOutput
    simp [shifted, Arm64.Reg.x11, different]
  have writtenReg : shifted.readReg64 (.gpr dst) = bits := by
    simp [shifted, register]
  obtain ⟨tail, stillLoaded, stored⟩ := encode_emit_byte (s := shifted) (ret := ret)
    dst (by omega) decodedStore next (by exact loaded) (by exact live) code
    (by rwa [destination]) (by rwa [destination])
  simp only [destination, writtenReg] at tail stillLoaded stored
  exact ⟨lead.append tail, stillLoaded, stored⟩

theorem encode_length_digit_value (value : Addr) (bit : Nat) :
    (value >>> bit).truncate 8 = BitVec.ofNat 8 (value.toNat / 2^bit) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.truncate_eq_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

end Rlp.ARM64
