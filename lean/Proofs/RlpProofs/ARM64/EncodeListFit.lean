import RlpProofs.ARM64.EncodeListCandidate

namespace Rlp.ARM64
open Crypto.ARM64.Imported

private def listShift : Arm64.Instr := .bitfield .W64 .UBFM .x7 .x5 61 60
private def listTest : Arm64.Instr := .dataProc2 .W64 .LSRV .x7 .x6 .x7

def encodeListFitEvents (base sp candidate : Addr) (width : Nat) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x4cc#64) sp,
    { measureEvent (base+0x4d0#64) sp with timingInputs := [candidate, BitVec.ofNat 64 (8*width)] },
    measureEvent (base+0x4d4#64) sp]

/-- With a candidate width below eight, the actual shift and zero branch
test whether the candidate payload fits that many bytes. -/
theorem encode_list_fits {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {width : Nat} (widthSmall : width < 8) (widthValue : s.readReg64 .x5 = BitVec.ofNat 64 width)
    (pc : s.pc = base + 0x4cc#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base) :
    let shifted := (s.writeReg64 .x7 (BitVec.ofNat 64 (8*width))).advancePC
    let tested := (shifted.writeReg64 .x7 (s.readReg64 .x6 >>> (8*width))).advancePC
    let next := if (s.readReg64 .x6).toNat < 256^width then base + 0x4e0#64 else base + 0x4d8#64
    ProtectedPrefix P base ret s
      (encodeListFitEvents base s.sp (s.readReg64 .x6) width) (tested.setPC next) := by
  let shifted := (s.writeReg64 .x7 (BitVec.ofNat 64 (8*width))).advancePC
  let tested := (shifted.writeReg64 .x7 (s.readReg64 .x6 >>> (8*width))).advancePC
  have decoded1 : imageInstruction 0x4cc = some listShift := by decide +kernel
  have armLsl (dst src : Addr) :
      Arm64.evalBitfield .W64 .UBFM dst src 61 60 = src <<< (3 : Nat) := by
    simp (config := {decide := true}) [Arm64.evalBitfield, BitVec.shiftLeft_eq]
  have count : (s.readReg64 .x5 <<< (3 : Nat)) = BitVec.ofNat 64 (8*width) := by
    rw [widthValue]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm]
  have step1 : Arm64.Step (program base) s shifted := by
    have actual := step_loaded (by decide) decoded1 pc mapped live
    simpa [listShift, shifted, Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.writeReg, armLsl, count] using actual
  have first := ProtectedRetirement.of_step (s := s) (t := shifted) (by decide) decoded1 pc mapped
    live (by exact live) step1 rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc)
    (by simp [listShift, ProtectedAccesses, dataAccesses])
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] shifted := .next first rfl (.empty _)
  have shiftPC : shifted.pc = base + 0x4d0#64 := by simp [shifted, pc, BitVec.add_assoc]
  have decoded2 : imageInstruction 0x4d0 = some listTest := by decide +kernel
  have register : shifted.readReg64 .x7 = BitVec.ofNat 64 (8*width) := by
    simp [shifted, Arm64.Reg.x7]
  have amount : (shifted.readReg64 .x7).toNat % 64 = 8*width := by
    rw [register, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have value : shifted.readReg64 .x6 = s.readReg64 .x6 := by
    simp [shifted, Arm64.Reg.x6, Arm64.Reg.x7]
  have step2 : Arm64.Step (program base) shifted tested := by
    have actual := step_loaded (state := shifted) (by decide) decoded2 shiftPC (by exact mapped) (by exact live)
    change Arm64.Step _ shifted (shifted.writeReg64 .x7
      (shifted.readReg64 .x6 >>> ((shifted.readReg64 .x7).toNat % 64))).advancePC at actual
    rw [amount, value] at actual
    exact actual
  have second := ProtectedRetirement.of_step (s := shifted) (t := tested) (by decide) decoded2 shiftPC
    (by exact mapped) (by exact live) (by exact live) step2 rfl
    (fetch_protected code (by rw [imageBytes_eq]; decide) shiftPC)
    (by simp [listTest, ProtectedAccesses, dataAccesses])
  have middle : ProtectedPrefix P base ret shifted [observation listTest shifted] tested := .next second rfl (.empty _)
  have branchPC : tested.pc = base + 0x4d4#64 := by simp [tested, shifted, pc, BitVec.add_assoc]
  have testValue : tested.readReg64 .x7 = s.readReg64 .x6 >>> (8*width) := by
    simp [tested, Arm64.Reg.x7]
  have zero : (s.readReg64 .x6 >>> (8*width)) = 0#64 ↔ (s.readReg64 .x6).toNat < 256^width := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_mul]
    change (s.readReg64 .x6).toNat / 256^width = 0 ↔ _
    exact Nat.div_eq_zero_iff_lt (Nat.pow_pos (by decide))
  have tail := zero_branch (s := tested) (ret := ret) 7 0xc#64
    (by rw [imageBytes_eq]; decide) (by decide +kernel) branchPC (by exact mapped) (by exact live) code
  have sameNext :
      (if tested.readReg64 (.gpr 7) = 0 then tested.pc+0xc#64 else tested.pc+4) =
      (if (s.readReg64 .x6).toNat < 256^width then base + 0x4e0#64 else base + 0x4d8#64) := by
    change (if tested.readReg64 .x7 = 0 then _ else _) = _
    simp [testValue, zero, branchPC, BitVec.add_assoc]
  rw [sameNext] at tail
  have middleEvent : observation listTest shifted =
      { measureEvent (base+0x4d0#64) s.sp with
        timingInputs := [s.readReg64 .x6, BitVec.ofNat 64 (8*width)] } := by
    simp [observation, listTest, timingInputs, measureEvent, dataAccesses, shiftPC,
      shifted, Arm64.State.readReg, Arm64.Reg.x6, Arm64.Reg.x7, pc, BitVec.add_assoc] <;> rfl
  have whole := (head.append middle).append tail
  rw [middleEvent, pc, branchPC] at whole
  exact whole

end Rlp.ARM64
