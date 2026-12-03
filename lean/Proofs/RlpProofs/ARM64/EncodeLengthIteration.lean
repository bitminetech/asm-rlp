import RlpProofs.ARM64.EncodeDigit
import RlpProofs.ARM64.DecodeScalar
import EthLib.Base.Proofs.ByteOrder

namespace Rlp.ARM64
open Crypto.ARM64.Imported

inductive EncodeLengthSite where | bytes | list

def EncodeLengthSite.head : EncodeLengthSite → Nat
  | .bytes => 0x464
  | .list => 0x4ec

def EncodeLengthSite.counter : EncodeLengthSite → BitVec 5
  | .bytes => 6
  | .list => 7

def EncodeLengthSite.value : EncodeLengthSite → BitVec 5
  | .bytes => 4
  | .list => 6

def EncodeLengthSite.digit : EncodeLengthSite → BitVec 5
  | .bytes => 7
  | .list => 2

/-- The actual length digit loop tests the shift counter after its store. -/
private theorem digit_repeat {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (site : EncodeLengthSite)
    (pc : s.pc = base + BitVec.ofNat 64 (site.head + 12))
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base) :
    let next := if s.readReg64 (.gpr site.counter) = 0#64
      then s.pc + 4#64 else s.pc + (-12#64)
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp] (s.setPC next) := by
  let looping : Arm64.Instr := .cbz .W64 true (.gpr site.counter) (-12#64)
  have decoded : imageInstruction (site.head + 12) = some looping := by
    cases site <;> decide +kernel
  have bound : site.head + 12 < 2^64 := by cases site <;> decide
  let next := if s.readReg64 (.gpr site.counter) = 0#64
    then s.pc + 4#64 else s.pc + (-12#64)
  have physical : Arm64.Step (program base) s (s.setPC next) := by
    have actual := step_loaded bound decoded pc mapped live
    change Arm64.Step _ s (if (s.readReg64 (.gpr site.counter) == 0#64) != true then
      s.setPC (s.pc + (-12#64)) else s.advancePC) at actual
    by_cases zero : s.readReg64 (.gpr site.counter) = 0#64
    · simpa [next, zero, Arm64.State.advancePC] using actual
    · simpa [next, zero, beq_eq_false_iff_ne.mpr zero] using actual
  have retirement := ProtectedRetirement.of_step bound decoded pc mapped live (by exact live) physical rfl
    (fetch_protected code (by rw [imageBytes_eq]; cases site <;> decide) pc)
    (by simp [ProtectedAccesses, looping, dataAccesses])
  exact .next retirement rfl (.empty _)

/-- A native long-length iteration decrements its shift count by eight,
emits the corresponding byte, and returns to its own head when needed. -/
theorem EncodeLengthSite.iteration (site : EncodeLengthSite)
    {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {remaining : Nat}
    (counter : s.readReg64 (.gpr site.counter) = BitVec.ofNat 64 (8 * remaining))
    (positive : 0 < remaining) (fits : remaining ≤ 8)
    (pc : s.pc = base + BitVec.ofNat 64 site.head)
    (mapped : (program base).CodeLoaded s.mem) (live : s.status = .Running) (code : CodeProtected P base)
    (write : s.mem.canWrite (s.readReg64 .x11) 1 = true) (grant : P (s.readReg64 .x11)) :
    let shift := 8 * (remaining - 1)
    let shifted := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 shift)).advancePC
    let cursor := s.readReg64 .x11
    let value := s.readReg64 (.gpr site.value) >>> shift
    let computed := (shifted.writeReg64 (.gpr site.digit) value).advancePC
    let stored := ((computed.setMem (s.mem.write8 cursor (value.truncate 8))).writeReg64 .x11
      (cursor + 1#64)).advancePC
    let next := base + BitVec.ofNat 64 (if remaining = 1 then site.head + 16 else site.head)
    ProtectedPrefix P base ret s
      [measureEvent s.pc s.sp,
        observation (.dataProc2 .W64 .LSRV (.gpr site.digit) (.gpr site.value) (.gpr site.counter)) shifted,
        encodeByteEvent (shifted.pc + 4#64) s.sp cursor, measureEvent stored.pc s.sp]
      (stored.setPC next) ∧
      (program base).CodeLoaded stored.mem ∧ stored.mem.read8 cursor = value.truncate 8 := by
  let shift := 8 * (remaining - 1)
  let shifted := (s.writeReg64 (.gpr site.counter) (BitVec.ofNat 64 shift)).advancePC
  let cursor := s.readReg64 .x11
  let value := s.readReg64 (.gpr site.value) >>> shift
  let computed := (shifted.writeReg64 (.gpr site.digit) value).advancePC
  let stored := ((computed.setMem (s.mem.write8 cursor (value.truncate 8))).writeReg64 .x11
    (cursor + 1#64)).advancePC
  have small : shift < 64 := by dsimp [shift]; omega
  have reduce : s.readReg64 (.gpr site.counter) - 8#64 = BitVec.ofNat 64 shift := by
    rw [counter, BitVec.ofNat_sub_ofNat_of_le (8 * remaining) 8 (by decide) (by omega)]
    congr 1
    dsimp [shift]
    omega
  have sub := scalar_imm (ret := ret) true site.counter site.counter 8#12
    (by rw [imageBytes_eq]; cases site <;> decide)
    (by cases site <;> decide +kernel) pc mapped live code
  have head : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] shifted := by
    simpa only [Bool.true_eq, if_true, show (8#12).zeroExtend 64 = 8#64 from rfl, reduce] using sub
  have atShift : shifted.pc = base + BitVec.ofNat 64 (site.head + 4) := by
    simp [shifted, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have readCounter : shifted.readReg64 (.gpr site.counter) = BitVec.ofNat 64 shift := by
    cases site <;> simp [shifted, EncodeLengthSite.counter]
  have amount : (shifted.readReg64 (.gpr site.counter)).toNat = shift := by
    rw [readCounter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have readValue : shifted.readReg64 (.gpr site.value) = s.readReg64 (.gpr site.value) := by
    cases site <;> simp [shifted, EncodeLengthSite.counter, EncodeLengthSite.value]
  have readCursor : shifted.readReg64 .x11 = cursor := by
    cases site <;> simp [shifted, cursor, Arm64.Reg.x11, EncodeLengthSite.counter]
  obtain ⟨emitted, stillLoaded, byteRead⟩ := encode_length_digit
    (s := shifted) (off := site.head + 4) (ret := ret) site.digit site.value site.counter
    (by cases site <;> decide) (by cases site <;> decide)
    (by rw [imageBytes_eq]; cases site <;> decide)
    (by cases site <;> decide +kernel) (by cases site <;> decide +kernel)
    atShift (by exact mapped) (by exact live) code (by omega)
    (by rw [readCursor]; exact write) (by rw [readCursor]; exact grant)
  simp only [readCursor, readValue, amount] at emitted stillLoaded byteRead
  have atBranch : stored.pc = base + BitVec.ofNat 64 (site.head + 12) := by
    rw [BitVec.ofNat_add]
    simp [stored, computed, shifted, Arm64.State.setMem, pc, BitVec.add_assoc]
  have storeCounter : stored.readReg64 (.gpr site.counter) = BitVec.ofNat 64 shift := by
    have regs : stored.regs = (computed.writeReg64 .x11 (cursor + 1#64)).regs := rfl
    change stored.regs.read site.counter = _
    rw [regs]
    change (computed.writeReg64 .x11 (cursor + 1#64)).readReg64 (.gpr site.counter) = _
    cases site <;> simp [computed, shifted, EncodeLengthSite.counter, EncodeLengthSite.digit, Arm64.Reg.x11]
  have loop :=  digit_repeat (ret := ret) site atBranch stillLoaded (by exact live) code
  have target : (if stored.readReg64 (.gpr site.counter) = 0#64
        then stored.pc + 4#64 else stored.pc + (-12#64)) =
      base + BitVec.ofNat 64 (if remaining = 1 then site.head + 16 else site.head) := by
    rw [storeCounter, atBranch]
    have zero : BitVec.ofNat 64 shift = 0#64 ↔ remaining = 1 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      change shift = 0 ↔ _
      dsimp [shift]
      omega
    by_cases done : remaining = 1
    · rw [if_pos (zero.mpr done), if_pos done]
      cases site <;> simp [EncodeLengthSite.head, BitVec.add_assoc] <;> rfl
    · rw [if_neg (fun h => done (zero.mp h)), if_neg done]
      cases site <;> simp [EncodeLengthSite.head, BitVec.add_assoc] <;> rfl
  rw [target] at loop
  exact ⟨(head.append emitted).append loop, stillLoaded, byteRead⟩

/-- The emitted machine byte agrees with the corresponding digit of
the byte-order routine used by the pinned RLP serializer. -/
theorem encode_length_iteration_be (value : Addr) {width index : Nat} (inside : index < width) :
    (value >>> (8 * (width - 1 - index))).truncate 8 =
      (EthLib.Base.ByteOrder.toBE width value.toNat)[index].toBitVec := by
  rw [encode_length_digit_value, EthLib.Base.ByteOrder.getElem_toBE inside, Nat.pow_mul]
  apply BitVec.eq_of_toNat_eq
  simp

end Rlp.ARM64
