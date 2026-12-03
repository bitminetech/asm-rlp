import RlpProofs.ARM64.MeasureTraceModel
import RlpProofs.ARM64.Header
import RlpProofs.ARM64.MeasurePath
import RlpProofs.ARM64.EncodeCopyState
import EthLib.Base.Proofs.ByteOrder

namespace Rlp.ARM64
open Crypto.ARM64.Imported

def encodeByteWidthEvents (base sp extent : Addr) : List Rlp.Baseline.Event :=
  [{ measureEvent (base+0x448#64) sp with timingInputs := [extent] },
    measureEvent (base+0x44c#64) sp, measureEvent (base+0x450#64) sp, measureEvent (base+0x454#64) sp]

private def byteWidthTail : List Arm64.Instr :=
  [.addSubShift .W64 .SUB .x5 .xzr .x5 .LSL 0,
   .addSubImm .W64 .ADD .x5 .x5 71 false,
   .bitfield .W64 .UBFM .x5 .x5 3 63]

def encodeByteWidthInstructions : List Arm64.Instr :=
  .dataProc1 .W64 .CLZ .x5 .x4 :: byteWidthTail

set_option maxRecDepth 16384 in
private theorem byteWidthTail_checked : CheckedFragment 0x44c byteWidthTail := by
  simp only [byteWidthTail]
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog state; cases state; exact ⟨rfl, rfl, rfl⟩)
    | decide +kernel

set_option maxRecDepth 16384 in
private theorem encodeByteWidthInstructions_checked : CheckedFragment 0x448 encodeByteWidthInstructions := by
  simp only [encodeByteWidthInstructions, byteWidthTail]
  repeat' first
    | apply CheckedFragment.next
    | apply CheckedFragment.done
    | (intro prog state; cases state; exact ⟨rfl, rfl, rfl⟩)
    | decide +kernel

private theorem widthArith (n : Addr) (long : 56 ≤ n.toNat) :
    (71#64 - BitVec.ofNat 64 (Arm64.countLeadingZeros n)) >>> 3 =
      BitVec.ofNat 64 (EthLib.Base.ByteOrder.byteLength n.toNat) := by
  have nonzero : n.toNat ≠ 0 := by omega
  let w := ((71#64 - BitVec.ofNat 64 (Arm64.countLeadingZeros n)) >>> 3)
  have below : w.toNat + 1 < 2^64 := by
    have limit := w.isLt
    have shifted : w.toNat < 2^61 := by
      rw [show w.toNat = ((71#64 - BitVec.ofNat 64 (Arm64.countLeadingZeros n)) >>> 3).toNat from rfl,
        BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have bound := (71#64 - BitVec.ofNat 64 (Arm64.countLeadingZeros n)).isLt
      omega
    omega
  have size := headerArithmetic_size n
  rw [headerArithmetic, if_neg (by omega : ¬n.toNat < 56),
    if_neg (by omega : ¬n.toNat < 56)] at size
  change (w + 1#64).toNat = _ at size
  rw [BitVec.toNat_add_of_lt (show w.toNat + (1#64).toNat < 2^64 from below)] at size
  apply BitVec.eq_of_toNat_eq
  change w.toNat = _
  rw [EthLib.Base.ByteOrder.byteLength_of_ne_zero nonzero, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have bound := (Nat.log2_lt nonzero).mpr n.isLt; omega)]
  change w.toNat + 1 = _ at size
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- The long byte-string path computes precisely the number of base-256
digits of the payload length using its own CLZ, NEG, ADD and LSR words. -/
theorem encode_byte_width {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x448#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (long : 56 ≤ (s.readReg64 .x4).toNat) :
    let after := executeFragment (program base) s encodeByteWidthInstructions
    ∃ trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 4 ∧
      after.pc = base + 0x458#64 ∧ after.status = .Running ∧ after.mem = s.mem ∧
      after.readReg64 .x5 = BitVec.ofNat 64 (EthLib.Base.ByteOrder.byteLength (s.readReg64 .x4).toNat) ∧
      after.readReg64 .x3 = s.readReg64 .x3 ∧ after.readReg64 .x4 = s.readReg64 .x4 ∧
      after.readReg64 .x11 = s.readReg64 .x11 ∧ CopyKeepsLoop s after ∧ trace = encodeByteWidthEvents base s.sp (s.readReg64 .x4) := by
  have allowed : ∀ inst ∈ encodeByteWidthInstructions, instructionClass inst = true ∧
      (∀ s, dataAccesses inst s = []) ∧ (∀ s, returnsTo inst s ret = false) := by
    intro inst member
    simp only [encodeByteWidthInstructions, byteWidthTail, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨trace, path, count, _, observations⟩ := encodeByteWidthInstructions_checked.trace
    (ret := ret) (by rw [imageBytes_eq]; decide) allowed pc mapped live code
  obtain ⟨_, memory, active, endPC⟩ := encodeByteWidthInstructions_checked.executes pc mapped live
  refine ⟨trace, path, by simpa [encodeByteWidthInstructions, byteWidthTail] using count, endPC, active, memory, ?_, ?_, ?_, ?_, ?_, ?_⟩
  have shiftRight3 (dst source : BitVec 64) :
      Arm64.evalBitfield .W64 .UBFM dst source 3 63 = source >>> 3 := by
    simp (config := {decide := true}) [Arm64.evalBitfield]
  · simpa (config := {decide := true}) [executeFragment, encodeByteWidthInstructions, byteWidthTail, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, addWithCarry64_sub, unsigned_add_result, shiftRight3,
      BitVec.sub_eq_add_neg, BitVec.add_comm, Arm64.Reg.x4, Arm64.Reg.x5]
      using widthArith (s.readReg64 .x4) long
  case refine_5 =>
    refine ⟨?_, ?_, ?_⟩
    case refine_2 => rfl
    case refine_3 => rfl
    intro index lo hi
    have five : index ≠ 5#5 := by
      intro h
      subst index
      change 12 ≤ 5 at lo
      omega
    by_cases zero : index = 31#5 <;>
      simp (config := {decide := true}) [executeFragment, encodeByteWidthInstructions, byteWidthTail, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x11, five, zero] <;> rfl
  case refine_6 =>
    let clz : Arm64.Instr := .dataProc1 .W64 .CLZ .x5 .x4
    let counted := (program base).evalInst clz s
    have countedPC : counted.pc = base+0x44c#64 := by
      change s.pc+4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    have countedSP : counted.sp = s.sp := rfl
    have fields : ∀ i ∈ byteWidthTail, ∀ q, dataAccesses i q = [] ∧ timingInputs i q = [] ∧
        ((program base).evalInst i q).sp = q.sp := by
      intro i h q
      simp only [byteWidthTail, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
    have tail := byteWidthTail_checked.scalar_observations fields countedPC
    rw [observations]
    change (observation clz s :: fragmentObservations (program base) counted byteWidthTail) = _
    rw [tail, countedSP]
    have first : observation clz s = { measureEvent (base+0x448#64) s.sp with timingInputs := [s.readReg64 .x4] } := by
      change { measureEvent s.pc s.sp with timingInputs := [s.readReg64 .x4] } = _
      rw [pc]
    rw [first]
    rfl
  all_goals
    simp (config := {decide := true}) [executeFragment, encodeByteWidthInstructions, byteWidthTail, Arm64.Program.evalInst,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg,
      Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x11]

end Rlp.ARM64
