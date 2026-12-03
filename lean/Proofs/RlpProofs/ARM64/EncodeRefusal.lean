import RlpProofs.ARM64.EncodeAdmitted
import RlpProofs.ARM64.EncodeMeasured
import RlpProofs.ARM64.EncodeExitGate

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def EncodeAdmittedBySize (records : Array Record) (bytes : ByteArray) (scratch capacity : Nat) : Prop :=
  scratchSize records.size ≤ scratch ∧ 24+subtreeLength records bytes 0 < wordLimit ∧
    24+subtreeLength records bytes 0 ≤ capacity

instance (records : Array Record) (bytes : ByteArray) (scratch capacity : Nat) :
    Decidable (EncodeAdmittedBySize records bytes scratch capacity) := by
  unfold EncodeAdmittedBySize
  infer_instance

def encodeRefusalEvents (base sp scratch out : Addr) (records : Array Record)
    (bytes : ByteArray) (capacity : Nat) : List Rlp.Baseline.Event :=
  let root := subtreeLength records bytes 0
  [measureEvent (base+0x3b4#64) sp] ++
    if capacity < scratchSize records.size ∨ wordLimit ≤ root then []
    else encodeRootEvents base sp scratch ++
      if wordLimit ≤ root+24 then EncodeExitGate.overflow.events base sp
      else encodeCapacityEvents base sp out ++ EncodeExitGate.capacity.events base sp

private theorem rejected_size {records : Array Record} {bytes : ByteArray} {scratch capacity : Nat}
    {e : Status} (size : rlp_encode_size records bytes scratch = .error e) :
    rlp_encode records bytes scratch capacity = .error e := by simp [rlp_encode,size, bind, Except.bind]

private theorem rejected_capacity {records : Array Record} {bytes : ByteArray}
    {scratch capacity required : Nat} (size : rlp_encode_size records bytes scratch = .ok required)
    (short : capacity < required) :
    rlp_encode records bytes scratch capacity = .error .bufferTooSmall := by
  simp [rlp_encode,size, short, bind, Except.bind]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
/-- Every sizing or capacity refusal reaches the native restore sequence
without touching the output. The exact status also follows the portable
encoder's size and capacity checks. -/
theorem encode_refusal {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {records : Array Record} {bytes : ByteArray} {scratch out : Region}
    (nonempty : 0 < records.size) (reject : ¬EncodeAdmittedBySize records bytes scratch.bytes out.bytes)
    (measured : EncodeSizeMeasureResult scratch records bytes s)
    (pc : s.pc = base + 0x3b4#64) (mapped : (program base).CodeLoaded s.mem)
    (active : s.status = .Running) (code : CodeProtected P base)
    (scratchPtr : s.readReg64 .x21 = scratch.base) (outPtr : s.readReg64 .x22 = out.base)
    (sized : Sized (machineMemory s) out)
    (readRoot : scratchSize records.size ≤ scratch.bytes → s.mem.canRead (scratch.base+8#64) 8 = true)
    (readCapacity : s.mem.canRead out.base 8 = true)
    (scratchLoan : scratchSize records.size ≤ scratch.bytes →
      ∀ i, i < 8 → P (scratch.base+8#64+BitVec.ofNat 64 i))
    (outLoan : ∀ i, i < 8 → P (out.base+BitVec.ofNat 64 i)) :
    ∃ after trace error, ProtectedPrefix P base ret s trace after ∧ trace.length ≤ 9 ∧
      after.pc = base+0x518#64 ∧ after.status = .Running ∧
      (program base).CodeLoaded after.mem ∧ nonvolatile after = nonvolatile s ∧ after.mem = s.mem ∧
      after.sp = s.sp ∧ after.vregs = s.vregs ∧ after.readReg64 .x0 = BitVec.ofNat 64 error.code ∧ rlp_encode records bytes scratch.bytes out.bytes = .error error ∧ trace = encodeRefusalEvents base s.sp scratch.base out.base records bytes scratch.bytes := by
  let root := subtreeLength records bytes 0
  let rejectEarly := s.setPC (base+0x518#64)
  have branch := encode_measure_status (ret := ret) pc mapped active code
  by_cases short : scratch.bytes < scratchSize records.size
  · have status : s.readReg64 .x0 = 1#64 := by
      simpa only [EncodeSizeMeasureResult, if_pos short] using measured
    have nz : s.readReg64 .x0 ≠ 0#64 := status ▸ (by decide : 1#64 ≠ 0#64)
    rw [if_neg nz] at branch
    obtain ⟨event, path, eventEq⟩ := branch
    have size : rlp_encode_size records bytes scratch.bytes = .error .bufferTooSmall := by
      simp [rlp_encode_size, rlp_measure, short, bind, Except.bind]
    refine ⟨rejectEarly, [event], .bufferTooSmall, path, by simp, rfl, active, mapped,
      rfl, rfl, rfl, rfl, status, rejected_size size, ?_⟩
    simp [eventEq, pc, encodeRefusalEvents, short]
  · have enough := Nat.le_of_not_gt short
    have size := encode_size_exact records bytes scratch.bytes enough
    change rlp_encode_size records bytes scratch.bytes =
      (if wordLimit ≤ 24+root then .error .lengthOverflow else .ok (24+root)) at size
    by_cases overflow : wordLimit ≤ root
    · have status : s.readReg64 .x0 = 7#64 := by
        have rootOverflow : wordLimit ≤ subtreeLength records bytes 0 := overflow
        simpa only [EncodeSizeMeasureResult, if_neg short, if_pos rootOverflow] using measured
      have nz : s.readReg64 .x0 ≠ 0#64 := status ▸ (by decide : 7#64 ≠ 0#64)
      rw [if_neg nz] at branch
      obtain ⟨event, path, eventEq⟩ := branch
      rw [if_pos (by omega : wordLimit ≤ 24+root)] at size
      refine ⟨rejectEarly, [event], .lengthOverflow, path, by simp, rfl, active, mapped,
        rfl, rfl, rfl, rfl, status, rejected_size size, ?_⟩
      simp [eventEq, pc, encodeRefusalEvents, show wordLimit ≤ subtreeLength records bytes 0 from overflow]
    · have ok : s.readReg64 .x0 = 0#64 ∧ ScratchSuffix s.mem scratch records bytes 0 := by
        have noOverflow : ¬wordLimit ≤ subtreeLength records bytes 0 := overflow
        simpa only [EncodeSizeMeasureResult, if_neg short, if_neg noOverflow] using measured
      have word : WordAt (machineMemory s) scratch.base 8 root := by
        simpa only [Nat.mul_zero,Nat.add_zero] using ok.2 0 (Nat.le_refl _) nonempty
      rw [if_pos ok.1] at branch
      obtain ⟨event, lead, eventEq⟩ := branch
      let start := s.setPC (base+0x3b8#64)
      obtain ⟨checked, head, checkedRoot, headCount, rootPC, rootLive, rootMem, rootSP, rootTotal, _, keptOut, rootKept, rootVectors, rootEvents⟩ :=
        encode_root_check (s := start) (ret := ret) rfl mapped active code scratchPtr word (readRoot enough) (scratchLoan enough)
      by_cases carry : wordLimit ≤ root+24
      · have atGate : checked.pc = base+0x514#64 := by rw [rootPC, if_pos carry]
        obtain ⟨exit, publish, count, status, memory, finished, done, publishEvents⟩ :=
          EncodeExitGate.overflow.retire (ret := ret) atGate (rootMem.symm ▸ mapped) rootLive code
        rw [if_pos (by omega : wordLimit ≤ 24+root)] at size
        refine ⟨_, _, .lengthOverflow, (lead.append checkedRoot).append publish, ?_, done, finished,
          (memory.trans rootMem).symm ▸ mapped, ?_, memory.trans rootMem, rootSP, rootVectors, status, rejected_size size, ?_⟩
        · simp only [List.length_append, List.length_singleton, headCount, count]; decide
        · have same (q : Arm64.State) :
              nonvolatile ((q.writeReg64 .x0 7#64).setPC (base+0x518#64)) = nonvolatile q := by
            have onlyPC : nonvolatile ((q.writeReg64 .x0 7#64).setPC (base+0x518#64)) =
                nonvolatile (q.writeReg64 .x0 7#64) := by rfl
            exact onlyPC.trans (nv_write_gpr _ 0 _ (by decide))
          exact (same checked).trans rootKept
        · simp only [encodeRefusalEvents, show ¬wordLimit ≤ subtreeLength records bytes 0 from overflow,
            short, or_self, if_false, show wordLimit ≤ subtreeLength records bytes 0+24 from carry, if_true]
          rw [eventEq, rootEvents, publishEvents, rootSP, pc]
          rfl
      · have fit := Nat.lt_of_not_ge carry
        have shortOut : out.bytes < root+24 := by
          by_contra! enoughOut
          exact reject ⟨enough,by omega,by omega⟩
        have atCapacity : checked.pc = base+0x3c4#64 := by rw [rootPC, if_neg carry]
        have currentSized : Sized (machineMemory checked) out := by
          rw [show machineMemory checked = machineMemory s from congrArg Arm64.Memory.read8 rootMem]
          exact sized
        obtain ⟨beforeGate, gateTrace, gate, gateCount, ready, live, same, capacitySP, kept, capacityVectors, _, capacityEvents⟩ :=
          encode_capacity_branch (ret := ret) atCapacity (rootMem.symm ▸ mapped) rootLive code
            (keptOut.trans outPtr) rootTotal fit currentSized (rootMem.symm ▸ readCapacity) outLoan
        have toExit : beforeGate.pc = base+0x50c#64 := by rw [ready, if_pos shortOut]
        have mem : beforeGate.mem = s.mem := same.trans rootMem
        obtain ⟨exit, publish, count, status, memory, finished, done, publishEvents⟩ :=
          EncodeExitGate.capacity.retire (ret := ret) toExit (mem.symm ▸ mapped) live code
        rw [if_neg (by omega : ¬wordLimit ≤ 24+root)] at size
        refine ⟨_, _, .bufferTooSmall, ((lead.append checkedRoot).append gate).append publish, ?_, done, finished,
          (memory.trans mem).symm ▸ mapped, ?_, memory.trans mem, capacitySP.trans rootSP, capacityVectors.trans rootVectors, status, rejected_capacity size (by omega), ?_⟩
        · simp only [List.length_append, List.length_singleton, headCount, gateCount, count]; decide
        · have sameRegs (q : Arm64.State) :
              nonvolatile ((q.writeReg64 .x0 1#64).setPC (base+0x518#64)) = nonvolatile q := by
            have onlyPC : nonvolatile ((q.writeReg64 .x0 1#64).setPC (base+0x518#64)) =
                nonvolatile (q.writeReg64 .x0 1#64) := by rfl
            exact onlyPC.trans (nv_write_gpr _ 0 _ (by decide))
          exact (sameRegs beforeGate).trans (kept.trans rootKept)
        · simp only [encodeRefusalEvents, show ¬wordLimit ≤ subtreeLength records bytes 0 from overflow,
            short, or_self, if_false, show ¬wordLimit ≤ subtreeLength records bytes 0+24 from carry]
          rw [eventEq, rootEvents, publishEvents, capacitySP, capacityEvents, rootSP, pc]
          simp only [List.append_assoc] <;> rfl

end Rlp.ARM64
