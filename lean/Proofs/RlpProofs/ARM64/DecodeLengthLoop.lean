import RlpProofs.ARM64.DecodeLength

namespace Rlp.ARM64
open Rlp.Reference Rlp.Layout

/-- Execution of the complete nonempty, at-most-eight-byte length field.
Every iteration reads the current byte and retires five actual instructions. -/
theorem decode_length_loop {P : Addr → Prop} (base ret source : Addr) (input : ByteArray)
    (code : CodeProtected P base)
    (owned : ∀ i, i < input.size → P (source + BitVec.ofNat 64 i))
    (width : Nat) (positive : 0 < width) (small : width ≤ 8) (pos : Nat)
    (bound : pos+width ≤ input.size) (s : Arm64.State)
    (pc : s.pc = base+0x114) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (read : ∀ i, i < input.size → s.mem.canRead (source+BitVec.ofNat 64 i) 1 = true)
    (data : BytesAt s.mem.read8 source 0 input)
    (left : s.readReg64 .x12 = BitVec.ofNat 64 width) (cursor : s.readReg64 .x16 = source+BitVec.ofNat 64 pos) :
    ∃ out trace, ProtectedPrefix P base ret s trace out ∧ trace.length = 5*width ∧ trace = lengthEvents base s.sp source pos width ∧
      out.pc = base+0x128 ∧ out.readReg64 .x13 = readLengthWord input pos width (s.readReg64 .x13) bound ∧
      out.readReg64 .x12 = 0 ∧ out.readReg64 .x16 = source+BitVec.ofNat 64 (pos+width) ∧
      out.mem = s.mem ∧ out.status = .Running ∧ out.sp = s.sp ∧ out.vregs = s.vregs ∧
      ∀ r : BitVec 5, r ∉ [0,12,13,16] → out.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  induction width generalizing pos s with
  | zero => omega
  | succ k ih =>
    have inRange : pos < input.size := by omega
    have load : s.mem.read8 (s.readReg64 .x16) = input[pos].toBitVec := by
      rw [cursor]
      simpa using data ⟨pos,inRange⟩
    obtain ⟨mid, first, step⟩ := decode_length_iteration (ret := ret) pc mapped live code
      (cursor.symm ▸ owned pos inRange) (cursor.symm ▸ read pos inRange) load
    have restCount : mid.readReg64 .x12 = BitVec.ofNat 64 k := by
      rw [step.left,left,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ 1#64
    have nextPtr : mid.readReg64 .x16 = source + BitVec.ofNat 64 (pos + 1) := by
      rw [step.ptr,cursor,BitVec.ofNat_add,BitVec.add_assoc]; rfl
    cases k with
    | zero =>
      have last : s.readReg64 .x12 = 1 := left
      exact ⟨mid,first,step.path,step.count,by simp [lengthEvents,step.events,cursor],by simpa [last] using step.pc,step.acc,restCount,
        nextPtr,step.memory,step.running.trans live,step.sp,step.vectors,step.saved⟩
    | succ n =>
      have notLast : s.readReg64 .x12 ≠ 1 := by
        intro one
        have same := congrArg BitVec.toNat (left.symm.trans one)
        have sizeSmall : n+1+1 < 2^64 := by omega
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt sizeSmall] at same
        change n+1+1 = 1 at same
        omega
      have nextPC := step.pc
      rw [if_neg notLast] at nextPC
      obtain ⟨out,tail,path,length,restEvents,exitPC,value,zero,ptr,mem,status,stack,vectors,kept⟩ :=
        ih (by omega) (by omega) (pos+1) (by omega) mid nextPC
          (step.memory.symm ▸ mapped) (step.running.trans live) (step.memory.symm ▸ read)
          (step.memory.symm ▸ data) restCount nextPtr
      refine ⟨out,first++tail,step.path.append path,by simp [step.count,length]; omega,
        by simpa only [lengthEvents,step.events,cursor,restEvents,step.sp],exitPC,?_,zero,?_,mem.trans step.memory,status,stack.trans step.sp,vectors.trans step.vectors,
        fun r h => (kept r h).trans (step.saved r h)⟩
      · rw [readLengthWord, ← step.acc]
        exact value
      · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ptr

end Rlp.ARM64
