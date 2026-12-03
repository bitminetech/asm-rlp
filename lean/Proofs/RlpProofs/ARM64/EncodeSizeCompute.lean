import RlpProofs.ARM64.EncodeSizeBody
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

private theorem nv_setpc (s : Arm64.State) (pc : Addr) :
    nonvolatile (s.setPC pc) = nonvolatile s := by cases s; rfl

private theorem nv_setmem (s : Arm64.State) (m : Arm64.Memory) :
    nonvolatile (s.setMem m) = nonvolatile s := by cases s; rfl

private theorem vectors_setmem_advance (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).advancePC.vregs = s.vregs := by cases s; rfl

/-- Control after a failed nested measurement goes straight to the epilogue,
preserving the status and every memory byte. -/
theorem encode_size_skip_result {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x368) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (failure : s.readReg64 .x0 ≠ 0#64) :
    ∃ event, ProtectedPrefix P base ret s [event] (s.setPC (base + 0x37c)) ∧
      event = measureEvent s.pc s.sp := by
  simpa only [if_neg failure] using encode_size_measure_status (ret := ret) pc mapped live code

set_option maxRecDepth 4096 in
/-- After a successful measurement, the actual load, carry check, and output
store serialize the measured root length plus the byte-list header. -/
theorem encode_size_compute_success {P : Addr → Prop} {base ret scratch output : Addr}
    {s : Arm64.State} {root : Nat}
    (pc : s.pc = base + 0x368) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (ok : s.readReg64 .x0 = 0#64) (scratchPtr : s.readReg64 .x19 = scratch)
    (outPtr : s.readReg64 .x20 = output)
    (word : WordAt (machineMemory s) scratch 8 root)
    (fits : root + 24 < wordLimit)
    (readable : s.mem.canRead (scratch + 8) 8 = true)
    (writable : s.mem.canWrite output 8 = true)
    (slot : ∀ lane, lane < 8 → P (scratch + 8 + BitVec.ofNat 64 lane))
    (grant : ∀ lane, lane < 8 → P (output + BitVec.ofNat 64 lane)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 5 ∧
      after.pc = base + 0x37c ∧ after.status = .Running ∧ after.sp = s.sp ∧
      after.readReg64 .x0 = 0#64 ∧ after.mem = s.mem.write64 output (BitVec.ofNat 64 (root + 24)) ∧
      WordAt (machineMemory after) output 0 (root + 24) ∧
      nonvolatile after = nonvolatile s ∧ after.vregs = s.vregs ∧
      trace = encodeSizeCheckEvents base s.sp scratch ++ [encodeSizeStore (base + 0x378#64) s.sp output] := by
  let check := s.setPC (base + 0x36c)
  have path : ∃ e, ProtectedPrefix P base ret s [e] check ∧ e = measureEvent s.pc s.sp := by
    simpa only [if_pos ok] using encode_size_measure_status (ret := ret) pc mapped live code
  obtain ⟨e, branch, statusEvent⟩ := path
  have checkPC : check.pc = base + 0x36c := by simp only [check, Arm64.State.setPC]
  obtain ⟨rootState, fetch, load, rootAt, rootValue, rootMem, rootSP, rootLive, _, _, rootExact, fetchEvent⟩ :=
    encode_size_read_root (state := check) (ret := ret) checkPC mapped live code
      scratchPtr word readable slot
  obtain ⟨sum, _, mem, active, sp, vectors, regs, next, checkedTrace⟩ :=
    CarrySite.sizeBuffer.step_with_vectors rootAt (rootMem.symm ▸ mapped) rootLive
  obtain ⟨carry, add, two, _, carryEvents⟩ := checkedTrace (ret := ret) code
  have right : (CarrySite.sizeBuffer.right rootState).toNat = 24 := rfl
  have left : (rootState.readReg64 .x9).toNat = root := by
    rw [rootValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold wordLimit at fits; omega)]
  have atStore : sum.pc = base + 0x378 := by
    rw [next]
    change (if 2^64 ≤ (rootState.readReg64 .x9).toNat + (CarrySite.sizeBuffer.right rootState).toNat
      then _ else _) = _
    rw [left, right, if_neg (by unfold wordLimit at fits; omega)]
    rfl
  have readSum (i : BitVec 5) :
      sum.readReg64 (.gpr i) = (rootState.writeReg64 .x9
        (rootState.readReg64 .x9 + 24#64)).readReg64 (.gpr i) := by
    simp only [Arm64.State.readReg64, CarrySite.destination, CarrySite.leftRegister, CarrySite.right] at regs ⊢
    rw [regs]
    rfl
  have sumValue : sum.readReg64 .x9 = BitVec.ofNat 64 (root+24) := by
    rw [show sum.readReg64 .x9 = _ from readSum 9]
    simp [rootValue, ← BitVec.ofNat_add]
  have preservedOut : sum.readReg64 .x20 = output := by
    rw [show sum.readReg64 .x20 = _ from readSum 20]
    simpa (config := {decide := true}) [rootExact, readWordResult, check, Arm64.Reg.x20, Arm64.Reg.x9]
      using outPtr
  have preservedCode : sum.readReg64 .x0 = 0#64 := by
    rw [show sum.readReg64 .x0 = _ from readSum 0]
    simpa (config := {decide := true}) [rootExact, readWordResult, check, Arm64.Reg.x0, Arm64.Reg.x9]
      using ok
  have sameMem : sum.mem = s.mem := mem.trans rootMem
  obtain ⟨stored, write, done, bytes, _, _, storeEvent⟩ := encode_size_write_result (ret := ret)
    atStore (sameMem.symm ▸ mapped) active code preservedOut sumValue fits (sameMem.symm ▸ writable) grant
  have preserved : nonvolatile sum = nonvolatile s := by
    calc
      nonvolatile sum = nonvolatile (rootState.writeReg64 .x9 (rootState.readReg64 .x9 + 24#64)) :=
        funext fun i => readSum (BitVec.ofNat 5 (18 + i.val))
      _ = nonvolatile rootState := nv_write_gpr _ 9 _ (by decide)
      _ = nonvolatile s := by
        rw [rootExact]
        simp [check, readWordResult, nv_setpc]
  have rootVectors : rootState.vregs = s.vregs := by rw [rootExact]; rfl
  refine ⟨_, _, ((branch.append load).append add).append write, by simp [two], done, active,
    sp.trans rootSP, preservedCode, congrArg (fun m => m.write64 output (BitVec.ofNat 64 (root+24))) sameMem,
    bytes, by rw [nv_advance, nv_setmem]; exact preserved,
    (vectors_setmem_advance sum _).trans (vectors.trans rootVectors), ?_⟩
  rw [statusEvent, pc, fetchEvent, carryEvents, storeEvent, sp.trans rootSP, rootSP] <;> rfl

set_option maxRecDepth 4096 in
/-- If the measured root plus the header does not fit, the actual carry branch
returns status 7 and leaves the output byte-for-byte unchanged. -/
theorem encode_size_compute_overflow {P : Addr → Prop} {base ret scratch : Addr}
    {s : Arm64.State} {root : Nat}
    (pc : s.pc = base + 0x368) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (ok : s.readReg64 .x0 = 0#64) (scratchPtr : s.readReg64 .x19 = scratch)
    (word : WordAt (machineMemory s) scratch 8 root)
    (rootFits : root < wordLimit) (over : wordLimit ≤ root + 24)
    (readable : s.mem.canRead (scratch + 8) 8 = true)
    (slot : ∀ lane, lane < 8 → P (scratch + 8 + BitVec.ofNat 64 lane)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 6 ∧
      after.pc = base + 0x37c ∧ after.status = .Running ∧ after.sp = s.sp ∧
      after.readReg64 .x0 = 7#64 ∧ after.mem = s.mem ∧
      nonvolatile after = nonvolatile s ∧ after.vregs = s.vregs ∧
      trace = encodeSizeCheckEvents base s.sp scratch ++
        [measureEvent (base + 0x388#64) s.sp, measureEvent (base + 0x38c#64) s.sp] := by
  let check := s.setPC (base + 0x36c)
  have path : ∃ e, ProtectedPrefix P base ret s [e] check ∧ e = measureEvent s.pc s.sp := by
    simpa only [if_pos ok] using encode_size_measure_status (ret := ret) pc mapped live code
  obtain ⟨e, branch, statusEvent⟩ := path
  have checkPC : check.pc = base + 0x36c := by simp only [check, Arm64.State.setPC]
  obtain ⟨rootState, fetch, load, rootAt, rootValue, rootMem, rootSP, rootLive, _, _, rootExact, fetchEvent⟩ :=
    encode_size_read_root (state := check) (ret := ret) checkPC mapped live code
      scratchPtr word readable slot
  obtain ⟨sum, _, mem, active, sp, vectors, regs, next, checkedTrace⟩ :=
    CarrySite.sizeBuffer.step_with_vectors rootAt (rootMem.symm ▸ mapped) rootLive
  obtain ⟨carry, add, two, _, carryEvents⟩ := checkedTrace (ret := ret) code
  have right : (CarrySite.sizeBuffer.right rootState).toNat = 24 := rfl
  have left : (rootState.readReg64 .x9).toNat = root := by
    rw [rootValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show root < 2^64 from rootFits)]
  have atOverflow : sum.pc = base + 0x388 := by
    rw [next]
    change (if 2^64 ≤ (rootState.readReg64 .x9).toNat + (CarrySite.sizeBuffer.right rootState).toNat
      then _ else _) = _
    rw [left, right, if_pos (show 2^64 ≤ root + 24 from over)]
    rfl
  have sameMem : sum.mem = s.mem := mem.trans rootMem
  obtain ⟨after, tail, fail, tailCount, pcDone, status, unchanged, stack, running, _, finish, overflowEvents⟩ :=
    encode_size_overflow_route (ret := ret) atOverflow (sameMem.symm ▸ mapped) active code
  have preserved : nonvolatile sum = nonvolatile s := by
    have regEq : nonvolatile sum =
          nonvolatile (rootState.writeReg64 .x9 (rootState.readReg64 .x9 + 24#64)) := by
      funext i
      unfold nonvolatile
      simp only [Arm64.State.readReg64, CarrySite.destination, CarrySite.leftRegister, CarrySite.right] at regs ⊢
      rw [regs]
      rfl
    calc
      nonvolatile sum = nonvolatile (rootState.writeReg64 .x9 (rootState.readReg64 .x9 + 24#64)) := regEq
      _ = nonvolatile rootState := nv_write_gpr _ 9 _ (by decide)
      _ = nonvolatile s := by rw [rootExact]; simp [check, readWordResult, nv_setpc]
  have finalPreserved : nonvolatile after = nonvolatile s := by
    rw [finish, nv_setpc, nv_advance]
    exact (nv_write_gpr sum 0 7 (by decide)).trans preserved
  have rootVectors : rootState.vregs = s.vregs := by rw [rootExact]; rfl
  have finalVectors : after.vregs = s.vregs := by
    rw [finish]
    exact vectors.trans rootVectors
  refine ⟨_, _, ((branch.append load).append add).append fail, by simp [tailCount, two],
    pcDone, running, stack.trans (sp.trans rootSP), status, unchanged.trans sameMem,
    finalPreserved, finalVectors, ?_⟩
  rw [statusEvent, pc, fetchEvent, carryEvents, overflowEvents, sp.trans rootSP, rootSP] <;> rfl

end Rlp.ARM64
