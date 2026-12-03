import RlpProofs.ARM64.EncodeRootCheck
import RlpProofs.ARM64.EncodeHeaderStore

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)

def encodeAdmissionEvents (base sp scratch out : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3b4#64) sp] ++ encodeRootEvents base sp scratch ++
    encodeCapacityEvents base sp out ++ encodeHeaderEvents base sp out

set_option maxRecDepth 16384 in
/-- After a successful measured root, the linked guards check carry and
capacity before publishing the two canonical byte-list header words. -/
theorem encode_admitted_prefix {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {scratch out : Region} {root : Nat}
    (pc : s.pc = base + 0x3b4#64) (mapped : (program base).CodeLoaded s.mem)
    (active : s.status = .Running) (code : CodeProtected P base)
    (status : s.readReg64 .x0 = 0#64)
    (scratchPtr : s.readReg64 .x21 = scratch.base) (outPtr : s.readReg64 .x22 = out.base)
    (rootWord : WordAt (machineMemory s) scratch.base 8 root)
    (fits : root+24 < wordLimit) (room : root+24 ≤ out.bytes)
    (sized : Sized (machineMemory s) out)
    (readRoot : s.mem.canRead (scratch.base+8#64) 8 = true)
    (readCapacity : s.mem.canRead out.base 8 = true)
    (writeOffset : s.mem.canWrite (out.base+8#64) 8 = true)
    (writeLength : s.mem.canWrite (out.base+16#64) 8 = true)
    (scratchLoan : ∀ i, i < 8 → P (scratch.base+8#64+BitVec.ofNat 64 i))
    (outLoan : ∀ i, i < 8 → P (out.base+BitVec.ofNat 64 i))
    (headers : ∀ i, 8 ≤ i → i < 24 → P (out.base+BitVec.ofNat 64 i)) :
    ∃ ready trace, ProtectedPrefix P base ret s trace ready ∧ trace.length = 9 ∧
      ready.pc = base+0x3d8#64 ∧ ready.status = .Running ∧
      (program base).CodeLoaded ready.mem ∧ nonvolatile ready = nonvolatile s ∧
      ready.mem = writePair s.mem (out.base+8#64) 24#64 (BitVec.ofNat 64 root) ∧
      WordAt (machineMemory ready) out.base 8 24 ∧ WordAt (machineMemory ready) out.base 16 root ∧
      ready.sp = s.sp ∧ ready.vregs = s.vregs ∧ trace = encodeAdmissionEvents base s.sp scratch.base out.base := by
  let checked := s.setPC (base+0x3b8#64)
  have choose := encode_measure_status (ret := ret) pc mapped active code
  rw [if_pos status] at choose
  obtain ⟨event, statusPath, statusEvents⟩ := choose
  obtain ⟨checkedRoot, headTrace, head, count, rootPC, rootLive, rootMem, rootSP, rootRequired, length, outReg, rootRegs, rootVectors, rootEvents⟩ :=
    encode_root_check (s := checked) (ret := ret) rfl mapped active code scratchPtr rootWord readRoot scratchLoan
  have atCapacity : checkedRoot.pc = base + 0x3c4#64 := by
    rw [rootPC, if_neg (by omega : ¬wordLimit ≤ root+24)]
  have keptOut : checkedRoot.readReg64 .x22 = out.base := outReg.trans outPtr
  have checkedSized : Sized (machineMemory checkedRoot) out := by
    rw [show machineMemory checkedRoot = machineMemory s from congrArg Arm64.Memory.read8 rootMem]
    exact sized
  obtain ⟨enough, checkTrace, gate, compareCount, next, live, untouched, bufferSP, regs, bufferVectors, actualRoot, capacityEvents⟩ :=
    encode_capacity_branch (ret := ret) atCapacity (rootMem.symm ▸ mapped) rootLive code keptOut
      rootRequired fits checkedSized (rootMem.symm ▸ readCapacity) outLoan
  have atHeaders : enough.pc = base + 0x3d0#64 := by
    rw [next, if_neg (by omega : ¬out.bytes < root+24)]
  have stillBuffer : enough.readReg64 .x22 = out.base :=
    (congrFun regs ⟨4, by decide⟩).trans keptOut
  have stillRoot : enough.readReg64 .x9 = BitVec.ofNat 64 root := actualRoot.trans length
  have initial : enough.mem = s.mem := untouched.trans rootMem
  obtain ⟨ready, tail, store, tailCount, done, readyStatus, changed, codeLoaded, offset, len, earlier, stack, vectors, headerEvents⟩ :=
    encode_output_header_store (ret := ret) atHeaders (initial.symm ▸ mapped) live code
      stillBuffer stillRoot (by omega) (initial.symm ▸ writeOffset) (initial.symm ▸ writeLength) headers
  refine ⟨ready, _, (((statusPath.append head).append gate).append store), ?_, done, readyStatus, codeLoaded,
    earlier.trans (regs.trans rootRegs), ?_, offset, len,
    stack.trans (bufferSP.trans rootSP), vectors.trans (bufferVectors.trans rootVectors), ?_⟩
  · simp only [List.length_append, List.length_singleton, count, compareCount, tailCount]
  · exact changed.trans (congrArg (fun m => writePair m (out.base+8#64) 24#64 (BitVec.ofNat 64 root)) initial)
  · rw [statusEvents, rootEvents, capacityEvents, headerEvents, bufferSP, rootSP, pc]
    rfl

end Rlp.ARM64
