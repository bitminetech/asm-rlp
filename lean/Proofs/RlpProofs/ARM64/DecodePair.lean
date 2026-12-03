import RlpProofs.ARM64.MeasurePath
import Proofs.ARM64.ImportedFetchMemory

namespace Rlp.ARM64
open Crypto.ARM64.Imported
open Rlp.Baseline (Event)

set_option maxRecDepth 16384

/-- The two lanes of a decoder STP are written in architectural order. -/
def writePair (m : Arm64.Memory) (ptr lo hi : Addr) : Arm64.Memory :=
  (m.write64 ptr lo).write64 (ptr+8) hi

def pairStoreEvent (pc sp ptr : Addr) : Event :=
  { measureEvent pc sp with writes := measureByteRange ptr 8 ++ measureByteRange (ptr+8) 8 }

/-- A fetched STP in the decoder writes exactly the two recorded words. The
code remains loaded and all register, stack and permission fields survive. -/
theorem decode_pair_store {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (lo hi ptr : BitVec 5) (disp : Addr) (inside : off+4 ≤ imageBytes)
    (site : imageInstruction off = some (.stp .W64 (.gpr lo) (.gpr hi) (.Offset (.gpr ptr) disp)))
    (pc : s.pc = base+BitVec.ofNat 64 off) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (writable : ∀ shift ∈ [0,8], s.mem.canWrite ((s.readReg64 (.gpr ptr)+disp)+shift) 8 = true)
    (protectedBytes : ∀ shift ∈ [0,8], ∀ lane, lane < 8 →
      P (((s.readReg64 (.gpr ptr)+disp)+shift)+BitVec.ofNat 64 lane)) :
    let addr := s.readReg64 (.gpr ptr)+disp
    let m := writePair s.mem addr (s.readReg64 (.gpr lo)) (s.readReg64 (.gpr hi))
    ProtectedPrefix P base ret s [pairStoreEvent s.pc s.sp addr] (s.setMem m).advancePC ∧
      (program base).CodeLoaded m := by
  let addr := s.readReg64 (.gpr ptr)+disp
  let i := Arm64.Instr.stp .W64 (.gpr lo) (.gpr hi) (.Offset (.gpr ptr) disp)
  have small : imageBytes < 2^64 := by decide
  have first : s.mem.canWrite addr 8 = true := by simpa [addr] using writable 0 (by simp)
  have second : s.mem.canWrite (addr+8) 8 = true := writable 8 (by simp)
  let m := writePair s.mem addr (s.readReg64 (.gpr lo)) (s.readReg64 (.gpr hi))
  let out := (s.setMem m).advancePC
  have step : Arm64.Step (program base) s out := by
    have actual := step_loaded (by omega) site pc mapped live
    have w0 : s.mem.canWrite (s.readReg64 (.gpr ptr)+disp) 8 = true := first
    have w1 : s.mem.canWrite (s.readReg64 (.gpr ptr)+disp+8#64) 8 = true := second
    simpa [out,m,addr,writePair,Arm64.Program.evalInst,Arm64.execInstWithSvc,Arm64.execStp,
      Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,
      Arm64.MemWidth.bytes,Arm64.Memory.writeSized,Arm64.State.readReg,w0,w1] using actual
  have protect : ProtectedAccesses P i s := by
    intro access member lane bound
    simp [i,dataAccesses,Arm64.evalAddrMode,Arm64.MemWidth.bytes] at member
    rcases member with rfl | rfl
    · simpa [addr] using protectedBytes 0 (by simp) lane bound
    · exact protectedBytes 8 (by simp) lane bound
  have checked := ProtectedRetirement.of_step (s := s) (t := out) (by omega) site pc mapped live live
    step rfl (fetch_protected code inside pc) protect
  have path : ProtectedPrefix P base ret s [observation i s] out := .next checked rfl (.empty _)
  have event : observation i s = pairStoreEvent s.pc s.sp addr := by
    simp [i,observation,dataAccesses,Arm64.evalAddrMode,Arm64.MemWidth.bytes,pairStoreEvent,
      measureEvent,measureByteRange,addr,timingInputs]
    exact ⟨rfl,rfl⟩
  rw [event] at path
  refine ⟨path,?_⟩
  have kept := codeLoaded_writeSized mapped .X64 addr (s.readReg64 (.gpr lo)) first
  exact codeLoaded_writeSized kept .X64 (addr+8) (s.readReg64 (.gpr hi)) (by
    simpa [Arm64.Memory.writeSized] using second)

end Rlp.ARM64
