import RlpProofs.ARM64.DecodeScalar

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- A fetched offset load of one ABI word, with the precise initialized
read range in its observed trace. -/
theorem encode_offset_word {P : Addr → Prop} {base ret : Addr} {s : Arm64.State} {off : Nat}
    (dst src : BitVec 5) (offset : Addr) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (inside : off + 4 ≤ imageBytes)
    (decoded : imageInstruction off = some (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) offset)))
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (read : s.mem.canRead (s.readReg64 (.gpr src) + offset) 8 = true)
    (owns : ∀ i, i < 8 → P (s.readReg64 (.gpr src) + offset + BitVec.ofNat 64 i)) :
    let addr := s.readReg64 (.gpr src) + offset
    ProtectedPrefix P base ret s [measureEvent s.pc s.sp (measureByteRange addr 8)]
      (readWordResult s dst src offset) := by
  let addr := s.readReg64 (.gpr src) + offset
  let inst := Arm64.Instr.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) offset)
  have small : off < 2^64 := by rw [imageBytes_eq] at inside; omega
  have step := readWord_step small decoded pc mapped running read
  have access : ProtectedAccesses P inst s := by
    simpa [ProtectedAccesses, inst, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes] using owns
  have check := ProtectedRetirement.of_step (s := s) (t := readWordResult s dst src offset)
    small decoded pc mapped running (by exact running) step rfl (fetch_protected code inside pc) access
  have event : observation inst s = measureEvent s.pc s.sp (measureByteRange addr 8) := by
    simp [inst, observation, dataAccesses, Arm64.evalAddrMode, Arm64.MemWidth.bytes,
      timingInputs, measureEvent, addr]
    exact ⟨rfl, rfl⟩
  change ProtectedPrefix P base ret s [measureEvent s.pc s.sp (measureByteRange addr 8)] _
  rw [← event]
  exact .next check rfl (.empty _)

end Rlp.ARM64
