import RlpProofs.ARM64.EncodeByteDelta

namespace Rlp.ARM64
open Rlp.Layout Crypto.ARM64.Imported
open Crypto.Baseline (Region)

set_option maxRecDepth 16384 in
/-- Run both physical copy phases on a borrowed byte-string slice and
identify the resulting output with the corresponding portable payload. -/
theorem encode_copy_payload {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    {src dst : Region} {bytes : ByteArray} {dataOffset itemOffset destOffset n : Nat}
    (loan : CopyLoan P src dst (dataOffset+itemOffset) destOffset n s)
    (layout : ByteListAt (machineMemory s) src dataOffset bytes)
    (fits : itemOffset+n ≤ bytes.size)
    (pc : s.pc = base + 0x474#64) (mapped : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base) :
    ∃ final trace, ProtectedPrefix P base ret s trace final ∧ trace.length ≤ 5*n+3 ∧
      final.pc = base + 0x4fc#64 ∧ final.status = .Running ∧
      (program base).CodeLoaded final.mem ∧ final.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n ∧
      CopyKeepsLoop s final ∧
      ByteDelta s.mem final.mem (s.readReg64 .x11) (bytes.extract itemOffset (itemOffset+n)) ∧
      (∀ addr n, final.mem.canWrite addr n = s.mem.canWrite addr n) ∧
      (∀ addr n, s.mem.canRead addr n = true → final.mem.canRead addr n = true) ∧
      trace = encodeCopyEvents base s.sp (s.readReg64 .x3) (s.readReg64 .x11) n := by
  obtain ⟨final, trace, path, length, done, live, loaded, advanced, copied, _, _, _, keeps, writePerms, readPerms, observations⟩ :=
    encode_copy_loop (ret := ret) loan pc mapped running code
  have delta : CopyRange s.mem final.mem
      (src.base + BitVec.ofNat 64 (dataOffset + itemOffset)) (dst.base + BitVec.ofNat 64 destOffset) n := by
    have physical := copied
    rw [loan.sourceArg, loan.destArg] at physical
    exact physical
  have payload := delta.payload layout.2 fits
  refine ⟨final, trace, path, length, done, live, loaded, ?_, keeps, ⟨?_, ?_⟩, writePerms, readPerms, observations⟩
  · rw [advanced.destArg, loan.destArg, BitVec.ofNat_add, BitVec.add_assoc]
  · intro i
    have value := payload i
    change final.mem.read8 (dst.base + BitVec.ofNat 64 (destOffset + i.val)) = _ at value
    change final.mem.read8 (s.readReg64 .x11 + BitVec.ofNat 64 (0 + i.val)) = _
    rw [loan.destArg, Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact value
  · intro addr outside
    apply copied.untouched
    intro i h
    exact outside i (by rw [ByteArray.size_extract, Nat.min_eq_left fits]; omega)

end Rlp.ARM64
