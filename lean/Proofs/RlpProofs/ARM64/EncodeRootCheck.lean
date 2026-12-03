import RlpProofs.ARM64.EncodeGuard
import RlpProofs.ARM64.EncodeCapacity

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

def encodeRootEvents (base sp scratch : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3b8#64) sp (measureByteRange (scratch+8#64) 8),
    measureEvent (base+0x3bc#64) sp, measureEvent (base+0x3c0#64) sp]

set_option maxRecDepth 16384 in
/-- The actual root word is loaded before the carry guard. The native
success path computes a representable total and reaches the output-capacity test. -/
theorem encode_root_check {P : Addr → Prop} {base ret scratch : Addr} {s : Arm64.State} {root : Nat}
    (pc : s.pc = base + 0x3b8#64) (mapped : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (slotArg : s.readReg64 .x21 = scratch)
    (word : WordAt (machineMemory s) scratch 8 root)
    (read : s.mem.canRead (scratch+8#64) 8 = true)
    (own : ∀ i, i < 8 → P (scratch+8#64+BitVec.ofNat 64 i)) :
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 3 ∧
      after.pc = (if wordLimit ≤ root+24 then base+0x514#64 else base+0x3c4#64) ∧
      after.status = .Running ∧ after.mem = s.mem ∧ after.sp = s.sp ∧
      after.readReg64 .x10 = BitVec.ofNat 64 (root+24) ∧
      after.readReg64 .x9 = BitVec.ofNat 64 root ∧
      after.readReg64 .x22 = s.readReg64 .x22 ∧ nonvolatile after = nonvolatile s ∧ after.vregs = s.vregs ∧ trace = encodeRootEvents base s.sp scratch := by
  obtain ⟨loaded, event, load, atCarry, rootWord, sameMem, sameSP, active, _, _, equal, loadEvents⟩ :=
    encode_read_root (ret := ret) pc mapped live code slotArg word read own
  obtain ⟨result, _, mem, running, stack, vectors, regs, next, scalar⟩ :=
    CarrySite.encodeBuffer.step_with_vectors atCarry (sameMem.symm ▸ mapped) active
  obtain ⟨guards, path, count, _, carryEvents⟩ := scalar (ret := ret) code
  have rootNat : (loaded.readReg64 .x9).toNat = root := by
    rw [rootWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show root < 2^64 from word.1)]
  have pc' : result.pc = (if wordLimit ≤ root+24 then base+0x514#64 else base+0x3c4#64) := by
    change result.pc = _
    rw [next]
    change (if 2^64 ≤ (loaded.readReg64 .x9).toNat + 24 then _ else _) = _
    rw [rootNat]
    rfl
  have readAdd (i : BitVec 5) :
      result.readReg64 (.gpr i) = (loaded.writeReg64 .x10
        (loaded.readReg64 .x9 + 24#64)).readReg64 (.gpr i) := by
    simp only [Arm64.State.readReg64, CarrySite.destination, CarrySite.leftRegister, CarrySite.right] at regs ⊢
    rw [regs]
    rfl
  have size : result.readReg64 .x10 = BitVec.ofNat 64 (root+24) := by
    rw [show result.readReg64 .x10 = _ from readAdd 10]
    simp [Arm64.Reg.x10, rootWord, ← BitVec.ofNat_add]
  have keepRoot : result.readReg64 .x9 = BitVec.ofNat 64 root := by
    rw [show result.readReg64 .x9 = _ from readAdd 9]
    simp [Arm64.Reg.x9, Arm64.Reg.x10, rootWord]
  have keepBuffer : result.readReg64 .x22 = s.readReg64 .x22 := by
    rw [show result.readReg64 .x22 = _ from readAdd 22, equal]
    simp [readWordResult, Arm64.Reg.x22, Arm64.Reg.x9, Arm64.Reg.x10]
  have preserve : nonvolatile result = nonvolatile s := by
    calc
      nonvolatile result = nonvolatile (loaded.writeReg64 .x10 (loaded.readReg64 .x9 + 24#64)) :=
        funext fun i => readAdd (BitVec.ofNat 5 (18+i.val))
      _ = nonvolatile loaded := nv_write_gpr _ 10 _ (by decide)
      _ = nonvolatile s := by
        rw [equal]
        unfold readWordResult
        rw [nv_advance]
        exact nv_write_gpr _ 9 _ (by decide)
  refine ⟨result, _, load.append path, by simp [count], pc', running, mem.trans sameMem,
    stack.trans sameSP, size, keepRoot, keepBuffer, preserve, ?_, ?_⟩
  · have unchanged : loaded.vregs = s.vregs := by rw [equal]; rfl
    exact vectors.trans unchanged
  · rw [loadEvents, carryEvents, sameSP, pc]
    rfl

end Rlp.ARM64
