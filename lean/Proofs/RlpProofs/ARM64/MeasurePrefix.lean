import RlpProofs.ARM64.MeasureTraceHeader
import RlpProofs.ARM64.Overflow
import RlpReference.Types

namespace Rlp.ARM64

open Rlp.Reference Crypto.ARM64.Imported

def HeaderSite.guard : HeaderSite → CarrySite
  | .byteString => .byteLength
  | .list => .listLength

set_option maxRecDepth 16384 in
/-- Compute a prefixed length using its actual clz fragment and carry guard.
An unrepresentable mathematical length reaches the shared overflow exit. -/
theorem measure_prefix_length (site : HeaderSite) {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + BitVec.ofNat 64 site.offset)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    let payload := (state.readReg64 site.source).toNat
    let length := prefixSize payload + payload
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ KeepsRegs measureRegs state after ∧
      after.readReg64 .x13 = BitVec.ofNat 64 length ∧
      after.pc = (if wordLimit ≤ length then base + 0x340
        else base + BitVec.ofNat 64 (site.guard.offset + 8)) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length = 9 ∧
          (∀ event ∈ trace, event.reads = [] ∧ event.writes = []) ∧
          trace = measureHeaderEvents base state.sp site.offset (state.readReg64 site.source)) := by
  obtain ⟨head, mem, status, next, sp, kept, header⟩ := site.execute pc loaded running
  have atGuard : (executeFragment (program base) state site.instructions).pc =
      base + BitVec.ofNat 64 site.guard.offset := by
    have offsets : site.offset + 28 = site.guard.offset := by cases site <;> rfl
    rwa [offsets] at next
  obtain ⟨after, tail, same, still, stack, regs, branch, protectedGuard⟩ :=
    site.guard.step atGuard (mem.symm ▸ loaded) status
  have total :
      ((executeFragment (program base) state site.instructions).readReg64 site.guard.leftRegister).toNat +
      (site.guard.right (executeFragment (program base) state site.instructions)).toNat =
        prefixSize (state.readReg64 site.source).toNat + (state.readReg64 site.source).toNat := by
    have source := site.source_preserved base state
    cases site
    · change ((executeFragment (program base) state HeaderSite.byteString.instructions).readReg64 .x14).toNat +
        ((executeFragment (program base) state HeaderSite.byteString.instructions).readReg64 .x11).toNat = _
      rw [show HeaderSite.byteString.source = .x11 from rfl] at source
      rw [source, header]
      rfl
    · change ((executeFragment (program base) state HeaderSite.list.instructions).readReg64 .x13).toNat +
        ((executeFragment (program base) state HeaderSite.list.instructions).readReg64 .x14).toNat = _
      rw [show HeaderSite.list.source = .x13 from rfl] at source
      rw [source, header, Nat.add_comm]
      rfl
  have dst : site.guard.destination = .x13 := by cases site <;> rfl
  rw [dst] at regs
  have carryKeeps : KeepsRegs measureRegs (executeFragment (program base) state site.instructions) after :=
    (KeepsRegs.word_write 13 _ (by decide)).trans (KeepsRegs.of_regfile regs)
  refine ⟨after, steps_then head tail, same.trans mem, still, stack.trans sp, kept.trans carryKeeps, ?_, ?_, ?_⟩
  · let mid := executeFragment (program base) state site.instructions
    let sum := mid.readReg64 site.guard.leftRegister + site.guard.right mid
    have read : after.readReg64 .x13 = sum := by
      rw [show after.readReg64 .x13 = (mid.writeReg64 .x13 sum).readReg64 .x13 from by
        simp only [Arm64.State.readReg64, regs]
        rfl]
      simp (config := {decide := true}) [Arm64.Reg.x13]
    rw [read]
    apply BitVec.eq_of_toNat_eq
    simp only [sum, BitVec.toNat_add, BitVec.toNat_ofNat]
    exact congrArg (· % (2 ^ 64)) total
  · rw [branch, total]
    have exit : site.guard.overflowOffset = 0x340 := by cases site <;> rfl
    rw [exit]
    rfl
  · intro P ret code
    obtain ⟨headerTrace, pre, preCount, preAccess, actualHead⟩ := measure_header_trace site (ret := ret) pc loaded running code
    obtain ⟨guardTrace, guard, guardCount, guardAccess, actualTail⟩ := protectedGuard (ret := ret) code
    refine ⟨headerTrace ++ guardTrace, pre.append guard, by simp [preCount, guardCount],
      (fun e member => (List.mem_append.mp member).elim (preAccess e) (guardAccess e)), ?_⟩
    rw [actualHead, actualTail, sp]
    cases site <;> rfl

set_option maxRecDepth 16384 in
theorem measure_byte_prefix_jump {base : Addr} {state : Arm64.State}
    (pc : state.pc = base + 0x2cc)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running) :
    Arm64.Step (program base) state (state.setPC (base + 0x328)) := by
  have decoded : imageInstruction 0x2cc = some (.b 0x5c) := by decide +kernel
  have actual := step_loaded (offset := 0x2cc) (by decide) decoded pc loaded running
  simpa [Arm64.Program.evalInst, Arm64.execInstWithSvc, pc, BitVec.add_assoc] using actual

end Rlp.ARM64
