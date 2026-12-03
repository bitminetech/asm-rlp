import RlpProofs.ARM64.EncodeCopyBytes
import RlpProofs.ARM64.EncodeCopyControl

namespace Rlp.ARM64

open Crypto.ARM64.Imported

/-- Registers holding the immutable record-loop bases and bound. -/
def CopyKeepsLoop (before after : Arm64.State) : Prop :=
  ∀ i : BitVec 5, 12 ≤ i.toNat → i.toNat ≤ 16 →
    after.readReg64 (.gpr i) = before.readReg64 (.gpr i)

theorem CopyKeepsLoop.trans {a b c : Arm64.State}
    (head : CopyKeepsLoop a b) (tail : CopyKeepsLoop b c) : CopyKeepsLoop a c :=
  fun i lo hi => (tail i lo hi).trans (head i lo hi)

private theorem outsideCopy {i : BitVec 5} (lo : 12 ≤ i.toNat) (hi : i.toNat ≤ 16)
    (k : BitVec 5) (outside : k.toNat < 12 ∨ 16 < k.toNat) : i ≠ k := by
  intro equal
  have := congrArg BitVec.toNat equal
  omega

/-- Scalar temporaries, memory updates and control flow do not change
the live loop registers. -/
theorem copy_loop_write_kept (q : Arm64.State) (r : BitVec 5) (value : Addr)
    (temporary : r.toNat < 12 ∨ 16 < r.toNat) :
    CopyKeepsLoop q (q.writeReg64 (.gpr r) value) := by
  intro i lo hi
  have different := outsideCopy lo hi r temporary
  have notZero := outsideCopy lo hi 31#5 (by decide)
  simp [different, notZero]
  split <;> rfl

theorem copy_loop_mem_kept (q : Arm64.State) (m : Arm64.Memory) :
    CopyKeepsLoop q (q.setMem m) := by
  intro i _ _
  cases q
  rfl

theorem copy_loop_advance_kept (q : Arm64.State) :
    CopyKeepsLoop q q.advancePC := by
  intro i _ _
  exact reg_advance q _

theorem copy_loop_pc_kept (q : Arm64.State) (pc : Addr) :
    CopyKeepsLoop q (q.setPC pc) := by
  intro i _ _
  cases q
  rfl

theorem copy_loop_flags_kept (q : Arm64.State) (flags : Arm64.PState) :
    CopyKeepsLoop q (q.setPState flags) := by
  intro i _ _
  cases q
  rfl

theorem EncodeCopyWidth.pair_keeps_loop (kind : EncodeCopyWidth) (s : Arm64.State) :
    CopyKeepsLoop s (kind.stored (kind.loaded s)) := by
  intro i lo hi
  have a := outsideCopy lo hi 3#5 (by decide)
  have b := outsideCopy lo hi 5#5 (by decide)
  have c := outsideCopy lo hi 11#5 (by decide)
  have d := outsideCopy lo hi 31#5 (by decide)
  cases kind <;>
    simp (config := {decide := true}) [EncodeCopyWidth.stored, EncodeCopyWidth.loaded,
      EncodeCopyWidth.width, Arm64.State.writeReg, Arm64.Reg.x3, Arm64.Reg.x5, Arm64.Reg.x11, a, b, c, d] <;> rfl

theorem copy_keeps_loop_counter (s : Arm64.State) (bits newPC : Addr) :
    CopyKeepsLoop s ((s.writeReg64 .x4 bits).setPC newPC) := by
  intro i lo hi
  change (s.writeReg64 .x4 bits).readReg64 (.gpr i) = _
  have a := outsideCopy lo hi 4#5 (by decide)
  have b := outsideCopy lo hi 31#5 (by decide)
  simp [Arm64.Reg.x4, a, b]

/-- The native post-index pair advances both pointers during one block transfer. -/
theorem EncodeCopyWidth.pair_state (kind : EncodeCopyWidth) (s : Arm64.State) :
    let after := kind.stored (kind.loaded s)
    after.sp = s.sp ∧ after.status = s.status ∧ after.vregs = s.vregs ∧
      after.readReg64 .x3 = s.readReg64 .x3 + kind.stride ∧
      after.readReg64 .x4 = s.readReg64 .x4 ∧ after.readReg64 .x11 = s.readReg64 .x11 + kind.stride ∧
      nonvolatile after = nonvolatile s ∧
      after.mem = s.mem.writeSized kind.size (s.readReg64 .x11) (s.mem.readSized kind.size false (s.readReg64 .x3)) := by
  have nv (q : Arm64.State) (r : BitVec 5) (bits : Addr) (h : r.toNat < 18) :
      nonvolatile (q.writeReg64 (.gpr r) bits) = nonvolatile q := nv_write_gpr q r bits h
  cases kind <;>
    simp (config := {decide := true}) [EncodeCopyWidth.stored, EncodeCopyWidth.loaded,
      EncodeCopyWidth.width, EncodeCopyWidth.size, EncodeCopyWidth.stride, Arm64.State.writeReg,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x5, Arm64.Reg.x11, Arm64.State.writeReg32,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, BitVec.truncate_eq_setWidth, nv] <;> rfl

/-- Every byte outside the selected output block is retained by the transfer. -/
theorem EncodeCopyWidth.copy_outside (kind : EncodeCopyWidth) (memory : Arm64.Memory)
    (source destination p : Addr)
    (outside : ∀ lane, lane < kind.size.bytes → p ≠ destination + BitVec.ofNat 64 lane) :
    (memory.writeSized kind.size destination (memory.readSized kind.size false source)).read8 p =
      memory.read8 p := by
  cases kind with
  | word =>
    exact read8_write64_outside_ne _ _ _ _ (fun lane => outside lane.val lane.isLt)
  | byte =>
    have apart := outside 0 (by decide)
    simp only [EncodeCopyWidth.size, Arm64.Memory.writeSized]
    rw [read8_write8, if_neg (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using apart)]

/-- A copied byte block does not change the permissions of existing bytes. -/
theorem EncodeCopyWidth.copy_write_permissions (kind : EncodeCopyWidth) (memory : Arm64.Memory)
    (source destination p : Addr) (count : Nat) :
    (memory.writeSized kind.size destination (memory.readSized kind.size false source)).canWrite p count =
      memory.canWrite p count :=
  canWrite_writeSized _ _ _ _ _ _

theorem EncodeCopyWidth.copy_read_permissions (kind : EncodeCopyWidth) (memory : Arm64.Memory)
    (source destination p : Addr) (count : Nat) (ok : memory.canRead p count = true) :
    (memory.writeSized kind.size destination (memory.readSized kind.size false source)).canRead p count = true := by
  cases kind with
  | word => exact canRead_write64 _ _ _ _ _ ok
  | byte => exact canRead_write8 _ _ _ _ _ ok

end Rlp.ARM64
