import RlpProofs.ARM64.Schedule
import Proofs.ARM64.ImportedCounter
import Proofs.ARM64.ImportedPaddingSuffix

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private def callerRegister : Arm64.Reg → Bool
  | .gpr i => i == 31#5 || decide (i.toNat < 18)
  | .xzr => true
  | _ => false

private def noWriteback : Arm64.AddrMode → Bool
  | .Offset .. | .RegOffset .. => true
  | _ => false

/-- Measurement retires scalar instructions whose destinations and
addressing forms preserve the caller's callee-save register frame. -/
def measureFrameClass : Arm64.Instr → Bool
  | .ldr _ _ _ dst mode => callerRegister dst && noWriteback mode
  | .ldp _ _ dst other mode => callerRegister dst && callerRegister other && noWriteback mode
  | .str size _ mode => decide (size = .X64) && noWriteback mode
  | .addSubImm _ _ dst .. | .addSubShift _ _ dst .. | .moveWide _ _ dst ..
  | .bitfield _ _ dst .. | .logicalShift _ _ dst .. | .condSelect _ _ dst ..
  | .dataProc1 _ _ dst .. => callerRegister dst
  | .b .. | .bCond .. | .cbz .. | .ret .. => true
  | _ => false

private theorem frame_reg {reg : Arm64.Reg} (allowed : callerRegister reg = true)
    (s : Arm64.State) (w : Arm64.Width) (value : Addr) :
    nonvolatile (s.writeReg w reg value) = nonvolatile s ∧
      (s.writeReg w reg value).vregs = s.vregs ∧ (s.writeReg w reg value).sp = s.sp := by
  cases reg with
  | sp => cases allowed
  | xzr => cases w <;> exact ⟨rfl, rfl, rfl⟩
  | gpr i =>
    have permits : i = 31#5 ∨ i.toNat < 18 := by simpa [callerRegister] using allowed
    rcases permits with rfl | bound
    · cases w <;> exact ⟨rfl, rfl, rfl⟩
    · cases w <;> exact ⟨nv_write_gpr _ _ _ bound, rfl, rfl⟩

theorem mode_noWriteback (s : Arm64.State) {mode : Arm64.AddrMode}
    (allowed : noWriteback mode = true) : (Arm64.evalAddrMode s mode).2 = none := by
  cases mode <;> first | rfl | cases allowed

@[local simp] private theorem nv_flags (s : Arm64.State) (p : Arm64.PState) :
    nonvolatile (s.setPState p) = nonvolatile s := by cases s; rfl

@[local simp] private theorem nv_setmem (s : Arm64.State) (m : Arm64.Memory) :
    nonvolatile (s.setMem m) = nonvolatile s := by cases s; rfl

@[local simp] private theorem nv_status (s : Arm64.State) (status : Arm64.ExecStatus) :
    nonvolatile (s.setStatus status) = nonvolatile s := by cases s; rfl

@[local simp] private theorem nv_setpc (s : Arm64.State) (pc : Addr) :
    nonvolatile (s.setPC pc) = nonvolatile s := by cases s; rfl

@[local simp] private theorem v_advance (s : Arm64.State) :
    s.advancePC.vregs = s.vregs := by cases s; rfl

@[local simp] private theorem v_setpc (s : Arm64.State) (pc : Addr) :
    (s.setPC pc).vregs = s.vregs := by cases s; rfl

@[local simp] private theorem v_flags (s : Arm64.State) (p : Arm64.PState) :
    (s.setPState p).vregs = s.vregs := by cases s; rfl

@[local simp] private theorem v_setmem (s : Arm64.State) (m : Arm64.Memory) :
    (s.setMem m).vregs = s.vregs := by cases s; rfl

@[local simp] private theorem v_status (s : Arm64.State) (status : Arm64.ExecStatus) :
    (s.setStatus status).vregs = s.vregs := by cases s; rfl

@[local simp] private theorem sp_advance (s : Arm64.State) : s.advancePC.sp = s.sp := by cases s; rfl
@[local simp] private theorem sp_setpc (s : Arm64.State) (pc : Addr) : (s.setPC pc).sp = s.sp := by cases s; rfl
@[local simp] private theorem sp_flags (s : Arm64.State) (p : Arm64.PState) : (s.setPState p).sp = s.sp := by cases s; rfl
@[local simp] private theorem sp_setmem (s : Arm64.State) (m : Arm64.Memory) : (s.setMem m).sp = s.sp := by cases s; rfl
@[local simp] private theorem sp_status (s : Arm64.State) (status : Arm64.ExecStatus) : (s.setStatus status).sp = s.sp := by cases s; rfl

set_option maxHeartbeats 3500000 in
/-- Every instruction in the verified measurement frame class preserves the
integer and SIMD callee-save observations for all input states. -/
theorem measure_frame_class_preserves {inst : Arm64.Instr} (allowed : measureFrameClass inst = true)
    (base : Addr) (s : Arm64.State) :
    let t := (program base).evalInst inst s
    nonvolatile t = nonvolatile s ∧ t.vregs = s.vregs ∧ t.sp = s.sp := by
  cases inst <;> simp only [measureFrameClass, Bool.false_eq_true, Bool.and_eq_true] at allowed
  case ldr w size signed dest mode =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, mode_noWriteback s allowed.2]
    split
    · simp
    · split
      · simp
      · simp [fun st wd v => (frame_reg allowed.1 st wd v).1,
          fun st wd v => (frame_reg allowed.1 st wd v).2.1, fun st wd v => (frame_reg allowed.1 st wd v).2.2]
  case ldp w signed first second mode =>
    cases signed <;> cases w <;>
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdp, mode_noWriteback s allowed.2,
        Bool.false_eq_true, if_false, if_true] <;>
      split <;>
      first
      | exact ⟨rfl, rfl, rfl⟩
      | (split <;> simp [fun st wd v => (frame_reg allowed.1.1 st wd v).1,
          fun st wd v => (frame_reg allowed.1.2 st wd v).1,
          fun st wd v => (frame_reg allowed.1.1 st wd v).2.1, fun st wd v => (frame_reg allowed.1.1 st wd v).2.2,
          fun st wd v => (frame_reg allowed.1.2 st wd v).2.1, fun st wd v => (frame_reg allowed.1.2 st wd v).2.2])
  case str size src mode =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr, mode_noWriteback s allowed.2]
    split
    · simp
    · split <;> simp
  case b => exact ⟨rfl, rfl, rfl⟩
  case ret => exact ⟨rfl, rfl, rfl⟩
  case bCond =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    split <;> simp
  case cbz =>
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    split <;> split <;> simp
  all_goals
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.execAddSubImm,
      Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.execCondSelect, Arm64.execMoveWide,
      Arm64.execDataProc1, fun st wd v => (frame_reg allowed st wd v).1,
      fun st wd v => (frame_reg allowed st wd v).2.1, fun st wd v => (frame_reg allowed st wd v).2.2]
    try (split <;> simp [fun st wd v => (frame_reg allowed st wd v).1,
      fun st wd v => (frame_reg allowed st wd v).2.1, fun st wd v => (frame_reg allowed st wd v).2.2])

@[local simp] private theorem mem_write (s : Arm64.State) (w : Arm64.Width) (r : Arm64.Reg) (v : Addr) :
    (s.writeReg w r v).mem = s.mem := by cases w <;> cases r <;> rfl

@[local simp] private theorem mem_flags (s : Arm64.State) (flags : Arm64.PState) :
    (s.setPState flags).mem = s.mem := by cases s; rfl

@[local simp] private theorem mem_advance (s : Arm64.State) : s.advancePC.mem = s.mem := by cases s; rfl

@[local simp] private theorem mem_setpc (s : Arm64.State) (pc : Addr) :
    (s.setPC pc).mem = s.mem := by cases s; rfl

@[local simp] private theorem mem_status (s : Arm64.State) (st : Arm64.ExecStatus) :
    (s.setStatus st).mem = s.mem := by cases s; rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3500000 in
private theorem measure_frame_class_memory {inst : Arm64.Instr} (allowed : measureFrameClass inst = true)
    (base : Addr) (s : Arm64.State) :
    let memory := ((program base).evalInst inst s).mem
    memory = s.mem ∨ ∃ start value, memory = s.mem.write64 start value ∧
      ∀ lane, lane < 8 → start + BitVec.ofNat 64 lane ∈ (observation inst s).writes := by
  cases inst <;> simp only [measureFrameClass, Bool.false_eq_true, Bool.and_eq_true] at allowed
  case ldr w size signed dest mode =>
    left
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdr, mode_noWriteback s allowed.2]
    split
    · rfl
    · split <;> simp
  case ldp w signed first second mode =>
    left
    cases signed <;> cases w <;>
      simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execLdp, mode_noWriteback s allowed.2,
        Bool.false_eq_true, if_false, if_true] <;>
      split <;> first
      | rfl
      | (split <;> simp)
  case str size src mode =>
    have safeMode := allowed.2
    have width : size = .X64 := of_decide_eq_true allowed.1
    subst size
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.execStr, mode_noWriteback s safeMode]
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · right
        refine ⟨(Arm64.evalAddrMode s mode).1, s.readReg64 src, rfl, ?_⟩
        intro lane fits
        change _ ∈ (List.range 8).map (fun k => (Arm64.evalAddrMode s mode).1 + BitVec.ofNat 64 k)
        exact List.mem_map.mpr ⟨lane, List.mem_range.mpr fits, rfl⟩
  case b => exact .inl rfl
  case ret => exact .inl rfl
  case bCond =>
    left
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    split <;> rfl
  case cbz =>
    left
    simp only [Arm64.Program.evalInst, Arm64.execInstWithSvc]
    split <;> split <;> rfl
  all_goals
    left
    simp [Arm64.Program.evalInst, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.execAddSubImm,
      Arm64.execAddSubShift, Arm64.execLogicalShift, Arm64.execCondSelect, Arm64.execMoveWide,
      Arm64.execDataProc1]
    try (split <;> simp)

/-- Each measure retirement preserves the memory cells absent from its observed writes. -/
theorem measure_frame_class_unwritten_cell {inst : Arm64.Instr} (allowed : measureFrameClass inst = true)
    (base : Addr) (s : Arm64.State) (address : Addr)
    (unwritten : address ∉ (observation inst s).writes) :
    ((program base).evalInst inst s).mem.cells address = s.mem.cells address := by
  rcases measure_frame_class_memory allowed base s with mem | ⟨start, value, stored, lanes⟩
  · rw [mem]
  · rw [stored]
    apply write64_cells_outside
    by_contra! near
    apply unwritten
    let lane := (address - start).toNat
    have canonical : start + BitVec.ofNat 64 lane = address := by
      rw [show BitVec.ofNat 64 lane = address - start by
          simpa only [BitVec.setWidth_eq] using BitVec.ofNat_toNat 64 (address - start),
        BitVec.add_comm, BitVec.sub_add_cancel]
    exact canonical ▸ lanes lane near

/-- Each measure retirement retains the previous state's read permissions. -/
theorem measure_frame_class_readable {inst : Arm64.Instr} (allowed : measureFrameClass inst = true)
    (base : Addr) (s : Arm64.State) (address : Addr) (count : Nat)
    (readable : s.mem.canRead address count = true) :
    ((program base).evalInst inst s).mem.canRead address count = true := by
  rcases measure_frame_class_memory allowed base s with mem | ⟨start, value, stored, lanes⟩
  · rw [mem]
    exact readable
  · rw [stored]
    exact canRead_write64 _ _ _ _ _ readable

/-- In particular, every byte outside the instruction's observed stores survives. -/
theorem measure_frame_class_unwritten {inst : Arm64.Instr} (allowed : measureFrameClass inst = true)
    (base : Addr) (s : Arm64.State) (address : Addr)
    (unwritten : address ∉ (observation inst s).writes) :
    ((program base).evalInst inst s).mem.read8 address = s.mem.read8 address := by
  simp only [Arm64.Memory.read8, measure_frame_class_unwritten_cell allowed base s address unwritten]


end Rlp.ARM64
