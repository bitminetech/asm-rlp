import RlpProofs.ARM64.EncodeBegin

namespace Rlp.ARM64
open Crypto.ARM64.Imported

/-- Functional description of the six native saved slots, in the actual
STP order observed by the routine prologue. -/
def encodeFrameMemory (m : Arm64.Memory) (frame x29 x30 x19 x20 x21 x22 : Addr) : Arm64.Memory :=
  let pair0 := writePair m frame x29 x30
  let pair1 := writePair pair0 (frame+16#64) x19 x20
  writePair pair1 (frame+32#64) x21 x22

private theorem save_facts (save : EncodeFrameSave) (s : Arm64.State) :
    let t := (s.setMem (save.memory s)).advancePC
    t.regs = s.regs ∧ t.vregs = s.vregs ∧ t.sp = s.sp ∧ t.mem = save.memory s :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem pc_mem (s : Arm64.State) (pc : Addr) (value : Addr) :
    ((s.writeReg64 .x30 value).setPC pc).mem = s.mem ∧
      ((s.writeReg64 .x30 value).setPC pc).sp = s.sp ∧
      ((s.writeReg64 .x30 value).setPC pc).vregs = s.vregs := ⟨rfl, rfl, rfl⟩

private theorem pc_register (s : Arm64.State) (pc value : Addr) (i : BitVec 5)
    (different : i ≠ 30#5) :
    ((s.writeReg64 .x30 value).setPC pc).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  change (s.writeReg64 .x30 value).readReg64 (.gpr i) = _
  by_cases zero : i = 31#5
  · subst i
    rfl
  · simp [Arm64.Reg.x30, different, zero]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- The nested measure call sees the original ABI arguments, the caller's
48-byte frame, and exact saved-word layout. -/
theorem encode_entry_facts (s : Arm64.State) (base : Addr) :
    let t := encodeEntryState base s
    t.mem = encodeFrameMemory s.mem (encodeStack s) (s.readReg64 .x29) (s.readReg64 .x30)
      (s.readReg64 .x19) (s.readReg64 .x20) (s.readReg64 .x21) (s.readReg64 .x22) ∧
    t.sp = encodeStack s ∧ t.vregs = s.vregs ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x2 = s.readReg64 .x2 ∧
    t.readReg64 .x3 = s.readReg64 .x3 ∧
    t.readReg64 .x19 = s.readReg64 .x0 ∧
    t.readReg64 .x20 = s.readReg64 .x1 ∧
    t.readReg64 .x21 = s.readReg64 .x2 ∧
    t.readReg64 .x22 = s.readReg64 .x3 ∧
    (∀ i : BitVec 5, i ≠ 19#5 → i ≠ 20#5 → i ≠ 21#5 → i ≠ 22#5 → i ≠ 29#5 → i ≠ 30#5 →
      t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  let pushed := encodeFramePushed s
  let fp := (pushed.writeReg64 .x29 pushed.sp).advancePC
  let args := (fp.setMem (EncodeFrameSave.args.memory fp)).advancePC
  let framed := encodeEstablishedFrame pushed
  let saved := executeFragment (program base) framed encodeSaveArguments
  let t := encodeEntryState base s
  have stack := (encodeFramePushed_facts s).1
  obtain ⟨savedRegs, savedVectors⟩ := encodeFramePushed_registers s
  have installed (q : Arm64.State) :
      (q.writeReg64 .x29 q.sp).advancePC.sp = q.sp ∧
      (q.writeReg64 .x29 q.sp).advancePC.mem = q.mem ∧
      (q.writeReg64 .x29 q.sp).advancePC.vregs = q.vregs := ⟨rfl, rfl, rfl⟩
  have fpSp : fp.sp = encodeStack s := (installed pushed).1.trans stack
  have fpMem : fp.mem = encodeInitialFrame s := (installed pushed).2.1.trans (encodeFramePushed_facts s).2.2.1
  have argsSp : args.sp = fp.sp := (save_facts .args fp).2.2.1
  have argsMem : args.mem = EncodeFrameSave.args.memory fp := (save_facts .args fp).2.2.2
  have framedSp : framed.sp = args.sp := (save_facts .scratchOutput args).2.2.1
  have framedMem : framed.mem = EncodeFrameSave.scratchOutput.memory args := (save_facts .scratchOutput args).2.2.2
  have argsRegs : args.regs = fp.regs := (save_facts .args fp).1
  have framedRegs : framed.regs = args.regs := (save_facts .scratchOutput args).1
  have noWrite {q r : Arm64.State} (same : q.regs = r.regs) (i : BitVec 5) :
      q.readReg64 (.gpr i) = r.readReg64 (.gpr i) := by
    simp only [Arm64.State.readReg64, same]
  have fp_keep (i : BitVec 5) (different : i ≠ 29#5) :
      fp.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
    change (pushed.writeReg64 .x29 pushed.sp).advancePC.readReg64 (.gpr i) = _
    rw [reg_advance]
    by_cases zero : i = 31#5
    · subst i
      rfl
    · simp [Arm64.Reg.x29, different, zero]
      exact noWrite savedRegs i
  have arg_keep (i : BitVec 5) (different : i ≠ 29#5) :
      args.readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
    (noWrite argsRegs i).trans (fp_keep i different)
  have frame_keep (i : BitVec 5) (different : i ≠ 29#5) :
      framed.readReg64 (.gpr i) = s.readReg64 (.gpr i) :=
    (noWrite framedRegs i).trans (arg_keep i different)
  obtain ⟨a0,a1,a2,a3,a19,a20,a21,a22,sp,mem,vreg,keptMoves⟩ := encode_saved_arguments base framed
  have preserve (i : BitVec 5) (different : i ≠ 30#5) :
      t.readReg64 (.gpr i) = saved.readReg64 (.gpr i) := by
    unfold t encodeEntryState encodeLinkedState
    exact pc_register saved (base + 0x240#64) (base + 0x3b4#64) i different
  obtain ⟨m, st, vectors⟩ := pc_mem saved (base + 0x240#64) (base + 0x3b4#64)
  have retainedMem : t.mem = framed.mem := m.trans mem
  have retainedSP : t.sp = encodeStack s := st.trans (sp.trans (framedSp.trans (argsSp.trans fpSp)))
  have retainedV : t.vregs = s.vregs := by
    have frameV : framed.vregs = args.vregs := (save_facts .scratchOutput args).2.1
    have argsV : args.vregs = fp.vregs := (save_facts .args fp).2.1
    have fpV : fp.vregs = pushed.vregs := (installed pushed).2.2
    exact vectors.trans (vreg.trans (frameV.trans (argsV.trans (fpV.trans savedVectors))))
  refine ⟨?_, retainedSP, retainedV,
    (preserve 0 (by decide)).trans (a0.trans (frame_keep 0 (by decide))),
    (preserve 1 (by decide)).trans (a1.trans (frame_keep 1 (by decide))),
    (preserve 2 (by decide)).trans (a2.trans (frame_keep 2 (by decide))),
    (preserve 3 (by decide)).trans (a3.trans (frame_keep 3 (by decide))),
    (preserve 19 (by decide)).trans (a19.trans (frame_keep 0 (by decide))),
    (preserve 20 (by decide)).trans (a20.trans (frame_keep 1 (by decide))),
    (preserve 21 (by decide)).trans (a21.trans (frame_keep 2 (by decide))),
    (preserve 22 (by decide)).trans (a22.trans (frame_keep 3 (by decide))),
    fun i n19 n20 n21 n22 n29 n30 =>
      (preserve i n30).trans ((keptMoves i n19 n20 n21 n22).trans (frame_keep i n29))⟩
  change t.mem = _
  rw [retainedMem, framedMem, EncodeFrameSave.memory, argsMem, EncodeFrameSave.memory,
    fpMem, argsSp, fpSp]
  change writePair (writePair (encodeInitialFrame s) (encodeStack s + 16#64)
      (fp.readReg64 .x19) (fp.readReg64 .x20)) (encodeStack s + 32#64)
      (args.readReg64 .x21) (args.readReg64 .x22) = _
  rw [show fp.readReg64 .x19 = s.readReg64 .x19 from fp_keep 19 (by decide),
    show fp.readReg64 .x20 = s.readReg64 .x20 from fp_keep 20 (by decide),
    show args.readReg64 .x21 = s.readReg64 .x21 from arg_keep 21 (by decide),
    show args.readReg64 .x22 = s.readReg64 .x22 from arg_keep 22 (by decide)]
  rfl

end Rlp.ARM64
