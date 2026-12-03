import RlpProofs.ARM64.EncodeSizeEntry
import RlpProofs.ARM64.EncodeSizeLink

namespace Rlp.ARM64

open Crypto.ARM64.Imported

private theorem install_sp (s : Arm64.State) :
    (s.writeReg64 .x29 s.sp).advancePC.sp = s.sp := rfl

private theorem install_mem (s : Arm64.State) :
    (s.writeReg64 .x29 s.sp).advancePC.mem = s.mem := rfl

private def setLink (base : Addr) (s : Arm64.State) : Arm64.State :=
  let setScratch := (s.writeReg64 .x19 (s.readReg64 .x2)).advancePC
  let setOutput := (setScratch.writeReg64 .x20 (s.readReg64 .x3)).advancePC
  (setOutput.writeReg64 .x30 (base + 0x368#64)).setPC (base + 0x240#64)

private theorem setLink_mem (base : Addr) (s : Arm64.State) : (setLink base s).mem = s.mem := rfl

def encodeSizeEnteredState (base : Addr) (allocated : Arm64.State) : Arm64.State :=
  let installed := (allocated.writeReg64 .x29 allocated.sp).advancePC
  let saved := (installed.setMem (saveArgumentMemory installed)).advancePC
  setLink base saved

def encodeSizeLinkedState (base : Addr) (s : Arm64.State) : Arm64.State :=
  encodeSizeEnteredState base (framePushed s)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem encode_size_prologue_after_push {P : Addr → Prop} {base ret : Addr}
    {allocated : Arm64.State}
    (next : allocated.pc = base + 0x354#64) (kept : (program base).CodeLoaded allocated.mem)
    (live : allocated.status = .Running) (code : CodeProtected P base)
    (frameAligned : allocated.spAligned = true)
    (frame16 : allocated.mem.canWrite (allocated.sp + 16#64) 8 = true)
    (frame24 : allocated.mem.canWrite (allocated.sp + 24#64) 8 = true)
    (frame : ∀ lane, lane < 32 → P (allocated.sp + BitVec.ofNat 64 lane)) :
    ∃ trace, ProtectedPrefix P base ret allocated trace (encodeSizeEnteredState base allocated) ∧
      trace.length = 5 ∧ (program base).CodeLoaded (encodeSizeEnteredState base allocated).mem ∧
      trace = (encodeSizeEntryEvents base allocated.sp allocated.sp).tail := by
  obtain ⟨fp, install, installCount, saveAt, fpEvents⟩ := encode_size_install_fp next kept live code
  let installed := (allocated.writeReg64 .x29 allocated.sp).advancePC
  have ips : installed.sp = allocated.sp := install_sp allocated
  have ipm : installed.mem = allocated.mem := install_mem allocated
  have liveInstalled : installed.status = .Running := by
    simpa only [installed, Arm64.State.writeReg64, Arm64.State.advancePC] using live
  have loadedInstalled : (program base).CodeLoaded installed.mem := by rw [ipm]; exact kept
  have alignedInstalled : installed.spAligned = true := by
    have eq : installed.spAligned = allocated.spAligned := by
      unfold Arm64.State.spAligned
      rw [ips]
    rw [eq]
    exact frameAligned
  have save16 : installed.mem.canWrite (installed.sp + 16#64) 8 = true := by
    rw [ipm, ips]
    exact frame16
  have save24 : installed.mem.canWrite (installed.sp + 24#64) 8 = true := by
    rw [ipm, ips]
    exact frame24
  have saveFrame : ∀ lane, 16 ≤ lane → lane < 32 → P (installed.sp + BitVec.ofNat 64 lane) := by
    rw [ips]
    exact fun lane _ fits => frame lane fits
  obtain ⟨saveTrace, save, saveCount, moveAt, savedLoaded, saveEvents⟩ :=
    encode_size_save_arguments (s := installed) saveAt loadedInstalled liveInstalled code
      alignedInstalled save16 save24 saveFrame
  let saved := (installed.setMem (saveArgumentMemory installed)).advancePC
  have savedLive : saved.status = .Running := by
    simpa only [saved, Arm64.State.setMem, Arm64.State.advancePC] using liveInstalled
  obtain ⟨linkTrace, linked, linkCount, linkEvents⟩ := encode_size_branch_to_measure
    (s := saved) moveAt savedLoaded savedLive code
  have finalLoaded : (program base).CodeLoaded (encodeSizeEnteredState base allocated).mem := by
    have same : (encodeSizeEnteredState base allocated).mem = saved.mem := setLink_mem base saved
    rw [same]
    exact savedLoaded
  have count : (fp ++ saveTrace ++ linkTrace).length = 5 := by
    simp only [List.length_append, installCount, saveCount, linkCount]
  refine ⟨_, (install.append save).append linked, count, finalLoaded, ?_⟩
  have stack : saved.sp = allocated.sp := by
    have same : saved.sp = installed.sp := rfl
    exact same.trans ips
  rw [fpEvents, saveEvents, linkEvents, ips, stack]
  rfl


set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The wrapper's six fetched prologue instructions save the caller frame
and enter measure with the actual architectural continuation. -/
theorem encode_size_prologue {P : Addr → Prop} {base ret : Addr} {s : Arm64.State}
    (pc : s.pc = base + 0x350#64) (loaded : (program base).CodeLoaded s.mem)
    (running : s.status = .Running) (code : CodeProtected P base)
    (stackAligned : s.spAligned = true)
    (frameAligned : (framePushed s).spAligned = true)
    (frame0 : s.mem.canWrite (s.sp + (-32#64)) 8 = true)
    (frame8 : s.mem.canWrite (s.sp + (-32#64) + 8#64) 8 = true)
    (frame16 : s.mem.canWrite (s.sp + (-32#64) + 16#64) 8 = true)
    (frame24 : s.mem.canWrite (s.sp + (-32#64) + 24#64) 8 = true)
    (frame : ∀ lane, lane < 32 → P (s.sp + (-32#64) + BitVec.ofNat 64 lane)) :
    ∃ trace, ProtectedPrefix P base ret s trace (encodeSizeLinkedState base s) ∧
      trace.length = 6 ∧ (program base).CodeLoaded (encodeSizeLinkedState base s).mem ∧
      trace = encodeSizeEntryEvents base s.sp (s.sp + (-32#64)) := by
  let allocated := framePushed s
  have first := encode_size_frame_push pc loaded running code stackAligned frame0 frame8
    (fun lane fits => frame lane (by omega))
  have initial : ProtectedPrefix P base ret s [observation saveFrame s] allocated :=
    .next first rfl (.empty _)
  have next : allocated.pc = base + 0x354#64 := by
    simp [allocated, framePushed_pc, pc, BitVec.add_assoc]
  have kept : (program base).CodeLoaded allocated.mem := by
    rw [framePushed_mem]
    exact framePushMemory_loaded loaded frame0 frame8
  have live : allocated.status = .Running := framePushed_running running
  have writable (off : Addr) (permit : s.mem.canWrite (s.sp + (-32#64) + off) 8 = true) :
      allocated.mem.canWrite (allocated.sp + off) 8 = true := by
    rw [framePushed_mem, framePushed_sp, framePushMemory_writable]
    exact permit
  have protect (lane : Nat) (inside : lane < 32) : P (allocated.sp + BitVec.ofNat 64 lane) := by
    rw [framePushed_sp]
    exact frame lane inside
  obtain ⟨later, rest, length, loadedAfter, laterEvents⟩ := encode_size_prologue_after_push (ret := ret)
    next kept live code frameAligned (writable 16#64 frame16) (writable 24#64 frame24) protect
  have count : ([observation saveFrame s] ++ later).length = 6 := by
    simp only [List.length_append, List.length_singleton, length]
  refine ⟨_, initial.append rest, count, loadedAfter, ?_⟩
  have saved : observation saveFrame s = encodeSizeSavePair s.pc s.sp (s.sp + (-32#64)) := rfl
  rw [saved, pc, laterEvents, framePushed_sp]
  rfl

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority)

theorem encode_size_stack_aligned (s : Arm64.State) (aligned : s.spAligned = true) :
    (framePushed s).spAligned = true := by
  unfold Arm64.State.spAligned at aligned ⊢
  rw [framePushed_sp]
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_toNat_eq
  have low := congrArg BitVec.toNat (beq_iff_eq.mp aligned)
  simp only [BitVec.toNat_and] at low ⊢
  change (s.sp.toNat &&& (2^4-1)) = 0 at low
  change ((s.sp + (-32#64)).toNat &&& (2^4-1)) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod] at low ⊢
  rw [BitVec.toNat_add]
  have neg32 : (-32#64).toNat = 18446744073709551584 := rfl
  rw [neg32]
  omega

/-- The public encode_size entry grants exactly the live stack frame used by
the prologue even if the architectural entry SP wraps to zero. -/
theorem encode_size_prologue_of_entry
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {place : Placement} {authority : Authority}
    {state : Arm64.State}
    (entry : Rlp.Baseline.Entry target .encodeSize
      (.encodeSize items data scratch output itemsOffset dataOffset records bytes) place authority state) :
    let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
    let after := encodeSizeLinkedState place.code.base state
    ∃ trace, ProtectedPrefix (place.footprint call) place.code.base place.returnAddress state trace after ∧
      trace.length = 6 ∧ (program place.code.base).CodeLoaded after.mem ∧
      trace = encodeSizeEntryEvents place.code.base state.sp place.stack.base := by
  let call := Call.encodeSize items data scratch output itemsOffset dataOffset records bytes
  let P := place.footprint call
  have native : NativeEntry call place authority state := entry.2.2.2.2
  obtain ⟨codeValid, stackValid, _, _, _, _, _, _, writeAccess⟩ := entry.2.2.1
  have size : place.stack.bytes = 32 := entry.2.2.2.1
  have stack : state.sp + (-32#64) = place.stack.base := by
    rw [native.stackTop, size, BitVec.add_assoc]
    simpa only [show BitVec.ofNat 64 32 + (-32#64) = 0#64 from rfl, BitVec.add_zero]
  have writable (offset : Nat) (bound : offset + 8 ≤ 32) :
      state.mem.canWrite (state.sp + (-32#64) + BitVec.ofNat 64 offset) 8 = true := by
    rw [stack]
    exact caller_region_write _ place.stack stackValid
      (fun a h => native.writable a (writeAccess a (.inl h)).2) offset 8 (by omega)
  have frame : ∀ lane, lane < 32 → P (state.sp + (-32#64) + BitVec.ofNat 64 lane) := by
    rw [stack]
    exact fun lane h => ⟨place.stack, by simp [P, Placement.footprint],
      caller_region_contains_offset place.stack stackValid lane (by omega)⟩
  have protect : CodeProtected P place.code.base := by
    intro offset inside
    exact ⟨place.code, by simp [P, Placement.footprint],
      caller_region_contains_offset place.code codeValid offset (by rw [native.codeSize]; exact inside)⟩
  obtain ⟨trace, path, count, loaded, events⟩ :=
    encode_size_prologue (ret := place.returnAddress) native.pc native.loaded native.status protect
    native.stackAligned (encode_size_stack_aligned state native.stackAligned)
    (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using writable 0 (by decide))
    (writable 8 (by decide)) (writable 16 (by decide)) (writable 24 (by decide)) frame
  exact ⟨trace, path, count, loaded, events.trans (by rw [stack])⟩

theorem install_read (s : Arm64.State) (i : BitVec 5) (different : i ≠ 29#5) :
    (s.writeReg64 .x29 s.sp).advancePC.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, different]

set_option maxRecDepth 4096 in
private theorem setLink_read (base : Addr) (s : Arm64.State) (i : BitVec 5) :
    (setLink base s).readReg64 (.gpr i) =
      (((s.writeReg64 .x19 (s.readReg64 .x2)).writeReg64 .x20
        (s.readReg64 .x3)).writeReg64 .x30 (base + 0x368#64)).readReg64 (.gpr i) := by
  cases s
  rfl

set_option maxRecDepth 4096 in
private theorem linked_state_facts (base : Addr) (s : Arm64.State) :
    let after := setLink base s
    after.pc = base + 0x240#64 ∧ after.status = s.status ∧ after.sp = s.sp ∧
      after.mem = s.mem ∧ after.vregs = s.vregs ∧
      after.readReg64 .x0 = s.readReg64 .x0 ∧
      after.readReg64 .x1 = s.readReg64 .x1 ∧
      after.readReg64 .x2 = s.readReg64 .x2 ∧
      after.readReg64 .x19 = s.readReg64 .x2 ∧
      after.readReg64 .x20 = s.readReg64 .x3 ∧ after.readReg64 .x30 = base + 0x368#64 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (config := {decide := true}) [Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
    Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x30, setLink_read]

set_option maxRecDepth 4096 in
theorem encode_size_entered_state_facts (base : Addr) (allocated : Arm64.State) :
    let after := encodeSizeEnteredState base allocated
    after.pc = base + 0x240#64 ∧ after.status = allocated.status ∧ after.sp = allocated.sp ∧
      after.mem = saveArgumentMemory (allocated.writeReg64 .x29 allocated.sp).advancePC ∧
      after.vregs = allocated.vregs ∧
      after.readReg64 .x0 = allocated.readReg64 .x0 ∧
      after.readReg64 .x1 = allocated.readReg64 .x1 ∧
      after.readReg64 .x2 = allocated.readReg64 .x2 ∧
      after.readReg64 .x19 = allocated.readReg64 .x2 ∧
      after.readReg64 .x20 = allocated.readReg64 .x3 ∧ after.readReg64 .x30 = base + 0x368#64 := by
  let installed := (allocated.writeReg64 .x29 allocated.sp).advancePC
  let saved := (installed.setMem (saveArgumentMemory installed)).advancePC
  obtain ⟨pc, live, stack, memory, vectors, arg0, arg1, arg2, keep19, keep20, link⟩ :=
    linked_state_facts base saved
  exact ⟨pc, live, stack, memory, vectors, arg0.trans (install_read allocated 0 (by decide)),
    arg1.trans (install_read allocated 1 (by decide)), arg2.trans (install_read allocated 2 (by decide)),
    keep19.trans (install_read allocated 2 (by decide)), keep20.trans (install_read allocated 3 (by decide)), link⟩

private theorem save_advance_read (s : Arm64.State) (memory : Arm64.Memory) (i : BitVec 5) :
    (s.setMem memory).advancePC.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  cases s
  rfl

/-- The wrapper prologue changes only its four ABI-saved GPRs. -/
theorem encode_size_linked_gpr (base : Addr) (s : Arm64.State) (i : BitVec 5)
    (keep19 : i ≠ 19#5) (keep20 : i ≠ 20#5) (keep29 : i ≠ 29#5) (keep30 : i ≠ 30#5) :
    (encodeSizeLinkedState base s).readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  let allocated := framePushed s
  let installed := (allocated.writeReg64 .x29 allocated.sp).advancePC
  let saved := (installed.setMem (saveArgumentMemory installed)).advancePC
  have throughLink : (setLink base saved).readReg64 (.gpr i) = saved.readReg64 (.gpr i) := by
    rw [setLink_read]
    simp [Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read, Arm64.RegFile.write,
      keep19, keep20, keep30]
  have unchanged : saved.readReg64 (.gpr i) = installed.readReg64 (.gpr i) :=
    save_advance_read installed (saveArgumentMemory installed) i
  exact throughLink.trans (unchanged.trans ((install_read allocated i keep29).trans (framePushed_gpr s i)))

end Rlp.ARM64
