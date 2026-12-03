import RlpProofs.ARM64.DecodePair

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported

def encodeHeaderEvents (base sp out : Addr) : List Rlp.Baseline.Event :=
  [measureEvent (base+0x3d0#64) sp, pairStoreEvent (base+0x3d4#64) sp (out+8#64)]

/-- Once capacity is admitted, the real two-word store records the canonical
payload offset and the measured payload length in the output byte list. -/
theorem encode_output_header_store {P : Addr → Prop} {base ret out : Addr} {s : Arm64.State}
    {length : Nat}
    (pc : s.pc = base + 0x3d0#64) (loaded : (program base).CodeLoaded s.mem)
    (live : s.status = .Running) (code : CodeProtected P base)
    (baseReg : s.readReg64 .x22 = out)
    (lengthReg : s.readReg64 .x9 = BitVec.ofNat 64 length)
    (fits : length < wordLimit)
    (write8 : s.mem.canWrite (out + 8#64) 8 = true)
    (write16 : s.mem.canWrite (out + 16#64) 8 = true)
    (grant : ∀ lane, 8 ≤ lane → lane < 24 → P (out + BitVec.ofNat 64 lane)) :
    let mem := writePair s.mem (out + 8#64) (24#64) (BitVec.ofNat 64 length)
    ∃ after trace, ProtectedPrefix P base ret s trace after ∧ trace.length = 2 ∧
      after.pc = base + 0x3d8#64 ∧ after.status = .Running ∧ after.mem = mem ∧
      (program base).CodeLoaded after.mem ∧
      WordAt (machineMemory after) out 8 24 ∧ WordAt (machineMemory after) out 16 length ∧
        nonvolatile after = nonvolatile s ∧ after.sp = s.sp ∧ after.vregs = s.vregs ∧ trace = encodeHeaderEvents base s.sp out := by
  let move := Arm64.Instr.moveWide .W64 .MOVZ .x10 24 0
  let ready := (s.writeReg64 .x10 24#64).advancePC
  have moveDecoded : imageInstruction 0x3d0 = some move := by decide +kernel
  have step : Arm64.Step (program base) s ready := by
    have actual := step_loaded (by decide) moveDecoded pc loaded live
    simpa [move, ready, Arm64.Program.evalInst, Arm64.execInstWithSvc,
      Arm64.execMoveWide, Arm64.State.writeReg] using actual
  have checked := ProtectedRetirement.of_step (by decide) moveDecoded pc loaded live (by exact live)
    step rfl (fetch_protected code (by rw [imageBytes_eq]; decide) pc)
    (by simp [ProtectedAccesses, dataAccesses, move])
  have first : ProtectedPrefix P base ret s [measureEvent s.pc s.sp] ready := .next checked rfl (.empty _)
  have atStore : ready.pc = base + BitVec.ofNat 64 0x3d4 := by
    simp [ready, pc, BitVec.add_assoc]
  have output : ready.readReg64 (.gpr 22) = out := by
    simpa (config := {decide := true}) [ready, Arm64.Reg.x10, Arm64.Reg.x22] using baseReg
  have root : ready.readReg64 (.gpr 9) = BitVec.ofNat 64 length := by
    simpa (config := {decide := true}) [ready, Arm64.Reg.x10, Arm64.Reg.x9] using lengthReg
  have twentyFour : ready.readReg64 (.gpr 10) = 24#64 := by simp [ready, Arm64.Reg.x10]
  have writes (shift : Addr) (member : shift ∈ [0, 8]) :
      ready.mem.canWrite ((ready.readReg64 (.gpr 22) + 8#64) + shift) 8 = true := by
    rw [output]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simpa using write8
    · simpa [BitVec.add_assoc] using write16
  have owns (shift : Addr) (member : shift ∈ [0, 8]) (lane : Nat) (inside : lane < 8) :
      P (((ready.readReg64 (.gpr 22) + 8#64) + shift) + BitVec.ofNat 64 lane) := by
    rw [output]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change P (out + 8#64 + 0#64 + BitVec.ofNat 64 lane)
      simpa only [BitVec.add_zero, BitVec.add_assoc, BitVec.ofNat_add] using
        grant (8 + lane) (by omega) (by omega)
    · change P (out + 8#64 + 8#64 + BitVec.ofNat 64 lane)
      rw [show out + 8#64 + 8#64 = out + 16#64 by rw [BitVec.add_assoc]; rfl]
      simpa only [BitVec.add_assoc, BitVec.ofNat_add] using
        grant (16 + lane) (by omega) (by omega)
  obtain ⟨store, mapped⟩ := decode_pair_store (s := ready) (ret := ret) 10 9 22 8#64
    (off := 0x3d4) (by rw [imageBytes_eq]; decide) (by decide +kernel)
    atStore (by exact loaded) (by exact live) code writes owns
  rw [output, twentyFour, root] at store mapped
  let mem := writePair s.mem (out + 8#64) 24#64 (BitVec.ofNat 64 length)
  let after := (ready.setMem mem).advancePC
  have headerLen := Rlp.Layout.write_word_at
    (s.mem.write64 (out + 8#64) 24#64) out 16 length fits
  have headerOff : WordAt (machineMemory after) out 8 24 := by
    have firstWord := Rlp.Layout.write_word_at s.mem out 8 24 (by decide)
    refine ⟨firstWord.1, fun lane => ?_⟩
    change (writePair s.mem (out + 8#64) 24#64 (BitVec.ofNat 64 length)).read8
      (out + BitVec.ofNat 64 (8 + lane.val)) = _
    change ((s.mem.write64 (out + 8#64) 24#64).write64 (out + 8#64 + 8#64)
      (BitVec.ofNat 64 length)).read8 (out + BitVec.ofNat 64 (8 + lane.val)) = _
    rw [show out + 8#64 + 8#64 = out + 16#64 by rw [BitVec.add_assoc]; rfl]
    rw [read8_write64_outside_ne]
    · exact firstWord.2 lane
    · intro other equal
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at equal
      have h := congrArg BitVec.toNat equal
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 8 + lane.val < 2^64 by have := lane.isLt; omega),
        Nat.mod_eq_of_lt (show 16 + other.val < 2^64 by have := other.isLt; omega)] at h
      have := lane.isLt
      omega
  refine ⟨after, _, first.append store, rfl, by simp [after, ready, Arm64.State.setMem, pc, BitVec.add_assoc],
    live, rfl, mapped, headerOff, by simpa [after, mem, writePair, machineMemory, BitVec.add_assoc] using headerLen, ?_, ?_, ?_, ?_⟩
  · have frame (q : Arm64.State) (m : Arm64.Memory) : nonvolatile (q.setMem m).advancePC = nonvolatile q := by
      cases q
      rfl
    exact (frame ready mem).trans ((nv_advance _).trans (nv_write_gpr _ 10 _ (by decide)))
  · have frame (q : Arm64.State) (m : Arm64.Memory) : (q.setMem m).advancePC.sp = q.sp := rfl
    exact frame ready mem
  · have frame (q : Arm64.State) (m : Arm64.Memory) : (q.setMem m).advancePC.vregs = q.vregs := rfl
    exact frame ready mem
  · have readySP : ready.sp = s.sp := rfl
    simp only [encodeHeaderEvents, pc, atStore, readySP, List.singleton_append]

end Rlp.ARM64
