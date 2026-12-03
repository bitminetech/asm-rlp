import RlpProofs.ARM64.MeasureLeaf
import RlpProofs.ARM64.MeasurePrefix
import RlpReference.Measure

namespace Rlp.ARM64

open Rlp.Layout Rlp.Reference

private theorem read_setPC (state : Arm64.State) (pc : Addr) (r : Arm64.Reg) :
    (state.setPC pc).readReg64 r = state.readReg64 r := by cases state; cases r <;> rfl

set_option maxRecDepth 16384 in
private theorem measure_regular_bytes {base : Addr} {state : Arm64.State} {length : Nat}
    (pc : state.pc = base + 0x2a8)
    (loaded : (program base).CodeLoaded state.mem) (running : state.status = .Running)
    (input : (state.readReg64 .x11).toNat = length) :
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ KeepsRegs measureRegs state after ∧
      after.readReg64 .x13 = BitVec.ofNat 64 (prefixSize length + length) ∧
      after.pc = (if wordLimit ≤ prefixSize length + length then base + 0x340 else base + 0x328) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length ≤ 10 ∧
          (∀ event ∈ trace, event.writes = [])) := by
  obtain ⟨checked, steps, memory, live, stack, kept, value, next, traceProof⟩ :=
    measure_prefix_length .byteString pc loaded running
  change (state.readReg64 HeaderSite.byteString.source).toNat = length at input
  rw [input] at value next
  by_cases overflow : wordLimit ≤ prefixSize length + length
  · refine ⟨checked, steps, memory, live, stack, kept, value, ?_, ?_⟩
    · simpa [overflow] using next
    · intro P ret code
      obtain ⟨trace, path, count, safe⟩ := traceProof (ret := ret) code
      exact ⟨trace, path, by omega, fun e h => (safe e h).2⟩
  · have atJump : checked.pc = base + 0x2cc := by simpa [overflow] using next
    have jump := measure_byte_prefix_jump atJump (memory.symm ▸ loaded) live
    let result := checked.setPC (base + 0x328)
    have finalKeeps : KeepsRegs measureRegs checked result :=
      fun r _ => read_setPC checked (base + 0x328) (.gpr r)
    refine ⟨result, steps_then steps (.step jump (.refl _)),
      memory, live, stack, kept.trans finalKeeps, ?_, ?_, ?_⟩
    · exact (read_setPC checked _ .x13).trans value
    · rw [if_neg overflow]
      rfl
    · intro P ret code
      obtain ⟨trace, path, count, safe⟩ := traceProof (ret := ret) code
      let inst : Arm64.Instr := .b 0x5c
      have branch := ProtectedRetirement.of_step (by decide)
        (by decide +kernel : imageInstruction 0x2cc = some inst) atJump (memory.symm ▸ loaded)
        live (by exact live) jump (by rfl) (fetch_protected code (by decide) atJump)
        (by simp [Crypto.ARM64.Imported.ProtectedAccesses, inst, Crypto.ARM64.Imported.dataAccesses])
      refine ⟨trace ++ [observation inst checked], path.append (.next branch rfl (.empty _)),
        by simp [count], ?_⟩
      intro e h
      rcases List.mem_append.mp h with earlier | later
      · exact (safe e earlier).2
      · have eq := List.mem_singleton.mp later
        subst e
        rfl

/-- Execute the complete byte-record length path, including the live payload
read for singleton values. The encoded length matches the reference. -/
theorem measure_bytes_length {base items : Addr} {state : Arm64.State}
    {itemsOffset index offset length : Nat} {data : ByteArray}
    (pc : state.pc = base + 0x288) (loaded : (program base).CodeLoaded state.mem)
    (running : state.status = .Running)
    (record : state.readReg64 .x8 = items + BitVec.ofNat 64 (itemsOffset + 32 * index))
    (word : WordAt (machineMemory state) items (itemsOffset + 32 * index + 16) length)
    (readable : state.mem.canRead (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16)) 8 = true)
    (payload : length = 1 →
      state.mem.canRead (state.readReg64 .x5 + state.readReg64 .x10) 1 = true ∧
      (state.mem.read8 (state.readReg64 .x5 + state.readReg64 .x10)).toNat = data[offset]!.toNat) :
    let expected := leafLength data offset length
    ∃ after, Arm64.Steps (program base) state after ∧ after.mem = state.mem ∧
      after.status = .Running ∧ after.sp = state.sp ∧ KeepsRegs measureRegs state after ∧
      after.readReg64 .x13 = BitVec.ofNat 64 expected ∧
      after.pc = (if wordLimit ≤ expected then base + 0x340 else base + 0x328) ∧
      (∀ {P : Addr → Prop} {ret : Addr}, CodeProtected P base →
        (∀ lane, lane < 8 → P (items + BitVec.ofNat 64 (itemsOffset + 32 * index + 16 + lane))) →
        (length = 1 → P (state.readReg64 .x5 + state.readReg64 .x10)) →
        ∃ trace, ProtectedPrefix P base ret state trace after ∧ trace.length ≤ 16 ∧
          (∀ event ∈ trace, event.writes = [])) := by
  obtain ⟨prepared, head, memory, stack, live, regs, next, firstTrace⟩ :=
    measure_leaf_length pc loaded running record word readable
  have held : KeepsRegs measureRegs state prepared :=
    (KeepsRegs.word_write 11 _ (by decide)).trans (KeepsRegs.of_regfile regs)
  have stored : (prepared.readReg64 .x11).toNat = length := by
    have read : prepared.readReg64 .x11 = BitVec.ofNat 64 length := by
      rw [show prepared.readReg64 .x11 =
          (state.writeReg64 .x11 (BitVec.ofNat 64 length)).readReg64 .x11 from by
        simp only [Arm64.State.readReg64, regs]]
      simp (config := {decide := true}) [Arm64.Reg.x11]
    rw [read, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt word.1
  by_cases one : length = 1
  · rw [if_pos one] at next
    obtain ⟨canRead, byte⟩ := payload one
    have address : prepared.readReg64 .x5 + prepared.readReg64 .x10 =
        state.readReg64 .x5 + state.readReg64 .x10 := by
      rw [show prepared.readReg64 .x5 = state.readReg64 .x5 from held 5 (by decide)]
      have same : prepared.readReg64 .x10 =
          (state.writeReg64 .x11 (BitVec.ofNat 64 length)).readReg64 .x10 := by
        simp only [Arm64.State.readReg64, regs]
      rw [same]
      simp (config := {decide := true}) [Arm64.Reg.x10, Arm64.Reg.x11]
    have allowed : prepared.mem.canRead (prepared.readReg64 .x5 + prepared.readReg64 .x10) 1 = true := by
      rwa [memory, address]
    obtain ⟨selected, test, same, sp, live', atNext, smallValue, input, retained, testedTrace⟩ :=
      measure_singleton next (memory.symm ▸ loaded) live allowed
    have byteCorrect : (prepared.mem.read8 (prepared.readReg64 .x5 + prepared.readReg64 .x10)).toNat =
        data[offset]!.toNat := by rwa [memory, address]
    rw [byteCorrect] at atNext smallValue
    have byteLT : data[offset]! < 0x80 ↔ data[offset]!.toNat < 128 := by rfl
    by_cases low : data[offset]!.toNat < 128
    · rw [if_pos low] at atNext
      have short : leafLength data offset length = 1 := by simp [leafLength, one, byteLT.mpr low]
      refine ⟨selected, steps_then head test, same.trans memory, live', sp.trans stack,
        held.trans retained, by rw [short]; exact smallValue low, ?_, ?_⟩
      · rw [short, if_neg (by decide : ¬wordLimit ≤ 1)]
        exact atNext
      · intro P ret code grant payloadGrant
        obtain ⟨first, firstPath, n, firstWrites⟩ := firstTrace (ret := ret) code grant
        obtain ⟨second, tail, m, _, tailWrites⟩ := testedTrace (ret := ret) code
          (by rw [address]; exact payloadGrant one)
        rw [byteCorrect, if_pos low] at m
        exact ⟨first ++ second, firstPath.append tail, by simp [n, m],
          fun e h => (List.mem_append.mp h).elim (firstWrites e) (tailWrites e)⟩
    · rw [if_neg low] at atNext
      have regular : leafLength data offset length = prefixSize length + length := by
        have high : ¬data[offset]! < 0x80 := fun h => low (byteLT.mp h)
        simp [leafLength, one, high]
      obtain ⟨after, tail, frame, active, stack', kept, result, endPC, regularTrace⟩ :=
        measure_regular_bytes atNext ((same.trans memory).symm ▸ loaded) live'
          ((congrArg BitVec.toNat input).trans stored)
      rw [regular]
      refine ⟨after, steps_then head (steps_then test tail), frame.trans (same.trans memory),
        active, stack'.trans (sp.trans stack), held.trans (retained.trans kept), result, endPC, ?_⟩
      intro P ret code grant payloadGrant
      obtain ⟨first, headPath, n, firstWrites⟩ := firstTrace (ret := ret) code grant
      obtain ⟨second, testPath, m, _, testWrites⟩ := testedTrace (ret := ret) code
        (by rw [address]; exact payloadGrant one)
      obtain ⟨third, headerPath, k, headerWrites⟩ := regularTrace (ret := ret) code
      rw [byteCorrect, if_neg low] at m
      refine ⟨(first ++ second) ++ third, (headPath.append testPath).append headerPath, ?_, ?_⟩
      · simp only [List.length_append, n, m]
        omega
      · intro e h
        rcases List.mem_append.mp h with earlier | last
        · exact (List.mem_append.mp earlier).elim (firstWrites e) (testWrites e)
        · exact headerWrites e last
  · rw [if_neg one] at next
    obtain ⟨after, tail, frame, active, stack', kept, result, endPC, regularTrace⟩ :=
      measure_regular_bytes next (memory.symm ▸ loaded) live stored
    have regular : leafLength data offset length = prefixSize length + length := by
      simp [leafLength, one]
    rw [regular]
    refine ⟨after, steps_then head tail, frame.trans memory, active, stack'.trans stack,
      held.trans kept, result, endPC, ?_⟩
    intro P ret code grant _
    obtain ⟨first, firstPath, n, firstWrites⟩ := firstTrace (ret := ret) code grant
    obtain ⟨second, tail, m, tailWrites⟩ := regularTrace (ret := ret) code
    refine ⟨first ++ second, firstPath.append tail, ?_, ?_⟩
    · simp only [List.length_append, n]
      omega
    · intro e h
      exact (List.mem_append.mp h).elim (firstWrites e) (tailWrites e)

end Rlp.ARM64
