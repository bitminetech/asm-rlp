import RlpProofs.ARM64.EncodeSerial

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Rlp.Baseline (Placement)
open Crypto.Baseline (Region Authority Preserves)

set_option maxRecDepth 16384 in
/-- Every permitted external schedule retires the same linked encode path and
retains the result, timing profile, and restored caller register state. -/
theorem encode_scheduled_result
    {items data scratch output : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray} {p : Placement} {authority : Authority}
    {state : Arm64.State} {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    (entry : Rlp.Baseline.Entry target .encode
      (.encode items data scratch output itemsOffset dataOffset records bytes) p authority state)
    (preserves : Preserves (p.footprint (.encode items data scratch output itemsOffset dataOffset records bytes)) external) :
    let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
    ∃ final trace, target.run p authority external call.instructionBound state = some (final,trace) ∧
      trace.length ≤ call.instructionBound ∧ returned p state final ∧
      call.resultAt (machineMemory final) (final.readReg64 .x0).toNat ∧ timing state trace ∧
      trace = encodeEvents p.code.base state.sp p.stack.base items data scratch output itemsOffset dataOffset records bytes ∧
      (external = (fun _ m => m) → ∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬output.Contains a →
        final.mem.read8 a = state.mem.read8 a) := by
  let call := Call.encode items data scratch output itemsOffset dataOffset records bytes
  have native : NativeEntry call p authority state := entry.2.2.2.2
  obtain ⟨serial, trace, path, cost, abi, result, observations, frame, _, _⟩ := encode_serial entry
  obtain ⟨final, run, cpu, agrees⟩ := path.scheduled preserves 0 call.instructionBound cost state rfl (fun _ _ => rfl)
  obtain ⟨live,pc,sp,nv,vectors⟩ := abi
  have resultReg : final.readReg64 .x0 = serial.readReg64 .x0 := (congrArg (·.readReg64 .x0) cpu).symm
  refine ⟨final, trace, run, cost, ⟨(congrArg Arm64.State.status cpu).symm.trans live,
    (congrArg Arm64.State.pc cpu).symm.trans pc, (congrArg Arm64.State.sp cpu).symm.trans sp,
    (congrArg nonvolatile cpu).symm.trans nv, (congrArg Arm64.State.vregs cpu).symm.trans vectors⟩,
    ?_, path.linked_timing native.loaded, observations, ?_⟩
  · rw [resultReg]
    exact call.resultAt_transport entry.2.1 result (by
      intro r member a contained
      have inside : p.footprint call a := ⟨r, by
        simp only [Placement.footprint, List.mem_cons]
        exact .inr (.inr (List.mem_append_right _ member)), contained⟩
      change serial.mem.read8 a = final.mem.read8 a
      simp only [Arm64.Memory.read8, agrees a inside])
  · intro identity
    rw [identity] at run
    have serialRun := path.identity 0 call.instructionBound cost
    have exactFinal : final = serial := congrArg Prod.fst (Option.some.inj (run.symm.trans serialRun))
    rw [exactFinal]
    exact frame

end Rlp.ARM64
