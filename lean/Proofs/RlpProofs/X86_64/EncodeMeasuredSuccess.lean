import RlpProofs.X86_64.EncodeWriteOutput

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference Rlp.Baseline

def encodeUpperSuccessTrace (code output : Region) (sp items data scratch : Val) (iOff dOff : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  ((encodeStatusShape code.base ++ encodeCarryShape code.base scratch ++
    encodeCapacityShape code.base output.base output.bytes).map (stackEvent sp)) ++
    encodeWriteTrace code output sp items data scratch iOff dOff records bytes

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
/-- Follow the actual checked size, capacity, header, and emission paths
after the linked nested measure call has provided the scratch table. -/
theorem encode_measured_success
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before measured : Cpu} {sizes : Array Nat}
    (tick : Nat)
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (fields : EncodeMeasured place before measured items data scratch output iOff dOff records bytes)
    (measuredOK : rlp_measure records bytes scratch.bytes = .ok sizes)
    (fit : 24 + subtreeLength records bytes 0 < wordLimit)
    (room : 24 + subtreeLength records bytes 0 ≤ output.bytes) :
    ∃ out trace, trace = encodeUpperSuccessTrace place.code output (before.regs.get .rsp-56)
      items.base data.base scratch.base iOff dOff records bytes ∧ runUntilReturn place.code.base (permits authority) sequential
      (forwardWork records 0 records.size + 33) 0 tick measured = some (out, trace) ∧
      returned place before out ∧
      (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory out) (status out) ∧
      (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → out.mem.read a = measured.mem.read a) := by
  let base := place.code.base
  let call := Call.encode items data scratch output iOff dOff records bytes
  let root := subtreeLength records bytes 0
  let work := forwardWork records 0 records.size
  let writeEvents := encodeWriteTrace place.code output (before.regs.get .rsp-56)
    items.base data.base scratch.base iOff dOff records bytes
  let mark := stackEvent (before.regs.get .rsp-56)
  let post := fun out : Cpu => fun _ : List Event => returned place before out ∧
    call.resultAt (memory out) (status out) ∧
    (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → out.mem.read a = measured.mem.read a)
  have wf := entry.2.1.1.2.2.1
  obtain ⟨enough, rfl⟩ := successful_measure_sizes measuredOK
  have result : status measured = 0 ∧ LengthsAt measured.mem.read scratch (lengths records bytes) := by
    simpa [Call.resultAt, measuredOK] using fields.result
  have ready := encode_measured_memory entry fields
  have zero : measured.regs.get .rax = 0 := BitVec.eq_of_toNat_eq result.1
  have atZero : 0 < (lengths records bytes).size := by simpa only [lengths_size] using wf.nonempty
  have rootWord : WordAt measured.mem.read scratch.base 8 root := by
    have width : (lengths records bytes)[0] = root := by
      unfold root subtreeLength
      rw [Array.getElem?_eq_getElem atZero]
      rfl
    simpa only [Nat.mul_zero, Nat.add_zero, width] using result.2.2.2 ⟨0, atZero⟩
  have write := entry.2.2.1.2.2.2.2.2.2.2.2
  have fetch (off len : Nat) (inside : off+len ≤ image.size) :
      permits authority ⟨.fetch, base + BitVec.ofNat 64 off, len⟩ = true := encode_grants_fetch entry inside
  let afterStatus := fun out events =>
    events = ((encodeCarryShape base scratch.base ++ encodeCapacityShape base output.base output.bytes).map mark)
      ++ writeEvents ∧ post out events
  let afterCarry := fun out events => events = (encodeCapacityShape base output.base output.bytes).map mark
    ++ writeEvents ∧ post out events
  let afterCapacity := fun out events => events = writeEvents ∧ post out events
  obtain ⟨out, first, suffix, _, firstShape, run, answer⟩ :=
    encode_measure_status (post := afterStatus) (fuel := work+31) (tick := tick)
      fields.pc fields.live ready.code (encode_linked_pc entry (off := 0x563) (by decide +kernel))
      (fetch 0x3bf 3 (by decide +kernel)) (fetch 0x3c2 6 (by decide +kernel)) (by
        intro checked start live mem regs direction
        rw [if_pos zero] at start
        have fc : ∀ row ∈ [(0x3c8, 4), (0x3cc, 3), (0x3cf, 4), (0x3d3, 6)],
            permits authority ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
          intro row member
          apply fetch
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
        have readRoot : permits authority ⟨.read, checked.regs.get .rbp + 8, 8⟩ = true := by
          rw [regs, fields.scratchArg]
          apply permits_of_lanes
          intro lane inside
          change authority.readable (scratch.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 lane)
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          have space := result.2.2.1
          have count := wf.nonempty
          unfold scratchSize at space
          rw [lengths_size] at space
          exact (write _ (.inr ⟨scratch, by simp [Call.mutableRegions],
            code_address result.2.1.1 (by omega)⟩)).1
        obtain ⟨out, sizedEvents, rest, _, carryShape, run, answer⟩ :=
          encode_root_size_carry (post := afterCarry) (fuel := work+27) (tick := tick+2)
            start live (mem.symm ▸ ready.code) (by rw [mem, regs, fields.scratchArg]; exact rootWord)
            (encode_linked_pc entry (off := 0x55e) (by decide +kernel)) fc readRoot (by
              intro sizing pc live unchanged r9 kept df
              rw [if_neg (show ¬ wordLimit ≤ root+24 by change _+root < _ at fit; omega)] at pc
              have memory := unchanged.trans mem
              have arg (r : GPR) (a : r ≠ .r9) (b : r ≠ .r10) :
                  sizing.regs.get r = measured.regs.get r :=
                (kept r a b).trans (congrArg (Regs.get · r) regs)
              have outPtr := (arg .r13 (by decide) (by decide)).trans fields.outputArg
              have readCap : permits authority ⟨.read, sizing.regs.get .r13, 8⟩ = true := by
                rw [outPtr]
                apply permits_of_lanes
                intro i hi
                exact (write _ (.inr ⟨output, by simp [Call.mutableRegions],
                  code_address ready.outputSized.1 (by omega)⟩)).1
              have fCapacity : ∀ row ∈ [(0x3d9, 4), (0x3dd, 4), (0x3e1, 6), (0x3e7, 3), (0x3ea, 6)],
                  permits authority ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
                intro row member
                apply fetch
                simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
              obtain ⟨out, gates, tail, _, capacityShape, run, ending⟩ :=
                encode_capacity_guard (post := afterCapacity) (fuel := work+22) (tick := tick+2+4) pc live
                  (memory.symm ▸ ready.code) (by rw [memory, outPtr]; exact ready.outputSized.2.2.2)
                  r9 rootWord.1 (encode_linked_pc entry (off := 0x557) (by decide +kernel)) fCapacity readCap (by
                    intro writing steps _ start live same preserved dir
                    rw [if_neg (show ¬ output.bytes < root+24 from by change _+root ≤ _ at room; omega)] at start
                    have memEq := same.trans memory
                    have keep (r : GPR) (nr : r ≠ .r9) (nt : r ≠ .r10) :
                        writing.regs.get r = measured.regs.get r := (preserved r nt).trans (arg r nr nt)
                    obtain ⟨out, tail, shape, run, abi, value, frame⟩ := encode_write_output
                      (tick+2+4+steps) entry start live (memEq.symm ▸ ready.code)
                      ((keep .rsp (by decide) (by decide)).trans fields.stack)
                      (dir.trans (df.trans (direction.trans fields.direction)))
                      ((keep .r12 (by decide) (by decide)).trans fields.itemsArg)
                      ((keep .rbx (by decide) (by decide)).trans fields.dataArg)
                      ((keep .rbp (by decide) (by decide)).trans fields.scratchArg)
                      ((keep .r13 (by decide) (by decide)).trans fields.outputArg)
                      ((preserved .r9 (by decide)).trans r9)
                      (by rw [memEq]; exact ready.stack)
                      (memEq.symm ▸ ready.items) (memEq.symm ▸ ready.data) (memEq.symm ▸ result.2)
                      (memEq.symm ▸ ready.outputSized) enough fit room
                    exact ⟨out, tail, run, shape, abi, value, fun a away => (frame a away).trans
                      (congrArg (fun m : Mem => m.read a) memEq)⟩)
              rw [outPtr, (arg .rsp (by decide) (by decide)).trans fields.stack] at capacityShape
              exact ⟨out, gates++tail, run, by rw [capacityShape, ending.1], ending.2⟩)
        rw [regs, fields.scratchArg, fields.stack] at carryShape
        exact ⟨out, sizedEvents++rest, run,
          by rw [carryShape, answer.1, List.map_append, List.append_assoc], answer.2⟩)
  exact ⟨out, first++suffix, by
    rw [encodeUpperSuccessTrace, firstShape, fields.stack, answer.1]
    simp only [List.map_append, List.append_assoc, base, mark, writeEvents], run, answer.2⟩

end Rlp.X86_64
