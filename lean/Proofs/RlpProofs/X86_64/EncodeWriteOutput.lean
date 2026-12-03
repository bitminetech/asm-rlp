import RlpProofs.X86_64.EncodeForwardEntry

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference Rlp.Baseline

def encodeWriteTrace (code output : Region) (sp items data scratch : Val) (iOff dOff : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  (encodeHeaderShape code.base output.base).map (stackEvent sp) ++
    encodeForwardTrace code output sp items data scratch iOff dOff records bytes

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- From the successful native capacity branch, write the header and
payload, then restore the caller. Unrelated memory is preserved. -/
theorem encode_write_output
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before state : Cpu}
    (tick : Nat)
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (pc : state.rip = place.code.base + 0x3f0) (live : state.ms = none)
    (code : ImageLoaded place.code.base state.mem)
    (stack : state.regs.get .rsp = before.regs.get .rsp - 56)
    (df : state.flags.df = before.flags.df)
    (it : state.regs.get .r12 = items.base) (input : state.regs.get .rbx = data.base)
    (sc : state.regs.get .rbp = scratch.base) (dest : state.regs.get .r13 = output.base)
    (rootReg : state.regs.get .r9 = BitVec.ofNat 64 (subtreeLength records bytes 0))
    (saved : ∀ a, place.stack.Contains a →
      state.mem.read a = (encodeMeasureReady place.code.base before).mem.read a)
    (rows : ItemsAt state.mem.read items iOff records) (source : ByteListAt state.mem.read data dOff bytes)
    (measured : LengthsAt state.mem.read scratch (lengths records bytes))
    (sized : Sized state.mem.read output)
    (enough : scratchSize records.size ≤ scratch.bytes)
    (fit : 24 + subtreeLength records bytes 0 < wordLimit)
    (room : 24 + subtreeLength records bytes 0 ≤ output.bytes) :
    ∃ final trace, trace = encodeWriteTrace place.code output (before.regs.get .rsp-56)
      items.base data.base scratch.base iOff dOff records bytes ∧ runUntilReturn place.code.base (permits authority) sequential
      (forwardWork records 0 records.size + 22) 0 tick state = some (final, trace) ∧
      returned place before final ∧
      (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory final) (status final) ∧
      (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → final.mem.read a = state.mem.read a) := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  let root := subtreeLength records bytes 0
  let post := fun final : Cpu => fun suffix : List Event =>
    suffix = encodeForwardTrace place.code output (before.regs.get .rsp-56)
      items.base data.base scratch.base iOff dOff records bytes ∧ returned place before final ∧
    call.resultAt (memory final) (status final) ∧
    (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → final.mem.read a = state.mem.read a)
  have sep := entry.2.2.1.2.2.2.2.2.1
  have stackSep : place.stack.Disjoint output :=
    (List.pairwise_cons.mp sep.1).1 output (by simp [call, Call.mutableRegions])
  have scratchSep : scratch.Disjoint output :=
    (List.pairwise_cons.mp (List.pairwise_cons.mp sep.1).2).1 output (by simp [call, Call.mutableRegions])
  have itemSep := sep.2 output (by simp [call, Call.mutableRegions]) items (by simp [call, Call.inputs])
  have inputSep := sep.2 output (by simp [call, Call.mutableRegions]) data (by simp [call, Call.inputs])
  have codeSep := sep.2 output (by simp [call, Call.mutableRegions]) place.code (by simp)
  have writable := entry.2.2.1.2.2.2.2.2.2.2.2
  have write (off : Nat) (h : off+8 ≤ 24) :
      permits authority ⟨.write, state.regs.get .r13 + BitVec.ofNat 64 off, 8⟩ = true := by
    apply permits_of_lanes
    intro j bound
    rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (writable _ (.inr ⟨output, by simp [call, Call.mutableRegions], code_address sized.1 (by omega)⟩)).2
  have outside : ∀ delta ∈ [8, 16], ∀ lane < 8,
      ¬place.code.Contains (state.regs.get .r13 + BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
    intro d member j hj
    rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add]
    intro codeByte
    have limit : d+j < output.bytes := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl <;> omega
    exact codeSep _ ⟨code_address sized.1 limit, codeByte⟩
  obtain ⟨out, header, body, _, headerShape, run, result⟩ := encode_output_header
    (post := post) (fuel := forwardWork records 0 records.size+20) (tick := tick)
      pc live code entry.2.2.1.1 entry.2.2.2.2.codeSize rootReg
      (encode_grants_fetch entry (by decide +kernel)) (encode_grants_fetch entry (by decide +kernel))
      (write 8 (by decide)) (write 16 (by decide)) outside (by
        intro next pc live mem regs flags code
        have patched : next.mem = headerMemory state.mem output root := by
          rw [mem, dest]
          rfl
        have untouched (a : Val) (away : ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a) : next.mem.read a = state.mem.read a := by
          rw [patched]
          exact headerMemory.frame_exact sized.1 room away
        have outsideOutput (a : Val) (away : ¬ output.Contains a) : next.mem.read a = state.mem.read a :=
          untouched a (fun h => away (encodedWrite_inside sized.1 room h))
        obtain ⟨sized, offset, count⟩ := headerMemory.words sized (by omega : root < wordLimit)
        obtain ⟨out, tail, exactShape, run, abi, result, frame⟩ := encode_finish_forward (tick+2) entry pc live code
          (by rwa [regs]) (by rwa [flags]) (by rwa [regs]) (by rwa [regs]) (by rwa [regs]) (by rwa [regs])
          (fun a ha => (outsideOutput a (fun overlap => stackSep a ⟨ha, overlap⟩)).trans (saved a ha))
          (rows.transport (fun a ha => (outsideOutput a (fun overlap => itemSep a ⟨overlap, ha⟩)).symm))
          (source.transport (fun a ha => (outsideOutput a (fun overlap => inputSep a ⟨overlap, ha⟩)).symm))
          (measured.transport (fun a ha => (outsideOutput a (fun overlap => scratchSep a ⟨ha, overlap⟩)).symm))
          (by rwa [patched]) (by rwa [patched]) (by rwa [patched]) enough fit room
        exact ⟨out, tail, run, exactShape, abi, result, fun a away => (frame a away).trans (untouched a away)⟩)
  exact ⟨out, header++body, by rw [encodeWriteTrace, headerShape, result.1, dest, stack], run, result.2⟩

end Rlp.X86_64
