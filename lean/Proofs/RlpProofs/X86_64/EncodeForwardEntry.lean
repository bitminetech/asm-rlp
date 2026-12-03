import RlpProofs.X86_64.EncodeForwardWork
import RlpProofs.X86_64.EncodeRefusal
import RlpProofs.X86_64.EncodeLoopInit
import RlpProofs.X86_64.EncodeHeaderMemory

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference Rlp.Baseline

private theorem shiftWord {m : Memory} {base : Val} {off lane value : Nat}
    (old : WordAt m base (off+lane) value) :
    WordAt m (base + BitVec.ofNat 64 off) lane value := by
  refine ⟨old.1, fun j => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact old.2 j

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2100000 in
/-- Derive all forward-writer grants and data facts directly from the
admitted linked invocation and its initialized measured scratch table. -/
theorem encode_forward_layout
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {initial : Mem}
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (rows : ItemsAt initial.read items iOff records) (source : ByteListAt initial.read data dOff bytes)
    (measured : LengthsAt initial.read scratch (lengths records bytes))
    (outValid : output.Valid) (room : 24 + encodedLength records bytes records.size ≤ output.bytes)
    (fits : 24 + encodedLength records bytes records.size < wordLimit) :
    ForwardLayout place.code output authority records bytes
      (items.base + BitVec.ofNat 64 iOff) (data.base + BitVec.ofNat 64 dOff) (scratch.base+8) initial := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  obtain ⟨code, stack, link, ret, linkInside, sep, executable, read, write⟩ := entry.2.2.1
  have size := entry.2.2.2.2.codeSize
  have count := rows.1.2.2.2.2.2.1
  have rowLimit := rows.1.2.2.2.1
  have inputLimit : dOff + bytes.size ≤ data.bytes := by simpa using source.1.2.2.2.1
  have scratchLimit : 8 + 8*records.size ≤ scratch.bytes := by
    have existsScratch := measured.2.1
    simpa [scratchSize, lengths_size] using existsScratch
  have outputCode := sep.2 output (by simp [call, Call.mutableRegions]) place.code (by simp)
  have outputItems := sep.2 output (by simp [call, Call.mutableRegions]) items
    (by simp [call, Call.inputs])
  have outputData := sep.2 output (by simp [call, Call.mutableRegions]) data
    (by simp [call, Call.inputs])
  have scratchOutput : scratch.Disjoint output := (List.pairwise_cons.mp (List.pairwise_cons.mp sep.1).2).1
    output (by simp [call, Call.mutableRegions])
  have outLane (j : Nat) (inside : j < encodedLength records bytes records.size) :
      output.Contains (output.base + BitVec.ofNat 64 (24+j)) := code_address outValid (by omega)
  have itemLane (j : Nat) (inside : j < 32*records.size) :
      items.Contains (items.base + BitVec.ofNat 64 iOff + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address rows.1.1.1 (by omega)
  have dataLane (j : Nat) (inside : j < bytes.size) :
      data.Contains (data.base + BitVec.ofNat 64 dOff + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address source.1.1.1 (by omega)
  have scratchLane (j : Nat) (inside : j < 8*records.size) :
      scratch.Contains (scratch.base + 8 + BitVec.ofNat 64 j) := by
    change scratch.Contains (scratch.base + BitVec.ofNat 64 8 + BitVec.ofNat 64 j)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address measured.1.1 (by omega)
  refine ⟨entry.2.1.1.2.2.1, code, size, count, fits, ?_, executable, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off inside
    exact encode_linked_pc entry inside
  · intro i hi
    have eq : records[i] = recordAt records i := by unfold recordAt; rw [Array.getElem?_eq_getElem hi]; rfl
    obtain ⟨kind, offset, length, n⟩ := rows.2 ⟨i,hi⟩
    simp only [eq] at kind offset length n
    exact ⟨shiftWord kind, shiftWord (by simpa only [Nat.add_assoc] using offset),
      shiftWord (by simpa only [Nat.add_assoc] using length), shiftWord (by simpa only [Nat.add_assoc] using n)⟩
  · intro i hi
    have haveSize : i < (lengths records bytes).size := by rwa [lengths_size]
    have eq : (lengths records bytes)[i] = subtreeLength records bytes i := by
      unfold subtreeLength
      rw [Array.getElem?_eq_getElem haveSize]
      rfl
    exact shiftWord (by simpa only [eq] using measured.2.2 ⟨i, haveSize⟩)
  · intro i
    rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact source.2 i
  · intro j hj
    apply read
    exact .inl (.inl (.inr (code_address (subregion rows.1.1.1 rowLimit (by omega)).1 hj)))
  · intro j hj
    exact (write _ (.inr ⟨scratch, by simp [call, Call.mutableRegions], scratchLane j hj⟩)).1
  · intro j hj
    apply read
    refine .inl (.inr (.inr ?_))
    simpa only [Nat.one_mul] using
      code_address (subregion source.1.1.1 inputLimit (by omega)).1 hj
  · intro j hj
    exact (write _ (.inr ⟨output, by simp [call, Call.mutableRegions], outLane j hj⟩)).2
  · intro j hj hc
    exact outputCode _ ⟨outLane j hj, hc⟩
  · intro i hi j hj eq
    exact outputItems _ ⟨outLane j hj, eq ▸ itemLane i hi⟩
  · intro i hi j hj eq
    exact scratchOutput _ ⟨eq ▸ scratchLane i hi, outLane j hj⟩
  · intro i hi j hj eq
    exact outputData _ ⟨outLane j hj, eq ▸ dataLane i hi⟩

def encodeForwardTrace (code output : Region) (sp items data scratch : Val) (iOff dOff : Nat)
    (records : Array Record) (bytes : ByteArray) : List Event :=
  ((encodeInitShape code.base items data ++
    forwardShape code output (items + BitVec.ofNat 64 iOff) (data + BitVec.ofNat 64 dOff) (scratch+8)
      records bytes 0 records.size).map (stackEvent sp)) ++ encodeExitTrace code.base sp .success

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
/-- Start the linked forward writer from the completed output header and
return through the actual restored caller frame. -/
theorem encode_finish_forward
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before header : Cpu}
    (tick : Nat)
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before)
    (pc : header.rip = place.code.base + 0x3fc) (live : header.ms = none)
    (loaded : ImageLoaded place.code.base header.mem)
    (stack : header.regs.get .rsp = before.regs.get .rsp - 56)
    (df : header.flags.df = before.flags.df)
    (argItems : header.regs.get .r12 = items.base) (argData : header.regs.get .rbx = data.base)
    (argScratch : header.regs.get .rbp = scratch.base) (argOutput : header.regs.get .r13 = output.base)
    (saved : ∀ a, place.stack.Contains a →
      header.mem.read a = (encodeMeasureReady place.code.base before).mem.read a)
    (rows : ItemsAt header.mem.read items iOff records) (source : ByteListAt header.mem.read data dOff bytes)
    (measured : LengthsAt header.mem.read scratch (lengths records bytes))
    (sized : Sized header.mem.read output)
    (off : WordAt header.mem.read output.base 8 24)
    (count : WordAt header.mem.read output.base 16 (subtreeLength records bytes 0))
    (enough : scratchSize records.size ≤ scratch.bytes)
    (fit : 24 + subtreeLength records bytes 0 < wordLimit)
    (room : 24 + subtreeLength records bytes 0 ≤ output.bytes) :
    ∃ final trace, trace = encodeForwardTrace place.code output (before.regs.get .rsp-56)
      items.base data.base scratch.base iOff dOff records bytes ∧ runUntilReturn place.code.base (permits authority) sequential
      (forwardWork records 0 records.size + 20) 0 tick header = some (final, trace) ∧
      returned place before final ∧
      (Call.encode items data scratch output iOff dOff records bytes).resultAt (memory final) (status final) ∧
      (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → final.mem.read a = header.mem.read a) := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  let b := place.code.base
  let table := items.base + BitVec.ofNat 64 iOff
  let input := data.base + BitVec.ofNat 64 dOff
  let lengthsBase := scratch.base + 8
  let sp := before.regs.get .rsp - 56
  let post := fun out : Cpu => fun suffix : List Event =>
    suffix = encodeExitTrace b sp .success ∧ returned place before out ∧
    call.resultAt (memory out) (status out) ∧
    (∀ a, ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a → out.mem.read a = header.mem.read a)
  let attached := fun out events => ∃ head tail,
    head = (forwardShape place.code output table input lengthsBase records bytes 0 records.size).map (stackEvent sp) ∧
    events = head ++ tail ∧ post out tail
  have wf := entry.2.1.1.2.2.1
  obtain ⟨reference, size⟩ := encode_stream wf scratch.bytes output.bytes enough fit room
  change encodedLength records bytes records.size = subtreeLength records bytes 0 at size
  have layout := encode_forward_layout entry rows source measured sized.1 (by rwa [size]) (by rwa [size])
  have sep := entry.2.2.1.2.2.2.2.2.1
  have read := entry.2.2.1.2.2.2.2.2.2.2.1
  have stackOut : place.stack.Disjoint output :=
    (List.pairwise_cons.mp sep.1).1 output (by simp [call, Call.mutableRegions])
  have headRead {r : Region} {start : Nat} (use : r = items ∨ r = data) (within : start+8 ≤ 24)
      (valid : (Region.mk r.base 24).Valid) :
      permits authority ⟨.read, r.base + BitVec.ofNat 64 start, 8⟩ = true := by
    apply permits_of_lanes
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have lane := code_address valid (show start+i < 24 by omega)
    apply read
    rcases use with eh | eh <;> subst r
    · exact .inl (.inl (.inl lane))
    · exact .inl (.inr (.inl lane))
  have itemHeader : (Region.mk items.base 24).Valid := by
    have valid := rows.1.1.1
    have lo := rows.1.2.1
    have hi := rows.1.2.2.2.1
    unfold Region.Valid at valid ⊢
    dsimp only
    omega
  have dataHeader : (Region.mk data.base 24).Valid := by
    have valid := source.1.1.1
    have lo := source.1.2.1
    have hi := source.1.2.2.2.1
    unfold Region.Valid at valid ⊢
    dsimp only
    omega
  have fetch : ∀ row ∈ [(0x3fc, 4), (0x400, 5), (0x405, 5), (0x40a, 3), (0x40d, 4), (0x411, 3),
      (0x414, 4), (0x418, 3)], permits authority ⟨.fetch, b + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply layout.fetch
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨out, init, rest, _, initShape, run, result⟩ := encode_loop_init (post := attached)
    (fuel := 10+forwardWork records 0 records.size+2) (tick := tick) pc live loaded
    (by rw [argItems]; exact rows.1.2.2.2.2.1)
    (by rw [argItems]; exact rows.1.2.2.2.2.2)
    (by rw [argData]; exact source.1.2.2.2.2.1) fetch
    (by rw [argItems]; exact headRead (.inl rfl) (by decide) itemHeader)
    (by rw [argItems]; exact headRead (.inl rfl) (by decide) itemHeader)
    (by rw [argData]; exact headRead (.inr rfl) (by decide) dataHeader) (by
      intro loop pc live mem it dat n dest sc pos stk d
      have cursor : ForwardCursor place.code output records bytes table input lengthsBase sp header 0 loop := by
        refine ⟨?_, ?_, ?_, stk.trans stack, pos, n, ?_, d, live, mem.symm ▸ loaded,
          mem.symm ▸ EncodedPrefix.start header.mem.read output records bytes⟩
        · rwa [argItems] at it
        · rwa [argData] at dat
        · rwa [argScratch] at sc
        · rwa [argOutput] at dest
      obtain ⟨out, head, tail, shape, run, fields⟩ := encode_forward_run (post := post) (fuel := 10) (tick := tick+8)
        layout cursor (Nat.zero_add _) pc (by
          intro next t pc stopped
          have unchanged (a : Val) (away : ¬ (Region.mk (output.base+8) (16+subtreeLength records bytes 0)).Contains a) :
              next.mem.read a = header.mem.read a := by
            apply stopped.emitted.retained
            intro j hj eq
            change j < encodedLength records bytes records.size at hj
            rw [size] at hj
            exact away (eq.symm ▸ encodedWrite_lane sized.1 room (by omega) (by omega))
          obtain ⟨final, ticks, exitShape, run, finalPC, finalStack, finalMem, finalLive, finalDir, abi, rax⟩ :=
            encode_error_status_return .success t entry pc stopped.loaded stopped.live stopped.stack (by
              intro a covered
              exact (unchanged a (fun overlaps => stackOut a ⟨covered, encodedWrite_inside sized.1 room overlaps⟩)).trans (saved a covered))
          obtain ⟨wire, wireRef, outputLayout⟩ := stopped.emitted.completed wf enough fit room sized off count
          refine ⟨final, ticks, run, exitShape, ⟨finalPC, finalStack, abi,
            finalDir.trans (stopped.direction.trans (df.trans entry.2.2.2.2.df)), finalLive⟩, ?_, ?_⟩
          · have success : status final = 0 := congrArg BitVec.toNat rax
            simpa only [call, Call.resultAt, wireRef, memory, finalMem] using And.intro success outputLayout
          · rw [finalMem]
            exact unchanged)
      exact ⟨out, head++tail, run, head, tail, shape, rfl, fields⟩)
  obtain ⟨head, tail, shape, rfl, result⟩ := result
  refine ⟨out, init++head++tail, ?_, ?_, result.2⟩
  · rw [encodeForwardTrace, List.map_append, initShape, shape, result.1, argItems, argData, stack]
  · have budget : 10+forwardWork records 0 records.size+2+8 = forwardWork records 0 records.size+20 := by omega
    simpa only [← budget, List.append_assoc] using run

end Rlp.X86_64
