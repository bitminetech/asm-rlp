import RlpProofs.X86_64.EncodeForwardState

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

def forwardStepShape (code output : Region) (table input scratch : Val)
    (records : Array Record) (data : ByteArray) (i : Nat) : List Event :=
  recordGuardShape code.base ++
    encodeRecordShape code.base table input scratch (output.base + BitVec.ofNat 64 (24+encodedLength records data i))
      records data i ++ advanceShape code.base

def forwardShape (code output : Region) (table input scratch : Val)
    (records : Array Record) (data : ByteArray) (first : Nat) : Nat → List Event
  | 0 => recordGuardShape code.base
  | n+1 => forwardStepShape code output table input scratch records data first ++
      forwardShape code output table input scratch records data (first+1) n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- One linked traversal iteration checks the record count, emits the
selected record, then advances to the next native loop entry. -/
theorem encode_forward_step
    {code output : Region} {authority : Authority} {records : Array Record} {data : ByteArray}
    {table input scratch stack : Val} {initial state : Cpu} {i fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (layout : ForwardLayout code output authority records data table input scratch initial.mem)
    (cursor : ForwardCursor code output records data table input scratch stack initial i state)
    (inside : i < records.size) (pc : state.rip = code.base + 0x41b)
    (continues : ∀ next t, next.rip = code.base + 0x41b →
      ForwardCursor code output records data table input scratch stack initial (i+1) next →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (forwardStepShape code output table input scratch records data i).map
      (stackEvent stack) ∧ runUntilReturn code.base (permits authority) sequential
      (fuel + encodeRecordWork (recordAt records i) + 9) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  let a := permits authority
  let work := encodeRecordWork (recordAt records i)
  let mark := stackEvent stack
  let recordShape := encodeRecordShape code.base table input scratch
    (output.base + BitVec.ofNat 64 (24+encodedLength records data i)) records data i
  let attached := fun (shape : List Event) out events => ∃ head tail, head = shape.map mark ∧
    events = head ++ tail ∧ post out tail
  have indexFits : i < wordLimit := by have := layout.countFits; omega
  have fullFit := layout.fits
  have bound := encodedLength_le (records := records) (data := data) (show i+1 ≤ records.size by omega)
  have nextLen := encodedLength_next records data i
  have pieceFit : (wirePiece records data i).size < wordLimit := by omega
  have nextFit : 24 + encodedLength records data (i+1) < 2^64 := by change _ < 2^64 at fullFit; omega
  obtain ⟨out, test, rest, _, testShape, run, result⟩ := encode_record_guard
    (post := attached (recordShape ++ advanceShape code.base)) (fuel := fuel+work+7) (tick := tick) pc cursor.live cursor.loaded
    cursor.index indexFits cursor.count layout.countFits (layout.canonicalPC _ (by decide +kernel))
    (layout.fetch (off := 0x41b) (by decide +kernel)) (layout.fetch (off := 0x41e) (by decide +kernel)) (by
      intro branch reach live mem regs dir
      rw [if_neg (Nat.not_le_of_gt inside)] at reach
      have tableBase : branch.regs.get .r12 = table := by rw [regs, cursor.table]
      have inputBase : branch.regs.get .rbx = input := by rw [regs, cursor.input]
      have scratchBase : branch.regs.get .rbp = scratch := by rw [regs, cursor.scratch]
      have dest (j : Nat) : branch.regs.get .r14 + BitVec.ofNat 64 j =
          output.base + BitVec.ofNat 64 (24+(encodedLength records data i+j)) := by
        rw [regs, cursor.dest, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
      have ptr : branch.regs.get .r14 =
          output.base + BitVec.ofNat 64 (24+encodedLength records data i) := by rw [regs, cursor.dest]
      obtain ⟨row, slot, source⟩ := layout.tables cursor inside
      have readSlot : a ⟨.read, branch.regs.get .rbp + BitVec.ofNat 64 (8*i), 8⟩ = true := by
        apply permits_of_lanes
        intro j hj
        rw [scratchBase, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact layout.readScratch _ (by omega)
      have stackAt : branch.regs.get .rsp = stack := by rw [regs, cursor.stack]
      obtain ⟨out, head, rest, headShape, run, result⟩ :=
        encode_record_piece (post := attached (advanceShape code.base))
        (fuel := fuel+2) (tick := tick+2) inside layout.wellFormed reach live (mem.symm ▸ cursor.loaded)
        layout.codeValid layout.codeFits (by rw [regs, cursor.index])
        (by rwa [tableBase, mem]) (by rwa [scratchBase, mem])
        (by intro j hj; rw [tableBase]; exact layout.readTable _ (by omega))
        readSlot (by rwa [inputBase, mem]) pieceFit layout.canonicalPC layout.exec
        (by rw [inputBase]; exact layout.readData)
        (fun j hj => by rw [dest]; exact layout.writeOutput _ (layout.window inside hj))
        (fun j hj => by rw [dest]; exact layout.outputOutside _ (layout.window inside hj))
        (fun j hj k hk => by rw [inputBase, dest]; exact layout.keepInput j hj _ (layout.window inside hk)) (by
          intro last t pc live lastDest stable emitted df loaded
          rw [ptr, mem] at emitted
          obtain ⟨bytes, frame⟩ := emitted.at_cursor
          have all := cursor.emitted.append inside nextFit bytes frame
          have ip := (stable .r15 (by simp)).trans (by rw [regs, cursor.index])
          obtain ⟨out, advance, tail, _, advanceMatches, run, result⟩ := encode_advance (post := post) (fuel := fuel) (tick := t)
            pc live loaded ip (layout.fetch (off := 0x54b) (by decide +kernel))
            (layout.fetch (off := 0x54e) (by decide +kernel)) (layout.canonicalPC _ (by decide +kernel)) (by
              intro next pc live memory index same dirNext
              apply continues next (t+2) pc
              refine ⟨?_, ?_, ?_, ?_, index, ?_, ?_, ?_, live, memory.symm ▸ loaded, memory.symm ▸ all⟩
              · exact ((same .r12 (by decide)).trans (stable .r12 (by simp))).trans tableBase
              · exact ((same .rbx (by decide)).trans (stable .rbx (by simp))).trans inputBase
              · exact ((same .rbp (by decide)).trans (stable .rbp (by simp))).trans scratchBase
              · exact ((same .rsp (by decide)).trans (stable .rsp (by simp))).trans (by rw [regs, cursor.stack])
              · exact ((same .r13 (by decide)).trans (stable .r13 (by simp))).trans (by rw [regs, cursor.count])
              · rw [same .r14 (by decide), lastDest, dest, nextLen]
              · exact ((dirNext.trans df).trans dir).trans cursor.direction)
          rw [(stable .rsp (by simp)).trans stackAt] at advanceMatches
          exact ⟨out, advance++tail, run, advance, tail, advanceMatches, rfl, result⟩)
      obtain ⟨advance, tail, advancedShape, rfl, result⟩ := result
      have fuelEq : fuel+2+work+5 = fuel+work+7 := by omega
      rw [tableBase, inputBase, scratchBase, ptr, stackAt] at headShape
      exact ⟨out, head++(advance++tail), fuelEq ▸ run, head++advance, tail,
        by rw [List.map_append, ← headShape, ← advancedShape], (List.append_assoc ..).symm, result⟩)
  obtain ⟨head, tail, headShape, rfl, result⟩ := result
  rw [cursor.stack] at testShape
  exact ⟨out, test++head, tail, by simp only [forwardStepShape, List.map_append, testShape, headShape,
    List.append_assoc, recordShape, mark], by simpa only [List.append_assoc] using run, result⟩

def forwardWork (records : Array Record) (first : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => encodeRecordWork (recordAt records first) + 9 + forwardWork records (first+1) n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- Traverse the entire remaining native record table and pass the completed
ABI byte layout to the native return path. -/
theorem encode_forward_run
    {code output : Region} {authority : Authority} {records : Array Record} {data : ByteArray}
    {table input scratch stack : Val} {initial state : Cpu} {i remaining fuel tick : Nat}
    {post : Cpu → List Event → Prop}
    (layout : ForwardLayout code output authority records data table input scratch initial.mem)
    (cursor : ForwardCursor code output records data table input scratch stack initial i state)
    (count : i+remaining = records.size) (pc : state.rip = code.base + 0x41b)
    (continues : ∀ next t, next.rip = code.base + 0x553 →
      ForwardCursor code output records data table input scratch stack initial records.size next →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (forwardShape code output table input scratch records data i remaining).map
      (stackEvent stack) ∧ runUntilReturn code.base (permits authority) sequential
      (fuel + forwardWork records i remaining + 2) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  induction remaining generalizing state i tick with
  | zero =>
    rw [Nat.add_zero] at count
    subst i
    obtain ⟨out, head, tail, _, shape, run, result⟩ := encode_record_guard (post := post)
      (fuel := fuel) (tick := tick) pc cursor.live cursor.loaded cursor.index layout.countFits
      cursor.count layout.countFits (layout.canonicalPC _ (by decide +kernel))
      (layout.fetch (off := 0x41b) (by decide +kernel)) (layout.fetch (off := 0x41e) (by decide +kernel)) (by
        intro next hit live mem regs dir
        rw [if_pos (Nat.le_refl _)] at hit
        exact continues next (tick+2) hit ⟨by rw [regs, cursor.table], by rw [regs, cursor.input],
          by rw [regs, cursor.scratch], by rw [regs, cursor.stack], by rw [regs, cursor.index],
          by rw [regs, cursor.count], by rw [regs, cursor.dest], dir.trans cursor.direction,
          live, mem.symm ▸ cursor.loaded, mem.symm ▸ cursor.emitted⟩)
    exact ⟨out, head, tail, by simpa only [cursor.stack, forwardShape] using shape, run, result⟩
  | succ remaining ih =>
    let attached := fun out events => ∃ head tail,
      head = (forwardShape code output table input scratch records data (i+1) remaining).map (stackEvent stack) ∧
      events = head ++ tail ∧ post out tail
    obtain ⟨out, first, rest, firstShape, run, result⟩ := encode_forward_step
      (post := attached) (fuel := fuel+forwardWork records (i+1) remaining+2) (tick := tick)
      layout cursor (by omega) pc (by
        intro next t hit advanced
        obtain ⟨out, head, tail, shape, run, result⟩ := ih advanced (by omega) hit
        exact ⟨out, head++tail, run, head, tail, shape, rfl, result⟩)
    have work : fuel+forwardWork records (i+1) remaining+2 + encodeRecordWork (recordAt records i)+9 =
        fuel+forwardWork records i (remaining+1)+2 := by rw [forwardWork]; omega
    obtain ⟨head, tail, shape, rfl, result⟩ := result
    exact ⟨out, first++head, tail, by rw [firstShape, shape, forwardShape, List.map_append],
      by simpa only [← work, List.append_assoc] using run, result⟩

end Rlp.X86_64
