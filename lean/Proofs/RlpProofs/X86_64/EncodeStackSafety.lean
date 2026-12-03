import RlpProofs.X86_64.EncodeReadHistory

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Reference Rlp.Layout

theorem encode_linked_stack
    {items data scratch output : Region} {iOff dOff : Nat} {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encode (.encode items data scratch output iOff dOff records bytes) place authority before) :
    StackTrace place.stack ((encodeLinkedTrace place.code place.stack output items.base data.base scratch.base
      iOff dOff scratch.bytes records bytes).map Event.public) := by
  let c := Call.encode items data scratch output iOff dOff records bytes
  let base := place.code.base
  let sp := place.stack.base+64
  let ep := place.stack.base+8
  let inner := (measureCallShape base items.base data.base scratch.base place.stack.base
    iOff dOff scratch.bytes records bytes).map (stackEvent place.stack.base)
  let body := encodeBodyShape place.code output items.base data.base scratch.base iOff dOff scratch.bytes records bytes
  let ending := encodeRestoreTrace base ep
  have placement := entry.2.2.1
  have valid := entry.2.1
  have sep := placement.2.2.2.2.2.1
  have stackSize : place.stack.bytes = 72 := entry.2.2.2.1
  have stackValid : place.stack.Valid := placement.2.1
  have fixSP : sp-56 = ep := by
    dsimp [sp, ep]
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have outputApart : place.stack.Disjoint output := (List.pairwise_cons.mp sep.1).1 output (by simp [c, Call.mutableRegions])
  have scratchApart : place.stack.Disjoint scratch := (List.pairwise_cons.mp sep.1).1 scratch (by simp [c, Call.mutableRegions])
  have initialApart (a : Val) (lane : c.inputReadable a ∨ c.headerReadable a) : ¬place.stack.Contains a := by
    let empty : Region := ⟨0,0⟩
    let onlyArgs : Placement := {place with stack := empty, code := empty}
    obtain ⟨region, member, inside⟩ := onlyArgs.readable_footprint valid lane
    have emptyNone : ¬empty.Contains a := by change 0 ≤ a.toNat ∧ a.toNat < 0 → False; omega
    simp only [Placement.footprint, onlyArgs, List.mem_cons, List.mem_append, or_assoc] at member
    rcases member with rfl | rfl | inInput | inOutput
    · exact False.elim (emptyNone inside)
    · exact False.elim (emptyNone inside)
    · intro h
      exact sep.2 place.stack (by simp) region (.tail _ inInput) a ⟨h, inside⟩
    · intro h
      exact (List.pairwise_cons.mp sep.1).1 region inOutput a ⟨h, inside⟩
  have bodyScope := encode_body_ranges place.code valid
  have apart (a : Val) (lane : a ∈ traceReads body ++ traceWrites body) : ¬place.stack.Contains a := by
    rcases List.mem_append.mp lane with reading | write
    · rcases bodyScope.1 a reading with given | ⟨sizes, success, slot⟩
      · exact initialApart a given
      · obtain ⟨enough, _⟩ := successful_measure_sizes success
        have h := writtenSlot_inside valid.1.2.2.2 enough slot
        exact fun s => scratchApart a ⟨s,h⟩
    · exact fun s => outputApart a ⟨s,bodyScope.2 a write⟩
  have bodySafe : StackTrace place.stack (((body.map (stackEvent ep)).map Event.public) ++ ending.map Event.public) :=
    encode_fixed_cursor_stack stackSize apart (encode_restore_stack base stackSize)
  have everyInner : ∀ e ∈ inner.map Event.public, e.sp = place.stack.base := by
    intro e member
    obtain ⟨raw, inTrace, rfl⟩ := List.mem_map.mp member
    obtain ⟨candidate, _, rfl⟩ := List.mem_map.mp inTrace
    rfl
  let later := ((body.map (stackEvent ep)).map Event.public) ++ ending.map Event.public
  let middle := inner.map Event.public ++ later
  have middleSafe : StackTrace place.stack middle := stack_trace_middle everyInner bodySafe
  have active : inner.map Event.public ≠ [] := by
    simp [inner, measureCallShape, measurePreludeShape]
  obtain ⟨first, rest, innerEq⟩ := List.exists_cons_of_ne_nil active
  have top : middle = first :: (rest ++ later) := by dsimp only [middle]; rw [innerEq]; rfl
  have firstSP := everyInner first (by rw [innerEq]; exact List.mem_cons_self)
  have all := encode_prologue_stack base stackSize stackValid top firstSP middleSafe
  unfold encodeLinkedTrace
  dsimp only
  rw [encode_suffix_shape, fixSP]
  simpa only [base, sp, inner, body, ending, middle, later, List.map_append, List.append_assoc] using all

end Rlp.X86_64
