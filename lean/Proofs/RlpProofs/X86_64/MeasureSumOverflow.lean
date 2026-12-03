import RlpProofs.X86_64.MeasureSum

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private theorem scaledWord (n k : Nat) :
    BitVec.ofNat 64 n * BitVec.ofNat 64 k = BitVec.ofNat 64 (k * n) := by
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

def WordOverflowReturn (state out : Cpu) (trace : List Event) (bound : Nat) : Prop :=
  out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
  out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
  out.ms = none ∧ trace.length ≤ bound

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The child loop returns through the first unrepresentable native addition. -/
theorem measure_child_sum_overflow {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {tick : Nat} {records : Array Record} {data : ByteArray} (cursor stop acc : Nat)
    (pc : state.rip = base + 0x30e) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (pos : (state.regs.get .rcx).toNat = cursor) (endPos : (state.regs.get .r11).toNat = stop)
    (itemBase : state.regs.get .r8 = items) (scratchBase : state.regs.get .rdx = scratch)
    (accumulator : (state.regs.get .rdi).toNat = acc) (partition : Partition records cursor stop)
    (tables : ChildTables state items scratch records data cursor stop allowed)
    (overflow : wordLimit ≤ acc + childSum records data cursor stop)
    (back : canonical (base + 0x30e) = true) (exit : canonical (base + 0x327) = true)
    (overflowPC : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true)
    (fetch : ∀ site ∈ [(0x30e, 3), (0x311, 2), (0x313, 4), (0x317, 2),
      (0x319, 3), (0x31c, 4), (0x320, 5), (0x325, 2), (0x357, 5), (0x35c, 1)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true) :
    let work := 8 * (childIndices records cursor stop).length + 6
    ∃ out trace, runUntilReturn base allowed sequential work 0 tick state = some (out, trace) ∧
      WordOverflowReturn state out trace work ∧
      (∀ address ∈ traceReads trace, address ∈ childReadAddresses items scratch records cursor stop ++
        (Access.mk .read (state.regs.get .rsp) 8).addresses) ∧
      traceShape trace = measureChildrenShape base items scratch (state.regs.get .rsp) records data
        (childIndices records cursor stop) acc := by
  let work := 8 * (childIndices records cursor stop).length + 6
  have more : cursor < stop := by
    apply Classical.byContradiction
    intro ended
    have equal : cursor = stop := Nat.le_antisymm partition.ordered (Nat.le_of_not_gt ended)
    have fit := (state.regs.get .rdi).isLt
    rw [accumulator] at fit
    rw [equal, childSum_done, Nat.add_zero] at overflow
    exact (Nat.not_le_of_gt fit) overflow
  have child : 0 < (recordAt records cursor).items ∧
      Partition records (cursor + (recordAt records cursor).items) stop := by
    cases partition with
    | done => omega
    | next _ positive subsequent => exact ⟨positive, subsequent⟩
  have advances : 0 < (recordAt records cursor).items ∧
      cursor + (recordAt records cursor).items ≤ stop := ⟨child.1, child.2.ordered⟩
  let nextIndex := cursor + (recordAt records cursor).items
  let cost := 8 * (childIndices records nextIndex stop).length + 6
  have workEq : work = cost + 8 := by
    change 8 * (childIndices records cursor stop).length + 6 = _
    rw [childIndices, if_pos more, Nat.max_eq_right advances.1]
    simp only [List.length_cons]
    change 8 * ((childIndices records nextIndex stop).length + 1) + 6 = cost + 8
    unfold cost
    omega
  let size := subtreeLength records data cursor
  let slotReads := (Access.mk .read (scratch + BitVec.ofNat 64 (8 * cursor)) 8).addresses
  let spanReads := (Access.mk .read (items + BitVec.ofNat 64 (32 * cursor) + 24) 8).addresses
  let laterReads := childReadAddresses items scratch records nextIndex stop
  let linkReads := (Access.mk .read (state.regs.get .rsp) 8).addresses
  let permitted := childReadAddresses items scratch records cursor stop ++ linkReads
  have expand : permitted = slotReads ++ spanReads ++ laterReads ++ linkReads := by
    unfold permitted childReadAddresses
    rw [childIndices, if_pos more, Nat.max_eq_right advances.1, List.flatMap_cons]
    rfl
  have allowSlot (a : Val) (member : a ∈ slotReads) : a ∈ permitted := by
    rw [expand]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl member)))))
  have allowSpan (a : Val) (member : a ∈ spanReads) : a ∈ permitted := by
    rw [expand]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr member)))))
  have allowRest (a : Val) (member : a ∈ laterReads ++ linkReads) : a ∈ permitted := by
    rw [expand]
    rcases List.mem_append.mp member with tail | ret
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr tail)))
    · exact List.mem_append.mpr (.inr ret)
  let sumShape := measureChildrenShape base items scratch (state.regs.get .rsp) records data
    (childIndices records cursor stop) acc
  let slotShape := childAddShape base (scratch + BitVec.ofNat 64 (8 * cursor))
  let spanShape := childAdvanceShape base (items + BitVec.ofNat 64 (32 * cursor))
  let laterShape := measureChildrenShape base items scratch (state.regs.get .rsp) records data
    (childIndices records nextIndex stop) (acc + size)
  let exitShape := measureExitShape base (state.regs.get .rsp) 0x357 5
  let suffixShape := slotShape ++ if wordLimit ≤ acc + size then exitShape else spanShape ++ laterShape
  have shapeEq : sumShape = childTestShape base ++ suffixShape := by
    unfold sumShape suffixShape
    rw [childIndices, if_pos more, Nat.max_eq_right advances.1, measureChildrenShape, List.append_assoc]
  let Outcome (shape : List Event) (out : Cpu) (events : List Event) (budget : Nat) :=
    WordOverflowReturn state out events budget ∧ (∀ addr ∈ traceReads events, addr ∈ permitted) ∧ traceShape events = shape
  have cursorRep : state.regs.get .rcx = BitVec.ofNat 64 cursor := by
    rw [← pos, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have f2 := fetch (0x313, 4) (by simp)
  have f3 := fetch (0x317, 2) (by simp)
  have f4 := fetch (0x319, 3) (by simp)
  have f5 := fetch (0x31c, 4) (by simp)
  have f6 := fetch (0x320, 5) (by simp)
  have f7 := fetch (0x325, 2) (by simp)
  have afterTest (examined : Cpu)
      (examinedPc : examined.rip = if (state.regs.get .rcx).toNat < (state.regs.get .r11).toNat then
        base + 0x313 else base + 0x327)
      (memTest : examined.mem = state.mem) (testLive : examined.ms = none)
      (sameRegs : examined.regs = state.regs) :
      ∃ out events, runUntilReturn base allowed sequential (cost + 6) 0 (tick + 2) examined =
        some (out, events) ∧ Outcome suffixShape out events (cost + 6) := by
    have readyPC : examined.rip = base + 0x313 := by simpa [pos, endPos, more] using examinedPc
    have childSlot : measureChildSlot examined = scratch + BitVec.ofNat 64 (8 * cursor) := by
      unfold measureChildSlot
      rw [sameRegs, scratchBase, cursorRep]
      exact congrArg (fun address => scratch + address) (scaledWord cursor 8)
    have childGrant : allowed ⟨.read, measureChildSlot examined, 8⟩ = true := by
      rw [childSlot]
      exact tables.sizeGrant cursor (Nat.le_refl _) more
    have childWord : WordAt examined.mem.read (measureChildSlot examined) 0 size := by
      rw [memTest, childSlot]
      exact tables.childSize cursor (Nat.le_refl _) more
    by_cases additionFits : acc + size < wordLimit
    · have addFits : (examined.regs.get .rdi).toNat + size < 2 ^ 64 := by
        rwa [sameRegs, accumulator]
      have afterAdd (added : Cpu) (addedPC : added.rip = base + 0x319)
          (memAdd : added.mem = examined.mem) (addLive : added.ms = none)
          (sum : (added.regs.get .rdi).toNat = (examined.regs.get .rdi).toNat + size)
          (keepsAdd : ∀ r, r ≠ .rdi → added.regs.get r = examined.regs.get r) :
          ∃ out events, runUntilReturn base allowed sequential (cost + 4) 0 ((tick + 2) + 2) added =
            some (out, events) ∧ Outcome (spanShape ++ laterShape) out events (cost + 4) := by
        have spanAddress : measureChildRecord added = items + BitVec.ofNat 64 (32 * cursor) := by
          unfold measureChildRecord
          rw [keepsAdd .r8 (by decide), keepsAdd .rcx (by decide), sameRegs, cursorRep, itemBase]
          exact congrArg (fun address => items + address) (scaledWord cursor 32)
        have spanGrant : allowed ⟨.read, measureChildRecord added + 24, 8⟩ = true := by
          rw [spanAddress]
          exact tables.spanGrant cursor (Nat.le_refl _) more
        have spanWord : WordAt added.mem.read (measureChildRecord added) 24 (recordAt records cursor).items := by
          rw [memAdd, memTest, spanAddress]
          exact tables.childSpan cursor (Nat.le_refl _) more
        have afterAdvance (next : Cpu) (nextPC : next.rip = base + 0x30e)
            (memAdvance : next.mem = added.mem) (enabled : next.ms = none)
            (position : next.regs.get .rcx = added.regs.get .rcx + BitVec.ofNat 64 (recordAt records cursor).items)
            (keepsAdvance : ∀ r, r ≠ .rcx → r ≠ .rax → next.regs.get r = added.regs.get r) :
            ∃ out events, runUntilReturn base allowed sequential cost 0 (((tick + 2) + 2) + 4) next =
              some (out, events) ∧ Outcome laterShape out events cost := by
          have sameMem : next.mem = state.mem := memAdvance.trans (memAdd.trans memTest)
          have kept (r : GPR) (rax : r ≠ .rax) (rcx : r ≠ .rcx) (rdi : r ≠ .rdi) :
              next.regs.get r = state.regs.get r := by
            rw [keepsAdvance r rcx rax, keepsAdd r rdi, sameRegs]
          have nextPos : (next.regs.get .rcx).toNat = nextIndex := by
            rw [position, keepsAdd .rcx (by decide), sameRegs, cursorRep, ← BitVec.ofNat_add]
            have bound : nextIndex < 2 ^ 64 := by
              have stopBound := (state.regs.get .r11).isLt
              rw [endPos] at stopBound
              exact Nat.lt_of_le_of_lt advances.2 stopBound
            change (BitVec.ofNat 64 nextIndex).toNat = _
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
          have totalNext : (next.regs.get .rdi).toNat = acc + size := by
            rw [keepsAdvance .rdi (by decide) (by decide), sum, sameRegs, accumulator]
          have narrow : ChildTables next items scratch records data nextIndex stop allowed := by
            have earlier : cursor ≤ nextIndex := by unfold nextIndex; omega
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro i h last
              rw [sameMem]
              exact tables.childSize i (Nat.le_trans earlier h) last
            · intro i h last
              rw [sameMem]
              exact tables.childSpan i (Nat.le_trans earlier h) last
            · intro i h last
              exact tables.sizeGrant i (Nat.le_trans earlier h) last
            · intro i h last
              exact tables.spanGrant i (Nat.le_trans earlier h) last
          have remains : wordLimit ≤ (acc + size) + childSum records data nextIndex stop := by
            rw [childSum_next data more advances.1] at overflow
            simpa only [size, nextIndex, Nat.add_assoc] using overflow
          have stack : next.regs.get .rsp = state.regs.get .rsp :=
            kept .rsp (by decide) (by decide) (by decide)
          have stopValue : (next.regs.get .r11).toNat = stop := by rw [kept .r11 (by decide) (by decide) (by decide), endPos]
          have itemsValue : next.regs.get .r8 = items := by rwa [kept .r8 (by decide) (by decide) (by decide)]
          have scratchValue : next.regs.get .rdx = scratch := by rwa [kept .rdx (by decide) (by decide) (by decide)]
          obtain ⟨out, trace, run, ⟨status, rip, sp, mem, live, length⟩, addresses, observedShape⟩ :=
            measure_child_sum_overflow (tick := (((tick + 2) + 2) + 4))
              nextIndex stop (acc + size) nextPC (by rwa [sameMem]) enabled nextPos stopValue
              itemsValue scratchValue totalNext child.2 narrow remains back exit overflowPC
              (by rwa [sameMem, stack]) (by rwa [stack]) fetch
          refine ⟨out, trace, run, ⟨status, by simpa only [sameMem, stack] using rip,
            by simpa only [stack] using sp, mem.trans sameMem, live, length⟩, ?_, ?_⟩
          · intro addr member
            have addrScope := addresses addr member
            rw [stack] at addrScope
            exact allowRest _ addrScope
          · simpa only [stack] using observedShape
        obtain ⟨out, head, tail, count, observedReads, headShape, run, ⟨status, rip, sp, mem, live, length⟩, readAllowed, tailShape⟩ :=
          measure_child_advance addedPC (by rwa [memAdd, memTest]) addLive back f4 f5 f6 f7 spanGrant spanWord afterAdvance
        refine ⟨out, head ++ tail, run, ⟨status, rip, sp, mem, live,
          by rw [List.length_append, count]; omega⟩, ?_, ?_⟩
        · rw [spanAddress] at observedReads
          exact traceReads_append_subset (fun a member => allowSpan a (by rwa [observedReads] at member)) readAllowed
        · rw [traceShape_append, headShape, tailShape, spanAddress]
      obtain ⟨out, head, tail, count, observedReads, headShape, run, ⟨status, rip, sp, mem, live, length⟩, readAllowed, tailShape⟩ :=
        measure_child_continue readyPC (by rwa [memTest]) testLive f2 f3 childGrant childWord addFits afterAdd
      refine ⟨out, head ++ tail, run, ⟨status, rip, sp, mem, live,
        by rw [List.length_append, count]; omega⟩, ?_, ?_⟩
      · rw [childSlot] at observedReads
        exact traceReads_append_subset (fun a member => allowSlot a (by rwa [observedReads] at member)) readAllowed
      · rw [traceShape_append, headShape, tailShape, childSlot]
        simp only [suffixShape, slotShape, if_neg (Nat.not_le_of_lt additionFits)]
    · have additionOver : 2 ^ 64 ≤ (examined.regs.get .rdi).toNat + size := by
        rw [sameRegs, accumulator]
        exact Nat.le_of_not_gt additionFits
      have stack : examined.regs.get .rsp = state.regs.get .rsp := by rw [sameRegs]
      obtain ⟨out, trace, run, status, rip, sp, mem, live, length, observedReads, observedShape⟩ :=
        measure_child_add_overflow (tick + 2) readyPC (by rwa [memTest]) testLive childWord
          additionOver overflowPC (by rwa [memTest, stack]) f2 childGrant f3
          (fetch (0x357, 5) (by simp)) (fetch (0x35c, 1) (by simp)) (by rwa [stack])
      have padded := runUntilReturn_moreFuel base allowed sequential run (cost + 2)
      rw [show 4 + (cost + 2) = cost + 6 by omega] at padded
      refine ⟨out, trace, padded, ⟨status, by simpa only [memTest, stack] using rip,
        by simpa only [stack] using sp, mem.trans memTest, live, by omega⟩, ?_, ?_⟩
      · intro addr member
        rw [observedReads, childSlot, stack] at member
        rcases List.mem_append.mp member with slot | link
        · exact allowSlot _ slot
        · exact allowRest _ (List.mem_append.mpr (.inr link))
      · rw [observedShape, childSlot, stack]
        simp only [suffixShape, slotShape, exitShape, if_pos (Nat.le_of_not_gt additionFits)]
  obtain ⟨out, head, tail, count, observedReads, headShape, run, ⟨status, rip, sp, mem, live, length⟩, readAllowed, tailShape⟩ :=
    measure_child_test pc image live exit (fetch (0x30e, 3) (by simp)) (fetch (0x311, 2) (by simp)) afterTest
  rw [show cost + 6 + 2 = work by omega] at run
  refine ⟨out, head ++ tail, run, ⟨status, rip, sp, mem, live,
    by rw [List.length_append, count]; omega⟩, ?_, ?_⟩
  · exact traceReads_append_subset (by rw [observedReads]; simp) readAllowed
  · rw [traceShape_append, headShape, tailShape, ← shapeEq]
termination_by stop - cursor
decreasing_by omega

end Rlp.X86_64
