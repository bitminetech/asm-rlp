import RlpProofs.X86_64.MeasureChildControl

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

/-- Word representations and access grants for the record table and the
already measured child slots used by an enclosing list. -/
structure ChildTables (state : Cpu) (items scratch : Val) (records : Array Record) (data : ByteArray)
    (cursor stop : Nat) (allowed : Access → Bool) : Prop where
  childSize : ∀ i, cursor ≤ i → i < stop →
    WordAt state.mem.read (scratch + BitVec.ofNat 64 (8 * i)) 0 (subtreeLength records data i)
  childSpan : ∀ i, cursor ≤ i → i < stop →
    WordAt state.mem.read (items + BitVec.ofNat 64 (32 * i)) 24 (recordAt records i).items
  sizeGrant : ∀ i, cursor ≤ i → i < stop →
    allowed ⟨.read, scratch + BitVec.ofNat 64 (8 * i), 8⟩ = true
  spanGrant : ∀ i, cursor ≤ i → i < stop →
    allowed ⟨.read, items + BitVec.ofNat 64 (32 * i) + 24, 8⟩ = true

private theorem mul_word (n k : Nat) :
    BitVec.ofNat 64 n * BitVec.ofNat 64 k = BitVec.ofNat 64 (k * n) := by
  rw [BitVec.ofNat_mul, BitVec.mul_comm]

def TraceSuffix (length : Nat) (post : Cpu → List Event → Prop) (out : Cpu)
    (events : List Event) : Prop :=
  ∃ leading tail, leading.length = length ∧ events = leading ++ tail ∧ post out tail

def ReadTraceSuffix (length : Nat) (reads : List Val) (shape : List Event) (post : Cpu → List Event → Prop)
    (out : Cpu) (events : List Event) : Prop :=
  ∃ leading tail, leading.length = length ∧ events = leading ++ tail ∧ post out tail ∧
    traceReads leading = reads ∧ traceShape leading = shape

theorem ReadTraceSuffix.suffix {length : Nat} {reads : List Val} {shape : List Event} {post : Cpu → List Event → Prop}
    {out : Cpu} {events : List Event} (proof : ReadTraceSuffix length reads shape post out events) :
    TraceSuffix length post out events := by
  obtain ⟨leading, tail, len, same, result, _⟩ := proof
  exact ⟨leading, tail, len, same, result⟩

private theorem ReadTraceSuffix.prepend {post : Cpu → List Event → Prop} {length : Nat}
    {reads : List Val} {shape : List Event} {out : Cpu} {events : List Event}
    (proof : ReadTraceSuffix length reads shape post out events) (head : List Event) :
    ReadTraceSuffix (head.length + length) (traceReads head ++ reads) (traceShape head ++ shape) post out (head ++ events) := by
  obtain ⟨leading, tail, n, e, result, sameReads, sameShape⟩ := proof
  exact ⟨head ++ leading, tail, by simp [n], by rw [e, List.append_assoc], result,
    by rw [traceReads_append, sameReads], by rw [traceShape_append, sameShape]⟩

def childReadAddresses (items scratch : Val) (records : Array Record) (cursor stop : Nat) : List Val :=
  (childIndices records cursor stop).flatMap fun i =>
    (Access.mk .read (scratch + BitVec.ofNat 64 (8 * i)) 8).addresses ++
      (Access.mk .read (items + BitVec.ofNat 64 (32 * i) + 24) 8).addresses

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The native inner loop visits exactly the direct children, adds their
measured lengths, and enters the shared list-header calculation with the full
reference payload length. -/
theorem measure_child_sum_loaded {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop} {records : Array Record} {data : ByteArray}
    (cursor stop acc total : Nat) (stack : Val)
    (pc : state.rip = base + 0x30e) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (pos : (state.regs.get .rcx).toNat = cursor) (endPos : (state.regs.get .r11).toNat = stop)
    (itemBase : state.regs.get .r8 = items) (scratchBase : state.regs.get .rdx = scratch)
    (accumulator : (state.regs.get .rdi).toNat = acc) (partition : Partition records cursor stop)
    (tables : ChildTables state items scratch records data cursor stop allowed)
    (remaining : acc + childSum records data cursor stop = total) (fits : total < wordLimit)
    (back : canonical (base + 0x30e) = true) (exit : canonical (base + 0x327) = true)
    (fetch : ∀ site ∈ [(0x30e, 3), (0x311, 2), (0x313, 4), (0x317, 2),
      (0x319, 3), (0x31c, 4), (0x320, 5), (0x325, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (continues : ∀ next : Cpu, next.rip = base + 0x327 → next.mem = state.mem → next.ms = none →
      (next.regs.get .rdi).toNat = total →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0
        (tick + (8 * (childIndices records cursor stop).length + 2)) next =
          some (out, tail) ∧ post out tail) :
    ∃ out events,
      runUntilReturn base allowed sequential
        (fuel + (8 * (childIndices records cursor stop).length + 2)) 0 tick state =
        some (out, events) ∧
      ReadTraceSuffix (8 * (childIndices records cursor stop).length + 2)
        (childReadAddresses items scratch records cursor stop)
        (measureChildrenShape base items scratch stack records data (childIndices records cursor stop) acc) post out events := by
  let work := 8 * (childIndices records cursor stop).length + 2
  have f0 := fetch (0x30e, 3) (by simp)
  have f1 := fetch (0x311, 2) (by simp)
  have inside := partition.ordered
  by_cases more : cursor < stop
  · have child : 0 < (recordAt records cursor).items ∧
        Partition records (cursor + (recordAt records cursor).items) stop := by
      cases partition with
      | done => omega
      | next _ positive subsequent => exact ⟨positive, subsequent⟩
    have advances : 0 < (recordAt records cursor).items ∧
        cursor + (recordAt records cursor).items ≤ stop := ⟨child.1, child.2.ordered⟩
    let nextIndex := cursor + (recordAt records cursor).items
    let cost := 8 * (childIndices records nextIndex stop).length + 2
    have workEq : work = cost + 8 := by
      change 8 * (childIndices records cursor stop).length + 2 = _
      rw [childIndices, if_pos more, Nat.max_eq_right advances.1]
      simp only [List.length_cons]
      change 8 * ((childIndices records nextIndex stop).length + 1) + 2 = cost + 8
      unfold cost
      omega
    let slotReads := (Access.mk .read (scratch + BitVec.ofNat 64 (8 * cursor)) 8).addresses
    let spanReads := (Access.mk .read (items + BitVec.ofNat 64 (32 * cursor) + 24) 8).addresses
    let laterReads := childReadAddresses items scratch records nextIndex stop
    let slotShape := childAddShape base (scratch + BitVec.ofNat 64 (8 * cursor))
    let spanShape := childAdvanceShape base (items + BitVec.ofNat 64 (32 * cursor))
    let laterShape := measureChildrenShape base items scratch stack records data (childIndices records nextIndex stop)
      (acc + subtreeLength records data cursor)
    have readEq : childReadAddresses items scratch records cursor stop = slotReads ++ (spanReads ++ laterReads) := by
      unfold childReadAddresses
      rw [childIndices, if_pos more, Nat.max_eq_right advances.1, List.flatMap_cons, List.append_assoc]
      rfl
    let size := subtreeLength records data cursor
    obtain ⟨sumFits, sumEq⟩ := child_add_fits data more advances.1 remaining fits
    have shapeEq : measureChildrenShape base items scratch stack records data (childIndices records cursor stop) acc =
        childTestShape base ++ (slotShape ++ (spanShape ++ laterShape)) := by
      rw [childIndices, if_pos more, Nat.max_eq_right advances.1, measureChildrenShape, if_neg (Nat.not_le_of_lt sumFits)]
      simp only [slotShape, spanShape, laterShape, List.append_assoc]
      rfl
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
        ∃ out events, runUntilReturn base allowed sequential (fuel + cost + 6) 0 (tick + 2) examined =
          some (out, events) ∧ ReadTraceSuffix (cost + 6) (slotReads ++ (spanReads ++ laterReads)) (slotShape ++ (spanShape ++ laterShape)) post out events := by
      have readyPC : examined.rip = base + 0x313 := by simpa [pos, endPos, more] using examinedPc
      have childSlot : measureChildSlot examined = scratch + BitVec.ofNat 64 (8 * cursor) := by
        unfold measureChildSlot
        rw [sameRegs, scratchBase, cursorRep]
        exact congrArg (fun address => scratch + address) (mul_word cursor 8)
      have childGrant : allowed ⟨.read, measureChildSlot examined, 8⟩ = true := by
        rw [childSlot]
        exact tables.sizeGrant cursor (Nat.le_refl _) more
      have childWord : WordAt examined.mem.read (measureChildSlot examined) 0 size := by
        rw [memTest, childSlot]
        exact tables.childSize cursor (Nat.le_refl _) more
      have additionFits : (examined.regs.get .rdi).toNat + size < 2 ^ 64 := by
        rwa [sameRegs, accumulator]
      have afterAdd (added : Cpu) (addedPC : added.rip = base + 0x319)
          (memAdd : added.mem = examined.mem) (addLive : added.ms = none)
          (sum : (added.regs.get .rdi).toNat = (examined.regs.get .rdi).toNat + size)
          (keepsAdd : ∀ r, r ≠ .rdi → added.regs.get r = examined.regs.get r) :
          ∃ out events, runUntilReturn base allowed sequential (fuel + cost + 4) 0 ((tick + 2) + 2) added =
            some (out, events) ∧ ReadTraceSuffix (cost + 4) (spanReads ++ laterReads) (spanShape ++ laterShape) post out events := by
        have spanAddress : measureChildRecord added = items + BitVec.ofNat 64 (32 * cursor) := by
          unfold measureChildRecord
          rw [keepsAdd .r8 (by decide), keepsAdd .rcx (by decide), sameRegs, cursorRep, itemBase]
          exact congrArg (fun address => items + address) (mul_word cursor 32)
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
            ∃ out events, runUntilReturn base allowed sequential (fuel + cost) 0 (((tick + 2) + 2) + 4) next =
              some (out, events) ∧ ReadTraceSuffix cost laterReads laterShape post out events := by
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
          have finish (last : Cpu) (lastPC : last.rip = base + 0x327)
              (lastMem : last.mem = next.mem) (lastLive : last.ms = none)
              (result : (last.regs.get .rdi).toNat = total)
              (frame : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → last.regs.get r = next.regs.get r) :
              ∃ out tail, runUntilReturn base allowed sequential fuel 0
                (((tick + 2) + 2) + 4 + (8 * (childIndices records nextIndex stop).length + 2)) last =
                some (out, tail) ∧ post out tail := by
            have timing : ((tick + 2) + 2) + 4 + cost = tick + work := by omega
            change ∃ out tail, runUntilReturn base allowed sequential fuel 0
              (((tick + 2) + 2) + 4 + cost) last = some (out, tail) ∧ post out tail
            rw [timing]
            exact continues last lastPC (lastMem.trans sameMem) lastLive result
              (fun r h1 h2 h3 => (frame r h1 h2 h3).trans (kept r h1 h2 h3))
          have stopped : (next.regs.get .r11).toNat = stop := by rw [kept .r11 (by decide) (by decide) (by decide), endPos]
          have atItems : next.regs.get .r8 = items := by rwa [kept .r8 (by decide) (by decide) (by decide)]
          have atScratch : next.regs.get .rdx = scratch := by rwa [kept .rdx (by decide) (by decide) (by decide)]
          have code : ImageLoaded base next.mem := by rwa [sameMem]
          exact measure_child_sum_loaded (fuel := fuel) (tick := ((tick + 2) + 2) + 4)
            nextIndex stop (acc + size) total stack nextPC code enabled nextPos stopped atItems atScratch
            totalNext child.2 narrow sumEq fits back exit fetch finish
        obtain ⟨out, head, events, len, observedReads, observedShape, actual, result⟩ :=
          measure_child_advance (fuel := fuel + cost) (tick := (tick + 2) + 2)
            addedPC (by rwa [memAdd, memTest]) addLive back f4 f5 f6 f7 spanGrant spanWord afterAdvance
        refine ⟨out, head ++ events, actual, ?_⟩
        rw [spanAddress] at observedReads observedShape
        simpa only [len, Nat.add_comm, observedReads, observedShape] using result.prepend head
      obtain ⟨out, head, events, len, observedReads, observedShape, actual, result⟩ :=
        measure_child_continue (fuel := fuel + cost + 4) (tick := tick + 2)
          readyPC (by rwa [memTest]) testLive f2 f3 childGrant childWord additionFits afterAdd
      have fuelOrder : fuel + cost + 4 + 2 = fuel + cost + 6 := by omega
      rw [fuelOrder] at actual
      refine ⟨out, head ++ events, actual, ?_⟩
      have assembled := result.prepend head
      rw [childSlot] at observedReads observedShape
      rw [len, observedReads, observedShape, show 2 + (cost + 4) = cost + 6 by omega] at assembled
      exact assembled
    obtain ⟨out, head, events, len, observedReads, observedShape, actual, result⟩ :=
      measure_child_test (fuel := fuel + cost + 6) (tick := tick) pc image live exit f0 f1 afterTest
    have fuelOrder : fuel + cost + 6 + 2 = fuel + work := by omega
    rw [fuelOrder] at actual
    refine ⟨out, head ++ events, actual, ?_⟩
    have joined := result.prepend head
    rw [len, observedReads, observedShape, List.nil_append, ← readEq, ← shapeEq, show 2 + (cost + 6) = work by omega] at joined
    exact joined
  · have ended : cursor = stop := by omega
    have nil : childIndices records cursor stop = [] := by
      rw [childIndices, if_neg more]
    have noKids : work = 2 := by
      change 8 * (childIndices records cursor stop).length + 2 = 2
      rw [nil]
      rfl
    have exactTotal : acc = total := by
      rwa [ended, childSum_done, Nat.add_zero] at remaining
    have finish (next : Cpu)
        (nextPC : next.rip = if (state.regs.get .rcx).toNat < (state.regs.get .r11).toNat then
          base + 0x313 else base + 0x327)
        (sameMem : next.mem = state.mem) (isLive : next.ms = none) (sameRegs : next.regs = state.regs) :
        ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 2) next = some (out, tail) ∧
          post out tail := by
      have correctPC : next.rip = base + 0x327 := by simpa only [pos, endPos, if_neg more] using nextPC
      have totalReg : (next.regs.get .rdi).toNat = total := by rwa [sameRegs, accumulator]
      have trace := continues next correctPC sameMem isLive totalReg (by
        intro r _ _ _
        rw [sameRegs])
      change ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + work) next =
        some (out, tail) ∧ post out tail at trace
      rwa [noKids] at trace
    obtain ⟨out, head, tail, len, observedReads, observedShape, actual, result⟩ :=
      measure_child_test (fuel := fuel) (tick := tick) pc image live exit f0 f1 finish
    change ∃ out events, runUntilReturn base allowed sequential (fuel + work) 0 tick state =
      some (out, events) ∧ ReadTraceSuffix work (childReadAddresses items scratch records cursor stop)
        (measureChildrenShape base items scratch stack records data (childIndices records cursor stop) acc) post out events
    rw [noKids]
    refine ⟨out, head ++ tail, actual, head, tail, len, rfl, result, ?_, ?_⟩
    · rw [observedReads, childReadAddresses, nil]
      rfl
    · rw [observedShape, nil]
      rfl
termination_by stop - cursor
decreasing_by
  omega

end Rlp.X86_64
