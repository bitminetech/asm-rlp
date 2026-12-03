import RlpProofs.X86_64.MeasureSum
import RlpProofs.X86_64.MeasureLength

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

private def countAddress : Ea := { base := some .r10, disp := 24 }
private def loadSubtreeCount : Form := .move .q (.reg .r11) (.mem countAddress)
private def addParentIndex : Form := .binary .add .q (.reg .r11) (.reg .r9)
private def firstChild : Form := .address .q .rcx { base := some .r9, disp := 1 }
private def zeroAccumulator : Form := .binary .xor .d (.reg .rdi) (.reg .rdi)

set_option maxRecDepth 10000 in
/-- A native list record loads its subtree count and initializes the direct
child interval and accumulator. -/
theorem measure_list_setup {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop} {count : Nat}
    (pc : state.rip = base + 0x301) (image : ImageLoaded base state.mem)
    (live : state.ms = none)
    (f0 : allowed ⟨.fetch, base + 0x301, 4⟩ = true)
    (f1 : allowed ⟨.fetch, base + 0x305, 3⟩ = true)
    (f2 : allowed ⟨.fetch, base + 0x308, 4⟩ = true)
    (f3 : allowed ⟨.fetch, base + 0x30c, 2⟩ = true)
    (read : allowed ⟨.read, state.regs.get .r10 + 24, 8⟩ = true)
    (word : WordAt state.mem.read (state.regs.get .r10) 24 count)
    (continues : ∀ next : Cpu, next.rip = base + 0x30e → next.mem = state.mem → next.ms = none →
      next.regs.get .r11 = state.regs.get .r9 + BitVec.ofNat 64 count →
      next.regs.get .rcx = state.regs.get .r9 + 1 → next.regs.get .rdi = 0 →
      (∀ r, r ≠ .r11 → r ≠ .rcx → r ≠ .rdi → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 4) next = some (out, tail) ∧
        post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 4 ∧
      traceReads leading = (Access.mk .read (state.regs.get .r10 + 24) 8).addresses ∧
      traceShape leading = listSetupShape base (state.regs.get .r10) ∧
      runUntilReturn base allowed sequential (fuel + 4) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  let countWord := BitVec.ofNat 64 count
  let index := state.regs.get .r9
  let one : Cpu := { state with
    regs := state.regs.set .r11 countWord
    rip := base + 0x305 }
  let two : Cpu := { one with
    regs := one.regs.set .r11 (countWord + index)
    flags := Flags.add .q countWord index one.flags
    rip := base + 0x308 }
  let three : Cpu := { two with
    regs := two.regs.set .rcx (index + 1)
    rip := base + 0x30c }
  let four : Cpu := { three with
    regs := three.regs.set .rdi 0
    flags := Flags.logic .d 0 (three.oracle.bits three.oracle.cursor) three.flags
    oracle := { three.oracle with cursor := three.oracle.cursor + 1 }
    rip := base + 0x30e }
  have contents : state.mem.readSize .q (state.regs.get .r10 + 24) = countWord := read_word_at word
  have address (next : Val) : countAddress.addr state next = state.regs.get .r10 + 24 := by
    simp [countAddress, Ea.addr, Ea.offset]
  have sem0 : X86.step ⟨loadSubtreeCount.operation, 4⟩ state = one := by
    change X86.step ⟨.mov .q (.reg .r11) (.mem countAddress), 4⟩ state = _
    rw [step_mov_reg_mem .q .r11 countAddress live rfl, address, contents, pc]
    simp [one, BitVec.add_assoc]
  have sem1 : X86.step ⟨addParentIndex.operation, 3⟩ one = two := by
    change X86.step ⟨.bin .add .q (.reg .r11) (.reg .r9), 3⟩ one = _
    rw [step_add_reg_reg .q .r11 .r9 (by exact live)]
    simp [two, one, index, Flags.addResult, Cpu.getReg, Regs.get_set_ne, BitVec.add_assoc]
  have sem2 : X86.step ⟨firstChild.operation, 4⟩ two = three := by
    change X86.step ⟨.lea .q .rcx { base := some .r9, disp := 1 }, 4⟩ two = _
    rw [step_lea .q .rcx _ (by exact live) rfl]
    simp [three, two, one, index, Ea.offset, Regs.get_set_ne, BitVec.add_assoc]
  have sem3 : X86.step ⟨zeroAccumulator.operation, 2⟩ three = four := by
    change X86.step ⟨.bin .xor .d (.reg .rdi) (.reg .rdi), 2⟩ three = _
    rw [step_xor_reg_reg .d .rdi .rdi (by exact live)]
    simp [four, three, Value.trunc, Value.writeView, BitVec.add_assoc]
  have step0 := stepLoaded_of_image image pc
    (show imageDecode 0x301 = some (loadSubtreeCount, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 4⟩ &&
        (allowed ⟨.read, countAddress.addr state (state.rip + 4), 8⟩ && true)) = true
      rw [pc, address, f0, read]
      rfl)
    (by rw [sem0]; exact live)
  have step1 := stepLoaded_of_image (state := one) image rfl
    (show imageDecode 0x305 = some (addParentIndex, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x305, 3⟩ && true) = true
      exact congrArg (fun b => b && true) f1)
    (by rw [sem1]; exact live)
  have step2 := stepLoaded_of_image (state := two) image rfl
    (show imageDecode 0x308 = some (firstChild, 4) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x308, 4⟩ && true) = true
      exact congrArg (fun b => b && true) f2)
    (by rw [sem2]; exact live)
  have step3 := stepLoaded_of_image (state := three) image rfl
    (show imageDecode 0x30c = some (zeroAccumulator, 2) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, base + 0x30c, 2⟩ && true) = true
      exact congrArg (fun b => b && true) f3)
    (by rw [sem3]; exact live)
  rw [sem0] at step0
  rw [sem1] at step1
  rw [sem2] at step2
  rw [sem3] at step3
  have endPos : four.regs.get .r11 = index + countWord := by
    simp [four, three, two, Regs.get_set_ne, BitVec.add_comm]
  have startPos : four.regs.get .rcx = index + 1 := by simp [four, three, Regs.get_set_ne]
  have zero : four.regs.get .rdi = 0 := by simp [four]
  have kept (r : GPR) (r11 : r ≠ .r11) (rcx : r ≠ .rcx) (rdi : r ≠ .rdi) :
      four.regs.get r = state.regs.get r := by
    simp [four, three, two, one, Regs.get_set_ne, Ne.symm r11, Ne.symm rcx, Ne.symm rdi]
  obtain ⟨out, tail, run, result⟩ := continues four rfl rfl live endPos startPos zero kept
  refine ⟨out, [observation loadSubtreeCount 4 state, observation addParentIndex 3 one,
    observation firstChild 4 two, observation zeroAccumulator 2 three], tail, rfl, ?_, ?_, ?_, result⟩
  · change (Access.mk .read (countAddress.addr state _) 8).addresses = _
    simp [countAddress, Ea.addr, Ea.offset]
  · simp [traceShape, Event.normalized, listSetupShape, traceMark, observation, pc, one, two, three,
      loadSubtreeCount, addParentIndex, firstChild, zeroAccumulator, countAddress, Ea.addr, Ea.offset, Size.bytes] <;> rfl
  · exact runUntilReturn_prepend step0 (.inl (by decide))
      (runUntilReturn_prepend step1 (.inl (by decide))
        (runUntilReturn_prepend step2 (.inl (by decide))
          (runUntilReturn_prepend step3 (.inl (by decide)) run)))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- Executes list setup and its entire direct-child loop for a fitting
payload. The endpoint has the reference child sum in the native accumulator. -/
theorem measure_list_payload {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    {records : Array Record} {data : ByteArray} {index : Nat}
    (wf : WellFormed records data) (inside : index < records.size)
    (kind : (recordAt records index).kind = .list)
    (pc : state.rip = base + 0x301) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (pos : (state.regs.get .r9).toNat = index) (itemBase : state.regs.get .r8 = items)
    (scratchBase : state.regs.get .rdx = scratch)
    (word : WordAt state.mem.read (state.regs.get .r10) 24 (recordAt records index).items)
    (read : allowed ⟨.read, state.regs.get .r10 + 24, 8⟩ = true)
    (tables : ChildTables state items scratch records data (index + 1) (index + (recordAt records index).items) allowed)
    (fitsIndex : index + (recordAt records index).items < 2 ^ 64)
    (payloadFits : childSum records data (index + 1) (index + (recordAt records index).items) < wordLimit)
    (back : canonical (base + 0x30e) = true) (exit : canonical (base + 0x327) = true)
    (fetch : ∀ site ∈ [(0x301, 4), (0x305, 3), (0x308, 4), (0x30c, 2),
      (0x30e, 3), (0x311, 2), (0x313, 4), (0x317, 2), (0x319, 3), (0x31c, 4), (0x320, 5), (0x325, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (continues : ∀ next : Cpu, next.rip = base + 0x327 → next.mem = state.mem → next.ms = none →
      (next.regs.get .rdi).toNat = childSum records data (index + 1) (index + (recordAt records index).items) →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0
        (tick + (8 * (childrenOf records index).length + 6)) next = some (out, tail) ∧ post out tail) :
    ∃ out events, runUntilReturn base allowed sequential
      (fuel + (8 * (childrenOf records index).length + 6)) 0 tick state = some (out, events) ∧
      ReadTraceSuffix (8 * (childrenOf records index).length + 6)
        ((Access.mk .read (state.regs.get .r10 + 24) 8).addresses ++
          childReadAddresses items scratch records (index + 1) (index + (recordAt records index).items))
        (listSetupShape base (state.regs.get .r10) ++
          measureChildrenShape base items scratch (state.regs.get .rsp) records data (childrenOf records index) 0)
        post out events := by
  let limit := index + (recordAt records index).items
  let payload := childSum records data (index + 1) limit
  let work := 8 * (childrenOf records index).length + 2
  have part := (wf.record index inside).2.2
  rw [kind] at part
  have first (ready : Cpu) (readyPC : ready.rip = base + 0x30e)
      (sameMem : ready.mem = state.mem) (isLive : ready.ms = none)
      (endPosition : ready.regs.get .r11 = state.regs.get .r9 + BitVec.ofNat 64 (recordAt records index).items)
      (startPosition : ready.regs.get .rcx = state.regs.get .r9 + 1) (zero : ready.regs.get .rdi = 0)
      (kept : ∀ r, r ≠ .r11 → r ≠ .rcx → r ≠ .rdi → ready.regs.get r = state.regs.get r) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + work) 0 (tick + 4) ready =
        some (out, events) ∧ ReadTraceSuffix work (childReadAddresses items scratch records (index + 1) limit)
          (measureChildrenShape base items scratch (state.regs.get .rsp) records data (childrenOf records index) 0) post out events := by
    have indexWord : state.regs.get .r9 = BitVec.ofNat 64 index := by
      rw [← pos, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have endNat : (ready.regs.get .r11).toNat = limit := by
      rw [endPosition, indexWord, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fitsIndex]
    have startFits : index + 1 < 2 ^ 64 := by
      have positive := (wf.record index inside).1
      omega
    have startNat : (ready.regs.get .rcx).toNat = index + 1 := by
      rw [startPosition, indexWord]
      change (BitVec.ofNat 64 index + BitVec.ofNat 64 1).toNat = _
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt startFits]
    have layout : ChildTables ready items scratch records data (index + 1) limit allowed := by
      cases tables with
      | mk size span sizeGrant spanGrant =>
        exact ⟨fun i lo hi => sameMem ▸ size i lo hi, fun i lo hi => sameMem ▸ span i lo hi,
          sizeGrant, spanGrant⟩
    have finish (next : Cpu) (nextPC : next.rip = base + 0x327) (same : next.mem = ready.mem)
        (nextLive : next.ms = none) (sum : (next.regs.get .rdi).toNat = payload)
        (keptAgain : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → next.regs.get r = ready.regs.get r) :
        ∃ out tail, runUntilReturn base allowed sequential fuel 0 (tick + 4 + work) next =
          some (out, tail) ∧ post out tail := by
      have elapsed : tick + 4 + work = tick + (8 * (childrenOf records index).length + 6) := by
        unfold work
        omega
      rw [elapsed]
      exact continues next nextPC (same.trans sameMem) nextLive sum
        (fun r rax rcx rdi r11 => (keptAgain r rax rcx rdi).trans (kept r r11 rcx rdi))
    have code : ImageLoaded base ready.mem := by rwa [sameMem]
    have table : ready.regs.get .r8 = items := by rwa [kept .r8 (by decide) (by decide) (by decide)]
    have slots : ready.regs.get .rdx = scratch := by rwa [kept .rdx (by decide) (by decide) (by decide)]
    have accum : (ready.regs.get .rdi).toNat = 0 := by rw [zero]; rfl
    obtain ⟨out, events, run, observed⟩ := measure_child_sum_loaded (fuel := fuel) (tick := tick + 4)
      (index + 1) limit 0 payload (state.regs.get .rsp) readyPC code isLive startNat endNat table slots accum part layout
      (Nat.zero_add _) payloadFits back exit (fun pair member => fetch pair (by simp_all)) finish
    exact ⟨out, events, run, observed⟩
  obtain ⟨out, head, events, len, setupReads, setupShape, actual, result⟩ :=
    measure_list_setup (fuel := fuel + work) (tick := tick) pc image live
      (fetch (0x301, 4) (by simp)) (fetch (0x305, 3) (by simp))
      (fetch (0x308, 4) (by simp)) (fetch (0x30c, 2) (by simp)) read word first
  have count : work + 4 = 8 * (childrenOf records index).length + 6 := by unfold work; omega
  have fuelOrder : fuel + work + 4 = fuel + (8 * (childrenOf records index).length + 6) := by omega
  rw [fuelOrder] at actual
  refine ⟨out, head ++ events, actual, ?_⟩
  obtain ⟨middle, tail, traceCount, eq, final, childReads, childShape⟩ := result
  exact ⟨head ++ middle, tail, by rw [List.length_append, len, traceCount, Nat.add_comm 4 work, count],
    by rw [eq, List.append_assoc], final, by rw [traceReads_append, setupReads, childReads],
    by rw [traceShape_append, setupShape, childShape]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Computes one fitting list record's encoded length using the actual
subtree traversal and short/long length header, then reaches the scratch store. -/
theorem measure_list_record {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    {records : Array Record} {data : ByteArray} {index : Nat}
    (wf : WellFormed records data) (inside : index < records.size)
    (kind : (recordAt records index).kind = .list)
    (pc : state.rip = base + 0x301) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (pos : (state.regs.get .r9).toNat = index) (itemBase : state.regs.get .r8 = items)
    (scratchBase : state.regs.get .rdx = scratch)
    (word : WordAt state.mem.read (state.regs.get .r10) 24 (recordAt records index).items)
    (read : allowed ⟨.read, state.regs.get .r10 + 24, 8⟩ = true)
    (tables : ChildTables state items scratch records data (index + 1) (index + (recordAt records index).items) allowed)
    (fitsIndex : index + (recordAt records index).items < 2 ^ 64)
    (fits : subtreeLength records data index < wordLimit)
    (back : canonical (base + 0x30e) = true) (exit : canonical (base + 0x327) = true)
    (addPC : canonical (base + 0x340) = true) (storePC : canonical (base + 0x345) = true)
    (fetch : ∀ site ∈ [(0x301, 4), (0x305, 3), (0x308, 4), (0x30c, 2),
      (0x30e, 3), (0x311, 2), (0x313, 4), (0x317, 2), (0x319, 3), (0x31c, 4), (0x320, 5), (0x325, 2),
      (0x327, 7), (0x32e, 4), (0x332, 2), (0x334, 4), (0x338, 4), (0x33c, 4), (0x340, 3), (0x343, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (continues : ∀ (next : Cpu) (nextTick : Nat), next.rip = base + 0x345 →
      next.mem = state.mem → next.ms = none → (next.regs.get .rdi).toNat = subtreeLength records data index →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length ≤ 8 * (childrenOf records index).length + 14 ∧
      traceReads leading = (Access.mk .read (state.regs.get .r10 + 24) 8).addresses ++
        childReadAddresses items scratch records (index + 1) (index + (recordAt records index).items) ∧
      traceShape leading = measureListShape base (state.regs.get .r10) items scratch (state.regs.get .rsp) records data index ∧
      runUntilReturn base allowed sequential (fuel + (8 * (childrenOf records index).length + 14))
        0 tick state = some (out, leading ++ tail) ∧ post out tail := by
  let payload := childSum records data (index + 1) (index + (recordAt records index).items)
  let work := 8 * (childrenOf records index).length + 6
  have expected : subtreeLength records data index = prefixSize payload + payload :=
    list_subtree_length inside kind
  have totalFits : prefixSize payload + payload < 2 ^ 64 := by
    rw [← expected]
    exact fits
  have payloadFits : payload < wordLimit := by
    change payload < 2 ^ 64
    omega
  let expectedHeader := measureHeaderShape base 0x327 payload ++ [traceMark base 0x340 3, traceMark base 0x343 2]
  let completed : Cpu → List Event → Prop := fun out events =>
    ∃ leading tail, leading.length ≤ 8 ∧ events = leading ++ tail ∧ post out tail ∧ traceReads leading = [] ∧ traceShape leading = expectedHeader
  have header (ready : Cpu) (readyPC : ready.rip = base + 0x327) (memReady : ready.mem = state.mem)
      (liveReady : ready.ms = none) (sum : (ready.regs.get .rdi).toNat = payload)
      (keptReady : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 →
        ready.regs.get r = state.regs.get r) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + 8) 0 (tick + work) ready =
        some (out, events) ∧ completed out events := by
    have finish (count : Nat) (_ : count ∈ [3, 6]) (bounded : Cpu)
        (boundedPC : bounded.rip = base + 0x340) (memBounded : bounded.mem = ready.mem)
        (liveBounded : bounded.ms = none)
        (keptBounded : ∀ r, r ≠ .rax → bounded.regs.get r = ready.regs.get r)
        (headerLength : (bounded.regs.get .rax).toNat = prefixSize (ready.regs.get .rdi).toNat) :
        ∃ out events, runUntilReturn base allowed sequential (fuel + 2) 0
          ((tick + work) + count) bounded = some (out, events) ∧
          (∃ head tail, head.length = 2 ∧ events = head ++ tail ∧ post out tail ∧ traceReads head = [] ∧
            traceShape head = [traceMark base 0x340 3, traceMark base 0x343 2]) := by
      have samePayload : (bounded.regs.get .rdi).toNat = payload := by
        rw [keptBounded .rdi (by decide), sum]
      have samePrefix : (bounded.regs.get .rax).toNat = prefixSize payload := by
        rwa [sum] at headerLength
      have arithmetic : (bounded.regs.get .rdi).toNat +
          (bounded.regs.get HeaderSite.list.addSource).toNat < 2 ^ 64 := by
        rw [HeaderSite.addSource, samePayload, samePrefix]
        omega
      have next (stored : Cpu) (pcStored : stored.rip = base + 0x345) (memStored : stored.mem = bounded.mem)
          (liveStored : stored.ms = none) (length : (stored.regs.get .rdi).toNat =
            (bounded.regs.get .rdi).toNat + (bounded.regs.get HeaderSite.list.addSource).toNat)
          (keptStored : ∀ r, r ≠ .rdi → stored.regs.get r = bounded.regs.get r) :
          ∃ out tail, runUntilReturn base allowed sequential fuel 0 ((tick + work + count) + 2) stored =
            some (out, tail) ∧ post out tail := by
        have correct : (stored.regs.get .rdi).toNat = subtreeLength records data index := by
          rw [length, HeaderSite.addSource, samePayload, samePrefix, expected]
          omega
        exact continues stored _ pcStored (memStored.trans (memBounded.trans memReady)) liveStored correct
          (fun r a c d e => (keptStored r d).trans ((keptBounded r a).trans (keptReady r a c d e)))
      obtain ⟨out, head, tail, len, endReads, endShape, run, result⟩ :=
        measure_finish_fitting .list (fuel := fuel) (tick := tick + work + count) boundedPC
          (by rwa [memBounded, memReady]) liveBounded storePC
          (fetch (0x340, 3) (by simp)) (fetch (0x343, 2) (by simp)) (by intro impossible; cases impossible)
          arithmetic next
      exact ⟨out, head ++ tail, run, head, tail, len, rfl, result, endReads, by simpa [HeaderSite.addOffset] using endShape⟩
    obtain ⟨out, leading, events, count, headerReads, headerShape, run, head, tail, len, eq, result, endReads, endShape⟩ :=
      measure_header_loaded .list (fuel := fuel + 2) (tick := tick + work)
        readyPC (by rwa [memReady]) liveReady addPC
        (fetch (0x327, 7) (by simp)) (fetch (0x32e, 4) (by simp)) (fetch (0x332, 2) (by simp))
        (fetch (0x334, 4) (by simp)) (fetch (0x338, 4) (by simp)) (fetch (0x33c, 4) (by simp)) finish
    have bound : leading.length ≤ 6 := by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at count
      omega
    have enlarged := runUntilReturn_moreFuel base allowed sequential run (6 - leading.length)
    have fuelEq : fuel + 2 + leading.length + (6 - leading.length) = fuel + 8 := by omega
    rw [fuelEq] at enlarged
    refine ⟨out, leading ++ events, enlarged, leading ++ head, tail, ?_, ?_, result, by rw [traceReads_append, headerReads, endReads]; rfl, ?_⟩
    · rw [List.length_append, len]
      omega
    · rw [eq, List.append_assoc]
    · rw [traceShape_append, headerShape, endShape]
      simp only [HeaderSite.start, HeaderSite.lengthRegister, sum, expectedHeader]
  obtain ⟨out, events, actual, head, intermediate, len, eq, combined, reads, bodyShape⟩ :=
    measure_list_payload (fuel := fuel + 8) (tick := tick)
      wf inside kind pc image live pos itemBase scratchBase word read tables fitsIndex payloadFits back exit
      (fun pair member => fetch pair (List.mem_append_left
        [(0x327, 7), (0x32e, 4), (0x332, 2), (0x334, 4), (0x338, 4), (0x33c, 4), (0x340, 3), (0x343, 2)]
        member)) header
  obtain ⟨leading, tail, bound, eq', result, headerReads, headerShape⟩ := combined
  have fuelEq : fuel + 8 + (8 * (childrenOf records index).length + 6) =
      fuel + (8 * (childrenOf records index).length + 14) := by omega
  rw [fuelEq, eq, eq', ← List.append_assoc] at actual
  refine ⟨out, head ++ leading, tail, ?_, by rw [traceReads_append, reads, headerReads, List.append_nil], ?_, actual, result⟩
  · rw [List.length_append, len]
    omega
  · have fitting : ¬ wordLimit ≤ prefixSize payload + payload := Nat.not_le_of_lt totalFits
    rw [traceShape_append, bodyShape, headerShape, measureListShape, if_neg (Nat.not_le_of_lt payloadFits),
      if_neg fitting, List.append_nil]

end Rlp.X86_64
