import RlpProofs.X86_64.MeasureList
import RlpProofs.X86_64.MeasureSumOverflow

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- Oversized list records reach the overflow exit during child accumulation
or when adding the encoded list header, according to the full reference length. -/
theorem measure_list_record_overflow {base items scratch : Val} {state : Cpu}
    {allowed : Access → Bool} {tick : Nat}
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
    (back : canonical (base + 0x30e) = true) (exit : canonical (base + 0x327) = true)
    (fetch : ∀ site ∈ [(0x301, 4), (0x305, 3), (0x308, 4), (0x30c, 2),
      (0x30e, 3), (0x311, 2), (0x313, 4), (0x317, 2), (0x319, 3), (0x31c, 4), (0x320, 5), (0x325, 2), (0x327, 7), (0x32e, 4), (0x332, 2),
      (0x334, 4), (0x338, 4), (0x33c, 4), (0x340, 3), (0x343, 2), (0x357, 5), (0x35c, 1)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (overflow : wordLimit ≤ subtreeLength records data index)
    (addPC : canonical (base + 0x340) = true) (overflowPC : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    let bound := 8 * (childrenOf records index).length + 16
    ∃ out trace, runUntilReturn base allowed sequential bound 0 tick state = some (out, trace) ∧
      WordOverflowReturn state out trace bound ∧
      (∀ addr ∈ traceReads trace,
        addr ∈ (Access.mk .read (state.regs.get .r10 + 24) 8).addresses ++
          childReadAddresses items scratch records (index + 1) (index + (recordAt records index).items) ++
          (Access.mk .read (state.regs.get .rsp) 8).addresses) ∧
      traceShape trace = measureListShape base (state.regs.get .r10) items scratch (state.regs.get .rsp) records data index := by
  let limit := index + (recordAt records index).items
  let payload := childSum records data (index + 1) limit
  let work := 8 * (childrenOf records index).length + 6
  let headerShape := measureHeaderShape base 0x327 payload
  let finishShape := [traceMark base 0x340 3, traceMark base 0x343 2] ++
    measureExitShape base (state.regs.get .rsp) 0x357 5
  let childShape := measureChildrenShape base items scratch (state.regs.get .rsp) records data
    (childrenOf records index) 0
  have totalOverflow : wordLimit ≤ prefixSize payload + payload := by
    exact (list_subtree_length (data := data) inside kind) ▸ overflow
  let linkReads := (Access.mk .read (state.regs.get .rsp) 8).addresses
  let setupReads := (Access.mk .read (state.regs.get .r10 + 24) 8).addresses
  let childReads := childReadAddresses items scratch records (index + 1) limit
  have part := (wf.record index inside).2.2
  rw [kind] at part
  by_cases payloadFits : payload < wordLimit
  · let setupCost := 8 * (childrenOf records index).length + 6
    have header (ready : Cpu) (readyPC : ready.rip = base + 0x327) (memReady : ready.mem = state.mem)
        (liveReady : ready.ms = none) (sum : (ready.regs.get .rdi).toNat = payload)
        (keptReady : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 →
          ready.regs.get r = state.regs.get r) :
        ∃ out events, runUntilReturn base allowed sequential 10 0 (tick + setupCost) ready =
          some (out, events) ∧ WordOverflowReturn state out events 10 ∧ traceReads events = linkReads ∧ traceShape events = headerShape ++ finishShape := by
      have finish (count : Nat) (_ : count ∈ [3, 6]) (bounded : Cpu)
          (boundedPC : bounded.rip = base + 0x340) (memBounded : bounded.mem = ready.mem)
          (liveBounded : bounded.ms = none)
          (keptBounded : ∀ r, r ≠ .rax → bounded.regs.get r = ready.regs.get r)
          (headerLength : (bounded.regs.get .rax).toNat = prefixSize (ready.regs.get .rdi).toNat) :
          ∃ out events, runUntilReturn base allowed sequential 4 0
            (tick + setupCost + count) bounded = some (out, events) ∧
            WordOverflowReturn state out events 4 ∧ traceReads events = linkReads ∧ traceShape events = finishShape := by
        have samePayload : (bounded.regs.get .rdi).toNat = payload := by
          rw [keptBounded .rdi (by decide), sum]
        have stack : bounded.regs.get .rsp = state.regs.get .rsp :=
          (keptBounded .rsp (by decide)).trans (keptReady .rsp (by decide) (by decide) (by decide) (by decide))
        have arithmetic : 2 ^ 64 ≤ (bounded.regs.get .rdi).toNat +
            (bounded.regs.get HeaderSite.list.addSource).toNat := by
          rw [HeaderSite.addSource, samePayload, headerLength, sum]
          have expected := list_subtree_length (data := data) inside kind
          change subtreeLength records data index = prefixSize payload + payload at expected
          rw [expected] at overflow
          simpa only [Nat.add_comm] using overflow
        obtain ⟨out, trace, run, status, rip, sp, mem, live, len, nativeReads, finishObserved⟩ :=
          measure_finish_overflow .list (tick + setupCost + count) boundedPC (by rwa [memBounded, memReady])
            liveBounded overflowPC (by rwa [memBounded, memReady, stack])
            (fetch (0x340, 3) (by simp)) (fetch (0x343, 2) (by simp))
            (fetch (0x357, 5) (by simp)) (fetch (0x35c, 1) (by simp)) (by rwa [stack]) arithmetic
        exact ⟨out, trace, run, ⟨status, by simpa only [memBounded, memReady, stack] using rip,
          by simpa only [stack] using sp, mem.trans (memBounded.trans memReady), live, Nat.le_of_eq len⟩,
          by simpa only [stack] using nativeReads,
          by simpa only [stack, HeaderSite.addOffset] using finishObserved⟩
      obtain ⟨out, head, tail, count, headerReads, headerObserved, run, ⟨status, rip, sp, mem, live, length⟩, returnReads, finishObserved⟩ :=
        measure_header_loaded .list (fuel := 4) (tick := tick + setupCost)
          (post := fun out events => WordOverflowReturn state out events 4 ∧ traceReads events = linkReads ∧ traceShape events = finishShape)
          readyPC (by rwa [memReady]) liveReady addPC
          (fetch (0x327, 7) (by simp)) (fetch (0x32e, 4) (by simp)) (fetch (0x332, 2) (by simp))
          (fetch (0x334, 4) (by simp)) (fetch (0x338, 4) (by simp)) (fetch (0x33c, 4) (by simp)) finish
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at count
      have padded := runUntilReturn_moreFuel base allowed sequential run (6 - head.length)
      rw [show 4 + head.length + (6 - head.length) = 10 by omega] at padded
      exact ⟨out, head ++ tail, padded, ⟨status, rip, sp, mem, live,
        by rw [List.length_append]; omega⟩, by rw [traceReads_append, headerReads, List.nil_append, returnReads],
        by
          rw [traceShape_append, headerObserved, finishObserved]
          simp only [HeaderSite.start, HeaderSite.lengthRegister, sum, headerShape]⟩
    obtain ⟨out, events, run, head, tail, count, joined, ⟨⟨status, rip, sp, mem, live, length⟩, nativeLink, headerObserved⟩, nativeReads, bodyObserved⟩ :=
      measure_list_payload (fuel := 10) (tick := tick) wf inside kind pc image live pos itemBase
        scratchBase word read tables fitsIndex payloadFits back exit (fun site member => fetch site (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
          grind)) header
    rw [show 10 + (8 * (childrenOf records index).length + 6) =
      8 * (childrenOf records index).length + 16 by omega] at run
    refine ⟨out, events, run, ⟨status, rip, sp, mem, live,
      by rw [joined, List.length_append, count]; omega⟩, ?_, ?_⟩
    · rw [joined, traceReads_append, nativeReads, nativeLink]
      exact fun _ => id
    · rw [joined, traceShape_append, bodyObserved, headerObserved, measureListShape,
        if_neg (Nat.not_le_of_lt payloadFits), if_pos totalOverflow]
      simp only [headerShape, finishShape, payload, limit, List.append_assoc]

  · have first (ready : Cpu) (readyPC : ready.rip = base + 0x30e)
        (sameMem : ready.mem = state.mem) (isLive : ready.ms = none)
        (endPosition : ready.regs.get .r11 = state.regs.get .r9 + BitVec.ofNat 64 (recordAt records index).items)
        (startPosition : ready.regs.get .rcx = state.regs.get .r9 + 1) (zero : ready.regs.get .rdi = 0)
        (kept : ∀ r, r ≠ .r11 → r ≠ .rcx → r ≠ .rdi → ready.regs.get r = state.regs.get r) :
        ∃ out events, runUntilReturn base allowed sequential work 0 (tick + 4) ready =
          some (out, events) ∧ WordOverflowReturn state out events work ∧
          (∀ addr ∈ traceReads events, addr ∈ childReads ++ linkReads) ∧ traceShape events = childShape := by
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
      have code : ImageLoaded base ready.mem := by rwa [sameMem]
      have table : ready.regs.get .r8 = items := by rwa [kept .r8 (by decide) (by decide) (by decide)]
      have slots : ready.regs.get .rdx = scratch := by rwa [kept .rdx (by decide) (by decide) (by decide)]
      have accum : (ready.regs.get .rdi).toNat = 0 := by rw [zero]; rfl
      have stack : ready.regs.get .rsp = state.regs.get .rsp :=
        kept .rsp (by decide) (by decide) (by decide)
      have sumOver : wordLimit ≤ 0 + childSum records data (index + 1) limit := by
        simpa only [Nat.zero_add] using Nat.le_of_not_gt payloadFits
      obtain ⟨out, trace, run, ⟨status, rip, sp, mem, live, length⟩, reads, observed⟩ :=
        measure_child_sum_overflow (tick := tick + 4) (index + 1) limit 0 readyPC code
          isLive startNat endNat table slots accum part layout sumOver back exit overflowPC
          (by rwa [sameMem, stack]) (by rwa [stack]) (fun site member => fetch site (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
          grind))
      refine ⟨out, trace, run, ⟨status, by simpa only [sameMem, stack] using rip,
        by simpa only [stack] using sp, mem.trans sameMem, live, length⟩, ?_, ?_⟩
      · simpa only [stack] using reads
      · simpa only [stack] using observed
    obtain ⟨out, head, tail, count, nativeSetup, setupShape, run, ⟨status, rip, sp, mem, live, length⟩, nativeReads, childObserved⟩ :=
      measure_list_setup (fuel := work) (tick := tick) pc image live
        (fetch (0x301, 4) (by simp)) (fetch (0x305, 3) (by simp))
        (fetch (0x308, 4) (by simp)) (fetch (0x30c, 2) (by simp)) read word first
    have padded := runUntilReturn_moreFuel base allowed sequential run 6
    rw [show work + 4 + 6 = 8 * (childrenOf records index).length + 16 by omega] at padded
    refine ⟨out, head ++ tail, padded, ⟨status, rip, sp, mem, live,
      by rw [List.length_append, count]; omega⟩, ?_, ?_⟩
    · apply traceReads_append_subset
      · intro addr member
        rw [nativeSetup] at member
        exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl member)))
      · intro addr member
        rcases List.mem_append.mp (nativeReads addr member) with child | ret
        · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr child)))
        · exact List.mem_append.mpr (.inr ret)
    · rw [traceShape_append, setupShape, childObserved, measureListShape,
        if_pos (Nat.le_of_not_gt payloadFits), List.append_nil]

end Rlp.X86_64
