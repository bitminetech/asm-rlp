import RlpProofs.X86_64.MeasureRecord
import RlpProofs.X86_64.MeasureLeafOverflow
import RlpProofs.X86_64.MeasureListOverflow

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- With the already measured child slots available, an oversized record
returns status 7 through the saved link before writing this scratch slot. -/
theorem measure_record_overflow {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {tick : Nat} {records : Array Record} {data : ByteArray} {index : Nat}
    (wf : WellFormed records data) (inside : index < records.size)
    (pc : state.rip = base + 0x2bd) (imageLoaded : ImageLoaded base state.mem) (live : state.ms = none)
    (pos : (state.regs.get .r9).toNat = index) (itemBase : state.regs.get .r8 = items)
    (scratchBase : state.regs.get .rdx = scratch)
    (record : RecordAt state.mem.read (state.regs.get .r10) 0 (recordAt records index))
    (fitsIndex : index + (recordAt records index).items < 2 ^ 64)
    (overflow : wordLimit ≤ subtreeLength records data index)
    (children : (recordAt records index).kind = .list →
      ChildTables state items scratch records data (index + 1) (index + (recordAt records index).items) allowed)
    (exec : ∀ offset length, offset + length ≤ image.size →
      allowed ⟨.fetch, base + BitVec.ofNat 64 offset, length⟩ = true)
    (canonical : ∀ offset < image.size, X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (kindRead : allowed ⟨.read, state.regs.get .r10, 8⟩ = true)
    (lengthRead : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (spanRead : allowed ⟨.read, state.regs.get .r10 + 24, 8⟩ = true)
    (returnTarget : X86.canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential (measureRecordBudget records index) 0 tick state =
      some (out, trace) ∧ WordOverflowReturn state out trace (measureRecordBudget records index) ∧
      (∀ addr ∈ traceReads trace, addr ∈
        recordReadAddresses (state.regs.get .r10) items (state.regs.get .rsi) scratch records index ++
          (Access.mk .read (state.regs.get .rsp) 8).addresses) ∧
      traceShape trace = measureRecordAtShape base (state.regs.get .r10) items (state.regs.get .rsi) scratch
        (state.regs.get .rsp) records data index := by
  let recordEntry := recordAt records index
  let cost := 16 + 8 * (childrenOf records index).length
  let link := (Access.mk .read (state.regs.get .rsp) 8).addresses
  let body := recordBodyReadAddresses (state.regs.get .r10) items (state.regs.get .rsi) scratch records index
  let bodyShape := if recordEntry.kind = .bytes then
    measureLeafShape base (state.regs.get .r10) (state.regs.get .rsi) (state.regs.get .rsp)
      recordEntry.length recordEntry.offset (decide (data[recordEntry.offset]! < 0x80))
    else measureListShape base (state.regs.get .r10) items scratch (state.regs.get .rsp) records data index
  have dispatch (next : Cpu)
      (nextPC : next.rip = if recordEntry.kind = .bytes then base + 0x2c3 else base + 0x301)
      (sameMem : next.mem = state.mem) (nextLive : next.ms = none) (regs : next.regs = state.regs) :
      ∃ out events, runUntilReturn base allowed sequential cost 0 (tick + 2) next =
        some (out, events) ∧ WordOverflowReturn state out events cost ∧
        (∀ addr ∈ traceReads events, addr ∈ body ++ link) ∧ traceShape events = bodyShape := by
    have nextCode : ImageLoaded base next.mem := by rwa [sameMem]
    have canonicalLink : X86.canonical (next.mem.readSize .q (next.regs.get .rsp)) = true := by rwa [sameMem, regs]
    have grant : allowed ⟨.read, next.regs.get .rsp, 8⟩ = true := by rwa [regs]
    cases kind : recordEntry.kind with
    | bytes =>
      have leafPC : next.rip = base + 0x2c3 := by simpa only [kind, if_pos rfl] using nextPC
      have sized : subtreeLength records data index = leafLength data recordEntry.offset recordEntry.length :=
        leaf_subtree_length inside kind
      have over : wordLimit ≤ leafLength data recordEntry.offset recordEntry.length := by rwa [← sized]
      have length : WordAt next.mem.read (next.regs.get .r10) 16 recordEntry.length := by
        rw [sameMem, regs]
        exact record.2.2.1
      obtain ⟨out, trace, run, ⟨status, rip, sp, mem, live, bound⟩, readers, observedShape⟩ :=
        measure_leaf_record_overflow data recordEntry.offset recordEntry.length leafPC nextCode nextLive length over
          (canonical 0x2de (by decide)) (canonical 0x2f7 (by decide)) (canonical 0x357 (by decide))
          canonicalLink grant (by rwa [regs]) (boundedFetch exec _ (by decide +kernel))
      have padded := runUntilReturn_moreFuel base allowed sequential run (cost - 14)
      have enough : 14 ≤ cost := by unfold cost; omega
      rw [show 14 + (cost - 14) = cost by omega] at padded
      refine ⟨out, trace, padded, ⟨status, by simpa only [sameMem, regs] using rip,
        by simpa only [regs] using sp, mem.trans sameMem, live, by omega⟩, ?_, ?_⟩
      · intro addr member
        rw [readers, regs] at member
        rcases List.mem_append.mp member with size | ret
        · apply List.mem_append.mpr
          left
          unfold body recordBodyReadAddresses
          rw [if_pos kind]
          exact List.mem_append.mpr (.inl size)
        · exact List.mem_append.mpr (.inr ret)
      · rw [observedShape, regs]
        simp only [bodyShape, if_pos kind]
    | list =>
      have listPC : next.rip = base + 0x301 := by
        simpa only [kind, if_neg (show Kind.list ≠ .bytes by decide)] using nextPC
      have count : WordAt next.mem.read (next.regs.get .r10) 24 recordEntry.items := by
        rw [sameMem, regs]
        exact record.2.2.2
      have childLayout : ChildTables next items scratch records data (index + 1) (index + recordEntry.items) allowed := by
        cases children kind with
        | mk size span sizeGrant spanGrant =>
          exact ⟨fun i lo hi => sameMem ▸ size i lo hi, fun i lo hi => sameMem ▸ span i lo hi,
            sizeGrant, spanGrant⟩
      obtain ⟨out, trace, run, ⟨status, rip, sp, mem, live, bound⟩, readers, observedShape⟩ :=
        measure_list_record_overflow (tick := tick + 2) wf inside kind listPC nextCode nextLive
          (by rwa [regs]) (by rwa [regs]) (by rwa [regs]) count (by rwa [regs]) childLayout fitsIndex
          (canonical 0x30e (by decide)) (canonical 0x327 (by decide)) (boundedFetch exec _ (by decide +kernel))
          overflow (canonical 0x340 (by decide)) (canonical 0x357 (by decide)) canonicalLink grant
      change runUntilReturn base allowed sequential (8 * (childrenOf records index).length + 16)
        0 (tick + 2) next = some (out, trace) at run
      have eq : 8 * (childrenOf records index).length + 16 = cost := by unfold cost; omega
      rw [eq] at run bound
      refine ⟨out, trace, run, ⟨status, by simpa only [sameMem, regs] using rip,
        by simpa only [regs] using sp, mem.trans sameMem, live, bound⟩, ?_, ?_⟩
      · unfold body recordBodyReadAddresses link
        have noLeaf : (recordAt records index).kind ≠ .bytes := kind ▸ (by decide : Kind.list ≠ .bytes)
        rw [if_neg noLeaf]
        simpa only [regs] using readers
      · rw [observedShape, regs]
        have noLeaf : recordEntry.kind ≠ .bytes := kind ▸ (by decide : Kind.list ≠ .bytes)
        simp only [bodyShape, if_neg noLeaf]
  obtain ⟨out, head, tail, count, headReads, headShape, run, ⟨status, rip, sp, mem, live, length⟩, tailReads, tailShape⟩ :=
    measure_kind_dispatch recordEntry.kind (fuel := cost) (tick := tick) pc imageLoaded live
      (canonical 0x301 (by decide)) (exec 0x2bd 4 (by decide)) (exec 0x2c1 2 (by decide))
      kindRead record.1 dispatch
  have work : cost + 2 = measureRecordBudget records index := by unfold cost measureRecordBudget; omega
  rw [work] at run
  refine ⟨out, head ++ tail, run, ⟨status, rip, sp, mem, live,
    by rw [List.length_append, count, ← work]; omega⟩, ?_, ?_⟩
  · rw [traceReads_append, headReads]
    intro addr member
    unfold recordReadAddresses
    rcases List.mem_append.mp member with kindRead | later
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl kindRead)))
    · rcases List.mem_append.mp (tailReads addr later) with bodyRead | returnRead
      · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr bodyRead)))
      · exact List.mem_append.mpr (.inr returnRead)
  · rw [traceShape_append, headShape, tailShape]
    rfl

end Rlp.X86_64
