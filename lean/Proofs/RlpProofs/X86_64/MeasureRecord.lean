import RlpProofs.X86_64.MeasureKind
import RlpProofs.X86_64.MeasureLeaf
import RlpProofs.X86_64.MeasureList

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

def measureRecordBudget (records : Array Record) (index : Nat) : Nat :=
  18 + 8 * (childrenOf records index).length

def recordBodyReadAddresses (record items data scratch : Val) (records : Array Record)
    (index : Nat) : List Val :=
  let r := recordAt records index
  if r.kind = .bytes then leafReadAddresses record data r.length r.offset
  else (Access.mk .read (record + 24) 8).addresses ++
    childReadAddresses items scratch records (index + 1) (index + r.items)

def recordReadAddresses (record items data scratch : Val) (records : Array Record)
    (index : Nat) : List Val :=
  (Access.mk .read record 8).addresses ++ recordBodyReadAddresses record items data scratch records index

theorem boundedFetch {base : Val} {allowed : Access → Bool}
    (grant : ∀ offset length, offset + length ≤ image.size →
      allowed ⟨.fetch, base + BitVec.ofNat 64 offset, length⟩ = true)
    (rows : List (Nat × Nat)) (fits : rows.all (fun (offset, length) =>
      decide (offset + length ≤ image.size)) = true) :
    ∀ row ∈ rows, allowed ⟨.fetch, base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
  intro row member
  obtain ⟨offset, length⟩ := row
  exact grant offset length (decide_eq_true_eq.mp (List.all_eq_true.mp fits _ member))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2200000 in
/-- With fitting reference lengths available for earlier iterations, the
actual native record branch reaches the scratch store with this record's
complete encoded length. Child slot contents come from the current memory. -/
theorem measure_record_fitting {base items scratch : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    {records : Array Record} {data : ByteArray} {index : Nat}
    (wf : WellFormed records data) (inside : index < records.size)
    (pc : state.rip = base + 0x2bd) (imageLoaded : ImageLoaded base state.mem) (live : state.ms = none)
    (pos : (state.regs.get .r9).toNat = index) (itemBase : state.regs.get .r8 = items)
    (scratchBase : state.regs.get .rdx = scratch)
    (record : RecordAt state.mem.read (state.regs.get .r10) 0 (recordAt records index))
    (fitsIndex : index + (recordAt records index).items < 2 ^ 64)
    (fitsLength : subtreeLength records data index < wordLimit)
    (sample : (recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
      state.mem.read (state.regs.get .rsi + BitVec.ofNat 64 (recordAt records index).offset) =
        data[(recordAt records index).offset]!.toBitVec)
    (children : (recordAt records index).kind = .list →
      ChildTables state items scratch records data (index + 1) (index + (recordAt records index).items) allowed)
    (exec : ∀ offset length, offset + length ≤ image.size →
      allowed ⟨.fetch, base + BitVec.ofNat 64 offset, length⟩ = true)
    (canonical : ∀ offset < image.size, X86.canonical (base + BitVec.ofNat 64 offset) = true)
    (kindRead : allowed ⟨.read, state.regs.get .r10, 8⟩ = true)
    (offsetRead : allowed ⟨.read, state.regs.get .r10 + 8, 8⟩ = true)
    (lengthRead : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (spanRead : allowed ⟨.read, state.regs.get .r10 + 24, 8⟩ = true)
    (byteRead : (recordAt records index).kind = .bytes → (recordAt records index).length = 1 →
      allowed ⟨.read, state.regs.get .rsi + BitVec.ofNat 64 (recordAt records index).offset, 1⟩ = true)
    (continues : ∀ (next : Cpu) (nextTick : Nat), next.rip = base + 0x345 →
      next.mem = state.mem → next.ms = none →
      (next.regs.get .rdi).toNat = subtreeLength records data index →
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length ≤ measureRecordBudget records index ∧
      traceReads leading = recordReadAddresses (state.regs.get .r10) items (state.regs.get .rsi) scratch records index ∧
      traceShape leading = measureRecordAtShape base (state.regs.get .r10) items (state.regs.get .rsi) scratch
        (state.regs.get .rsp) records data index ∧
      runUntilReturn base allowed sequential (fuel + measureRecordBudget records index) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  let recordEntry := recordAt records index
  let restBudget := 16 + 8 * (childrenOf records index).length
  let bodyShape := if recordEntry.kind = .bytes then
    measureLeafShape base (state.regs.get .r10) (state.regs.get .rsi) (state.regs.get .rsp)
      recordEntry.length recordEntry.offset (decide (data[recordEntry.offset]! < 0x80))
    else measureListShape base (state.regs.get .r10) items scratch (state.regs.get .rsp) records data index
  let Done : Cpu → List Event → Prop := fun out events =>
    ∃ leading tail, leading.length ≤ restBudget ∧ events = leading ++ tail ∧ post out tail ∧
      traceReads leading = recordBodyReadAddresses (state.regs.get .r10) items (state.regs.get .rsi) scratch records index ∧ traceShape leading = bodyShape
  have dispatch (next : Cpu)
      (nextPC : next.rip = if recordEntry.kind = .bytes then base + 0x2c3 else base + 0x301)
      (sameMem : next.mem = state.mem) (nextLive : next.ms = none) (regs : next.regs = state.regs) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + restBudget) 0 (tick + 2) next =
        some (out, events) ∧ Done out events := by
    have nextCode : ImageLoaded base next.mem := by rwa [sameMem]
    have offset : WordAt next.mem.read (next.regs.get .r10) 8 recordEntry.offset := by
      rw [sameMem, regs]
      exact record.2.1
    have length : WordAt next.mem.read (next.regs.get .r10) 16 recordEntry.length := by
      rw [sameMem, regs]
      exact record.2.2.1
    have count : WordAt next.mem.read (next.regs.get .r10) 24 recordEntry.items := by
      rw [sameMem, regs]
      exact record.2.2.2
    cases kind : recordEntry.kind with
    | bytes =>
      have leafPC : next.rip = base + 0x2c3 := by simpa only [kind, if_pos rfl] using nextPC
      have sized : subtreeLength records data index = leafLength data recordEntry.offset recordEntry.length :=
        leaf_subtree_length inside kind
      have fitsLeaf : leafLength data recordEntry.offset recordEntry.length < 2 ^ 64 := by rwa [← sized]
      have observed (singleton : recordEntry.length = 1) :
          next.mem.read (next.regs.get .rsi + BitVec.ofNat 64 recordEntry.offset) = data[recordEntry.offset]!.toBitVec := by
        rw [sameMem, regs]
        exact sample kind singleton
      have allowedByte (singleton : recordEntry.length = 1) :
          allowed ⟨.read, next.regs.get .rsi + BitVec.ofNat 64 recordEntry.offset, 1⟩ = true := by
        rw [regs]
        exact byteRead kind singleton
      have after (stored : Cpu) (t : Nat) (store : stored.rip = base + 0x345)
          (mem : stored.mem = next.mem) (running : stored.ms = none)
          (value : (stored.regs.get .rdi).toNat = leafLength data recordEntry.offset recordEntry.length)
          (kept : ∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .r11 → stored.regs.get r = next.regs.get r) :
          ∃ out tail, runUntilReturn base allowed sequential fuel 0 t stored = some (out, tail) ∧ post out tail :=
        continues stored t store (mem.trans sameMem) running (value.trans sized.symm)
          (fun r a _ d l => (kept r a d l).trans (congrArg (fun rs => Regs.get rs r) regs))
      obtain ⟨out, leading, tail, bound, reads, observedShape, actual, result⟩ :=
        measure_leaf_record (fuel := fuel) (tick := tick + 2) data recordEntry.offset recordEntry.length leafPC nextCode nextLive
          length offset observed fitsLeaf (canonical 0x2de (by decide)) (canonical 0x2f7 (by decide))
          (canonical 0x345 (by decide)) (by rwa [regs]) (by rwa [regs]) allowedByte
          (boundedFetch exec _ (by decide +kernel)) after
      have padded := runUntilReturn_moreFuel base allowed sequential actual (restBudget - 16)
      have budget : fuel + 16 + (restBudget - 16) = fuel + restBudget := by unfold restBudget; omega
      rw [budget] at padded
      refine ⟨out, leading ++ tail, padded, leading, tail, by unfold restBudget; omega, rfl, result, ?_, ?_⟩
      · rw [reads, regs, recordBodyReadAddresses, if_pos kind]
      · rw [observedShape, regs]
        simp only [bodyShape, if_pos kind]
    | list =>
      have distinct : Kind.list ≠ .bytes := by decide
      have listPC : next.rip = base + 0x301 := by simpa only [kind, if_neg distinct] using nextPC
      have childLayout : ChildTables next items scratch records data (index + 1) (index + recordEntry.items) allowed := by
        cases children kind with
        | mk size span sizeGrant spanGrant =>
          exact ⟨fun i lo hi => sameMem ▸ size i lo hi, fun i lo hi => sameMem ▸ span i lo hi,
            sizeGrant, spanGrant⟩
      have after (stored : Cpu) (t : Nat) (store : stored.rip = base + 0x345)
          (mem : stored.mem = next.mem) (running : stored.ms = none)
          (value : (stored.regs.get .rdi).toNat = subtreeLength records data index)
          (kept : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdi → r ≠ .r11 →
            stored.regs.get r = next.regs.get r) :
          ∃ out tail, runUntilReturn base allowed sequential fuel 0 t stored = some (out, tail) ∧ post out tail :=
        continues stored t store (mem.trans sameMem) running value
          (fun r a c d l => (kept r a c d l).trans (congrArg (fun rs => Regs.get rs r) regs))
      obtain ⟨out, leading, tail, bound, reads, observedShape, actual, result⟩ :=
        measure_list_record (fuel := fuel) (tick := tick + 2) wf inside kind listPC nextCode nextLive
          (by rwa [regs]) (by rwa [regs]) (by rwa [regs]) count (by rwa [regs]) childLayout fitsIndex
          fitsLength (canonical 0x30e (by decide)) (canonical 0x327 (by decide))
          (canonical 0x340 (by decide)) (canonical 0x345 (by decide))
          (boundedFetch exec _ (by decide +kernel)) after
      have padded := runUntilReturn_moreFuel base allowed sequential actual 2
      have budget : fuel + (8 * (childrenOf records index).length + 14) + 2 = fuel + restBudget := by
        unfold restBudget
        omega
      rw [budget] at padded
      refine ⟨out, leading ++ tail, padded, leading, tail, by unfold restBudget; omega, rfl, result, ?_, ?_⟩
      · rw [reads, regs, recordBodyReadAddresses, if_neg (kind ▸ distinct)]
      · rw [observedShape, regs]
        simp only [bodyShape, if_neg (kind ▸ distinct)]
  obtain ⟨out, choice, events, len, kindReads, kindShape, actual, leading, tail, bound, eq, result, bodyReads, observedBody⟩ :=
    measure_kind_dispatch recordEntry.kind (fuel := fuel + restBudget) (tick := tick) pc imageLoaded live
      (canonical 0x301 (by decide)) (exec 0x2bd 4 (by decide)) (exec 0x2c1 2 (by decide))
      kindRead record.1 dispatch
  have cost : fuel + restBudget + 2 = fuel + measureRecordBudget records index := by
    unfold restBudget measureRecordBudget
    omega
  rw [cost, eq, ← List.append_assoc] at actual
  refine ⟨out, choice ++ leading, tail, ?_, ?_, ?_, actual, result⟩
  · rw [List.length_append, len]
    unfold restBudget measureRecordBudget at *
    omega
  · rw [traceReads_append, kindReads, bodyReads]
    rfl
  · rw [traceShape_append, kindShape, observedBody]
    rfl

end Rlp.X86_64
