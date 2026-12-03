import RlpProofs.X86_64.Measure
import RlpProofs.X86_64.Target
import RlpProofs.X86_64.Schedule

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

/-- Internal measure entry. The linked caller can save a return RIP within
the shared image while preserving the same ABI, disjoint memory, and grants. -/
structure MeasureCoreEntry (call : Call) (place : Rlp.Baseline.Placement) (authority : Authority)
    (state : Cpu) : Prop where
  input : call.valid (memory state)
  codeValid : place.code.Valid
  stackValid : place.stack.Valid
  linkValid : place.callerLink.Valid
  linkInStack : ∀ a, place.callerLink.Contains a → place.stack.Contains a
  separated : Separated (place.code :: call.inputs) (place.stack :: call.mutableRegions)
  fetch : ∀ a, place.code.Contains a → authority.executable a
  read : ∀ a, call.inputReadable a ∨ call.headerReadable a ∨ place.stack.Contains a → authority.readable a
  write : ∀ a, place.stack.Contains a ∨ (∃ w ∈ call.mutableRegions, w.Contains a) →
    authority.readable a ∧ authority.writable a
  native : EntryState call place state

theorem MeasureCoreEntry.of_entry {call : Call} {place : Rlp.Baseline.Placement}
    {authority : Authority} {state : Cpu}
    (entry : Rlp.Baseline.Entry target .measure call place authority state) :
    MeasureCoreEntry call place authority state := by
  obtain ⟨_, valid, placement, _, native⟩ := entry
  obtain ⟨code, stack, link, _, contained, separated, fetch, read, write⟩ := placement
  exact ⟨valid, code, stack, link, contained, separated, fetch, read, write, native⟩

theorem permits_of_lanes (authority : Authority) (kind : AccessKind) (base : Val) (count : Nat)
    (lanes : ∀ i < count, match kind with
      | .fetch => authority.executable (base + BitVec.ofNat 64 i)
      | .read => authority.readable (base + BitVec.ofNat 64 i)
      | .write => authority.writable (base + BitVec.ofNat 64 i)) :
    permits authority ⟨kind, base, count⟩ = true := by
  classical
  unfold permits
  rw [decide_eq_true_eq]
  intro address member
  obtain ⟨i, ranged, rfl⟩ := List.mem_map.mp member
  exact lanes i (List.mem_range.mp ranged)

private theorem refusal_fetch_bounds :
    (measurePrefixForms ++ measureRefusalForms).all
      (fun row => decide (row.1 + row.2.2 ≤ image.size)) = true := by decide +kernel

def entryReadable (call : Call) (place : Rlp.Baseline.Placement) (address : Val) : Prop :=
  call.inputReadable address ∨ call.headerReadable address ∨ place.callerLink.Contains address

/-- Capacity refusal borrows only the entry-readable headers and caller link. -/
def refusalAuthority (place : Rlp.Baseline.Placement) (call : Call) (authority : Authority) : Authority where
  executable address := authority.executable address ∧ place.code.Contains address
  readable address := authority.readable address ∧
    (call.inputReadable address ∨ call.headerReadable address ∨ place.callerLink.Contains address)
  writable _ := False

private theorem refusal_widen {place : Rlp.Baseline.Placement} {call : Call} {authority : Authority}
    {access : Access} (allowed : permits (refusalAuthority place call authority) access = true) :
    permits authority access = true := by
  classical
  unfold permits
  rw [decide_eq_true_eq]
  intro address member
  have lane := permit_byte allowed address member
  cases access with
  | mk kind _ _ =>
    cases kind
    · exact lane.1
    · exact lane.1
    · exact lane.elim

/-- The admitted ABI entry establishes all grants for the sequential
insufficient-scratch execution. The native result agrees with the portable
reference, and the entire memory is unchanged. -/
theorem measure_insufficient_core
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : MeasureCoreEntry
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (insufficient : scratch.bytes < scratchSize records.size) :
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential 10 0 0 state =
      some (out, trace) ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt (memory out) (status out) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.rip = place.returnAddress ∧
      out.mem = state.mem ∧ out.ms = none ∧ trace.length = 10 ∧
      (∀ event ∈ trace, event.accesses.all (permits (refusalAuthority place
        (.measure items data scratch itemsOffset dataOffset records bytes) authority)) = true) ∧
      traceShape trace = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
        itemsOffset dataOffset scratch.bytes records bytes := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  let limited := refusalAuthority place call authority
  obtain ⟨layout, codeValid, _, linkValid, linkWithin, _, mayExecute, mayRead, _, native⟩ := entry
  obtain ⟨itemsLayout, dataLayout, _, scratchLayout⟩ := layout
  obtain ⟨itemsSized, offsetLower, _, itemsSpace, _, itemsCount⟩ := itemsLayout.1
  obtain ⟨dataSized, dataOffsetLower, _, dataSpace, _, _⟩ := dataLayout.1
  obtain ⟨itemsValid, _, _, itemsHeaderSize⟩ := itemsSized
  obtain ⟨dataValid, _, _, _⟩ := dataSized
  obtain ⟨scratchValid, _, scratchLower, scratchSizeWord⟩ := scratchLayout
  have args : state.regs.get .rdi = items.base ∧ state.regs.get .rsi = data.base ∧
      state.regs.get .rdx = scratch.base := by
    have supplied := native.arguments
    simpa [Call.argumentPointers] using supplied
  have countWord : WordAt state.mem.read (state.regs.get .rdi) 16 records.size :=
    args.1.symm ▸ itemsCount
  have scratchWord : WordAt state.mem.read (state.regs.get .rdx) 0 scratch.bytes :=
    args.2.2.symm ▸ scratchSizeWord
  have fits : scratchSize records.size < 2 ^ 64 := by
    have bound : items.bytes < 2 ^ 64 := itemsHeaderSize.1
    unfold scratchSize
    omega
  have fetch (row : Nat × Form × Nat) (listed : row ∈ measurePrefixForms ++ measureRefusalForms) :
      permits limited ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2.2⟩ = true := by
    apply permits_of_lanes
    intro i inRow
    have belongs : place.code.Contains (place.code.base + BitVec.ofNat 64 row.1 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := decide_eq_true_eq.mp ((List.all_eq_true.mp refusal_fetch_bounds) row listed)
      exact code_address codeValid (show row.1 + i < place.code.bytes by
        have mapped := native.codeSize
        omega)
    exact ⟨mayExecute _ belongs, belongs⟩
  have itemsHeaderValid : (Region.mk items.base 24).Valid := by
    change items.base.toNat + items.bytes ≤ 2 ^ 64 at itemsValid
    change items.base.toNat + 24 ≤ 2 ^ 64
    omega
  have dataHeaderValid : (Region.mk data.base 24).Valid := by
    change data.base.toNat + data.bytes ≤ 2 ^ 64 at dataValid
    change data.base.toNat + 24 ≤ 2 ^ 64
    omega
  have scratchHeaderValid : (Region.mk scratch.base 8).Valid := by
    change scratch.base.toNat + scratch.bytes ≤ 2 ^ 64 at scratchValid
    change scratch.base.toNat + 8 ≤ 2 ^ 64
    omega
  have itemRead (offset : Nat) (fitsHeader : offset + 8 ≤ 24) :
      permits limited ⟨.read, state.regs.get .rdi + BitVec.ofNat 64 offset, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    suffices inside : call.inputReadable _ from
      ⟨mayRead _ (.inl inside), .inl inside⟩
    unfold Call.inputReadable
    left
    left
    rw [args.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address itemsHeaderValid (show offset + i < 24 by omega)
  have dataRead : permits limited ⟨.read, state.regs.get .rsi + 8, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    suffices inside : call.inputReadable _ from
      ⟨mayRead _ (.inl inside), .inl inside⟩
    change (_ ∨ _) ∨ (Region.mk data.base 24).Contains _ ∨ _
    right
    left
    rw [args.2.1, BitVec.add_assoc]
    change (Region.mk data.base 24).Contains (data.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact code_address dataHeaderValid (show 8 + i < 24 by omega)
  have scratchRead : permits limited ⟨.read, state.regs.get .rdx, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    suffices inside : call.headerReadable _ from
      ⟨mayRead _ (.inr (.inl inside)), .inr (.inl inside)⟩
    change (Region.mk scratch.base 8).Contains _
    rw [args.2.2]
    exact code_address scratchHeaderValid lane
  have linkRead : permits limited ⟨.read, state.regs.get .rsp, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    suffices inside : place.callerLink.Contains _ from
      ⟨mayRead _ (.inr (.inr (linkWithin _ inside))), .inr (.inr inside)⟩
    rw [← native.linkBase]
    exact code_address linkValid (native.linkSize.symm ▸ lane)
  have safe : canonical (place.code.base + 0x351) = true := by
    apply native.canonicalFootprint
    refine ⟨place.code, by simp, ?_⟩
    have static : 0x351 < image.size := by decide +kernel
    exact code_address codeValid (Nat.lt_of_lt_of_le static native.codeSize)
  have canonicalLink : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true := by
    rw [native.link]
    exact native.canonicalReturn
  have pc : state.rip = place.code.base + 0x280 := native.pc
  obtain ⟨out, trace, run, result, sp, rip, mem, live, steps, observedShape⟩ :=
    measure_insufficient_loaded place.code.base (permits limited) state pc native.loaded native.live
      fetch (itemRead 8 (by decide)) (itemRead 16 (by decide)) dataRead scratchRead safe
      canonicalLink linkRead records.size scratch.bytes countWord scratchWord fits insufficient
  have wide : runUntilReturn place.code.base (permits authority) sequential 10 0 0 state = some (out, trace) :=
    runUntilReturn_widen run (fun _ permission => refusal_widen permission)
  refine ⟨out, trace, wide, ?_, sp, rip.trans native.link, mem, live, steps, runUntilReturn_permits run, ?_⟩
  · have exactRef := measure_short records bytes scratch.bytes insufficient
    have statusOne : status out = 1 := by
      unfold status
      rw [result]
      rfl
    change call.resultAt (memory out) (status out)
    simp only [call, Call.resultAt, exactRef]
    exact statusOne
  · rw [observedShape, args.1, args.2.1, args.2.2, measureCallShape, if_pos insufficient, List.append_assoc]
    rfl

theorem measure_insufficient_entry
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (insufficient : scratch.bytes < scratchSize records.size) :
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential 10 0 0 state =
      some (out, trace) ∧
      (Call.measure items data scratch itemsOffset dataOffset records bytes).resultAt (memory out) (status out) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.rip = place.returnAddress ∧
      out.mem = state.mem ∧ out.ms = none ∧ trace.length = 10 ∧
      (∀ event ∈ trace, event.accesses.all (permits (refusalAuthority place
        (.measure items data scratch itemsOffset dataOffset records bytes) authority)) = true) ∧
      traceShape trace = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
        itemsOffset dataOffset scratch.bytes records bytes :=
  measure_insufficient_core (MeasureCoreEntry.of_entry entry) insufficient

private theorem refusal_trace_initialized {p : Rlp.Baseline.Placement} {c : Call} {a : Authority}
    {events : List Event}
    (scope : ∀ event ∈ events, event.accesses.all (permits (refusalAuthority p c a)) = true) :
    TraceInitialized (entryReadable c p) (fun _ => False) events := by
  apply traceInitialized_of_reads
  intro addr read
  obtain ⟨event, member, read⟩ := List.mem_flatMap.mp read
  change addr ∈ (event.accesses.filter (fun access => decide (access.kind = .read))).flatMap Access.addresses at read
  obtain ⟨access, chosen, lane⟩ := List.mem_flatMap.mp read
  obtain ⟨accessMember, kind⟩ := List.mem_filter.mp chosen
  have permission := permit_byte (List.all_eq_true.mp (scope event member) access accessMember) addr lane
  rw [decide_eq_true_eq.mp kind] at permission
  exact .inl permission.2

/-- At the published instruction budget, the actual target returns the
reference's insufficient-scratch result under the idle schedule. -/
theorem measure_insufficient_target
    {items data scratch : Region} {itemsOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Rlp.Baseline.Placement} {authority : Authority} {state : Cpu}
    (entry : Rlp.Baseline.Entry target .measure
      (.measure items data scratch itemsOffset dataOffset records bytes) place authority state)
    (insufficient : scratch.bytes < scratchSize records.size) :
    let call := Call.measure items data scratch itemsOffset dataOffset records bytes
    ∃ out events, target.run place authority (fun _ m => m) call.instructionBound state =
      some (out, events) ∧
      call.resultAt (target.memory out) (target.status out) ∧
      out.rip = place.returnAddress ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧
      out.mem = state.mem ∧ out.ms = none ∧ events.length = 10 ∧
      (∃ raw, raw.map Event.public = events ∧ TraceInitialized (entryReadable call place) (fun _ => False) raw ∧
        traceShape raw = measureCallShape place.code.base items.base data.base scratch.base (state.regs.get .rsp)
          itemsOffset dataOffset scratch.bytes records bytes) := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  obtain ⟨out, trace, actual, reference, stack, pc, preserved, live, length, scope, observedShape⟩ :=
    measure_insufficient_entry entry insufficient
  have enough : 10 ≤ call.instructionBound := by
    change 10 ≤ 2048 * (1 + records.size)
    omega
  have run := runUntilReturn_moreFuel place.code.base (permits authority) sequential
    actual (call.instructionBound - 10)
  have atBound : 10 + (call.instructionBound - 10) = call.instructionBound := by omega
  rw [atBound] at run
  refine ⟨out, trace.map Event.public, ?_, reference, pc, stack, preserved, live, by simpa using length, ⟨trace, rfl, refusal_trace_initialized scope, observedShape⟩⟩
  change scheduledRun place authority (fun _ m => m) call.instructionBound state = _
  rw [scheduledRun_idle, run]
  rfl

end Rlp.X86_64
