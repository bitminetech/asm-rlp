import RlpProofs.X86_64.Measure
import RlpProofs.X86_64.Target

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Layout Rlp.Reference

private theorem permits_of_lanes (authority : Authority) (kind : AccessKind) (base : Val) (count : Nat)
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

/-- The admitted ABI entry establishes all grants for the sequential
insufficient-scratch execution. The native result agrees with the portable
reference, and the entire memory is unchanged. -/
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
      out.mem = state.mem ∧ out.ms = none ∧ trace.length = 10 := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  obtain ⟨_, layout, placement, _, native⟩ := entry
  obtain ⟨itemsLayout, dataLayout, _, scratchLayout⟩ := layout
  obtain ⟨itemsSized, offsetLower, _, itemsSpace, _, itemsCount⟩ := itemsLayout.1
  obtain ⟨dataSized, dataOffsetLower, _, dataSpace, _, _⟩ := dataLayout.1
  obtain ⟨itemsValid, _, _, itemsHeaderSize⟩ := itemsSized
  obtain ⟨dataValid, _, _, _⟩ := dataSized
  obtain ⟨scratchValid, _, scratchLower, scratchSizeWord⟩ := scratchLayout
  obtain ⟨codeValid, _, linkValid, _, linkWithin, _, mayExecute, mayRead, _⟩ := placement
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
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2.2⟩ = true := by
    apply permits_of_lanes
    intro i inRow
    apply mayExecute
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have inside := decide_eq_true_eq.mp ((List.all_eq_true.mp refusal_fetch_bounds) row listed)
    exact code_address codeValid (show row.1 + i < place.code.bytes by
      have mapped := native.codeSize
      omega)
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
      permits authority ⟨.read, state.regs.get .rdi + BitVec.ofNat 64 offset, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    apply mayRead
    apply Or.inl
    unfold Call.inputReadable
    left
    left
    rw [args.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address itemsHeaderValid (show offset + i < 24 by omega)
  have dataRead : permits authority ⟨.read, state.regs.get .rsi + 8, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    apply mayRead
    apply Or.inl
    change (_ ∨ _) ∨ (Region.mk data.base 24).Contains _ ∨ _
    right
    left
    rw [args.2.1, BitVec.add_assoc]
    change (Region.mk data.base 24).Contains (data.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 i))
    rw [← BitVec.ofNat_add]
    exact code_address dataHeaderValid (show 8 + i < 24 by omega)
  have scratchRead : permits authority ⟨.read, state.regs.get .rdx, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    apply mayRead
    refine Or.inr (Or.inl ?_)
    change (Region.mk scratch.base 8).Contains _
    rw [args.2.2]
    exact code_address scratchHeaderValid lane
  have linkRead : permits authority ⟨.read, state.regs.get .rsp, 8⟩ = true := by
    apply permits_of_lanes
    intro i lane
    apply mayRead
    refine Or.inr (Or.inr (linkWithin _ ?_))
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
  obtain ⟨out, trace, run, result, sp, rip, mem, live, steps⟩ :=
    measure_insufficient_loaded place.code.base (permits authority) state pc native.loaded native.live
      fetch (itemRead 8 (by decide)) (itemRead 16 (by decide)) dataRead scratchRead safe
      canonicalLink linkRead records.size scratch.bytes countWord scratchWord fits insufficient
  refine ⟨out, trace, run, ?_, sp, rip.trans native.link, mem, live, steps⟩
  have exactRef := measure_short records bytes scratch.bytes insufficient
  have statusOne : status out = 1 := by
    unfold status
    rw [result]
    rfl
  change call.resultAt (memory out) (status out)
  simp only [call, Call.resultAt, exactRef]
  exact statusOne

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
      out.mem = state.mem ∧ out.ms = none ∧ events.length = 10 := by
  let call := Call.measure items data scratch itemsOffset dataOffset records bytes
  obtain ⟨out, trace, actual, reference, stack, pc, preserved, live, length⟩ :=
    measure_insufficient_entry entry insufficient
  have enough : 10 ≤ call.instructionBound := by
    change 10 ≤ 2048 * (1 + records.size)
    omega
  have run := runUntilReturn_moreFuel place.code.base (permits authority) sequential
    actual (call.instructionBound - 10)
  have atBound : 10 + (call.instructionBound - 10) = call.instructionBound := by omega
  rw [atBound] at run
  refine ⟨out, trace.map Event.public, ?_, reference, pc, stack, preserved, live, by simpa using length⟩
  change scheduledRun place authority (fun _ m => m) call.instructionBound state = _
  rw [scheduledRun_idle, run]
  rfl

end Rlp.X86_64
