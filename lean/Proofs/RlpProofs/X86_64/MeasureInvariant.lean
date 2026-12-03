import RlpProofs.X86_64.MeasureStore
import RlpReference.Measure
import RlpProofs.LayoutTransport

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference Crypto.Baseline

/-- The reverse measure loop has already written the reference lengths for
every record at or beyond the cursor. -/
def MeasuredSuffix (mem : Mem) (scratch : Region) (expected : Array Nat) (cursor : Nat) : Prop :=
  ∀ index : Fin expected.size, cursor ≤ index.val →
    WordAt mem.read scratch.base (8 + 8 * index.val) expected[index.val]

/-- Storing the newly measured record updates its slot, leaves all previously
measured slots intact, and extends the suffix by one. -/
theorem measuredSuffix_store {mem : Mem} {scratch : Region} {expected : Array Nat}
    {cursor : Nat} (index : cursor < expected.size)
    (sizeWord : scratch.bytes < 2 ^ 64) (enough : scratchSize expected.size ≤ scratch.bytes)
    (width : expected[cursor] < 2 ^ 64)
    (already : MeasuredSuffix mem scratch expected (cursor + 1)) :
    MeasuredSuffix
      (mem.writeSize .q (scratch.base + BitVec.ofNat 64 (8 + 8 * cursor)) (BitVec.ofNat 64 expected[cursor]))
      scratch expected cursor := by
  intro record measured
  by_cases current : record.val = cursor
  · have same : record = ⟨cursor, index⟩ := Fin.ext current
    subst record
    exact write_word_at _ _ _ _ width
  · have later : cursor + 1 ≤ record.val := by omega
    obtain ⟨oldWidth, oldWord⟩ := already record later
    refine ⟨oldWidth, fun lane => ?_⟩
    change (mem.writeN (scratch.base + BitVec.ofNat 64 (8 + 8 * cursor))
      (BitVec.ofNat 64 expected[cursor]) 8).read
      (scratch.base + BitVec.ofNat 64 (8 + 8 * record.val + lane.val)) = _
    rw [writeN_frame _]
    · exact oldWord lane
    · intro j stored equality
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at equality
      have lhs : 8 + 8 * cursor + j < 2 ^ 64 := by
        unfold scratchSize at enough
        omega
      have rhs : 8 + 8 * record.val + lane.val < 2 ^ 64 := by
        have laneBound := lane.isLt
        have recordBound := record.isLt
        unfold scratchSize at enough
        omega
      have eq := congrArg BitVec.toNat equality
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lhs, Nat.mod_eq_of_lt rhs] at eq
      have laneBound := lane.isLt
      omega

theorem measuredSuffix_finished {mem : Mem} {scratch : Region} {expected : Array Nat}
    (sized : Sized mem.read scratch) (enough : scratchSize expected.size ≤ scratch.bytes)
    (finished : MeasuredSuffix mem scratch expected 0) :
    LengthsAt mem.read scratch expected :=
  ⟨sized, enough, fun i => finished i (Nat.zero_le _)⟩

theorem wordAt_rebase {mem : Memory} {base : Val} {start field value : Nat}
    (word : WordAt mem base (start + field) value) :
    WordAt mem (base + BitVec.ofNat 64 start) field value := by
  refine ⟨word.1, fun byte => ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]
  exact word.2 byte

theorem recordAt_rebase {mem : Memory} {base : Val} {start : Nat} {record : Record}
    (layout : RecordAt mem base start record) :
    RecordAt mem (base + BitVec.ofNat 64 start) 0 record := by
  obtain ⟨kind, offset, length, span⟩ := layout
  exact ⟨wordAt_rebase (field := 0) (by simpa only [Nat.add_zero] using kind),
    wordAt_rebase offset, wordAt_rebase length, wordAt_rebase span⟩

theorem scratch_store_outside {mem : Mem} {scratch : Region} {slot value : Nat}
    (sized : Sized mem.read scratch) (space : 8 + 8 * slot + 8 ≤ scratch.bytes)
    {address : Val} (outside : ¬ scratch.Contains address) :
    (mem.writeSize .q (scratch.base + BitVec.ofNat 64 (8 + 8 * slot)) (BitVec.ofNat 64 value)).read address =
      mem.read address := by
  apply writeN_frame
  intro lane within eq
  apply outside
  rw [← eq, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply code_address sized.1
  change lane < 8 at within
  omega

theorem scratch_store_header {mem : Mem} {scratch : Region} {slot value : Nat}
    (sized : Sized mem.read scratch) (space : 8 + 8 * slot + 8 ≤ scratch.bytes) :
    Sized (mem.writeSize .q (scratch.base + BitVec.ofNat 64 (8 + 8 * slot))
      (BitVec.ofNat 64 value)).read scratch := by
  refine ⟨sized.1, sized.2.1, sized.2.2.1, sized.2.2.2.1, fun lane => ?_⟩
  rw [Mem.writeSize, writeN_frame _]
  · exact sized.2.2.2.2 lane
  · intro j inside e
    change j < 8 at inside

    have short : lane.val < 8 := lane.isLt
    have packed : 8 + 8 * slot + j < 2 ^ 64 := by
      have capacity : scratch.bytes < 2 ^ 64 := sized.2.2.2.1
      omega
    have laneBit : lane.val < 2 ^ 64 := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_right_inj] at e
    have eq := congrArg BitVec.toNat e
    simp only [Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt packed, Nat.mod_eq_of_lt laneBit] at eq
    omega

set_option maxRecDepth 10000 in
/-- Retires the actual scratch write and back edge while extending the reverse
table invariant and preserving every byte outside the scratch region. -/
theorem measure_store_suffix {code scratch : Region} {state : Cpu}
    {allowed : Access → Bool} {fuel tick : Nat} {post : Cpu → List Event → Prop}
    {expected : Array Nat} {slot : Nat}
    (index : slot < expected.size)
    (pc : state.rip = code.base + 0x345) (imageLoaded : ImageLoaded code.base state.mem)
    (codeValid : code.Valid) (imageFits : image.size ≤ code.bytes) (separation : scratch.Disjoint code)
    (sized : Sized state.mem.read scratch) (enough : scratchSize expected.size ≤ scratch.bytes)
    (suffix : MeasuredSuffix state.mem scratch expected (slot + 1))
    (live : state.ms = none) (target : canonical (code.base + 0x2a7) = true)
    (dst : state.regs.get .rdx = scratch.base + 8) (pos : state.regs.get .r9 = BitVec.ofNat 64 slot)
    (value : (state.regs.get .rdi).toNat = expected[slot])
    (storeFetch : allowed ⟨.fetch, code.base + 0x345, 4⟩ = true)
    (jumpFetch : allowed ⟨.fetch, code.base + 0x349, 5⟩ = true)
    (write : allowed ⟨.write, scratch.base + BitVec.ofNat 64 (8 + 8 * slot), 8⟩ = true)
    (continues : ∀ next : Cpu, next.rip = code.base + 0x2a7 → next.ms = none → next.regs = state.regs →
      ImageLoaded code.base next.mem → Sized next.mem.read scratch →
      MeasuredSuffix next.mem scratch expected slot →
      (∀ address, ¬ scratch.Contains address → next.mem.read address = state.mem.read address) →
      (∀ address, (∀ lane < 8, address ≠ scratch.base + BitVec.ofNat 64 (8 + 8 * slot + lane)) →
        next.mem.read address = state.mem.read address) →
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length = 2 ∧ traceReads leading = [] ∧
      traceWrites leading = (Access.mk .write (scratch.base + BitVec.ofNat 64 (8 + 8 * slot)) 8).addresses ∧
      traceShape leading = measureStoreShape code.base (scratch.base + 8) slot ∧
      runUntilReturn code.base allowed sequential (fuel + 2) 0 tick state =
        some (out, leading ++ tail) ∧ post out tail := by
  have addr : measureSlot state = scratch.base + BitVec.ofNat 64 (8 + 8 * slot) := by
    unfold measureSlot
    rw [dst, pos, BitVec.add_assoc]
    change scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 slot * BitVec.ofNat 64 8) = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm slot 8]
  have allowedWrite : allowed ⟨.write, measureSlot state, 8⟩ = true := by rwa [addr]
  have extent : 8 + 8 * slot + 8 ≤ scratch.bytes := by
    unfold scratchSize at enough
    omega
  have outsideCode (offset : Nat) (inside : offset < 8) :
      ¬ code.Contains (measureSlot state + BitVec.ofNat 64 offset) := by
    intro inCode
    apply separation _ ⟨?_, inCode⟩
    rw [addr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact code_address sized.1 (show 8 + 8 * slot + offset < scratch.bytes by omega)
  have content : state.regs.get .rdi = BitVec.ofNat 64 expected[slot] := by
    rw [← value, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have representable : expected[slot] < 2 ^ 64 := value ▸ (state.regs.get .rdi).isLt
  have countFits : scratch.bytes < 2 ^ 64 := sized.2.2.2.1
  have nextStep (next : Cpu) (nextPC : next.rip = code.base + 0x2a7)
      (nextMem : next.mem = state.mem.writeSize .q (measureSlot state) (state.regs.get .rdi))
      (nextLive : next.ms = none) (nextRegs : next.regs = state.regs)
      (nextCode : ImageLoaded code.base next.mem) :
      ∃ out tail, runUntilReturn code.base allowed sequential fuel 0 (tick + 2) next =
        some (out, tail) ∧ post out tail := by
    rw [addr, content] at nextMem
    refine continues next nextPC nextLive nextRegs nextCode ?_ ?_ ?_ ?_
    · rw [nextMem]
      exact scratch_store_header sized extent
    · rw [nextMem]
      exact measuredSuffix_store index countFits enough representable suffix
    · intro address outside
      rw [nextMem]
      exact scratch_store_outside sized extent outside
    · intro address outside
      rw [nextMem]
      apply writeN_frame
      intro lane inside hit
      apply outside lane (by exact inside)
      simpa only [BitVec.add_assoc, ← BitVec.ofNat_add] using hit.symm
  have slotAddress : scratch.base + 8 + BitVec.ofNat 64 (8 * slot) =
      scratch.base + BitVec.ofNat 64 (8 + 8 * slot) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  simpa only [addr, measureStoreShape, slotAddress] using measure_store_loop pc imageLoaded codeValid imageFits live target storeFetch jumpFetch
    allowedWrite outsideCode nextStep

end Rlp.X86_64
