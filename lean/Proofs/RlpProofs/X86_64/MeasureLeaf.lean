import RlpProofs.X86_64.MeasureByte
import RlpProofs.X86_64.MeasureLength

namespace Rlp.X86_64

open X86 Rlp.Reference

private def moveLeafHeader : Form := .move .q (.reg .rdi) (.reg .rax)

set_option maxRecDepth 10000 in
theorem measure_leaf_header_move {base : Val} {state : Cpu} {allowed : Access → Bool}
    (pc : state.rip = base + 0x2f7) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (fetch : allowed ⟨.fetch, base + 0x2f7, 3⟩ = true) :
    stepLoaded base allowed state =
      some (moveLeafHeader, observation moveLeafHeader 3 state,
        { state with regs := state.regs.set .rdi (state.regs.get .rax), rip := base + 0x2fa }) := by
  have sem : X86.step ⟨moveLeafHeader.operation, 3⟩ state =
      { state with regs := state.regs.set .rdi (state.regs.get .rax), rip := base + 0x2fa } := by
    change X86.step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ state = _
    rw [step_mov_reg_reg .q .rdi .rax live]
    simp [pc, Cpu.getReg, BitVec.add_assoc]
  have actual := stepLoaded_of_image image pc
    (show imageDecode 0x2f7 = some (moveLeafHeader, 3) by decide +kernel) live (allowed := allowed)
    (by
      change (allowed ⟨.fetch, state.rip, 3⟩ && true) = true
      simpa only [pc, Bool.and_true] using fetch)
    (by rw [sem]; exact live)
  rwa [sem] at actual

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- The ordinary leaf block adds the native short/long header to the payload
length and reaches the scratch store with the full encoded byte count. -/
theorem measure_regular_leaf {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop} {length : Nat}
    (pc : state.rip = base + 0x2de) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (payload : (state.regs.get .r11).toNat = length)
    (fits : prefixSize length + length < 2 ^ 64)
    (lengthPC : canonical (base + 0x2f7) = true) (storePC : canonical (base + 0x345) = true)
    (fetch : ∀ site ∈ [(0x2de, 7), (0x2e5, 4), (0x2e9, 2), (0x2eb, 4),
      (0x2ef, 4), (0x2f3, 4), (0x2f7, 3), (0x2fa, 3), (0x2fd, 2), (0x2ff, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (continues : ∀ (next : Cpu) (nextTick : Nat), next.rip = base + 0x345 →
      next.mem = state.mem → next.ms = none → (next.regs.get .rdi).toNat = prefixSize length + length →
      (∀ r, r ≠ .rax → r ≠ .rdi → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length ≤ 10 ∧ traceReads leading = [] ∧ traceShape leading = leafRegularShape base (state.regs.get .rsp) length ∧
      runUntilReturn base allowed sequential (fuel + 10) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  have finish (count : Nat) (_ : count ∈ [3, 6]) (ready : Cpu)
      (readyPC : ready.rip = base + 0x2f7) (memReady : ready.mem = state.mem) (liveReady : ready.ms = none)
      (keptReady : ∀ r, r ≠ .rax → ready.regs.get r = state.regs.get r)
      (value : (ready.regs.get .rax).toNat = prefixSize (state.regs.get .r11).toNat) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + 4) 0 (tick + count) ready =
        some (out, events) ∧ (∃ leading tail, leading.length = 4 ∧
          events = leading ++ tail ∧ post out tail ∧ traceReads leading = [] ∧
          traceShape leading = [traceMark base 0x2f7 3, traceMark base 0x2fa 3, traceMark base 0x2fd 2, traceMark base 0x2ff 2]) := by
    let moved : Cpu := { ready with regs := ready.regs.set .rdi (ready.regs.get .rax), rip := base + 0x2fa }
    have move := measure_leaf_header_move readyPC (by rwa [memReady]) liveReady (fetch (0x2f7, 3) (by simp))
    have left : (moved.regs.get .rdi).toNat = prefixSize length := by
      change ((ready.regs.set .rdi (ready.regs.get .rax)).get .rdi).toNat = _
      rw [Regs.get_set_same, value, payload]
    have right : (moved.regs.get .r11).toNat = length := by
      change ((ready.regs.set .rdi (ready.regs.get .rax)).get .r11).toNat = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), keptReady .r11 (by decide), payload]
    have sumFits : (moved.regs.get .rdi).toNat +
        (moved.regs.get HeaderSite.leaf.addSource).toNat < 2 ^ 64 := by
      rwa [HeaderSite.addSource, left, right]
    have endLeaf (next : Cpu) (nextPC : next.rip = base + 0x345) (sameMem : next.mem = moved.mem)
        (running : next.ms = none) (size : (next.regs.get .rdi).toNat =
          (moved.regs.get .rdi).toNat + (moved.regs.get HeaderSite.leaf.addSource).toNat)
        (unchanged : ∀ r, r ≠ .rdi → next.regs.get r = moved.regs.get r) :
        ∃ out tail, runUntilReturn base allowed sequential fuel 0
          (((tick + count) + 1) + HeaderSite.leaf.finishCost) next = some (out, tail) ∧ post out tail := by
      rw [HeaderSite.addSource, left, right] at size
      refine continues next _ nextPC (sameMem.trans memReady) running size ?_
      intro r a d
      rw [unchanged r d]
      change (ready.regs.set .rdi (ready.regs.get .rax)).get r = _
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm d), keptReady r a]
    obtain ⟨out, trailing, tail, len, reads, shape, actual, result⟩ :=
      measure_finish_fitting .leaf (state := moved) (fuel := fuel) (tick := (tick + count) + 1)
        rfl (by exact memReady ▸ image) liveReady storePC
        (fetch (0x2fa, 3) (by simp)) (fetch (0x2fd, 2) (by simp)) (fun _ => fetch (0x2ff, 2) (by simp))
        sumFits endLeaf
    refine ⟨out, observation moveLeafHeader 3 ready :: (trailing ++ tail), ?_, ?_⟩
    · exact runUntilReturn_prepend move (.inl (by decide)) actual
    · refine ⟨observation moveLeafHeader 3 ready :: trailing, tail, by simp [len, HeaderSite.finishCost],
        rfl, result, reads, ?_⟩
      change (observation moveLeafHeader 3 ready).normalized :: traceShape trailing = _
      rw [shape]
      simp [Event.normalized, traceMark, observation, moveLeafHeader, readyPC, HeaderSite.addOffset] <;> rfl
  obtain ⟨out, head, events, headCount, headReads, headShape, run, leading, tail, len, eq, result, suffixReads, suffixShape⟩ :=
    measure_header_loaded .leaf (fuel := fuel + 4) (tick := tick) pc image live lengthPC
      (fetch (0x2de, 7) (by simp)) (fetch (0x2e5, 4) (by simp)) (fetch (0x2e9, 2) (by simp))
      (fetch (0x2eb, 4) (by simp)) (fetch (0x2ef, 4) (by simp)) (fetch (0x2f3, 4) (by simp)) finish
  have enough : head.length ≤ 6 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at headCount
    omega
  have padded := runUntilReturn_moreFuel base allowed sequential run (6 - head.length)
  have paddedFuel : fuel + 4 + head.length + (6 - head.length) = fuel + 10 := by omega
  rw [paddedFuel, eq, ← List.append_assoc] at padded
  refine ⟨out, head ++ leading, tail, ?_, by rw [traceReads_append, headReads, suffixReads]; rfl, ?_, padded, result⟩
  · rw [List.length_append, len]
    omega
  · rw [traceShape_append, headShape, suffixShape]
    have fitting : ¬ wordLimit ≤ prefixSize length + length := Nat.not_le_of_lt fits
    simp only [HeaderSite.start, HeaderSite.lengthRegister, payload, leafRegularShape, if_neg fitting, List.append_assoc]
    rfl

set_option maxRecDepth 12000 in
/-- The header and payload additions for an oversized leaf reach the common
overflow return and leave scratch memory untouched. -/
theorem measure_regular_leaf_overflow {base : Val} {state : Cpu} {allowed : Access → Bool}
    {tick length : Nat}
    (pc : state.rip = base + 0x2de) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (payload : (state.regs.get .r11).toNat = length)
    (overflow : 2 ^ 64 ≤ prefixSize length + length)
    (lengthPC : canonical (base + 0x2f7) = true) (overflowPC : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true)
    (fetch : ∀ site ∈ [(0x2de, 7), (0x2e5, 4), (0x2e9, 2), (0x2eb, 4),
      (0x2ef, 4), (0x2f3, 4), (0x2f7, 3), (0x2fa, 3), (0x2fd, 2), (0x357, 5), (0x35c, 1)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential 11 0 tick state = some (out, trace) ∧
      out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
      out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
      out.ms = none ∧ trace.length ≤ 11 ∧
      traceReads trace = (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
      traceShape trace = leafRegularShape base (state.regs.get .rsp) length := by
  let ends (out : Cpu) (events : List Event) :=
    out.regs.get .rax = 7 ∧ out.rip = state.mem.readSize .q (state.regs.get .rsp) ∧
    out.regs.get .rsp = state.regs.get .rsp + 8 ∧ out.mem = state.mem ∧
    out.ms = none ∧ events.length = 5 ∧
      traceReads events = (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
    traceShape events = [traceMark base 0x2f7 3, traceMark base 0x2fa 3, traceMark base 0x2fd 2] ++
      measureExitShape base (state.regs.get .rsp) 0x357 5
  have finish (count : Nat) (_ : count ∈ [3, 6]) (ready : Cpu)
      (readyPC : ready.rip = base + 0x2f7) (memReady : ready.mem = state.mem) (liveReady : ready.ms = none)
      (kept : ∀ r, r ≠ .rax → ready.regs.get r = state.regs.get r)
      (value : (ready.regs.get .rax).toNat = prefixSize (state.regs.get .r11).toNat) :
      ∃ out events, runUntilReturn base allowed sequential 5 0 (tick + count) ready =
        some (out, events) ∧ ends out events := by
    let moved : Cpu := { ready with regs := ready.regs.set .rdi (ready.regs.get .rax), rip := base + 0x2fa }
    have move := measure_leaf_header_move readyPC (by rwa [memReady]) liveReady (fetch (0x2f7, 3) (by simp))
    have left : (moved.regs.get .rdi).toNat = prefixSize length := by
      change ((ready.regs.set .rdi (ready.regs.get .rax)).get .rdi).toNat = _
      rw [Regs.get_set_same, value, payload]
    have right : (moved.regs.get .r11).toNat = length := by
      change ((ready.regs.set .rdi (ready.regs.get .rax)).get .r11).toNat = _
      rw [Regs.get_set_ne _ _ _ _ (by decide), kept .r11 (by decide), payload]
    have over : 2 ^ 64 ≤ (moved.regs.get .rdi).toNat +
        (moved.regs.get HeaderSite.leaf.addSource).toNat := by
      rwa [HeaderSite.addSource, left, right]
    have stack : moved.regs.get .rsp = state.regs.get .rsp :=
      (Regs.get_set_ne ready.regs .rdi .rsp _ (by decide)).trans (kept .rsp (by decide))
    have memory : moved.mem = state.mem := memReady
    obtain ⟨out, tail, actual, status, rip, sp, mem, running, len, reads, finishShape⟩ :=
      measure_finish_overflow .leaf (state := moved) (tick + count + 1) rfl
        (by rwa [memory]) liveReady overflowPC (by rwa [memory, stack])
        (fetch (0x2fa, 3) (by simp)) (fetch (0x2fd, 2) (by simp))
        (fetch (0x357, 5) (by simp)) (fetch (0x35c, 1) (by simp)) (by rwa [stack]) over
    refine ⟨out, observation moveLeafHeader 3 ready :: tail,
      runUntilReturn_prepend move (.inl (by decide)) actual, status, ?_, ?_,
      mem.trans memory, running, by simp [len], ?_, ?_⟩
    · simpa only [memory, stack] using rip
    · simpa only [stack] using sp
    · change traceReads tail = _
      simpa only [stack] using reads
    · change (observation moveLeafHeader 3 ready).normalized :: traceShape tail = _
      rw [finishShape, stack]
      simp [Event.normalized, traceMark, observation, moveLeafHeader, readyPC, HeaderSite.addOffset] <;> rfl
  obtain ⟨out, head, tail, count, headReads, headShape, run, status, rip, sp, same, running, len, tailReads, tailShape⟩ :=
    measure_header_loaded .leaf (fuel := 5) (tick := tick) (post := ends) pc image live lengthPC
      (fetch (0x2de, 7) (by simp)) (fetch (0x2e5, 4) (by simp)) (fetch (0x2e9, 2) (by simp))
      (fetch (0x2eb, 4) (by simp)) (fetch (0x2ef, 4) (by simp)) (fetch (0x2f3, 4) (by simp)) finish
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at count
  have enough : head.length ≤ 6 := by omega
  have padded := runUntilReturn_moreFuel base allowed sequential run (6 - head.length)
  rw [show 5 + head.length + (6 - head.length) = 11 by omega] at padded
  refine ⟨out, head ++ tail, padded, status, rip, sp, same, running, by simp [len]; omega, by rw [traceReads_append, headReads, List.nil_append, tailReads], ?_⟩
  rw [traceShape_append, headShape, tailShape]
  have oversized : wordLimit ≤ prefixSize length + length := overflow
  simp only [HeaderSite.start, HeaderSite.lengthRegister, payload, leafRegularShape, if_pos oversized, List.append_assoc]

def leafProbeReads (record data : Val) (length offset : Nat) : List Val :=
  if length = 1 then (Access.mk .read (record + 8) 8).addresses ++
    (Access.mk .read (data + BitVec.ofNat 64 offset) 1).addresses else []

def leafReadAddresses (record data : Val) (length offset : Nat) : List Val :=
  (Access.mk .read (record + 16) 8).addresses ++ leafProbeReads record data length offset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
/-- Computes any fitting byte-string record length, including the
single-byte probe, through the actual scratch-store boundary. -/
theorem measure_leaf_record {base : Val} {state : Cpu} {allowed : Access → Bool}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (data : ByteArray) (offset length : Nat)
    (pc : state.rip = base + 0x2c3) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (recordLen : Rlp.Layout.WordAt state.mem.read (state.regs.get .r10) 16 length)
    (recordOff : Rlp.Layout.WordAt state.mem.read (state.regs.get .r10) 8 offset)
    (sample : length = 1 → state.mem.read (state.regs.get .rsi + BitVec.ofNat 64 offset) =
      data[offset]!.toBitVec)
    (fits : leafLength data offset length < 2 ^ 64)
    (headerPC : canonical (base + 0x2de) = true)
    (lengthPC : canonical (base + 0x2f7) = true) (storePC : canonical (base + 0x345) = true)
    (lengthRead : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (offsetRead : allowed ⟨.read, state.regs.get .r10 + 8, 8⟩ = true)
    (byteRead : length = 1 → allowed ⟨.read, state.regs.get .rsi + BitVec.ofNat 64 offset, 1⟩ = true)
    (fetch : ∀ site ∈ [(0x2c3, 4), (0x2c7, 4), (0x2cb, 2), (0x2cd, 4), (0x2d1, 4), (0x2d5, 2),
      (0x2d7, 5), (0x2dc, 2), (0x2de, 7), (0x2e5, 4), (0x2e9, 2), (0x2eb, 4),
      (0x2ef, 4), (0x2f3, 4), (0x2f7, 3), (0x2fa, 3), (0x2fd, 2), (0x2ff, 2)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true)
    (continues : ∀ (next : Cpu) (nextTick : Nat), next.rip = base + 0x345 → next.mem = state.mem →
      next.ms = none → (next.regs.get .rdi).toNat = leafLength data offset length →
      (∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .r11 → next.regs.get r = state.regs.get r) →
      ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next = some (out, tail) ∧ post out tail) :
    ∃ (out : Cpu) (leading tail : List Event), leading.length ≤ 16 ∧
      traceReads leading = leafReadAddresses (state.regs.get .r10) (state.regs.get .rsi) length offset ∧
      traceShape leading = measureLeafShape base (state.regs.get .r10) (state.regs.get .rsi)
        (state.regs.get .rsp) length offset (decide (data[offset]! < 0x80)) ∧
      runUntilReturn base allowed sequential (fuel + 16) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  let ordinaryShape := leafRegularShape base (state.regs.get .rsp) length
  let singletonShape := if data[offset]! < 0x80 then [traceMark base 0x2d7 5, traceMark base 0x2dc 2]
    else ordinaryShape
  let probeShape := if length = 1 then
    leafProbeShape base (state.regs.get .r10) (state.regs.get .rsi + BitVec.ofNat 64 offset) ++ singletonShape
    else ordinaryShape
  let ProvenSuffix := fun (max : Nat) (reads : List Val) (shape : List Event) (out : Cpu) (events : List Event) =>
    ∃ leading tail, leading.length ≤ max ∧ events = leading ++ tail ∧ post out tail ∧ traceReads leading = reads ∧ traceShape leading = shape
  have regular (ready : Cpu) (readyTick : Nat) (readyPC : ready.rip = base + 0x2de)
      (mem : ready.mem = state.mem) (running : ready.ms = none)
      (size : (ready.regs.get .r11).toNat = length)
      (kept : ∀ r, r ≠ .rax → r ≠ .rdi → r ≠ .r11 → ready.regs.get r = state.regs.get r)
      (value : leafLength data offset length = prefixSize length + length) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + 10) 0 readyTick ready = some (out, events) ∧
        ProvenSuffix 10 [] ordinaryShape out events := by
    rw [value] at fits
    have final (next : Cpu) (nextTick : Nat) (nextPC : next.rip = base + 0x345)
        (sameMem : next.mem = ready.mem) (isLive : next.ms = none)
        (len : (next.regs.get .rdi).toNat = prefixSize length + length)
        (sameRegs : ∀ r, r ≠ .rax → r ≠ .rdi → next.regs.get r = ready.regs.get r) :
        ∃ out tail, runUntilReturn base allowed sequential fuel 0 nextTick next =
          some (out, tail) ∧ post out tail :=
      continues next nextTick nextPC (sameMem.trans mem) isLive (len.trans value.symm)
        (fun r ha hd hl => (sameRegs r ha hd).trans (kept r ha hd hl))
    obtain ⟨out, leading, tail, n, reads, observed, actual, result⟩ :=
      measure_regular_leaf (fuel := fuel) (tick := readyTick) readyPC (by rwa [mem]) running size fits
        lengthPC storePC (fun pair member => fetch pair (List.mem_append_right
          [(0x2c3, 4), (0x2c7, 4), (0x2cb, 2), (0x2cd, 4), (0x2d1, 4), (0x2d5, 2), (0x2d7, 5), (0x2dc, 2)] member))
        final
    exact ⟨out, leading ++ tail, actual, leading, tail, n, rfl, result, reads, by simpa only [kept .rsp (by decide) (by decide) (by decide)] using observed⟩
  have afterLength (lengthSet : Cpu)
      (afterReadPC : lengthSet.rip = if length = 1 then base + 0x2cd else base + 0x2de)
      (afterMem : lengthSet.mem = state.mem) (afterLive : lengthSet.ms = none)
      (afterRegs : lengthSet.regs = state.regs.set .r11 (BitVec.ofNat 64 length)) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + 13) 0 (tick + 3) lengthSet =
        some (out, events) ∧ ProvenSuffix 13 (leafProbeReads (state.regs.get .r10) (state.regs.get .rsi) length offset) probeShape out events := by
    have lenValue : (lengthSet.regs.get .r11).toNat = length := by
      rw [afterRegs, Regs.get_set_same, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt recordLen.1
    have kept0 (r : GPR) (noR11 : r ≠ .r11) : lengthSet.regs.get r = state.regs.get r := by
      rw [afterRegs, Regs.get_set_ne _ _ _ _ (Ne.symm noR11)]
    by_cases singleton : length = 1
    · have readyPC : lengthSet.rip = base + 0x2cd := by simpa only [if_pos singleton] using afterReadPC
      have offsetWord : Rlp.Layout.WordAt lengthSet.mem.read (lengthSet.regs.get .r10) 8 offset := by
        rw [afterMem, kept0 .r10 (by decide)]
        exact recordOff
      have allowOffset : allowed ⟨.read, lengthSet.regs.get .r10 + 8, 8⟩ = true := by
        rwa [kept0 .r10 (by decide)]
      have stepOffset := measure_leaf_offset readyPC (by rwa [afterMem]) afterLive
        (fetch (0x2cd, 4) (by simp)) allowOffset offsetWord
      let probed : Cpu := { lengthSet with
        regs := lengthSet.regs.set .rax (BitVec.ofNat 64 offset)
        rip := base + 0x2d1 }
      have probedAddr : measureSingleByteAddress probed = state.regs.get .rsi + BitVec.ofNat 64 offset := by
        unfold measureSingleByteAddress
        change (lengthSet.regs.set .rax (BitVec.ofNat 64 offset)).get .rsi +
          (lengthSet.regs.set .rax (BitVec.ofNat 64 offset)).get .rax = _
        rw [Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, kept0 .rsi (by decide)]
      have allowByte : allowed ⟨.read, measureSingleByteAddress probed, 1⟩ = true := by
        rw [probedAddr]
        exact byteRead singleton
      have realByte : probed.mem.read (measureSingleByteAddress probed) = data[offset]!.toBitVec := by
        rw [probedAddr]
        change lengthSet.mem.read _ = _
        rw [afterMem]
        exact sample singleton
      have byteCondition :
          (probed.mem.read (measureSingleByteAddress probed)).toNat < 128 ↔ data[offset]! < 0x80 := by
        rw [realByte]
        rfl
      have tested (next : Cpu) (afterTest : next.rip =
          (if (probed.mem.read (measureSingleByteAddress probed)).toNat < 128 then base + 0x2d7 else base + 0x2de))
          (testMem : next.mem = probed.mem) (testLive : next.ms = none) (sameRegs : next.regs = probed.regs) :
          ∃ out events, runUntilReturn base allowed sequential (fuel + 10) 0 (((tick + 3) + 1) + 2) next =
            some (out, events) ∧ ProvenSuffix 10 [] singletonShape out events := by
        have originalMem : next.mem = state.mem := testMem.trans afterMem
        have same (r : GPR) (a : r ≠ .rax) (l : r ≠ .r11) :
            next.regs.get r = state.regs.get r := by
          rw [sameRegs]
          change (lengthSet.regs.set .rax (BitVec.ofNat 64 offset)).get r = _
          rw [Regs.get_set_ne _ _ _ _ (Ne.symm a), kept0 r l]
        by_cases small : data[offset]! < 0x80
        · have isShort : (probed.mem.read (measureSingleByteAddress probed)).toNat < 128 :=
            byteCondition.mpr small
          have shortPC : next.rip = base + 0x2d7 := by simpa only [if_pos isShort] using afterTest
          have size : leafLength data offset length = 1 := by simp [leafLength, singleton, small]
          have finish (stored : Cpu) (stPC : stored.rip = base + 0x345) (stMem : stored.mem = next.mem)
              (stLive : stored.ms = none) (stReg : stored.regs = next.regs.set .rdi 1) :
              ∃ out tail, runUntilReturn base allowed sequential fuel 0 ((((tick + 3) + 1) + 2) + 2) stored =
                some (out, tail) ∧ post out tail := by
            have enc : (stored.regs.get .rdi).toNat = leafLength data offset length := by
              rw [stReg, Regs.get_set_same, size]
              rfl
            refine continues stored _ stPC (stMem.trans originalMem) stLive enc ?_
            intro r a d l
            rw [stReg, Regs.get_set_ne _ _ _ _ (Ne.symm d), same r a l]
          obtain ⟨out, leading, tail, count, reads, singleShape, actual, result⟩ :=
            measure_leaf_singleton (fuel := fuel) (tick := ((tick + 3) + 1) + 2)
              shortPC (by rwa [originalMem]) testLive storePC
              (fetch (0x2d7, 5) (by simp)) (fetch (0x2dc, 2) (by simp)) finish
          have moreFuel := runUntilReturn_moreFuel base allowed sequential actual 8
          exact ⟨out, leading ++ tail, moreFuel, leading, tail, by rw [count]; decide, rfl, result, reads, by simpa [singletonShape, small] using singleShape⟩
        · have notShort : ¬ (probed.mem.read (measureSingleByteAddress probed)).toNat < 128 :=
            fun lower => small (byteCondition.mp lower)
          have longPC : next.rip = base + 0x2de := by simpa only [if_neg notShort] using afterTest
          have nextLength : (next.regs.get .r11).toNat = length := by
            rw [sameRegs]
            change ((lengthSet.regs.set .rax (BitVec.ofNat 64 offset)).get .r11).toNat = _
            rwa [Regs.get_set_ne _ _ _ _ (by decide)]
          have size : leafLength data offset length = prefixSize length + length := by
            simp [leafLength, singleton, small]
          simpa only [singletonShape, if_neg small] using
            regular next _ longPC originalMem testLive nextLength (fun r a _ l => same r a l) size
      obtain ⟨out, leading, events, n, sampleReads, sampleShape, actual, proof⟩ :=
        measure_single_byte_class (state := probed) (fuel := fuel + 10) (tick := (tick + 3) + 1) rfl
          (by exact afterMem ▸ image) afterLive headerPC
          (fetch (0x2d1, 4) (by simp)) (fetch (0x2d5, 2) (by simp)) allowByte tested
      have run := runUntilReturn_prepend stepOffset (.inl (by decide)) actual
      obtain ⟨rest, tail, len, eq, result, reads, restShape⟩ := proof
      refine ⟨out, _, run, observation leafOffsetForm 4 lengthSet :: (leading ++ rest), tail, ?_, ?_, result, ?_, ?_⟩
      · simp only [List.length_cons, List.length_append, n]
        omega
      · simp only [eq, List.cons_append, List.append_assoc]
      · rw [← List.singleton_append, traceReads_append, leafOffset_reads, traceReads_append, sampleReads,
          reads, probedAddr, kept0 .r10 (by decide), leafProbeReads, if_pos singleton, List.append_nil]
      · rw [← List.singleton_append, traceShape_append, leafOffset_shape readyPC, traceShape_append,
          sampleShape, restShape, probedAddr, kept0 .r10 (by decide)]
        simp only [probeShape, if_pos singleton]
        rfl
    · have longPC : lengthSet.rip = base + 0x2de := by simpa only [if_neg singleton] using afterReadPC
      have value : leafLength data offset length = prefixSize length + length := by
        simp [leafLength, singleton]
      obtain ⟨out, events, actual, proof⟩ :=
        regular lengthSet (tick + 3) longPC afterMem afterLive lenValue (fun r _ _ l => kept0 r l) value
      have moreFuel := runUntilReturn_moreFuel base allowed sequential actual 3
      obtain ⟨leading, tail, bound, eq, result, reads, restShape⟩ := proof
      exact ⟨out, events, moreFuel, leading, tail, by omega, eq, result, by simpa only [leafProbeReads, if_neg singleton] using reads, by simpa only [probeShape, if_neg singleton] using restShape⟩
  obtain ⟨out, leading, events, len, lenReads, lengthShape, actual, rest, tail, bound, eq, result, probeReads, probeObserved⟩ :=
    measure_leaf_length (fuel := fuel + 13) (tick := tick) pc image live headerPC
      (fetch (0x2c3, 4) (by simp)) (fetch (0x2c7, 4) (by simp)) (fetch (0x2cb, 2) (by simp))
      lengthRead recordLen afterLength
  rw [eq, ← List.append_assoc] at actual
  refine ⟨out, leading ++ rest, tail, ?_, ?_, ?_, actual, result⟩
  · rw [List.length_append, len]
    omega
  · rw [traceReads_append, lenReads, probeReads]
    rfl
  · rw [traceShape_append, lengthShape, probeObserved, measureLeafShape]
    simp [probeShape, singletonShape, ordinaryShape, decide_eq_true_eq]

end Rlp.X86_64
