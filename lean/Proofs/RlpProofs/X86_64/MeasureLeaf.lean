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
    ∃ (out : Cpu) (leading tail : List Event), leading.length ≤ 10 ∧
      runUntilReturn base allowed sequential (fuel + 10) 0 tick state = some (out, leading ++ tail) ∧
      post out tail := by
  have finish (count : Nat) (_ : count ∈ [3, 6]) (ready : Cpu)
      (readyPC : ready.rip = base + 0x2f7) (memReady : ready.mem = state.mem) (liveReady : ready.ms = none)
      (keptReady : ∀ r, r ≠ .rax → ready.regs.get r = state.regs.get r)
      (value : (ready.regs.get .rax).toNat = prefixSize (state.regs.get .r11).toNat) :
      ∃ out events, runUntilReturn base allowed sequential (fuel + 4) 0 (tick + count) ready =
        some (out, events) ∧ (∃ leading tail, leading.length = 4 ∧
          events = leading ++ tail ∧ post out tail) := by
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
    obtain ⟨out, trailing, tail, len, actual, result⟩ :=
      measure_finish_fitting .leaf (state := moved) (fuel := fuel) (tick := (tick + count) + 1)
        rfl (by exact memReady ▸ image) liveReady storePC
        (fetch (0x2fa, 3) (by simp)) (fetch (0x2fd, 2) (by simp)) (fun _ => fetch (0x2ff, 2) (by simp))
        sumFits endLeaf
    refine ⟨out, observation moveLeafHeader 3 ready :: (trailing ++ tail), ?_, ?_⟩
    · exact runUntilReturn_prepend move (.inl (by decide)) actual
    · exact ⟨observation moveLeafHeader 3 ready :: trailing, tail, by simp [len, HeaderSite.finishCost],
        rfl, result⟩
  obtain ⟨out, head, events, headCount, run, leading, tail, len, eq, result⟩ :=
    measure_header_loaded .leaf (fuel := fuel + 4) (tick := tick) pc image live lengthPC
      (fetch (0x2de, 7) (by simp)) (fetch (0x2e5, 4) (by simp)) (fetch (0x2e9, 2) (by simp))
      (fetch (0x2eb, 4) (by simp)) (fetch (0x2ef, 4) (by simp)) (fetch (0x2f3, 4) (by simp)) finish
  have enough : head.length ≤ 6 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at headCount
    omega
  have padded := runUntilReturn_moreFuel base allowed sequential run (6 - head.length)
  have paddedFuel : fuel + 4 + head.length + (6 - head.length) = fuel + 10 := by omega
  rw [paddedFuel, eq, ← List.append_assoc] at padded
  refine ⟨out, head ++ leading, tail, ?_, padded, result⟩
  rw [List.length_append, len]
  omega

end Rlp.X86_64
