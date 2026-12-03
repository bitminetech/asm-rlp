import RlpProofs.X86_64.MeasureLeaf
import RlpProofs.X86_64.MeasureSumOverflow

namespace Rlp.X86_64

open X86 Rlp.Reference

set_option maxRecDepth 12000 in
/-- An oversized byte-string record follows the native ordinary-length path.
The singleton probe is unreachable because either singleton encoding fits. -/
theorem measure_leaf_record_overflow {base : Val} {state : Cpu} {allowed : Access → Bool}
    {tick : Nat} (data : ByteArray) (offset length : Nat)
    (pc : state.rip = base + 0x2c3) (image : ImageLoaded base state.mem) (live : state.ms = none)
    (recordLen : Rlp.Layout.WordAt state.mem.read (state.regs.get .r10) 16 length)
    (overflow : wordLimit ≤ leafLength data offset length)
    (headerPC : canonical (base + 0x2de) = true) (lengthPC : canonical (base + 0x2f7) = true)
    (overflowPC : canonical (base + 0x357) = true)
    (returnTarget : canonical (state.mem.readSize .q (state.regs.get .rsp)) = true)
    (linkGrant : allowed ⟨.read, state.regs.get .rsp, 8⟩ = true)
    (lengthRead : allowed ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (fetch : ∀ site ∈ [(0x2c3, 4), (0x2c7, 4), (0x2cb, 2),
      (0x2de, 7), (0x2e5, 4), (0x2e9, 2), (0x2eb, 4), (0x2ef, 4), (0x2f3, 4),
      (0x2f7, 3), (0x2fa, 3), (0x2fd, 2), (0x357, 5), (0x35c, 1)],
      allowed ⟨.fetch, base + BitVec.ofNat 64 site.1, site.2⟩ = true) :
    ∃ out trace, runUntilReturn base allowed sequential 14 0 tick state = some (out, trace) ∧
      WordOverflowReturn state out trace 14 ∧
      traceReads trace = (Access.mk .read (state.regs.get .r10 + 16) 8).addresses ++
        (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
      traceShape trace = measureLeafShape base (state.regs.get .r10) (state.regs.get .rsi)
        (state.regs.get .rsp) length offset (decide (data[offset]! < 0x80)) := by
  have nonsingleton : length ≠ 1 := by
    intro one
    rw [one, leafLength] at overflow
    split at overflow
    · exact (by decide : ¬ wordLimit ≤ 1) overflow
    · exact (by decide : ¬ wordLimit ≤ prefixSize 1 + 1) overflow
  have arithmetic : 2 ^ 64 ≤ prefixSize length + length := by
    simpa only [leafLength, nonsingleton, false_and, if_false] using overflow
  have afterLength (next : Cpu)
      (nextPC : next.rip = if length = 1 then base + 0x2cd else base + 0x2de)
      (mem : next.mem = state.mem) (live : next.ms = none)
      (regs : next.regs = state.regs.set .r11 (BitVec.ofNat 64 length)) :
      ∃ out trace, runUntilReturn base allowed sequential 11 0 (tick + 3) next = some (out, trace) ∧
        WordOverflowReturn state out trace 11 ∧
        traceReads trace = (Access.mk .read (state.regs.get .rsp) 8).addresses ∧
        traceShape trace = leafRegularShape base (state.regs.get .rsp) length := by
    have payload : (next.regs.get .r11).toNat = length := by
      rw [regs, Regs.get_set_same, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt recordLen.1
    have stack : next.regs.get .rsp = state.regs.get .rsp := by
      rw [regs, Regs.get_set_ne _ _ _ _ (by decide)]
    obtain ⟨out, trace, run, status, rip, sp, same, live, bound, linkReads, shape⟩ :=
      measure_regular_leaf_overflow (by simpa only [if_neg nonsingleton] using nextPC)
        (by rwa [mem]) live payload arithmetic lengthPC overflowPC (by rwa [mem, stack])
        (by rwa [stack]) (fun site member => fetch site (by simp_all))
    exact ⟨out, trace, run, ⟨status, by simpa only [mem, stack] using rip,
      by simpa only [stack] using sp, same.trans mem, live, bound⟩,
      by simpa only [stack] using linkReads, by simpa only [stack] using shape⟩
  obtain ⟨out, head, tail, count, lenReads, lengthShape, run, ⟨status, rip, sp, mem, live, length⟩, linkReads, shape⟩ :=
    measure_leaf_length pc image live headerPC (fetch (0x2c3, 4) (by simp))
      (fetch (0x2c7, 4) (by simp)) (fetch (0x2cb, 2) (by simp)) lengthRead recordLen afterLength
  exact ⟨out, head ++ tail, run, ⟨status, rip, sp, mem, live,
    by rw [List.length_append, count]; omega⟩, by rw [traceReads_append, lenReads, linkReads],
    by rw [traceShape_append, lengthShape, shape, measureLeafShape, if_neg nonsingleton]⟩

end Rlp.X86_64
