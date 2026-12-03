import RlpProofs.X86_64.EncodePieceMemory
import RlpProofs.X86_64.EncodeCopyRun

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

/-- Append the actual native payload copy to an already emitted string
prelude. The resulting local frame covers exactly the whole string record. -/
theorem encode_payload_piece
    {code : Region} {authority : Authority} {start : Val}
    {before state : Cpu} {prelude payload : ByteArray}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (layout : CopyLayout code authority (state.regs.get .rsi) (state.regs.get .r14) payload.size)
    (pc : state.rip = code.base + 0x4a7) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem)
    (length : state.regs.get .r9 = BitVec.ofNat 64 payload.size)
    (ptr : state.regs.get .r14 = start + BitVec.ofNat 64 prelude.size)
    (head : PieceMemory start before.mem state.mem prelude)
    (source : BytesAt state.mem.read (state.regs.get .rsi) 0 payload)
    (fits : prelude.size + payload.size < wordLimit)
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = start + BitVec.ofNat 64 (prelude ++ payload).size →
      (∀ r, r ≠ .rsi → r ≠ .r14 → r ≠ .r9 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      PieceMemory start before.mem next.mem (prelude ++ payload) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length ≤ 8 * payload.size + 4 ∧
      head = (copyRunShape code.base (state.regs.get .rsi) (state.regs.get .r14) payload.size).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 8 * payload.size + 4) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  have init : CopyCursor code (state.regs.get .rsi) (state.regs.get .r14) state state 0 payload.size := by
    refine ⟨?_, ?_, length, CopyPrefix.start _ _ _, (fun _ _ _ _ _ => rfl), rfl, live, image⟩
    · exact (BitVec.add_zero _).symm
    · exact (BitVec.add_zero _).symm
  obtain ⟨out, head, tail, length, shape, run, result⟩ := encode_copy_run layout init (Nat.zero_add _) pc (by
    intro next t pc done
    have suffix := done.stores.full_piece source
    rw [ptr] at suffix
    apply continues next t pc done.live _ done.registers (head.append suffix fits) done.direction done.image
    rw [done.destNext, ptr, BitVec.add_assoc, ← BitVec.ofNat_add, ByteArray.size_append])
  exact ⟨out, head, tail, length, shape, run, result⟩

end Rlp.X86_64
