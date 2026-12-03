import RlpProofs.X86_64.EncodeShortPrefix
import RlpProofs.X86_64.EncodePieceMemory

namespace Rlp.X86_64

open X86 Crypto.Baseline
open EthLib.Serialization.Rlp

theorem short_list_byte {total : Nat} (nonempty : 0 < total) (small : total ≤ 56) :
    (lengthPrefix .list (total-1)).toOption.getD ByteArray.empty =
    ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 total + ShortPrefixRoute.list.bias).setWidth 8)]⟩ := by
  simp only [lengthPrefix, if_pos (by omega : total-1 < 56), Except.toOption, Option.getD]
  congr 4
  simp [PayloadKind.offset, ShortPrefixRoute.bias, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show total < 2^64 by omega)]
  omega

/-- In the short case the measured total includes exactly one byte of header. -/
theorem encode_list_short
    {code : Region} {state : Cpu} {authority : Authority} {fuel tick total : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x4e6) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes) (nonempty : 0 < total) (small : total ≤ 56)
    (length : state.regs.get .r9 = BitVec.ofNat 64 total)
    (safe : canonical (code.base + 0x54b) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (writable : authority.writable (state.regs.get .r14))
    (outside : ¬ code.Contains (state.regs.get .r14))
    (continues : ∀ next, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + 1 →
      (∀ r, r ≠ .r14 → r ≠ .rax → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem
        ((lengthPrefix .list (total-1)).toOption.getD ByteArray.empty) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 (tick+4) next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head.length = 4 ∧
      head = (shortPrefixShape .list code.base (state.regs.get .r14)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base (permits authority) sequential (fuel+4) 0 tick state = some (out, head ++ tail) ∧
      post out tail := by
  have fetch : ∀ row ∈ [(ShortPrefixRoute.list.entry, 7), (ShortPrefixRoute.list.entry+7, 3),
      (ShortPrefixRoute.list.entry+10, 3), (ShortPrefixRoute.list.entry+13, 2)],
      permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply permits_of_lanes
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply executable
    apply code_address valid
    have full : row.1 + row.2 ≤ Rlp.X86_64.image.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
    omega
  have write : permits authority ⟨.write, state.regs.get .r14, 1⟩ = true := by
    apply permits_of_lanes
    intro i inside
    have zero : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using writable
  obtain ⟨out, head, tail, len, shape, run, result⟩ :=
    encode_emit_short_prefix .list (fuel := fuel) (tick := tick) (post := post) pc live image valid codeFits safe
      fetch write outside (by
        intro next pc live nextDest kept mem df image
        apply continues next pc live nextDest kept _ df image
        rw [short_list_byte nonempty small]
        rw [length] at mem
        rw [mem]
        apply PieceMemory.singleton)
  exact ⟨out, head, tail, len, shape, run, result⟩

end Rlp.X86_64
