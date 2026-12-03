import RlpProofs.X86_64.EncodeLeafSelect
import RlpProofs.X86_64.EncodeShortPrefix
import RlpProofs.X86_64.EncodeLongPrefix

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

set_option maxRecDepth 12000 in
theorem bytes_prefix_size {n : Nat} (fits : n < wordLimit) :
    (HeaderDigitRoute.bytes.prefix n).size = if n < 56 then 1 else 1 + byteLength n := by
  unfold HeaderDigitRoute.prefix lengthPrefix
  by_cases short : n < 56
  · rw [if_pos short, if_pos short]
    rfl
  · rw [if_neg short, if_neg short, if_pos (show n < 2^64 from fits)]
    change (⟨#[_]⟩ ++ bigEndian n : ByteArray).size = _
    rw [ByteArray.size_append]
    change 1 + (toBE (byteLength n) n).toArray.size = _
    simp

private theorem short_string_byte {n : Nat} (short : n < 56) :
    HeaderDigitRoute.bytes.prefix n =
      ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 n + ShortPrefixRoute.bytes.bias).setWidth 8)]⟩ := by
  simp only [HeaderDigitRoute.prefix, lengthPrefix, if_pos short, Except.toOption, Option.getD]
  congr 4
  simp [HeaderDigitRoute.kind, PayloadKind.offset, ShortPrefixRoute.bias, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  omega

def leafPrefixShape (base dest : Val) (length : Nat) : List Event :=
  leafSelectShape base ++
    if length < 56 then shortPrefixShape .bytes base dest
    else longBytesWidthShape base (BitVec.ofNat 64 length) ++ longPrefixShape .bytes base dest length

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2100000 in
/-- Both native byte-string prefix branches return to the native copy entry,
with their exact reference header written. -/
theorem encode_leaf_prefix
    {code : Region} {state : Cpu} {authority : Authority} {fuel tick n : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x45e) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes) (fits : n < wordLimit)
    (length : state.regs.get .r9 = BitVec.ofNat 64 n)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (writable : ∀ i < (HeaderDigitRoute.bytes.prefix n).size, authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < (HeaderDigitRoute.bytes.prefix n).size, ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (continues : ∀ next t, next.rip = code.base + 0x4a7 → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (HeaderDigitRoute.bytes.prefix n).size →
      (∀ r, r ≠ .r14 → r ≠ .rdx → r ≠ .rcx → r ≠ .rax → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (HeaderDigitRoute.bytes.prefix n) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (leafPrefixShape code.base (state.regs.get .r14) n).map
      (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 65) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let a := permits authority
  let tailShape := if n < 56 then shortPrefixShape .bytes code.base (state.regs.get .r14)
    else longBytesWidthShape code.base (BitVec.ofNat 64 n) ++ longPrefixShape .bytes code.base (state.regs.get .r14) n
  let attached := fun out events => ∃ head tail,
    head = tailShape.map (stackEvent (state.regs.get .rsp)) ∧ events = head ++ tail ∧ post out tail
  have fetch (off width : Nat) (bound : off + width ≤ Rlp.X86_64.image.size) :
      a ⟨.fetch, code.base + BitVec.ofNat 64 off, width⟩ = true := by
    apply permits_of_lanes
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact executable _ (code_address valid (by omega))
  have len : (state.regs.get .r9).toNat = n := by rw [length, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^64 from fits)]
  obtain ⟨out, first, rest, _, firstShape, run, result⟩ := encode_leaf_select
    (post := attached) (fuel := fuel+63) (tick := tick) pc live image
      (safe _ (by decide +kernel)) (fetch 0x45e 4 (by decide +kernel))
      (fetch 0x462 2 (by decide +kernel)) (by
        intro branch hit running mem regs dir
        have img : ImageLoaded code.base branch.mem := mem.symm ▸ image
        have branchLen : branch.regs.get .r9 = BitVec.ofNat 64 n := by rw [regs, length]
        have dest : branch.regs.get .r14 = state.regs.get .r14 := by rw [regs]
        rw [len] at hit
        by_cases long : 56 ≤ n
        · rw [if_pos long] at hit
          have count := byteLength_le_of_lt (show n < 256^8 from fits)
          have extent : (HeaderDigitRoute.bytes.prefix n).size = 1+byteLength n := by
            rw [bytes_prefix_size fits, if_neg (by omega)]
          let longAttached := fun out events => ∃ head tail,
            head = (longPrefixShape .bytes code.base (state.regs.get .r14) n).map (stackEvent (state.regs.get .rsp)) ∧
            events = head ++ tail ∧ post out tail
          obtain ⟨out, steps, rest, _, widthShape, run, result⟩ := encode_long_bytes_width
            (post := longAttached) (fuel := fuel+7*byteLength n+4) (tick := tick+2) hit running img
            (by rwa [regs, len]) (fetch 0x473 4 (by decide +kernel)) (fetch 0x477 4 (by decide +kernel))
            (fetch 0x47b 3 (by decide +kernel)) (by
              intro header hp hl hm width kept hd
              have ptr := (kept .r14 (by decide)).trans dest
              obtain ⟨out, steps, tail, _, stepShape, run, result⟩ :=
                encode_long_prefix .bytes (post := post) (fuel := fuel) (tick := tick+2+3)
                  hp hl (hm.symm ▸ img) valid codeFits long fits
                  ((kept .r9 (by decide)).trans branchLen) (by simpa only [regs, len] using width)
                  (safe _ (by decide +kernel)) executable
                  (by rwa [ptr, ← extent]) (by rwa [ptr, ← extent]) (by
                    intro next t pc live outPtr steady piece df img
                    rw [ptr, ← extent] at outPtr
                    rw [ptr, hm, mem] at piece
                    apply continues next t pc live outPtr _ piece (df.trans (hd.trans dir)) img
                    intro r a d c x
                    exact ((steady r a x c).trans (kept r d)).trans (by rw [regs]))
              have stack := (kept .rsp (by decide)).trans (congrArg (Regs.get · .rsp) regs)
              rw [ptr, stack] at stepShape
              exact ⟨out, steps++tail, run, steps, tail, stepShape, rfl, result⟩)
          have extra : fuel + 7*byteLength n+4+3 + (56-7*byteLength n) = fuel+63 := by omega
          obtain ⟨head, tail, headShape, rfl, result⟩ := result
          have sp : branch.regs.get .rsp = state.regs.get .rsp := congrArg (Regs.get · .rsp) regs
          rw [branchLen, sp] at widthShape
          have shape : steps++head = tailShape.map (stackEvent (state.regs.get .rsp)) := by
            dsimp only [tailShape]
            rw [if_neg (by omega : ¬n < 56), List.map_append, ← widthShape, ← headShape]
          exact ⟨out, steps ++ (head ++ tail), extra ▸ runUntilReturn_moreFuel _ _ _ run _,
            steps ++ head, tail, shape, (List.append_assoc ..).symm, result⟩
        · rw [if_neg long] at hit
          have small : n < 56 := by omega
          have extent : (HeaderDigitRoute.bytes.prefix n).size = 1 := by rw [bytes_prefix_size fits, if_pos small]
          have lane : 0 < (HeaderDigitRoute.bytes.prefix n).size := by rw [extent]; decide
          have write : a ⟨.write, branch.regs.get .r14, 1⟩ = true := by
            apply permits_of_lanes
            intro i hi
            exact dest ▸ writable i (by omega)
          have away : ¬code.Contains (branch.regs.get .r14) := by
            rw [dest]
            simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 lane
          have fs : ∀ row ∈ [(ShortPrefixRoute.bytes.entry, 7), (ShortPrefixRoute.bytes.entry+7, 3),
              (ShortPrefixRoute.bytes.entry+10, 3), (ShortPrefixRoute.bytes.entry+13, 2)],
              a ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
            intro row member
            apply fetch
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl <;> decide +kernel
          obtain ⟨out, head, tail, _, shape, run, result⟩ :=
            encode_emit_short_prefix .bytes (post := post) (fuel := fuel) (tick := tick+2)
              hit running img valid codeFits (safe _ (by decide +kernel)) fs write away (by
                intro next pc live ptr kept written df img
                have piece : PieceMemory (state.regs.get .r14) state.mem next.mem (HeaderDigitRoute.bytes.prefix n) := by
                  rw [short_string_byte small, written, mem, dest, branchLen]
                  exact PieceMemory.singleton _ _ _
                rw [dest] at ptr
                change next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 1 at ptr
                rw [← extent] at ptr
                exact continues next _ pc live ptr (fun r a _ _ x => (kept r a x).trans (by rw [regs]))
                  piece (df.trans dir) img)
          have sp : branch.regs.get .rsp = state.regs.get .rsp := congrArg (Regs.get · .rsp) regs
          rw [dest, sp] at shape
          exact ⟨out, head++tail, runUntilReturn_moreFuel _ _ _ run 59, head, tail,
            (by simpa only [tailShape, if_pos small] using shape), rfl, result⟩)
  obtain ⟨head, tail, headShape, rfl, result⟩ := result
  exact ⟨out, first++head, tail, (by rw [leafPrefixShape, List.map_append, ← firstShape, ← headShape]),
    by simpa only [List.append_assoc] using run, result⟩

end Rlp.X86_64
