import RlpProofs.X86_64.EncodeListShape
import RlpProofs.X86_64.EncodeListSelect
import RlpProofs.X86_64.EncodeListShort
import RlpProofs.X86_64.EncodeListLong

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

def listPieceShape (base slot dest : Val) (total : Nat) : List Event :=
  listSelectShape base slot ++
    if total ≤ 56 then shortPrefixShape .list base dest
    else listLongShape base dest total (total-1-inferLengthWidth total 1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- With one measured scratch word, the linked list path emits exactly its
reference stream contribution and keeps the live table and loop registers. -/
theorem encode_list_piece
    {code : Region} {state : Cpu} {authority : Authority} {fuel tick index : Nat}
    {records : Array Record} {data : ByteArray} {post : Cpu → List Event → Prop}
    (inside : index < records.size) (kind : (recordAt records index).kind = .list)
    (pc : state.rip = code.base + 0x4db) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (counter : state.regs.get .r15 = BitVec.ofNat 64 index)
    (word : WordAt state.mem.read (state.regs.get .rbp) (8 * index) (subtreeLength records data index))
    (read : permits authority ⟨.read, state.regs.get .rbp + BitVec.ofNat 64 (8 * index), 8⟩ = true)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (writable : ∀ i < (wirePiece records data index).size, authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < (wirePiece records data index).size, ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (wirePiece records data index).size →
      (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (wirePiece records data index) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (listPieceShape code.base
        (state.regs.get .rbp + BitVec.ofNat 64 (8*index)) (state.regs.get .r14) (subtreeLength records data index)).map
      (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 160) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let total := subtreeLength records data index
  let payload := if total ≤ 56 then total - 1 else total - 1 - inferLengthWidth total 1
  have fits : total < wordLimit := word.1
  obtain ⟨positive, payloadFits, shortIff, widthEq, pieceEq⟩ := list_header_operands inside kind fits
  let mark := stackEvent (state.regs.get .rsp)
  let onlyShape := if total ≤ 56 then shortPrefixShape .list code.base (state.regs.get .r14)
    else listLongShape code.base (state.regs.get .r14) total (total-1-inferLengthWidth total 1)
  let attached := fun out events => ∃ head tail,
    head = onlyShape.map mark ∧ events = head ++ tail ∧ post out tail
  have f (off n : Nat) (bound : off + n ≤ Rlp.X86_64.image.size) :
      permits authority ⟨.fetch, code.base + BitVec.ofNat 64 off, n⟩ = true := by
    apply permits_of_lanes
    intro i validLane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact executable _ (code_address valid (by omega))
  obtain ⟨out, prelude, rest, _, selectShape, run, result⟩ :=
    encode_list_select (fuel := fuel+157) (tick := tick) (post := attached) pc live image counter word
      (safe 0x4f5 (by decide +kernel)) (f 0x4db 5 (by decide +kernel))
      (f 0x4e0 4 (by decide +kernel)) (f 0x4e4 2 (by decide +kernel)) read (by
        intro branch pc live mem size stable df
        have image : ImageLoaded code.base branch.mem := mem.symm ▸ image
        have ptr := stable .r14 (by decide)
        by_cases high : 56 < total
        · rw [if_pos high] at pc
          have payloadEq : payload = total - 1 - inferLengthWidth total 1 := if_neg (by omega)
          have long : 56 ≤ payload := Nat.le_of_not_gt (fun h => (Nat.not_le_of_gt high) (shortIff.mpr h))
          have atMost : byteLength payload ≤ 8 := byteLength_le_of_lt (show payload < 256^8 from payloadFits)
          have piece : wirePiece records data index = HeaderDigitRoute.list.prefix payload := pieceEq
          have pieceSize : (wirePiece records data index).size = 1 + byteLength payload := by
            rw [piece]
            unfold HeaderDigitRoute.prefix lengthPrefix
            rw [if_neg (Nat.not_lt.mpr long), if_pos (show payload < 2^64 from payloadFits)]
            change (⟨#[_]⟩ ++ bigEndian payload : ByteArray).size = _
            rw [ByteArray.size_append]
            change 1 + (toBE (byteLength payload) payload).toArray.size = _
            simp
          obtain ⟨out, head, tail, shape, run, result⟩ :=
            encode_list_long (fuel := fuel) (tick := tick+3) (post := post) pc live image valid codeFits
              high fits long payloadFits (widthEq high) payloadEq.symm size
              (safe 0x522 (by decide +kernel)) (safe 0x4fa (by decide +kernel))
              (safe _ (by decide +kernel)) executable
              (by intro i hi; rw [ptr]; exact writable i (pieceSize.symm ▸ hi))
              (by intro i hi; rw [ptr]; exact outside i (pieceSize.symm ▸ hi)) (by
                intro next t pc live dest kept written direction image
                rw [ptr, ← pieceSize] at dest
                rw [ptr, mem, ← piece] at written
                apply continues next t pc live dest _ written (direction.trans df) image
                intro r member
                simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact (kept _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans
                    (stable _ (by decide)))
          have le : 7 * byteLength payload + 101 ≤ 157 := by omega
          have eq : fuel + 7 * byteLength payload + 101 + (157 - (7 * byteLength payload + 101)) =
              fuel + 157 := by omega
          rw [ptr, stable .rsp (by decide), payloadEq] at shape
          exact ⟨out, head ++ tail, eq ▸ runUntilReturn_moreFuel _ _ _ run _, head, tail,
            by simpa only [onlyShape, if_neg (Nat.not_le_of_gt high)] using shape, rfl, result⟩
        · rw [if_neg high] at pc
          have low : total ≤ 56 := by omega
          have piece : wirePiece records data index = (lengthPrefix .list (total-1)).toOption.getD ByteArray.empty := by
            exact pieceEq.trans (congrArg (fun n => (lengthPrefix .list n).toOption.getD ByteArray.empty)
              (if_pos low))
          have pieceSize : (wirePiece records data index).size = 1 := by
            rw [piece, short_list_byte positive low]
            rfl
          obtain ⟨out, head, tail, _, shape, run, result⟩ :=
            encode_list_short (fuel := fuel) (tick := tick+3) (post := post) pc live image valid codeFits
              positive low size (safe 0x54b (by decide +kernel)) executable
              (by rw [ptr]; have := writable 0 (by rw [pieceSize]; decide)
                  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using this)
              (by rw [ptr]; have := outside 0 (by rw [pieceSize]; decide)
                  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using this) (by
                intro next pc live dest kept written direction image
                rw [ptr] at dest
                change next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 1 at dest
                rw [← pieceSize] at dest
                rw [ptr, mem, ← piece] at written
                apply continues next _ pc live dest _ written (direction.trans df) image
                intro r member
                simp only [List.mem_cons, List.not_mem_nil, or_false] at member
                rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  exact (kept _ (by decide) (by decide)).trans (stable _ (by decide)))
          rw [ptr, stable .rsp (by decide)] at shape
          exact ⟨out, head ++ tail, runUntilReturn_moreFuel _ _ _ run 153, head, tail,
            by simpa only [onlyShape, if_pos low] using shape, rfl, result⟩)
  obtain ⟨head, tail, shape, rfl, result⟩ := result
  exact ⟨out, prelude ++ head, tail, by rw [listPieceShape, List.map_append, ← selectShape, shape],
    by simpa only [List.append_assoc] using run, result⟩

end Rlp.X86_64
