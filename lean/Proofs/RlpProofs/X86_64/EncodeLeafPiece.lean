import RlpProofs.X86_64.EncodeLeafBody
import RlpProofs.X86_64.EncodeLeafInput

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp

def encodeLeafPieceShape (base row source dest : Val) (record : Record) (data : ByteArray) : List Event :=
  leafInputShape base row ++
    leafBodyShape base (source + BitVec.ofNat 64 record.offset) dest record.length
      (isSingleLowByte (data.extract record.offset (record.offset+record.length)))

set_option maxRecDepth 12000 in
/-- The linked leaf path reads the stored fields and writes the reference
wire contribution for that record. -/
theorem encode_leaf_piece
    {code : Region} {authority : Authority} {state : Cpu} {records : Array Record} {data : ByteArray}
    {fuel tick index : Nat} {post : Cpu → List Event → Prop}
    (kind : (recordAt records index).kind = .bytes)
    (bounds : (recordAt records index).offset + (recordAt records index).length ≤ data.size)
    (pc : state.rip = code.base + 0x438) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (length : WordAt state.mem.read (state.regs.get .r10) 16 (recordAt records index).length)
    (offset : WordAt state.mem.read (state.regs.get .r10) 8 (recordAt records index).offset)
    (source : BytesAt state.mem.read (state.regs.get .rbx) 0 data)
    (fits : (wirePiece records data index).size < wordLimit)
    (lenRead : permits authority ⟨.read, state.regs.get .r10 + 16, 8⟩ = true)
    (offRead : permits authority ⟨.read, state.regs.get .r10 + 8, 8⟩ = true)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (readable : ∀ i < data.size, authority.readable (state.regs.get .rbx + BitVec.ofNat 64 i))
    (writable : ∀ i < (wirePiece records data index).size, authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < (wirePiece records data index).size, ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (disjoint : ∀ i < data.size, ∀ j < (wirePiece records data index).size,
      state.regs.get .rbx + BitVec.ofNat 64 i ≠ state.regs.get .r14 + BitVec.ofNat 64 j)
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (wirePiece records data index).size →
      (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (wirePiece records data index) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (encodeLeafPieceShape code.base (state.regs.get .r10)
        (state.regs.get .rbx) (state.regs.get .r14) (recordAt records index) data).map
      (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential
      (fuel + 8*(recordAt records index).length + 80) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let r := recordAt records index
  let payload := data.extract r.offset (r.offset+r.length)
  change r.offset + r.length ≤ data.size at bounds
  have lengthEq : payload.size = r.length := leaf_slice_size bounds
  have wire : wirePiece records data index = (encodeBytes payload).toOption.getD ByteArray.empty := by
    simp only [wirePiece, kind, payload, r]
  have size : payload.size < wordLimit := by rw [lengthEq]; exact length.1
  let a := permits authority
  let bodyShape := leafBodyShape code.base (state.regs.get .rbx + BitVec.ofNat 64 r.offset)
    (state.regs.get .r14) r.length (isSingleLowByte payload)
  let attached := fun out events => ∃ head tail, head = bodyShape.map (stackEvent (state.regs.get .rsp)) ∧
    events = head ++ tail ∧ post out tail
  have fetch : ∀ row ∈ [(0x438, 4), (0x43c, 4), (0x440, 3), (0x443, 4), (0x447, 2)],
      a ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply permits_of_lanes
    intro i lane
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply executable
    apply code_address valid
    have full : row.1 + row.2 ≤ Rlp.X86_64.image.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    omega
  obtain ⟨out, first, rest, _, inputShape, run, result⟩ := encode_leaf_input
    (fuel := fuel+8*r.length+75) (tick := tick) (post := attached) pc live image
    length offset (safe _ (by decide +kernel)) fetch lenRead offRead (by
      intro body reach live mem len src kept df
      have ptr := kept .r14 (by decide) (by decide)
      have byteAddr (i : Nat) : body.regs.get .rsi + BitVec.ofNat 64 i =
          state.regs.get .rbx + BitVec.ofNat 64 (r.offset + i) := by
        rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
      obtain ⟨out, head, tail, shape, run, result⟩ :=
        encode_leaf_body (payload := payload) (fuel := fuel) (tick := tick+5) (post := post)
          (by rwa [lengthEq]) live (mem.symm ▸ image) valid codeFits (by rwa [lengthEq])
          (by rw [src, mem]; exact leaf_slice_at bounds source) size (wire ▸ fits) safe executable
          (by intro i hi; rw [byteAddr]; exact readable _ (by rw [lengthEq] at hi; omega))
          (by rwa [ptr, ← wire]) (by rwa [ptr, ← wire])
          (by intro i hi j hj; rw [byteAddr, ptr]; exact disjoint _ (by rw [lengthEq] at hi; omega)
                j (by rwa [wire]))
          (by
            intro next t pc live dest preserved written dir image
            rw [ptr, ← wire] at dest
            rw [ptr, mem, ← wire] at written
            apply continues next t pc live dest _ written (dir.trans df) image
            intro r member
            simp only [List.mem_cons, List.not_mem_nil, or_false] at member
            rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
              exact (preserved _ (by simp)).trans (kept _ (by decide) (by decide)))
      rw [lengthEq] at run
      rw [src, ptr, lengthEq, kept .rsp (by decide) (by decide)] at shape
      exact ⟨out, head++tail, run, head, tail, shape, rfl, result⟩)
  obtain ⟨head, tail, shape, rfl, result⟩ := result
  exact ⟨out, first++head, tail, by rw [encodeLeafPieceShape, List.map_append, ← inputShape, shape],
    by simpa only [List.append_assoc] using run, result⟩

end Rlp.X86_64
