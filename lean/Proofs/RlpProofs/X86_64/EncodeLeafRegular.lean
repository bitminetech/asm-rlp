import RlpProofs.X86_64.EncodeLeafPrefix
import RlpProofs.X86_64.EncodeLeafSource

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

def encodeLeafRegularShape (base src dest : Val) (length : Nat) : List Event :=
  leafPrefixShape base dest length ++ copyRunShape base src
    (dest + BitVec.ofNat 64 (HeaderDigitRoute.bytes.prefix length).size) length

set_option maxRecDepth 12000 in
/-- Follow the linked string prefix with the linked native copy loop. -/
theorem encode_leaf_regular
    {code : Region} {authority : Authority} {state : Cpu} {payload : ByteArray}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x45e) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (length : state.regs.get .r9 = BitVec.ofNat 64 payload.size)
    (source : BytesAt state.mem.read (state.regs.get .rsi) 0 payload)
    (fits : (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size < wordLimit)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (readable : ∀ i < payload.size, authority.readable (state.regs.get .rsi + BitVec.ofNat 64 i))
    (writable : ∀ i < (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size,
      authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size,
      ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (disjoint : ∀ i < payload.size, ∀ j < (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size,
      state.regs.get .rsi + BitVec.ofNat 64 i ≠ state.regs.get .r14 + BitVec.ofNat 64 j)
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64
        (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size →
      (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (HeaderDigitRoute.bytes.prefix payload.size ++ payload) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (encodeLeafRegularShape code.base (state.regs.get .rsi) (state.regs.get .r14)
      payload.size).map (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 8 * payload.size + 69) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  have extent : (HeaderDigitRoute.bytes.prefix payload.size ++ payload).size = (HeaderDigitRoute.bytes.prefix payload.size).size + payload.size := ByteArray.size_append
  rw [extent] at fits
  have fitPayload : payload.size < wordLimit := by omega
  let copyShape := copyRunShape code.base (state.regs.get .rsi)
    (state.regs.get .r14 + BitVec.ofNat 64 (HeaderDigitRoute.bytes.prefix payload.size).size) payload.size
  let attached := fun out events => ∃ head tail,
    head = copyShape.map (stackEvent (state.regs.get .rsp)) ∧ events = head ++ tail ∧ post out tail
  obtain ⟨out, preludeEvents, rest, prefixShape, run, result⟩ :=
    encode_leaf_prefix (post := attached) (fuel := fuel+8*payload.size+4) (tick := tick)
      pc live image valid codeFits fitPayload length safe executable
      (fun i h => writable i (by omega)) (fun i h => outside i (by omega)) (by
        intro copy t cp cl dest kept header dir img
        have src := kept .rsi (by decide) (by decide) (by decide) (by decide)
        have inputRead : BytesAt copy.mem.read (copy.regs.get .rsi) 0 payload := by
          rw [src]
          exact BytesAt.preserve source header (fun i hi j hj => disjoint i hi j (by omega))
        have lane (i : Nat) : copy.regs.get .r14 + BitVec.ofNat 64 i =
            state.regs.get .r14 + BitVec.ofNat 64 ((HeaderDigitRoute.bytes.prefix payload.size).size+i) := by
          rw [dest, BitVec.add_assoc, ← BitVec.ofNat_add]
        have layout : CopyLayout code authority (copy.regs.get .rsi) (copy.regs.get .r14) payload.size := by
          refine ⟨valid, codeFits, fitPayload, ?_, ?_, ?_, ?_, executable,
            safe _ (by decide +kernel), safe _ (by decide +kernel), safe _ (by decide +kernel)⟩
          · intro i hi j hj
            rw [src, lane]
            exact disjoint i hi ((HeaderDigitRoute.bytes.prefix payload.size).size+j) (by omega)
          · rwa [src]
          · intro i hi
            rw [lane]
            exact writable _ (by omega)
          · intro i hi
            rw [lane]
            exact outside _ (by omega)
        obtain ⟨out, head, tail, _, shape, run, result⟩ :=
          encode_payload_piece (post := post) (fuel := fuel) (tick := t)
            layout cp cl img ((kept .r9 (by decide) (by decide) (by decide) (by decide)).trans length)
            dest header inputRead (by omega) (by
              intro next t pc live ptr regs data df image
              apply continues next t pc live ptr _ data (df.trans dir) image
              intro r reg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at reg
              rcases reg with rfl | rfl | rfl | rfl | rfl | rfl <;>
                exact (regs _ (by decide) (by decide) (by decide) (by decide)).trans
                  (kept _ (by decide) (by decide) (by decide) (by decide)))
        rw [src, dest, kept .rsp (by decide) (by decide) (by decide) (by decide)] at shape
        exact ⟨out, head++tail, run, head, tail, shape, rfl, result⟩)
  obtain ⟨head, tail, shape, rfl, result⟩ := result
  exact ⟨out, preludeEvents++head, tail, by rw [encodeLeafRegularShape, List.map_append, ← prefixShape, ← shape],
    by simpa only [List.append_assoc] using run, result⟩

end Rlp.X86_64
