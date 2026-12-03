import RlpProofs.X86_64.EncodeLeafRegular
import RlpProofs.X86_64.EncodeSingleton

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout
open EthLib.Serialization.Rlp

private theorem regularWire {payload : ByteArray} (fits : payload.size < wordLimit)
    (ordinary : isSingleLowByte payload = false) :
    (encodeBytes payload).toOption.getD ByteArray.empty =
      HeaderDigitRoute.bytes.prefix payload.size ++ payload := by
  unfold encodeBytes HeaderDigitRoute.prefix lengthPrefix
  simp only [HeaderDigitRoute.kind]
  rw [if_neg (by rw [ordinary]; decide : ¬ isSingleLowByte payload = true)]
  split <;> simp [if_pos (show payload.size < 2^64 from fits), Except.toOption, Except.bind, Except.pure,
    Bind.bind, Pure.pure]

def leafBodyShape (base src dest : Val) (length : Nat) (low : Bool) : List Event :=
  if length = 1 then singletonShape base src dest low ++
    (if low then [] else encodeLeafRegularShape base src dest length)
  else encodeLeafRegularShape base src dest length

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1900000 in
/-- Execute the native one-byte optimization or ordinary prefix/copy path.
Registers and memory are related to the exact pinned byte-string encoder. -/
theorem encode_leaf_body
    {code : Region} {authority : Authority} {state : Cpu} {payload : ByteArray}
    {fuel tick : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = (if payload.size = 1 then code.base + 0x449 else code.base + 0x45e))
    (live : state.ms = none) (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (length : state.regs.get .r9 = BitVec.ofNat 64 payload.size)
    (source : BytesAt state.mem.read (state.regs.get .rsi) 0 payload)
    (srcFits : payload.size < wordLimit)
    (fits : ((encodeBytes payload).toOption.getD ByteArray.empty).size < wordLimit)
    (safe : ∀ off < Rlp.X86_64.image.size, canonical (code.base + BitVec.ofNat 64 off) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (readable : ∀ i < payload.size, authority.readable (state.regs.get .rsi + BitVec.ofNat 64 i))
    (writable : ∀ i < ((encodeBytes payload).toOption.getD ByteArray.empty).size,
      authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < ((encodeBytes payload).toOption.getD ByteArray.empty).size,
      ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (disjoint : ∀ i < payload.size, ∀ j < ((encodeBytes payload).toOption.getD ByteArray.empty).size,
      state.regs.get .rsi + BitVec.ofNat 64 i ≠ state.regs.get .r14 + BitVec.ofNat 64 j)
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64
        ((encodeBytes payload).toOption.getD ByteArray.empty).size →
      (∀ r, r ∈ [.rbx, .rbp, .rsp, .r12, .r13, .r15] → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem ((encodeBytes payload).toOption.getD ByteArray.empty) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (leafBodyShape code.base (state.regs.get .rsi) (state.regs.get .r14) payload.size
      (isSingleLowByte payload)).map (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base (permits authority) sequential (fuel + 8 * payload.size + 75) 0 tick state =
      some (out, head ++ tail) ∧ post out tail := by
  let a := permits authority
  let regular := encodeLeafRegularShape code.base (state.regs.get .rsi) (state.regs.get .r14) payload.size
  let attached := fun out events => ∃ head tail,
    head = (if isSingleLowByte payload then [] else regular).map (stackEvent (state.regs.get .rsp)) ∧
    events = head ++ tail ∧ post out tail
  have ordinaryBlock : ∀ branch t, branch.rip = code.base + 0x45e →
      branch.ms = none → ImageLoaded code.base branch.mem → branch.mem = state.mem →
      branch.regs.get .r14 = state.regs.get .r14 →
      (∀ r, r ≠ .r14 → r ≠ .rax → branch.regs.get r = state.regs.get r) →
      branch.flags.df = state.flags.df → isSingleLowByte payload = false →
      ∃ out head tail, head = regular.map (stackEvent (state.regs.get .rsp)) ∧
        runUntilReturn code.base (permits authority) sequential (fuel + 8*payload.size + 69) 0 t branch = some (out, head ++ tail) ∧ post out tail := by
    intro branch t reach running img mem dst regs dir ordinary
    have eq := regularWire srcFits ordinary
    have src := regs .rsi (by decide) (by decide)
    obtain ⟨out, head, tail, shape, run, result⟩ := encode_leaf_regular
      (post := post) (fuel := fuel) (tick := t) (payload := payload) reach running img valid codeFits
      ((regs .r9 (by decide) (by decide)).trans length)
      (by rwa [mem, src]) (eq ▸ fits) safe executable (by rwa [src])
      (by rwa [dst, ← eq]) (by rwa [dst, ← eq]) (by rwa [src, dst, ← eq]) (by
        intro next t pc live ptr kept piece df img
        rw [dst, ← eq] at ptr
        rw [mem, dst, ← eq] at piece
        apply continues next t pc live ptr _ piece (df.trans dir) img
        intro r reg
        simp only [List.mem_cons, List.not_mem_nil, or_false] at reg
        rcases reg with rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact (kept _ (by simp)).trans (regs _ (by decide) (by decide)))
    rw [src, dst, regs .rsp (by decide) (by decide)] at shape
    exact ⟨out, head, tail, shape, run, result⟩
  by_cases single : payload.size = 1
  · rw [if_pos single] at pc
    have f : ∀ row ∈ [(0x449, 3), (0x44c, 5), (0x451, 2), (0x453, 3), (0x456, 3), (0x459, 5)],
        a ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
      intro row member
      apply permits_of_lanes
      intro j lane
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply executable
      apply code_address valid
      have bound : row.1 + row.2 ≤ Rlp.X86_64.image.size := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      omega
    have firstByte : 0 < ((encodeBytes payload).toOption.getD ByteArray.empty).size := by
      by_cases low : (state.mem.read (state.regs.get .rsi)).toNat < 128
      · simp [encodeBytes, isSingleLowByte_native single source, low, Except.toOption, Option.getD, single]
      · rw [regularWire srcFits (by simp [isSingleLowByte_native single source, low]), ByteArray.size_append]
        omega
    have read : a ⟨.read, state.regs.get .rsi, 1⟩ = true := by
      exact permits_of_lanes _ _ _ _ (fun i h => readable i (by omega))
    have write : a ⟨.write, state.regs.get .r14, 1⟩ = true := by
      exact permits_of_lanes _ _ _ _ (fun i h => writable i (by omega))
    have away : ¬code.Contains (state.regs.get .r14) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 firstByte
    obtain ⟨out, first, rest, _, sampled, run, result⟩ := encode_singleton
      (post := attached) (fuel := fuel+8*payload.size+69) (tick := tick)
      pc live image valid codeFits (safe _ (by decide +kernel)) (safe _ (by decide +kernel)) f read write away (by
        intro branch steps _ reach live image ptr regs mem df
        by_cases low : (state.mem.read (state.regs.get .rsi)).toNat < 128
        · rw [if_pos low] at reach ptr mem
          have eq : (encodeBytes payload).toOption.getD ByteArray.empty =
              ⟨#[UInt8.ofBitVec (state.mem.read (state.regs.get .rsi))]⟩ := by
            simp only [encodeBytes, isSingleLowByte_native single source, decide_eq_true low, if_true,
              Except.toOption, Option.getD]
            exact leaf_single_at single source
          have size : ((encodeBytes payload).toOption.getD ByteArray.empty).size = 1 := by rw [eq]; rfl
          have body : PieceMemory (state.regs.get .r14) state.mem branch.mem
              ((encodeBytes payload).toOption.getD ByteArray.empty) := by
            rw [eq, mem]
            exact PieceMemory.singleton _ _ _
          obtain ⟨out, tail, run, result⟩ := continues branch (tick+steps) reach live
            (by rw [size]; exact ptr) (by
              intro r reg
              simp only [List.mem_cons, List.not_mem_nil, or_false] at reg
              rcases reg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact regs _ (by decide) (by decide))
            body df image
          exact ⟨out, tail, runUntilReturn_moreFuel _ _ _ run (8*payload.size+69), [], tail,
            by rw [isSingleLowByte_native single source, decide_eq_true low]; rfl, rfl, result⟩
        · rw [if_neg low] at reach ptr mem
          have ordinary : isSingleLowByte payload = false := by simp [isSingleLowByte_native single source, low]
          obtain ⟨out, head, tail, shape, run, result⟩ :=
            ordinaryBlock branch (tick+steps) reach live image mem ptr regs df ordinary
          exact ⟨out, head++tail, run, head, tail, by simpa only [ordinary, Bool.false_eq_true, if_false] using shape,
            rfl, result⟩)
    obtain ⟨head, tail, shape, rfl, result⟩ := result
    exact ⟨out, first++head, tail, by rw [leafBodyShape, if_pos single, List.map_append, sampled, shape,
      isSingleLowByte_native single source], by simpa only [List.append_assoc] using run, result⟩
  · rw [if_neg single] at pc
    obtain ⟨out, head, tail, shape, run, result⟩ := ordinaryBlock state tick pc live image rfl rfl
      (fun _ _ _ => rfl) rfl (by simp [isSingleLowByte, single])
    exact ⟨out, head, tail, by simpa only [leafBodyShape, if_neg single] using shape,
      runUntilReturn_moreFuel _ _ _ run 6, result⟩

end Rlp.X86_64
