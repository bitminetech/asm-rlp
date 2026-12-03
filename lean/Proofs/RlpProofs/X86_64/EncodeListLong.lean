import RlpProofs.X86_64.EncodeListInfer
import RlpProofs.X86_64.EncodeLongPrefix

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference
open EthLib.Base.ByteOrder

def listLongShape (base dest : Val) (total payload : Nat) : List Event :=
  listWidthStartShape base ++ inferListShape base total 1 ++ longPrefixShape .list base dest payload

/-- The width search and prefix writer together emit the long list header.
The caller supplies the arithmetic recovery theorem for its measured total. -/
theorem encode_list_long
    {code : Region} {state : Cpu} {authority : Authority} {fuel tick total length : Nat}
    {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + 0x4f5) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid)
    (codeFits : Rlp.X86_64.image.size ≤ code.bytes)
    (large : 56 < total) (totalFits : total < wordLimit)
    (long : 56 ≤ length) (fits : length < wordLimit)
    (width : inferLengthWidth total 1 = byteLength length)
    (payload : total - 1 - inferLengthWidth total 1 = length)
    (size : state.regs.get .r9 = BitVec.ofNat 64 total)
    (safeLead : canonical (code.base + 0x522) = true)
    (safeSearch : canonical (code.base + 0x4fa) = true)
    (safeDigits : canonical (code.base + BitVec.ofNat 64 HeaderDigitRoute.list.start) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (writable : ∀ i < 1 + byteLength length, authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < 1 + byteLength length, ¬code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (continues : ∀ next t, next.rip = code.base + 0x54b → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (1 + byteLength length) →
      (∀ r, r ≠ .r14 → r ≠ .rdx → r ≠ .r8 → r ≠ .rcx → r ≠ .rax →
        next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (HeaderDigitRoute.list.prefix length) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next =
        some (out, tail) ∧ post out tail) :
    ∃ out head tail, head = (listLongShape code.base (state.regs.get .r14) total length).map
      (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base (permits authority) sequential (fuel + 7 * byteLength length + 101) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  let a := permits authority
  let endFuel := fuel + 7 * byteLength length + 4
  let mark := stackEvent (state.regs.get .rsp)
  let finalShape := longPrefixShape .list code.base (state.regs.get .r14) length
  let attached := fun (shape : List Event) out events => ∃ head tail,
    head = shape.map mark ∧ events = head ++ tail ∧ post out tail
  have f (off n : Nat) (bound : off + n ≤ Rlp.X86_64.image.size) :
      a ⟨.fetch, code.base + BitVec.ofNat 64 off, n⟩ = true := by
    apply permits_of_lanes
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact executable _ (code_address valid (by omega))
  have fetch : ∀ row ∈ [(0x4fa, 3), (0x4fd, 4), (0x501, 3), (0x504, 4), (0x508, 2),
      (0x50a, 8), (0x512, 3), (0x515, 3), (0x518, 3), (0x51b, 2), (0x51d, 3), (0x520, 2)],
      a ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨out, first, rest, _, widthShape, run, result⟩ :=
    encode_list_width_start (post := attached (inferListShape code.base total 1 ++ finalShape)) (fuel := endFuel + 96) (tick := tick)
      pc live image (f 0x4f5 5 (by decide +kernel)) (by
        intro search pc live sameMem one preserved flags
        have loaded : ImageLoaded code.base search.mem := sameMem.symm ▸ image
        obtain ⟨out, middle, rest, inferShape, run, result⟩ :=
          encode_list_infer (post := attached finalShape) (fuel := endFuel) (tick := tick+1) 1
            pc live loaded ((preserved .r9 (by decide)).trans size) one
            large totalFits (by decide) (by decide) safeLead safeSearch fetch (by
              intro header t pc live mem w n kept df
              have pointer : header.regs.get .r14 = state.regs.get .r14 :=
                (kept .r14 (by decide) (by decide) (by decide) (by decide)).trans (preserved .r14 (by decide))
              have loaded : ImageLoaded code.base header.mem := (mem.trans sameMem).symm ▸ image
              obtain ⟨out, head, tail, _, tailShape, run, result⟩ :=
                encode_long_prefix .list (post := post) (fuel := fuel) (tick := t)
                  pc live loaded valid codeFits long fits (by simpa only [payload] using n)
                  (by simpa only [width] using w) safeDigits executable
                  (by rwa [pointer]) (by rwa [pointer]) (by
                    intro next t pc live dest rest written eq loaded
                    rw [pointer] at dest written
                    rw [mem, sameMem] at written
                    apply continues next t pc live dest _ written (eq.trans (df.trans (congrArg Flags.df flags))) loaded
                    intro r noPtr noWidth noLength noShift noAcc
                    exact ((rest r noPtr noAcc noShift).trans (kept r noWidth noLength noShift noAcc)).trans
                      (preserved r noWidth))
              have stack := (kept .rsp (by decide) (by decide) (by decide) (by decide)).trans
                (preserved .rsp (by decide))
              rw [pointer, stack] at tailShape
              exact ⟨out, head ++ tail, run, head, tail, tailShape, rfl, result⟩)
        obtain ⟨head, tail, tailShape, rfl, result⟩ := result
        rw [preserved .rsp (by decide)] at inferShape
        exact ⟨out, middle ++ (head ++ tail), run, middle ++ head, tail,
          by rw [List.map_append, ← tailShape, inferShape], (List.append_assoc ..).symm, result⟩)
  obtain ⟨head, tail, shape, rfl, result⟩ := result
  refine ⟨out, first ++ head, tail, ?_, ?_, result⟩
  · rw [listLongShape, List.map_append, List.map_append, ← widthShape, shape, List.map_append]
    simp only [List.append_assoc, mark, finalShape]
  · have fuelEq : endFuel + 96 + 1 = fuel + 7 * byteLength length + 101 := by dsimp [endFuel]
    rwa [← fuelEq, List.append_assoc]

end Rlp.X86_64
