import RlpProofs.X86_64.EncodeLongLead
import RlpProofs.X86_64.EncodePieceMemory

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

def HeaderDigitRoute.kind : HeaderDigitRoute → PayloadKind
  | .bytes => .bytes
  | .list => .list

def HeaderDigitRoute.prefix (route : HeaderDigitRoute) (length : Nat) : ByteArray :=
  (lengthPrefix route.kind length).toOption.getD ByteArray.empty

def longPrefixShape (route : HeaderDigitRoute) (base dest : Val) (length : Nat) : List Event :=
  longLeadShape route base dest ++ headerDigitsShape route base (dest+1)
    (BitVec.ofNat 64 length) (byteLength length)

private theorem long_prefix_eq (route : HeaderDigitRoute) {length : Nat}
    (long : 56 ≤ length) (fits : length < wordLimit) :
    route.prefix length = ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 (byteLength length) + route.bias).setWidth 8)]⟩ ++
      ⟨(toBE (byteLength length) length).toArray⟩ := by
  have width : byteLength length ≤ 8 := byteLength_le_of_lt (show length < 256^8 from fits)
  simp only [HeaderDigitRoute.prefix, lengthPrefix, if_neg (Nat.not_lt.mpr long),
    if_pos (show length < 2^64 from fits), Except.toOption, Option.getD]
  congr 2
  congr 2
  cases route <;>
    apply UInt8.toNat_inj.mp <;>
    simp [HeaderDigitRoute.kind, HeaderDigitRoute.bias, PayloadKind.offset, bigEndian,
      ByteArray.size, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show byteLength length < 2^64 by omega), Nat.add_comm] <;> omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2100000 in
/-- A full native long RLP prefix, written from the live payload and width
registers, equals the pinned reference prefix byte for byte. -/
theorem encode_long_prefix
    (route : HeaderDigitRoute) {code : Region} {authority : Authority}
    {state : Cpu} {fuel tick length : Nat} {post : Cpu → List Event → Prop}
    (pc : state.rip = code.base + BitVec.ofNat 64 route.lead) (live : state.ms = none)
    (image : ImageLoaded code.base state.mem) (valid : code.Valid) (fitsCode : Rlp.X86_64.image.size ≤ code.bytes)
    (long : 56 ≤ length) (fits : length < wordLimit)
    (payload : state.regs.get route.source = BitVec.ofNat 64 length)
    (width : state.regs.get .rdx = BitVec.ofNat 64 (byteLength length))
    (safe : canonical (code.base + BitVec.ofNat 64 route.start) = true)
    (executable : ∀ a, code.Contains a → authority.executable a)
    (writable : ∀ i < 1 + byteLength length,
      authority.writable (state.regs.get .r14 + BitVec.ofNat 64 i))
    (outside : ∀ i < 1 + byteLength length,
      ¬ code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i))
    (continues : ∀ next t, next.rip = code.base + BitVec.ofNat 64 (route.start + 21) → next.ms = none →
      next.regs.get .r14 = state.regs.get .r14 + BitVec.ofNat 64 (1 + byteLength length) →
      (∀ r, r ≠ .r14 → r ≠ .rax → r ≠ .rcx → next.regs.get r = state.regs.get r) →
      PieceMemory (state.regs.get .r14) state.mem next.mem (route.prefix length) →
      next.flags.df = state.flags.df → ImageLoaded code.base next.mem →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 t next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 4 + 7 * byteLength length ∧
      head = (longPrefixShape route code.base (state.regs.get .r14) length).map
        (stackEvent (state.regs.get .rsp)) ∧
      runUntilReturn code.base (permits authority) sequential (fuel + 7 * byteLength length + 4) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  let count := byteLength length
  have many : 0 < count := byteLength_pos (by omega)
  have small : count ≤ 8 := byteLength_le_of_lt (show length < 256^8 from fits)
  let nested := fun out suffix => ∃ digits tail, digits.length = 7 * count ∧
    digits = (headerDigitsShape route code.base (state.regs.get .r14+1) (BitVec.ofNat 64 length) count).map
      (stackEvent (state.regs.get .rsp)) ∧ suffix = digits ++ tail ∧ post out tail
  have fetch : ∀ row ∈ [(route.lead, 6), (route.lead + 6, 3), (route.lead + 9, 3), (route.lead + 12, 8)],
      permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply permits_of_lanes
    intro lane inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply executable
    apply code_address valid
    have full : row.1 + row.2 ≤ Rlp.X86_64.image.size := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> cases route <;> decide +kernel
    omega
  have write : permits authority ⟨.write, state.regs.get .r14, 1⟩ = true := by
    apply permits_of_lanes
    intro lane one
    exact writable lane (by omega)
  have away : ¬ code.Contains (state.regs.get .r14) := by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using outside 0 (by omega)
  obtain ⟨out, core, other, coreLen, coreShape, whole, result⟩ :=
    encode_long_lead route (post := nested) (fuel := fuel + 7 * count) (tick := tick)
      pc live image valid fitsCode width fetch write away (by
        intro after reach live advanced rcx kept mem df loaded
        let dest := state.regs.get .r14 + 1
        have layout : HeaderDigitsLayout route code authority dest count := by
          refine ⟨valid, fitsCode, small, safe, executable, ?_, ?_⟩
          · intro n inside
            have eq : dest + BitVec.ofNat 64 n =
                state.regs.get .r14 + BitVec.ofNat 64 (1 + n) := by
              rw [show dest = state.regs.get .r14 + BitVec.ofNat 64 1 from rfl,
                BitVec.add_assoc, BitVec.ofNat_add]
            rw [eq]
            exact writable _ (by omega)
          · intro n inside
            have eq : dest + BitVec.ofNat 64 n =
                state.regs.get .r14 + BitVec.ofNat 64 (1 + n) := by
              rw [show dest = state.regs.get .r14 + BitVec.ofNat 64 1 from rfl,
                BitVec.add_assoc, BitVec.ofNat_add]
            rw [eq]
            exact outside _ (by omega)
        let tailCount := count - 1
        have total : tailCount + 1 = count := by omega
        have start : HeaderDigitsCursor route code dest after after count length 0 (tailCount + 1) := by
          refine ⟨HeaderWritten.initial _ _ _ _, ?_, ?_, ?_, (fun _ _ _ _ => rfl), rfl, live, loaded⟩
          · rw [advanced]
            exact (BitVec.add_zero dest).symm
          · exact (kept route.source (by cases route <;> decide) (by cases route <;> decide)
              (by cases route <;> decide)).trans payload
          · rw [total]
            exact rcx
        obtain ⟨out, digits, tail, n, shape, actual, final⟩ :=
          encode_long_digits_run route (post := post) (fuel := fuel) (tick := tick + 4) layout fits start
            (by omega) reach (by
              intro next t pc data
              have one := PieceMemory.singleton state.mem (state.regs.get .r14)
                ((BitVec.ofNat 64 count + route.bias).setWidth 8)
              have first : PieceMemory (state.regs.get .r14) state.mem after.mem
                ⟨#[UInt8.ofBitVec ((BitVec.ofNat 64 count + route.bias).setWidth 8)]⟩ :=
                mem.symm ▸ one
              have totalBytes := first.append data.bytes.full_piece (by
                change 1 + (⟨(toBE count length).toArray⟩ : ByteArray).size < 2^64
                simp [ByteArray.size]
                omega)
              have result : PieceMemory (state.regs.get .r14) state.mem next.mem (route.prefix length) := by
                rw [long_prefix_eq route long fits]
                exact totalBytes
              apply continues next t pc data.live _ _ result (data.direction.trans df) data.image
              · rw [data.next]
                change state.regs.get .r14 + BitVec.ofNat 64 1 + BitVec.ofNat 64 count = _
                rw [BitVec.add_assoc, BitVec.ofNat_add]
              · intro r output acc shift
                exact (data.kept r shift acc output).trans (kept r output acc shift))
        rw [total] at n actual shape
        rw [advanced, kept .rsp (by decide) (by decide) (by decide)] at shape
        exact ⟨out, digits ++ tail, actual, digits, tail, n, shape, rfl, final⟩)
  obtain ⟨digits, tail, digitLen, digitShape, rfl, result⟩ := result
  refine ⟨out, core ++ digits, tail, ?_, ?_, ?_, result⟩
  · simp [coreLen, digitLen, count]
  · rw [coreShape, digitShape, longPrefixShape, List.map_append]
  · simpa only [List.append_assoc] using whole

end Rlp.X86_64
