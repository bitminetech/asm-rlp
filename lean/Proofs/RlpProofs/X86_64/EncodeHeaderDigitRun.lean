import RlpProofs.X86_64.EncodeHeaderDigits
import RlpProofs.X86_64.EncodeCopyInvariant
import RlpProofs.X86_64.MeasureEntry

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference

def bigEndianDigit (width value index : Nat) : BitVec 8 :=
  BitVec.ofNat 8 (value / 256 ^ (width - 1 - index))

theorem bigEndianDigit_ref (width value index : Nat) (inside : index < width) :
    ((EthLib.Base.ByteOrder.toBE width value)[index]'(by simpa using inside)).toBitVec =
      bigEndianDigit width value index := by
  rw [EthLib.Base.ByteOrder.getElem_toBE inside]
  apply BitVec.eq_of_toNat_eq
  simp [bigEndianDigit, UInt8.toBitVec, UInt8.ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

structure HeaderWritten (dest : Val) (initial current : Mem) (width value done : Nat) : Prop where
  bytes : ∀ i < done, current.read (dest + BitVec.ofNat 64 i) = bigEndianDigit width value i
  frame : ∀ addr, ¬ copiedRange dest done addr → current.read addr = initial.read addr

theorem HeaderWritten.initial (dest : Val) (mem : Mem) (width value : Nat) :
    HeaderWritten dest mem mem width value 0 :=
  ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩

private theorem small_digit_ne (dest : Val) {i j : Nat} (small : i < 9) (range : j < 9)
    (different : i ≠ j) : dest + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j := by
  intro eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj dest).mp eq)
  simp only [BitVec.toNat_ofNat] at same
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega : j < 2^64)] at same
  exact different same

theorem HeaderWritten.advance {dest : Val} {initial current : Mem} {width value done : Nat}
    (old : HeaderWritten dest initial current width value done) (inside : done < width) (fits : width ≤ 8) :
    HeaderWritten dest initial
      (current.write (dest + BitVec.ofNat 64 done) (bigEndianDigit width value done)) width value (done + 1) := by
  constructor
  · intro i bounded
    by_cases previous : i < done
    · rw [Mem.read_write_ne _ _ _ _ (small_digit_ne dest (by omega) (by omega) (by omega))]
      exact old.bytes i previous
    · have equal : i = done := by omega
      subst i
      exact Mem.read_write_same ..
  · intro addr outside
    rw [Mem.read_write_ne]
    · exact old.frame _ (fun ⟨i, h, eq⟩ => outside ⟨i, by omega, eq⟩)
    · intro eq
      exact outside ⟨done, by omega, eq⟩

structure HeaderDigitsCursor (route : HeaderDigitRoute) (code : Region) (dest : Val)
    (before state : Cpu) (width value done remaining : Nat) : Prop where
  bytes : HeaderWritten dest before.mem state.mem width value done
  next : state.regs.get .r14 = dest + BitVec.ofNat 64 done
  source : state.regs.get route.source = BitVec.ofNat 64 value
  counter : state.regs.get .rcx = BitVec.ofNat 64 (8 * remaining)
  kept : ∀ r, r ≠ .rcx → r ≠ .rax → r ≠ .r14 → state.regs.get r = before.regs.get r
  direction : state.flags.df = before.flags.df
  live : state.ms = none
  image : ImageLoaded code.base state.mem

structure HeaderDigitsLayout (route : HeaderDigitRoute) (code : Region) (authority : Authority) (dest : Val)
    (width : Nat) : Prop where
  codeValid : code.Valid
  codeFits : Rlp.X86_64.image.size ≤ code.bytes
  widthBound : width ≤ 8
  safe : canonical (code.base + BitVec.ofNat 64 route.start) = true
  exec : ∀ a, code.Contains a → authority.executable a
  write : ∀ i < width, authority.writable (dest + BitVec.ofNat 64 i)
  away : ∀ i < width, ¬ code.Contains (dest + BitVec.ofNat 64 i)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
/-- All native length digits are emitted in big-endian order. The final
branch reaches the actual payload or next-record continuation. -/
theorem encode_long_digits_run
    (route : HeaderDigitRoute) {code : Region} {authority : Authority} {dest : Val}
    {before state : Cpu} {fuel tick width value done tailCount : Nat} {post : Cpu → List Event → Prop}
    (layout : HeaderDigitsLayout route code authority dest width) (fits : value < wordLimit)
    (cursor : HeaderDigitsCursor route code dest before state width value done (tailCount + 1))
    (count : done + tailCount + 1 = width)
    (pc : state.rip = code.base + BitVec.ofNat 64 route.start)
    (continues : ∀ next nextTick, next.rip = code.base + BitVec.ofNat 64 (route.start + 21) →
      HeaderDigitsCursor route code dest before next width value width 0 →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 nextTick next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 7 * (tailCount + 1) ∧
      head = (headerDigitsShape route code.base (state.regs.get .r14) (BitVec.ofNat 64 value) (tailCount+1)).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 7 * (tailCount + 1)) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  induction tailCount generalizing state done tick with
  | zero =>
    -- The single remaining digit falls through the actual final JNE.
    let endPost := post
    have hRead : permits authority ⟨.write, state.regs.get .r14, 1⟩ = true := by
      apply permits_of_lanes
      intro lane zero
      have eq : lane = 0 := by omega
      subst lane
      rw [cursor.next, BitVec.add_zero]
      exact layout.write done (by omega)
    have hAway : ¬ code.Contains (state.regs.get .r14) := cursor.next.symm ▸ layout.away done (by omega)
    have fetch : ∀ row ∈ [(route.start, 4), (route.start + 4, 3), (route.start + 7, 3),
        (route.start + 10, 3), (route.start + 13, 3), (route.start + 16, 3), (route.start + 19, 2)],
        permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
      intro row member
      apply permits_of_lanes
      intro lane bounded
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply layout.exec
      apply code_address layout.codeValid
      have imageFit := layout.codeFits
      have rowFit : row.1 + row.2 ≤ image.size := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases route <;> decide +kernel
      omega
    obtain ⟨out, head, tail, hLen, shape, run, fields⟩ := encode_header_digit (post := endPost) (fuel := fuel) (tick := tick) (count := 1) route
      pc cursor.live cursor.image layout.codeValid layout.codeFits (by decide) (by decide) cursor.counter
      layout.safe fetch hRead hAway (by
        intro next reached live image counter advanced kept changed df
        have eq : done + 1 = width := by omega
        have readByte : (state.regs.get route.source).toNat = value := by
          rw [cursor.source, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show value < 2^64 from fits)]
        have written := cursor.bytes.advance (by omega) layout.widthBound
        apply continues next (tick + 7) reached
        refine ⟨?_, ?_, ?_, counter, ?_, df.trans cursor.direction, live, image⟩
        · rw [← eq, changed, cursor.next, readByte]
          have exponent : width - 1 - done = 0 := by omega
          have written' := written
          rw [← eq] at written'
          have exponent' : (done + 1) - 1 - done = 0 := by omega
          simpa only [bigEndianDigit, exponent', Nat.sub_self] using written'
        · rw [advanced, cursor.next, ← eq, BitVec.ofNat_add, BitVec.add_assoc]
          rfl
        · exact (kept route.source (by cases route <;> decide) (by cases route <;> decide)
            (by cases route <;> decide)).trans cursor.source
        · exact fun r a b c => (kept r a b c).trans (cursor.kept r a b c))
    exact ⟨out, head, tail, hLen, by simpa [cursor.source, headerDigitsShape] using shape, run, fields⟩
  | succ tailCount ih =>
    have writes : permits authority ⟨.write, state.regs.get .r14, 1⟩ = true := by
      apply permits_of_lanes
      intro lane zero
      have eq : lane = 0 := by omega
      subst lane
      rw [cursor.next, BitVec.add_zero]
      exact layout.write done (by omega)
    have away : ¬ code.Contains (state.regs.get .r14) := cursor.next.symm ▸ layout.away done (by omega)
    have fetch : ∀ row ∈ [(route.start, 4), (route.start + 4, 3), (route.start + 7, 3),
        (route.start + 10, 3), (route.start + 13, 3), (route.start + 16, 3), (route.start + 19, 2)],
        permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
      intro row member
      apply permits_of_lanes
      intro lane bounded
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply layout.exec
      apply code_address layout.codeValid
      have imageFit := layout.codeFits
      have rowFit : row.1 + row.2 ≤ image.size := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases route <;> decide +kernel
      omega
    let rest := fuel + 7 * (tailCount + 1)
    let nested := fun out suffix => ∃ head tail, head.length = 7 * (tailCount + 1) ∧
      head = (headerDigitsShape route code.base (state.regs.get .r14+1) (BitVec.ofNat 64 value) (tailCount+1)).map
        (stackEvent (state.regs.get .rsp)) ∧ suffix = head ++ tail ∧ post out tail
    obtain ⟨out, first, restTrace, firstLen, firstShape, run, ending⟩ :=
      encode_header_digit (post := nested) (fuel := rest) (tick := tick) (count := tailCount + 1 + 1) route
        pc cursor.live cursor.image layout.codeValid layout.codeFits (by omega) (by have := layout.widthBound; omega)
        cursor.counter layout.safe fetch writes away (by
          intro next reached live image counter advanced kept changed df
          have positive : tailCount + 1 + 1 ≠ 1 := by omega
          rw [if_neg positive] at reached
          have readByte : (state.regs.get route.source).toNat = value := by
            rw [cursor.source, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show value < 2^64 from fits)]
          have invariant : HeaderDigitsCursor route code dest before next width value (done + 1) (tailCount + 1) := by
            refine ⟨?_, ?_, ?_, counter, ?_, df.trans cursor.direction, live, image⟩
            · rw [changed, cursor.next, readByte]
              have exp : width - 1 - done = tailCount + 1 + 1 - 1 := by omega
              simpa only [bigEndianDigit, exp] using cursor.bytes.advance (by omega) layout.widthBound
            · rw [advanced, cursor.next, BitVec.ofNat_add, BitVec.add_assoc]
              rfl
            · exact (kept route.source (by cases route <;> decide) (by cases route <;> decide)
                (by cases route <;> decide)).trans cursor.source
            · exact fun r a b c => (kept r a b c).trans (cursor.kept r a b c)
          obtain ⟨out, head, tail, hLen, shape, run, fields⟩ := ih invariant (by omega) reached
          rw [advanced, kept .rsp (by decide) (by decide) (by decide)] at shape
          exact ⟨out, head ++ tail, run, head, tail, hLen, shape, rfl, fields⟩)
    obtain ⟨head, tail, hLen, shape, rfl, fields⟩ := ending
    rw [show rest + 7 = fuel + 7 * (tailCount + 1 + 1) by simp [rest]; omega] at run
    refine ⟨out, first ++ head, tail, ?_, ?_, ?_, fields⟩
    · simp [firstLen, hLen]
      omega
    · rw [firstShape, shape, cursor.source]
      conv =>
        rhs
        rw [headerDigitsShape, List.map_append]
    · simpa only [List.append_assoc] using run

end Rlp.X86_64
