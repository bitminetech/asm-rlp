import RlpProofs.X86_64.EncodeCopyInvariant
import RlpProofs.X86_64.MeasureEntry
import RlpProofs.X86_64.EncodeCopyGuards
import RlpProofs.X86_64.EncodeCopyTail
import RlpProofs.X86_64.EncodeCopyWord

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference

structure CopyLayout (code : Region) (authority : Authority) (source dest : Val) (total : Nat) : Prop where
  codeValid : code.Valid
  codeFits : image.size ≤ code.bytes
  wordCount : total < wordLimit
  disjoint : ∀ i < total, ∀ j < total, source + BitVec.ofNat 64 i ≠ dest + BitVec.ofNat 64 j
  grantRead : ∀ i < total, authority.readable (source + BitVec.ofNat 64 i)
  grantWrite : ∀ i < total, authority.writable (dest + BitVec.ofNat 64 i)
  outside : ∀ i < total, ¬ code.Contains (dest + BitVec.ofNat 64 i)
  exec : ∀ a, code.Contains a → authority.executable a
  wordPC : canonical (code.base + 0x4a7) = true
  bytePC : canonical (code.base + 0x4c1) = true
  nextPC : canonical (code.base + 0x54b) = true

structure CopyCursor (code : Region) (source dest : Val) (before state : Cpu) (done remaining : Nat) : Prop where
  sourceNext : state.regs.get .rsi = source + BitVec.ofNat 64 done
  destNext : state.regs.get .r14 = dest + BitVec.ofNat 64 done
  counter : state.regs.get .r9 = BitVec.ofNat 64 remaining
  stores : CopyPrefix source dest before.mem state.mem done
  registers : ∀ r, r ≠ .rsi → r ≠ .r14 → r ≠ .r9 → r ≠ .rax → state.regs.get r = before.regs.get r
  direction : state.flags.df = before.flags.df
  live : state.ms = none
  image : ImageLoaded code.base state.mem

private theorem CopyLayout.fetch {code : Region} {authority : Authority} {source dest : Val} {total : Nat}
    (layout : CopyLayout code authority source dest total) {off width : Nat}
    (valid : off + width ≤ image.size) :
    permits authority ⟨.fetch, code.base + BitVec.ofNat 64 off, width⟩ = true := by
  apply permits_of_lanes
  intro lane bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits := layout.codeFits
  exact layout.exec _ (code_address layout.codeValid (by omega))

private theorem copyRegAdvance (a : Val) (index n : Nat) :
    a + BitVec.ofNat 64 index + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (index + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem copyRemaining {n w : Nat} (bound : w ≤ n) (fits : n < wordLimit) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 w = BitVec.ofNat 64 (n - w) := by
  change n < 2^64 at fits
  have operand : BitVec.ofNat 64 w ≤ BitVec.ofNat 64 n := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : w < 2 ^ 64), Nat.mod_eq_of_lt fits]
    exact bound
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le operand, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt fits, Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n - w < 2 ^ 64)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1400000 in
/-- Finish the native byte-copy tail with one loop iteration per remaining
byte. The continuation sees the exact complete output range. -/
theorem encode_copy_bytes_run
    {code : Region} {authority : Authority} {source dest : Val} {total : Nat}
    {before state : Cpu} {done remaining fuel tick : Nat} {post : Cpu → List Event → Prop}
    (layout : CopyLayout code authority source dest total)
    (cursor : CopyCursor code source dest before state done remaining)
    (count : done + remaining = total) (pc : state.rip = code.base + 0x4c1)
    (continues : ∀ next nextTick, next.rip = code.base + 0x54b →
      CopyCursor code source dest before next total 0 →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 nextTick next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length = 8 * remaining + 2 ∧
      head = (copyTailShape code.base (state.regs.get .rsi) (state.regs.get .r14) remaining).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 8 * remaining + 2) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  induction remaining generalizing done state tick with
  | zero =>
    have empty : state.regs.get .r9 = 0 := cursor.counter
    obtain ⟨out, head, tail, length, shape, actual, fields⟩ :=
      encode_copy_tail_exit (post := post) (fuel := fuel) (tick := tick) pc cursor.live cursor.image
        empty layout.nextPC (layout.fetch (off := 0x4c1) (by decide +kernel))
        (layout.fetch (off := 0x4c4) (by decide +kernel)) (by
          intro next reach live mem regs df
          have complete : CopyCursor code source dest before state total 0 := by simpa using count ▸ cursor
          apply continues next (tick + 2) reach
          exact ⟨by rw [regs]; exact complete.sourceNext, by rw [regs]; exact complete.destNext,
            by rw [regs]; exact complete.counter, mem.symm ▸ complete.stores,
            (fun r a b c d => by rw [regs]; exact complete.registers r a b c d),
            df.trans complete.direction, live, mem.symm ▸ complete.image⟩)
    exact ⟨out, head, tail, length, shape, actual, fields⟩
  | succ remaining ih =>
    have fits : remaining + 1 < 2^64 := by have valid : total < 2^64 := layout.wordCount; omega
    have notZero : state.regs.get .r9 ≠ 0 := by
      rw [cursor.counter]
      intro eq
      have n := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at n
      rw [Nat.mod_eq_of_lt (show remaining + 1 < 2^64 from fits)] at n
      change remaining + 1 = 0 at n
      omega
    have read : permits authority ⟨.read, state.regs.get .rsi, 1⟩ = true := by
      apply permits_of_lanes
      intro i lane
      rw [cursor.sourceNext, copyRegAdvance]
      exact layout.grantRead _ (by omega)
    have write : permits authority ⟨.write, state.regs.get .r14, 1⟩ = true := by
      apply permits_of_lanes
      intro i lane
      rw [cursor.destNext, copyRegAdvance]
      exact layout.grantWrite _ (by omega)
    have outside : ∀ i < 1, ¬ code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i) := by
      intro i lane
      rw [cursor.destNext, copyRegAdvance]
      exact layout.outside _ (by omega)
    have fetch : ∀ row ∈ [(0x4c1, 3), (0x4c4, 6), (0x4ca, 3), (0x4cd, 3), (0x4d0, 3),
        (0x4d3, 3), (0x4d6, 3), (0x4d9, 2)],
        permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
      intro row member
      apply layout.fetch
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    let rest := fuel + 8 * remaining + 2
    let nested := fun out suffix => ∃ head tail, head.length = 8 * remaining + 2 ∧
      head = (copyTailShape code.base (state.regs.get .rsi+1) (state.regs.get .r14+1) remaining).map
        (stackEvent (state.regs.get .rsp)) ∧ suffix = head ++ tail ∧ post out tail
    obtain ⟨out, first, allRest, firstLen, firstShape, run, fields⟩ :=
      encode_copy_tail_chunk (post := nested) (fuel := rest) (tick := tick)
        pc cursor.live cursor.image layout.codeValid layout.codeFits notZero layout.bytePC fetch read write outside (by
          intro next reach live src dst left keep mem df image
          have invariant : CopyCursor code source dest before next (done + 1) remaining := by
            refine ⟨?_, ?_, ?_, ?_, ?_, df.trans cursor.direction, live, image⟩
            · rw [src, cursor.sourceNext]
              exact copyRegAdvance ..
            · rw [dst, cursor.destNext]
              exact copyRegAdvance ..
            · rw [left, cursor.counter]
              exact copyRemaining (n := remaining + 1) (w := 1) (by omega) fits
            · rw [mem, cursor.destNext, cursor.sourceNext]
              apply copy_prefix_byte cursor.stores (by have valid : total < 2^64 := layout.wordCount; omega)
              exact fun i a j b => layout.disjoint i (by omega) j (by omega)
            · exact fun r a b c d => (keep r a b c d).trans (cursor.registers r a b c d)
          obtain ⟨out, head, tail, length, shape, run, fields⟩ := ih invariant (by omega) reach
          rw [src, dst, keep .rsp (by decide) (by decide) (by decide) (by decide)] at shape
          exact ⟨out, head ++ tail, run, head, tail, length, shape, rfl, fields⟩)
    obtain ⟨head, tail, length, shape, rfl, fields⟩ := fields
    rw [show rest + 8 = fuel + 8 * (remaining + 1) + 2 by simp [rest]; omega] at run
    refine ⟨out, first ++ head, tail, ?_, ?_, ?_, fields⟩
    · simp [firstLen, length]
      omega
    · rw [firstShape, shape, copyTailShape, List.map_append]
    · simpa only [List.append_assoc] using run

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- The native word loop takes eight-byte steps until the remaining count
fits the byte tail. The instruction budget is at most eight per input byte
plus the two final conditional branches. -/
theorem encode_copy_run
    {code : Region} {authority : Authority} {source dest : Val} {total : Nat}
    {before state : Cpu} {done remaining fuel tick : Nat} {post : Cpu → List Event → Prop}
    (layout : CopyLayout code authority source dest total)
    (cursor : CopyCursor code source dest before state done remaining)
    (count : done + remaining = total) (pc : state.rip = code.base + 0x4a7)
    (continues : ∀ next nextTick, next.rip = code.base + 0x54b →
      CopyCursor code source dest before next total 0 →
      ∃ out tail, runUntilReturn code.base (permits authority) sequential fuel 0 nextTick next = some (out, tail) ∧
        post out tail) :
    ∃ out head tail, head.length ≤ 8 * remaining + 4 ∧
      head = (copyRunShape code.base (state.regs.get .rsi) (state.regs.get .r14) remaining).map
        (stackEvent (state.regs.get .rsp)) ∧ runUntilReturn code.base (permits authority) sequential (fuel + 8 * remaining + 4) 0 tick state =
        some (out, head ++ tail) ∧ post out tail := by
  induction remaining using Nat.strongRecOn generalizing done state tick with
  | ind remaining ih =>
    have fits : remaining < 2^64 := by have valid : total < 2^64 := layout.wordCount; omega
    have n : (state.regs.get .r9).toNat = remaining := by
      rw [cursor.counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show remaining < 2^64 from fits)]
    by_cases small : remaining < 8
    · let nested := fun out suffix => ∃ head tail, head.length = 8 * remaining + 2 ∧
        head = (copyTailShape code.base (state.regs.get .rsi) (state.regs.get .r14) remaining).map
          (stackEvent (state.regs.get .rsp)) ∧ suffix = head ++ tail ∧ post out tail
      obtain ⟨out, wordExit, allRest, wordLen, wordShape, run, fields⟩ :=
        encode_copy_word_exit (post := nested) (fuel := fuel + 8 * remaining + 2) (tick := tick)
          pc cursor.live cursor.image (n.symm ▸ small) layout.bytePC
          (layout.fetch (off := 0x4a7) (by decide +kernel))
          (layout.fetch (off := 0x4ab) (by decide +kernel)) (by
            intro next reach live mem regs df
            have tail : CopyCursor code source dest before next done remaining :=
              ⟨by rw [regs]; exact cursor.sourceNext, by rw [regs]; exact cursor.destNext,
                by rw [regs]; exact cursor.counter, mem.symm ▸ cursor.stores,
                (fun r a b c d => by rw [regs]; exact cursor.registers r a b c d),
                df.trans cursor.direction, live, mem.symm ▸ cursor.image⟩
            obtain ⟨out, head, tail, length, shape, actual, fields⟩ :=
              encode_copy_bytes_run layout tail count reach continues
            rw [regs] at shape
            exact ⟨out, head ++ tail, actual, head, tail, length, shape, rfl, fields⟩)
      obtain ⟨head, tail, length, shape, rfl, fields⟩ := fields
      refine ⟨out, wordExit ++ head, tail, ?_, ?_, ?_, fields⟩
      · simp [wordLen, length]
        omega
      · rw [wordShape, shape, copyRunShape, if_pos small, List.map_append]
      · simpa only [List.append_assoc] using run
    · have read : permits authority ⟨.read, state.regs.get .rsi, 8⟩ = true := by
        apply permits_of_lanes
        intro i lane
        rw [cursor.sourceNext, copyRegAdvance]
        exact layout.grantRead _ (by omega)
      have write : permits authority ⟨.write, state.regs.get .r14, 8⟩ = true := by
        apply permits_of_lanes
        intro i lane
        rw [cursor.destNext, copyRegAdvance]
        exact layout.grantWrite _ (by omega)
      have outside : ∀ i < 8, ¬ code.Contains (state.regs.get .r14 + BitVec.ofNat 64 i) := by
        intro i lane
        rw [cursor.destNext, copyRegAdvance]
        exact layout.outside _ (by omega)
      have fetch : ∀ row ∈ [(0x4a7, 4), (0x4ab, 2), (0x4ad, 3), (0x4b0, 3),
          (0x4b3, 4), (0x4b7, 4), (0x4bb, 4), (0x4bf, 2)],
          permits authority ⟨.fetch, code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
        intro row member
        apply layout.fetch
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
      let rest := fuel + 8 * (remaining - 8) + 4
      let nested := fun out suffix => ∃ head tail, head.length ≤ 8 * (remaining - 8) + 4 ∧
        head = (copyRunShape code.base (state.regs.get .rsi+8) (state.regs.get .r14+8) (remaining-8)).map
          (stackEvent (state.regs.get .rsp)) ∧ suffix = head ++ tail ∧ post out tail
      obtain ⟨out, first, allRest, firstLen, firstShape, run, fields⟩ :=
        encode_copy_word_chunk (post := nested) (fuel := rest) (tick := tick) pc cursor.live cursor.image
          layout.codeValid layout.codeFits (n.symm ▸ Nat.le_of_not_gt small) layout.wordPC fetch read write outside (by
            intro next reach live src dst left keep mem df image
            have invariant : CopyCursor code source dest before next (done + 8) (remaining - 8) := by
              refine ⟨?_, ?_, ?_, ?_, ?_, df.trans cursor.direction, live, image⟩
              · rw [src, cursor.sourceNext]
                exact copyRegAdvance ..
              · rw [dst, cursor.destNext]
                exact copyRegAdvance ..
              · rw [left, cursor.counter]
                exact copyRemaining (n := remaining) (w := 8) (by omega) fits
              · rw [mem, cursor.destNext, cursor.sourceNext]
                apply copy_prefix_word cursor.stores (by have valid : total < 2^64 := layout.wordCount; omega)
                exact fun i a j b => layout.disjoint i (by omega) j (by omega)
              · exact fun r a b c d => (keep r a b c d).trans (cursor.registers r a b c d)
            obtain ⟨out, head, tail, length, shape, run, fields⟩ :=
              ih (remaining - 8) (by omega) invariant (by omega) reach
            rw [src, dst, keep .rsp (by decide) (by decide) (by decide) (by decide)] at shape
            exact ⟨out, head ++ tail, run, head, tail, length, shape, rfl, fields⟩)
      obtain ⟨head, tail, length, shape, rfl, fields⟩ := fields
      have run := runUntilReturn_moreFuel _ _ _ run 56
      rw [show rest + 8 + 56 = fuel + 8 * remaining + 4 by simp [rest]; omega] at run
      refine ⟨out, first ++ head, tail, ?_, ?_, ?_, fields⟩
      · simp [firstLen]
        omega
      · rw [firstShape, shape]
        conv =>
          rhs
          rw [copyRunShape, if_neg small, List.map_append]
      · simpa only [List.append_assoc] using run

end Rlp.X86_64
