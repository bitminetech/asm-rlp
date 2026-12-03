import RlpProofs.X86_64.EncodeDisclosures
import RlpProofs.PublicSizing

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

/-- Input shape determines the outcome and, on success, the encoded size
even when the two payload byte arrays differ. -/
theorem encode_public_outcome {records : Array Record} {bytes other : ByteArray} {scratch output : Nat}
    (shape : SameEncodingShape records bytes other) (left : WellFormed records bytes)
    (right : WellFormed records other) :
    (∃ err, rlp_encode records bytes scratch output = .error err ∧
      rlp_encode records other scratch output = .error err) ∨
    (∃ a b, rlp_encode records bytes scratch output = .ok a ∧
      rlp_encode records other scratch output = .ok b ∧ a.size = b.size) := by
  have measure := public_measure shape scratch
  have root : subtreeLength records bytes 0 = subtreeLength records other 0 := by
    unfold subtreeLength
    rw [public_lengths shape]
  cases check : rlp_measure records bytes scratch with
  | error e =>
    have second := measure.symm.trans check
    obtain ⟨x, _⟩ := encode_size_of_measure_error check
    obtain ⟨y, _⟩ := encode_size_of_measure_error second
    exact .inl ⟨e, by simp only [rlp_encode, x, bind, Except.bind], by simp only [rlp_encode, y, bind, Except.bind]⟩
  | ok sizes =>
    have second := measure.symm.trans check
    obtain ⟨enough, rfl⟩ := successful_measure_sizes check
    have x := encode_size_of_measure_ok check
    have y := encode_size_of_measure_ok second
    change rlp_encode_size records bytes scratch = (if wordLimit ≤ subtreeLength records bytes 0 + 24
      then .error .lengthOverflow else .ok (subtreeLength records bytes 0 + 24)) at x
    change rlp_encode_size records other scratch = (if wordLimit ≤ subtreeLength records bytes 0 + 24
      then .error .lengthOverflow else .ok (subtreeLength records bytes 0 + 24)) at y
    by_cases overflow : wordLimit ≤ subtreeLength records bytes 0 + 24
    · rw [if_pos overflow] at x y
      exact .inl ⟨.lengthOverflow, by simp only [rlp_encode, x, bind, Except.bind],
        by simp only [rlp_encode, y, bind, Except.bind]⟩
    · rw [if_neg overflow] at x y
      by_cases short : output < subtreeLength records bytes 0 + 24
      · refine .inl ⟨.bufferTooSmall, ?_, ?_⟩ <;>
          simp only [rlp_encode, x, y, bind, Except.bind, if_pos short]
      · have fit : 24 + subtreeLength records bytes 0 < wordLimit := by omega
        have room : 24 + subtreeLength records bytes 0 ≤ output := by omega
        obtain ⟨wireA, a, _, aSize⟩ := encode_complete left scratch output enough fit room
        obtain ⟨wireB, b, _, bSize⟩ := encode_complete right scratch output enough
          (by rwa [← root]) (by rwa [← root])
        exact .inr ⟨wireA, wireB, a, b, aSize.trans (root.trans bSize.symm)⟩

private theorem publicHeader {beforeA beforeB : Mem} {output : Region} {wireA wireB : ByteArray}
    (a : ByteListAt beforeA.read output 24 wireA) (b : ByteListAt beforeB.read output 24 wireB)
    (same : wireA.size = wireB.size) {address : Val}
    (written : (Region.mk (output.base+8) (16+wireA.size)).Contains address)
    (publicByte : ¬(Region.mk (output.base+24) wireA.size).Contains address) :
    beforeA.read address = beforeB.read address := by
  have regionValid := a.1.1.1
  have room := a.1.2.2.2.1
  change 24 + 1*wireA.size ≤ output.bytes at room
  have start : output.base.toNat + 8 < 2^64 := by unfold Region.Valid at regionValid; omega
  have offset : (output.base+8).toNat = output.base.toNat + 8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt start
  have lo := written.1
  have hi := written.2
  change (output.base+8).toNat ≤ address.toNat at lo
  change address.toNat < (output.base+8).toNat + (16+wireA.size) at hi
  rw [offset] at lo hi
  have first : address.toNat < output.base.toNat + 24 := by
    apply Nat.lt_of_not_ge
    intro within
    apply publicByte
    have fit : output.base.toNat+24 < 2^64 := by have := address.isLt; omega
    have add : (output.base+24).toNat = output.base.toNat+24 := by
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt fit
    exact ⟨by change (output.base+24).toNat ≤ address.toNat; omega,
      by change _ < (output.base+24).toNat + wireA.size; omega⟩
  have agree {off value : Nat} (l : WordAt beforeA.read output.base off value)
      (r : WordAt beforeB.read output.base off value)
      (atWord : output.base.toNat+off ≤ address.toNat)
      (beforeEnd : address.toNat < output.base.toNat+off+8) :
      beforeA.read address = beforeB.read address := by
    let j := address.toNat - (output.base.toNat+off)
    have jSize : j < 8 := by dsimp [j]; omega
    have bridge : address = output.base + BitVec.ofNat 64 (off+j) := by
      have eq : output.base.toNat+(off+j) = address.toNat := by dsimp [j]; omega
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off+j < 2^64 by have := address.isLt; omega),
        eq, Nat.mod_eq_of_lt address.isLt]
    rw [bridge]
    exact (l.2 ⟨j,jSize⟩).trans (r.2 ⟨j,jSize⟩).symm
  by_cases h : address.toNat < output.base.toNat+16
  · exact agree a.1.2.2.2.2.1 b.1.2.2.2.2.1 lo (by omega)
  · exact agree a.1.2.2.2.2.2 (same.symm ▸ b.1.2.2.2.2.2) (by omega) (by omega)

set_option maxHeartbeats 2000000 in
theorem encode_public_output_field :
    ∀ c d p a s u ex ey, Entry target .encode c p a s → Entry target .encode d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) →
    ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
      memory s addr = memory u addr → memory x addr = memory y addr := by
  intro c d place authority s u ex ey left right same leftSchedule rightSchedule x tx y ty runX runY
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_call_cases left.1
  obtain ⟨items', data', scratch', output', io', doff', records', other, rfl⟩ := encode_call_cases right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨a, _, sa, actualA, agreeA, _, valA, _, _, _, _, _, _, fieldsA⟩ := encode_scheduled left leftSchedule
  obtain ⟨b, _, sb, actualB, agreeB, _, valB, _, _, _, _, _, _, fieldsB⟩ := encode_scheduled right rightSchedule
  have xeq : x = a := congrArg Prod.fst (Option.some.inj (runX.symm.trans actualA))
  have yeq : y = b := congrArg Prod.fst (Option.some.inj (runY.symm.trans actualB))
  subst x
  subst y
  intro region member addr inside safe before
  have agreeLeft := agreeA.2 addr ⟨region, by simp [member], inside⟩
  have secondMember : region ∈ (Call.encode items data scratch output io doff records other).mutableRegions := member
  have agreeRight := agreeB.2 addr ⟨region, by simp [secondMember], inside⟩
  have casesRegion : region = scratch ∨ region = output := by
    simpa only [Call.mutableRegions, List.mem_cons, List.not_mem_nil, or_false] using member
  rcases casesRegion with sel | sel
  · subst region
    refine agreeLeft.symm.trans (Eq.trans ?_ agreeRight)
    change sa.mem.read addr = sb.mem.read addr
    have cutoff : measureCallCutoff records bytes scratch.bytes = measureCallCutoff records other scratch.bytes := by
      simp only [measureCallCutoff, cutoff_public shape]
    have words := fieldsB.scratchWords
    have frame := fieldsB.scratchFrame
    rw [← cutoff] at words frame
    by_cases touched : writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size addr
    · obtain ⟨i, start, stop, lane, bounded, rfl⟩ := touched
      have ai : i < (lengths records bytes).size := by simpa only [lengths_size]
      have bi : i < (lengths records other).size := by simpa only [lengths_size]
      have ax := (fieldsA.scratchWords ⟨i, ai⟩ start).2 ⟨lane, bounded⟩
      have bx := (words ⟨i, bi⟩ start).2 ⟨lane, bounded⟩
      have len : (lengths records bytes)[i] = (lengths records other)[i] := by simp only [public_lengths shape]
      exact ax.trans (by rw [len]; exact bx.symm)
    · exact (fieldsA.scratchFrame addr inside touched).trans
        (before.trans (frame addr inside touched).symm)
  · subst region
    rcases encode_public_outcome (scratch := scratch.bytes) (output := output.bytes)
      shape left.2.1.1.2.2.1 right.2.1.1.2.2.1 with
      ⟨error, lhs, rhs⟩ | ⟨wireA, wireB, lhs, rhs, sameSize⟩
    · exact agreeLeft.symm.trans ((fieldsA.outputFrame addr inside (by simp only [lhs])).trans
        (before.trans ((fieldsB.outputFrame addr inside (by simp only [rhs])).symm.trans agreeRight)))
    · by_cases written : (Region.mk (output.base+8) (16+wireA.size)).Contains addr
      · have layoutA : ByteListAt a.mem.read output 24 wireA := (show status a = 0 ∧
          ByteListAt a.mem.read output 24 wireA from by simpa only [Call.resultAt, lhs] using valA).2
        have layoutB : ByteListAt b.mem.read output 24 wireB := (show status b = 0 ∧
          ByteListAt b.mem.read output 24 wireB from by simpa only [Call.resultAt, rhs] using valB).2
        exact publicHeader layoutA layoutB sameSize written (fun h => safe ⟨wireA, lhs, h⟩)
      · exact agreeLeft.symm.trans ((fieldsA.outputFrame addr inside (by simp only [lhs]; exact written)).trans
          (before.trans ((fieldsB.outputFrame addr inside (by simp only [rhs, ← sameSize]; exact written)).symm.trans agreeRight)))

/-- The native return status is determined by public call geometry and sizing
for any two admitted interleavings. -/
theorem encode_public_status
    {c d : Call} {p : Placement} {a : Authority} {s u x y : Cpu}
    {ex ey : Nat → Memory → Memory} {tx ty : List Rlp.Baseline.Event}
    (left : Entry target .encode c p a s) (right : Entry target .encode d p a u)
    (same : c.samePublic d) (leftSchedule : Preserves (p.footprint c) ex)
    (rightSchedule : Preserves (p.footprint d) ey)
    (runX : target.run p a ex c.instructionBound s = some (x, tx))
    (runY : target.run p a ey d.instructionBound u = some (y, ty)) :
    status x = status y := by
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_call_cases left.1
  obtain ⟨items', data', scratch', output', io', doff', records', other, rfl⟩ := encode_call_cases right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨actualX, _, _, foundX, _, _, valX, _⟩ := encode_scheduled left leftSchedule
  obtain ⟨actualY, _, _, foundY, _, _, valY, _⟩ := encode_scheduled right rightSchedule
  have xeq : x = actualX := congrArg Prod.fst (Option.some.inj (runX.symm.trans foundX))
  have yeq : y = actualY := congrArg Prod.fst (Option.some.inj (runY.symm.trans foundY))
  subst x
  subst y
  rcases encode_public_outcome (scratch := scratch.bytes) (output := output.bytes)
      shape left.2.1.1.2.2.1 right.2.1.1.2.2.1 with
    ⟨err, lhs, rhs⟩ | ⟨wireA, wireB, lhs, rhs, size⟩
  · simp only [Call.resultAt, lhs] at valX
    simp only [Call.resultAt, rhs] at valY
    exact valX.trans valY.symm
  · simp only [Call.resultAt, lhs] at valX
    simp only [Call.resultAt, rhs] at valY
    exact valX.1.trans valY.1.symm

end Rlp.X86_64
