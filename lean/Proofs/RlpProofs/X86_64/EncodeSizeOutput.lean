import RlpProofs.X86_64.EncodeSizeScheduled
import RlpProofs.X86_64.MeasureWrites

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_size_disclosure
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before actual : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (allowed : Preserves (place.footprint
      (.encodeSize items data scratch output itemOffset dataOffset records bytes)) external)
    (run : target.run place authority external
      (Call.encodeSize items data scratch output itemOffset dataOffset records bytes).instructionBound before =
        some (actual, trace)) :
    target.disclosures (.encodeSize items data scratch output itemOffset dataOffset records bytes)
      before actual trace := by
  obtain ⟨final, _, serial, found, fields, linked, _, result, _, _, _, _⟩ :=
    encode_size_scheduled entry allowed
  have eq : final = actual := congrArg Prod.fst (Option.some.inj (found.symm.trans run))
  subst actual
  refine ⟨result, ?_, ?_⟩
  · intro a header
    have sized : Sized before.mem.read scratch := entry.2.1.1.2.2.2
    have inside : scratch.Contains a :=
      ⟨header.1, Nat.lt_of_lt_of_le header.2 (Nat.add_le_add_left sized.2.2.1 _)⟩
    have unchanged : ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
        records.size a := by
      by_cases short : scratch.bytes < scratchSize records.size
      · rw [measureCallCutoff, if_pos short]
        rintro ⟨_, starts, ends, _⟩
        omega
      · exact writtenSlot_header_disjoint sized (Nat.le_of_not_gt short) header
    exact (linked.2 a ⟨scratch, by simp [Call.mutableRegions], inside⟩).symm.trans
      (fields.scratchFrame a inside unchanged)
  · intro nonzero a inside
    have stat : status serial = status final := by
      have eq := congrArg (fun s : Cpu => (s.regs.get .rax).toNat) linked.1
      exact eq
    exact (linked.2 a ⟨output, by simp [Call.mutableRegions], inside⟩).symm.trans
      (fields.outputError (fun eq => nonzero (stat ▸ eq)) a inside)

theorem encode_size_public_output_field :
    ∀ c d p a s u ex ey, Entry target .encodeSize c p a s → Entry target .encodeSize d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
    target.run p a ey d.instructionBound u = some (y, ty) →
    ∀ region ∈ c.mutableRegions, ∀ addr, region.Contains addr → ¬ c.permitsSecretOutput addr →
      memory s addr = memory u addr → memory x addr = memory y addr := by
  intro c d place authority s u ex ey left right same leftSchedule rightSchedule x tx y ty runX runY
  obtain ⟨items, data, scratch, output, io, doff, records, bytes, rfl⟩ := encode_size_call_cases left.1
  obtain ⟨items', data', scratch', output', io', doff', records', other, rfl⟩ :=
    encode_size_call_cases right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨a, _, sa, actualA, fieldsA, agreeA, _, _, _, _, _, _⟩ := encode_size_scheduled left leftSchedule
  obtain ⟨b, _, sb, actualB, fieldsB, agreeB, _, _, _, _, _, _⟩ := encode_size_scheduled right rightSchedule
  have xeq : x = a := congrArg Prod.fst (Option.some.inj (runX.symm.trans actualA))
  have yeq : y = b := congrArg Prod.fst (Option.some.inj (runY.symm.trans actualB))
  subst x
  subst y
  intro region member addr inside _ before
  have fa := agreeA.2 addr ⟨region, by simp [member], inside⟩
  have otherMember : region ∈ (Call.encodeSize items data scratch output io doff records other).mutableRegions :=
    member
  have fb := agreeB.2 addr ⟨region, by simp [otherMember], inside⟩
  refine fa.symm.trans (Eq.trans ?_ fb)
  change sa.mem.read addr = sb.mem.read addr
  change s.mem.read addr = u.mem.read addr at before
  have casesRegion : region = scratch ∨ region = output := by
    simpa only [Call.mutableRegions, List.mem_cons, List.not_mem_nil, or_false] using member
  rcases casesRegion with eq | eq
  · rw [eq] at inside
    have cutoff : measureCallCutoff records bytes scratch.bytes = measureCallCutoff records other scratch.bytes := by
      simp only [measureCallCutoff, cutoff_public shape]
    have words := fieldsB.scratchWords
    have frame := fieldsB.scratchFrame
    rw [← cutoff] at words frame
    by_cases touched : writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes)
        records.size addr
    · obtain ⟨i, start, stop, lane, bounded, rfl⟩ := touched
      have ai : i < (lengths records bytes).size := by simpa only [lengths_size]
      have bi : i < (lengths records other).size := by simpa only [lengths_size]
      have ax := (fieldsA.scratchWords ⟨i, ai⟩ start).2 ⟨lane, bounded⟩
      have bx := (words ⟨i, bi⟩ start).2 ⟨lane, bounded⟩
      have len : (lengths records bytes)[i] = (lengths records other)[i] := by simp only [public_lengths shape]
      exact ax.trans (by rw [len]; exact bx.symm)
    · exact (fieldsA.scratchFrame addr inside touched).trans
        (before.trans (frame addr inside touched).symm)
  · rw [eq] at inside
    have sameResult : rlp_encode_size records bytes scratch.bytes = rlp_encode_size records other scratch.bytes := by
      unfold rlp_encode_size
      rw [public_measure shape scratch.bytes]
    have xResult := fieldsA.result
    have yResult := fieldsB.result
    simp only [Call.resultAt, sameResult] at xResult yResult
    cases hs : rlp_encode_size records other scratch.bytes with
    | error err =>
      rw [hs] at xResult yResult
      have errCode : err.code ≠ 0 := by
        cases hm : rlp_measure records other scratch.bytes with
        | error e =>
          obtain ⟨he, nonzero⟩ := encode_size_of_measure_error hm
          rw [he] at hs
          cases hs
          exact nonzero
        | ok sizes =>
          rw [encode_size_of_measure_ok hm] at hs
          split at hs
          · cases hs
            decide
          · contradiction
      exact (fieldsA.outputError (fun zero => errCode (xResult.symm.trans zero)) addr inside).trans
        (before.trans (fieldsB.outputError (fun zero => errCode (yResult.symm.trans zero)) addr inside).symm)
    | ok n =>
      rw [hs] at xResult yResult
      have ox : output.bytes = 8 := left.2.1.2.2.2
      have lo := inside.1
      have hi := inside.2
      have h : addr.toNat - output.base.toNat < 8 := by omega
      have address : addr = output.base + BitVec.ofNat 64 (0 + (addr.toNat - output.base.toNat)) := by
        apply BitVec.eq_of_toNat_eq
        rw [Nat.zero_add, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show addr.toNat - output.base.toNat < 2^64 by omega)]
        rw [Nat.add_sub_of_le lo, Nat.mod_eq_of_lt addr.isLt]
      rw [address]
      exact (xResult.2.2 ⟨addr.toNat - output.base.toNat, h⟩).trans
        (yResult.2.2 ⟨addr.toNat - output.base.toNat, h⟩).symm

end Rlp.X86_64
