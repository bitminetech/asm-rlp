import RlpProofs.X86_64.EncodeScheduled
import RlpProofs.X86_64.MeasureWrites

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem capacity_header_disjoint {output : Region} {n : Nat} {a : Val}
    (valid : output.Valid) (room : 24 ≤ output.bytes) (header : (Region.mk output.base 8).Contains a) :
    ¬(Region.mk (output.base+8) (16+n)).Contains a := by
  intro bad
  have amount : output.base.toNat + 8 < 2^64 := by unfold Region.Valid at valid; omega
  have off : (output.base+8).toNat = output.base.toNat+8 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt amount
  have lo := bad.1
  have hi := header.2
  change (output.base+8).toNat ≤ a.toNat at lo
  change _ < output.base.toNat+8 at hi
  omega

/-- The scheduled native encoder preserves both reserved capacity words and
all output bytes outside the published result. -/
theorem encode_disclosures
    {items data scratch output : Region} {iOff dOff : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before actual : Cpu}
    {trace : List Rlp.Baseline.Event} {external : Nat → Memory → Memory}
    (entry : Entry target .encode
      (.encode items data scratch output iOff dOff records bytes) place authority before)
    (allowed : Preserves (place.footprint
      (.encode items data scratch output iOff dOff records bytes)) external)
    (run : target.run place authority external
      (Call.encode items data scratch output iOff dOff records bytes).instructionBound before =
        some (actual, trace)) :
    target.disclosures (.encode items data scratch output iOff dOff records bytes) before actual trace := by
  let call := Call.encode items data scratch output iOff dOff records bytes
  obtain ⟨final, _, serial, found, linked, _, result, _, _, _, _, _, _, fields⟩ := encode_scheduled entry allowed
  have eq : final = actual := congrArg Prod.fst (Option.some.inj (found.symm.trans run))
  subst actual
  have outSized : Sized before.mem.read output := entry.2.1.2
  have outFrame (a : Val) (inside : output.Contains a)
      (untouched : match rlp_encode records bytes scratch.bytes output.bytes with
       | .error _ => True
       | .ok wire => ¬ (Region.mk (output.base+8) (16+wire.size)).Contains a) :
      final.mem.read a = before.mem.read a :=
    (linked.2 a ⟨output, by simp [call, Call.mutableRegions], inside⟩).symm.trans
      (fields.outputFrame a inside untouched)
  refine ⟨result, ?_, ?_, ?_⟩
  · intro a header
    have sized : Sized before.mem.read scratch := entry.2.1.1.2.2.2
    have inside : scratch.Contains a :=
      ⟨header.1, Nat.lt_of_lt_of_le header.2 (Nat.add_le_add_left sized.2.2.1 _)⟩
    have unchanged : ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size a := by
      by_cases short : scratch.bytes < scratchSize records.size
      · rw [measureCallCutoff, if_pos short]
        rintro ⟨_, starts, ends, _⟩
        omega
      · exact writtenSlot_header_disjoint sized (Nat.le_of_not_gt short) header
    exact (linked.2 a ⟨scratch, by simp [Call.mutableRegions], inside⟩).symm.trans
      (fields.scratchFrame a inside unchanged)
  · intro a header
    have inside : output.Contains a :=
      ⟨header.1, Nat.lt_of_lt_of_le header.2 (Nat.add_le_add_left outSized.2.2.1 _)⟩
    apply outFrame a inside
    cases emitted : rlp_encode records bytes scratch.bytes output.bytes with
    | error e => trivial
    | ok wire =>
      have layout : ByteListAt final.mem.read output 24 wire := by
        exact (show status final = 0 ∧ ByteListAt final.mem.read output 24 wire from by
          simpa only [call, Call.resultAt, emitted] using result).2
      have limit := layout.1.2.2.2.1
      exact capacity_header_disjoint outSized.1 (by omega) header
  · cases emitted : rlp_encode records bytes scratch.bytes output.bytes with
    | error e => exact fun a inside => outFrame a inside (by simp only [emitted])
    | ok wire => exact fun a inside away => outFrame a inside (by simpa only [emitted] using away)

end Rlp.X86_64
