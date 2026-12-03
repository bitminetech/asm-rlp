import RlpProofs.X86_64.MeasureRecord
import RlpProofs.MeasureWrittenRange

namespace Rlp.X86_64

open X86 Rlp.Layout Rlp.Reference

/-- Bytes borrowed at the reverse-loop boundary from the input tables and
the caller's return slot. Scratch words become readable through retirement. -/
def measureBodyReadable (items data stack : Val) (count dataLength : Nat) (address : Val) : Prop :=
  (∃ i, i < count ∧ ∃ lane, lane < 32 ∧
    address = items + BitVec.ofNat 64 (32 * i + lane)) ∨
  (∃ i, i < dataLength ∧ address = data + BitVec.ofNat 64 i) ∨
  address ∈ (Access.mk .read stack 8).addresses

theorem readAccess_lane {base address : Val} {width : Nat}
    (inside : address ∈ (Access.mk .read base width).addresses) :
    ∃ lane, lane < width ∧ address = base + BitVec.ofNat 64 lane := by
  obtain ⟨lane, range, eq⟩ := List.mem_map.mp inside
  exact ⟨lane, List.mem_range.mp range, eq.symm⟩

private theorem item_address {items data stack address : Val} {count dataLength index field : Nat}
    (inside : index < count) (fieldBound : field + 8 ≤ 32)
    (read : address ∈ (Access.mk .read (items + BitVec.ofNat 64 (32 * index + field)) 8).addresses) :
    measureBodyReadable items data stack count dataLength address := by
  obtain ⟨lane, size, rfl⟩ := readAccess_lane read
  exact .inl ⟨index, inside, field + lane, by omega,
    by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]⟩

theorem child_reads_initialized {items data scratch stack : Val} {records : Array Record}
    {bytes : ByteArray} {first stop current : Nat}
    (lower : current ≤ first) (upper : stop ≤ records.size)
    {address : Val}
    (read : address ∈ childReadAddresses items (scratch + 8) records first stop) :
    measureBodyReadable items data stack records.size bytes.size address ∨
      writtenSlotRange scratch current records.size address := by
  obtain ⟨child, belongs, read⟩ := List.mem_flatMap.mp read
  have bounds := childIndices_bounds records first stop child belongs
  rcases List.mem_append.mp read with scratchRead | countRead
  · obtain ⟨lane, width, rfl⟩ := readAccess_lane scratchRead
    refine .inr ⟨child, by omega, by omega, lane, width, ?_⟩
    change scratch + BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * child) + BitVec.ofNat 64 lane = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  · apply Or.inl
    apply item_address (index := child) (field := 24) (by omega) (by decide)
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using countRead

theorem record_reads_initialized {items data scratch stack : Val} {records : Array Record}
    {bytes : ByteArray} {index : Nat}
    (wf : WellFormed records bytes) (within : index < records.size)
    {address : Val}
    (read : address ∈ recordReadAddresses (items + BitVec.ofNat 64 (32 * index)) items data
        (scratch + 8) records index) :
    measureBodyReadable items data stack records.size bytes.size address ∨
      writtenSlotRange scratch (index + 1) records.size address := by
  let record := recordAt records index
  have field {off : Nat} (small : off + 8 ≤ 32)
      (touch : address ∈ (Access.mk .read (items + BitVec.ofNat 64 (32 * index + off)) 8).addresses) :
      measureBodyReadable items data stack records.size bytes.size address :=
    item_address within small touch
  rcases List.mem_append.mp read with kindRead | other
  · exact .inl (field (off := 0) (by decide) kindRead)
  unfold recordBodyReadAddresses at other
  change address ∈ (if record.kind = .bytes then _ else _) at other
  by_cases leaf : record.kind = .bytes
  · rw [if_pos leaf] at other
    rcases List.mem_append.mp other with lengthRead | probe
    · apply Or.inl
      apply field (off := 16) (by decide)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using lengthRead
    change address ∈ leafProbeReads _ _ record.length record.offset at probe
    unfold leafProbeReads at probe
    by_cases singleton : record.length = 1
    · rw [if_pos singleton] at probe
      rcases List.mem_append.mp probe with offsetRead | sample
      · apply Or.inl
        apply field (off := 8) (by decide)
        simpa only [BitVec.ofNat_add, BitVec.add_assoc] using offsetRead
      · obtain ⟨lane, small, atAddr⟩ := readAccess_lane sample
        have zero : lane = 0 := by omega
        have bounds := (wf.record index within).2.2
        have kind : (recordAt records index).kind = .bytes := leaf
        rw [kind] at bounds
        have reach : record.offset + record.length ≤ bytes.size := bounds.2
        rw [singleton] at reach
        refine .inl (.inr (.inl ⟨record.offset, by omega, ?_⟩))
        subst lane
        simpa using atAddr
    · exact False.elim (List.not_mem_nil (by simpa only [if_neg singleton] using probe))
  · rw [if_neg leaf] at other
    rcases List.mem_append.mp other with countRead | childRead
    · apply Or.inl
      apply field (off := 24) (by decide)
      simpa only [BitVec.ofNat_add, BitVec.add_assoc] using countRead
    · exact child_reads_initialized (Nat.le_refl _) (wf.record index within).2.1 childRead

end Rlp.X86_64
