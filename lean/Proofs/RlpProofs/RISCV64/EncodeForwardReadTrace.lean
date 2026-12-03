import RlpProofs.RISCV64.EncodeForwardControl
import RlpProofs.RISCV64.EncodeBodyHistory

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Memory Region)
open Rlp.Layout Rlp.Reference
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

local notation "siteReads" sites:arg => List.flatMap MeasureEventSite.reads sites

private theorem bare_reads (offsets : List Nat) : siteReads (bareSites offsets) = [] := by
  exact List.flatMap_eq_nil_iff.mpr (encoder_bare_sites_no_reads offsets)

private theorem short_prefix_reads (mode : EncodeShortPrefix) (dest : Addr) :
    siteReads (mode.traceSites dest) = [] := by
  simp [EncodeShortPrefix.traceSites, List.flatMap_append, bare_reads]

private theorem digit_reads (stream : EncodeDigitStream) (dest : Addr) (n : Nat) :
    siteReads (stream.traceSites dest n) = [] := by
  induction n generalizing dest with
  | zero => rfl
  | succ n ih =>
    simp [EncodeDigitStream.traceSites, List.flatMap_append, bare_reads, ih]

private theorem long_prefix_reads (stream : EncodeDigitStream) (dest : Addr) (n : Nat) :
    siteReads (stream.prefixTraceSites dest n) = [] := by
  simp [EncodeDigitStream.prefixTraceSites, EncodeDigitStream.markerTraceSites,
    List.flatMap_append, bare_reads, digit_reads]

private theorem byte_width_reads (n : Nat) : siteReads (encodeByteWidthTraceSites n) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro site member
  obtain ⟨chunk, inChunks, inChunk⟩ := List.mem_flatten.mp member
  have same := List.eq_of_mem_replicate inChunks
  subst chunk
  exact encoder_bare_sites_no_reads _ _ inChunk

private theorem list_width_reads (total guess n : Nat) :
    siteReads (encodeListWidthTraceSites total guess n) = [] := by
  induction n generalizing guess with
  | zero => rfl
  | succ n ih =>
    simp only [encodeListWidthTraceSites, List.flatMap_append, bare_reads, List.nil_append]
    split
    · rfl
    · simp only [List.flatMap_append, bare_reads, List.nil_append]
      split
      · rfl
      · simp only [List.flatMap_append, bare_reads, List.nil_append, ih]

private theorem copy_reads (src dst : Addr) (n : Nat) {a : Addr}
    (member : a ∈ siteReads (encodeCopyTraceSites src dst n)) :
    ∃ i < n, a = src + BitVec.ofNat 64 i := by
  induction n generalizing src dst with
  | zero => exact False.elim (List.not_mem_nil member)
  | succ n ih =>
    simp only [encodeCopyTraceSites, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      bare_reads, List.append_nil, readSite, List.mem_append] at member
    rcases member with here | later
    · obtain ⟨j, inside, eq⟩ := List.mem_map.mp here
      have bounded : j < 1 := List.mem_range.mp inside
      have zero : j = 0 := by omega
      subst j
      exact ⟨0, by omega, eq.symm⟩
    · obtain ⟨j, inside, eq⟩ := ih (src + 1#64) (dst + 1#64) later
      exact ⟨j+1, by omega, eq.trans (encoder_byte_offset_succ _ _)⟩

private theorem finish_copy_reads (src dst : Addr) (n : Nat) {a : Addr}
    (member : a ∈ siteReads (encodeCopyFinishEvents src dst n)) :
    ∃ i < n, a = src + BitVec.ofNat 64 i := by
  simp only [encodeCopyFinishEvents, List.flatMap_append, bare_reads, List.nil_append] at member
  split at member
  · exact False.elim (List.not_mem_nil member)
  · simp only [List.flatMap_append, bare_reads, List.append_nil] at member
    exact copy_reads src dst n member

private theorem prefixed_leaf_reads (src dst : Addr) (n : Nat) {a : Addr}
    (member : a ∈ siteReads (encodeNonrawLeafTraceSites src dst n)) :
    ∃ i < n, a = src + BitVec.ofNat 64 i := by
  simp only [encodeNonrawLeafTraceSites, List.flatMap_append, bare_reads, List.nil_append] at member
  split at member
  · simp only [encodeShortBytesTraceSites, List.flatMap_append, short_prefix_reads, List.nil_append] at member
    exact finish_copy_reads src _ n member
  · simp only [encodeLongByteBranchTraceSites, encodeLongBytesTraceSites, List.flatMap_append,
      bare_reads, byte_width_reads, long_prefix_reads, List.nil_append] at member
    exact finish_copy_reads src _ n member

private theorem leaf_payload_reads (src dst : Addr) (n : Nat) (raw : Bool) {a : Addr}
    (member : a ∈ siteReads (encodeLeafAfterLoadTraceSites src dst n raw)) :
    ∃ i < n, a = src + BitVec.ofNat 64 i := by
  unfold encodeLeafAfterLoadTraceSites at member
  by_cases singleton : n = 1
  · rw [if_pos singleton, List.flatMap_append] at member
    rcases List.mem_append.mp member with check | body
    · simp [encoderSingletonCheckSites, readSite, bareSites, addressSpan] at check
      exact ⟨0, by omega, by simpa using check⟩
    · cases raw
      · exact prefixed_leaf_reads src dst n body
      · have none : siteReads (encoderSingletonEmitSites dst) = [] := rfl
        change a ∈ siteReads (encoderSingletonEmitSites dst) at body
        exact False.elim (List.not_mem_nil (none ▸ body))
  · rw [if_neg singleton] at member
    exact prefixed_leaf_reads src dst n member

private theorem list_body_reads (length dest : Addr) (payload : Nat) :
    siteReads (encodeListBodyTraceSites length dest payload) = addressSpan length 8 := by
  simp only [encodeListBodyTraceSites, List.flatMap_append]
  have loaded : siteReads (encodeListLoadTraceSites length) = addressSpan length 8 := rfl
  rw [loaded]
  split
  · rw [short_prefix_reads, List.append_nil]
  · simp only [encodeLongListBranchTraceSites, List.flatMap_append, bare_reads, list_width_reads,
      long_prefix_reads, List.append_nil]

private theorem table_word_read
    {m : Memory} {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt m items io rs) {i slot : Nat} (inside : i < rs.size) (word : slot + 8 ≤ 32)
    {a : Addr}
    (read : a ∈ addressSpan ((items.base + BitVec.ofNat 64 io) + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 slot) 8) :
    (Call.encode items data scratch out io bo rs bytes).inputReadable a := by
  obtain ⟨lane, bound, eq⟩ := List.mem_map.mp read
  rw [← eq, BitVec.add_assoc (items.base + BitVec.ofNat 64 io), ← BitVec.ofNat_add]
  exact encode_record_input_bytes table inside word (List.mem_range.mp bound)

private theorem record_trace_read
    {m : Memory} {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt m items io rs) (wire : ByteListAt m data bo bytes) (wf : WellFormed rs bytes)
    {i : Nat} (inside : i < rs.size) {a : Addr}
    (read : a ∈ siteReads (encodeIterationTraceSites items data scratch out io bo rs bytes i)) :
    let c := Call.encode items data scratch out io bo rs bytes
    c.inputReadable a ∨ encodeKnownScratch c a := by
  let c := Call.encode items data scratch out io bo rs bytes
  let recordAddr := (items.base + BitVec.ofNat 64 io) + BitVec.ofNat 64 (32 * i)
  let dst := encodeCursor out rs bytes i
  let row := recordAt rs i
  let source := (data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 row.offset
  simp only [encodeIterationTraceSites, encodeRecordTraceSites, List.flatMap_append,
    encoder_advance_no_reads, List.append_nil] at read
  change a ∈ siteReads (encoderDispatchTraceSites recordAddr) ++
    siteReads (match row.kind with
      | .bytes => encodeLeafBodyTraceSites recordAddr source dst row.length
          (isSingleLowByte (bytes.extract row.offset (row.offset + row.length)))
      | .list => encodeListBodyTraceSites (scratch.base + 8#64 + BitVec.ofNat 64 (8 * i)) dst
          (((childrenOf rs i).map (subtreeLength rs bytes)).sum)) at read
  rcases List.mem_append.mp read with dispatch | read
  · rw [encoder_dispatch_reads] at dispatch
    apply Or.inl
    exact table_word_read table inside (slot := 0) (by decide) (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using dispatch)
  · cases kind : row.kind with
    | bytes =>
      simp only [kind, encodeLeafBodyTraceSites,List.flatMap_append] at read
      have loaded : siteReads (encodeLeafLoadTraceSites recordAddr) =
          addressSpan (recordAddr + 16#64) 8 ++ addressSpan (recordAddr + 8#64) 8 := rfl
      rw [loaded] at read
      apply Or.inl
      rcases List.mem_append.mp read with fields | payload
      · rcases List.mem_append.mp fields with len | off
        · exact table_word_read table inside (slot := 16) (by decide) len
        · exact table_word_read table inside (slot := 8) (by decide) off
      · obtain ⟨j, before, eq⟩ := leaf_payload_reads source dst row.length _ payload
        have bound := (wf.record i inside).2.2
        change (match row.kind with
          | .bytes => row.items = 1 ∧ row.offset + row.length ≤ bytes.size
          | .list => Partition rs (i+1) (i+row.items)) at bound
        rw [kind] at bound
        have room : row.offset + j < bytes.size := by have := bound.2; omega
        rw [eq]
        change c.inputReadable (((data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 row.offset) + BitVec.ofNat 64 j)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact encode_payload_input_byte wire room
    | list =>
      simp only [kind, list_body_reads] at read
      obtain ⟨lane, inWord, eq⟩ := List.mem_map.mp read
      apply Or.inr
      rw [← eq]
      change encodeKnownScratch c ((scratch.base + 8#64 + BitVec.ofNat 64 (8 * i)) + BitVec.ofNat 64 lane)
      rw [BitVec.add_assoc scratch.base, ← BitVec.ofNat_add]
      exact encode_record_scratch_byte inside (List.mem_range.mp inWord)

theorem encode_forward_trace_readable
    {m : Memory} {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt m items io rs) (wire : ByteListAt m data bo bytes) (wf : WellFormed rs bytes)
    {a : Addr} (read : a ∈ (encodeForwardTraceSites items data scratch out io bo rs bytes).flatMap MeasureEventSite.reads) :
    let c := Call.encode items data scratch out io bo rs bytes
    c.inputReadable a ∨ encodeKnownScratch c a := by
  simp only [encodeForwardTraceSites, List.flatMap_append, encoder_terminal_no_reads, List.append_nil] at read
  have traversal (i n : Nat) (bound : i + n ≤ rs.size)
      (here : a ∈ siteReads (encodeTraversalTraceSites (encodeIterationTraceSites items data scratch out io bo rs bytes) i n)) :
      (Call.encode items data scratch out io bo rs bytes).inputReadable a ∨
        encodeKnownScratch (.encode items data scratch out io bo rs bytes) a := by
    induction n generalizing i with
    | zero => exact False.elim (List.not_mem_nil here)
    | succ n ih =>
      simp only [encodeTraversalTraceSites, List.flatMap_append] at here
      rcases List.mem_append.mp here with first | tail
      · exact record_trace_read table wire wf (by omega) first
      · exact ih (i+1) (by omega) tail
  exact traversal 0 rs.size (by simp) read

/-- Reads of the actual forward block use declared caller inputs or
the fixed length words produced by the preceding measure routine. -/
theorem encode_forward_trace_history
    {m : Memory} {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt m items io rs) (wire : ByteListAt m data bo bytes) (wf : WellFormed rs bytes)
    {p : Rlp.Baseline.Placement} {rows : List (Crypto.RISCV64.CPU × Op)}
    (trace : blockObservations rows =
      (encodeForwardTraceSites items data scratch out io bo rs bytes).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base))) :
    let c := Call.encode items data scratch out io bo rs bytes
    EncoderReads c p (encodeKnownScratch c) rows := by
  apply EncoderReads.from_blocks trace
  intro site selected a read
  have source := encode_forward_trace_readable table wire wf (List.mem_flatMap.mpr ⟨site, selected, read⟩)
  exact source.imp_right (fun known => .inr (.inr known))

#print axioms encode_forward_trace_readable
#print axioms encode_forward_trace_history

end Rlp.RISCV64
