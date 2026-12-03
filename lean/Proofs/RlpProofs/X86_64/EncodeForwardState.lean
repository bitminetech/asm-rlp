import RlpProofs.X86_64.EncodeRecordPiece
import RlpProofs.X86_64.EncodeAdvance

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Reference Rlp.Layout

def encodedLength (records : Array Record) (data : ByteArray) (count : Nat) : Nat :=
  (wireSpan (wirePiece records data) 0 count).size

theorem encodedLength_next (records : Array Record) (data : ByteArray) (count : Nat) :
    encodedLength records data (count+1) = encodedLength records data count + (wirePiece records data count).size := by
  unfold encodedLength
  rw [wireSpan_next, ByteArray.size_append, Nat.zero_add]

theorem encodedLength_le {records : Array Record} {data : ByteArray} {first last : Nat}
    (inside : first ≤ last) : encodedLength records data first ≤ encodedLength records data last := by
  have sum : first + (last-first) = last := by omega
  unfold encodedLength
  rw [← sum, wireSpan_append, ByteArray.size_append]
  omega

structure ForwardLayout (code output : Region) (authority : Authority) (records : Array Record)
    (data : ByteArray) (table input scratch : Val) (initial : Mem) : Prop where
  wellFormed : WellFormed records data
  codeValid : code.Valid
  codeFits : image.size ≤ code.bytes
  countFits : records.size < wordLimit
  fits : 24 + encodedLength records data records.size < wordLimit
  canonicalPC : ∀ off < image.size, canonical (code.base + BitVec.ofNat 64 off) = true
  exec : ∀ a, code.Contains a → authority.executable a
  row : ∀ i < records.size, RecordAt initial.read table (32*i) (recordAt records i)
  slot : ∀ i < records.size, WordAt initial.read scratch (8*i) (subtreeLength records data i)
  bytes : BytesAt initial.read input 0 data
  readTable : ∀ i < 32*records.size, authority.readable (table + BitVec.ofNat 64 i)
  readScratch : ∀ i < 8*records.size, authority.readable (scratch + BitVec.ofNat 64 i)
  readData : ∀ i < data.size, authority.readable (input + BitVec.ofNat 64 i)
  writeOutput : ∀ j < encodedLength records data records.size,
    authority.writable (output.base + BitVec.ofNat 64 (24+j))
  outputOutside : ∀ j < encodedLength records data records.size,
    ¬code.Contains (output.base + BitVec.ofNat 64 (24+j))
  keepTable : ∀ i < 32*records.size, ∀ j < encodedLength records data records.size,
    table + BitVec.ofNat 64 i ≠ output.base + BitVec.ofNat 64 (24+j)
  keepScratch : ∀ i < 8*records.size, ∀ j < encodedLength records data records.size,
    scratch + BitVec.ofNat 64 i ≠ output.base + BitVec.ofNat 64 (24+j)
  keepInput : ∀ i < data.size, ∀ j < encodedLength records data records.size,
    input + BitVec.ofNat 64 i ≠ output.base + BitVec.ofNat 64 (24+j)

structure ForwardCursor (code output : Region) (records : Array Record) (data : ByteArray)
    (table input scratch stack : Val) (initial : Cpu) (i : Nat) (state : Cpu) : Prop where
  table : state.regs.get .r12 = table
  input : state.regs.get .rbx = input
  scratch : state.regs.get .rbp = scratch
  stack : state.regs.get .rsp = stack
  index : state.regs.get .r15 = BitVec.ofNat 64 i
  count : state.regs.get .r13 = BitVec.ofNat 64 records.size
  dest : state.regs.get .r14 = output.base + BitVec.ofNat 64 (24 + encodedLength records data i)
  direction : state.flags.df = initial.flags.df
  live : state.ms = none
  loaded : ImageLoaded code.base state.mem
  emitted : EncodedPrefix initial.mem.read state.mem.read output records data i

theorem ForwardLayout.fetch {code output : Region} {authority : Authority} {records : Array Record}
    {data : ByteArray} {table input scratch : Val} {initial : Mem}
    (layout : ForwardLayout code output authority records data table input scratch initial)
    {off n : Nat} (range : off+n ≤ image.size) :
    permits authority ⟨.fetch, code.base + BitVec.ofNat 64 off, n⟩ = true := by
  apply permits_of_lanes
  intro i lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact layout.exec _ (code_address layout.codeValid (by have := layout.codeFits; omega))

theorem ForwardLayout.window {code output : Region} {authority : Authority} {records : Array Record}
    {data : ByteArray} {table input scratch : Val} {initial : Mem}
    (_ : ForwardLayout code output authority records data table input scratch initial)
    {i j : Nat} (inside : i < records.size) (lane : j < (wirePiece records data i).size) :
    encodedLength records data i + j < encodedLength records data records.size := by
  have next := encodedLength_next records data i
  have later := encodedLength_le (records := records) (data := data) (show i+1 ≤ records.size by omega)
  omega

theorem ForwardLayout.tables {code output : Region} {authority : Authority} {records : Array Record}
    {data : ByteArray} {table input scratch stack : Val} {initial state : Cpu} {i : Nat}
    (layout : ForwardLayout code output authority records data table input scratch initial.mem)
    (cursor : ForwardCursor code output records data table input scratch stack initial i state)
    (inside : i < records.size) :
    RecordAt state.mem.read table (32*i) (recordAt records i) ∧
    WordAt state.mem.read scratch (8*i) (subtreeLength records data i) ∧
    BytesAt state.mem.read input 0 data := by
  have limit := encodedLength_le (records := records) (data := data) cursor.emitted.inside
  have word {base : Val} {off value : Nat} (old : WordAt initial.mem.read base off value)
      (away : ∀ k < 8, ∀ j < encodedLength records data records.size,
        base + BitVec.ofNat 64 (off+k) ≠ output.base + BitVec.ofNat 64 (24+j)) :
      WordAt state.mem.read base off value := by
    refine ⟨old.1, fun k => ?_⟩
    exact (cursor.emitted.retained _ (fun j hj => away k.val k.isLt j (by
      change j < encodedLength records data i at hj
      omega))).trans (old.2 k)
  obtain ⟨kind, offset, length, items⟩ := layout.row i inside
  refine ⟨⟨word kind ?_, word offset ?_, word length ?_, word items ?_⟩, word (layout.slot i inside) ?_, ?_⟩
  · intro k hk j hj
    exact layout.keepTable _ (by omega) _ hj
  · intro k hk j hj
    exact layout.keepTable _ (by omega) _ hj
  · intro k hk j hj
    exact layout.keepTable _ (by omega) _ hj
  · intro k hk j hj
    exact layout.keepTable _ (by omega) _ hj
  · intro k hk j hj
    exact layout.keepScratch _ (by omega) _ hj
  · intro j
    rw [Nat.zero_add]
    refine (cursor.emitted.retained _ (fun k hk => layout.keepInput j.val j.isLt k ?_)).trans ?_
    · change k < encodedLength records data i at hk
      omega
    · simpa only [Nat.zero_add] using layout.bytes j

end Rlp.X86_64
