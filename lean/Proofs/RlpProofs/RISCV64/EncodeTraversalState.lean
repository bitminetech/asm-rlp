import RlpProofs.RISCV64.EncodeRecordStep
import RlpProofs.LayoutTransport
import RlpProofs.EncodeWorkBound

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Reference Rlp.Layout

def encodeCursor (out : Region) (rs : Array Record) (bytes : ByteArray) (i : Nat) : Addr :=
  out.base + BitVec.ofNat 64 (24 + (wireSpan (wirePiece rs bytes) 0 i).size)

def encodeIterationTraceSites (items data scratch out : Region) (io bo : Nat) (rs : Array Record)
    (bytes : ByteArray) (i : Nat) : List MeasureEventSite :=
  encodeRecordTraceSites (items.base + BitVec.ofNat 64 io) (data.base + BitVec.ofNat 64 bo)
    scratch.base (encodeCursor out rs bytes i) rs bytes i ++ encoderAdvanceTraceSites

structure EncodeLoopState (p : Placement) (initial : CPU) (items data scratch out : Region)
    (io bo : Nat) (rs : Array Record) (bytes : ByteArray) (i : Nat) (s : CPU) : Prop where
  pc : s.pc = Routine.encode.address p.code.base + 0x58#64
  index : s.reg 12#5 = BitVec.ofNat 64 i
  count : s.reg 11#5 = BitVec.ofNat 64 rs.size
  cursor : s.reg 10#5 = encodeCursor out rs bytes i
  itemsPtr : s.reg 9#5 = items.base + BitVec.ofNat 64 io
  dataPtr : s.reg 18#5 = data.base + BitVec.ofNat 64 bo
  scratchPtr : s.reg 19#5 = scratch.base + 8#64
  itemsAt : ItemsAt s.mem.read8 items io rs
  bytesAt : ByteListAt s.mem.read8 data bo bytes
  lengths : MeasuredSuffix s scratch.base rs bytes 0
  frame : ∀ r ∈ calleeSaved, s.reg r = initial.reg r

private theorem encode_cursor_step (out : Region) (rs : Array Record) (bytes : ByteArray) (i : Nat) :
    encodeCursor out rs bytes i + BitVec.ofNat 64 (wirePiece rs bytes i).size =
      encodeCursor out rs bytes (i+1) := by
  rw [encodeCursor,encodeCursor,wireSpan_next,BitVec.add_assoc,← BitVec.ofNat_add,
    ByteArray.size_append,Nat.zero_add,Nat.add_assoc]

private theorem encode_row_spans {rs : Array Record} {bytes : ByteArray} {i : Nat} (inside : i < rs.size) :
    (wireSpan (wirePiece rs bytes) 0 i).size + (wirePiece rs bytes i).size ≤
      (wireSpan (wirePiece rs bytes) 0 rs.size).size := by
  have steps := wireSpan_prefix_size (wirePiece rs bytes) 0 (i+1) rs.size (by omega)
  rwa [wireSpan_next,ByteArray.size_append,Nat.zero_add] at steps

private theorem written_row_lane {out : Region} {rs : Array Record} {bytes : ByteArray} {i lane : Nat}
    (valid : out.Valid) (placed : 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size ≤ out.bytes)
    (inside : i < rs.size) (laneFits : lane < (wirePiece rs bytes i).size) :
    out.Contains (encodeCursor out rs bytes i + BitVec.ofNat 64 lane) := by
  have span := encode_row_spans inside (bytes := bytes)
  rw [encodeCursor,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset out valid _ (by omega)

private theorem length_word_preserved {before after : CPU} {scratch : Region}
    {rs : Array Record} {bytes : ByteArray}
    (valid : scratch.Valid) (room : scratchSize rs.size ≤ scratch.bytes)
    (same : RegionAgrees scratch before.mem.read8 after.mem.read8)
    (all : MeasuredSuffix before scratch.base rs bytes 0) :
    MeasuredSuffix after scratch.base rs bytes 0 := by
  intro i lower upper
  obtain ⟨fits,old⟩ := all i lower upper
  refine ⟨fits,fun lane => ?_⟩
  have allowed := caller_region_contains_offset scratch valid (8 + 8 * i + lane.val) (by
    unfold scratchSize at room
    omega)
  exact (same _ allowed).symm.trans (old lane)

theorem encode_one_record {p : Placement} {init s : CPU} {items data scratch out : Region}
    {io bo i : Nat} {rs : Array Record} {bytes : ByteArray}
    (wf : WellFormed rs bytes) (inside : i < rs.size)
    (ready : EncodeLoopState p init items data scratch out io bo rs bytes i s)
    (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0)
    (scratchRoom : scratchSize rs.size ≤ scratch.bytes)
    (outputValid : out.Valid)
    (fits : 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size < wordLimit)
    (room : 24 + (wireSpan (wirePiece rs bytes) 0 rs.size).size ≤ out.bytes)
    (itemsOut : out.Disjoint items) (dataOut : out.Disjoint data) (scratchOut : out.Disjoint scratch) :
    let c := Call.encode items data scratch out io bo rs bytes
    ∃ rows next, ControlPath .encode p.code.base s rows next ∧
      rows.length ≤ 130 + 6 * recordCopyBytes (recordAt rs i) ∧ AuthorizedRows c p rows ∧
      EncodeLoopState p init items data scratch out io bo rs bytes (i+1) next ∧
      next.reg 10#5 = s.reg 10#5 + BitVec.ofNat 64 (wirePiece rs bytes i).size ∧
      EncodePieceMemory (s.reg 10#5) s.mem next.mem (wirePiece rs bytes i) ∧
      blockObservations rows = (encodeIterationTraceSites items data scratch out io bo rs bytes i).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
  let call := Call.encode items data scratch out io bo rs bytes
  have prefixSpan := encode_row_spans inside (bytes := bytes)
  have destScope (j : Nat) (inPiece : j < (wirePiece rs bytes i).size) :
      AccessAuthorized call p (.write (s.reg 10#5 + BitVec.ofNat 64 j) .byte) := by
    rw [ready.cursor, encodeCursor, BitVec.add_assoc,← BitVec.ofNat_add]
    have inBuffer : 24 + (wireSpan (wirePiece rs bytes) 0 i).size + j + 1 ≤ out.bytes := by omega
    exact encoder_mutable_write (buffer := out) (width := .byte)
      (by simp [call,Call.mutableRegions]) outputValid inBuffer (Nat.mod_one _)
  have distinct (j : Nat) (inData : j < bytes.size) (k : Nat) (inPiece : k < (wirePiece rs bytes i).size) :
      (data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 j ≠ s.reg 10#5 + BitVec.ofNat 64 k := by
    have lanes := ready.bytesAt.1.2.2.2.1
    have source : data.Contains ((data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 j) := by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset data ready.bytesAt.1.1.1 _ (by omega)
    intro changed
    have output : out.Contains (s.reg 10#5 + BitVec.ofNat 64 k) := by
      rw [ready.cursor]
      exact written_row_lane outputValid room inside inPiece
    exact dataOut _ ⟨by rw [changed]; exact output,source⟩
  obtain ⟨piece⟩ := encode_record_step s wf inside ready.pc ready.index ready.count ready.itemsPtr
    ready.dataPtr ready.scratchPtr ready.itemsAt ready.bytesAt (ready.lengths i (by omega) inside)
    scratchValid scratchAligned scratchRoom (by omega) destScope distinct
  obtain ⟨rows,next,trace,work,scope,pc,index,cursor,output,unmodified,rowsAt⟩ := piece.advance
  have transport (r : Region) (disjoint : out.Disjoint r) :
      RegionAgrees r s.mem.read8 next.mem.read8 := by
    intro a within
    have cell := output.preserves a (fun j hj equal => by
      rw [ready.cursor] at equal
      exact disjoint a ⟨by rw [equal]; exact written_row_lane outputValid room inside hj,within⟩)
    exact read8_of_cell _ cell.symm
  have stable (r : Reg) (saved : r ∈ calleeSaved) :
      next.reg r = init.reg r := by
    apply Eq.trans _ (ready.frame r saved)
    apply unmodified
    have check : calleeSaved.all (fun r =>
      decide (r ∉ [5#5,6#5,7#5,10#5,12#5,13#5,14#5,15#5,28#5,29#5,30#5])) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp check r saved)
  have traces : blockObservations rows =
      (encodeIterationTraceSites items data scratch out io bo rs bytes i).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base)) := by
    rw [rowsAt,encodeIterationTraceSites,← ready.cursor]
    simpa only [blockObservations,List.map_append] using
      congrArg₂ List.append piece.trace (encode_advance_trace piece.final piece.exits)
  refine ⟨rows,next,trace,by omega,scope,?_,cursor,output,traces⟩
  refine {
    pc := pc
    index := ?_
    count := (unmodified _ (by decide)).trans ready.count
    cursor := ?_
    itemsPtr := (unmodified _ (by decide)).trans ready.itemsPtr
    dataPtr := (unmodified _ (by decide)).trans ready.dataPtr
    scratchPtr := (unmodified _ (by decide)).trans ready.scratchPtr
    itemsAt := ready.itemsAt.transport (transport items itemsOut)
    bytesAt := ready.bytesAt.transport (transport data dataOut)
    lengths := length_word_preserved scratchValid scratchRoom (transport scratch scratchOut) ready.lengths
    frame := stable }
  · rw [index,ready.index,BitVec.ofNat_add]
  · rw [cursor,ready.cursor,encode_cursor_step]

#print axioms encode_one_record

end Rlp.RISCV64
