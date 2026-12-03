import RlpProofs.X86_64.EncodeTraceRanges

namespace Rlp.X86_64

open X86 Rlp.Reference Rlp.Layout
open EthLib.Base.ByteOrder EthLib.Serialization.Rlp

private theorem prefix_scope (base dest : Val) {n : Nat} (fits : n < wordLimit) :
    TraceRanges (fun _ => False) (copiedRange dest (HeaderDigitRoute.bytes.prefix n).size)
      (leafPrefixShape base dest n) := by
  unfold leafPrefixShape
  apply TraceRanges.append
  · apply TraceRanges.of_eq <;> rfl
  · rw [bytes_prefix_size fits]
    by_cases short : n < 56
    · rw [if_pos short, if_pos short]
      exact short_prefix_ranges .bytes base dest
    · rw [if_neg short, if_neg short]
      exact (TraceRanges.of_eq (events := longBytesWidthShape base (BitVec.ofNat 64 n)) rfl rfl).append
        (long_prefix_ranges .bytes base dest n)

private theorem leaf_regular_ranges (base source dest : Val) {n : Nat} (fits : n < wordLimit) :
    TraceRanges (copiedRange source n) (copiedRange dest ((HeaderDigitRoute.bytes.prefix n).size+n))
      (encodeLeafRegularShape base source dest n) := by
  unfold encodeLeafRegularShape
  apply TraceRanges.append
  · exact (prefix_scope base dest fits).weaken (fun _ h => False.elim h)
      (fun a ⟨i, hi, eq⟩ => ⟨i, by omega, eq⟩)
  · refine ⟨fun _ included => copy_shape_read_range included, ?_⟩
    intro a included
    obtain ⟨i, hi, eq⟩ := copy_shape_write_range included
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
    exact ⟨(HeaderDigitRoute.bytes.prefix n).size+i, by omega, eq⟩

theorem leaf_singleton_ranges (base source dest : Val) (low : Bool) :
    TraceRanges (copiedRange source 1) (copiedRange dest 1) (singletonShape base source dest low) := by
  constructor
  · intro a h
    have found : a = source := by
      cases low <;>
        simpa [singletonShape, singletonSampleShape, byteEmitShape, traceReads, traceMark, Event.public,
          Access.addresses] using h
    exact ⟨0, by decide, by simpa using found⟩
  · intro a h
    have found : a = dest := by
      cases low <;>
        simpa [singletonShape, singletonSampleShape, byteEmitShape, traceWrites, traceMark, Event.public,
          Access.addresses] using h
    exact ⟨0, by decide, by simpa using found⟩

private theorem leaf_regular_wire_size {payload : ByteArray} (fits : payload.size < wordLimit)
    (ordinary : isSingleLowByte payload = false) :
    ((encodeBytes payload).toOption.getD ByteArray.empty).size =
      (HeaderDigitRoute.bytes.prefix payload.size).size + payload.size := by
  unfold encodeBytes HeaderDigitRoute.prefix lengthPrefix
  simp only [HeaderDigitRoute.kind, ordinary, Bool.false_eq_true, if_false]
  split <;>
    simp [if_pos (show payload.size < 2^64 from fits), Except.toOption, Except.bind, Except.pure,
      Bind.bind, Pure.pure, ByteArray.size_append]

theorem leaf_body_ranges (base source dest : Val) {payload : ByteArray} (fits : payload.size < wordLimit) :
    TraceRanges (copiedRange source payload.size)
      (copiedRange dest ((encodeBytes payload).toOption.getD ByteArray.empty).size)
      (leafBodyShape base source dest payload.size (isSingleLowByte payload)) := by
  unfold leafBodyShape
  by_cases one : payload.size = 1
  · rw [if_pos one]
    cases isSingle : isSingleLowByte payload
    · simp only [Bool.false_eq_true, if_false]
      apply TraceRanges.append
      · refine (leaf_singleton_ranges base source dest false).weaken (fun a h => one.symm ▸ h) ?_
        intro a ⟨i, hi, eq⟩
        rw [leaf_regular_wire_size fits isSingle]
        exact ⟨i, by omega, eq⟩
      · rw [leaf_regular_wire_size fits isSingle]
        exact leaf_regular_ranges base source dest fits
    · simp only [if_pos rfl, List.append_nil]
      have nativeSize : ((encodeBytes payload).toOption.getD ByteArray.empty).size = 1 := by
        simp [encodeBytes, isSingle, Except.toOption, Option.getD, one]
      rw [nativeSize, one]
      exact leaf_singleton_ranges base source dest true
  · rw [if_neg one]
    have regular : isSingleLowByte payload = false := by simp [isSingleLowByte, one]
    rw [leaf_regular_wire_size fits regular]
    exact leaf_regular_ranges base source dest fits

private theorem infer_ranges (base : Val) (total guess : Nat) :
    TraceRanges (fun _ => False) (fun _ => False) (inferListShape base total guess) := by
  rw [inferListShape]
  apply TraceRanges.append (TraceRanges.of_eq rfl rfl)
  by_cases max : 8 ≤ guess
  · rw [if_pos max]
    exact TraceRanges.of_eq rfl rfl
  · rw [if_neg max]
    apply TraceRanges.append (TraceRanges.of_eq rfl rfl)
    split
    · exact TraceRanges.of_eq rfl rfl
    · exact (TraceRanges.of_eq rfl rfl).append (infer_ranges base total (guess+1))
termination_by 8-guess
decreasing_by omega

theorem list_piece_ranges (base slot dest : Val) {rs : Array Record} {data : ByteArray} {i : Nat}
    (inside : i < rs.size) (kind : (recordAt rs i).kind = .list) (fits : subtreeLength rs data i < wordLimit) :
    TraceRanges (copiedRange slot 8) (copiedRange dest (wirePiece rs data i).size)
      (listPieceShape base slot dest (subtreeLength rs data i)) := by
  let total := subtreeLength rs data i
  obtain ⟨positive, payloadFits, shortIff, widthEq, pieceEq⟩ := list_header_operands inside kind fits
  unfold listPieceShape
  apply TraceRanges.append
  · refine ⟨?_, by simp [listSelectShape, traceWrites, traceMark, Event.public]⟩
    intro a h
    have lane : a ∈ (Access.mk .read slot 8).addresses := by simpa [listSelectShape, traceReads, traceMark, Event.public] using h
    exact lanes_of_addresses lane
  · by_cases small : total ≤ 56
    · rw [if_pos small]
      have pieceSize : (wirePiece rs data i).size = 1 := by
        rw [pieceEq, if_pos small, short_list_byte positive small]
        rfl
      rw [pieceSize]
      exact (short_prefix_ranges .list base dest).weaken (fun _ h => False.elim h) (fun _ h => h)
    · rw [if_neg small]
      let payload := total - 1 - inferLengthWidth total 1
      rw [if_neg small] at pieceEq payloadFits shortIff
      have large : 56 ≤ payload := Nat.le_of_not_gt (fun h => small (shortIff.mpr h))
      have pieceSize : (wirePiece rs data i).size = 1+byteLength payload := by
        rw [pieceEq]
        unfold lengthPrefix
        rw [if_neg (show ¬payload < 56 by omega), if_pos (show payload < 2^64 from payloadFits)]
        change (⟨#[_]⟩ ++ bigEndian payload : ByteArray).size = _
        rw [ByteArray.size_append]
        change 1 + (toBE (byteLength payload) payload).toArray.size = _
        simp
      rw [pieceSize]
      unfold listLongShape
      rw [List.append_assoc]
      apply TraceRanges.append (TraceRanges.of_eq rfl rfl)
      apply TraceRanges.append ((infer_ranges base total 1).weaken (fun _ h => False.elim h) (fun _ h => False.elim h))
      exact (long_prefix_ranges .list base dest payload).weaken (fun _ h => False.elim h) (fun _ h => h)

end Rlp.X86_64
