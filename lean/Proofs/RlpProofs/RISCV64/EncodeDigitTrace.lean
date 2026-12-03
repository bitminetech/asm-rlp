import RlpProofs.RISCV64.EncodeDigitOperands
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Instruction)
open Rlp.Baseline (Event)

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

def EncodeDigitStream.traceSites (stream : EncodeDigitStream) (dest : Addr) : Nat → List MeasureEventSite
  | 0 => []
  | n + 1 => bareSites [stream.offset,stream.offset + 2] ++
    [⟨stream.offset + 6,[],addressSpan dest 1⟩] ++
    bareSites [stream.offset + 10,stream.offset + 12] ++ stream.traceSites (dest + 1#64) n

theorem EncodeDigitStream.unit_trace (stream : EncodeDigitStream) (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset) :
    blockObservations (positionRows s stream.sites) =
      (stream.traceSites (s.reg 10#5) 1).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  let first := stream.sites[0]'(by cases stream <;> decide)
  let second := stream.sites[1]'(by cases stream <;> decide)
  let store := stream.sites[2]'(by cases stream <;> decide)
  let advance := stream.sites[3]'(by cases stream <;> decide)
  let branch := stream.sites[4]'(by cases stream <;> decide)
  let s1 := first.2.step s
  let s2 := second.2.step s1
  let s3 := store.2.step s2
  let s4 := advance.2.step s3
  have noSecond : (10#5 : Reg) ∉ encodeWrites second.2 := by
    cases stream <;> change (10#5 : Reg) ∉ [5#5] <;> decide
  have noFirst : (10#5 : Reg) ∉ encodeWrites first.2 := by
    cases stream
    · change (10#5 : Reg) ∉ [28#5]; decide
    · change (10#5 : Reg) ∉ [29#5]; decide
  have dest : s2.reg 10#5 = s.reg 10#5 :=
    (encode_frame_op second.2 s1 _ noSecond).trans
      (encode_frame_op first.2 s _ noFirst)
  have seq1 : s1.pc = s.pc + 2#64 := by cases stream <;> rfl
  have seq2 : s2.pc = s1.pc + 4#64 := by cases stream <;> rfl
  have seq3 : s3.pc = s2.pc + 4#64 := by cases stream <;> rfl
  have seq4 : s4.pc = s3.pc + 2#64 := by cases stream <;> rfl
  have steps : positionRows s stream.sites = [(s,first.2),(s1,second.2),(s2,store.2),(s3,advance.2),(s4,branch.2)] := by
    cases stream <;> rfl
  have quiet (state : CPU) (op : Op) (h : encoderFetchOnly op = true) :
      stripEvent (observation op state) =
      { pc := state.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    simp only [stripEvent,observation,encoder_fetch_only_access _ _ h,List.flatMap_cons,List.flatMap_nil,List.nil_append]
  have writes : store.2.accesses s2 = [.fetch s2.pc 4,.write (s2.reg 10#5 + 0#64) .byte] := by
    cases stream <;> rfl
  have stored : stripEvent (observation store.2 s2) =
      { pc := s2.pc, fetched := [], reads := [], writes := addressSpan (s.reg 10#5) 1, sp := 0#64 } := by
    simp only [stripEvent,observation,writes,List.flatMap_cons,List.flatMap_nil,List.nil_append,List.append_nil,
      dest,BitVec.add_zero,Crypto.RISCV64.Width.bytes]
  rw [steps]
  simp only [blockObservations,List.map_cons,List.map_nil,stored,
    quiet s first.2 (by cases stream <;> rfl),quiet s1 second.2 (by cases stream <;> rfl),
    quiet s3 advance.2 (by cases stream <;> rfl),quiet s4 branch.2 (by cases stream <;> rfl),
    seq4,seq3,seq2,seq1,pc,BitVec.add_assoc]
  cases stream <;> rfl

theorem EncodeDigitStream.loop_trace (stream : EncodeDigitStream) (n : Nat) (s : CPU)
    {base : Addr} {value : Nat} (maximum : n ≤ 8) (fit : value < 2^64)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8 * n))
    (pc : s.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset) :
    blockObservations (stream.rows n s) =
      (stream.traceSites (s.reg 10#5) n).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let next := stream.runUnit s
    obtain ⟨nextPC,left,same,ptr,_⟩ := stream.unit_effect s fit (show n < 8 by omega) input amount
    have head := stream.unit_trace s pc
    have recurse : blockObservations (stream.rows n next) =
        (stream.traceSites (s.reg 10#5 + 1#64) n).map (MeasureEventSite.atBase (Routine.encode.address base)) := by
      by_cases last : n = 0
      · subst n
        rfl
      · have again : next.pc = Routine.encode.address base + BitVec.ofNat 64 stream.offset := by
          change (stream.runUnit s).pc = _
          rw [nextPC,if_neg last,BitVec.add_zero,pc]
        have actual := ih next (by omega) (same.trans input) left again
        have updated : next.reg 10#5 = s.reg 10#5 + 1#64 := ptr
        rwa [updated] at actual
    simp only [EncodeDigitStream.rows,blockObservations,List.map_append] at head recurse ⊢
    rw [head,recurse]
    simp only [EncodeDigitStream.traceSites,List.map_append,List.append_nil,List.append_assoc]

#print axioms EncodeDigitStream.loop_trace

end Rlp.RISCV64
