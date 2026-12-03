import RlpProofs.RISCV64.EncodeDigitFrame
import RlpProofs.RISCV64.EncodeFetchOnly

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Layout (Call)
open Rlp.Baseline (Placement)

theorem EncodeDigitStream.unit_operands (stream : EncodeDigitStream) (s : CPU) {c : Call} {p : Placement}
    (output : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    AuthorizedRows c p (positionRows s stream.sites) := by
  let lead := stream.sites.take 2
  let state := applySites s lead
  let store := stream.sites[2]'(by cases stream <;> decide)
  let tail := stream.sites.drop 3
  have dest : state.reg 10#5 = s.reg 10#5 := by
    apply encode_frame_rows
    have checked : lead.all (fun row => decide ((10#5 : Reg) ∉ encodeWrites row.2)) = true := by
      cases stream <;> decide
    exact fun row seen => of_decide_eq_true (List.all_eq_true.mp checked row seen)
  have early := encoder_fetch_rows (c := c) (p := p) s lead (by cases stream <;> decide)
  have later := encoder_fetch_rows (c := c) (p := p) (store.2.step state) tail (by cases stream <;> decide)
  have storage : AuthorizedRows c p [(state,store.2)] := by
    intro row seen a request
    obtain rfl := List.mem_singleton.mp seen
    have accesses : store.2.accesses state = [.fetch state.pc 4, .write (state.reg 10#5 + 0#64) .byte] := by
      cases stream <;> rfl
    rw [accesses] at request
    rcases List.mem_cons.mp request with rfl | only
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp only
      simpa only [dest, BitVec.add_zero] using output
  have shape : positionRows s stream.sites =
      positionRows s lead ++ [(state,store.2)] ++ positionRows (store.2.step state) tail := by
    cases stream <;> rfl
  rw [shape]
  exact (early.append storage).append later

theorem EncodeDigitStream.loop_operands (stream : EncodeDigitStream) (n : Nat) (s : CPU)
    {c : Call} {p : Placement} {value : Nat}
    (maximum : n ≤ 8) (valueFits : value < 2^64)
    (input : s.reg stream.valueRegister = BitVec.ofNat 64 value)
    (amount : s.reg stream.shiftRegister = BitVec.ofNat 64 (8*n))
    (output : ∀ i < n, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    AuthorizedRows c p (stream.rows n s) := by
  induction n generalizing s with
  | zero => simp [EncodeDigitStream.rows, AuthorizedRows]
  | succ n ih =>
    have atFirst : AccessAuthorized c p (.write (s.reg 10#5) .byte) := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using output 0 (by omega)
    obtain ⟨_,remaining,still,shift,_⟩ :=
      stream.unit_effect s valueFits (show n < 8 by omega) input amount
    refine (stream.unit_operands s atFirst).append
      (ih (stream.runUnit s) (by omega) (still.trans input) remaining ?_)
    intro i within
    rw [shift, encoder_byte_offset_succ]
    exact output (i+1) (by omega)

#print axioms EncodeDigitStream.loop_operands

end Rlp.RISCV64
