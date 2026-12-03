import RlpProofs.RISCV64.DecodeHeaderPlan

namespace Rlp.RISCV64
open Rlp.Reference

def decodeCost : List DecodePart → Nat
  | [] => 0
  | p :: rem => p.instructions.length + decodeCost rem

theorem decodeCost_append (a b : List DecodePart) : decodeCost (a ++ b) = decodeCost a + decodeCost b := by
  induction a with
  | nil => simp [decodeCost]
  | cons p tail ih => simp [decodeCost,ih,Nat.add_assoc]

theorem decodeCost_le (parts : List DecodePart) : decodeCost parts ≤ 6 * parts.length := by
  have short (p : DecodePart) : p.instructions.length ≤ 6 := by cases p <;> decide
  induction parts with
  | nil => decide
  | cons p tail ih => simp only [decodeCost,List.length_cons]; have := short p; omega

theorem decode_short_parts_length (input : ByteArray) (i stop n : Nat) (root : Bool) (k : Kind) :
    (decodeShortParts input i stop n root k).length ≤ 6 := by
  cases k <;> cases root <;> simp [decodeShortParts] <;> split_ifs <;> decide

theorem decode_long_end_length (root : Bool) (k : Kind) (n space : Nat) :
    (decodeLongEndParts root k n space).length ≤ 9 := by
  cases k <;> cases root <;> simp [decodeLongEndParts] <;> split_ifs <;> decide

theorem decode_long_parts_length (input : ByteArray) (i stop w : Nat) (root : Bool) (k : Kind)
    (bound : stop ≤ input.size) :
    (decodeLongParts input i stop w root k bound).length ≤ 13+w := by
  by_cases ok : i+1+w ≤ stop
  · have finish := decode_long_end_length root k
      (EthLib.Serialization.Rlp.readBigEndian input (i+1) w 0 (by omega)) (stop-(i+1+w))
    by_cases z : input[i+1]! = 0 <;> simp [decodeLongParts,ok,z] <;> omega
  · simp [decodeLongParts,ok]; omega

/-- Every header, including a maximal eight-byte length field, takes at most
150 linked instructions. The bound is independent of payload length. -/
theorem decode_header_cost (input : ByteArray) (i stop : Nat) (here : i < stop)
    (bound : stop ≤ input.size) (root : Bool) :
    decodeCost (decodeHeaderParts input i stop here bound root) ≤ 150 := by
  apply Nat.le_trans (decodeCost_le _)
  have tagBound : (input[i]'(by omega)).toNat < 256 := input[i].toBitVec.isLt
  by_cases low : input[i] < 0x80
  · cases root <;> simp [decodeHeaderParts,low,decodeLiteralParts] <;> split_ifs <;> decide
  by_cases short : input[i].toNat ≤ 183
  · have h := decode_short_parts_length input i stop (input[i].toNat-128) root .bytes
    simp [decodeHeaderParts,low,short]; omega
  by_cases wide : input[i].toNat ≤ 191
  · have h := decode_long_parts_length input i stop (input[i].toNat-183) root .bytes bound
    simp [decodeHeaderParts,low,short,wide]; omega
  by_cases list : input[i].toNat ≤ 247
  · have h := decode_short_parts_length input i stop (input[i].toNat-192) root .list
    simp [decodeHeaderParts,low,short,wide,list]; omega
  · have h := decode_long_parts_length input i stop (input[i].toNat-247) root .list bound
    simp [decodeHeaderParts,low,short,wide,list]; omega

end Rlp.RISCV64
