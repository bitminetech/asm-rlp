import RlpProofs.RISCV64.DecodeDispatch
import RlpProofs.RISCV64.DecodeHeaderFrame

namespace Rlp.RISCV64
open Rlp.Reference

def decodeTailParts (input : ByteArray) (pos stop : Nat) (bound : stop ≤ input.size)
    (root : Bool) (tag : UInt8) : List DecodePart :=
  if tag < 0x80 then decodeLiteralParts pos stop root else
    if tag.toNat ≤ 183 then decodeShortParts input pos stop (tag.toNat-128) root .bytes else
    if tag.toNat ≤ 191 then decodeLongParts input pos stop (tag.toNat-183) root .bytes bound else
    if tag.toNat ≤ 247 then decodeShortParts input pos stop (tag.toNat-192) root .list else
      decodeLongParts input pos stop (tag.toNat-247) root .list bound

theorem decode_header_parts (input : ByteArray) {pos stop : Nat} (here : pos < stop) (bound : stop ≤ input.size)
    (root : Bool) :
    let tag := input[pos]'(by omega)
    decodeHeaderParts input pos stop here bound root = decodeDispatchParts tag ++ decodeTailParts input pos stop bound root tag := by
  dsimp only
  by_cases a : input[pos] < 0x80 <;> by_cases b : input[pos].toNat ≤ 183 <;>
    by_cases c : input[pos].toNat ≤ 191 <;> by_cases d : input[pos].toNat ≤ 247 <;>
    simp [*,decodeHeaderParts,decodeDispatchParts,decodeTailParts]

theorem decode_dispatch_is_header (tag : UInt8) (p : DecodePart) (mem : p ∈ decodeDispatchParts tag) :
    p.isHeader = true := by
  have all : (decodeDispatchParts tag).all DecodePart.isHeader = true := by
    by_cases a : tag < 0x80 <;> by_cases b : tag.toNat ≤ 183 <;> by_cases c : tag.toNat ≤ 191 <;>
      simp [*,decodeDispatchParts,DecodePart.isHeader,DecodePart.offset]
  exact List.all_eq_true.mp all _ mem

private theorem short_all (input : ByteArray) (pos stop n : Nat) (root : Bool) (k : Kind) :
    (decodeShortParts input pos stop n root k).all DecodePart.isHeader = true := by
  cases root <;> cases k <;> simp [decodeShortParts] <;> (try split_ifs) <;> decide

private theorem long_end_all (root : Bool) (k : Kind) (n space : Nat) :
    (decodeLongEndParts root k n space).all DecodePart.isHeader = true := by
  by_cases same : n = space
  · subst n
    cases root <;> cases k <;> by_cases short : space < 56 <;>
      simp [*,decodeLongEndParts,DecodePart.isHeader,DecodePart.offset]
  · cases root <;> cases k <;> by_cases short : n < 56 <;> by_cases full : space < n <;>
      simp [*,decodeLongEndParts,DecodePart.isHeader,DecodePart.offset]

private theorem long_all (input : ByteArray) (pos stop w : Nat) (root : Bool) (k : Kind) (bound : stop ≤ input.size) :
    (decodeLongParts input pos stop w root k bound).all DecodePart.isHeader = true := by
  have digits : (List.replicate w DecodePart.lengthDigit).all DecodePart.isHeader = true :=
    List.all_eq_true.mpr (fun _ h => by obtain ⟨_,rfl⟩ := List.mem_replicate.mp h; decide)
  by_cases room : pos+1+w ≤ stop
  · by_cases zero : input[pos+1]! = 0 <;> cases k <;>
      simp [decodeLongParts,room,zero,digits,long_end_all,DecodePart.isHeader,DecodePart.offset]
  · cases k <;> simp [decodeLongParts,room,DecodePart.isHeader,DecodePart.offset]

theorem decode_header_is_header (input : ByteArray) {pos stop : Nat} (here : pos < stop) (bound : stop ≤ input.size)
    (root : Bool) (p : DecodePart) (mem : p ∈ decodeHeaderParts input pos stop here bound root) : p.isHeader = true := by
  rw [decode_header_parts input here bound root] at mem
  obtain before | tail := List.mem_append.mp mem
  · exact decode_dispatch_is_header _ _ before
  · suffices all : (decodeTailParts input pos stop bound root input[pos]).all DecodePart.isHeader = true from
      List.all_eq_true.mp all p tail
    unfold decodeTailParts
    split
    · cases root <;> by_cases eq : pos+1 = stop <;>
        simp [*,decodeLiteralParts,DecodePart.isHeader,DecodePart.offset]
    split
    · apply short_all
    split
    · apply long_all
    split
    · apply short_all
    · apply long_all

end Rlp.RISCV64
