import RlpProofs.RISCV64.DecodeHeaderTrace
import RlpProofs.RISCV64.DecodeHeaderTail

namespace Rlp.RISCV64
open Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

private theorem short_range (input : ByteArray) (pos stop n : Nat) (k : Kind) (root : Bool) (i : Option Nat) :
    HeaderRanges pos stop i (decodeShortParts input pos stop n root k) := by
  cases root <;> cases k <;> simp [decodeShortParts] <;> split_ifs <;>
    simp_all [HeaderRanges,HeaderReadRange,nextDigit] <;> omega

private theorem end_range (pos stop n space : Nat) (k : Kind) (root : Bool) (i : Option Nat) :
    HeaderRanges pos stop i (decodeLongEndParts root k n space) := by
  cases root <;> cases k <;> simp [decodeLongEndParts] <;> split_ifs <;>
    simp_all [HeaderRanges,HeaderReadRange,nextDigit]

private theorem digit_range (pos stop i n : Nat) (tail : List DecodePart) (fit : i+n ≤ stop)
    (last : ∀ j, HeaderRanges pos stop j tail) :
    HeaderRanges pos stop (some i) (List.replicate n .lengthDigit ++ tail) := by
  induction n generalizing i with
  | zero => simpa using last (some i)
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append]
    exact ⟨⟨i,rfl,by omega⟩,ih (i+1) (by omega)⟩

private theorem long_range (input : ByteArray) (pos stop width : Nat) (k : Kind) (root : Bool) (i : Option Nat)
    (bound : stop ≤ input.size) (positive : 0 < width) :
    HeaderRanges pos stop i (decodeLongParts input pos stop width root k bound) := by
  by_cases fit : pos+1+width ≤ stop
  · by_cases leading : input[pos+1]! = 0
    · cases k <;> simp [decodeLongParts,fit,leading,HeaderRanges,HeaderReadRange,nextDigit] <;> omega
    · have rest := digit_range pos stop (pos+1) width
          (decodeLongEndParts root k (EthLib.Serialization.Rlp.readBigEndian input (pos+1) width 0 (by omega)) (stop-(pos+1+width)))
          fit (end_range pos stop _ _ k root)
      have extent : pos+1 < stop := by omega
      cases k <;> simpa [decodeLongParts,fit,leading,HeaderRanges,HeaderReadRange,nextDigit,extent] using rest
  · cases k <;> simp [decodeLongParts,fit,HeaderRanges,HeaderReadRange,nextDigit]

/-- Every header read in the native trace lies within this particular
item's enclosing limit, including truncated and noncanonical inputs. -/
theorem decode_header_ranges (input : ByteArray) {pos stop : Nat} (here : pos < stop) (bound : stop ≤ input.size)
    (root : Bool) : HeaderRanges pos stop none (decodeHeaderParts input pos stop here bound root) := by
  let tag := input[pos]'(by omega)
  by_cases low : tag < 0x80
  · cases root <;> simp [decodeHeaderParts,decodeLiteralParts,←show tag = input[pos] from rfl,low] <;>
      (try split_ifs) <;> simp_all [HeaderRanges,HeaderReadRange,nextDigit]
  have tagEq : input[pos] = tag := rfl
  by_cases short : tag.toNat ≤ 183
  · simpa [decodeHeaderParts,tagEq,low,short,HeaderRanges,HeaderReadRange,here,nextDigit] using
      short_range input pos stop (tag.toNat-128) .bytes root none
  by_cases long : tag.toNat ≤ 191
  · simpa [decodeHeaderParts,tagEq,low,short,long,HeaderRanges,HeaderReadRange,here,nextDigit] using
      long_range input pos stop (tag.toNat-183) .bytes root none bound (by omega)
  by_cases list : tag.toNat ≤ 247
  · simpa [decodeHeaderParts,tagEq,low,short,long,list,HeaderRanges,HeaderReadRange,here,nextDigit] using
      short_range input pos stop (tag.toNat-192) .list root none
  · simpa [decodeHeaderParts,tagEq,low,short,long,list,HeaderRanges,HeaderReadRange,here,nextDigit] using
      long_range input pos stop (tag.toNat-247) .list root none bound (by omega)

end Rlp.RISCV64
