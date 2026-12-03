import RlpProofs.RISCV64.DecodeHeaderEvents
import RlpProofs.RISCV64.DecodeLongStartEffects

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg)
open Rlp.Baseline (Event)

private instance (p : DecodePart) : Decidable (p = .lengthDigit) := by
  cases p <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-- The decoder initializes the length cursor at the first length byte and
advances it by one per linked digit iteration. The cursor is needed only
between the leading-byte read and the last digit. -/
def nextDigit (pos : Nat) (i : Option Nat) : DecodePart → Option Nat
  | .leadingLengthByte => some (pos+1)
  | .lengthStart => i
  | .lengthDigit => i.map Nat.succ
  | _ => none

def HeaderReadRange (pos stop : Nat) (i : Option Nat) (p : DecodePart) : Prop :=
  match p with
  | .tag => pos < stop
  | .singletonByte | .leadingLengthByte => pos+1 < stop
  | .lengthDigit => ∃ n, i = some n ∧ n < stop
  | _ => True

def HeaderRanges (pos stop : Nat) : Option Nat → List DecodePart → Prop
  | _,[] => True
  | i,p::ps => HeaderReadRange pos stop i p ∧ HeaderRanges pos stop (nextDigit pos i p) ps

def headerTrace (base source : Addr) (pos : Nat) : Option Nat → List DecodePart → List Event
  | _,[] => []
  | i,p::ps =>
    (if p = .lengthDigit then lengthDigitTrace base source (i.getD 0) 1
      else headerFixedEvents base source pos [p]) ++ headerTrace base source pos (nextDigit pos i p) ps

theorem decode_header_trace {s : CPU} {base source : Addr} {pos stop : Nat} {parts : List DecodePart} {digit : Option Nat}
    (header : ∀ p ∈ parts, p.isHeader = true) (range : HeaderRanges pos stop digit parts)
    (ready : DecodeWalkReady base s parts) (wire : s.reg 12#5 = source) (cur : s.reg 17#5 = BitVec.ofNat 64 pos)
    (tracked : ∀ n, digit = some n → s.reg 10#5 = source+BitVec.ofNat 64 n) :
    decodeSites s parts = headerTrace base source pos digit parts := by
  induction parts generalizing s digit with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨within,tail⟩ := range
    have role := header p List.mem_cons_self
    have preserved := p.header_frame s role
    have nextTracked : ∀ n, nextDigit pos digit p = some n → (p.after s).reg 10#5 = source+BitVec.ofNat 64 n := by
      intro n eq
      cases p <;> simp only [nextDigit,reduceCtorEq] at eq <;> try contradiction
      case leadingLengthByte =>
        cases eq
        simp [DecodePart.after_reg,DecodePart.summary,decodeRegister,wire,cur,BitVec.ofNat_add,BitVec.add_assoc]
      case lengthStart =>
        simpa [DecodePart.after_reg,DecodePart.summary,decodeRegister] using tracked n eq
      case lengthDigit =>
        obtain ⟨k,atDigit,lt⟩ := within
        simp only [atDigit,Option.map_some,Option.some.injEq] at eq
        rw [←eq]
        simp [DecodePart.after_reg,DecodePart.summary,decodeRegister,tracked k atDigit,BitVec.ofNat_add,BitVec.add_assoc]
    have rest := ih (fun q h => header q (List.mem_cons_of_mem _ h)) tail ready.2
      ((preserved.registers 12 (by unfold DecodeHeaderSaved; decide)).trans wire)
      ((preserved.registers 17 (by unfold DecodeHeaderSaved; decide)).trans cur) nextTracked
    simp only [decodeSites,headerTrace,rest]
    apply congrArg (· ++ _)
    by_cases isDigit : p = .lengthDigit
    · subst p
      obtain ⟨k,atDigit,lt⟩ := within
      have pc : s.pc = decodeAt base 0xe0 := ready.1
      simp [lengthDigitTrace,DecodePart.summary,MeasureEventSite.atBase,pc,tracked k atDigit,atDigit]
    · rw [if_neg isDigit]
      have fixed : FixedHeaderParts [p] := by intro q h; obtain rfl := List.mem_singleton.mp h; exact ⟨role,isDigit⟩
      simpa [decodeSites] using decode_fixed_header_events fixed (show DecodeWalkReady base s [p] from ⟨ready.1,trivial⟩) wire cur

end Rlp.RISCV64
