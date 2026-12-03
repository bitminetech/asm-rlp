import RlpProofs.RISCV64.DecodeWalk
import RlpProofs.RISCV64.DecodeReturn
import RlpProofs.RISCV64.DecodeHeaderPlan
import RlpProofs.DecodeHeaderResult

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Reg Branch)
open Rlp.Reference

def decodeAt (base : Addr) (off : Nat) : Addr := Routine.decode.address base + BitVec.ofNat 64 off

def DecodePart.isHeader (p : DecodePart) : Bool := decide (p.offset ≤ 0x122)

def DecodeHeaderSaved (r : Reg) : Prop := r ∉ [10,11,13,28,29,30,31]

structure DecodeHeaderFrame (s t : CPU) : Prop where
  memory : t.mem = s.mem
  registers : ∀ r, DecodeHeaderSaved r → t.reg r = s.reg r

theorem DecodeHeaderFrame.refl (s : CPU) : DecodeHeaderFrame s s := ⟨rfl,fun _ _ => rfl⟩

theorem DecodeHeaderFrame.trans {a b c : CPU} (f : DecodeHeaderFrame a b) (g : DecodeHeaderFrame b c) :
    DecodeHeaderFrame a c :=
  ⟨g.memory.trans f.memory,fun r h => (g.registers r h).trans (f.registers r h)⟩

theorem decodeRegister_frame (s : CPU) (r : Reg) (updates : List (Reg × Addr))
    (keep : r ∉ updates.map Prod.fst) : decodeRegister s r updates = s.reg r := by
  induction updates with
  | nil => rfl
  | cons pair rest ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at keep
    simp [decodeRegister,keep.1,ih keep.2]

theorem DecodePart.header_frame (p : DecodePart) (s : CPU) (header : p.isHeader = true) :
    DecodeHeaderFrame s (p.after s) := by
  constructor
  · rw [DecodePart.after_mem]
    cases p <;> first | rfl | contradiction
  · intro r saved
    rw [DecodePart.after_reg]
    apply decodeRegister_frame
    simp [DecodeHeaderSaved] at saved
    cases p <;> first | contradiction | simp_all [DecodePart.summary,List.map]

theorem decode_walk_header_frame (s : CPU) (parts : List DecodePart)
    (header : ∀ p ∈ parts, p.isHeader = true) : DecodeHeaderFrame s (decodeWalk s parts) := by
  induction parts generalizing s with
  | nil => exact .refl _
  | cons p _ ih =>
    exact (p.header_frame s (header _ List.mem_cons_self)).trans
      (ih _ (fun q h => header _ (List.mem_cons_of_mem _ h)))

def DecodeHeaderExit : HeaderError → DecodeExit
  | .truncated => .truncated | .negativeLength => .negative
  | .trailingBytes => .trailing | .nonCanonical => .nonCanonical

def DecodeHeadAt (base : Addr) (s : CPU) : HeaderResult → Prop
  | .error e => s.pc = decodeAt base (DecodeHeaderExit e).offset
  | .item kind start len =>
      s.pc = decodeAt base (if kind = .bytes then DecodePart.bytesCapacity.offset else DecodePart.listCapacity.offset) ∧
      s.reg 13 = BitVec.ofNat 64 start ∧ s.reg 30 = BitVec.ofNat 64 len ∧
      (kind = .bytes → s.reg 10 = BitVec.ofNat 64 (start+len))

theorem decode_remaining_word {a b : Nat} (fits : a ≤ b) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b-a) := by
  conv_lhs => lhs; rw [← Nat.sub_add_cancel fits,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem decode_word_eq {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using congrArg BitVec.toNat h
  · exact congrArg _

theorem decode_word_lt {a b : Nat} (ha : a < 2^64) (hb : b < 2^64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  change decide (a % (2^64) < b % (2^64)) = _
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

end Rlp.RISCV64
