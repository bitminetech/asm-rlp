import RlpProofs.RISCV64.DecodeRecordEffects
import RlpProofs.RISCV64.DecodeHeaderState
import RlpProofs.ARM64.DecodeRecordMemory
import RlpProofs.RecordTable

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def decodeRecordParts (kind : Kind) (fits : Bool) : List DecodePart :=
  match kind with
  | .bytes => [.bytesCapacity] ++ if fits then [.byteSlot,.byteStores,.byteNext,.clearRoot] else []
  | .list => [.listCapacity] ++ if fits then [.listSlot,.listStores,.listNext,.clearRoot] else []

theorem decode_slot_address (base : Addr) (i : Nat) :
    (BitVec.ofNat 64 i <<< 5)+(base+24#64) = base+BitVec.ofNat 64 (slotOffset i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + (base+24#64) = _
  rw [← BitVec.ofNat_mul,Nat.mul_comm,BitVec.add_comm _ (base+24#64),BitVec.add_assoc]
  rw [slotOffset,BitVec.ofNat_add]

/-- RISC-V uses the same byte-addressed memory and little-endian words as
the layout model. These equalities follow from the four linked stores. -/
theorem decode_record_memory {s : CPU} {base : Addr} (kind : Kind) (i start n parent : Nat)
    (ptr : s.reg 29#5 = base+BitVec.ofNat 64 (slotOffset i))
    (tag : s.reg 31#5 = if kind = .bytes then 1#64 else 2#64)
    (offset : s.reg 13#5 = BitVec.ofNat 64 start) (len : s.reg 30#5 = BitVec.ofNat 64 n)
    (link : s.reg 6#5 = BitVec.ofNat 64 parent) :
    let row : Record := ⟨kind,start,n,if kind = .bytes then 1 else parent⟩
    let stores := if kind = .bytes then DecodePart.byteStores else .listStores
    (stores.after s).mem = ARM64.storeRecord s.mem base (slotOffset i) row := by
  cases kind <;>
    simp [DecodePart.after_mem,DecodePart.summary,ARM64.storeRecord,ARM64.putWord,ptr,tag,offset,len,link,
      BitVec.ofNat_add,BitVec.add_assoc]

theorem decode_record_capacity {s : CPU} {base : Addr} {i cap : Nat} (kind : Kind)
    (iword : i < 2^64) (cword : cap < 2^64)
    (pc : s.pc = decodeAt base (if kind = .bytes then 0x126 else 0x14a))
    (index : s.reg 16#5 = BitVec.ofNat 64 i) (capacity : s.reg 15#5 = BitVec.ofNat 64 cap) :
    let guard := if kind = .bytes then DecodePart.bytesCapacity else .listCapacity
    (guard.after s).pc = decodeAt base (if i < cap then (if kind = .bytes then 0x12a else 0x14e) else 0x1ba) ∧
      (guard.after s).mem = s.mem ∧ ∀ r, (guard.after s).reg r = s.reg r := by
  have cmp := @decode_word_lt i cap iword cword
  cases kind <;> by_cases fit : i < cap <;>
    simp [*,DecodePart.after_pc,DecodePart.after_mem,DecodePart.after_reg,DecodePart.summary,decodeRegister,
      decodeAt,Branch.taken,BitVec.add_assoc] at *

end Rlp.RISCV64
