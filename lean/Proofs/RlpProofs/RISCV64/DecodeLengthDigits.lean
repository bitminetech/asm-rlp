import RlpProofs.RISCV64.DecodeDigitEffect
import RlpProofs.RISCV64.DecodeHeaderState
import RlpProofs.WireLength
import RlpReference.Layout

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU Branch)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def lengthDigitTrace (base data : Addr) : Nat → Nat → List Rlp.Baseline.Event
  | _,0 => []
  | i,k+1 =>
      ([⟨0,[],[]⟩,readSite 2 (data+BitVec.ofNat 64 i) 1,⟨6,[],[]⟩,⟨10,[],[]⟩,⟨12,[],[]⟩] :
        List MeasureEventSite).map (MeasureEventSite.atBase (decodeAt base 0xe0)) ++ lengthDigitTrace base data (i+1) k

/-- The compressed loop reads precisely the designated length digits in
order and accumulates the pinned reference's big-endian word. -/
theorem decode_length_digits (count : Nat) {s : CPU} {base data : Addr} {input : ByteArray}
    (i : Nat) (acc : Addr) (room : i+count ≤ input.size) (size : input.size < 2^64)
    (wire : BytesAt s.mem.read8 data 0 input) (pc : s.pc = decodeAt base (if count = 0 then 0xf0 else 0xe0))
    (pointer : s.reg 10#5 = data+BitVec.ofNat 64 i)
    (endptr : s.reg 29#5 = data+BitVec.ofNat 64 (i+count)) (initial : s.reg 30#5 = acc) :
    let path := List.replicate count DecodePart.lengthDigit
    let out := decodeWalk s path
    DecodeWalkReady base s path ∧ out.pc = decodeAt base 0xf0 ∧ out.mem = s.mem ∧
      out.reg 30#5 = readLengthWord input i count acc room ∧
      decodeSites s path = lengthDigitTrace base data i count ∧
      (∀ r : Crypto.RISCV64.Reg, r ∉ [10,13,30] → out.reg r = s.reg r) := by
  induction count generalizing s i acc with
  | zero =>
    simp [decodeWalk,DecodeWalkReady,decodeSites,lengthDigitTrace,readLengthWord] at pc ⊢
    exact ⟨pc,initial⟩
  | succ k ih =>
    let t := DecodePart.lengthDigit.after s
    have ip : i < input.size := by omega
    have byte : s.mem.read8 (data+BitVec.ofNat 64 i) = input[i].toBitVec := by simpa using wire ⟨i,ip⟩
    have startPC : s.pc = decodeAt base 0xe0 := by simpa using pc
    have nextPtr : data+BitVec.ofNat 64 i+1#64 = data+BitVec.ofNat 64 (i+1) := by
      rw [BitVec.ofNat_add,BitVec.add_assoc]
    have same : data+BitVec.ofNat 64 (i+1) = data+BitVec.ofNat 64 (i+(k+1)) ↔ k = 0 := by
      rw [BitVec.add_right_inj,decode_word_eq (by omega) (by omega)]
      omega
    have tpc : t.pc = decodeAt base (if k = 0 then 0xf0 else 0xe0) := by
      by_cases last : k=0
      · have eqptr := same.mpr last
        simp [t,DecodePart.after_pc,DecodePart.summary,Branch.taken,pointer,endptr,nextPtr,eqptr,
          startPC,decodeAt,last,BitVec.add_assoc]
      · have diff := mt same.mp last
        simp [t,DecodePart.after_pc,DecodePart.summary,Branch.taken,pointer,endptr,nextPtr,diff,startPC,last]
    have tr10 : t.reg 10#5 = data+BitVec.ofNat 64 (i+1) := by
      simpa [t,DecodePart.after_reg,DecodePart.summary,decodeRegister,pointer] using nextPtr
    have tr30 : t.reg 30#5 = lengthByteStep acc input[i] := by
      simp [t,DecodePart.after_reg,DecodePart.summary,decodeRegister,lengthByteStep,pointer,initial,byte]
    have frame (r : Crypto.RISCV64.Reg) (keep : r ∉ [10,13,30]) : t.reg r = s.reg r := by
      rw [show t.reg r = _ from DecodePart.after_reg _ _ _]
      apply decodeRegister_frame
      simp [DecodePart.summary] at keep ⊢
      tauto
    have tr29 : t.reg 29#5 = data+BitVec.ofNat 64 ((i+1)+k) := by
      rw [frame 29#5 (by decide),endptr,Nat.add_right_comm i 1 k,Nat.add_assoc]
    have tm : t.mem = s.mem := DecodePart.after_mem _ _
    have fit : i+1+k ≤ input.size := by omega
    obtain ⟨ready,atEnd,mem,len,events,saved⟩ := ih (s:=t) (i+1) _ fit (tm ▸ wire) tpc tr10 tr29 tr30
    simp only [List.replicate_succ,decodeWalk,DecodeWalkReady,decodeSites,lengthDigitTrace,readLengthWord]
    refine ⟨⟨startPC,ready⟩,atEnd,mem.trans tm,len,?_,fun r h => (saved r h).trans (frame r h)⟩
    rw [show decodeSites (DecodePart.lengthDigit.after s) _ = _ from events]
    simp [DecodePart.summary,pointer,startPC]

end Rlp.RISCV64
