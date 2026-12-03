import RlpProofs.RISCV64.EncodeMeasured
import RlpProofs.RISCV64.EncodeFrameExitEffect
import RlpProofs.RISCV64.EncodeReturnSite
import RlpProofs.RISCV64.EncodeRegisterFrame
import RlpProofs.RISCV64.EncodeSitesMembership
import Proofs.ARM64.ImportedEntryInterference

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (entry_read64_cells)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

private theorem encode_link_kept (link : Addr) (aligned : link.toNat % 2 = 0) :
    link &&& ~~~(1#64) = link := by
  have bit : link &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change link.toNat &&& (2^1-1) = _
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have complete : (1#64 ||| ~~~(1#64)) = BitVec.allOnes 64 := by decide
  calc
    link &&& ~~~(1#64) = (link &&& 1#64) ||| (link &&& ~~~(1#64)) := by rw [bit, BitVec.zero_or]
    _ = link &&& (1#64 ||| ~~~(1#64)) := BitVec.and_or_distrib_left.symm
    _ = link := by rw [complete, BitVec.and_allOnes]

theorem EncodeMeasured.other_callee {p : Placement} {s : CPU} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (measured : EncodeMeasured p s items data scratch out io bo rs bytes)
    (r : Reg) (saved : r ∈ calleeSaved) (untouched : r ∉ [1#5,2#5,9#5,18#5,19#5,20#5]) :
    measured.computed.reg r = s.reg r := by
  apply Eq.trans (measured.measurePath.measure_saved saved)
  apply measured.enterPath.encode_register_frame
  intro row observed changed
  obtain ⟨site,found,isOp⟩ := List.mem_map.mp (position_row_sites observed)
  have known : encodeFrameEnter.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [1#5,2#5,9#5,18#5,19#5,20#5]))) = true := by decide
  exact untouched (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp known site found) r
    (isOp.symm ▸ changed)))

theorem encode_restore_wrapper {p : Placement} {authority : Authority} {original : State}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (entry : Entry (.encode items data scratch out io bo rs bytes) p authority original)
    (measured : EncodeMeasured p original.cpu items data scratch out io bo rs bytes)
    {s : CPU} (pc : s.pc = Routine.encode.address p.code.base + 0x146#64)
    (stack : p.stack.Valid) (baseSP : s.reg 2#5 = p.stack.base)
    (bytesStack : p.stack.bytes = 48)
    (words : ∀ a, p.stack.Contains a → s.mem.cells a = measured.computed.mem.cells a)
    (unchanged : ∀ r ∈ calleeSaved, r ∉ [1#5,2#5,9#5,18#5,19#5,20#5] →
      s.reg r = measured.computed.reg r) :
    let final := applySites s encodeFrameExit
    final.pc = p.returnAddress ∧ final.mem = s.mem ∧ final.reg 10#5 = s.reg 10#5 ∧
      (∀ r ∈ calleeSaved, final.reg r = original.cpu.reg r) := by
  obtain ⟨ends,mem,sp,recovered,kept⟩ := encode_frame_exit_effect s
  have originalWord (slot : Reg × Addr) (known : slot ∈ encodeSavedSlots) :
      s.mem.read64 (p.stack.base + slot.2) = original.cpu.reg slot.1 := by
    rw [← measured.stackWords slot known]
    apply entry_read64_cells
    intro lane inByte
    have size : slot.2.toNat + 8 ≤ p.stack.bytes := by
      rw [bytesStack]
      have checked : encodeSavedSlots.all (fun slot => decide (slot.2.toNat + 8 ≤ 48)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp checked slot known)
    apply words
    simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq] using (stack_slot_byte p stack size inByte)
  have link : s.mem.read64 (s.reg 2#5) = original.cpu.reg 1#5 := by
    rw [baseSP]
    simpa only [BitVec.add_zero] using originalWord (1#5,0#64) (by decide)
  refine ⟨?_,mem,kept _ (by decide) (by decide),?_⟩
  · rw [ends,link,entry.link]
    exact encode_link_kept _ entry.linkAligned
  · intro r saved
    by_cases isSP : r = 2#5
    · subst r
      rw [sp,baseSP,entry.sp,bytesStack]
    have formal (slot : Reg × Addr) (found : slot ∈ encodeSavedSlots) :
        (applySites s encodeFrameExit).reg slot.1 = original.cpu.reg slot.1 := by
      rw [recovered slot found,baseSP]
      exact originalWord slot found
    by_cases touched : r ∈ [1#5,9#5,18#5,19#5,20#5]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at touched
      rcases touched with rfl | rfl | rfl | rfl | rfl
      · exact formal (1#5,0#64) (by decide)
      · exact formal (9#5,8#64) (by decide)
      · exact formal (18#5,16#64) (by decide)
      · exact formal (19#5,24#64) (by decide)
      · exact formal (20#5,32#64) (by decide)
    · have other (slot : Reg × Addr) (member : slot ∈ encodeSavedSlots) : r ≠ slot.1 := by
        have checked : encodeSavedSlots.all (fun slot => decide (slot.1 ∈ [1#5,9#5,18#5,19#5,20#5])) = true := by decide
        intro equality
        exact touched (equality.symm ▸ of_decide_eq_true (List.all_eq_true.mp checked slot member))
      have fixed : r ∉ [1#5,2#5,9#5,18#5,19#5,20#5] := by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at touched ⊢
        tauto
      exact (kept r isSP other).trans ((unchanged r saved fixed).trans (measured.other_callee r saved fixed))

#print axioms encode_restore_wrapper

end Rlp.RISCV64
