import RlpProofs.RISCV64.EncodeAdmission
import RlpProofs.RISCV64.EncodeFetchOnly
import RlpProofs.RISCV64.EncodeRegisterFrame
import RlpProofs.RISCV64.EncodeMutableOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 850000

private theorem guard_regs (s : CPU) (r : Reg) : (encodeNestedGuard.step s).reg r = s.reg r := by
  have e := (encode_nested_guard_effect s).2.1
  simp only [CPU.reg, e]

private theorem cap_out_reg (s : CPU) :
    (applySites (encodeNestedGuard.step s) encodeRootCheck).reg 20#5 = s.reg 20#5 := by
  refine (encode_frame_rows _ _ _ ?_).trans (guard_regs s _)
  have checked : encodeRootCheck.all (fun row => decide ((20#5 : Reg) ∉ encodeWrites row.2)) = true := by decide
  exact fun row seen => of_decide_eq_true (List.all_eq_true.mp checked row seen)

private theorem root_load_ops {c : Call} {p : Placement} (s : CPU)
    (scope : AccessAuthorized c p (.read (s.reg 19#5 + 8#64) .double)) :
    AuthorizedRows c p (positionRows s encodeRootCheck) := by
  have quiet : (encodeRootCheck.drop 1).all (fun row => encoderFetchOnly row.2) = true := by decide
  let op := encodeRootCheck[0].2
  have first : AuthorizedRows c p [(s,op)] := by
    intro row seen a asked
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch s.pc 4, .read (s.reg 19#5 + 8#64) .double] at asked
    rcases List.mem_cons.mp asked with rfl | last
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp last
      exact scope
  exact first.append (encoder_fetch_rows (op.step s) (encodeRootCheck.drop 1) quiet)

private theorem cap_load_ops {c : Call} {p : Placement} (s : CPU)
    (scope : AccessAuthorized c p (.read (s.reg 20#5) .double)) :
    AuthorizedRows c p (positionRows s encodeReadCapacity) := by
  have quiet : (encodeReadCapacity.drop 1).all (fun row => encoderFetchOnly row.2) = true := by decide
  let op := encodeReadCapacity[0].2
  have first : AuthorizedRows c p [(s,op)] := by
    intro row seen a asked
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch s.pc 4, .read (s.reg 20#5 + 0#64) .double] at asked
    rcases List.mem_cons.mp asked with rfl | last
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp last
      simpa only [BitVec.add_zero] using scope
  exact first.append (encoder_fetch_rows (op.step s) (encodeReadCapacity.drop 1) quiet)

theorem encode_admission_operands (s : CPU) {p : Placement} {items data scratch out : Region}
    {io bo root capacity : Nat} {rs : Array Record} {bytes : ByteArray}
    (rootPtr : s.reg 19#5 = scratch.base) (outPtr : s.reg 20#5 = out.base)
    (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0)
    (rootIn : 16 ≤ scratch.bytes) (output : Sized s.mem.read8 out) :
    AuthorizedRows (.encode items data scratch out io bo rs bytes) p
      (encodeAdmissionTrace s root capacity) := by
  let call := Call.encode items data scratch out io bo rs bytes
  let start := encodeNestedGuard.step s
  let tested := applySites start encodeRootCheck
  let checked := applySites tested encodeReadCapacity
  let considered := applySites checked encodeCheckPayloadCapacity
  have rootScope : AccessAuthorized call p (.read (start.reg 19#5 + 8#64) .double) := by
    rw [guard_regs s _, rootPtr]
    exact encoder_mutable_read (off := 8) (by simp [call, Call.mutableRegions]) scratchValid rootIn
      (encoder_buffer_word_alignment scratchValid rootIn scratchAligned (by decide))
  have capScope : AccessAuthorized call p (.read (tested.reg 20#5) .double) := by
    rw [cap_out_reg s,outPtr]
    have atZero : out.base + BitVec.ofNat 64 0 = out.base := BitVec.add_zero _
    have may := encoder_mutable_read (c := call) (p := p) (width := .double) (off := 0)
      (by simp [call,Call.mutableRegions]) output.1 output.2.2.1
      (by simpa only [atZero] using output.2.1)
    simpa only [atZero] using may
  have early := (encoder_fetch_row (c := call) (p := p) s encodeNestedGuard rfl).append
    (root_load_ops start rootScope)
  have good := early.append (cap_load_ops tested capScope)
  have allChecks := good.append (encoder_fetch_rows checked encodeCheckPayloadCapacity rfl)
  unfold encodeAdmissionTrace
  split
  · exact early.append (encoder_fetch_row tested encodeOverflowStatus rfl)
  split
  · exact good.append ((encoder_fetch_row checked encodeShortStatus rfl).append
      (encoder_fetch_row (encodeShortStatus.step checked) encodeShortJoin rfl))
  split
  · exact allChecks.append ((encoder_fetch_row considered encodeShortStatus rfl).append
      (encoder_fetch_row (encodeShortStatus.step considered) encodeShortJoin rfl))
  · exact allChecks

#print axioms encode_admission_operands

end Rlp.RISCV64
