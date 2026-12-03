import RlpProofs.RISCV64.EncodeDispatchScope
import RlpProofs.RISCV64.EncodeMeasureScope
import RlpProofs.RISCV64.MeasureRecordOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 750000

theorem encode_record_operand {p : Placement} {memory : Crypto.Baseline.Memory}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (table : ItemsAt memory items io rs) {i slot : Nat} (inside : i < rs.size)
    (part : slot + 8 ≤ 32) (aligned : slot % 8 = 0) :
    AccessAuthorized (.encode items data scratch out io bo rs bytes) p
      (.read ((items.base + BitVec.ofNat 64 io) + BitVec.ofNat 64 (32 * i + slot)) .double) :=
  measure_access_to_encode (record_read_operand table inside part aligned)

theorem encode_data_operand {p : Placement} {memory : Crypto.Baseline.Memory}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (payload : ByteListAt memory data bo bytes) {offset : Nat} (inside : offset < bytes.size) :
    AccessAuthorized (.encode items data scratch out io bo rs bytes) p
      (.read ((data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 offset) .byte) :=
  measure_access_to_encode (measure_payload_operand payload inside)

theorem encode_selector_operands (s : CPU) {c : Call} {p : Placement} {i : Nat}
    (cursor : s.reg 12#5 = BitVec.ofNat 64 i)
    (read : AccessAuthorized c p (.read (s.reg 9#5 + BitVec.ofNat 64 (32 * i)) .double)) :
    AuthorizedRows c p (positionRows s encodeRecordSelect) := by
  let setup := encodeRecordSelect.take 2
  let first := applySites s setup
  let load := encodeRecordSelect[2].2
  have point : first.reg 13#5 = s.reg 9#5 + BitVec.ofNat 64 (32 * i) := by
    have raw : (BitVec.ofNat 64 i <<< 5) + s.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (32 * i) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 i * BitVec.ofNat 64 32 + s.reg 9#5 = _
      rw [BitVec.add_comm _ (s.reg 9#5),← BitVec.ofNat_mul,Nat.mul_comm i]
    simp [first,setup,applySites,encodeRecordSelect,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,cursor,raw]
  have firstScope := encoder_fetch_rows (c := c) (p := p) s setup (by decide)
  have lastScope := encoder_fetch_rows (c := c) (p := p) (load.step first) (encodeRecordSelect.drop 3) rfl
  have actual : AuthorizedRows c p [(first,load)] := by
    intro row seen a asked
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch first.pc 4,.read (first.reg 13#5 + 0#64) .double] at asked
    rcases List.mem_cons.mp asked with rfl | only
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp only
      rw [point,BitVec.add_zero]
      exact read
  exact firstScope.append (actual.append lastScope)

theorem encode_guard_keeps (s : CPU) (r : Reg) :
    (encodeRecordGuard.step s).reg r = s.reg r :=
  encode_frame_op encodeRecordGuard s r (by change r ∉ ([] : List Reg); simp)

theorem encode_select_authority (s : CPU) {c : Call} {p : Placement} {i : Nat}
    (cursor : s.reg 12#5 = BitVec.ofNat 64 i)
    (read : AccessAuthorized c p (.read (s.reg 9#5 + BitVec.ofNat 64 (32 * i)) .double)) :
    AuthorizedRows c p ([(s,encodeRecordGuard)] ++ positionRows (encodeRecordGuard.step s) encodeRecordSelect) := by
  apply (encoder_fetch_row (c := c) (p := p) s encodeRecordGuard rfl).append
  apply encode_selector_operands _ ((encode_guard_keeps s _).trans cursor)
  rw [encode_guard_keeps s]
  exact read

#print axioms encode_record_operand
#print axioms encode_data_operand
#print axioms encode_select_authority

end Rlp.RISCV64
