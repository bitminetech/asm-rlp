import RlpProofs.RISCV64.EncodeNativePiece
import RlpProofs.RISCV64.EncodeSingleton
import RlpProofs.RISCV64.EncodeCopyScope
import RlpProofs.RISCV64.EncodeWireBytes
import RlpProofs.RISCV64.EncodeSinglePiece
import RlpProofs.RISCV64.EncodePrefixTrace
import RlpProofs.RISCV64.EncodeCopyTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout
open Rlp.Reference
open EthLib.Serialization.Rlp

theorem encode_short_byte_piece (s : CPU) {c : Call} {p : Placement} {data : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + 0x92#64)
    (small : data.size < 56) (nonsingle : isSingleLowByte data = false)
    (length : s.reg 14#5 = BitVec.ofNat 64 data.size)
    (input : BytesAt s.mem.read8 (s.reg 15#5) 0 data)
    (separated : ∀ i < data.size, ∀ j < 1 + data.size,
      s.reg 15#5 + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size, AccessAuthorized c p (.read (s.reg 15#5 + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < 1 + data.size, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s ((encodeBytes data).toOption.getD ByteArray.empty)
      0x138 (6 + 6 * data.size)
      (EncodeShortPrefix.bytes.traceSites (s.reg 10#5) ++
        encodeCopyFinishEvents (s.reg 15#5) (s.reg 10#5 + 1#64) data.size)) := by
  obtain ⟨rows, out, control, budget, exit, ptr, frame, bytes, unmodified, formula⟩ :=
    encode_short_body s pc small length input separated
  have emitted : (encodeBytes data).toOption.getD ByteArray.empty = encodeShortBodyBytes data := by
    rw [encode_short_wire_bytes data small nonsingle]
    rfl
  have size : (encodeShortBodyBytes data).size = 1 + data.size := by
    rw [encodeShortBodyBytes, ByteArray.size_append]
    rfl
  have auth := encode_short_body_operands s pc length read write
  rw [emitted]
  refine ⟨{
    final := out
    rows := rows
    control := control
    within := budget
    grants := by rw [formula]; exact auth
    trace := ?_
    exits := exit
    cursor := by rw [ptr, size, Nat.add_comm]
    memory := ⟨bytes, by simp only [size]; exact unmodified⟩
    stable := ?_ }⟩
  · let mode := EncodeShortPrefix.bytes
    let next := applySites s mode.sites
    obtain ⟨joins,dest,_⟩ := mode.effects s pc length
    have source : next.reg 15#5 = s.reg 15#5 := mode.keeps s _ (by decide)
    have len : next.reg 14#5 = BitVec.ofNat 64 data.size := (mode.keeps s _ (by decide)).trans length
    have following := encode_copy_finish_trace data.size next (by omega) len joins
    have destEq : next.reg 10#5 = s.reg 10#5 + 1#64 := dest
    rw [source,destEq] at following
    rw [formula]
    simpa only [blockObservations,List.map_append] using congrArg₂ List.append (mode.trace s pc) following
  · intro r unchanged
    apply frame
    intro wrote
    apply unchanged
    simp only [List.mem_cons, List.not_mem_nil, or_false] at wrote ⊢
    tauto

theorem encode_short_list_piece (s : CPU) {c : Call} {p : Placement} {payload : Nat}
    (pc : s.pc = Routine.encode.address p.code.base + 0xf0#64) (small : payload < 56)
    (length : s.reg 14#5 = BitVec.ofNat 64 (prefixSize payload + payload))
    (write : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    Nonempty (EncodePiecePath c p s ((lengthPrefix .list payload).toOption.getD ByteArray.empty)
      0x138 4 (EncodeShortPrefix.list.traceSites (s.reg 10#5))) := by
  let mode := EncodeShortPrefix.list
  let out := applySites s mode.sites
  obtain ⟨joins, cursor, result⟩ := mode.effects s pc length
  let b := BitVec.ofNat 8 (prefixSize payload + payload + 191)
  have exactByte : ((BitVec.ofNat 64 (prefixSize payload + payload) + 191#64).setWidth 8) = b := by
    change ((BitVec.ofNat 64 (prefixSize payload + payload) + BitVec.ofNat 64 191).setWidth 8) = b
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64)]
  have target : (lengthPrefix .list payload).toOption.getD ByteArray.empty = ⟨#[UInt8.ofBitVec b]⟩ := by
    rw [encode_short_list_wire_prefix small, exactByte]
    rfl
  rw [target]
  refine ⟨{
    final := out
    rows := positionRows s mode.sites
    control := mode.control s pc
    within := by change 4 ≤ 4; decide
    grants := mode.operands s write
    trace := mode.trace s pc
    exits := joins
    cursor := cursor
    memory := ?_
    stable := ?_ }⟩
  · rw [result]
    exact encode_single_piece _ _ _
  · intro r unchanged
    apply mode.keeps
    intro altered
    apply unchanged
    simp only [List.mem_cons, List.not_mem_nil, or_false] at altered ⊢
    tauto

private theorem singleton_store_scope (s : CPU) {c : Call} {p : Placement}
    (write : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    AuthorizedRows c p (positionRows s encodeSingletonEmit) := by
  let store := encodeSingletonEmit[0].2
  have first : AuthorizedRows c p [(s,store)] := by
    intro row seen a requested
    obtain rfl := List.mem_singleton.mp seen
    change a ∈ [.fetch s.pc 4, .write (s.reg 10#5 + 0#64) .byte] at requested
    rcases List.mem_cons.mp requested with rfl | only
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp only
      simpa only [BitVec.add_zero] using write
  exact first.append (encoder_fetch_rows (store.step s) (encodeSingletonEmit.drop 1) rfl)

theorem encode_singleton_piece (s : CPU) {c : Call} {p : Placement} (byte : BitVec 8)
    (pc : s.pc = Routine.encode.address p.code.base + 0x82#64)
    (data : s.reg 5#5 = byte.setWidth 64)
    (write : AccessAuthorized c p (.write (s.reg 10#5) .byte)) :
    Nonempty (EncodePiecePath c p s ⟨#[UInt8.ofBitVec byte]⟩ 0x138 3 (encoderSingletonEmitSites (s.reg 10#5))) := by
  let out := applySites s encodeSingletonEmit
  obtain ⟨leaves, cursor, result⟩ := encode_singleton_emit_effect s byte data
  refine ⟨{
    final := out
    rows := positionRows s encodeSingletonEmit
    control := encode_singleton_emit_control s pc
    within := by change 3 ≤ 3; decide
    grants := singleton_store_scope s write
    trace := encode_singleton_emit_trace s pc
    exits := by rw [leaves,pc,BitVec.add_assoc]; rfl
    cursor := cursor
    memory := by rw [result]; exact encode_single_piece _ _ _
    stable := ?_ }⟩
  intro r unchanged
  apply encode_frame_rows
  intro row seen written
  have check : encodeSingletonEmit.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j = 10#5))) = true := by decide
  exact unchanged (by
    have eq := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row seen) r written)
    simp [eq])

#print axioms encode_short_byte_piece
#print axioms encode_short_list_piece
#print axioms encode_singleton_piece

end Rlp.RISCV64
