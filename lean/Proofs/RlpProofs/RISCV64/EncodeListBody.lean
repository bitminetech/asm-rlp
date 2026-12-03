import RlpProofs.RISCV64.EncodeShortPieces
import RlpProofs.RISCV64.EncodeLongFromChoice
import RlpProofs.RISCV64.EncodeListLoad

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Base.ByteOrder
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

def encodedList (payload : Nat) : ByteArray :=
  (lengthPrefix .list payload).toOption.getD ByteArray.empty

private theorem list_selector_keeps (s : CPU) (r : Reg) (untouched : r ∉ [5#5,6#5,14#5]) :
    (applySites s encodeListLoad).reg r = s.reg r := by
  apply encode_frame_rows
  have check : encodeListLoad.all (fun row =>
      (encodeWrites row.2).all (fun j => decide (j ∈ [5#5,6#5,14#5]))) = true := by decide
  intro row member wrote
  exact untouched (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check row member) r wrote))

private theorem list_selector_operand (s : CPU) {c : Call} {p : Placement} {i : Nat}
    (index : s.reg 12#5 = BitVec.ofNat 64 i)
    (read : AccessAuthorized c p (.read (s.reg 19#5 + BitVec.ofNat 64 (8 * i)) .double)) :
    AuthorizedRows c p (positionRows s encodeListLoad) := by
  let setup := encodeListLoad.take 2
  let mid := applySites s setup
  let load := encodeListLoad[2].2
  have address : mid.reg 5#5 = s.reg 19#5 + BitVec.ofNat 64 (8 * i) := by
    have times : BitVec.ofNat 64 i <<< 3 = BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      change BitVec.ofNat 64 i * BitVec.ofNat 64 8 = _
      rw [← BitVec.ofNat_mul, Nat.mul_comm i]
    simp [mid,setup,applySites,encodeListLoad,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
      BitVec.add_comm,index,times]
  have first := encoder_fetch_rows (c := c) (p := p) s setup (by decide)
  have later := encoder_fetch_rows (c := c) (p := p) (load.step mid) (encodeListLoad.drop 3) (by decide)
  have one : AuthorizedRows c p [(mid,load)] := by
    intro row here a asked
    obtain rfl := List.mem_singleton.mp here
    change a ∈ [.fetch mid.pc 4,.read (mid.reg 5#5 + 0#64) .double] at asked
    rcases List.mem_cons.mp asked with rfl | another
    · exact True.intro
    · obtain rfl := List.mem_singleton.mp another
      rw [address,BitVec.add_zero]
      exact read
  exact first.append (one.append later)

private theorem list_prep_keeps {r : Reg}
    (outside : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
    r ∉ [5#5,6#5,14#5] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside ⊢
  tauto

def encodeListBodyTraceSites (length dest : Addr) (payload : Nat) : List MeasureEventSite :=
  encodeListLoadTraceSites length ++
    if payload < 56 then EncodeShortPrefix.list.traceSites dest else encodeLongListBranchTraceSites dest payload

theorem encode_list_body (s : CPU) {c : Call} {p : Placement} {i payload : Nat}
    (pc : s.pc = Routine.encode.address p.code.base + 0xde#64)
    (index : s.reg 12#5 = BitVec.ofNat 64 i)
    (length : WordAt s.mem.read8 (s.reg 19#5) (8 * i) (prefixSize payload + payload))
    (read : AccessAuthorized c p (.read (s.reg 19#5 + BitVec.ofNat 64 (8 * i)) .double))
    (write : ∀ j < (encodedList payload).size,
      AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 j) .byte)) :
    Nonempty (EncodePiecePath c p s (encodedList payload) 0x138 122
      (encodeListBodyTraceSites (s.reg 19#5 + BitVec.ofNat 64 (8 * i)) (s.reg 10#5) payload)) := by
  let next := applySites s encodeListLoad
  have path := encode_list_load_control s pc
  have grants := list_selector_operand s index read
  have firstTrace := encode_list_load_trace s pc index
  obtain ⟨selected,word,mem⟩ := encode_list_load_effect s index length
  have dst : next.reg 10#5 = s.reg 10#5 := list_selector_keeps s _ (by decide)
  have beforeCount : (positionRows s encodeListLoad).length ≤ 5 := by change 5 ≤ 5; decide
  have keep (r : Reg) (held : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
      next.reg r = s.reg r := list_selector_keeps s r (list_prep_keeps held)
  by_cases small : payload < 56
  · have short : prefixSize payload + payload ≤ 56 := (short_list_iff _).mpr small
    have enter : next.pc = Routine.encode.address p.code.base + 0xf0#64 := by
      rw [selected,if_pos short,pc,BitVec.add_assoc] <;> rfl
    have bytes : (encodedList payload).size = 1 := by
      rw [encodedList,encode_short_list_wire_prefix small]
      rfl
    have first := write 0 (by rw [bytes]; decide)
    have scope : AccessAuthorized c p (.write (next.reg 10#5) .byte) := by
      rw [dst]
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using first
    obtain ⟨shortPath⟩ := encode_short_list_piece next (c := c) (p := p) enter small word scope
    have ready := shortPath.prepend path beforeCount grants firstTrace mem keep
    exact ⟨by simpa only [encodeListBodyTraceSites,if_pos small,dst] using ready.widen (high := 122) (by decide)⟩
  · have long : 56 ≤ payload := by omega
    have enough : ¬prefixSize payload + payload ≤ 56 := fun h => small ((short_list_iff _).mp h)
    have enter : next.pc = Routine.encode.address p.code.base + 0xfc#64 := by
      rw [selected,if_neg enough,pc,BitVec.add_assoc] <;> rfl
    have size : (encodedList payload).size = 1 + byteLength payload := by
      exact EncodeDigitStream.list.prefix_size long (by have fit := length.1; omega)
    obtain ⟨longPath⟩ := encode_long_list_branch next (c := c) (p := p) enter long length.1 word
      (by rw [dst,← size]; exact write)
    have ready := longPath.prepend path beforeCount grants firstTrace mem keep
    exact ⟨by simpa only [encodeListBodyTraceSites,if_neg small,dst] using ready⟩

#print axioms encode_list_body

end Rlp.RISCV64
