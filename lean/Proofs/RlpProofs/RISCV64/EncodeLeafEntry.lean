import RlpProofs.RISCV64.EncodeLeafBody

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

private theorem leaf_entry_keeps {r : Reg}
    (kept : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
    r ∉ [14#5,15#5] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kept ⊢
  tauto

def encodeLeafBodyTraceSites (record source dest : Addr) (size : Nat) (raw : Bool) :
    List MeasureEventSite :=
  encodeLeafLoadTraceSites record ++ encodeLeafAfterLoadTraceSites source dest size raw

theorem encode_leaf_body (s : CPU) {c : Call} {p : Placement} {data : ByteArray} {offset : Nat}
    (pc : s.pc = Routine.encode.address p.code.base + 0x6c#64)
    (len : WordAt s.mem.read8 (s.reg 13#5) 16 data.size)
    (off : WordAt s.mem.read8 (s.reg 13#5) 8 offset)
    (one : s.reg 6#5 = 1#64)
    (encodedFits : (encodedLeaf data).size < wordLimit)
    (input : BytesAt s.mem.read8 (s.reg 18#5 + BitVec.ofNat 64 offset) 0 data)
    (offsetScope : AccessAuthorized c p (.read (s.reg 13#5 + 8#64) .double))
    (lengthScope : AccessAuthorized c p (.read (s.reg 13#5 + 16#64) .double))
    (separate : ∀ i < data.size, ∀ j < (encodedLeaf data).size,
      (s.reg 18#5 + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i ≠ s.reg 10#5 + BitVec.ofNat 64 j)
    (read : ∀ i < data.size,
      AccessAuthorized c p (.read ((s.reg 18#5 + BitVec.ofNat 64 offset) + BitVec.ofNat 64 i) .byte))
    (write : ∀ i < (encodedLeaf data).size, AccessAuthorized c p (.write (s.reg 10#5 + BitVec.ofNat 64 i) .byte)) :
    Nonempty (EncodePiecePath c p s (encodedLeaf data) 0x138 (81 + 6 * data.size)
      (encodeLeafBodyTraceSites (s.reg 13#5) (s.reg 18#5 + BitVec.ofNat 64 offset)
        (s.reg 10#5) data.size (isSingleLowByte data))) := by
  let next := applySites s encodeLeafLoad
  have path := encode_leaf_load_control s pc
  have grant := encode_leaf_load_operands s offsetScope lengthScope
  obtain ⟨arrives, count, source, mem⟩ := encode_leaf_load_effect s len off one
  have destination : next.reg 10#5 = s.reg 10#5 := encode_leaf_load_frame s _ (by decide)
  have bodyPC : next.pc = Routine.encode.address p.code.base +
      (if data.size = 1 then 0x76#64 else 0x8a#64) := by
    change (applySites s encodeLeafLoad).pc = _
    rw [arrives,pc]
    by_cases single : data.size = 1
    · simp only [if_pos single,BitVec.add_assoc]
      rfl
    · simp only [if_neg single,BitVec.add_assoc]
      rfl
  obtain ⟨body⟩ := encode_leaf_after_load next (c := c) (p := p) bodyPC len.1 encodedFits count
    (by rw [mem,source]; exact input) (by rw [source,destination]; exact separate)
    (by rw [source]; exact read) (by rw [destination]; exact write)
  have cost : (positionRows s encodeLeafLoad).length ≤ 4 := by change 4 ≤ 4; decide
  have traced : blockObservations (positionRows s encodeLeafLoad) =
      (encodeLeafLoadTraceSites (s.reg 13#5)).map (MeasureEventSite.atBase (Routine.encode.address p.code.base)) :=
    encode_leaf_load_trace s pc
  have ready := body.prepend path cost grant traced mem
    (fun r kept => encode_leaf_load_frame s r (leaf_entry_keeps kept))
  have inputAddr : next.reg 15#5 = s.reg 18#5 + BitVec.ofNat 64 offset := source
  exact ⟨by simpa only [encodeLeafBodyTraceSites,inputAddr,destination] using ready.widen (high := 81 + 6 * data.size) (by omega)⟩

#print axioms encode_leaf_body

end Rlp.RISCV64
