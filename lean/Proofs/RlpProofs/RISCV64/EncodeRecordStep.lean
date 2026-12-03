import RlpProofs.RISCV64.EncodeLeafEntry
import RlpProofs.RISCV64.EncodeListBody
import RlpProofs.RISCV64.EncodeRecordLayout
import RlpProofs.RISCV64.EncodeMutableOperands
import RlpProofs.RISCV64.EncodeDispatchTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference
open EthLib.Serialization.Rlp

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

private theorem select_prep_keeps {r : Reg}
    (outside : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
    r ∉ [5#5,6#5,13#5] := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside ⊢
  tauto

def encodeRecordTraceSites (items data scratch dest : Addr) (rs : Array Record)
    (payloadBytes : ByteArray) (i : Nat) : List MeasureEventSite :=
  let record := recordAt rs i
  let recordAddress := items + BitVec.ofNat 64 (32 * i)
  encoderDispatchTraceSites recordAddress ++
    match record.kind with
    | .bytes =>
      encodeLeafBodyTraceSites recordAddress (data + BitVec.ofNat 64 record.offset) dest record.length
        (isSingleLowByte (payloadBytes.extract record.offset (record.offset + record.length)))
    | .list =>
      encodeListBodyTraceSites (scratch + 8#64 + BitVec.ofNat 64 (8 * i)) dest
        (((childrenOf rs i).map (subtreeLength rs payloadBytes)).sum)

theorem encode_record_step (s : CPU) {p : Placement} {items data scratch out : Region}
    {io bo i : Nat} {rs : Array Record} {bytes : ByteArray}
    (wf : WellFormed rs bytes) (inside : i < rs.size)
    (pc : s.pc = Routine.encode.address p.code.base + 0x58#64)
    (index : s.reg 12#5 = BitVec.ofNat 64 i) (count : s.reg 11#5 = BitVec.ofNat 64 rs.size)
    (itemsPtr : s.reg 9#5 = items.base + BitVec.ofNat 64 io)
    (dataPtr : s.reg 18#5 = data.base + BitVec.ofNat 64 bo)
    (scratchPtr : s.reg 19#5 = scratch.base + 8#64)
    (table : ItemsAt s.mem.read8 items io rs) (inputs : ByteListAt s.mem.read8 data bo bytes)
    (lengths : WordAt s.mem.read8 scratch.base (8 + 8 * i) (subtreeLength rs bytes i))
    (scratchValid : scratch.Valid) (scratchAligned : scratch.base.toNat % 8 = 0)
    (scratchRoom : scratchSize rs.size ≤ scratch.bytes)
    (fits : (wirePiece rs bytes i).size < wordLimit)
    (write : ∀ j < (wirePiece rs bytes i).size,
      AccessAuthorized (.encode items data scratch out io bo rs bytes) p
        (.write (s.reg 10#5 + BitVec.ofNat 64 j) .byte))
    (disjoint : ∀ j < bytes.size, ∀ k < (wirePiece rs bytes i).size,
      (data.base + BitVec.ofNat 64 bo) + BitVec.ofNat 64 j ≠ s.reg 10#5 + BitVec.ofNat 64 k) :
    let c := Call.encode items data scratch out io bo rs bytes
    Nonempty (EncodePiecePath c p s (wirePiece rs bytes i) 0x138
      (128 + 6 * recordCopyBytes (recordAt rs i))
      (encodeRecordTraceSites (items.base + BitVec.ofNat 64 io)
        (data.base + BitVec.ofNat 64 bo) scratch.base (s.reg 10#5) rs bytes i)) := by
  let c := Call.encode items data scratch out io bo rs bytes
  let record := recordAt rs i
  let leaf := decide (record.kind = .bytes)
  let next := encodeRecordGuard.step s
  let chosen := applySites next encodeRecordSelect
  have countFits : rs.size < 2^64 := table.1.2.2.2.2.2.1
  have recordFields := encode_record_fields table inside
  have kindWord : WordAt s.mem.read8 (s.reg 9#5) (32 * i) (if leaf then 1 else 2) := by
    rw [itemsPtr]
    apply encode_shift_word
    simpa only [leaf,record,decide_eq_true_eq] using recordFields.1
  obtain ⟨selection, point, chosenPC, mem, preserved⟩ :=
    encode_record_select s leaf pc index count inside countFits kindWord
  have less : (s.reg 12#5).ult (s.reg 11#5) = true := by
    rw [index,count,BitVec.ult_eq_decide,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt countFits]
    exact decide_eq_true inside
  have initialTrace := encode_dispatch_trace s pc less itemsPtr index
  have selectScope : AuthorizedRows c p ([(s,encodeRecordGuard)] ++ positionRows next encodeRecordSelect) := by
    apply encode_select_authority s index
    rw [itemsPtr]
    have h := encode_record_operand (p := p) (data := data) (scratch := scratch) (out := out)
      (bo := bo) (bytes := bytes) table inside (slot := 0) (by decide) (by decide)
    simpa only [Nat.add_zero] using h
  have selectorCost : ([(s,encodeRecordGuard)] ++ positionRows next encodeRecordSelect).length ≤ 6 := by
    change 6 ≤ 6
    decide
  have dest : chosen.reg 10#5 = s.reg 10#5 := preserved _ (by decide)
  have keep (r : Reg) (notTouched : r ∉ [5#5,6#5,7#5,13#5,14#5,15#5,28#5,29#5,30#5]) :
      chosen.reg r = s.reg r := preserved r (select_prep_keeps notTouched)
  have itemAddress : chosen.reg 13#5 = (items.base + BitVec.ofNat 64 io) + BitVec.ofNat 64 (32 * i) :=
    point.trans (congrArg (· + BitVec.ofNat 64 (32 * i)) itemsPtr)
  cases kind : record.kind with
  | bytes =>
    let slice := bytes.extract record.offset (record.offset + record.length)
    have shape : record.offset + record.length ≤ bytes.size := by
      have info := (wf.record i inside).2.2
      change (match record.kind with
        | .bytes => record.items = 1 ∧ record.offset + record.length ≤ bytes.size
        | .list => Partition rs (i + 1) (i + record.items)) at info
      rw [kind] at info
      exact info.2
    have sliceSize : slice.size = record.length := encode_slice_size shape
    have wire : wirePiece rs bytes i = encodedLeaf slice := encode_wire_leaf kind
    have leafPC : chosen.pc = Routine.encode.address p.code.base + 0x6c#64 := by
      simpa only [leaf,kind,decide_true,if_true] using chosenPC
    have addr18 : chosen.reg 18#5 = data.base + BitVec.ofNat 64 bo :=
      (preserved _ (by decide)).trans dataPtr
    have atSlice : BytesAt chosen.mem.read8 (chosen.reg 18#5 + BitVec.ofNat 64 record.offset) 0 slice := by
      rw [mem,addr18]
      exact encode_slice_memory inputs.2
    have atRecord (slot value : Nat)
        (w : WordAt s.mem.read8 items.base (io + 32 * i + slot) value) :
        WordAt chosen.mem.read8 (chosen.reg 13#5) slot value := by
      rw [mem,itemAddress,BitVec.add_assoc,← BitVec.ofNat_add]
      exact encode_shift_word w
    have gotLength : WordAt chosen.mem.read8 (chosen.reg 13#5) 16 slice.size :=
      sliceSize.symm ▸ atRecord 16 record.length recordFields.2.2.1
    have gotOffset : WordAt chosen.mem.read8 (chosen.reg 13#5) 8 record.offset :=
      atRecord 8 record.offset recordFields.2.1
    have leafRead (slot : Nat) (inWord : slot + 8 ≤ 32) (aligned : slot % 8 = 0) :
        AccessAuthorized c p (.read (chosen.reg 13#5 + BitVec.ofNat 64 slot) .double) := by
      rw [itemAddress,BitVec.add_assoc,← BitVec.ofNat_add]
      exact encode_record_operand table inside inWord aligned
    have lanes (j : Nat) (inSlice : j < slice.size) : record.offset + j < bytes.size := by omega
    have dataGrant : ∀ j < slice.size, AccessAuthorized c p
        (.read ((chosen.reg 18#5 + BitVec.ofNat 64 record.offset) + BitVec.ofNat 64 j) .byte) := by
      intro j inSlice
      rw [addr18,BitVec.add_assoc,← BitVec.ofNat_add]
      exact encode_data_operand inputs (lanes j inSlice)
    have apart : ∀ j < slice.size, ∀ k < (encodedLeaf slice).size,
        (chosen.reg 18#5 + BitVec.ofNat 64 record.offset) + BitVec.ofNat 64 j ≠
          chosen.reg 10#5 + BitVec.ofNat 64 k := by
      intro j inSlice k inOutput
      rw [addr18,BitVec.add_assoc,← BitVec.ofNat_add,dest]
      exact disjoint _ (lanes j inSlice) k (by rwa [wire])
    obtain ⟨branch⟩ := encode_leaf_body chosen (c := c) (p := p) leafPC
      gotLength gotOffset (encode_record_select_one next) (by rwa [wire] at fits) atSlice
      (leafRead 8 (by decide) (by decide)) (leafRead 16 (by decide) (by decide)) apart dataGrant
      (by rw [dest,← wire]; exact write)
    have work : 6 + (81 + 6 * slice.size) ≤ 128 + 6 * recordCopyBytes record := by
      rw [sliceSize]
      simp only [recordCopyBytes,if_pos kind]
      omega
    rw [wire]
    have traced := branch.prepend selection selectorCost selectScope initialTrace mem keep
    exact ⟨by simpa only [encodeRecordTraceSites,record,kind,itemAddress,addr18,dest,sliceSize] using
      traced.widen work⟩
  | list =>
    let payload := ((childrenOf rs i).map (subtreeLength rs bytes)).sum
    obtain ⟨total,canonical⟩ := encode_wire_list (data := bytes) inside kind
    have wire : wirePiece rs bytes i = encodedList payload := canonical
    have notBytes : record.kind ≠ Kind.bytes := by rw [kind]; decide
    have whereList : chosen.pc = Routine.encode.address p.code.base + 0xde#64 := by
      simpa only [leaf,decide_eq_false notBytes,Bool.false_eq_true,if_false] using chosenPC
    have pos : chosen.reg 12#5 = BitVec.ofNat 64 i := (preserved _ (by decide)).trans index
    have scratchBase : chosen.reg 19#5 = scratch.base + 8#64 :=
      (preserved _ (by decide)).trans scratchPtr
    have initial : WordAt chosen.mem.read8 (chosen.reg 19#5) (8 * i) (prefixSize payload + payload) := by
      rw [mem,scratchBase,← total]
      exact encode_shift_word lengths
    have scratchAt : AccessAuthorized c p (.read (chosen.reg 19#5 + BitVec.ofNat 64 (8 * i)) .double) := by
      rw [scratchBase,BitVec.add_assoc]
      change AccessAuthorized c p (.read (scratch.base + (BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i))) .double)
      rw [← BitVec.ofNat_add]
      have range : 8 + 8 * i + 8 ≤ scratch.bytes := by unfold scratchSize at scratchRoom; omega
      exact encoder_mutable_read (buffer := scratch) (off := 8 + 8 * i) (by simp [c,Call.mutableRegions])
        scratchValid range (encoder_buffer_word_alignment scratchValid range scratchAligned (by omega))
    obtain ⟨branch⟩ := encode_list_body chosen (c := c) (p := p) whereList pos initial scratchAt
      (by rw [dest,← wire]; exact write)
    rw [wire]
    have traced := branch.prepend selection selectorCost selectScope initialTrace mem keep
    exact ⟨by simpa only [encodeRecordTraceSites,record,kind,scratchBase,dest,payload] using
      traced.widen (by omega)⟩

#print axioms encode_record_step

end Rlp.RISCV64
