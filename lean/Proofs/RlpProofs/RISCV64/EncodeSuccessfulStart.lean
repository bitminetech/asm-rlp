import RlpProofs.RISCV64.EncodeSetupTrace
import RlpProofs.RISCV64.EncodePrepareScope
import RlpProofs.RISCV64.EncodeMetadataFrame
import RlpProofs.RISCV64.EncodeTraversalState

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Reference Rlp.Layout

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem encode_prepare_callee_stable {r : Reg} (saved : r ∈ calleeSaved)
    (held : r ∉ [9#5,18#5,19#5]) : r ∉ [6#5,9#5,10#5,11#5,12#5,18#5,19#5] := by
  have known : calleeSaved.all (fun reg => decide (reg ∉ [6#5,10#5,11#5,12#5])) = true := by decide
  have notCaller := of_decide_eq_true (List.all_eq_true.mp known r saved)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at held notCaller ⊢
  tauto

theorem encode_start_forward (s : CPU) {p : Placement} {items data scratch out : Region}
    {io bo root : Nat} {rs : Array Record} {bytes : ByteArray}
    (pc : s.pc = Routine.encode.address p.code.base + 0x3a#64)
    (offset : s.reg 7#5 = 24#64) (value : s.reg 5#5 = BitVec.ofNat 64 root)
    (output : s.reg 20#5 = out.base) (scratchPtr : s.reg 19#5 = scratch.base)
    (inputItems : s.reg 9#5 = items.base) (inputData : s.reg 18#5 = data.base)
    (scratchValid : scratch.Valid) (scratchRoom : scratchSize rs.size ≤ scratch.bytes)
    (table : ItemsAt s.mem.read8 items io rs) (input : ByteListAt s.mem.read8 data bo bytes)
    (lengths : MeasuredSuffix s scratch.base rs bytes 0) (outSize : Sized s.mem.read8 out)
    (fits : root < wordLimit) (room : 24 + root ≤ out.bytes)
    (itemsApart : out.Disjoint items) (dataApart : out.Disjoint data) (scratchApart : out.Disjoint scratch) :
    let call := Call.encode items data scratch out io bo rs bytes
    let header := applySites s encodeOutputHeader
    let start := applySites header encodePrepareRecords
    ∃ rows, ControlPath .encode p.code.base s rows start ∧ rows.length ≤ 10 ∧
      AuthorizedRows call p rows ∧
      blockObservations rows = (encoderSetupTraceSites items.base data.base out.base).map
        (MeasureEventSite.atBase (Routine.encode.address p.code.base)) ∧
      EncodeLoopState p start items data scratch out io bo rs bytes 0 start ∧
      Part start.mem.read8 out 24 root 1 ∧ start.reg 2#5 = s.reg 2#5 ∧
      (∀ a, ¬out.Contains a → start.mem.cells a = s.mem.cells a) ∧
      (∀ a, (∀ lane < 16, a ≠ out.base + BitVec.ofNat 64 (8 + lane)) → start.mem.cells a = s.mem.cells a) ∧
      (∀ r ∈ calleeSaved, r ∉ [9#5,18#5,19#5] → start.reg r = s.reg r) := by
  let call := Call.encode items data scratch out io bo rs bytes
  let header := applySites s encodeOutputHeader
  let start := applySites header encodePrepareRecords
  obtain ⟨headerPath,headerPC,headerRegs,_⟩ := encode_output_header_effect s pc offset
  have stable (r : Reg) : header.reg r = s.reg r := by
    change (applySites s encodeOutputHeader).reg r = s.reg r
    simp only [CPU.reg,headerRegs]
  have frame := encode_output_header_frame s pc offset output outSize.1 (by omega)
  have regionMatches (r : Region) (outside : out.Disjoint r) :
      RegionAgrees r s.mem.read8 header.mem.read8 :=
    fun a held => read8_of_cell _ (frame a (fun overlap => outside a ⟨overlap,held⟩)).symm
  have tableAt := table.transport (regionMatches items itemsApart)
  have dataAt := input.transport (regionMatches data dataApart)
  have itemsReg : header.reg 9#5 = items.base := (stable _).trans inputItems
  have dataReg : header.reg 18#5 = data.base := (stable _).trans inputData
  have countWord : WordAt header.mem.read8 (header.reg 9#5) 16 rs.size := by
    rw [itemsReg]
    exact tableAt.1.2.2.2.2.2
  have ioWord : WordAt header.mem.read8 (header.reg 9#5) 8 io := by
    rw [itemsReg]
    exact tableAt.1.2.2.2.2.1
  have boWord : WordAt header.mem.read8 (header.reg 18#5) 8 bo := by
    rw [dataReg]
    exact dataAt.1.2.2.2.2.1
  obtain ⟨startPC,mem,itemPtr,dataPtr,sptr,dst,total,cursor⟩ :=
    encode_prepare_records_effect header headerPC countWord ioWord boWord
  have path := encode_prepare_records_control header headerPC
  have grants := (encode_output_header_authority (p := p) (items := items) (data := data)
    (scratch := scratch) (io := io) (bo := bo) (rs := rs) (bytes := bytes) s output outSize room).append
    (encode_prepare_records_operands header itemsReg dataReg tableAt dataAt)
  have beforeMemory : Part header.mem.read8 out 24 root 1 :=
    encode_output_header_layout s pc offset value output outSize fits room
  have sp : start.reg 2#5 = s.reg 2#5 := by
    apply Eq.trans _ (stable _)
    apply measure_frame_rows
    have checked : encodePrepareRecords.all (fun row => decide ((2#5 : Reg) ∉ measureWrites row.2)) = true := by decide
    exact fun row found => of_decide_eq_true (List.all_eq_true.mp checked row found)
  have words : MeasuredSuffix header scratch.base rs bytes 0 := by
    intro j lower upper
    obtain ⟨bound,word⟩ := lengths j lower upper
    refine ⟨bound,fun lane => ?_⟩
    have here := caller_region_contains_offset scratch scratchValid (8 + 8 * j + lane.val) (by unfold scratchSize at scratchRoom; omega)
    exact (regionMatches scratch scratchApart _ here).symm.trans (word lane)
  refine ⟨_,headerPath.append path,by change 10 ≤ 10; decide,grants,encode_start_forward_trace s pc offset inputItems inputData output,?_,?_,sp,?_,?_,?_⟩
  · refine {
      pc := startPC
      index := cursor
      count := total
      cursor := ?_
      itemsPtr := itemPtr.trans (congrArg (· + BitVec.ofNat 64 io) itemsReg)
      dataPtr := dataPtr.trans (congrArg (· + BitVec.ofNat 64 bo) dataReg)
      scratchPtr := sptr.trans (congrArg (· + 8#64) ((stable _).trans scratchPtr))
      itemsAt := by rw [mem]; exact tableAt
      bytesAt := by rw [mem]; exact dataAt
      lengths := ?_
      frame := fun _ _ => rfl }
    · rw [dst,(stable _).trans output]
      rfl
    · intro j lower upper
      have source := words j lower upper
      rwa [mem]
  · rwa [mem]
  · intro a outside
    rw [mem]
    exact frame a outside
  · intro a outside
    rw [mem]
    exact encode_output_header_exact_frame s pc offset output outside
  · intro r saved held
    apply Eq.trans _ (stable _)
    apply measure_frame_rows
    have checked : encodePrepareRecords.all (fun row =>
        (measureWrites row.2).all fun j => decide (j ∈ [6#5,9#5,10#5,11#5,12#5,18#5,19#5])) = true := by decide
    have untouched := encode_prepare_callee_stable saved held
    intro row seen wrote
    exact untouched (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row seen) r wrote))

#print axioms encode_start_forward

end Rlp.RISCV64
