import RlpProofs.RISCV64.EncodeInnerEntry
import RlpProofs.RISCV64.EncodeMeasureScope
import RlpProofs.RISCV64.EncodeSizeStack
import Proofs.ARM64.ImportedEntryInterference

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (read8_of_cell entry_read64_cells caller_region_contains_offset)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

theorem encode_written_scratch_byte {scratch : Region} {rs : Array Record} {data : ByteArray}
    (valid : scratch.Valid) {a : Addr}
    (written : writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size a) :
    scratch.Contains a := by
  obtain ⟨i, lower, upper, lane, small, rfl⟩ := written
  by_cases short : scratch.bytes < scratchSize rs.size
  · rw [measureCallCutoff, if_pos short] at lower
    omega
  · have allowed := Nat.le_of_not_gt short
    unfold scratchSize at allowed
    exact caller_region_contains_offset scratch valid _ (by omega)

structure EncodeMeasured (p : Placement) (initial : CPU) (items data scratch output : Region)
    (io bo : Nat) (rs : Array Record) (payload : ByteArray) where
  entered : CPU
  computed : CPU
  rows : List (CPU × Op)
  enteredAt : entered.pc = Routine.measure.address p.code.base
  enterPath : ControlPath .encode p.code.base initial (positionRows initial encodeFrameEnter) entered
  measurePath : ControlPath .measure p.code.base entered rows computed
  used : rows.length ≤ 2048 * (1 + rs.size) - 32
  authorized : AuthorizedRows (.encode items data scratch output io bo rs payload) p rows
  history : ∀ written, ReadsAfterWrites (.encode items data scratch output io bo rs payload) p written
    (rows.map fun row => observation row.2 row.1)
  observed : blockObservations rows = (measureCallEvents items data scratch io bo rs payload).map
    (MeasureEventSite.atBase (Routine.measure.address p.code.base))
  continued : computed.pc = encodeContinuation p.code.base
  status : computed.reg 10#5 = BitVec.ofNat 64 (match rlp_measure rs payload scratch.bytes with
    | .ok _ => 0 | .error fault => fault.code)
  words : MeasuredSuffix computed scratch.base rs payload (measureCallCutoff rs payload scratch.bytes)
  sp : computed.reg 2#5 = p.stack.base
  itemsPtr : computed.reg 9#5 = items.base
  dataPtr : computed.reg 18#5 = data.base
  scratchPtr : computed.reg 19#5 = scratch.base
  outPtr : computed.reg 20#5 = output.base
  stackFrame : ∀ a, p.stack.Contains a → computed.mem.cells a = entered.mem.cells a
  callerFrame : ∀ a, ¬p.stack.Contains a →
    ¬writtenSlotRange scratch.base (measureCallCutoff rs payload scratch.bytes) rs.size a →
    computed.mem.cells a = initial.mem.cells a
  stackWords : ∀ slot ∈ encodeSavedSlots, computed.mem.read64 (p.stack.base + slot.2) = initial.reg slot.1
  itemsAt : ItemsAt computed.mem.read8 items io rs
  dataAt : ByteListAt computed.mem.read8 data bo payload
  outputAt : Sized computed.mem.read8 output

theorem encode_measured_prefix {p : Placement} {auth : Authority} {s : State}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (valid : (Call.encode items data scratch out io bo rs bytes).valid s.cpu.mem.read8)
    (place : p.valid (.encode items data scratch out io bo rs bytes) auth)
    (entry : Entry (.encode items data scratch out io bo rs bytes) p auth s)
    (stackSize : p.stack.bytes = 48) :
    Nonempty (EncodeMeasured p s.cpu items data scratch out io bo rs bytes) := by
  let start := applySites s.cpu encodeFrameEnter
  obtain ⟨nested, layout, _, sp, si, sd, ss, so, outside, saved⟩ :=
    encode_nested_entry valid place entry stackSize
  obtain ⟨rows, done, path, used, back, allowed, history, events, notWritten, words, status⟩ :=
    measure_call_path layout nested (fun _ inside => encode_continuation_not_measure p.code.base inside)
  have keep (r : Reg) (included : r ∈ calleeSaved) : done.reg r = start.reg r :=
    path.measure_saved included
  have frame (a : Addr) (outsideStack : ¬p.stack.Contains a)
      (untouched : ¬writtenSlotRange scratch.base (measureCallCutoff rs bytes scratch.bytes) rs.size a) :
      done.mem.cells a = s.cpu.mem.cells a :=
    (notWritten a untouched).trans (outside a outsideStack)
  have regions := place.2.2.2.2.2.1
  have stackPair := (List.pairwise_cons.mp regions.1).1
  have scratchPair := (List.pairwise_cons.mp (List.pairwise_cons.mp regions.1).2).1
  have aw := valid.1.2.2.2.1
  have stackKept (a : Addr) (stack : p.stack.Contains a) : done.mem.cells a = start.mem.cells a := by
    apply notWritten
    intro store
    exact stackPair scratch (by simp [Call.mutableRegions]) a ⟨stack,encode_written_scratch_byte aw store⟩
  have slotKept (slot : Reg × Addr) (member : slot ∈ encodeSavedSlots) :
      done.mem.read64 (p.stack.base + slot.2) = s.cpu.reg slot.1 := by
    have fit : slot.2.toNat + 8 ≤ p.stack.bytes := by
      rw [stackSize]
      have verified : encodeSavedSlots.all (fun slot => decide (slot.2.toNat + 8 ≤ 48)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp verified slot member)
    rw [← saved slot member]
    apply entry_read64_cells
    intro lane small
    exact stackKept _ (by simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      (stack_slot_byte p place.2.1 fit small))
  have regionMatches (r : Region) (stackDisjoint : p.stack.Disjoint r) (scratchDisjoint : scratch.Disjoint r) :
      RegionAgrees r s.cpu.mem.read8 done.mem.read8 := by
    intro a inside
    apply read8_of_cell
    exact (frame a (fun stacked => stackDisjoint a ⟨stacked,inside⟩)
      (fun written => scratchDisjoint a ⟨encode_written_scratch_byte aw written,inside⟩)).symm
  have borrowInputs (r : Region) (member : r ∈ [items,data]) :
      RegionAgrees r s.cpu.mem.read8 done.mem.read8 :=
    regionMatches r (regions.2 p.stack List.mem_cons_self r (List.mem_cons_of_mem _ member))
      (regions.2 scratch (by simp [Call.mutableRegions]) r (List.mem_cons_of_mem _ member))
  have po := regionMatches out (stackPair out (by simp [Call.mutableRegions]))
    (scratchPair out (by simp [Call.mutableRegions]))
  refine ⟨{
    entered := start
    computed := done
    rows := rows
    enteredAt := (encode_frame_enter_effect s.cpu entry.pc).1
    enterPath := encode_frame_enter_control s.cpu entry.pc
    measurePath := path
    used := used
    authorized := measure_authorized_to_encode allowed
    history := fun _ =>
      measure_history_to_encode (fun {_} absent => False.elim (List.not_mem_nil absent)) history
    observed := events
    continued := back
    status := status
    words := words
    sp := (keep _ (by decide)).trans sp
    itemsPtr := (keep _ (by decide)).trans si
    dataPtr := (keep _ (by decide)).trans sd
    scratchPtr := (keep _ (by decide)).trans ss
    outPtr := (keep _ (by decide)).trans so
    stackFrame := stackKept
    callerFrame := frame
    stackWords := slotKept
    itemsAt := valid.1.1.transport (borrowInputs items (by simp))
    dataAt := valid.1.2.1.transport (borrowInputs data (by simp))
    outputAt := valid.2.transport po }⟩

#print axioms encode_measured_prefix

end Rlp.RISCV64
