import RlpProofs.RISCV64.EncodeSizeInnerEntry
import RlpProofs.RISCV64.EncodeSizeWrapperControl
import RlpProofs.RISCV64.EncodeSizeContinuation
import Proofs.ARM64.ImportedEntryInterference

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (write64_cells_outside read8_of_cell entry_read64_cells)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 32768
set_option maxHeartbeats 18000000

private theorem aligned_link (a : Addr) (h : a.toNat % 2 = 0) : a &&& ~~~(1#64) = a := by
  have bit : a &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change a.toNat &&& (2^1-1) = _
    rwa [Nat.and_two_pow_sub_one_eq_mod]
  have patch : (1#64 ||| ~~~(1#64)) = BitVec.allOnes 64 := by decide
  calc
    a &&& ~~~(1#64) = (a &&& 1#64) ||| (a &&& ~~~(1#64)) := by rw [bit, BitVec.zero_or]
    _ = a &&& (1#64 ||| ~~~(1#64)) := BitVec.and_or_distrib_left.symm
    _ = a := by rw [patch, BitVec.and_allOnes]

private theorem written_measure_byte {scratch : Region} {rs : Array Record} {data : ByteArray}
    (valid : scratch.Valid) {a : Addr}
    (h : writtenSlotRange scratch.base (measureCallCutoff rs data scratch.bytes) rs.size a) :
    scratch.Contains a := by
  obtain ⟨i, minI, maxI, lane, minLane, rfl⟩ := h
  by_cases short : scratch.bytes < scratchSize rs.size
  · rw [measureCallCutoff, if_pos short] at minI
    omega
  have fit := Nat.le_of_not_gt short
  unfold scratchSize at fit
  exact Crypto.ARM64.Imported.caller_region_contains_offset scratch valid _ (by omega)

structure EncodeSizeSerial (p : Placement) (c : Call) (source : CPU) where
  beforeMeasure : CPU
  afterMeasure : CPU
  beforeRestore : CPU
  beforeReturn : CPU
  final : CPU
  startRows : List (CPU × Op)
  measureRows : List (CPU × Op)
  sizeRows : List (CPU × Op)
  restoreRows : List (CPU × Op)
  startPath : ControlPath .encodeSize p.code.base source startRows beforeMeasure
  measurePath : ControlPath .measure p.code.base beforeMeasure measureRows afterMeasure
  sizePath : ControlPath .encodeSize p.code.base afterMeasure sizeRows beforeRestore
  restorePath : ControlPath .encodeSize p.code.base beforeRestore restoreRows beforeReturn
  startGrant : AuthorizedRows c p startRows
  measureGrant : AuthorizedRows c p measureRows
  sizeGrant : AuthorizedRows c p sizeRows
  restoreGrant : AuthorizedRows c p restoreRows
  reachedMeasure : beforeMeasure.pc = Routine.measure.address p.code.base
  reachedContinuation : afterMeasure.pc = encodeSizeContinuation p.code.base
  reachedRestore : beforeRestore.pc = Routine.encodeSize.address p.code.base + 0x26#64
  returnsAt : beforeReturn.pc = Routine.encodeSize.address p.code.base + 0x2e#64
  actualReturn : final = measureRet.step beforeReturn
  exits : final.pc = p.returnAddress
  work : startRows.length + measureRows.length + sizeRows.length + restoreRows.length + 1 ≤ c.instructionBound

noncomputable def EncodeSizeSerial.events {p c source} (path : EncodeSizeSerial p c source) : List Event :=
  path.startRows.map (fun row => observation row.2 row.1) ++
    (path.measureRows.map (fun row => observation row.2 row.1) ++
      (path.sizeRows.map (fun row => observation row.2 row.1) ++
        (path.restoreRows.map (fun row => observation row.2 row.1) ++ [observation measureRet path.beforeReturn])))

theorem encode_size_serial {p : Placement} {auth : Authority} {state : State}
    {items data scratch out : Region} {ioff doff : Nat} {rs : Array Record} {payload : ByteArray}
    (valid : (Call.encodeSize items data scratch out ioff doff rs payload).valid state.cpu.mem.read8)
    (place : p.valid (.encodeSize items data scratch out ioff doff rs payload) auth)
    (entry : Entry (.encodeSize items data scratch out ioff doff rs payload) p auth state)
    (stackBytes : p.stack.bytes = 32) :
    let call := Call.encodeSize items data scratch out ioff doff rs payload
    ∃ path : EncodeSizeSerial p call state.cpu,
      call.resultAt path.final.mem.read8 (path.final.reg 10#5).toNat ∧
      (∀ r ∈ calleeSaved, path.final.reg r = state.cpu.reg r) ∧
      (∀ a, ¬p.stack.Contains a → ¬scratch.Contains a → ¬out.Contains a →
        path.final.mem.cells a = state.cpu.mem.cells a) ∧
      (∀ a, scratch.Contains a →
        ¬writtenSlotRange scratch.base (measureCallCutoff rs payload scratch.bytes) rs.size a →
        path.final.mem.cells a = state.cpu.mem.cells a) ∧
      MeasuredSuffix path.final scratch.base rs payload (measureCallCutoff rs payload scratch.bytes) ∧
      (∀ err, rlp_encode_size rs payload scratch.bytes = .error err →
        ∀ a, out.Contains a → path.final.mem.cells a = state.cpu.mem.cells a) := by
  let call := Call.encodeSize items data scratch out ioff doff rs payload
  let start := runEncodeSizePrologue state.cpu
  obtain ⟨nested, nestedLayout, stSP, stScratch, stOut, stFrame, savedRA, savedS1, savedS2⟩ :=
    encode_size_nested_entry valid place entry stackBytes
  have span (off : Nat) (fit : off < byteLength Routine.measure.instructions + 2) :
      encodeSizeContinuation p.code.base ≠ Routine.measure.address p.code.base + BitVec.ofNat 64 off :=
    encode_size_continuation_outside_measure p.code.base fit
  obtain ⟨measureRows, measured, measurePath, measureFuel, continuation, measureGrant, history,
    trace, untouched, measuredWords, measuredStatus⟩ := measure_call_path nestedLayout nested span
  obtain ⟨⟨itemsAt, dataAt, wf, sized⟩, outValid, outAligned, outSize⟩ := valid
  have nestedFixed (r : Crypto.RISCV64.Reg) (saved : r ∈ calleeSaved) :
      measured.reg r = start.reg r := measurePath.measure_saved saved
  obtain ⟨tailRows, beforeRestore, tailPath, tailLen, tailForm, restorePC, tailSaved, answer⟩ :=
    encode_size_tail_control measured continuation ((nestedFixed 9#5 (by decide)).trans stScratch)
      ((nestedFixed 18#5 (by decide)).trans stOut) wf measuredWords measuredStatus
  have tailGrant : AuthorizedRows call p tailRows :=
    encode_size_tail_operands tailForm ((nestedFixed 9#5 (by decide)).trans stScratch)
      ((nestedFixed 18#5 (by decide)).trans stOut) sized.1 sized.2.1 outValid outAligned outSize wf
  have sp : beforeRestore.reg 2#5 = p.stack.base :=
    (tailSaved 2#5 (by decide)).trans ((nestedFixed 2#5 (by decide)).trans stSP)
  have separation := place.2.2.2.2.2.1
  have scratchOut : scratch.Disjoint out := (List.pairwise_cons.mp (List.pairwise_cons.mp separation.1).2).1 out (by simp [call, Call.mutableRegions])
  have stackScratch : p.stack.Disjoint scratch := (List.pairwise_cons.mp separation.1).1 scratch (by simp [call, Call.mutableRegions])
  have stackOut : p.stack.Disjoint out := (List.pairwise_cons.mp separation.1).1 out (by simp [call, Call.mutableRegions])
  have tailFrame (a : Addr) (outside : ¬out.Contains a) : beforeRestore.mem.cells a = measured.mem.cells a := by
    cases eval : rlp_encode_size rs payload scratch.bytes with
    | error err =>
      rw [eval] at answer
      rw [answer.2]
    | ok value =>
      rw [eval] at answer
      rw [answer.2]
      have apart : 8 ≤ (a - out.base).toNat := by
        simpa using slot_byte_outside outValid (off := 0) (by omega) outside
      exact write64_cells_outside _ _ _ _ apart
  have stackKept (a : Addr) (inside : p.stack.Contains a) :
      beforeRestore.mem.cells a = start.mem.cells a :=
    (tailFrame a (fun outside => stackOut a ⟨inside,outside⟩)).trans
      (untouched a (fun h => stackScratch a ⟨inside,written_measure_byte sized.1 h⟩))
  have savedWords (offset : Nat) (fits : offset + 8 ≤ p.stack.bytes) :
      beforeRestore.mem.read64 (p.stack.base + BitVec.ofNat 64 offset) =
      start.mem.read64 (p.stack.base + BitVec.ofNat 64 offset) := by
    apply entry_read64_cells
    intro byte inside
    exact stackKept _ (stack_slot_byte p place.2.1 fits inside)
  have read1 : beforeRestore.mem.read64 (beforeRestore.reg 2#5) = state.cpu.reg 1#5 := by
    rw [sp]
    have word : beforeRestore.mem.read64 p.stack.base = start.mem.read64 p.stack.base := by
      simpa using savedWords 0 (by omega)
    exact word.trans savedRA
  have read9 : beforeRestore.mem.read64 (beforeRestore.reg 2#5 + 8#64) = state.cpu.reg 9#5 := by
    rw [sp]
    exact (savedWords 8 (by omega)).trans savedS1
  have read18 : beforeRestore.mem.read64 (beforeRestore.reg 2#5 + 16#64) = state.cpu.reg 18#5 := by
    rw [sp]
    exact (savedWords 16 (by omega)).trans savedS2
  obtain ⟨restorePath, retPC, finalStep⟩ := encode_size_epilogue_control beforeRestore restorePC
  obtain ⟨ret, finalSP, finalRA, finalS1, finalS2, finalStatus, finalMem⟩ :=
    encode_size_epilogue beforeRestore read1 read9 read18
  have finalRet : (runEncodeSizeEpilogue beforeRestore).pc = p.returnAddress := by
    rw [ret, entry.link]
    exact aligned_link _ entry.linkAligned
  have originalPC : state.cpu.pc = Routine.encodeSize.address p.code.base := entry.pc
  obtain ⟨startBase, baseAligned⟩ := encode_size_stack_base entry stackBytes
  let serial : EncodeSizeSerial p call state.cpu :=
    { beforeMeasure := start, afterMeasure := measured, beforeRestore, beforeReturn := beforeEncodeSizeRet beforeRestore,
      final := runEncodeSizeEpilogue beforeRestore, startRows := positionRows state.cpu encodeSizePrologue,
      measureRows, sizeRows := tailRows, restoreRows := positionRows beforeRestore encodeSizeEpiloguePrefix,
      startPath := encode_size_prologue_control state.cpu originalPC, measurePath, sizePath := tailPath,
      restorePath, startGrant := encode_size_prologue_operands _ place.2.1 baseAligned stackBytes startBase,
      measureGrant := measure_authorized_to_size measureGrant, sizeGrant := tailGrant,
      restoreGrant := encode_size_epilogue_operands _ place.2.1 baseAligned stackBytes sp,
      reachedMeasure := (encode_size_prologue state.cpu originalPC).1,
      reachedContinuation := continuation, reachedRestore := restorePC,
      returnsAt := retPC, actualReturn := finalStep.symm, exits := finalRet,
      work := by
        change 7 + measureRows.length + tailRows.length + 4 + 1 ≤ 2048 * (1 + rs.size)
        omega }
  refine ⟨serial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [call, Call.resultAt, serial, finalStatus, finalMem]
    cases outputEq : rlp_encode_size rs payload scratch.bytes with
    | ok expected =>
      rw [outputEq] at answer
      refine ⟨by rw [answer.1]; rfl, ?_⟩
      rw [answer.2]
      have small : expected < 2^64 := by
        have enough : scratchSize rs.size ≤ scratch.bytes := by
          by_contra short
          have err : rlp_encode_size rs payload scratch.bytes = .error .bufferTooSmall := by
            simp [rlp_encode_size, measure_short rs payload _ (by omega), Except.bind, bind]
          rw [err] at outputEq
          cases outputEq
        have formula := encode_size_exact rs payload scratch.bytes enough
        rw [formula] at outputEq
        split at outputEq
        · cases outputEq
        · rename_i fits
          obtain rfl := Except.ok.inj outputEq
          exact Nat.lt_of_not_ge fits
      simpa using write_word_at measured.mem out.base 0 expected small
    | error err =>
      rw [outputEq] at answer
      rw [answer.1]
      exact Nat.mod_eq_of_lt (by cases err <;> decide)
  · intro reg kept
    change (runEncodeSizeEpilogue beforeRestore).reg reg = state.cpu.reg reg
    by_cases r2 : reg = 2#5
    · subst reg
      rw [finalSP, sp, entry.sp, stackBytes]
      rfl
    by_cases r9 : reg = 9#5
    · subst reg
      exact finalS1
    by_cases r18 : reg = 18#5
    · subst reg
      exact finalS2
    have savedInStart := encode_size_prologue_preserves state.cpu reg kept r2 r9 r18
    have savedInRestore := encode_size_epilogue_preserves beforeRestore reg kept r2 r9 r18
    exact savedInRestore.trans ((tailSaved reg kept).trans ((nestedFixed reg kept).trans savedInStart))
  · intro a outsideStack outsideScratch outsideOut
    change (runEncodeSizeEpilogue beforeRestore).mem.cells a = _
    rw [finalMem, tailFrame a outsideOut]
    exact (untouched a (fun h => outsideScratch (written_measure_byte sized.1 h))).trans
      (stFrame a outsideStack)

  · intro a inside untouchedSlot
    change (runEncodeSizeEpilogue beforeRestore).mem.cells a = _
    rw [finalMem, tailFrame a (fun h => scratchOut a ⟨inside,h⟩)]
    exact (untouched a untouchedSlot).trans
      (stFrame a (fun h => stackScratch a ⟨h,inside⟩))
  · intro i lower upper
    have before := measuredWords i lower upper
    rcases before with ⟨bounded, bytes⟩
    refine ⟨bounded, ?_⟩
    intro lane
    have inside : scratch.Contains (scratch.base + BitVec.ofNat 64 (8 + i * 8 + lane.val)) :=
      written_measure_byte sized.1 ⟨i, lower, upper, lane.val, lane.isLt, rfl⟩
    have eq := tailFrame _ (fun h => scratchOut _ ⟨inside,h⟩)
    rw [← finalMem] at eq
    exact (read8_of_cell _ eq).trans (bytes lane)
  · intro err errEq a inside
    change (runEncodeSizeEpilogue beforeRestore).mem.cells a = _
    rw [finalMem]
    rw [errEq] at answer
    rw [answer.2]
    exact (untouched a (fun h => scratchOut a ⟨written_measure_byte sized.1 h,inside⟩)).trans
      (stFrame a (fun h => stackOut a ⟨h,inside⟩))

#print axioms encode_size_serial

end Rlp.RISCV64
