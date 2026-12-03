import RlpProofs.ARM64.EncodeRecordLoad
import RlpProofs.ARM64.EncodeCopyState
import RlpProofs.ARM64.MeasureScratch
import RlpProofs.EncodedPrefix

namespace Rlp.ARM64
open Rlp.Layout Rlp.Reference Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Rlp.Baseline (Event)

/-- At the actual forward-loop head, the output cursor follows the bytes
committed so far and all three read bases refer to their original ABI regions. -/
structure EncodeRecordCursor (base : Addr) (items data scratch output : Region)
    (itemsOffset dataOffset : Nat) (records : Array Record) (bytes : ByteArray)
    (before state : Arm64.State) (i : Nat) : Prop where
  pc : state.pc = base + 0x3f8#64
  index : state.readReg64 .x16 = BitVec.ofNat 64 i
  count : state.readReg64 .x13 = BitVec.ofNat 64 records.size
  table : state.readReg64 .x12 = items.base + BitVec.ofNat 64 itemsOffset
  payload : state.readReg64 .x14 = data.base + BitVec.ofNat 64 dataOffset
  scratchWords : state.readReg64 .x15 = scratch.base + 8#64
  cursor : state.readReg64 .x11 = output.base +
    BitVec.ofNat 64 (24 + (wireSpan (wirePiece records bytes) 0 i).size)
  sourceTable : ItemsAt (machineMemory state) items itemsOffset records
  sourcePayload : ByteListAt (machineMemory state) data dataOffset bytes
  measured : ScratchSuffix state.mem scratch records bytes 0
  outputBytes : Rlp.Layout.EncodedPrefix (machineMemory before) (machineMemory state) output records bytes i
  codeLoaded : (program base).CodeLoaded state.mem
  live : state.status = .Running
  readable : ∀ a, (Region.mk (items.base+BitVec.ofNat 64 itemsOffset) (32*records.size)).Contains a ∨ (Region.mk (data.base+BitVec.ofNat 64 dataOffset) bytes.size).Contains a ∨ scratch.Contains a → state.mem.canRead a 1 = true
  writable : ∀ a, output.Contains a → state.mem.canWrite a 1 = true
  stack : state.sp = before.sp
  vectors : state.vregs = before.vregs
  preserved : nonvolatile state = nonvolatile before

/-- Compose one protected execution fragment per preorder record, then use
the fetched CMP and conditional branch to leave the loop at its real success gate. -/
theorem encode_traverse {P : Addr → Prop} {base ret : Addr} {items data scratch output : Region}
    {itemsOffset dataOffset : Nat} {records : Array Record} {bytes : ByteArray} {i : Nat}
    {before state : Arm64.State}
    (cursor : EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before state i)
    (code : CodeProtected P base) (cost : Nat → Nat) (recordEvents : Nat → List Rlp.Baseline.Event)
    (retireRecord : ∀ j < records.size, ∀ s,
      EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before s j →
      ∃ next trace, ProtectedPrefix P base ret s trace next ∧ trace.length ≤ cost j ∧
        EncodeRecordCursor base items data scratch output itemsOffset dataOffset records bytes before next (j+1) ∧
        (∀ a n, s.mem.canRead a n = true → next.mem.canRead a n = true) ∧ trace = recordEvents j) :
    ∃ endLoop trace, ProtectedPrefix P base ret state trace endLoop ∧
      trace.length ≤ 2 + ((List.range' i (records.size - i)).map cost).sum ∧
      endLoop.pc = base + 0x504#64 ∧ endLoop.status = .Running ∧
      (program base).CodeLoaded endLoop.mem ∧
      Rlp.Layout.EncodedPrefix (machineMemory before) (machineMemory endLoop) output records bytes records.size ∧
      endLoop.sp = before.sp ∧ endLoop.vregs = before.vregs ∧ nonvolatile endLoop = nonvolatile before ∧
      (∀ a n, state.mem.canRead a n = true → endLoop.mem.canRead a n = true) ∧
      trace = (List.range' i (records.size-i)).flatMap recordEvents ++
        [measureEvent (base+0x3f8#64) before.sp, measureEvent (base+0x3fc#64) before.sp] := by
  by_cases more : i < records.size
  · obtain ⟨next, head, step, headCount, stepped, readStep, headEvents⟩ := retireRecord i more state cursor
    obtain ⟨endLoop, tail, body, tailCount, exit, live, mapped, outputBytes, sp, vectors, regs, readable, tailEvents⟩ :=
      encode_traverse stepped code cost recordEvents retireRecord
    have count : records.size - i = (records.size - (i+1)) + 1 := by omega
    refine ⟨endLoop, _, step.append body, ?_, exit, live, mapped, outputBytes, sp, vectors, regs,
      (fun a n h => readable a n (readStep a n h)), ?_⟩
    · rw [List.length_append, count, List.range'_succ]
      simp only [List.map_cons, List.sum_cons, Nat.succ_eq_add_one]
      omega
    · rw [headEvents, tailEvents, count, List.range'_succ, List.flatMap_cons, List.append_assoc]
      rfl
  · have stop : i = records.size := by have := cursor.outputBytes.inside; omega
    subst i
    have actual := encode_record_check (ret := ret) cursor.pc cursor.codeLoaded cursor.live code
    rw [cursor.index, cursor.count, if_pos (Nat.le_refl _)] at actual
    let final := (comparedState state 16 (.reg 13)).setPC (base + 0x504#64)
    have props (q : Arm64.State) (flags : Arm64.PState) (next : Addr) :
        ((q.setPState flags).setPC next).mem = q.mem ∧
        ((q.setPState flags).setPC next).status = q.status := ⟨rfl, rfl⟩
    have fields : final.mem = state.mem ∧ final.status = state.status := props state _ _
    have active : final.status = .Running := fields.2.trans cursor.live
    have retained : (program base).CodeLoaded final.mem := fields.1.symm ▸ cursor.codeLoaded
    have unchanged : machineMemory final = machineMemory state := congrArg Arm64.Memory.read8 fields.1
    have kept : CopyKeepsLoop state final :=
      (copy_loop_flags_kept state _).trans (copy_loop_pc_kept _ _)
    refine ⟨final, _, actual, by simp, rfl, active, retained, ?_, kept.stack.trans cursor.stack,
      kept.vectors.trans cursor.vectors, kept.nonvolatile.trans cursor.preserved, ?_, ?_⟩
    · rw [unchanged]
      exact cursor.outputBytes
    · intro a n read
      rwa [fields.1]
    · simp only [Nat.sub_self, List.range'_zero, List.flatMap_nil, List.nil_append,
        cursor.pc, cursor.stack, BitVec.add_assoc] <;> rfl
termination_by records.size - i
decreasing_by omega

end Rlp.ARM64
