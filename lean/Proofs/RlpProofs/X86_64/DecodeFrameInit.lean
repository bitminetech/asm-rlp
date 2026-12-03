import RlpProofs.X86_64.DecodeFrame
import RlpProofs.X86_64.MeasureEntry
import RlpProofs.X86_64.TraceMemory
import Mathlib.Tactic.Tauto

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout

private def stackWordLanes (addr : Val) : List Val := (Access.mk .read addr 8).addresses

private theorem decode_save_writes (base sp : Val) :
    traceWrites (decodeSaveTrace base sp) =
      stackWordLanes (sp-8) ++ stackWordLanes (sp-16) ++ stackWordLanes (sp-24) ++
      stackWordLanes (sp-32) ++ stackWordLanes (sp-40) ++ stackWordLanes (sp-48) := by
  simp [decodeSaveTrace, traceWrites, stackEvent, traceMark, Event.public,
    stackWordLanes, Access.addresses, List.append_assoc]

private theorem decode_restore_reads (base sp : Val) :
    traceReads (decodeRestoreTrace base (sp-48)) =
      stackWordLanes (sp-48) ++ stackWordLanes (sp-40) ++ stackWordLanes (sp-32) ++
      stackWordLanes (sp-24) ++ stackWordLanes (sp-16) ++ stackWordLanes (sp-8) ++ stackWordLanes sp := by
  have shifted (a b : Val) (eq : -(48 : Val) + a = -b) : sp - 48 + a = sp - b := by
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, eq, ← BitVec.sub_eq_add_neg]
  change stackWordLanes (sp-48+0) ++ (stackWordLanes (sp-48+8) ++
    (stackWordLanes (sp-48+16) ++ (stackWordLanes (sp-48+24) ++ (stackWordLanes (sp-48+32) ++
      (stackWordLanes (sp-48+40) ++ (stackWordLanes (sp-48+48) ++ [])))))) = _
  have zero : sp - 48 + 0 = sp - 48 := BitVec.add_zero _
  rw [zero, shifted 8 40 (by decide), shifted 16 32 (by decide),
    shifted 24 24 (by decide), shifted 32 16 (by decide), shifted 40 8 (by decide),
    shifted 48 0 (by decide)]
  have zeroSub : sp - 0 = sp := BitVec.sub_zero _
  rw [zeroSub]
  simp only [List.append_nil, List.append_assoc]

theorem decode_restore_initialized {call : Call} {p : Placement} {a : Authority} {s : Cpu}
    (entry : Entry target .decode call p a s) :
    TraceInitialized (entryReadable call p)
      (fun ptr => ptr ∈ traceWrites (decodeSaveTrace p.code.base (s.regs.get .rsp)))
      (decodeRestoreTrace p.code.base p.stack.base) := by
  let sp := s.regs.get .rsp
  have bottom : sp - 48 = p.stack.base := by
    dsimp [sp]
    rw [decode_stack_pointer entry]
    exact BitVec.add_sub_cancel _ _
  rw [← bottom]
  apply traceInitialized_of_reads
  intro ptr h
  by_cases old : ptr ∈ traceWrites (decodeSaveTrace p.code.base sp)
  · exact .inr old
  · have last : ptr ∈ stackWordLanes sp := by
      rw [decode_restore_reads] at h
      rw [decode_save_writes] at old
      simp only [List.mem_append] at h old
      tauto
    refine .inl (.inr (.inr ?_))
    change ptr ∈ (List.range 8).map (fun j => sp + BitVec.ofNat 64 j) at last
    obtain ⟨lane, inside, eq⟩ := List.mem_map.mp last
    have limit : lane < 8 := List.mem_range.mp inside
    have native := entry.2.2.2.2
    have linkValid := entry.2.2.1.2.2.1
    rw [← eq]
    change p.callerLink.Contains (s.regs.get .rsp + BitVec.ofNat 64 lane)
    rw [← native.linkBase]
    exact code_address linkValid (by simpa only [native.linkSize] using limit)

/-- Append the actual body and epilogue while retaining every initialized
stack byte from the six earlier prologue writes. -/
theorem decode_initialized_append {initial previous : Val → Prop} {first tail : List Event}
    (left : TraceInitialized initial previous first)
    (right : TraceInitialized initial previous tail) :
    TraceInitialized initial previous (first ++ tail) := by
  induction first generalizing previous with
  | nil => exact right
  | cons e rest ih =>
    exact ⟨left.1, ih left.2 (right.mono (fun _ old => .inl old))⟩

end Rlp.X86_64
