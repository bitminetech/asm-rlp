import RlpProofs.X86_64.EncodeSizeSlots
import RlpProofs.X86_64.CallContinuation

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem restore_raw_stack {trace : List Event} {sp : Val}
    (stack : ∀ e ∈ trace, e.sp = sp) : trace = (traceShape trace).map (stackEvent sp) := by
  induction trace with
  | nil => rfl
  | cons event tail ih =>
    change event :: tail = stackEvent sp event.normalized :: (traceShape tail).map (stackEvent sp)
    have spEq := stack event (.head _)
    have eventEq : stackEvent sp event.normalized = event := by
      cases event
      simp [stackEvent, Event.normalized] at spEq ⊢
      exact spEq.symm
    rw [eventEq, ← ih (fun e member => stack e (.tail _ member))]

set_option maxRecDepth 12000 in
/-- The wrapper enters the actual nested callee and resumes the supplied
native continuation at its measured return tick. -/
theorem encode_size_attach
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before : Cpu} {fuel : Nat}
    {post : Cpu → List Event → Prop}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (suffix : ∀ measured : Cpu, ∀ trace : List Event,
      (Call.measure items data scratch itemOffset dataOffset records bytes).resultAt (memory measured) (status measured) →
      measured.rip = place.code.base + 0x371 → measured.regs.get .rsp = before.regs.get .rsp - 24 →
      measured.ms = none → measured.flags.df = before.flags.df →
      measured.regs.get .rbx = before.regs.get .rdx → measured.regs.get .rbp = before.regs.get .rcx →
      (∀ r ∈ calleeSaved, r ≠ .rbx → r ≠ .rbp → measured.regs.get r = before.regs.get r) →
      (∀ addr, ¬ scratch.Contains addr → measured.mem.read addr = (encodeSizeSavedMemory place before).read addr) →
      MeasuredSuffix measured.mem scratch (lengths records bytes) (measureCallCutoff records bytes scratch.bytes) →
      (∀ a, scratch.Contains a →
        ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size a →
        measured.mem.read a = before.mem.read a) →
      TraceInitialized
        (entryReadable (.measure items data scratch itemOffset dataOffset records bytes)
          (encodeSizeMeasurePlace place)) (fun _ => False) trace →
      (∀ event ∈ trace, MeasureEventSite place.code.base event) →
      trace = (measureCallShape place.code.base items.base data.base scratch.base
        (before.regs.get .rsp - 32) itemOffset dataOffset scratch.bytes records bytes).map
          (stackEvent (before.regs.get .rsp - 32)) →
      ∃ out tail, runUntilReturn place.code.base (permits authority) sequential fuel 0
        (6 + trace.length) measured = some (out, tail) ∧ post out (trace ++ tail)) :
    ∃ out head tail, head.length = 6 ∧
      runUntilReturn place.code.base (permits authority) sequential
        (measureFragmentBudget records + fuel + 6) 0 0 before = some (out, head ++ tail) ∧ post out tail ∧
      head = encodeSizePrologueTrace place.code.base (before.regs.get .rsp) := by
  let call := Call.encodeSize items data scratch output itemOffset dataOffset records bytes
  have native := entry.2.2.2.2
  obtain ⟨valid, _, _, _, _, separate, _, _, write⟩ := entry.2.2.1
  have fetch : ∀ row ∈ [(0x360, 1), (0x361, 1), (0x362, 4), (0x366, 3), (0x369, 3), (0x36c, 5)],
      permits authority ⟨.fetch, place.code.base + BitVec.ofNat 64 row.1, row.2⟩ = true := by
    intro row member
    apply encode_size_fetch entry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have safe : canonical (place.code.base + 0x280) = true := by
    apply native.canonicalFootprint
    exact ⟨place.code, by simp, code_address valid (Nat.lt_of_lt_of_le (by decide +kernel) native.codeSize)⟩
  have granted : ∀ delta ∈ [8, 16, 32],
      permits authority ⟨.write, before.regs.get .rsp - BitVec.ofNat 64 delta, 8⟩ = true := by
    intro delta listed
    apply permits_of_lanes
    intro lane inside
    exact (write _ (.inl (encode_size_saved_lane entry delta listed lane inside))).2
  have outside : ∀ delta ∈ [8, 16, 32], ∀ lane < 8,
      ¬ place.code.Contains (before.regs.get .rsp - BitVec.ofNat 64 delta + BitVec.ofNat 64 lane) := by
    intro delta listed lane inside code
    exact separate.2 place.stack (by simp) place.code (by simp) _
      ⟨encode_size_saved_lane entry delta listed lane inside, code⟩
  apply encode_size_call_measure native.pc native.live valid native.codeSize native.loaded safe fetch granted outside
  intro ready pc live loaded rsp rbx rbp kept mem df
  have inner := encode_size_measure_entry entry pc live loaded rsp kept mem df
  obtain ⟨measured, trace, run, result, returned, sp, living, direction, abi, frame, _, shape, observedSP, suffixWords, written, initialized, sites⟩ :=
    measure_fragment inner
  have stopPC : measured.rip = place.code.base + 0x371 := returned
  have stopSP : measured.regs.get .rsp = before.regs.get .rsp - 24 := by
    simp only [sp, rsp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    exact congrArg (before.regs.get .rsp + ·) (show -(32 : Val) + 8 = -24 by decide +kernel)
  have stopB := (abi .rbx (by simp [calleeSaved])).trans rbx
  have stopP := (abi .rbp (by simp [calleeSaved])).trans rbp
  have stopABI (r : GPR) (callee : r ∈ calleeSaved) (b : r ≠ .rbx) (p : r ≠ .rbp) :
      measured.regs.get r = before.regs.get r := by
    have notStack : r ≠ .rsp := by
      intro eq
      subst r
      simp [calleeSaved] at callee
    exact (abi r callee).trans (kept r notStack b p)
  have stopFrame (addr : Val) (out : ¬ scratch.Contains addr) :
      measured.mem.read addr = (encodeSizeSavedMemory place before).read addr :=
    (frame addr out).trans (congrArg (fun m => Mem.read m addr) mem)
  have scratchFrame (a : Val) (inside : scratch.Contains a)
      (unwritten : ¬ writtenSlotRange scratch.base (measureCallCutoff records bytes scratch.bytes) records.size a) :
      measured.mem.read a = before.mem.read a := by
    have outsideFrame : ¬ place.stack.Contains a := fun overlap =>
      (List.pairwise_cons.mp separate.1).1 scratch (by simp [Call.mutableRegions]) a ⟨overlap, inside⟩
    exact (written a unwritten).trans ((congrArg (fun m => Mem.read m a) mem).trans
      (encode_size_frame_preserves entry outsideFrame))
  have fullTrace := restore_raw_stack observedSP
  rw [shape, rsp] at fullTrace
  obtain ⟨out, tail, after, fields⟩ :=
    suffix measured trace result stopPC stopSP living (direction.trans df) stopB stopP stopABI stopFrame suffixWords scratchFrame initialized sites fullTrace
  have atEntry := (runUntilReturn_sequential_tick place.code.base (permits authority)
    (measureFragmentBudget records) 0 6 0 ready).trans run
  exact ⟨out, trace ++ tail, runUntilReturn_attach atEntry after, fields⟩

end Rlp.X86_64
