import RlpProofs.X86_64.EncodeSizeCall
import RlpProofs.X86_64.EncodeSizeEpilogue
import RlpProofs.X86_64.EncodeSizeResult

namespace Rlp.X86_64

open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

theorem encode_size_fixed_pc
    {call : Call} {place : Placement} {authority : Authority} {before : Cpu}
    (entry : Entry target .encodeSize call place authority before)
    {offset : Nat} (inside : offset < image.size) :
    canonical (place.code.base + BitVec.ofNat 64 offset) = true := by
  apply entry.2.2.2.2.canonicalFootprint
  exact ⟨place.code, by simp, code_address entry.2.2.1.1
    (Nat.lt_of_lt_of_le inside entry.2.2.2.2.codeSize)⟩

theorem encode_size_frame_loaded
    {call : Call} {place : Placement} {authority : Authority} {before state : Cpu}
    (entry : Entry target .encodeSize call place authority before)
    (same : ∀ a, place.code.Contains a → state.mem.read a = before.mem.read a) :
    ImageLoaded place.code.base state.mem := by
  intro site member
  rw [← entry.2.2.2.2.loaded site member]
  obtain ⟨routine, _, checked⟩ := List.mem_flatMap.mp member
  have bound := (site_checked checked).1
  apply Array.ext
  · simp [readBytes]
  · intro i h other
    simp only [readBytes, Array.getElem_ofFn]
    apply congrArg UInt8.ofBitVec
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have lane : i < site.length := by simpa [readBytes] using h
    have fits := entry.2.2.2.2.codeSize
    unfold Site.next at bound
    exact code_address entry.2.2.1.1 (by omega)

theorem encode_size_measure_frame
    {items data scratch output : Region} {itemOffset dataOffset : Nat}
    {records : Array Record} {bytes : ByteArray}
    {place : Placement} {authority : Authority} {before measured : Cpu}
    (entry : Entry target .encodeSize
      (.encodeSize items data scratch output itemOffset dataOffset records bytes) place authority before)
    (frame : ∀ a, ¬ scratch.Contains a → measured.mem.read a = (encodeSizeSavedMemory place before).read a) :
    ImageLoaded place.code.base measured.mem ∧
      (∀ a, place.stack.Contains a → measured.mem.read a = (encodeSizeSavedMemory place before).read a) := by
  have sep := entry.2.2.1.2.2.2.2.2.1
  constructor
  · apply encode_size_frame_loaded entry
    intro a code
    have notScratch : ¬ scratch.Contains a := fun overlap =>
      sep.2 scratch (by simp [Call.mutableRegions]) place.code (by simp) a ⟨overlap, code⟩
    have notStack : ¬ place.stack.Contains a := fun overlap =>
      sep.2 place.stack (by simp) place.code (by simp) a ⟨overlap, code⟩
    exact (frame a notScratch).trans (encode_size_frame_preserves entry notStack)
  · intro a stack
    exact frame a (fun scratchLane =>
      (List.pairwise_cons.mp sep.1).1 scratch (by simp [Call.mutableRegions]) a ⟨stack, scratchLane⟩)

set_option maxRecDepth 12000 in
/-- Native measure failure skips the output calculation and restores the
outer entry ABI without any post-measure memory changes. -/
theorem encode_size_after_failure
    {call : Call} {place : Placement} {authority : Authority} {before measured : Cpu} (tick : Nat)
    (entry : Entry target .encodeSize call place authority before)
    (pc : measured.rip = place.code.base + 0x371) (live : measured.ms = none)
    (loaded : ImageLoaded place.code.base measured.mem) (failed : measured.regs.get .rax ≠ 0)
    (stack : measured.regs.get .rsp = before.regs.get .rsp - 24)
    (saved : ∀ a, place.stack.Contains a →
      measured.mem.read a = (encodeSizeSavedMemory place before).read a) :
    ∃ out trace, runUntilReturn place.code.base (permits authority) sequential 6 0 tick measured = some (out, trace) ∧
      out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
      out.regs.get .rbp = before.regs.get .rbp ∧ out.regs.get .rbx = before.regs.get .rbx ∧
      out.mem = measured.mem ∧ out.ms = none ∧ out.flags.df = measured.flags.df ∧
      (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → out.regs.get r = measured.regs.get r) ∧
      trace = encodeSizeStatusTrace place.code.base (before.regs.get .rsp - 24) ++
        encodeSizeReturnTrace place.code.base (before.regs.get .rsp - 24) := by
  let post := fun out : Cpu => fun trace : List Event =>
    out.rip = place.returnAddress ∧ out.regs.get .rsp = before.regs.get .rsp + 8 ∧
    out.regs.get .rbp = before.regs.get .rbp ∧ out.regs.get .rbx = before.regs.get .rbx ∧
    out.mem = measured.mem ∧ out.ms = none ∧ out.flags.df = measured.flags.df ∧
    (∀ r, r ≠ .rsp → r ≠ .rbp → r ≠ .rbx → out.regs.get r = measured.regs.get r) ∧
    trace = encodeSizeReturnTrace place.code.base (before.regs.get .rsp - 24)
  obtain ⟨out, start, tail, _, run, result, observed⟩ :=
    encode_size_check_status (post := post) (fuel := 4) (tick := tick) pc loaded live
      (encode_size_fixed_pc entry (offset := 0x38b) (by decide +kernel))
      (encode_size_fetch entry (off := 0x371) (by decide +kernel))
      (encode_size_fetch entry (off := 0x374) (by decide +kernel))
      (by
        intro state next running mem regs direction
        rw [if_neg failed] at next
        obtain ⟨out, trace, actual, returned, sp, p, b, untouched, living, df, _, kept, retTrace⟩ :=
          encode_size_return_from_saved entry (tick + 2) next (mem.symm ▸ loaded) running
            (by rw [regs, stack]) (by rwa [mem])
        refine ⟨out, trace, actual, returned, sp, p, b, untouched.trans mem, living, df.trans direction, ?_, retTrace⟩
        intro r stackReg rbp rbx
        rw [kept r stackReg rbp rbx, regs])
  obtain ⟨rip, sp, p, b, mem, live, df, regs, retTrace⟩ := result
  refine ⟨out, start ++ tail, run, rip, sp, p, b, mem, live, df, regs, ?_⟩
  rw [observed, retTrace, stack]

theorem encode_size_of_measure_error {records : Array Record} {bytes : ByteArray} {capacity : Nat}
    {err : Status} (failed : rlp_measure records bytes capacity = .error err) :
    rlp_encode_size records bytes capacity = .error err ∧ err.code ≠ 0 := by
  constructor
  · simp [rlp_encode_size, failed, bind, Except.bind]
  · by_cases short : capacity < scratchSize records.size
    · rw [measure_short records bytes capacity short] at failed
      cases failed
      decide
    · rw [measure_sufficient records bytes capacity (by omega)] at failed
      split at failed
      · cases failed
        decide
      · contradiction

theorem encode_size_of_measure_ok {records : Array Record} {bytes : ByteArray} {capacity : Nat}
    {sizes : Array Nat} (success : rlp_measure records bytes capacity = .ok sizes) :
    rlp_encode_size records bytes capacity =
      if wordLimit ≤ sizes[0]?.getD 0 + 24 then .error .lengthOverflow
      else .ok (sizes[0]?.getD 0 + 24) := by
  simp only [rlp_encode_size, success, bind, Except.bind]
  rw [Nat.add_comm]
  simp [pure, Except.pure]

end Rlp.X86_64
