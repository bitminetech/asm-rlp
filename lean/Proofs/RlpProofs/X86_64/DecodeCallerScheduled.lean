import RlpProofs.X86_64.DecodeCallerSerial

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open Rlp.RISCV64 (DecodeExit decodeBodyWrites decode_serial_size_word decode_serial_outside)

private theorem decode_untouched_after_edits
    {input : ByteArray} {items : Region} {prepared final : Mem} {ptr : Val}
    (valid : items.Valid) (outside : ¬ items.Contains ptr)
    (effect : decodeBytes final = Rlp.ARM64.applyDecodeWrites items.base
      (decodeBytes prepared) (decodeBodyWrites input items)) :
    final.read ptr = prepared.read ptr := by
  have equal := congrArg (fun m : Arm64.Memory => m.read8 ptr) effect
  exact equal.trans (decode_serial_outside (decodeBytes prepared) input
    (items := items) (addr := ptr) valid outside)

theorem decode_serial_frame
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement}
    {a : Authority} {before out : Cpu} {ptr : Val}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    (edits : decodeBytes out.mem = Rlp.ARM64.applyDecodeWrites items.base
      (decodeBytes (decodePushSix p.code.base before).mem) (decodeBodyWrites input items))
    (stack : ¬ p.stack.Contains ptr) (table : ¬ items.Contains ptr) :
    out.mem.read ptr = before.mem.read ptr := by
  have changed : out.mem.read ptr = (decodePushSix p.code.base before).mem.read ptr :=
    decode_untouched_after_edits (input := input) (items := items)
      (prepared := (decodePushSix p.code.base before).mem) (final := out.mem) (ptr := ptr)
      entry.2.1.2.1 table edits
  exact changed.trans (decode_pushed_frame entry (a := ptr) stack)

private theorem decode_edits_congr
    (before prepared current : Mem) (base ptr : Val) (writes : List Rlp.ARM64.DecodeWrite)
    (same : prepared.read ptr = before.read ptr)
    (effect : decodeBytes current = Rlp.ARM64.applyDecodeWrites base (decodeBytes prepared) writes) :
    current.read ptr = (Rlp.ARM64.applyDecodeWrites base (decodeBytes before) writes).read8 ptr := by
  have equal := congrArg (fun m : Arm64.Memory => m.read8 ptr) effect
  exact equal.trans (Rlp.ARM64.applyDecodeWrites_sameByte base writes
    (m := decodeBytes prepared) (n := decodeBytes before) (addr := ptr) same)

theorem decode_output_edits
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement}
    {a : Authority} {before out : Cpu} {ptr : Val}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    (inside : items.Contains ptr)
    (edits : decodeBytes out.mem = Rlp.ARM64.applyDecodeWrites items.base
      (decodeBytes (decodePushSix p.code.base before).mem) (decodeBodyWrites input items)) :
    out.mem.read ptr = (Rlp.ARM64.applyDecodeWrites items.base (decodeBytes before.mem)
      (decodeBodyWrites input items)).read8 ptr := by
  have sep := entry.2.2.1.2.2.2.2.2.1
  have away : ¬ p.stack.Contains ptr := fun hit =>
    (List.pairwise_cons.mp sep.1).1 items (by simp [Call.mutableRegions]) ptr ⟨hit, inside⟩
  exact decode_edits_congr before.mem (decodePushSix p.code.base before).mem out.mem
    items.base ptr (decodeBodyWrites input items) (decode_pushed_frame entry (a := ptr) away) edits

structure DecodedRun (bodyTrace : DecoderBodyTrace) (encoded items : Region) (off : Nat) (input : ByteArray)
    (p : Placement) (a : Authority) (external : Nat → Memory → Memory)
    (before out : Cpu) (trace : List Rlp.Baseline.Event) (exit : DecodeExit) : Prop where
  actual : target.run p a external (Call.decode encoded items off input).instructionBound before = some (out, trace)
  traceShape : trace = (decoderTracePublic bodyTrace p encoded items off input exit).map Event.public
  abi : target.returned p before out
  result : (Call.decode encoded items off input).resultAt (target.memory out) (target.status out)
  status : out.regs.get .rax = BitVec.ofNat 64 exit.status.code
  budget : trace.length ≤ (Call.decode encoded items off input).instructionBound
  safe : SafeTrace (.decode encoded items off input) p a [] trace
  effects : target.callsAndEffects .decode before trace
  timing : target.timing before trace
  disclosures : target.disclosures (.decode encoded items off input) before out trace
  inputs : ∀ ptr, encoded.Contains ptr → out.mem.read ptr = before.mem.read ptr
  code : ∀ ptr, p.code.Contains ptr → out.mem.read ptr = before.mem.read ptr
  output : ∀ ptr, items.Contains ptr →
    out.mem.read ptr = (Rlp.ARM64.applyDecodeWrites items.base (decodeBytes before.mem)
      (decodeBodyWrites input items)).read8 ptr

set_option maxRecDepth 18000 in
set_option maxHeartbeats 1700000 in
theorem decode_caller_scheduled
    {bodyTrace : DecoderBodyTrace} (body : DecodeBodyProof bodyTrace)
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement}
    {a : Authority} {before : Cpu} {external : Nat → Memory → Memory}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    (schedule : Preserves (p.footprint (.decode encoded items off input)) external) :
    ∃ out trace exit, DecodedRun bodyTrace encoded items off input p a external before out trace exit := by
  let c := Call.decode encoded items off input
  let localAuthority := scopedAuthority p c a
  have scopedEntry := entry_scope entry
  obtain ⟨serial, raw, exit, facts⟩ := decode_caller_serial body (entry_restrict scopedEntry)
  obtain ⟨out, actual, agree, abi, value⟩ :=
    decode_schedule_run scopedEntry facts.actual facts.abi facts.result schedule
  have wide := scheduledRun_scope_widen actual
  have serialScope := runUntilReturn_widen facts.actual (target := permits localAuthority)
    (fun _ allowed => permits_restrict_widen allowed)
  have safe := decode_safe_trace entry serialScope facts.initialized facts.stack
  have pc : before.rip = p.code.base + BitVec.ofNat 64 Routine.decode.offset := entry.2.2.2.2.pc
  have starts : (before.rip - p.code.base).toNat ∈ decoderStarts := by
    rw [pc]
    rw [show BitVec.ofNat 64 Routine.decode.offset = 0#64 by decide +kernel, BitVec.add_zero, BitVec.sub_self]
    decide +kernel
  have sites := decoder_run_sites starts facts.actual
  obtain ⟨effects, timing⟩ := decoder_effects_timing_of_sites pc entry.2.2.2.2.loaded sites
  have registers := congrArg Cpu.regs agree.1
  have statusWord := (congrArg (Regs.get · .rax) registers).symm.trans facts.status
  have output (addr : Val) (inside : items.Contains addr) :
      out.mem.read addr = (Rlp.ARM64.applyDecodeWrites items.base (decodeBytes before.mem)
        (decodeBodyWrites input items)).read8 addr :=
    (agree.2 addr ⟨items, by simp [c, Call.mutableRegions], inside⟩).symm.trans
      (decode_output_edits entry inside facts.edits)
  have sep := entry.2.2.1.2.2.2.2.2.1
  have frame (r : Region) (member : r ∈ p.code :: c.inputs) (ptr : Val) (inside : r.Contains ptr) :
      out.mem.read ptr = before.mem.read ptr := by
    have scope : p.footprint c ptr := by
      rcases List.mem_cons.mp member with rfl | h
      · exact ⟨p.code, by simp, inside⟩
      · exact ⟨r, by simp [h], inside⟩
    exact (agree.2 ptr scope).symm.trans (decode_serial_frame entry facts.edits
      (fun hit => sep.2 p.stack (by simp) r member ptr ⟨hit, inside⟩)
      (fun hit => sep.2 items (by simp [c, Call.mutableRegions]) r member ptr ⟨hit, inside⟩))
  have size := entry.2.1.2
  have disclose : target.disclosures c before out (raw.map Event.public) := by
    refine ⟨value, ?_⟩
    intro ptr isHeader
    have fits : items.Contains ptr := by
      have extent := size.2.2.1
      change items.base.toNat ≤ ptr.toNat ∧ ptr.toNat < items.base.toNat + 8 at isHeader
      change items.base.toNat ≤ ptr.toNat ∧ ptr.toNat < items.base.toNat + items.bytes
      omega
    exact (output ptr fits).trans (decode_serial_size_word (decodeBytes before.mem) input (items := items) (addr := ptr) size isHeader)
  refine ⟨out, raw.map Event.public, exit, ⟨wide, congrArg (List.map Event.public) facts.traceShape,
    abi, value, statusWord, ?_, safe, effects, timing, disclose,
    frame encoded (by simp [c, Call.inputs]), frame p.code (by simp), output⟩⟩
  rw [List.length_map]
  exact runUntilReturn_length facts.actual

end Rlp.X86_64
