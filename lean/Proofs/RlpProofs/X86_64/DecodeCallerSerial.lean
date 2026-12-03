import RlpProofs.X86_64.DecodeCallerResult
import RlpProofs.X86_64.DecodeCallerTrace
import RlpProofs.X86_64.DecodeScheduled
import RlpProofs.X86_64.EncodeSafeReplay

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open Rlp.RISCV64 (DecodeExit decodeBodyWrites)

abbrev DecoderBodyTrace := Placement → Region → Region → Nat → ByteArray → List Event

def DecodeBodyProof (bodyTrace : DecoderBodyTrace) : Prop :=
  ∀ {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {a : Authority}
    {before prepared : Cpu},
    Entry target .decode (.decode encoded items off input) p a before →
    DecodeCallerFacts p before encoded items off input prepared →
    input.size ≠ 0 →
    ∃ body exit ticks, DecodeBodyReturn input items p a prepared body exit
      (bodyTrace p encoded items off input) ticks ∧
      TraceInitialized (Rlp.RISCV64.DecodeReadable (.decode encoded items off input))
        (fun _ => False) (bodyTrace p encoded items off input) ∧
      (∀ e ∈ bodyTrace p encoded items off input, e.sp = p.stack.base) ∧
      ticks + 32 ≤ (Call.decode encoded items off input).instructionBound

def decoderBodyPublic (trace : DecoderBodyTrace) (p : Placement)
    (encoded items : Region) (off : Nat) (input : ByteArray) : List Event :=
  if input.size = 0 then [] else trace p encoded items off input

def decoderTracePublic (trace : DecoderBodyTrace) (p : Placement)
    (encoded items : Region) (off : Nat) (input : ByteArray) (exit : DecodeExit) : List Event :=
  decodeCallerTracePublic p encoded items input ++ decoderBodyPublic trace p encoded items off input ++
    decodeStatusTrace p.code.base p.stack.base exit ++ decodeRestoreTrace p.code.base p.stack.base

structure DecodeSerialFacts (trace : DecoderBodyTrace) (encoded items : Region) (off : Nat)
    (input : ByteArray) (p : Placement) (a : Authority) (before final : Cpu)
    (raw : List Event) (exit : DecodeExit) : Prop where
  actual : runUntilReturn p.code.base (permits a) sequential
    (Call.decode encoded items off input).instructionBound 0 0 before = some (final, raw)
  traceShape : raw = decoderTracePublic trace p encoded items off input exit
  abi : returned p before final
  result : (Call.decode encoded items off input).resultAt (memory final) (status final)
  status : final.regs.get .rax = BitVec.ofNat 64 exit.status.code
  edits : decodeBytes final.mem = Rlp.ARM64.applyDecodeWrites items.base
    (decodeBytes (decodePushSix p.code.base before).mem) (decodeBodyWrites input items)
  initialized : InitializedReads (.decode encoded items off input) p [] (raw.map Event.public)
  stack : StackTrace p.stack (raw.map Event.public)

private theorem decode_serial_stack
    {call : Call} {p : Placement} {a : Authority} {before : Cpu}
    (entry : Entry target .decode call p a before)
    (encoded items : Region) (input : ByteArray) (exit : DecodeExit)
    {body : List Event} (bodySP : ∀ e ∈ body, e.sp = p.stack.base) :
    StackTrace p.stack
      ((decodeCallerTracePublic p encoded items input ++ body ++
        decodeStatusTrace p.code.base p.stack.base exit ++ decodeRestoreTrace p.code.base p.stack.base).map Event.public) := by
  have bytes : p.stack.bytes = 56 := entry.2.2.2.1
  have valid := entry.2.2.1.2.1
  have allAtBase (trace : List Event) (sp : ∀ e ∈ trace, e.sp = p.stack.base) :
      ∀ e ∈ trace.map Event.public, e.sp = p.stack.base := by
    intro e h
    obtain ⟨x, seen, rfl⟩ := List.mem_map.mp h
    exact sp x seen
  have statusSP : ∀ e ∈ decodeStatusTrace p.code.base p.stack.base exit, e.sp = p.stack.base := by
    intro e member
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
    rfl
  have nonemptySP : ∀ e ∈ (if input.size = 0 then [] else decodeNonemptyTrace p.code.base p.stack.base items.base),
      e.sp = p.stack.base := by
    intro e member
    by_cases empty : input.size = 0
    · simp [empty] at member
    · simp only [if_neg empty, decodeNonemptyTrace, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have prefixSP : ∀ e ∈ decodeHeaderTrace p.code.base p.stack.base encoded.base, e.sp = p.stack.base := by
    intro e member
    simp only [decodeHeaderTrace, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have endStack := decode_restore_stack p.code.base bytes valid
  have statusStack := stack_trace_middle (allAtBase _ statusSP) endStack
  have bodyStack := stack_trace_middle (allAtBase _ bodySP) statusStack
  have argsStack := stack_trace_middle (allAtBase _ nonemptySP) bodyStack
  have headStack := stack_trace_middle (allAtBase _ prefixSP) argsStack
  have saves := decode_save_stack p.code.base bytes valid rfl headStack
  simpa only [decodeCallerTracePublic, List.map_append, List.append_assoc] using saves

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
theorem decode_caller_serial
    {bodyTrace : DecoderBodyTrace} (body : DecodeBodyProof bodyTrace)
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement}
    {a : Authority} {before : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) p a before) :
    ∃ out raw exit, DecodeSerialFacts bodyTrace encoded items off input p a before out raw exit := by
  let c := Call.decode encoded items off input
  let prepared := decodeCallerState p.code.base before input
  let middle := decoderBodyPublic bodyTrace p encoded items off input
  have preparedLoaded (ready : ImageLoaded p.code.base (decodePushSix p.code.base before).mem) :
      ∃ state exit ticks, DecodeBodyReturn input items p a prepared state exit middle ticks ∧
        TraceInitialized (Rlp.RISCV64.DecodeReadable c) (fun _ => False) middle ∧
        (∀ e ∈ middle, e.sp = p.stack.base) ∧ ticks + 32 ≤ c.instructionBound := by
    obtain ⟨facts, _⟩ := decode_caller_prepare entry ready
    by_cases empty : input.size = 0
    · refine ⟨prepared, .empty, 0, ?_, ?_, ?_, ?_⟩
      · simpa only [middle, decoderBodyPublic, if_pos empty] using decode_empty_body facts empty
      · simp [middle, decoderBodyPublic, empty, TraceInitialized]
      · simp [middle, decoderBodyPublic, empty]
      · simp [c, Call.instructionBound, empty]
    · simpa only [middle, decoderBodyPublic, if_neg empty] using body entry facts empty
  -- Keep the already checked caller-save block independent of native loop length.
  have im := decode_pushed_image entry
  obtain ⟨state, exit, ticks, plan, initialized, stack, bound⟩ := preparedLoaded im
  let fuel := 7 + (decodeExitRows exit).length + ticks
  have bound' : fuel + (decodeCallerRows input).length + 6 ≤ c.instructionBound := by
    have statusCost : (decodeExitRows exit).length ≤ 2 := by cases exit <;> decide
    have setupCost : (decodeCallerRows input).length ≤ 16 := by unfold decodeCallerRows; split <;> decide
    dsimp [fuel]
    omega
  let value := fun out trace =>
    trace = middle ++ decodeStatusTrace p.code.base p.stack.base exit ++ decodeRestoreTrace p.code.base p.stack.base ∧
    returned p before out ∧ c.resultAt (memory out) (status out) ∧
    decodeBytes out.mem = Rlp.ARM64.applyDecodeWrites items.base
      (decodeBytes (decodePushSix p.code.base before).mem) (decodeBodyWrites input items) ∧
    out.regs.get .rax = BitVec.ofNat 64 exit.status.code
  obtain ⟨out, suffix, run, shape, abi, result, edits, code⟩ :=
    decode_caller_prefix_run (fuel := fuel) (tick := 0) (post := value) entry (fun facts => by
      obtain ⟨out, suffix, done, shape, abi, result, edits, code⟩ :=
        decode_caller_finish entry facts plan (0 + 6 + (decodeCallerRows input).length)
      refine ⟨out, suffix, done, shape, abi, result, ?_, code⟩
      rw [facts.mem] at edits
      exact edits)
  have actual := runUntilReturn_moreFuel _ _ _ run (c.instructionBound - (fuel + (decodeCallerRows input).length + 6))
  rw [Nat.add_sub_of_le bound'] at actual
  have publicTrace : decodeCallerTrace p.code.base before input ++ suffix =
      decoderTracePublic bodyTrace p encoded items off input exit := by
    rw [decode_caller_public entry, shape]
    simp only [decoderTracePublic, middle, List.append_assoc]
  have statusReads : traceReads (decodeStatusTrace p.code.base p.stack.base exit) = [] := by cases exit <;> rfl
  refine ⟨out, _, exit, ⟨actual, publicTrace, abi, result, code, edits, ?_, ?_⟩⟩
  · rw [publicTrace]
    apply encode_initialized_public
    simpa only [decoderTracePublic, middle, List.append_assoc] using
      (decode_caller_initialization entry initialized statusReads).mono (fun _ impossible => impossible.elim)
  · rw [publicTrace]
    exact decode_serial_stack entry encoded items input exit stack

end Rlp.X86_64
