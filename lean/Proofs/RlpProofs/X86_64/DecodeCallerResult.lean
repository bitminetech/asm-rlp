import RlpProofs.X86_64.DecodeCaller
import RlpProofs.RISCV64.DecodeFrame

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference
open Rlp.RISCV64 (DecodeExit decodeBodyWrites decode_serial_outside)

/-- Status and output furnished by the architecture's native decoder body. -/
def DecodeBodyResult (items : Region) (input : ByteArray) (s : Cpu) (exit : DecodeExit) : Prop :=
  match rlp_decode input items.bytes with
  | .error err => exit.status = err
  | .ok rs => exit = .ok ∧ ItemsAt s.mem.read items 24 rs

theorem decode_result_from_exit {encoded items : Region} {off : Nat} {input : ByteArray}
    {body out : Cpu} {exit : DecodeExit}
    (result : DecodeBodyResult items input body exit)
    (mem : out.mem = body.mem)
    (statusReg : out.regs.get .rax = BitVec.ofNat 64 exit.status.code) :
    (Call.decode encoded items off input).resultAt (memory out) (status out) := by
  have statusWord : status out = exit.status.code := by
    rw [status, statusReg, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    cases exit <;> decide
  cases value : rlp_decode input items.bytes with
  | error err =>
    simp only [DecodeBodyResult, value] at result
    simp only [Call.resultAt, value]
    exact statusWord.trans (congrArg Status.code result)
  | ok rs =>
    simp only [DecodeBodyResult, value] at result
    simp only [Call.resultAt, value, statusWord, result.1, Rlp.RISCV64.DecodeExit.status]
    refine ⟨rfl, ?_⟩
    change ItemsAt out.mem.read items 24 rs
    rw [mem]
    exact result.2

/-- With output-table writes separated from the stack, the successful or
partial decoder body leaves the prologue's actual saved words in place. -/
theorem decode_body_keeps_stack
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {place : Placement} {authority : Authority} {before prepared out : Cpu}
    (entry : Entry target .decode (.decode encoded items off input) place authority before)
    (saved : prepared.mem = (decodePushSix place.code.base before).mem)
    (writes : decodeBytes out.mem =
      Rlp.ARM64.applyDecodeWrites items.base (decodeBytes prepared.mem) (decodeBodyWrites input items)) :
    ∀ ptr, place.stack.Contains ptr →
      out.mem.read ptr = (decodePushSix place.code.base before).mem.read ptr := by
  intro ptr lane
  have placeOK := entry.2.2.1.2.2.2.2.2.1
  have apart : ¬ items.Contains ptr := fun hit =>
    (List.pairwise_cons.mp placeOK.1).1 items (by simp [Call.mutableRegions]) ptr ⟨lane, hit⟩
  have targetMem := congrArg (fun m : Arm64.Memory => m.read8 ptr) writes
  exact targetMem.trans ((decode_serial_outside (decodeBytes prepared.mem) input entry.2.1.2.1 apart).trans
    (congrArg (fun m : Mem => m.read ptr) saved))

structure DecodeBodyReturn (input : ByteArray) (items : Region) (p : Placement)
    (a : Authority) (prepared body : Cpu) (exit : DecodeExit) (events : List Event) (ticks : Nat) : Prop where
  location : body.rip = p.code.base + BitVec.ofNat 64 (DecodePoint.exit exit).x86Offset
  image : ImageLoaded p.code.base body.mem
  live : body.ms = none
  direction : body.flags.df = prepared.flags.df
  cursor : body.regs.get .rsp = prepared.regs.get .rsp
  emptyStatus : exit = .empty → body.regs.get .rax = 2
  edits : decodeBytes body.mem =
    Rlp.ARM64.applyDecodeWrites items.base (decodeBytes prepared.mem) (decodeBodyWrites input items)
  result : DecodeBodyResult items input body exit
  prefixRun : ∀ fuel tick final tail,
    runUntilReturn p.code.base (permits a) sequential fuel 0 (tick + ticks) body = some (final, tail) →
    runUntilReturn p.code.base (permits a) sequential (fuel + ticks) 0 tick prepared =
      some (final, events ++ tail)

theorem decode_caller_finish
    {encoded items : Region} {off : Nat} {input : ByteArray}
    {p : Placement} {a : Authority} {before prepared body : Cpu}
    {exit : DecodeExit} {events : List Event} {ticks : Nat}
    (entry : Entry target .decode (.decode encoded items off input) p a before)
    (preparedFacts : DecodeCallerFacts p before encoded items off input prepared)
    (bodyFacts : DecodeBodyReturn input items p a prepared body exit events ticks)
    (tick : Nat) :
    ∃ out trace,
      runUntilReturn p.code.base (permits a) sequential
        (7 + (decodeExitRows exit).length + ticks) 0 tick prepared = some (out, trace) ∧
      trace = events ++ decodeStatusTrace p.code.base p.stack.base exit ++
        decodeRestoreTrace p.code.base p.stack.base ∧
      returned p before out ∧ (Call.decode encoded items off input).resultAt (memory out) (status out) ∧
      decodeBytes out.mem =
        Rlp.ARM64.applyDecodeWrites items.base (decodeBytes prepared.mem) (decodeBodyWrites input items) ∧
      out.regs.get .rax = BitVec.ofNat 64 exit.status.code := by
  have bodySP := bodyFacts.cursor.trans preparedFacts.cursor
  have stackBase : body.regs.get .rsp = p.stack.base := by
    rw [bodySP, decode_stack_pointer entry, BitVec.add_sub_cancel]
  obtain ⟨out, tail, run, shape, abi, mem, code⟩ :=
    decode_exit_to_caller entry exit (tick + ticks) bodyFacts.location bodyFacts.image bodyFacts.live
      bodyFacts.emptyStatus (bodyFacts.direction.trans preparedFacts.direction) bodySP
      (decode_body_keeps_stack entry preparedFacts.mem bodyFacts.edits)
  refine ⟨out, events ++ tail, bodyFacts.prefixRun _ _ _ _ run, ?_, abi,
    decode_result_from_exit bodyFacts.result mem code, ?_, code⟩
  · rw [shape, decode_exit_public exit bodyFacts.location, stackBase, List.append_assoc]
  · rw [mem]
    exact bodyFacts.edits

theorem decode_empty_body
    {encoded items : Region} {off : Nat} {input : ByteArray} {p : Placement} {a : Authority}
    {before prepared : Cpu}
    (facts : DecodeCallerFacts p before encoded items off input prepared)
    (empty : input.size = 0) :
    DecodeBodyReturn input items p a prepared prepared .empty [] 0 := by
  obtain ⟨pc, status⟩ := facts.empty empty
  refine ⟨pc, facts.image, facts.live, rfl, rfl, fun _ => status, ?_, ?_, ?_⟩
  · simp [decodeBodyWrites, empty, Rlp.ARM64.applyDecodeWrites]
  · simp [DecodeBodyResult, rlp_decode, empty, Rlp.RISCV64.DecodeExit.status]
  · intro fuel tick final tail run
    exact run

end Rlp.X86_64
