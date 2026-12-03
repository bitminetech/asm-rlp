import RlpProofs.X86_64.DecodeCallerScheduled
import RlpProofs.X86_64.Expected

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

namespace Rlp.X86_64
open X86 Crypto.Baseline Rlp.Baseline Rlp.Layout Rlp.Reference

private theorem decode_call_cases {c : Call} (fn : function c = .decode) :
    ∃ encoded items off input, c = .decode encoded items off input := by
  cases c <;> simp [function] at fn
  exact ⟨_, _, _, _, rfl⟩

private theorem decode_calls_eq {c d : Call} (left : function c = .decode) (right : function d = .decode)
    (samePublic : c.samePublic d) : c = d := by
  obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases left
  obtain ⟨f, j, p, c, rfl⟩ := decode_call_cases right
  obtain ⟨rfl, rfl, rfl, rfl⟩ := samePublic
  rfl

private theorem decode_results_status {c : Call} (kind : function c = .decode) {before after : Cpu}
    (first : c.resultAt (memory before) (status before))
    (second : c.resultAt (memory after) (status after)) :
    status before = status after := by
  obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases kind
  cases value : rlp_decode b i.bytes with
  | error error =>
    simp only [Call.resultAt, value] at first second
    exact (show status before = error.code from first).trans (show status after = error.code from second).symm
  | ok rows =>
    simp only [Call.resultAt, value] at first second
    exact (show status before = 0 ∧ ItemsAt _ i 24 rows from first).1.trans
      (show status after = 0 ∧ ItemsAt _ i 24 rows from second).1.symm

/-- Conclude the frozen x86 ABI theorem from the native decoder body's
retirement, memory edits and public initialized trace. -/
theorem decoder_equal_of_body {trace : DecoderBodyTrace} (body : DecodeBodyProof trace) :
    Expected.rlp_decode := by
  constructor
  · intro c p a s external entry keep
    obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases entry.1
    obtain ⟨out, events, exit, facts⟩ := decode_caller_scheduled body entry keep
    refine ⟨out, events, facts.actual, facts.abi, facts.result, facts.budget, facts.safe,
      facts.effects, facts.timing, facts.disclosures, ?_, facts.code⟩
    intro r member
    have eq : r = e := by simpa [Call.inputs] using member
    subst r
    exact facts.inputs
  · intro c p a s entry final events actual ptr stack outside
    obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases entry.1
    obtain ⟨out, raw, _, facts⟩ := decode_caller_serial body entry
    change scheduledRun p a (fun _ m => m) _ s = _ at actual
    rw [scheduledRun_idle, facts.actual] at actual
    have same : out = final := congrArg Prod.fst (Option.some.inj actual)
    subst final
    exact decode_serial_frame entry facts.edits stack (outside i (by simp [Call.mutableRegions]))
  · intro c d p a s u ex ey left right samePublic keepX keepY x tx y ty xRun yRun
    obtain rfl := decode_calls_eq left.1 right.1 samePublic
    obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases left.1
    obtain ⟨actualX, rawX, exitX, first⟩ := decode_caller_scheduled body left keepX
    obtain ⟨actualY, rawY, exitY, second⟩ := decode_caller_scheduled body right keepY
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (xRun.symm.trans first.actual))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (yRun.symm.trans second.actual))
    have sameStatus := decode_results_status left.1 first.result second.result
    have codeX : status x = exitX.status.code := by
      rw [status, first.status, BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      cases exitX <;> decide
    have codeY : status y = exitY.status.code := by
      rw [status, second.status, BitVec.toNat_ofNat]
      apply Nat.mod_eq_of_lt
      cases exitY <;> decide
    have sameExit : exitX = exitY := decode_exit_code_inj (codeX.symm.trans (sameStatus.trans codeY))
    exact ⟨by rw [first.traceShape, second.traceShape, sameExit], sameStatus⟩
  · intro c d p a s u ex ey left right samePublic keepX keepY x tx y ty xRun yRun region loan ptr inside _ before
    obtain rfl := decode_calls_eq left.1 right.1 samePublic
    obtain ⟨e, i, o, b, rfl⟩ := decode_call_cases left.1
    have sameRegion : region = i := by simpa [Call.mutableRegions] using loan
    subst region
    obtain ⟨actualX, rawX, _, first⟩ := decode_caller_scheduled body left keepX
    obtain ⟨actualY, rawY, _, second⟩ := decode_caller_scheduled body right keepY
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (xRun.symm.trans first.actual))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (yRun.symm.trans second.actual))
    exact (first.output ptr inside).trans
      ((Rlp.ARM64.applyDecodeWrites_sameByte i.base (Rlp.RISCV64.decodeBodyWrites b i)
        (m := decodeBytes s.mem) (n := decodeBytes u.mem) (addr := ptr) before).trans
        (second.output ptr inside).symm)

end Rlp.X86_64
