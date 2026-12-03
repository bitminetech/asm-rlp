import RlpProofs.RISCV64.EncodeAdmissionFrame
import RlpProofs.RISCV64.EncodeMeasuredWords
import RlpProofs.RISCV64.EncodeResult
import RlpProofs.RISCV64.EncodeGateTrace

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 950000

def encodeGateTraceSites (scratch out : Region) (rs : Array Record) (bytes : ByteArray) : List MeasureEventSite :=
  match rlp_measure rs bytes scratch.bytes with
  | .error _ => bareSites [0x18]
  | .ok _ => encoderAdmissionEvents scratch.base out.base (subtreeLength rs bytes 0) out.bytes

structure EncodeGate (p : Placement) (items data scratch out : Region)
    (io bo : Nat) (rs : Array Record) (bytes : ByteArray) (before : CPU) where
  state : CPU
  rows : List (CPU × Op)
  control : ControlPath .encode p.code.base before rows state
  work : rows.length ≤ 11
  grants : AuthorizedRows (.encode items data scratch out io bo rs bytes) p rows
  observed : blockObservations rows = (encodeGateTraceSites scratch out rs bytes).map
    (MeasureEventSite.atBase (Routine.encode.address p.code.base))
  frame : state.mem = before.mem
  regs : ∀ r : Reg, r ∉ [5#5,6#5,7#5,10#5] → state.reg r = before.reg r
  next : match rlp_encode rs bytes scratch.bytes out.bytes with
    | .error err => state.pc = Routine.encode.address p.code.base + 0x146#64 ∧
        state.reg 10#5 = BitVec.ofNat 64 err.code
    | .ok _ => state.pc = Routine.encode.address p.code.base + 0x3a#64 ∧
        state.reg 5#5 = BitVec.ofNat 64 (subtreeLength rs bytes 0) ∧ state.reg 7#5 = 24#64 ∧
        24 + subtreeLength rs bytes 0 < wordLimit ∧ 24 + subtreeLength rs bytes 0 ≤ out.bytes ∧
        scratchSize rs.size ≤ scratch.bytes ∧
        (∀ i < rs.size, WordAt state.mem.read8 scratch.base (8 + 8 * i) (subtreeLength rs bytes i))

theorem encode_gate {p : Placement} {source : CPU} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {bytes : ByteArray}
    (measured : EncodeMeasured p source items data scratch out io bo rs bytes)
    (wf : WellFormed rs bytes) (valid : scratch.Valid) (aligned : scratch.base.toNat % 8 = 0) :
    Nonempty (EncodeGate p items data scratch out io bo rs bytes measured.computed) := by
  let s := measured.computed
  let root := subtreeLength rs bytes 0
  let call := Call.encode items data scratch out io bo rs bytes
  have formula := encode_result_from_admission wf scratch.bytes out.bytes
  cases evaluated : rlp_measure rs bytes scratch.bytes with
  | error err =>
    have nonzero : BitVec.ofNat 64 err.code ≠ 0#64 := by
      have ordinary : err ≠ .ok := by
        intro bad
        subst err
        by_cases short : scratch.bytes < scratchSize rs.size
        · rw [measure_short rs bytes scratch.bytes short] at evaluated
          cases evaluated
        · have theoremEq := measure_sufficient rs bytes scratch.bytes (by omega)
          rw [theoremEq] at evaluated
          split at evaluated <;> cases evaluated
      cases err <;> first | decide | contradiction
    have status : s.reg 10#5 = BitVec.ofNat 64 err.code := by simpa only [evaluated] using measured.status
    have notOK : s.reg 10#5 ≠ 0#64 := by rw [status]; exact nonzero
    obtain ⟨path,exit,kept,mem⟩ := encode_admission_forward s measured.continued notOK
    refine ⟨{
      state := encodeNestedGuard.step s
      rows := [(s,encodeNestedGuard)]
      control := path
      work := by change 1 ≤ 11; decide
      grants := encoder_fetch_row s encodeNestedGuard rfl
      observed := by simpa only [encodeGateTraceSites,evaluated] using encode_gate_forward_trace s measured.continued
      frame := mem
      regs := fun r _ => by
        change (encodeNestedGuard.step s).reg r = s.reg r
        simp only [CPU.reg, kept]
      next := ?_ }⟩
    rw [formula,evaluated]
    refine ⟨exit,?_⟩
    rw [← status]
    simp only [CPU.reg,kept]
  | ok expected =>
    have zero : s.reg 10#5 = 0#64 := by simpa only [evaluated] using measured.status
    have rootWord : WordAt s.mem.read8 (s.reg 19#5) 8 root := by
      rw [measured.scratchPtr]
      exact measured.read_length wf evaluated 0 wf.nonempty
    have cap : WordAt s.mem.read8 (s.reg 20#5) 0 out.bytes := by
      rw [measured.outPtr]
      exact measured.outputAt.2.2.2
    obtain ⟨state,trace,used,mem,mode⟩ :=
      encode_admission_control s measured.continued zero rootWord cap
    obtain ⟨enough,_,_⟩ := encode_measure_success_shape wf evaluated
    have room : 16 ≤ scratch.bytes := by unfold scratchSize at enough; have := wf.nonempty; omega
    have grants := encode_admission_operands s (p := p) (items := items) (data := data) (scratch := scratch)
      (out := out) (io := io) (bo := bo) (rs := rs) (bytes := bytes)
      (root := root) (capacity := out.bytes) measured.scratchPtr measured.outPtr valid aligned room measured.outputAt
    refine ⟨{
      state := state
      rows := encodeAdmissionTrace s root out.bytes
      control := trace
      work := used
      grants := grants
      observed := by
        have actual := encode_gate_trace s measured.continued zero rootWord cap
        have scratchPtr : s.reg 19#5 = scratch.base := measured.scratchPtr
        have outPtr : s.reg 20#5 = out.base := measured.outPtr
        simpa only [encodeGateTraceSites,evaluated,scratchPtr,outPtr] using actual
      frame := mem
      regs := encode_admission_frame s state trace
      next := ?_ }⟩
    rw [formula,evaluated]
    change (match (match encodeCapacityError root out.bytes with
      | some err => Except.error err
      | none => Except.ok (wireSpan (wirePiece rs bytes) 0 rs.size)) with
      | .error err => _
      | .ok _ => _)
    cases available : encodeCapacityError root out.bytes with
    | some err => simpa only [available] using mode
    | none =>
      rw [available] at mode
      have rootFits : 24 + root < wordLimit := by
        by_contra overflow
        simp [encodeCapacityError,show wordLimit ≤ root + 24 by omega] at available
      have outputFits : 24 + root ≤ out.bytes := by
        by_contra no
        simp [encodeCapacityError,show ¬wordLimit ≤ root + 24 by omega,show out.bytes < 24 + root by omega] at available
      exact ⟨mode.1,mode.2.1,mode.2.2,rootFits,outputFits,enough,fun i inside => by
        rw [mem]
        exact measured.read_length wf evaluated i inside⟩

#print axioms encode_gate

end Rlp.RISCV64
