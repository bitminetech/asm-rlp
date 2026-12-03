import RlpProofs.RISCV64.EncodeDisclosures
import RlpProofs.RISCV64.EncodeFrameField
import RlpProofs.RISCV64.EncodePublicOutput
import RlpProofs.RISCV64.LinkedTraceRecover
import RlpProofs.RISCV64.Expected

namespace Rlp.RISCV64

open Crypto.Baseline (Authority Memory Preserves Region)
open Rlp.Baseline (Event Placement SafeTrace)
open Rlp.Layout Rlp.Reference

abbrev EncodeTracePlan := Placement → Region → Region → Region → Region → Nat → Nat →
  Array Record → ByteArray → List Event

/-- A trace plan describes the linked PCs, data operands and timing inputs.
The Sail fetches and register SP are recovered separately for each call. -/
structure EncodeTraceProof (plan : EncodeTracePlan) : Prop where
  native : ∀ {p : Placement} {a : Authority} {s : State} {items data scratch out : Region}
    {io bo : Nat} {rs : Array Record} {payload : ByteArray},
    (Call.encode items data scratch out io bo rs payload).valid s.cpu.mem.read8 →
    p.valid (.encode items data scratch out io bo rs payload) a →
    Entry (.encode items data scratch out io bo rs payload) p a s →
    p.stack.bytes = 48 →
    ∃ path : EncodeSerial p (.encode items data scratch out io bo rs payload) s.cpu,
      path.events.map stripEvent = plan p items data scratch out io bo rs payload ∧
      path.events.map Event.sp = (p.stack.base + 48#64) ::
        (List.replicate (path.events.length - 2) p.stack.base ++ [p.stack.base + 48#64]) ∧
      SafeTrace (.encode items data scratch out io bo rs payload) p a [] path.events
  same : ∀ {p items data scratch out io bo rs left right},
    SameEncodingShape rs left right → WellFormed rs left → WellFormed rs right →
    plan p items data scratch out io bo rs left = plan p items data scratch out io bo rs right

private theorem public_result_status {rs : Array Record} {l r : ByteArray} {items data scratch out : Region}
    {io bo sl sr : Nat} {ml mr : Memory}
    (same : SameEncodingShape rs l r) (wl : WellFormed rs l) (wr : WellFormed rs r)
    (left : (Call.encode items data scratch out io bo rs l).resultAt ml sl)
    (right : (Call.encode items data scratch out io bo rs r).resultAt mr sr) : sl = sr := by
  have publicSize := public_encode_observation same wl wr scratch.bytes out.bytes
  cases hl : rlp_encode rs l scratch.bytes out.bytes with
  | error f =>
    cases hr : rlp_encode rs r scratch.bytes out.bytes with
    | error g =>
      have eq : f = g := by simpa only [hl, hr, Except.map, Except.error.injEq] using publicSize
      subst g
      simp only [Call.resultAt, hl] at left
      simp only [Call.resultAt, hr] at right
      exact left.trans right.symm
    | ok t => simp [hl, hr, Except.map] at publicSize
  | ok t =>
    cases hr : rlp_encode rs r scratch.bytes out.bytes with
    | error g => simp [hl, hr, Except.map] at publicSize
    | ok u =>
      simp only [Call.resultAt, hl] at left
      simp only [Call.resultAt, hr] at right
      exact left.1.trans right.1.symm

theorem encode_equal_from_trace {plan : EncodeTracePlan} (proof : EncodeTraceProof plan) : Expected.rlp_encode := by
  refine ⟨?_, encode_frame_field, ?_, encode_public_output_field⟩
  · intro c p a s external entry preserves
    obtain ⟨items, data, scratch, out, io, bo, rs, bytes, rfl⟩ := encode_call entry.1
    let c := Call.encode items data scratch out io bo rs bytes
    obtain ⟨final, trace, run, steps, returned, result, supported, timing, stable, _, _, scratchFrame,
      failed, emitted, _⟩ := encode_functional entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1 preserves
    obtain ⟨path, _, _, safe⟩ := proof.native entry.2.1 entry.2.2.1 entry.2.2.2.2 entry.2.2.2.1
    obtain ⟨_, nativeRun, _⟩ := path.runSail entry.2.2.2.2 entry.2.2.1 rfl preserves
    have sameTrace : trace = path.events := congrArg Prod.snd (Option.some.inj (run.symm.trans nativeRun))
    have borrowApart := entry.2.2.1.2.2.2.2.2.1.2
    have separated (r : Region) (mem : r ∈ p.code :: c.inputs) (addr : Crypto.RISCV64.Addr)
        (inside : r.Contains addr) : ¬p.stack.Contains addr ∧ ¬scratch.Contains addr ∧ ¬out.Contains addr := by
      refine ⟨?_, ?_, ?_⟩
      · exact fun stk => borrowApart p.stack List.mem_cons_self r mem addr ⟨stk, inside⟩
      · exact fun write => borrowApart scratch (by simp [c, Call.mutableRegions]) r mem addr ⟨write, inside⟩
      · exact fun write => borrowApart out (by simp [c, Call.mutableRegions]) r mem addr ⟨write, inside⟩
    refine ⟨final, trace, run, returned, result, steps, sameTrace.symm ▸ safe, supported, timing,
      encode_disclosures entry.2.1 result scratchFrame failed emitted, ?_, ?_⟩
    · intro region member addr inside
      obtain ⟨s1,s2,s3⟩ := separated region (List.mem_cons_of_mem _ member) addr inside
      exact stable addr ⟨region, by simp [member], inside⟩ s1 s2 s3
    · intro addr inside
      obtain ⟨s1,s2,s3⟩ := separated p.code List.mem_cons_self addr inside
      exact stable addr ⟨p.code, List.mem_cons_self, inside⟩ s1 s2 s3
  · intro c d p a s u ex ey left right same keepL keepR x tx y ty rx ry
    obtain ⟨items, data, scratch, out, io, bo, rs, l, rfl⟩ := encode_call left.1
    obtain ⟨items', data', scratch', out', io', bo', rs', r, rfl⟩ := encode_call right.1
    simp only [Call.samePublic, Prod.mk.injEq] at same
    obtain ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩, shape⟩ := same
    obtain ⟨lp, stripL, spL, _⟩ := proof.native left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1
    obtain ⟨rp, stripR, spR, _⟩ := proof.native right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1
    obtain ⟨_, runL, _, _, effects, timeL⟩ := lp.runSail left.2.2.2.2 left.2.2.1 rfl keepL
    obtain ⟨_, runR, _, _, _, timeR⟩ := rp.runSail right.2.2.2.2 right.2.2.1 rfl keepR
    have eventsL : tx = lp.events := congrArg Prod.snd (Option.some.inj (rx.symm.trans runL))
    have eventsR : ty = rp.events := congrArg Prod.snd (Option.some.inj (ry.symm.trans runR))
    have wl : WellFormed rs l := left.2.1.1.2.2.1
    have wr : WellFormed rs r := right.2.1.1.2.2.1
    constructor
    · rw [eventsL, eventsR]
      have equalCore := stripL.trans ((proof.same shape wl wr).trans stripR.symm)
      have length : lp.events.length = rp.events.length := by
        simpa only [List.length_map] using congrArg List.length equalCore
      exact linked_events_equal_from_core left.2.2.2.2.image right.2.2.2.2.image left.2.2.2.2.pc
        effects timeL timeR (by rw [spL, spR, length]) equalCore
    · obtain ⟨x', _, nativeL, _, _, valL, _⟩ :=
        encode_functional left.2.1 left.2.2.1 left.2.2.2.2 left.2.2.2.1 keepL
      obtain ⟨y', _, nativeR, _, _, valR, _⟩ :=
        encode_functional right.2.1 right.2.2.1 right.2.2.2.2 right.2.2.2.1 keepR
      have sx : x = x' := congrArg Prod.fst (Option.some.inj (rx.symm.trans nativeL))
      have sy : y = y' := congrArg Prod.fst (Option.some.inj (ry.symm.trans nativeR))
      rw [sx, sy]
      exact public_result_status shape wl wr valL valR

#print axioms encode_equal_from_trace

end Rlp.RISCV64
