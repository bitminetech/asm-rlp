import RlpProofs.X86_64.Native

namespace Rlp.X86_64

open X86
open Crypto.Baseline (Region)
open Rlp.Baseline (Function Target)

def allowedRoutine (entry : Function) (callee : Routine) : Prop :=
  callee = routine entry ∨ (entry = .encodeSize ∨ entry = .encode) ∧ callee = .measure

/-- Instructions in the entry image and the local measure helper use only the
decoded scalar instruction forms. A relative call goes to measure, and all
other direct control transfers stay inside the current routine. -/
def supportedEffects (entry : Function) (state : Cpu) (trace : List Rlp.Baseline.Event) : Prop :=
  let base := state.rip - BitVec.ofNat 64 (routine entry).offset
  ∀ event ∈ trace, ∃ r site form,
    allowedRoutine entry r ∧ site ∈ r.sites ∧ event.pc = base + BitVec.ofNat 64 site.offset ∧
      fetchForm base { state with rip := event.pc } = some (form, site.length) ∧
      r.validEdge site form = true

inductive TimingClass where
  | scalar
  | publicLength
  deriving DecidableEq

/-- Variable bit-scan and CL-shift operands belong to the public length class.
The ISA/profile statement tracks decoded instructions and their public
classes, with actual byte addresses in the trace. -/
def timingClass : Form → TimingClass
  | .scan .. | .shift _ _ _ .cl => .publicLength
  | _ => .scalar

def publicLengthSites : List Nat := [0x2eb, 0x334, 0x473, 0x499, 0x515, 0x53d]

set_option maxRecDepth 10000 in
/-- Every declared variable-latency site is the corresponding operation in
the linked image. -/
theorem publicLengthSites_decoded : publicLengthSites.all (fun offset =>
    match imageDecode offset with
    | some (form, _) => decide (timingClass form = .publicLength)
    | none => false) = true := by decide +kernel

def scalarTiming (state : Cpu) (trace : List Rlp.Baseline.Event) : Prop :=
  ∃ r : Routine, let base := state.rip - BitVec.ofNat 64 r.offset
    ∀ event ∈ trace, ∃ off form length,
      event.pc = base + BitVec.ofNat 64 off ∧
      fetchForm base { state with rip := event.pc } = some (form, length) ∧
      event.fetched = (Access.mk .fetch event.pc length).addresses ∧
      (timingClass form = .publicLength → off ∈ publicLengthSites)

def status (state : Cpu) : Nat := (state.regs.get .rax).toNat

private def preservesRegion (before after : Cpu) (r : Region) : Prop :=
  ∀ address, r.Contains address → memory after address = memory before address

/-- Results come from native memory and RAX. Encoding refusal leaves the
published output intact, and both encoders preserve the capacity header. -/
def disclosures (call : Rlp.Layout.Call) (before after : Cpu) (_ : List Rlp.Baseline.Event) : Prop :=
  call.resultAt (memory after) (status after) ∧
  match call with
  | .decode _ items .. => preservesRegion before after ⟨items.base, 8⟩
  | .measure _ _ scratch .. => preservesRegion before after ⟨scratch.base, 8⟩
  | .encodeSize _ _ scratch out .. =>
    preservesRegion before after ⟨scratch.base, 8⟩ ∧
      (status after ≠ 0 → preservesRegion before after out)
  | .encode _ _ scratch out _ _ records data =>
    preservesRegion before after ⟨scratch.base, 8⟩ ∧
    preservesRegion before after ⟨out.base, 8⟩ ∧
    match Rlp.Reference.rlp_encode records data scratch.bytes out.bytes with
    | .error _ => preservesRegion before after out
    | .ok bytes => ∀ address, out.Contains address →
      ¬ (Region.mk (out.base + 8) (16 + bytes.size)).Contains address →
      memory after address = memory before address

noncomputable def target : Target Cpu where
  memory := memory
  status := status
  stackBytes := stackBytes
  entry c p _ s := EntryState c p s
  returned := returned
  run := scheduledRun
  timing := scalarTiming
  callsAndEffects := supportedEffects
  disclosures := disclosures

end Rlp.X86_64
