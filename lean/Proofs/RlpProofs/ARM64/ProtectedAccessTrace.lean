import RlpProofs.ARM64.RetirementProfile
import RlpProofs.ARM64.MeasureAccess

namespace Rlp.ARM64

open Rlp.Layout
open Rlp.Baseline (Event Placement StackAccess SafeTrace)
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported

def wrapperWritable (call : Call) (stack : Region) (a : Addr) : Prop :=
  stack.Contains a ∨ ∃ w ∈ call.mutableRegions, w.Contains a

def StackTrace (stack : Region) : List Event → Prop
  | [] => True
  | event :: tail => StackAccess stack event tail ∧ StackTrace stack tail

/-- The byte-level access trace and stack lifetime justify the portable safety
requirements under the physical image and caller authority. -/
theorem ProtectedPath.wrapper_safety {call : Call} {p : Placement} {auth : Authority}
    {s final : Arm64.State} {trace : List Event}
    (path : ProtectedPath (p.footprint call) p.code.base p.returnAddress s trace final)
    (placed : p.valid call auth) (size : p.code.bytes = imageBytes)
    (accesses : AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
      (wrapperWritable call p.stack) [] trace)
    (stack : StackTrace p.stack trace) :
    SafeTrace call p auth [] trace := by
  have origins := path.fetch_ranges
  obtain ⟨valid, _, _, _, _, _, executable, readable, writable⟩ := placed
  have prove {events : List Event} {written : List Addr}
      (origins : ∀ event ∈ events, ∃ off, off + 4 ≤ imageBytes ∧
        event.pc = p.code.base + BitVec.ofNat 64 off ∧
        event.fetched = (List.range 4).map (fun lane => event.pc + BitVec.ofNat 64 lane))
      (readsWrites : AccessTrace (fun a => call.inputReadable a ∨ call.headerReadable a)
        (wrapperWritable call p.stack) written events)
      (stack : StackTrace p.stack events)
      (before : ∀ a ∈ written, wrapperWritable call p.stack a) :
      SafeTrace call p auth written events := by
    induction events generalizing written with
    | nil => trivial
    | cons event tail ih =>
      obtain ⟨off, fits, pc, fetched⟩ := origins event List.mem_cons_self
      obtain ⟨reads, writes, rest⟩ := readsWrites
      refine ⟨?_, ?_, ?_, ?_, stack.1, ?_⟩
      · rw [fetched]
        exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), by simp⟩
      · intro a member
        rw [fetched, pc] at member
        obtain ⟨lane, inside, rfl⟩ := List.mem_map.mp member
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        have contained := caller_region_contains_offset p.code valid (off + lane) (by
          rw [size]
          have := List.mem_range.mp inside
          omega)
        exact ⟨contained, executable _ contained⟩
      · intro a member
        rcases reads a member with (input | header) | initialized
        · exact ⟨readable a (.inl input), .inl input⟩
        · exact ⟨readable a (.inr (.inl header)), .inr (.inl header)⟩
        · exact ⟨(writable a (before a initialized)).1, .inr (.inr (.inr initialized))⟩
      · intro a member
        exact ⟨(writable a (writes a member)).2, writes a member⟩
      · exact ih (fun e h => origins e (List.mem_cons_of_mem _ h)) rest stack.2
          (fun a h => (List.mem_append.mp h).elim (writes a) (before a))
  exact prove origins accesses stack (by simp)

end Rlp.ARM64
