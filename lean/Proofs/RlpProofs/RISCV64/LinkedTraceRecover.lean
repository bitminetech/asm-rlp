import RlpProofs.RISCV64.MeasureEventBlocks
import RlpProofs.RISCV64.ControlEffects

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (fetchFootprint ChunkPacked)
open Crypto.Keccak256 (byteLength)
open Rlp.Baseline (Event Placement)

private theorem loaded_halfword_eq {r : Routine} {base : Addr} {s t : CPU}
    (ls : r.loaded base s) (lt : r.loaded base t) {off : Nat} {op : Op}
    (atSite : r.opAt off = some op) :
    s.mem.read16 (r.address base + BitVec.ofNat 64 off) =
      t.mem.read16 (r.address base + BitVec.ofNat 64 off) := by
  obtain ⟨loc⟩ := Routine.site atSite
  have hit : loc.bytes ∈ r.instructions := (congrArg (loc.bytes ∈ ·) loc.partition).mpr
    (List.mem_append_right _ List.mem_cons_self)
  have pack := r.packed _ hit
  have size : 2 ≤ loc.bytes.size := by unfold ChunkPacked at pack; split at pack <;> omega
  have sum : byteLength r.instructions = off + loc.bytes.size + byteLength loc.after := by
    have same := congrArg byteLength loc.partition
    have pos : off = byteLength loc.before := by simpa using loc.address
    simpa [byteLength, pos, Nat.add_assoc] using same
  have byte (j : Nat) (small : j < 2) :
      s.mem.read8 (r.address base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) =
      t.mem.read8 (r.address base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have within : off + j < byteLength r.instructions := by omega
    exact congrArg UInt8.toBitVec ((ls (off+j) within).trans (lt (off+j) within).symm)
  have byte0 := byte 0 (by decide)
  have byte1 := byte 1 (by decide)
  simp [Arm64.Memory.read16, byte1, show s.mem.read8 (r.address base + BitVec.ofNat 64 off) =
        t.mem.read8 (r.address base + BitVec.ofNat 64 off) by simpa using byte0]

private theorem event_of_strip {a b : Event} (same : stripEvent a = stripEvent b)
    (fetched : a.fetched = b.fetched) (sp : a.sp = b.sp) : a = b := by
  have pc : a.pc = b.pc := by
    change (stripEvent a).pc = (stripEvent b).pc
    exact congrArg Event.pc same
  have reads : a.reads = b.reads := by
    change (stripEvent a).reads = (stripEvent b).reads
    exact congrArg Event.reads same
  have writes : a.writes = b.writes := by
    change (stripEvent a).writes = (stripEvent b).writes
    exact congrArg Event.writes same
  have timing : a.timingInputs = b.timingInputs := by
    change (stripEvent a).timingInputs = (stripEvent b).timingInputs
    exact congrArg Event.timingInputs same
  cases a
  cases b
  simp_all

/-- Reconstruction of the exact fetched byte spans on any scalar routine in
the shared image. All addresses and stack cursors come from its linked trace. -/
theorem linked_events_equal_from_core {f : Rlp.Baseline.Function} {base : Addr} {s t : State} {xs ys : List Event}
    (leftCode : LinkedImage base s.cpu) (rightCode : LinkedImage base t.cpu)
    (entryPC : s.cpu.pc = (routine f).address base)
    (leftEffects : supportedEffects f s xs)
    (leftTiming : scalarTiming s xs) (rightTiming : scalarTiming t ys)
    (spEqual : xs.map Event.sp = ys.map Event.sp)
    (same : xs.map stripEvent = ys.map stripEvent) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp at same
  | cons head rest ih =>
    cases ys with
    | nil => simp at same
    | cons next later =>
      have equal := List.cons.inj same
      have atPC : head.pc = next.pc := by
        change (stripEvent head).pc = (stripEvent next).pc
        exact congrArg Event.pc equal.1
      obtain ⟨r, off, op, admitted, site, table⟩ := leftEffects head List.mem_cons_self
      have fieldBase : s.cpu.pc - BitVec.ofNat 64 (routine f).offset = base := by
        rw [entryPC]
        exact BitVec.add_sub_cancel _ _
      rw [fieldBase] at site
      obtain ⟨_, _, _, _, _, _, _, leftFetch⟩ := leftTiming head List.mem_cons_self
      obtain ⟨_, _, _, _, _, _, _, rightFetch⟩ := rightTiming next List.mem_cons_self
      have low := loaded_halfword_eq (leftCode.loaded r) (rightCode.loaded r) table
      have fetch : head.fetched = next.fetched := by
        rw [leftFetch, rightFetch, ← atPC, site]
        simp only [fetchFootprint, low]
      have stack := List.cons.inj spEqual
      exact congrArg₂ List.cons (event_of_strip equal.1 fetch stack.1)
        (ih (fun e h => leftEffects e (List.mem_cons_of_mem _ h))
          (fun e h => leftTiming e (List.mem_cons_of_mem _ h))
          (fun e h => rightTiming e (List.mem_cons_of_mem _ h))
          stack.2 equal.2)

#print axioms linked_events_equal_from_core

end Rlp.RISCV64
