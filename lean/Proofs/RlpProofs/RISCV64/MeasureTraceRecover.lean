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
    exact congrArg UInt8.toBitVec ((ls _ (by omega)).trans (lt _ (by omega)).symm)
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

theorem measure_events_equal_from_core {base : Addr} {s t : State} {xs ys : List Event}
    (leftCode : Routine.measure.loaded base s.cpu) (rightCode : Routine.measure.loaded base t.cpu)
    (entryPC : s.cpu.pc = Routine.measure.address base)
    (leftEffects : supportedEffects .measure s xs)
    (leftTiming : scalarTiming s xs) (rightTiming : scalarTiming t ys)
    (spEqual : s.cpu.reg 2#5 = t.cpu.reg 2#5)
    (leftStack : ∀ e ∈ xs, e.sp = s.cpu.reg 2#5) (rightStack : ∀ e ∈ ys, e.sp = t.cpu.reg 2#5)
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
      have routineEq : r = .measure := by simpa [allowedRoutine, routine] using admitted
      subst r
      have fieldBase : s.cpu.pc - BitVec.ofNat 64 (routine .measure).offset = base := by
        rw [entryPC]
        exact BitVec.add_sub_cancel _ _
      rw [fieldBase] at site
      obtain ⟨_, _, _, _, _, _, _, leftFetch⟩ := leftTiming head List.mem_cons_self
      obtain ⟨_, _, _, _, _, _, _, rightFetch⟩ := rightTiming next List.mem_cons_self
      have low := loaded_halfword_eq leftCode rightCode table
      have fetch : head.fetched = next.fetched := by
        rw [leftFetch, rightFetch, ← atPC, site]
        simp only [fetchFootprint, low]
      have sp : head.sp = next.sp :=
        (leftStack head List.mem_cons_self).trans (spEqual.trans (rightStack next List.mem_cons_self).symm)
      exact congrArg₂ List.cons (event_of_strip equal.1 fetch sp)
        (ih (fun e h => leftEffects e (List.mem_cons_of_mem _ h))
          (fun e h => leftTiming e (List.mem_cons_of_mem _ h))
          (fun e h => rightTiming e (List.mem_cons_of_mem _ h))
          (fun e h => leftStack e (List.mem_cons_of_mem _ h))
          (fun e h => rightStack e (List.mem_cons_of_mem _ h)) equal.2)

#print axioms measure_events_equal_from_core

end Rlp.RISCV64
