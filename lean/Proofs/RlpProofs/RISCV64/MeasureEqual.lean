import RlpProofs.RISCV64.MeasureBaselineFields
import RlpProofs.RISCV64.MeasureTraceRecover
import RlpProofs.RISCV64.MeasureScheduledEvents
import RlpProofs.RISCV64.Expected

namespace Rlp.RISCV64

open Rlp.Layout Rlp.Reference
open Rlp.Baseline (Event Placement)
open Crypto.Baseline (Authority Memory Preserves Region)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

/-- The linked Sail run's branches, exact fetch footprints, and addresses agree
    on arbitrary preserving schedules for every pair with the same public shape. -/
theorem measure_public_trace_field :
    ∀ c d p a s u ex ey, Rlp.Baseline.Entry target .measure c p a s →
    Rlp.Baseline.Entry target .measure d p a u →
    c.samePublic d → Preserves (p.footprint c) ex → Preserves (p.footprint d) ey →
    ∀ x tx y ty, target.run p a ex c.instructionBound s = some (x, tx) →
      target.run p a ey d.instructionBound u = some (y, ty) → tx = ty ∧ target.status x = target.status y := by
  intro c d p a s u ex ey left right same keepLeft keepRight x tx y ty runX runY
  refine ⟨?_, measure_public_status left right same keepLeft keepRight runX runY⟩
  obtain ⟨items, data, scratch, itemsOff, dataOff, rs, leftBytes, rfl⟩ := measure_call left.1
  obtain ⟨items', data', scratch', itemsOff', dataOff', rs', rightBytes, rfl⟩ := measure_call right.1
  simp only [Call.samePublic, Prod.mk.injEq] at same
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, shape⟩ := same
  obtain ⟨traceX, stackX⟩ := measure_scheduled_events left.2.1 left.2.2.1 left.2.2.2.2 keepLeft runX
  obtain ⟨traceY, stackY⟩ := measure_scheduled_events right.2.1 right.2.2.1 right.2.2.2.2 keepRight runY
  obtain ⟨finalL, eventsL, actualL, _, _, _, _, callsLeft, timingLeft, _⟩ :=
    measure_execution_field _ _ _ _ _ left keepLeft
  obtain ⟨finalR, eventsR, actualR, _, _, _, _, _, timingRight, _⟩ :=
    measure_execution_field _ _ _ _ _ right keepRight
  have actualEventsL : tx = eventsL := congrArg Prod.snd (Option.some.inj (runX.symm.trans actualL))
  have actualEventsR : ty = eventsR := congrArg Prod.snd (Option.some.inj (runY.symm.trans actualR))
  have leftMachine := left.2.2.2.2
  have rightMachine := right.2.2.2.2
  have sameSP : s.cpu.reg 2#5 = u.cpu.reg 2#5 := leftMachine.sp.trans rightMachine.sp.symm
  have sameEvents : List.map stripEvent tx = List.map stripEvent ty := by
    rw [traceX, traceY, measure_call_events_public items data scratch itemsOff dataOff shape]
  exact measure_events_equal_from_core (leftMachine.image.loaded .measure) (rightMachine.image.loaded .measure)
    leftMachine.pc (actualEventsL.symm ▸ callsLeft) (actualEventsL.symm ▸ timingLeft)
    (actualEventsR.symm ▸ timingRight) sameSP stackX stackY sameEvents

/-- The fully linked RV64 measurement satisfies the complete shared contract. -/
theorem rlp_measure.equal : Expected.rlp_measure :=
  ⟨measure_execution_field, measure_frame_field, measure_public_trace_field, measure_public_output_field⟩

#print axioms rlp_measure.equal

end Rlp.RISCV64
