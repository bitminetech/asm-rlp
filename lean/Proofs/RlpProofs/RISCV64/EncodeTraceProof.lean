import RlpProofs.RISCV64.EncodeBaseline
import RlpProofs.RISCV64.EncodeSerial
import RlpProofs.RISCV64.EncodeWrapperTrace
import RlpProofs.RISCV64.EncodePublicTraceModel
import RlpProofs.RISCV64.EncodeBodyReadTrace
import RlpProofs.RISCV64.EncodeBodyOffsets

namespace Rlp.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.Baseline (Authority Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

noncomputable def encodeTracePlan : EncodeTracePlan :=
  fun p items data scratch out io bo rs bytes =>
    let base := Routine.encode.address p.code.base
    (encodeStartEvents p.stack.base).map (MeasureEventSite.atBase base) ++
      ((measureCallEvents items data scratch io bo rs bytes).map
        (MeasureEventSite.atBase (Routine.measure.address p.code.base)) ++
        ((encodeBodyTraceSites items data scratch out io bo rs bytes).map
          (MeasureEventSite.atBase base) ++
          (encodeRestoreEvents p.stack.base).map (MeasureEventSite.atBase base)))

theorem encode_trace_proof : EncodeTraceProof encodeTracePlan := by
  refine ⟨?_,?_⟩
  · intro p a s items data scratch out io bo rs bytes valid place entry stackBytes
    obtain ⟨path,w,_⟩ := encode_serial valid place entry stackBytes
    have history := encode_body_trace_history (p := p) valid.1.1 valid.1.2.1
      valid.2 valid.1.2.2.1 w.bodyEvents
    have readSafe := history.initialized (written :=
      (path.measureRows.map (fun row => observation row.2 row.1)).foldl (fun w e => e.writes ++ w)
        ((path.startRows.map (fun row => observation row.2 row.1)).foldl (fun w e => e.writes ++ w) []))
      (by rintro addr ⟨lengths,success,held⟩; exact w.scratchHistory lengths success addr held _)
    obtain ⟨trace,sp,safe⟩ := path.trace_parts entry place entry.pc stackBytes w.start w.restore w.pop
      w.measureSP w.restoreSP
      (fun event visible => (encode_body_stack_cursor path.bodyPath w.bodyEvents event visible).trans w.bodySP)
      w.measureHistory readSafe
    refine ⟨path,?_,sp,safe⟩
    simpa only [encodeTracePlan,w.measureEvents,w.bodyEvents] using trace
  · intro p items data scratch out io bo rs left right shape wfL wfR
    simp only [encodeTracePlan,measure_call_events_public items data scratch io bo shape,
      encode_body_trace_model_public items data scratch out io bo wfL wfR shape]

#print axioms encode_trace_proof

end Rlp.RISCV64
