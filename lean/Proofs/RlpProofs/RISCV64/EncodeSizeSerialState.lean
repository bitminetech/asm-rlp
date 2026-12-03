import RlpProofs.RISCV64.EncodeSizeInnerEntry
import RlpProofs.RISCV64.EncodeSizeWrapperControl
import RlpProofs.RISCV64.EncodeSizeContinuation

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

structure EncodeSizeSerial (p : Placement) (c : Call) (source : CPU) where
  beforeMeasure : CPU
  afterMeasure : CPU
  beforeRestore : CPU
  beforeReturn : CPU
  final : CPU
  startRows : List (CPU × Op)
  measureRows : List (CPU × Op)
  sizeRows : List (CPU × Op)
  restoreRows : List (CPU × Op)
  startPath : ControlPath .encodeSize p.code.base source startRows beforeMeasure
  measurePath : ControlPath .measure p.code.base beforeMeasure measureRows afterMeasure
  sizePath : ControlPath .encodeSize p.code.base afterMeasure sizeRows beforeRestore
  restorePath : ControlPath .encodeSize p.code.base beforeRestore restoreRows beforeReturn
  startGrant : AuthorizedRows c p startRows
  measureGrant : AuthorizedRows c p measureRows
  sizeGrant : AuthorizedRows c p sizeRows
  restoreGrant : AuthorizedRows c p restoreRows
  reachedMeasure : beforeMeasure.pc = Routine.measure.address p.code.base
  reachedContinuation : afterMeasure.pc = encodeSizeContinuation p.code.base
  reachedRestore : beforeRestore.pc = Routine.encodeSize.address p.code.base + 0x26#64
  returnsAt : beforeReturn.pc = Routine.encodeSize.address p.code.base + 0x2e#64
  actualReturn : final = measureRet.step beforeReturn
  exits : final.pc = p.returnAddress
  work : startRows.length + measureRows.length + sizeRows.length + restoreRows.length + 1 ≤ c.instructionBound

noncomputable def EncodeSizeSerial.events {p c source} (path : EncodeSizeSerial p c source) : List Event :=
  path.startRows.map (fun row => observation row.2 row.1) ++
    (path.measureRows.map (fun row => observation row.2 row.1) ++
      (path.sizeRows.map (fun row => observation row.2 row.1) ++
        (path.restoreRows.map (fun row => observation row.2 row.1) ++ [observation measureRet path.beforeReturn])))


/-- Exact linked phases and results of the native nested call, before replay
under a preserving schedule. -/
structure EncodeSizeTraceWitness {p : Placement} {s : CPU}
    {items data scratch out : Region} {io bo : Nat} {rs : Array Record} {payload : ByteArray}
    (path : EncodeSizeSerial p (.encodeSize items data scratch out io bo rs payload) s) : Prop where
  starts : path.startRows = positionRows s encodeSizePrologue
  restores : path.restoreRows = positionRows path.beforeRestore encodeSizeEpiloguePrefix
  closes : path.beforeReturn = beforeEncodeSizeRet path.beforeRestore
  allocated : s.reg 2#5 - 32#64 = p.stack.base
  measureSP : path.beforeMeasure.reg 2#5 = p.stack.base
  restoreSP : path.beforeRestore.reg 2#5 = p.stack.base
  innerHistory : ReadsAfterWrites (.measure items data scratch io bo rs payload) p []
    (path.measureRows.map (fun row => observation row.2 row.1))
  innerEvents : blockObservations path.measureRows =
    (measureCallEvents items data scratch io bo rs payload).map
      (MeasureEventSite.atBase (Routine.measure.address p.code.base))
  innerWords : MeasuredSuffix path.afterMeasure scratch.base rs payload
    (measureCallCutoff rs payload scratch.bytes)
  innerStatus : path.afterMeasure.reg 10#5 = BitVec.ofNat 64 (match rlp_measure rs payload scratch.bytes with
    | .ok _ => 0 | .error fault => fault.code)
  rootPtr : path.afterMeasure.reg 9#5 = scratch.base
  resultPtr : path.afterMeasure.reg 18#5 = out.base
  routineTail : EncodeSizeTailForm path.afterMeasure (scratchSize rs.size ≤ scratch.bytes)
    (encodeSizeMode (rlp_measure rs payload scratch.bytes) (rlp_encode_size rs payload scratch.bytes))
    path.sizeRows

end Rlp.RISCV64
