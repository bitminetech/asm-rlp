import RlpProofs.RISCV64.EncodeInnerEntry
import RlpProofs.RISCV64.EncodeFrameOperands

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Rlp.Baseline (Placement Event)
open Rlp.Layout Rlp.Reference

structure EncodeSerial (p : Placement) (c : Call) (source : CPU) where
  beforeMeasure : CPU
  afterMeasure : CPU
  beforeRestore : CPU
  beforeReturn : CPU
  final : CPU
  startRows : List (CPU × Op)
  measureRows : List (CPU × Op)
  bodyRows : List (CPU × Op)
  restoreRows : List (CPU × Op)
  startPath : ControlPath .encode p.code.base source startRows beforeMeasure
  measurePath : ControlPath .measure p.code.base beforeMeasure measureRows afterMeasure
  bodyPath : ControlPath .encode p.code.base afterMeasure bodyRows beforeRestore
  restorePath : ControlPath .encode p.code.base beforeRestore restoreRows beforeReturn
  startGrant : AuthorizedRows c p startRows
  measureGrant : AuthorizedRows c p measureRows
  bodyGrant : AuthorizedRows c p bodyRows
  restoreGrant : AuthorizedRows c p restoreRows
  reachedMeasure : beforeMeasure.pc = Routine.measure.address p.code.base
  reachedContinuation : afterMeasure.pc = encodeContinuation p.code.base
  reachedRestore : beforeRestore.pc = Routine.encode.address p.code.base + 0x146#64
  returnsAt : beforeReturn.pc = Routine.encode.address p.code.base + 0x152#64
  actualReturn : final = measureRet.step beforeReturn
  exits : final.pc = p.returnAddress
  work : startRows.length + measureRows.length + bodyRows.length + restoreRows.length + 1 ≤ c.instructionBound

noncomputable def EncodeSerial.events {p c source} (path : EncodeSerial p c source) : List Event :=
  path.startRows.map (fun row => observation row.2 row.1) ++
    (path.measureRows.map (fun row => observation row.2 row.1) ++
      (path.bodyRows.map (fun row => observation row.2 row.1) ++
        (path.restoreRows.map (fun row => observation row.2 row.1) ++ [observation measureRet path.beforeReturn])))


end Rlp.RISCV64
