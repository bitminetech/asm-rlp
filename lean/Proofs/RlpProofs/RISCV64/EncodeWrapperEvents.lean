import RlpProofs.RISCV64.EncodeSerialState
import RlpProofs.RISCV64.EncodeReturnSite
import RlpProofs.RISCV64.EncodeSizeStackEvents
import RlpProofs.RISCV64.MeasureEventBlocks

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Rlp.Baseline (Event Placement)
open Rlp.Layout (Call)

set_option maxRecDepth 32768
set_option maxHeartbeats 800000

def encodeStartEvents (stack : Addr) : List MeasureEventSite :=
  bareSites [0] ++ [writeSite 2 stack, writeSite 4 (stack + 8#64), writeSite 6 (stack + 16#64),
    writeSite 8 (stack + 24#64), writeSite 10 (stack + 32#64)] ++ bareSites [12,14,16,18,20]

def encodeRestoreEvents (stack : Addr) : List MeasureEventSite :=
  [readSite 0x146 stack, readSite 0x148 (stack + 8#64), readSite 0x14a (stack + 16#64),
    readSite 0x14c (stack + 24#64), readSite 0x14e (stack + 32#64)] ++ bareSites [0x150,0x152]

theorem encode_frame_start_views (s : CPU) {base stack : Addr}
    (pc : s.pc = Routine.encode.address base)
    (allocated : s.reg 2#5 - 48#64 = stack) :
    blockObservations (positionRows s encodeFrameEnter) =
        (encodeStartEvents stack).map (MeasureEventSite.atBase (Routine.encode.address base)) ∧
      (positionRows s encodeFrameEnter).map (fun row => (observation row.2 row.1).sp) =
        s.reg 2#5 :: List.replicate 10 stack := by
  let q1 := encodeFrameEnter[0].2.step s
  let q2 := encodeFrameEnter[1].2.step q1
  let q3 := encodeFrameEnter[2].2.step q2
  let q4 := encodeFrameEnter[3].2.step q3
  let q5 := encodeFrameEnter[4].2.step q4
  let q6 := encodeFrameEnter[5].2.step q5
  let q7 := encodeFrameEnter[6].2.step q6
  let q8 := encodeFrameEnter[7].2.step q7
  let q9 := encodeFrameEnter[8].2.step q8
  let q10 := encodeFrameEnter[9].2.step q9
  have pc1 : q1.pc = Routine.encode.address base + 0x2#64 := by
    change s.pc + 2#64 = _
    rw [pc] <;> rfl
  have sp1 : q1.reg 2#5 = stack := by
    change ((s.advance 2).put 2 (s.reg 2 + (-48#64))).reg (2 : Crypto.RISCV64.Reg) = _
    rw [Crypto.RISCV64.reg_put]
    have nz : (2 : Crypto.RISCV64.Reg) ≠ 0 := by decide
    simpa only [if_neg nz, if_true, BitVec.sub_eq_add_neg] using allocated
  have pc2 : q2.pc = Routine.encode.address base + 0x4#64 := by
    change q1.pc + 2#64 = _
    rw [pc1, BitVec.add_assoc] <;> rfl
  have sp2 : q2.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[1].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[1].2 q 2#5 (by decide +kernel)
    exact (keeps q1).trans sp1
  have pc3 : q3.pc = Routine.encode.address base + 0x6#64 := by
    change q2.pc + 2#64 = _
    rw [pc2, BitVec.add_assoc] <;> rfl
  have sp3 : q3.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[2].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[2].2 q 2#5 (by decide +kernel)
    exact (keeps q2).trans sp2
  have pc4 : q4.pc = Routine.encode.address base + 0x8#64 := by
    change q3.pc + 2#64 = _
    rw [pc3, BitVec.add_assoc] <;> rfl
  have sp4 : q4.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[3].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[3].2 q 2#5 (by decide +kernel)
    exact (keeps q3).trans sp3
  have pc5 : q5.pc = Routine.encode.address base + 0xa#64 := by
    change q4.pc + 2#64 = _
    rw [pc4, BitVec.add_assoc] <;> rfl
  have sp5 : q5.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[4].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[4].2 q 2#5 (by decide +kernel)
    exact (keeps q4).trans sp4
  have pc6 : q6.pc = Routine.encode.address base + 0xc#64 := by
    change q5.pc + 2#64 = _
    rw [pc5, BitVec.add_assoc] <;> rfl
  have sp6 : q6.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[5].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[5].2 q 2#5 (by decide +kernel)
    exact (keeps q5).trans sp5
  have pc7 : q7.pc = Routine.encode.address base + 0xe#64 := by
    change q6.pc + 2#64 = _
    rw [pc6, BitVec.add_assoc] <;> rfl
  have sp7 : q7.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[6].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[6].2 q 2#5 (by decide +kernel)
    exact (keeps q6).trans sp6
  have pc8 : q8.pc = Routine.encode.address base + 0x10#64 := by
    change q7.pc + 2#64 = _
    rw [pc7, BitVec.add_assoc] <;> rfl
  have sp8 : q8.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[7].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[7].2 q 2#5 (by decide +kernel)
    exact (keeps q7).trans sp7
  have pc9 : q9.pc = Routine.encode.address base + 0x12#64 := by
    change q8.pc + 2#64 = _
    rw [pc8, BitVec.add_assoc] <;> rfl
  have sp9 : q9.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[8].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[8].2 q 2#5 (by decide +kernel)
    exact (keeps q8).trans sp8
  have pc10 : q10.pc = Routine.encode.address base + 0x14#64 := by
    change q9.pc + 2#64 = _
    rw [pc9, BitVec.add_assoc] <;> rfl
  have sp10 : q10.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameEnter[9].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameEnter[9].2 q 2#5 (by decide +kernel)
    exact (keeps q9).trans sp9
  constructor
  · change [
      stripEvent (observation encodeFrameEnter[0].2 s),
      stripEvent (observation encodeFrameEnter[1].2 q1),
      stripEvent (observation encodeFrameEnter[2].2 q2),
      stripEvent (observation encodeFrameEnter[3].2 q3),
      stripEvent (observation encodeFrameEnter[4].2 q4),
      stripEvent (observation encodeFrameEnter[5].2 q5),
      stripEvent (observation encodeFrameEnter[6].2 q6),
      stripEvent (observation encodeFrameEnter[7].2 q7),
      stripEvent (observation encodeFrameEnter[8].2 q8),
      stripEvent (observation encodeFrameEnter[9].2 q9),
      stripEvent (observation encodeFrameEnter[10].2 q10)] = _
    have e0 (q : CPU) : stripEvent (observation encodeFrameEnter[0].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e1 (q : CPU) : stripEvent (observation encodeFrameEnter[1].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 0#64) 8, sp := 0#64 } := rfl
    have e2 (q : CPU) : stripEvent (observation encodeFrameEnter[2].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 8#64) 8, sp := 0#64 } := rfl
    have e3 (q : CPU) : stripEvent (observation encodeFrameEnter[3].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 16#64) 8, sp := 0#64 } := rfl
    have e4 (q : CPU) : stripEvent (observation encodeFrameEnter[4].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 24#64) 8, sp := 0#64 } := rfl
    have e5 (q : CPU) : stripEvent (observation encodeFrameEnter[5].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 32#64) 8, sp := 0#64 } := rfl
    have e6 (q : CPU) : stripEvent (observation encodeFrameEnter[6].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e7 (q : CPU) : stripEvent (observation encodeFrameEnter[7].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e8 (q : CPU) : stripEvent (observation encodeFrameEnter[8].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e9 (q : CPU) : stripEvent (observation encodeFrameEnter[9].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e10 (q : CPU) : stripEvent (observation encodeFrameEnter[10].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    rw [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
    rw [pc, pc1, pc2, pc3, pc4, pc5, pc6, pc7, pc8, pc9, pc10, sp1, sp2, sp3, sp4, sp5]
    simp [encodeStartEvents, MeasureEventSite.atBase, bareSites, readSite, writeSite]
  · change [s.reg 2#5, q1.reg 2#5, q2.reg 2#5, q3.reg 2#5, q4.reg 2#5, q5.reg 2#5, q6.reg 2#5, q7.reg 2#5, q8.reg 2#5, q9.reg 2#5, q10.reg 2#5] = _
    rw [sp1, sp2, sp3, sp4, sp5, sp6, sp7, sp8, sp9, sp10] <;> rfl

theorem encode_frame_restore_views (s : CPU) {base stack : Addr}
    (pc : s.pc = Routine.encode.address base + 0x146#64)
    (allocated : s.reg 2#5 = stack) :
    blockObservations (positionRows s encodeFrameExit) =
        (encodeRestoreEvents stack).map (MeasureEventSite.atBase (Routine.encode.address base)) ∧
      (positionRows s encodeFrameExit).map (fun row => (observation row.2 row.1).sp) =
        List.replicate 6 stack ++ [stack + 48#64] := by
  let q1 := encodeFrameExit[0].2.step s
  let q2 := encodeFrameExit[1].2.step q1
  let q3 := encodeFrameExit[2].2.step q2
  let q4 := encodeFrameExit[3].2.step q3
  let q5 := encodeFrameExit[4].2.step q4
  let q6 := encodeFrameExit[5].2.step q5
  have pc1 : q1.pc = Routine.encode.address base + 0x148#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have sp1 : q1.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameExit[0].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameExit[0].2 q 2#5 (by decide +kernel)
    exact (keeps s).trans allocated
  have pc2 : q2.pc = Routine.encode.address base + 0x14a#64 := by
    change q1.pc + 2#64 = _
    rw [pc1, BitVec.add_assoc] <;> rfl
  have sp2 : q2.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameExit[1].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameExit[1].2 q 2#5 (by decide +kernel)
    exact (keeps q1).trans sp1
  have pc3 : q3.pc = Routine.encode.address base + 0x14c#64 := by
    change q2.pc + 2#64 = _
    rw [pc2, BitVec.add_assoc] <;> rfl
  have sp3 : q3.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameExit[2].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameExit[2].2 q 2#5 (by decide +kernel)
    exact (keeps q2).trans sp2
  have pc4 : q4.pc = Routine.encode.address base + 0x14e#64 := by
    change q3.pc + 2#64 = _
    rw [pc3, BitVec.add_assoc] <;> rfl
  have sp4 : q4.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameExit[3].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameExit[3].2 q 2#5 (by decide +kernel)
    exact (keeps q3).trans sp3
  have pc5 : q5.pc = Routine.encode.address base + 0x150#64 := by
    change q4.pc + 2#64 = _
    rw [pc4, BitVec.add_assoc] <;> rfl
  have sp5 : q5.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeFrameExit[4].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op encodeFrameExit[4].2 q 2#5 (by decide +kernel)
    exact (keeps q4).trans sp4
  have pc6 : q6.pc = Routine.encode.address base + 0x152#64 := by
    change q5.pc + 2#64 = _
    rw [pc5, BitVec.add_assoc] <;> rfl
  have sp6 : q6.reg 2#5 = stack + 48#64 := by
    have add (q : CPU) : (encodeFrameExit[5].2.step q).reg 2#5 = q.reg 2#5 + 48#64 := by
      change ((q.advance 2).put 2 (q.reg 2 + 48#64)).reg (2 : Crypto.RISCV64.Reg) = _
      rw [Crypto.RISCV64.reg_put]
      have nz : (2 : Crypto.RISCV64.Reg) ≠ 0 := by decide
      simp only [if_neg nz, if_true] <;> rfl
    exact (add q5).trans (congrArg (fun x => x + 48#64) sp5)
  constructor
  · change [
      stripEvent (observation encodeFrameExit[0].2 s),
      stripEvent (observation encodeFrameExit[1].2 q1),
      stripEvent (observation encodeFrameExit[2].2 q2),
      stripEvent (observation encodeFrameExit[3].2 q3),
      stripEvent (observation encodeFrameExit[4].2 q4),
      stripEvent (observation encodeFrameExit[5].2 q5),
      stripEvent (observation encodeFrameExit[6].2 q6)] = _
    have e0 (q : CPU) : stripEvent (observation encodeFrameExit[0].2 q) =
        { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 0#64) 8, writes := [], sp := 0#64 } := rfl
    have e1 (q : CPU) : stripEvent (observation encodeFrameExit[1].2 q) =
        { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 8#64) 8, writes := [], sp := 0#64 } := rfl
    have e2 (q : CPU) : stripEvent (observation encodeFrameExit[2].2 q) =
        { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 16#64) 8, writes := [], sp := 0#64 } := rfl
    have e3 (q : CPU) : stripEvent (observation encodeFrameExit[3].2 q) =
        { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 24#64) 8, writes := [], sp := 0#64 } := rfl
    have e4 (q : CPU) : stripEvent (observation encodeFrameExit[4].2 q) =
        { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 32#64) 8, writes := [], sp := 0#64 } := rfl
    have e5 (q : CPU) : stripEvent (observation encodeFrameExit[5].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    have e6 (q : CPU) : stripEvent (observation encodeFrameExit[6].2 q) =
        { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := rfl
    rw [e0, e1, e2, e3, e4, e5, e6]
    rw [pc, pc1, pc2, pc3, pc4, pc5, pc6, allocated, sp1, sp2, sp3, sp4]
    simp [encodeRestoreEvents, MeasureEventSite.atBase, bareSites, readSite, writeSite]
  · change [s.reg 2#5, q1.reg 2#5, q2.reg 2#5, q3.reg 2#5, q4.reg 2#5, q5.reg 2#5, q6.reg 2#5] = _
    rw [allocated, sp1, sp2, sp3, sp4, sp5, sp6] <;> rfl

end Rlp.RISCV64
