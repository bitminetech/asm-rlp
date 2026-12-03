import RlpProofs.RISCV64.EncodeSizeWrapperControl
import RlpProofs.RISCV64.EncodeSizeTail
import RlpProofs.PublicSizing

namespace Rlp.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

def encodeSizeStartEvents (stack : Addr) : List MeasureEventSite :=
  bareSites [0] ++ [writeSite 2 stack, writeSite 4 (stack + 8#64), writeSite 6 (stack + 16#64)] ++
    bareSites [8,10,12]

def encodeSizeRestoreEvents (stack : Addr) : List MeasureEventSite :=
  [readSite 0x26 stack, readSite 0x28 (stack + 8#64), readSite 0x2a (stack + 16#64)] ++ bareSites [0x2c,0x2e]

def encodeSizeFinishEvents (rs : Array Record) (data : ByteArray) (scratch out : Region) : List MeasureEventSite :=
  bareSites [0x10] ++
    match rlp_measure rs data scratch.bytes with
    | .error _ => []
    | .ok _ => [readSite 0x12 (scratch.base + 8#64)] ++ bareSites [0x16,0x18,0x1a] ++
        match rlp_encode_size rs data scratch.bytes with
        | .error _ => bareSites [0x1e,0x20]
        | .ok _ => [writeSite 0x22 out.base]

theorem encode_size_finish_events_public (scratch out : Region) {rs : Array Record} {left right : ByteArray}
    (agreement : SameEncodingShape rs left right) :
    encodeSizeFinishEvents rs left scratch out = encodeSizeFinishEvents rs right scratch out := by
  simp only [encodeSizeFinishEvents, public_measure agreement, public_encode_size agreement]

set_option maxRecDepth 32768
set_option maxHeartbeats 380000
set_option linter.unusedSimpArgs false

private theorem strip_observation (op : Op) (s : CPU) :
    stripEvent (observation op s) =
      { pc := s.pc, fetched := [],
        reads := (op.accesses s).flatMap (fun | .read a w => addressSpan a w.bytes | _ => []),
        writes := (op.accesses s).flatMap (fun | .write a w => addressSpan a w.bytes | _ => []),
        sp := 0#64 } := rfl

local macro "size_event_rows" : tactic => `(tactic|
  simp only [blockObservations, strip_observation, positionRows, List.map_cons, List.map_nil,
    List.map_append, List.cons_append, List.nil_append, MeasureEventSite.atBase, bareSites, readSite,
    writeSite, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.bytes, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_write, Crypto.RISCV64.pc_advance,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write, BitVec.add_assoc])

theorem encode_size_prologue_event_blocks (s : CPU) {base stack : Addr}
    (pc : s.pc = Routine.encodeSize.address base)
    (allocated : s.reg 2#5 - 32#64 = stack) :
    blockObservations (positionRows s encodeSizePrologue) =
      (encodeSizeStartEvents stack).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
  let q1 := encodeSizePrologue[0].2.step s
  let q2 := encodeSizePrologue[1].2.step q1
  let q3 := encodeSizePrologue[2].2.step q2
  let q4 := encodeSizePrologue[3].2.step q3
  let q5 := encodeSizePrologue[4].2.step q4
  let q6 := encodeSizePrologue[5].2.step q5
  have body : blockObservations (positionRows s encodeSizePrologue) =
      [stripEvent (observation encodeSizePrologue[0].2 s),
        stripEvent (observation encodeSizePrologue[1].2 q1),
        stripEvent (observation encodeSizePrologue[2].2 q2),
        stripEvent (observation encodeSizePrologue[3].2 q3),
        stripEvent (observation encodeSizePrologue[4].2 q4),
        stripEvent (observation encodeSizePrologue[5].2 q5),
        stripEvent (observation encodeSizePrologue[6].2 q6)] := rfl
  have pc1 : q1.pc = Routine.encodeSize.address base + 0x2#64 := by
    change s.pc + 2#64 = _
    rw [pc] <;> rfl
  have pc2 : q2.pc = Routine.encodeSize.address base + 0x4#64 := by
    change q1.pc + 2#64 = _
    rw [pc1, BitVec.add_assoc] <;> rfl
  have pc3 : q3.pc = Routine.encodeSize.address base + 0x6#64 := by
    change q2.pc + 2#64 = _
    rw [pc2, BitVec.add_assoc] <;> rfl
  have pc4 : q4.pc = Routine.encodeSize.address base + 0x8#64 := by
    change q3.pc + 2#64 = _
    rw [pc3, BitVec.add_assoc] <;> rfl
  have pc5 : q5.pc = Routine.encodeSize.address base + 0xa#64 := by
    change q4.pc + 2#64 = _
    rw [pc4, BitVec.add_assoc] <;> rfl
  have pc6 : q6.pc = Routine.encodeSize.address base + 0xc#64 := by
    change q5.pc + 2#64 = _
    rw [pc5, BitVec.add_assoc] <;> rfl
  have stack1 : q1.reg 2#5 = stack := by
    change ((s.advance 2).put 2 (s.reg 2 + (-32#64))).reg (2 : Crypto.RISCV64.Reg) = _
    rw [Crypto.RISCV64.reg_put]
    have nz : (2 : Crypto.RISCV64.Reg) ≠ 0 := by decide
    have entrySP : s.reg (2 : Crypto.RISCV64.Reg) + (-32#64) = stack := by
      change s.reg 2#5 + (-32#64) = _
      rwa [← BitVec.sub_eq_add_neg]
    simp only [if_neg nz, if_true, entrySP]
  have stack2 : q2.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeSizePrologue[1].2.step q).reg 2#5 = q.reg 2#5 := rfl
    exact (keeps q1).trans stack1
  have stack3 : q3.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeSizePrologue[2].2.step q).reg 2#5 = q.reg 2#5 := rfl
    exact (keeps q2).trans stack2
  have e0 (q : CPU) : stripEvent (observation encodeSizePrologue[0].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  have e1 (q : CPU) : stripEvent (observation encodeSizePrologue[1].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5) 8, sp := 0#64 } := by
    simp [strip_observation, encodeSizePrologue, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes]
  have e2 (q : CPU) : stripEvent (observation encodeSizePrologue[2].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 8#64) 8, sp := 0#64 } := by
    rfl
  have e3 (q : CPU) : stripEvent (observation encodeSizePrologue[3].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := addressSpan (q.reg 2#5 + 16#64) 8, sp := 0#64 } := by
    rfl
  have e4 (q : CPU) : stripEvent (observation encodeSizePrologue[4].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  have e5 (q : CPU) : stripEvent (observation encodeSizePrologue[5].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  have e6 (q : CPU) : stripEvent (observation encodeSizePrologue[6].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  rw [body, e0, e1, e2, e3, e4, e5, e6]
  rw [pc, pc1, pc2, pc3, pc4, pc5, pc6, stack1, stack2, stack3]
  simp [encodeSizeStartEvents, MeasureEventSite.atBase, bareSites, writeSite]

theorem encode_size_restore_event_blocks (s : CPU) {base stack : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x26#64)
    (allocated : s.reg 2#5 = stack) :
    blockObservations (positionRows s encodeSizeEpilogue) =
      (encodeSizeRestoreEvents stack).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
  let q1 := encodeSizeEpilogue[0].2.step s
  let q2 := encodeSizeEpilogue[1].2.step q1
  let q3 := encodeSizeEpilogue[2].2.step q2
  let q4 := encodeSizeEpilogue[3].2.step q3
  have body : blockObservations (positionRows s encodeSizeEpilogue) =
      [stripEvent (observation encodeSizeEpilogue[0].2 s),
        stripEvent (observation encodeSizeEpilogue[1].2 q1),
        stripEvent (observation encodeSizeEpilogue[2].2 q2),
        stripEvent (observation encodeSizeEpilogue[3].2 q3),
        stripEvent (observation encodeSizeEpilogue[4].2 q4)] := rfl
  have pc1 : q1.pc = Routine.encodeSize.address base + 0x28#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc] <;> rfl
  have pc2 : q2.pc = Routine.encodeSize.address base + 0x2a#64 := by
    change q1.pc + 2#64 = _
    rw [pc1, BitVec.add_assoc] <;> rfl
  have pc3 : q3.pc = Routine.encodeSize.address base + 0x2c#64 := by
    change q2.pc + 2#64 = _
    rw [pc2, BitVec.add_assoc] <;> rfl
  have pc4 : q4.pc = Routine.encodeSize.address base + 0x2e#64 := by
    change q3.pc + 2#64 = _
    rw [pc3, BitVec.add_assoc] <;> rfl
  have stack1 : q1.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeSizeEpilogue[0].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op _ _ _ (by decide)
    exact (keeps s).trans allocated
  have stack2 : q2.reg 2#5 = stack := by
    have keeps (q : CPU) : (encodeSizeEpilogue[1].2.step q).reg 2#5 = q.reg 2#5 :=
      measure_frame_op _ _ _ (by decide)
    exact (keeps q1).trans stack1
  have e0 (q : CPU) : stripEvent (observation encodeSizeEpilogue[0].2 q) =
      { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5) 8, writes := [], sp := 0#64 } := by
    simp [strip_observation, encodeSizeEpilogue, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
      Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes]
  have e1 (q : CPU) : stripEvent (observation encodeSizeEpilogue[1].2 q) =
      { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 8#64) 8, writes := [], sp := 0#64 } := by
    rfl
  have e2 (q : CPU) : stripEvent (observation encodeSizeEpilogue[2].2 q) =
      { pc := q.pc, fetched := [], reads := addressSpan (q.reg 2#5 + 16#64) 8, writes := [], sp := 0#64 } := by
    rfl
  have e3 (q : CPU) : stripEvent (observation encodeSizeEpilogue[3].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  have e4 (q : CPU) : stripEvent (observation encodeSizeEpilogue[4].2 q) =
      { pc := q.pc, fetched := [], reads := [], writes := [], sp := 0#64 } := by
    rfl
  rw [body, e0, e1, e2, e3, e4]
  rw [pc, pc1, pc2, pc3, pc4, allocated, stack1, stack2] <;> rfl

theorem encode_size_guard_event_block (s : CPU) {base : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x10#64) :
    blockObservations [(s,encodeSizeGuard)] =
      (bareSites [0x10]).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
  simp [encodeSizeGuard, blockObservations, stripEvent, observation, MeasureEventSite.atBase, bareSites, pc,
    Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses]

theorem encode_size_capacity_event_blocks (s : CPU) {base scratch : Addr}
    (pc : s.pc = Routine.encodeSize.address base + 0x12#64)
    (scratchPtr : s.reg 9#5 = scratch) :
    blockObservations (positionRows s encodeSizeCapacity) =
      ([readSite 0x12 (scratch + 8#64)] ++ bareSites [0x16,0x18,0x1a]).map
        (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
  unfold encodeSizeCapacity
  size_event_rows
  simp only [pc, scratchPtr, BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.add_zero] <;> rfl


theorem encode_size_tail_event_blocks {s : CPU} {rows : List (CPU × Op)} {base : Addr}
    {scratch out : Region} {rs : Array Record} {data : ByteArray}
    (wf : WellFormed rs data) (pc : s.pc = Routine.encodeSize.address base + 0x10#64)
    (source : s.reg 9#5 = scratch.base) (dest : s.reg 18#5 = out.base)
    (words : MeasuredSuffix s scratch.base rs data (measureCallCutoff rs data scratch.bytes))
    (status : s.reg 10#5 = BitVec.ofNat 64 (match rlp_measure rs data scratch.bytes with
      | .ok _ => 0 | .error code => code.code))
    (form : EncodeSizeTailForm s (scratchSize rs.size ≤ scratch.bytes)
      (encodeSizeMode (rlp_measure rs data scratch.bytes) (rlp_encode_size rs data scratch.bytes)) rows) :
    blockObservations rows =
      (encodeSizeFinishEvents rs data scratch out).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
  cases measured : rlp_measure rs data scratch.bytes with
  | error fault =>
    simp only [measured, encodeSizeMode] at form
    cases form
    simpa only [encodeSizeFinishEvents, measured, List.append_nil] using encode_size_guard_event_block s pc
  | ok lengths =>
    have noShort : scratchSize rs.size ≤ scratch.bytes := by
      by_contra bad
      rw [measure_short rs data scratch.bytes (by omega)] at measured
      cases measured
    have rootFits : ¬wordLimit ≤ subtreeLength rs data 0 := by
      intro over
      have fails := measure_sufficient rs data scratch.bytes noShort
      change rlp_measure rs data scratch.bytes =
        (if wordLimit ≤ subtreeLength rs data 0 then Except.error Status.lengthOverflow
          else Except.ok (Rlp.Reference.lengths rs data)) at fails
      rw [fails, if_pos over] at measured
      cases measured
    have cut : measureCallCutoff rs data scratch.bytes = 0 := by
      rw [measureCallCutoff, if_neg (Nat.not_lt_of_ge noShort)]
      exact cutoff_zero (fun i inside =>
        Nat.lt_of_le_of_lt (subtree_le_root wf i inside) (Nat.lt_of_not_ge rootFits))
    have rootWord := words 0 (by rw [cut]) wf.nonempty
    rw [measured] at status
    have zero : s.reg 10#5 = 0#64 := status
    let next := encodeSizeGuard.step s
    let mid := encodeSizeTailChecked s
    have guard := encode_size_guard_effect s
    have kept (r : Crypto.RISCV64.Reg) : next.reg r = s.reg r := by
      change (encodeSizeGuard.step s).reg r = _
      simp only [CPU.reg, guard.2.1]
    have nextPC : next.pc = Routine.encodeSize.address base + 0x12#64 := by
      rw [guard.1, if_pos zero, pc, BitVec.add_assoc] <;> rfl
    have nextScratch : next.reg 9#5 = scratch.base := (kept _).trans source
    have atRoot : WordAt next.mem.read8 (next.reg 9#5) 8 (subtreeLength rs data 0) := by
      rw [guard.2.2, nextScratch]
      exact rootWord
    have checked := (encode_size_capacity_effect next atRoot).1
    have prep : blockObservations (encodeSizeTailLoadRows s) =
        (bareSites [0x10] ++ [readSite 0x12 (scratch.base + 8#64)] ++ bareSites [0x16,0x18,0x1a]).map
          (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
      change blockObservations ([(s,encodeSizeGuard)] ++ positionRows next encodeSizeCapacity) = _
      simp only [blockObservations, List.map_append]
      change blockObservations [(s,encodeSizeGuard)] ++ blockObservations (positionRows next encodeSizeCapacity) = _
      simp only [encode_size_guard_event_block s pc, encode_size_capacity_event_blocks next nextPC nextScratch,
        List.map_append, List.append_assoc]
    have dst : mid.reg 18#5 = out.base := by
      apply Eq.trans _ ((kept _).trans dest)
      apply measure_frame_rows
      have only : encodeSizeCapacity.all (fun row => !(measureWrites row.2).contains 18#5) = true := by decide +kernel
      intro row seen wrote
      have h := List.all_eq_true.mp only row seen
      simp [wrote] at h
    have formula := encode_size_exact rs data scratch.bytes noShort
    change rlp_encode_size rs data scratch.bytes =
      (if wordLimit ≤ 24 + subtreeLength rs data 0 then Except.error Status.lengthOverflow
        else Except.ok (24 + subtreeLength rs data 0)) at formula
    cases sized : rlp_encode_size rs data scratch.bytes with
    | error err =>
      have carry : wordLimit ≤ subtreeLength rs data 0 + 24 := by
        by_contra h
        have swap : ¬wordLimit ≤ 24 + subtreeLength rs data 0 := by omega
        rw [formula, if_neg swap] at sized
        cases sized
      have midPC : mid.pc = Routine.encodeSize.address base + 0x1e#64 := by
        change (runEncodeSizeCapacity next).pc = _
        rw [checked, if_pos carry, nextPC, BitVec.add_assoc] <;> rfl
      have jumpPC : (encodeSizeOverflowStatus.step mid).pc = Routine.encodeSize.address base + 0x20#64 := by
        change mid.pc + 2#64 = _
        rw [midPC, BitVec.add_assoc] <;> rfl
      simp only [measured, sized, encodeSizeMode] at form
      cases form
      have last : blockObservations [(mid,encodeSizeOverflowStatus),
          (encodeSizeOverflowStatus.step mid,encodeSizeOverflowJoin)] =
          (bareSites [0x1e,0x20]).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
        simp only [blockObservations, List.map_cons, List.map_nil, strip_observation, midPC, jumpPC]
        simp [MeasureEventSite.atBase, bareSites, encodeSizeOverflowStatus, encodeSizeOverflowJoin, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.RISCV64.Op.accesses]
      change blockObservations (encodeSizeTailLoadRows s ++
        [(mid,encodeSizeOverflowStatus),(encodeSizeOverflowStatus.step mid,encodeSizeOverflowJoin)]) = _
      unfold encodeSizeFinishEvents
      simp only [measured, sized, show ∀ a b, blockObservations (a ++ b) =
        blockObservations a ++ blockObservations b from fun _ _ => List.map_append, prep, last,
        List.map_append, List.append_assoc]
    | ok bytes =>
      have noCarry : ¬wordLimit ≤ subtreeLength rs data 0 + 24 := by
        intro h
        have swap : wordLimit ≤ 24 + subtreeLength rs data 0 := by omega
        rw [formula, if_pos swap] at sized
        cases sized
      have midPC : mid.pc = Routine.encodeSize.address base + 0x22#64 := by
        change (runEncodeSizeCapacity next).pc = _
        rw [checked, if_neg noCarry, nextPC, BitVec.add_assoc] <;> rfl
      simp only [measured, sized, encodeSizeMode] at form
      cases form
      have last : blockObservations [(mid,encodeSizeStore)] =
          ([writeSite 0x22 out.base]).map (MeasureEventSite.atBase (Routine.encodeSize.address base)) := by
        simp [blockObservations, stripEvent, observation, MeasureEventSite.atBase, writeSite,
          encodeSizeStore, Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Width.bytes, midPC, dst]
      change blockObservations (encodeSizeTailLoadRows s ++ [(mid,encodeSizeStore)]) = _
      unfold encodeSizeFinishEvents
      simp only [measured, sized, show ∀ a b, blockObservations (a ++ b) =
        blockObservations a ++ blockObservations b from fun _ _ => List.map_append, prep, last,
        List.map_append, List.append_assoc]

#print axioms encode_size_finish_events_public
#print axioms encode_size_tail_event_blocks

end Rlp.RISCV64
