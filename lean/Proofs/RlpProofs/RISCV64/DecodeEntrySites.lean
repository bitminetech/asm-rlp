import RlpProofs.RISCV64.DecodeSetupEvents
import RlpProofs.RISCV64.DecodeInit

namespace Rlp.RISCV64
open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline (Region)
open Rlp.Layout

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

def setupTrace (base encoded output : Addr) (size : Nat) :=
  let t := fun b : DecodeSetupBlock => (b.eventSites encoded output).map (MeasureEventSite.atBase (Routine.decode.address base))
  t .input ++ (t .capacity ++ ((if size < 24 then [] else t .subtract) ++ t .initialize))

theorem decode_block_append (s : CPU) (a b : List (Nat × Op)) :
    blockObservations (positionRows s (a++b)) =
      blockObservations (positionRows s a) ++ blockObservations (positionRows (applySites s a) b) := by
  induction a generalizing s with
  | nil => rfl
  | cons row tail ih =>
    simpa only [List.cons_append,positionRows,blockObservations,List.map_cons,applySites,List.foldl_cons]
      using congrArg ((stripEvent (observation row.2 s)) :: ·) (ih (row.2.step s))

theorem decode_prepare_trace {s : CPU} {base encoded dest : Addr} {off n bytes : Nat}
    (pc : s.pc = decodeAt base 0) (a0 : s.reg 10#5 = encoded) (a1 : s.reg 11#5 = dest)
    (offset : WordAt s.mem.read8 encoded 8 off) (len : WordAt s.mem.read8 encoded 16 n)
    (positive : 0 < n) (room : WordAt s.mem.read8 dest 0 bytes) :
    blockObservations (positionRows s (decodePrepareRows bytes)) = setupTrace base encoded dest bytes := by
  let a := applySites s decodeOpen
  obtain ⟨ap,_,_,ad,am,_⟩ := decode_nonempty_open s (a0.symm ▸ offset) (a0.symm ▸ len) positive
  have apc : a.pc = decodeAt base 0xc := by simpa [pc,decodeAt] using ap
  have reg : a.reg 11#5 = dest := ad.trans a1
  have word : WordAt a.mem.read8 (a.reg 11#5) 0 bytes := by rw [reg,am]; exact room
  let b := applySites a decodeBufferTest
  obtain ⟨branch,_,value,constant,_,_⟩ := decode_buffer_test_effect a word
  change b.pc = a.pc+_ at branch
  let ev := fun b : DecodeSetupBlock => (b.eventSites encoded dest).map (MeasureEventSite.atBase (Routine.decode.address base))
  have inputEvents : blockObservations (positionRows s decodeOpen) = ev .input :=
    DecodeSetupBlock.events .input pc (fun _ => a0) (by intro h; cases h)
  have capEvents : blockObservations (positionRows a decodeBufferTest) = ev .capacity :=
    DecodeSetupBlock.events .capacity apc (by intro h; cases h) (fun _ => reg)
  rw [decodePrepareRows,decode_block_append,inputEvents,decode_block_append,capEvents]
  change _ = ev .input ++ (ev .capacity ++ ((if bytes < 24 then [] else ev .subtract) ++ ev .initialize))
  apply congrArg (List.append _)
  apply congrArg (List.append _)
  by_cases short : bytes < 24
  · simp only [if_pos short,List.nil_append] at branch ⊢
    have atInit : b.pc = decodeAt base 0x24 := by simpa only [apc,decodeAt,BitVec.add_assoc] using branch
    exact DecodeSetupBlock.events .initialize atInit (by intro h; cases h) (by intro h; cases h)
  · simp only [if_neg short] at branch ⊢
    rw [decode_block_append]
    have atSub : b.pc = decodeAt base 0x1c := by simpa only [apc,decodeAt,BitVec.add_assoc] using branch
    have subEvents : blockObservations (positionRows b decodeBufferCount) = ev .subtract :=
      DecodeSetupBlock.events .subtract atSub (by intro h; cases h) (by intro h; cases h)
    obtain ⟨ip,_,_⟩ := decode_buffer_count_effect b value constant word.1 (by omega)
    have atInit : (applySites b decodeBufferCount).pc = decodeAt base 0x24 := by simpa only [atSub,decodeAt,BitVec.add_assoc] using ip
    exact congrArg₂ List.append subEvents (DecodeSetupBlock.events .initialize atInit (by intro h; cases h) (by intro h; cases h))

end Rlp.RISCV64
